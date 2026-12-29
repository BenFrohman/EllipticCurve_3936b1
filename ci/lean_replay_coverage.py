#!/usr/bin/env python3
"""Lean replay coverage gate.

Fails (exit 1) unless every Lean module that the Lake build produced, plus every
audit file compiled for the certificate, was replayed by the stock checker.
Feed it the verbose checker log, whose "replaying <Module>" lines list what was
actually re-checked ("replaying <Module> with --fresh" counts as well).

Which source files count:
- A tracked or untracked .lean source counts as a module to replay when its
  .olean exists under the Lake library directory after the build step, or when
  it is named in the built-module list written by the workflow
  (cert-out/built-modules.txt, one module per line).
- A .lean source with no .olean that Lake did not build (for example an archived
  evidence file outside every lean_lib) is not a module of the build. It is
  reported by name as "skipped (not built by Lake)" and does not fail the gate.
- A module named in cert-out/built-modules.txt whose .olean is missing fails.

Umbrella exemptions:
- A line "exempt <Module>: <reason>" in the checker log, written by the replay
  step only after it confirmed that <Module> defines zero declarations of its
  own, marks a pure-import umbrella module. The umbrella counts as covered only
  when every project module it imports was itself replayed. Each exemption is
  printed with its reason.

usage: lean_replay_coverage.py <repo_root> <checker_log> [--built-list FILE]
       lean_replay_coverage.py --replay MODULE LOG -- CHECKER [ARGS...]

Replay watchdog: samples RSS of the checker process tree every 2 seconds.
Each output line is written to LOG as it arrives. REPLAY_MEMORY_BUDGET_MB
sets the budget (default 12000). Crossing it kills the replay and exits 3.
"""
import pathlib, re, sys, tempfile

LIBDIRS = (".lake/build/lib/lean", ".lake/build/lib", "build/lib")


def library_names(root):
    names = set()
    toml = root / "lakefile.toml"
    lean = root / "lakefile.lean"
    if toml.is_file():
        try:
            import tomllib
            d = tomllib.loads(toml.read_text())
            for lib in d.get("lean_lib", []):
                if lib.get("name"):
                    names.add(lib["name"])
                sd = lib.get("srcDir")
                if sd:
                    names.add(sd.strip("/").replace("/", "."))
        except Exception as e:
            print(f"note: could not parse lakefile.toml: {e}")
    if lean.is_file():
        txt = lean.read_text(errors="replace")
        names |= set(re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?lean_lib\s+«?([A-Za-z0-9_.]+)", txt, re.M))
        for sd in re.findall(r'srcDir\s*:=\s*"([^"]+)"', txt):
            names.add(sd.strip("/").replace("/", "."))
    return names


def in_library(mod, libs):
    return any(mod == l or mod.startswith(l + ".") for l in libs)

def source_files(root):
    out = {}
    for p in root.rglob("*.lean"):
        rel = p.relative_to(root)
        parts = rel.parts
        if any(part.startswith(".") for part in parts):
            continue
        if rel.name == "lakefile.lean":
            continue
        out[".".join(rel.with_suffix("").parts)] = rel
    return out


def has_olean(root, rel):
    olean = rel.with_suffix(".olean")
    return any((root / d / olean).is_file() for d in LIBDIRS)


def replayed_modules(txt):
    return set(re.findall(r"^replaying (\S+)", txt, re.M))


def exemptions(txt):
    out = {}
    for m, reason in re.findall(r"^exempt (\S+): (.*)$", txt, re.M):
        out[m] = reason.strip()
    return out


def imports_of(root, rel):
    try:
        txt = (root / rel).read_text(errors="replace")
    except OSError:
        return []
    mods = []
    for line in txt.splitlines():
        m = re.match(r"^\s*(?:public\s+)?import\s+(.+)$", line)
        if m:
            mods += [x for x in m.group(1).split() if not x.startswith("--")]
    return mods


import os, signal, subprocess, threading, time

SAMPLE_SECONDS = 2.0


def memory_budget_mb():
    raw = os.environ.get("REPLAY_MEMORY_BUDGET_MB", "").strip() or "12000"
    try:
        value = int(raw)
    except ValueError:
        raise SystemExit(f"FAIL: REPLAY_MEMORY_BUDGET_MB is not an integer: {raw}")
    if value <= 0:
        raise SystemExit(f"FAIL: REPLAY_MEMORY_BUDGET_MB must be positive: {raw}")
    return value


def process_tree_rss_kb(root_pid):
    """Sum resident memory of root_pid and all of its descendants, from /proc."""
    parents = {}
    page_kb = os.sysconf("SC_PAGE_SIZE") // 1024
    rss = {}
    try:
        entries = os.listdir("/proc")
    except OSError:
        return 0
    for e in entries:
        if not e.isdigit():
            continue
        try:
            with open(f"/proc/{e}/stat", "r", encoding="utf-8", errors="replace") as fh:
                stat = fh.read()
            # The command name is in parentheses and may contain spaces.
            fields = stat[stat.rfind(")") + 2:].split()
            pid = int(e)
            parents[pid] = int(fields[1])
            rss[pid] = max(0, int(fields[21])) * page_kb
        except (OSError, ValueError, IndexError):
            continue
    children = {}
    for pid, ppid in parents.items():
        children.setdefault(ppid, []).append(pid)
    seen, stack = set(), [root_pid]
    while stack:
        pid = stack.pop()
        if pid in seen:
            continue
        seen.add(pid)
        stack.extend(children.get(pid, []))
    return sum(rss.get(pid, 0) for pid in seen)


def replay(mod, log, budget_mb, cmd):
    """Run the stock checker, teeing each output line to stdout and LOG, and kill
    the whole process tree if its RSS exceeds the memory budget."""
    import resource
    budget_mb = memory_budget_mb() if budget_mb is None else int(budget_mb)
    limit_kb = budget_mb * 1024
    log_path = pathlib.Path(log)
    log_path.parent.mkdir(parents=True, exist_ok=True)
    lock = threading.Lock()
    fh = open(log, "a", encoding="utf-8", buffering=1)

    def write_log(line, sync=False):
        with lock:
            fh.write(line)
            fh.flush()
            if sync:
                os.fsync(fh.fileno())

    def emit(line, sync=False):
        write_log(line + "\n", sync=sync)
        print(line, flush=True)

    state = {"peak": 0, "over": False, "signal": None}
    done = threading.Event()
    p = None
    old_handlers = {}

    def kill_tree():
        if p is None:
            return
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass

    def on_signal(signum, frame):
        state["signal"] = signum
        kill_tree()

    try:
        emit(f"memory budget per module: {budget_mb} MB")
        write_log(f"=== stock replay {mod} ===\n", sync=True)
        with tempfile.TemporaryDirectory() as td:
            tf = pathlib.Path(td) / "time.txt"
            timed = ["/usr/bin/time", "-v", "-o", str(tf)] + list(cmd) if os.path.exists("/usr/bin/time") else list(cmd)
            if threading.current_thread() is threading.main_thread():
                for s in (signal.SIGTERM, signal.SIGINT):
                    old_handlers[s] = signal.signal(s, on_signal)
            p = subprocess.Popen(timed, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True, errors="replace", bufsize=1, start_new_session=True)

            def read_output():
                for line in p.stdout:
                    write_log(line)
                    try:
                        sys.stdout.write(line)
                        sys.stdout.flush()
                    except (BrokenPipeError, ValueError):
                        pass

            reader = threading.Thread(target=read_output, daemon=True)
            reader.start()

            def check_memory():
                current = process_tree_rss_kb(p.pid)
                if current > state["peak"]:
                    state["peak"] = current
                if current > limit_kb and not state["over"]:
                    state["over"] = True
                    kill_tree()

            check_memory()
            next_sample = time.monotonic() + SAMPLE_SECONDS
            while p.poll() is None:
                remaining = next_sample - time.monotonic()
                if remaining <= 0:
                    check_memory()
                    next_sample = time.monotonic() + SAMPLE_SECONDS
                    continue
                try:
                    p.wait(timeout=min(remaining, SAMPLE_SECONDS))
                except subprocess.TimeoutExpired:
                    continue
            rc = p.wait()
            reader.join(timeout=5)
            if reader.is_alive():
                # A descendant may still hold the output pipe open.
                kill_tree()
                reader.join(timeout=2)
            p.stdout.close() if not reader.is_alive() else None
            ttxt = tf.read_text(errors="replace") if tf.exists() else ""

        mm = re.search(r"Maximum resident set size \(kbytes\): (\d+)", ttxt)
        peak_kb = state["peak"]
        source = "live /proc process-tree RSS"
        if mm:
            peak_kb = max(peak_kb, int(mm.group(1)))
            source = "maximum of /usr/bin/time -v and live /proc process-tree RSS"
        elif not state["peak"]:
            after = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            if after:
                peak_kb = after
                source = "getrusage ru_maxrss of child processes"

        write_log(f"exit code {mod}: {rc}\n")
        emit(f"peak RSS {mod}: {peak_kb} kB ({source})", sync=True)
        if state["over"] or peak_kb > limit_kb:
            emit(f"FAIL: memory budget exceeded by {mod}: peak RSS {peak_kb} kB is over the budget of {budget_mb} MB", sync=True)
            emit(f"partial replay log preserved for {mod}: {log}", sync=True)
            return 3
        if state["signal"] is not None:
            sig = state["signal"]
            emit(f"FAIL: stock replay of {mod} received signal {sig}; peak RSS {peak_kb} kB", sync=True)
            return 128 + sig
        if rc < 0 or rc in (137, 143):
            sig = -rc if rc < 0 else rc - 128
            emit(f"FAIL: stock replay of {mod} was terminated by signal {sig} (exit {rc}); peak RSS {peak_kb} kB", sync=True)
            return rc if rc > 0 else 128 + sig
        return rc
    finally:
        if p is not None and p.poll() is None:
            kill_tree()
            p.wait()
        for s, h in old_handlers.items():
            signal.signal(s, h)
        try:
            fh.flush()
            os.fsync(fh.fileno())
        finally:
            fh.close()

def main(argv):
    if len(argv) >= 2 and argv[1] == "--replay":
        if len(argv) < 6 or argv[4] != "--":
            print(__doc__); return 2
        return replay(argv[2], argv[3], memory_budget_mb(), argv[5:])
    if len(argv) < 3:
        print(__doc__); return 2
    root = pathlib.Path(argv[1]).resolve()
    log = pathlib.Path(argv[2])
    built_list = None
    i = 3
    while i < len(argv):
        if argv[i] == "--built-list" and i + 1 < len(argv):
            built_list = pathlib.Path(argv[i + 1]); i += 2; continue
        print(f"FAIL: unknown argument {argv[i]}"); return 2
    files = source_files(root)
    listed = set()
    if built_list is not None and built_list.is_file():
        listed = {l.strip() for l in built_list.read_text().splitlines() if l.strip()}
    libs = library_names(root)
    required, skipped, missing_olean = set(), [], []
    for m, rel in files.items():
        if has_olean(root, rel):
            required.add(m)
        elif m in listed or in_library(m, libs):
            # Declared library modules and modules the workflow recorded as built
            # must have an .olean; a missing one is a failure, never a skip.
            missing_olean.append(m)
        else:
            skipped.append(m)
    txt = log.read_text(errors="replace") if log.is_file() else ""
    rep = replayed_modules(txt)
    ex = exemptions(txt)
    covered = set(required & rep)
    exempt_ok, exempt_bad = [], []
    for m, reason in sorted(ex.items()):
        if m not in required or m in rep:
            continue
        imps = [x for x in imports_of(root, files[m]) if x in required]
        not_rep = [x for x in imps if x not in rep and x not in ex]
        if "zero declarations" not in reason:
            exempt_bad.append((m, "exemption reason does not state zero declarations of its own"))
        elif not_rep:
            exempt_bad.append((m, "imported project modules not replayed: " + " ".join(not_rep)))
        else:
            exempt_ok.append((m, reason, len(imps)))
            covered.add(m)
    print(f"source modules: {len(required)}  replayed: {len(covered)}")
    print(f"memory budget per module: {memory_budget_mb()} MB (REPLAY_MEMORY_BUDGET_MB)")
    for m in sorted(skipped):
        print(f"skipped (not built by Lake): {files[m]}")
    for m, reason, n in exempt_ok:
        print(f"exempt umbrella {m}: {reason}; {n} imported project modules replayed individually")
    rc = 0
    if missing_olean:
        print("FAIL: built modules with no .olean to replay:")
        for m in sorted(missing_olean): print("  -", m)
        rc = 1
    for m, why in exempt_bad:
        print(f"FAIL: exemption of {m} rejected: {why}")
        rc = 1
    missing = sorted(required - covered)
    if missing:
        print("FAIL: modules NOT replayed by the stock checker:")
        for m in missing: print("  -", m)
        rc = 1
    if rc == 0:
        print("PASS: every module built by Lake was replayed")
    return rc


if __name__ == "__main__":
    sys.exit(main(sys.argv))
