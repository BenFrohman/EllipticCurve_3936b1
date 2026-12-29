#!/usr/bin/env python3
"""Replay helper for the stock kernel certificate.

Subcommands:
  built-list ROOT OUT
      Write every source module whose .olean exists after the build step.
  umbrella ROOT MODULE LOG
      Decide whether MODULE is a pure-import umbrella: it defines zero
      declarations of its own (counted from the environment's constants for
      that module) and every project module it imports has an .olean.
      Prints one line. Exit 0 when it is an umbrella, 1 otherwise.
  replay MODULE LOG BUDGET_MB -- CHECKER [ARGS...]
      Run the stock checker on MODULE, streaming its output to stdout and
      appending it plus /usr/bin/time -v memory data to LOG. If the peak RSS
      exceeds BUDGET_MB, exit 3 with a message naming the module and its peak.
"""
import os, pathlib, re, subprocess, sys, tempfile

LIBDIRS = (".lake/build/lib/lean", ".lake/build/lib", "build/lib")

COUNT_SRC = r'''
import Lean
open Lean
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mod := args[0]!.toName
  let env ← importModules #[{ module := mod }] {} 0
  match env.getModuleIdx? mod with
  | none => IO.println "DECLS unknown"
  | some i =>
    let mut own := 0
    for (n, _) in env.constants.map₁.toList do
      if env.getModuleIdxFor? n == some i then
        own := own + 1
    IO.println s!"DECLS {own}"
'''


def olean_exists(root, mod):
    rel = pathlib.Path(*mod.split(".")).with_suffix(".olean")
    return any((root / d / rel).is_file() for d in LIBDIRS)


def source_of(root, mod):
    rel = pathlib.Path(*mod.split(".")).with_suffix(".lean")
    return root / rel


def built_list(root, out):
    mods = []
    for p in root.rglob("*.lean"):
        rel = p.relative_to(root)
        if any(part.startswith(".") for part in rel.parts) or rel.name == "lakefile.lean":
            continue
        m = ".".join(rel.with_suffix("").parts)
        if olean_exists(root, m):
            mods.append(m)
    pathlib.Path(out).write_text("\n".join(sorted(mods)) + "\n")
    print(f"built modules with oleans: {len(mods)}")
    return 0


def project_imports(root, mod):
    src = source_of(root, mod)
    imps = []
    if not src.is_file():
        return imps
    for line in src.read_text(errors="replace").splitlines():
        m = re.match(r"^\s*(?:public\s+)?import\s+(.+)$", line)
        if m:
            for x in m.group(1).split():
                if source_of(root, x).is_file():
                    imps.append(x)
    return imps


def umbrella(root, mod, log):
    imps = project_imports(root, mod)
    with tempfile.TemporaryDirectory() as td:
        f = pathlib.Path(td) / "CountDecls.lean"
        f.write_text(COUNT_SRC)
        r = subprocess.run(["lake", "env", "lean", "--run", str(f), mod], capture_output=True, text=True)
    m = re.search(r"^DECLS (\d+)$", r.stdout, re.M)
    if not m:
        line = f"umbrella check {mod}: declaration count unavailable; not exempt"
        print(line)
        return 1
    n = int(m.group(1))
    missing = [x for x in imps if not olean_exists(root, x)]
    if n == 0 and imps and not missing:
        line = f"exempt {mod}: zero declarations of its own; imported project modules replayed individually"
        print(line)
        with open(log, "a") as fh:
            fh.write(line + "\n")
        return 0
    why = f"{n} declarations of its own" if n else ("no project imports" if not imps else "imported project modules without oleans: " + " ".join(missing))
    print(f"umbrella check {mod}: not exempt ({why})")
    return 1


def replay(mod, log, budget_mb, cmd):
    import resource
    before = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    with tempfile.TemporaryDirectory() as td:
        tf = pathlib.Path(td) / "time.txt"
        timed = ["/usr/bin/time", "-v", "-o", str(tf)] + cmd if os.path.exists("/usr/bin/time") else cmd
        p = subprocess.Popen(timed, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
        chunks = []
        for line in p.stdout:
            sys.stdout.write(line)
            sys.stdout.flush()
            chunks.append(line)
        rc = p.wait()
        ttxt = tf.read_text(errors="replace") if tf.exists() else ""
    out = "".join(chunks)
    with open(log, "a") as fh:
        fh.write(f"=== stock replay {mod} ===\n")
        fh.write(out)
        if out and not out.endswith("\n"):
            fh.write("\n")
        fh.write(f"exit code {mod}: {rc}\n")
        mm = re.search(r"Maximum resident set size \(kbytes\): (\d+)", ttxt)
        peak_kb = int(mm.group(1)) if mm else None
        if peak_kb is None:
            after = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
            if after:
                peak_kb = after
                fh_note = " (getrusage ru_maxrss of child processes)"
            else:
                fh_note = ""
        else:
            fh_note = " (/usr/bin/time -v)"
        if peak_kb is not None:
            fh.write(f"peak RSS {mod}: {peak_kb} kB{fh_note}\n")
        else:
            fh.write(f"peak RSS {mod}: unavailable\n")
        fh.flush()
        os.fsync(fh.fileno())
    if peak_kb is not None:
        print(f"peak RSS {mod}: {peak_kb} kB")
    if rc < 0 or rc in (137, 143):
        sig = -rc if rc < 0 else rc - 128
        print(f"FAIL: stock replay of {mod} was terminated by signal {sig} (exit {rc}); peak RSS {peak_kb if peak_kb is not None else 'unavailable'} kB")
        return rc if rc > 0 else 128 + sig
    if peak_kb is not None and peak_kb > budget_mb * 1024:
        print(f"FAIL: memory budget exceeded by {mod}: peak RSS {peak_kb} kB is over the budget of {budget_mb} MB")
        with open(log, "a") as fh:
            fh.write(f"FAIL: memory budget exceeded by {mod}: peak RSS {peak_kb} kB is over the budget of {budget_mb} MB\n")
        return 3
    return rc


def main(a):
    if len(a) >= 4 and a[1] == "built-list":
        return built_list(pathlib.Path(a[2]).resolve(), a[3])
    if len(a) >= 5 and a[1] == "umbrella":
        return umbrella(pathlib.Path(a[2]).resolve(), a[3], a[4])
    if len(a) >= 5 and a[1] == "replay":
        mod, log, budget = a[2], a[3], int(a[4])
        rest = a[5:]
        if rest and rest[0] == "--":
            rest = rest[1:]
        return replay(mod, log, budget, rest)
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
