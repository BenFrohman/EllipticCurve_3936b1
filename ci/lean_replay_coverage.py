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
"""
import pathlib, re, sys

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


def main(argv):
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
