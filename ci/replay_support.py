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
    import importlib.util
    path = pathlib.Path(__file__).resolve().with_name("lean_replay_coverage.py")
    spec = importlib.util.spec_from_file_location("lean_replay_coverage", path)
    gate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gate)
    return gate.replay(mod, log, budget_mb, cmd)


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
