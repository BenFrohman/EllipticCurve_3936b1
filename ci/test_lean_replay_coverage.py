#!/usr/bin/env python3
"""Regression tests for scripts/lean_replay_coverage.py (or ci/lean_replay_coverage.py)."""
import pathlib, subprocess, sys, tempfile, textwrap

HERE = pathlib.Path(__file__).resolve().parent
GATE = next(p for p in (HERE / "lean_replay_coverage.py", HERE.parent / "scripts" / "lean_replay_coverage.py", HERE.parent / "ci" / "lean_replay_coverage.py") if p.is_file())


def make_repo(files, oleans, lakefile='name = "Demo"\n\n[[lean_lib]]\nname = "Demo"\n'):
    d = pathlib.Path(tempfile.mkdtemp(prefix="gate-fixture-"))
    (d / "lakefile.toml").write_text(lakefile)
    for f, txt in files.items():
        p = d / f
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(txt)
    for m in oleans:
        p = d / ".lake/build/lib/lean" / (m.replace(".", "/") + ".olean")
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(b"")
    return d


def run(d, log):
    lp = d / "checker.log"
    lp.write_text(log)
    r = subprocess.run([sys.executable, str(GATE), str(d), str(lp)], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def test_stray_file_outside_lake_build_is_skipped_and_reported():
    d = make_repo(
        {"Demo.lean": "import Demo.A\n", "Demo/A.lean": "def a := 1\n",
         "evidence/Stray.lean": "import NotALibrary.Thing\n"},
        ["Demo", "Demo.A"],
    )
    rc, out = run(d, "replaying Demo\nreplaying Demo.A\n")
    assert rc == 0, out
    assert "skipped (not built by Lake): evidence/Stray.lean" in out, out
    assert "PASS" in out, out


def test_built_module_not_replayed_fails():
    d = make_repo({"Demo.lean": "", "Demo/A.lean": ""}, ["Demo", "Demo.A"])
    rc, out = run(d, "replaying Demo\n")
    assert rc == 1, out
    assert "Demo.A" in out, out


def test_library_module_without_olean_fails():
    d = make_repo({"Demo.lean": "", "Demo/A.lean": ""}, ["Demo"])
    rc, out = run(d, "replaying Demo\n")
    assert rc == 1, out
    assert "no .olean" in out and "Demo.A" in out, out


def test_umbrella_exemption_requires_imports_replayed():
    files = {"Demo.lean": "import Demo.A\nimport Demo.B\n", "Demo/A.lean": "", "Demo/B.lean": ""}
    d = make_repo(files, ["Demo", "Demo.A", "Demo.B"])
    rc, out = run(d, "replaying Demo.A\nreplaying Demo.B\nexempt Demo: zero declarations of its own; imported project modules replayed individually\n")
    assert rc == 0, out
    assert "exempt umbrella Demo" in out, out
    rc, out = run(d, "replaying Demo.A\nexempt Demo: zero declarations of its own; imported project modules replayed individually\n")
    assert rc == 1, out
    assert "Demo.B" in out, out
    rc, out = run(d, "replaying Demo.A\nreplaying Demo.B\n")
    assert rc == 1, out


def test_umbrella_exemption_rejected_without_zero_declaration_reason():
    d = make_repo({"Demo.lean": "import Demo.A\n", "Demo/A.lean": ""}, ["Demo", "Demo.A"])
    rc, out = run(d, "replaying Demo.A\nexempt Demo: too heavy\n")
    assert rc == 1, out


if __name__ == "__main__":
    fails = 0
    for name, fn in sorted(globals().items()):
        if name.startswith("test_") and callable(fn):
            try:
                fn()
                print(f"ok   {name}")
            except AssertionError as e:
                fails += 1
                print(f"FAIL {name}\n{e}")
    print("PASS: gate regression tests" if not fails else f"FAIL: {fails} gate regression tests")
    sys.exit(1 if fails else 0)
