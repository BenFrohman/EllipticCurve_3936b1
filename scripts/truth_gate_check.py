#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Truth Gate static checks (no Lean needed). Reads truth-gate.lock.json and FAILS, naming each
problem, unless all of these hold:
  * the paper exists and its sha256 equals the lock, the PAPER_SHA256 line of Semantics.lean and
    the sha256 recorded in TRUTH_GATE.md;
  * every theorem/proposition/lemma/corollary environment of the paper has exactly one lock entry,
    whose quote equals it verbatim and occurs in Semantics.lean (PAPER_QUOTE block) and in
    TRUTH_GATE.md; the "Scope of claims" paragraph is quoted in the lock and in TRUTH_GATE.md;
  * the lock region hashes to lock_region_sha256 and every entry's paper_claim, formal_claim,
    correspondence and locked-theorem blocks hash to the lock;
  * no paper_claim_<id> body mentions formal_claim or a name of this development; no
    correspondence is proved by Iff.rfl / rfl; each is proved in both directions (constructor);
    each <id>_locked is (intended_correspondence_<id>).mp applied to the entry's main theorems;
  * the aggregate paper_claim mentions no formal_claim and intended_correspondence is not trivial;
  * every main theorem is listed in the Lean kernel audit; no theorem states an OPEN hypothesis;
  * lean-toolchain equals the lock; no tracked .lean file contains sorry, admit, native_decide or
    an axiom declaration (comments and strings ignored)."""
import hashlib, json, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
fails = []
def fail(m): fails.append(m); print("FAIL: " + m)
def ok(m): print("ok:   " + m)
sha = lambda b: hashlib.sha256(b).hexdigest()

lock = json.load(open("truth-gate.lock.json", encoding="utf-8"))
sem = open(lock["semantics_file"], encoding="utf-8").read()
audit = open(lock["audit_file"], encoding="utf-8").read()
md = open("TRUTH_GATE.md", encoding="utf-8").read()
pb = open(lock["paper_path"], "rb").read()
paper = pb.decode("utf-8")
psha = sha(pb)
if psha == lock["paper_sha256"]: ok("paper sha256 " + psha)
else: fail("paper sha256 %s != lock %s" % (psha, lock["paper_sha256"]))
m = re.search(r"^PAPER_SHA256: (\S+)\s*$", sem, re.M)
if not m or m.group(1) != psha: fail("Semantics.lean PAPER_SHA256 line does not match the paper")
if not re.search(r"^PAPER_PATH: %s\s*$" % re.escape(lock["paper_path"]), sem, re.M): fail("PAPER_PATH line missing")
if not re.search(r"^PAPER_SECTION: \S", sem, re.M): fail("PAPER_SECTION line missing")
if psha not in md or lock["paper_path"] not in md: fail("TRUTH_GATE.md does not record the paper path and sha256")

envs = [x.group(0) for x in re.finditer(r"\\begin\{(theorem|proposition|lemma|corollary)\}.*?\\end\{\1\}", paper, re.S)]
if not envs: fail("paper has no theorem environments (vacuous)")
semq = re.findall(r"PAPER_QUOTE_BEGIN\n(.*?)\nPAPER_QUOTE_END", sem, re.S)
quotes = [e["quote"] for e in lock["entries"]]
for env in envs:
    n = quotes.count(env)
    if n != 1: fail("paper theorem has %d lock entries (need 1): %s" % (n, env[:90].replace("\n", " ")))
for e in lock["entries"]:
    if e["quote"] not in envs: fail("entry %s quote is not a theorem environment of the paper" % e["id"])
    if e["quote"] not in semq: fail("entry %s quote is not a PAPER_QUOTE block of Semantics.lean" % e["id"])
    if e["quote"] not in md: fail("entry %s quote is not recorded in TRUTH_GATE.md" % e["id"])
scope = re.search(r"\\paragraph\{Scope of claims\.\}.*?\n", paper)
if not scope or scope.group(0).rstrip("\n") != lock.get("scope_quote") or lock["scope_quote"] not in md:
    fail("Scope of claims paragraph is not quoted in the lock and TRUTH_GATE.md")
ok("coverage: %d theorem environments, %d entries" % (len(envs), len(lock["entries"])))

rm = re.search(r"^-- TRUTH-GATE LOCK BEGIN\n(.*?)^-- TRUTH-GATE LOCK END\n", sem, re.S | re.M)
if not rm: fail("lock markers missing"); region = ""
else: region = rm.group(1)
if sha(region.encode()) != lock["lock_region_sha256"]: fail("lock region sha256 mismatch")
else: ok("lock region sha256 matches")

def block(kind, name):
    mm = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), region, re.S | re.M)
    if not mm: fail("missing %s %s in the lock region" % (kind, name)); return ""
    return mm.group(1).rstrip() + "\n"

BANNED = [r"formal_claim", r"EllipticCurve3936b1", r"P2qJumps", r"Curve3936", r"\bPt\b", r"\bP0\b",
          r"\bP2\b", r"\bP3\b", r"\bns_P", r"MordellWeil", r"IntegralPoints", r"IntegralXBound",
          r"IntegralPointsComplete", r"GeneratedByP0", r"RankAtMostOne", r"\bptOk\b", r"\bval\b",
          r"\bdupX\b", r"_locked", r"intended_correspondence", r"\bsorry\b", r"\badmit\b"]
TRIV = r"\bIff\.rfl\b|^\s*rfl\s*$|by\s+rfl\b|by\s+exact\s+rfl\b|\bIff\.of_eq\b|⟨id, id⟩|Iff\.intro id id"
for e in lock["entries"]:
    i = e["id"]
    pc, fc = block("def", "paper_claim_" + i), block("def", "formal_claim_" + i)
    ic, tl = block("theorem", "intended_correspondence_" + i), block("theorem", i + "_locked")
    for key, b in [("paperClaimSha256", pc), ("formalClaimSha256", fc), ("correspondenceSha256", ic), ("lockedTheoremSha256", tl)]:
        if sha(b.encode()) != e[key]: fail("entry %s: %s mismatch" % (i, key))
    body = pc.split(":=", 1)[1] if ":=" in pc else ""
    for bad in BANNED:
        if re.search(bad, body): fail("entry %s: paper_claim mentions %s (alias)" % (i, bad))
    if not re.search(r"theorem intended_correspondence_%s : formal_claim_%s ↔ paper_claim_%s :=" % (i, i, i), ic):
        fail("entry %s: correspondence has the wrong type" % i)
    cb = ic.split(":=", 1)[1] if ":=" in ic else ""
    if re.search(TRIV, cb, re.M): fail("entry %s: correspondence proved by rfl" % i)
    if "constructor" not in cb: fail("entry %s: correspondence is not proved in both directions" % i)
    if "(intended_correspondence_%s).mp" % i not in tl: fail("entry %s: locked theorem is not transported" % i)
    for mn in e["mainTheorems"]:
        if mn not in tl: fail("entry %s: locked theorem does not use %s" % (i, mn))
        if "`" + mn not in audit and mn not in audit: fail("main theorem %s is not listed in the kernel audit" % mn)
ok("%d entries checked" % len(lock["entries"]))

pcg = re.search(r"^def paper_claim : Prop :=\n(.*?)^/--", region, re.S | re.M)
if not pcg or "formal_claim" in pcg.group(1): fail("aggregate paper_claim missing or mentions formal_claim")
icg = re.search(r"^theorem intended_correspondence : formal_claim ↔ paper_claim :=(.*)", region, re.S | re.M)
if not icg or len(" ".join(icg.group(1).split())) < 40 or re.search(TRIV, icg.group(1), re.M):
    fail("aggregate intended_correspondence missing or trivial")

files = subprocess.check_output(["git", "ls-files", "*.lean"]).decode().split()
src = "\n".join(open(f, encoding="utf-8").read() for f in files)
for h in lock["open_hypotheses"]:
    short = h.split(".")[-1]
    if re.search(r"^(theorem|lemma|instance|example)\s+[^\s:(]*\s*:\s*(\S+\.)?%s\s*:=" % short, src, re.M):
        fail("an OPEN hypothesis is stated as proved: " + h)
ok("open hypotheses are not proved: " + ", ".join(lock["open_hypotheses"]))

tc = open("lean-toolchain", encoding="utf-8").read().strip()
if tc != lock["toolchain"]: fail("lean-toolchain %s != lock %s" % (tc, lock["toolchain"]))

def strip(s):
    out = []; i = 0; d = 0
    while i < len(s):
        if s.startswith("/-", i): d += 1; i += 2; continue
        if d and s.startswith("-/", i): d -= 1; i += 2; continue
        if d: out.append("\n" if s[i] == "\n" else " "); i += 1; continue
        if s.startswith("--", i):
            j = s.find("\n", i); i = len(s) if j < 0 else j; continue
        if s[i] == '"':
            j = i + 1
            while j < len(s) and s[j] != '"': j += 2 if s[j] == "\\" else 1
            out.append('""'); i = j + 1; continue
        out.append(s[i]); i += 1
    return "".join(out)
hits = 0
for f in files:
    for n, l in enumerate(strip(open(f, encoding="utf-8").read()).split("\n"), 1):
        if re.search(r"\b(sorry|admit|native_decide)\b", l) or \
           re.match(r"\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable)\s+)*axiom\s", l):
            fail("forbidden token %s:%d: %s" % (f, n, l.strip())); hits += 1
if not files: fail("no tracked .lean files (vacuous scan)")
ok("forbidden-token scan of %d files: %d hits" % (len(files), hits))
if fails:
    print("TRUTH GATE STATIC: FAIL (%d problems)" % len(fails)); sys.exit(1)
print("TRUTH GATE STATIC: PASS")
