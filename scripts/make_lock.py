#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Released under Apache 2.0 license.
"""Regenerate the Truth Gate lock from paper/curve-3936b1.tex, EllipticCurve3936b1/Semantics.lean
and scripts/lock-entries.json: copies each quoted theorem environment verbatim into its
PAPER_QUOTE block, writes the PAPER_SHA256 line, the quote section of TRUTH_GATE.md and
truth-gate.lock.json. Changing a locked statement needs the author's approval and a new lock."""
import hashlib, json, re, sys

PAPER = "paper/curve-3936b1.tex"
APPROVAL_EVIDENCE = "\"i sign off.\" (Benjamin Stanley Frohman, 2026-12-10 10:38 AM CT; direct reply in his Zenodo Depositor chat quoting a list that included \"Curve 3936.b1 draft 25024161 can't publish until you sign off on its 8 transcriptions.\")"
SEM = "EllipticCurve3936b1/Semantics.lean"
sha = lambda b: hashlib.sha256(b).hexdigest()
paper_b = open(PAPER, "rb").read()
paper = paper_b.decode("utf-8")
entries = json.load(open("scripts/lock-entries.json", encoding="utf-8"))


def env_of(label):
    for m in re.finditer(r"\\begin\{(theorem|proposition|lemma|corollary)\}.*?\\end\{\1\}", paper, re.S):
        if "\\label{%s}" % label in m.group(0):
            return m.group(0)
    sys.exit("no theorem environment with label " + label)


scope = re.search(r"\\paragraph\{Scope of claims\.\}.*?\n", paper).group(0).rstrip("\n")
sem = open(SEM, encoding="utf-8").read()
for e in entries:
    q = env_of(e["label"])
    pat = re.compile(r"(Paper Theorem `%s`\.\nPAPER_QUOTE_BEGIN\n).*?(PAPER_QUOTE_END)" % re.escape(e["label"]), re.S)
    if not pat.search(sem):
        sys.exit("no quote block for " + e["label"])
    sem = pat.sub(lambda m: m.group(1) + q + "\n" + m.group(2), sem)
sem = re.sub(r"^PAPER_SHA256: \S+$", "PAPER_SHA256: " + sha(paper_b), sem, flags=re.M)
open(SEM, "w", encoding="utf-8").write(sem)


def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m:
        sys.exit("missing %s %s" % (kind, name))
    return m.group(1).rstrip() + "\n"


region = re.search(r"^-- TRUTH-GATE LOCK BEGIN\n(.*?)^-- TRUTH-GATE LOCK END\n", sem, re.S | re.M).group(1)
lock = {
    "schema": 1,
    "repo": "BenFrohman/EllipticCurve_3936b1",
    "semantics_file": SEM,
    "audit_file": "EllipticCurve3936b1/TruthGateAudit.lean",
    "paper_path": PAPER,
    "paper_sha256": sha(paper_b),
    "paper_section": "Section 2 (Theorems 2.1 to 2.8) and the Scope of claims paragraph",
    "scope_quote": scope,
    "toolchain": open("lean-toolchain").read().strip(),
    "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "lock_region_sha256": sha(region.encode()),
    "open_hypotheses": ["EllipticCurve3936b1.MordellWeil.GeneratedByP0",
                        "EllipticCurve3936b1.MordellWeil.RankAtMostOne",
                        "EllipticCurve3936b1.IntegralPoints.IntegralPointsComplete",
                        "EllipticCurve3936b1.IntegralPoints.IntegralXBound"],
    "approver": "APPROVED by the author on 2026-12-10: Benjamin Stanley Frohman signed off on all 8 paper_claim transcriptions in his own typed words at 10:38 AM CT with \"i sign off.\" (Benjamin Stanley Frohman, 2026-12-10 10:38 AM CT; direct reply in his Zenodo Depositor chat quoting a list that included \"Curve 3936.b1 draft 25024161 can't publish until you sign off on its 8 transcriptions.\"). Scope: the 8 lock entries of this repository only (tors, inforder, infinite, multiples, intbelow, div1968, nodouble, cond); not p2q-genus3-curve.",
    "approval": {
      "status": "APPROVED",
      "approver": "Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718)",
      "approvedBy": "Benjamin Stanley Frohman",
      "approvedAt": "2026-12-10 10:38 AM CT",
      "evidence": [
        "\"i sign off.\" (Benjamin Stanley Frohman, 2026-12-10 10:38 AM CT; direct reply in his Zenodo Depositor chat quoting a list that included \"Curve 3936.b1 draft 25024161 can't publish until you sign off on its 8 transcriptions.\")"
      ],
      "scope": "All 8 lock entries of BenFrohman/EllipticCurve_3936b1 (tors, inforder, infinite, multiples, intbelow, div1968, nodouble, cond): the paper_claim transcriptions in EllipticCurve3936b1/Semantics.lean. This sign-off covers only this repository, not p2q-genus3-curve.",
      "note": "Approved by the author on 2026-12-10. The approval covers the transcriptions only: the kernel certifies that the Lean development inhabits the locked, independently transcribed statements; it cannot check that a transcription says what the author meant. No theorem environment, quote, paper_claim, formal_claim, correspondence, locked theorem or Lean code changed when this approval was recorded; the paper gained one sentence in its Reproducibility section saying the transcriptions were approved by the author on 2026-12-10, and only the paper sha256 pins were re-pinned. The named hypotheses GeneratedByP0, RankAtMostOne, IntegralPointsComplete and IntegralXBound remain OPEN."
    },
    "entries": [],
}
for e in entries:
    i = e["id"]
    lock["entries"].append({
        "id": i, "approval": "APPROVED",
        "approvalEvidence": APPROVAL_EVIDENCE,
        "label": e["label"], "mainTheorems": e["mains"],
        "lockedTheorem": "TruthGate.%s_locked" % i,
        "quote": env_of(e["label"]),
        "paperClaimSha256": sha(block("def", "paper_claim_" + i).encode()),
        "formalClaimSha256": sha(block("def", "formal_claim_" + i).encode()),
        "correspondenceSha256": sha(block("theorem", "intended_correspondence_" + i).encode()),
        "lockedTheoremSha256": sha(block("theorem", i + "_locked").encode()),
    })
json.dump(lock, open("truth-gate.lock.json", "w", encoding="utf-8"), indent=2, ensure_ascii=False)
open("truth-gate.lock.json", "a").write("\n")

md = open("TRUTH_GATE.md", encoding="utf-8").read()
parts = ["Paper: `%s`, sha256 `%s`.\n" % (PAPER, sha(paper_b)), "\nScope of claims (verbatim):\n\n```tex\n" + scope + "\n```\n"]
for e in entries:
    parts.append("\n### `%s` (`%s`): Lean `%s`\n\n```tex\n%s\n```\n" % (e["id"], e["label"], "`, `".join(e["mains"]), env_of(e["label"])))
md = re.sub(r"<!-- QUOTES BEGIN -->.*<!-- QUOTES END -->", lambda m: "<!-- QUOTES BEGIN -->\n" + "".join(parts) + "<!-- QUOTES END -->", md, flags=re.S)
open("TRUTH_GATE.md", "w", encoding="utf-8").write(md)
print("lock written: %d entries, paper sha256 %s" % (len(entries), sha(paper_b)))
