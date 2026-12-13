# EllipticCurve_3936b1

[![Lean CI](https://github.com/BenFrohman/EllipticCurve_3936b1/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_3936b1/actions/workflows/lean.yml) [![Kernel certificate](https://github.com/BenFrohman/EllipticCurve_3936b1/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_3936b1/actions/workflows/kernel-certificate.yml) [![truth-gate](https://github.com/BenFrohman/EllipticCurve_3936b1/actions/workflows/truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_3936b1/actions/workflows/truth-gate.yml) [![Paper PDF](https://github.com/BenFrohman/EllipticCurve_3936b1/actions/workflows/paper.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_3936b1/actions/workflows/paper.yml) [![Layout and headers](https://github.com/BenFrohman/EllipticCurve_3936b1/actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/EllipticCurve_3936b1/actions/workflows/layout.yml)
[![Code: Apache-2.0](https://img.shields.io/badge/code-Apache%202.0-blue.svg)](LICENSE) [![Paper: CC BY 4.0](https://img.shields.io/badge/paper-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/) [![Lean 4.26.0](https://img.shields.io/badge/Lean-v4.26.0-purple.svg)](lean-toolchain) [![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25139471-blue.svg)](https://doi.org/10.5281/zenodo.25139471) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

© 2026 Benjamin Stanley Frohman. Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718)
(ORCID 0009-0006-7068-3718), Independent Researcher, Texas, United States.

A Lean 4 / Mathlib formalization, kernel-checked with only the standard axioms `propext`,
`Classical.choice` and `Quot.sound` (no `sorry`, no `admit`, no `native_decide`, no added
axioms), of the paper [`paper/curve-3936b1.tex`](paper/curve-3936b1.tex) on the elliptic curve

    E : y² = x³ − x² − 12      ([a₁, a₂, a₃, a₄, a₆] = [0, −1, 0, 0, −12], LMFDB 3936.b1).

This is about rational and integral **points on one curve**. It says nothing about polynomial
bijections ℚ × ℚ → ℚ.

The curve comes from the p²q work in [BenFrohman/p2q-jumps-lean](https://github.com/BenFrohman/p2q-jumps-lean)
(case N = r³s needs r² ∣ p³ − p² − 12). The trivial-torsion theorem (PR #46 there, merge
`7fd9aaa`) and the divisor-table results are taken from that repository unchanged, with only their
import paths adapted (`EllipticCurve3936b1/P2qJumps/`, `EllipticCurve3936b1/Curve3936b1/`).

## What is proved (kernel-checked, locked by the Truth Gate)

| Paper | Statement | Lean |
|---|---|---|
| Thm 2.1 | E(ℚ) has no nonzero torsion point | `P2qJumps.Curve3936TorsionTrivial.torsion_trivial` |
| Thm 2.2 | P₀ = (4, 6) has infinite order: mP₀ = nP₀ ⇒ m = n | `EllipticCurve3936b1.MordellWeil.zsmul_P0_injective` |
| Thm 2.3 | E(ℚ) is infinite; rank_ℤ E(ℚ) ≥ 1 (so rank 0 is **false**) | `…MordellWeil.points_infinite`, `…MordellWeil.one_le_rank` |
| Thm 2.4 | 2P₀ = (37/9, −172/27), 3P₀ = (12388, 1378746) | `…MordellWeil.two_P0`, `…MordellWeil.three_smul_P0` |
| Thm 2.5 | the only integral points with x < 20000 are (4, ±6), (12388, ±1378746) | `…IntegralPoints.integral_points_below` |
| Thm 2.6 | integral points with y ∣ 1968 are (4, ±6) | `P2qJumps.Curve3936.integral_point_y_dvd_1968` |
| Thm 2.7 | no integral point has an integral double | `P2qJumps.Curve3936.no_point_integral_doubling` |
| Thm 2.8 | "all integral x < 20000" ⇔ "the four points are all" | `…IntegralPoints.complete_of_bound`, `…bound_of_complete` |

## What is NOT proved (OPEN, named, never axioms)

* `GeneratedByP0`: E(ℚ) = ℤ·(4, 6); `RankAtMostOne`: rank E(ℚ) ≤ 1. These need a full 2-descent
  over the cubic field ℚ(θ), θ³ − θ² − 12 = 0 (class group, units), not formalized.
* `IntegralPointsComplete` (equivalently `IntegralXBound`): no integral point with x ≥ 20000. This
  needs elliptic-logarithm (Baker–David) bounds, not formalized.

LMFDB lists rank 1, generator (4, 6), trivial torsion and integral x ∈ {4, 12388}. That is cited as
computer data only, never as a proof.

## Truth Gate

See [TRUTH_GATE.md](TRUTH_GATE.md): every theorem of the paper has its own lock entry in
[`EllipticCurve3936b1/Semantics.lean`](EllipticCurve3936b1/Semantics.lean) (independent Mathlib-only
transcription, proved equivalent in both directions), hashed in
[`truth-gate.lock.json`](truth-gate.lock.json) and audited in the Lean kernel by
[`EllipticCurve3936b1/TruthGateAudit.lean`](EllipticCurve3936b1/TruthGateAudit.lean).

**All 8 transcriptions were approved by the author on 2026-12-10**: Benjamin Stanley Frohman signed
off in his own typed words at 10:38 AM CT with "i sign off.", a direct reply in his Zenodo Depositor
chat quoting a list that included "Curve 3936.b1 draft 25024161 can't publish until you sign off on
its 8 transcriptions." This covers the 8 lock entries of this repository only.

## Build

CI is authoritative (Lean CI, kernel certificate with `#print axioms` on every theorem and an
external leanchecker replay of every module, truth-gate, Paper PDF). To rebuild:

    lake exe cache get && lake build

## Licence

Lean code, scripts and workflows: Apache-2.0 ([LICENSE](LICENSE)). Paper and documentation:
CC BY 4.0. See [NOTICE](NOTICE). Cite via [CITATION.cff](CITATION.cff).

## Citation

Benjamin Stanley Frohman, *The elliptic curve 3936.b1: trivial torsion, a point of infinite order and the integral points with x < 20000, kernel-checked in Lean 4*, DOI [10.5281/zenodo.25139471](https://doi.org/10.5281/zenodo.25139471) (version 2.2). Earlier versions: v2.1 [10.5281/zenodo.25072110](https://doi.org/10.5281/zenodo.25072110); v2 [10.5281/zenodo.25069660](https://doi.org/10.5281/zenodo.25069660); v1 [10.5281/zenodo.25024161](https://doi.org/10.5281/zenodo.25024161). All versions (concept DOI): [10.5281/zenodo.25024160](https://doi.org/10.5281/zenodo.25024160). See [CITATION.cff](CITATION.cff).
