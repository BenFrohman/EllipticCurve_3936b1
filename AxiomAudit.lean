/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve3936b1

/-! Axiom audit, run in CI (`lake env lean AxiomAudit.lean`). Each line must show only
`propext`, `Classical.choice`, `Quot.sound`. -/

#print axioms P2qJumps.Curve3936TorsionTrivial.torsion_trivial
#print axioms EllipticCurve3936b1.MordellWeil.zsmul_P0_injective
#print axioms EllipticCurve3936b1.MordellWeil.points_infinite
#print axioms EllipticCurve3936b1.MordellWeil.not_finite_points
#print axioms EllipticCurve3936b1.MordellWeil.one_le_rank
#print axioms EllipticCurve3936b1.MordellWeil.two_P0
#print axioms EllipticCurve3936b1.MordellWeil.three_P0
#print axioms EllipticCurve3936b1.MordellWeil.three_smul_P0
#print axioms EllipticCurve3936b1.IntegralPoints.integral_points_below
#print axioms EllipticCurve3936b1.IntegralPoints.complete_of_bound
#print axioms EllipticCurve3936b1.IntegralPoints.bound_of_complete
#print axioms EllipticCurve3936b1.IntegralPoints.on_curve
#print axioms P2qJumps.Curve3936.integral_point_y_dvd_1968
#print axioms P2qJumps.Curve3936.no_point_integral_doubling
#print axioms P2qJumps.Curve3936Torsion.E_disc
#print axioms TruthGate.intended_correspondence
#print axioms TruthGate.formal_claim_holds
#print axioms TruthGate.paper_claim_holds
#print axioms TruthGate.tors_locked
#print axioms TruthGate.inforder_locked
#print axioms TruthGate.infinite_locked
#print axioms TruthGate.multiples_locked
#print axioms TruthGate.intbelow_locked
#print axioms TruthGate.div1968_locked
#print axioms TruthGate.nodouble_locked
#print axioms TruthGate.cond_locked
