/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve3936b1.P2qJumps.Curve3936TorsionTrivial
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# EllipticCurve3936b1.MordellWeil

The point `P₀ = (4, 6)` of `E : y² = x³ - x² - 12` (LMFDB 3936.b1) has infinite order. This uses
only the kernel-checked trivial-torsion theorem
`P2qJumps.Curve3936TorsionTrivial.torsion_trivial`. Consequences, all kernel-checked:

* `zsmul_P0_injective`: the points `n • P₀`, `n ∈ ℤ`, are pairwise distinct;
* `points_infinite`: `E(ℚ)` is infinite, so `E(ℚ)` does **not** have rank `0`;
* `one_le_rank`: `1 ≤ Module.rank ℤ E(ℚ)`;
* `two_P0`, `three_P0`: `2P₀ = (37/9, -172/27)` and `3P₀ = (12388, 1378746)` in Mathlib's group law.

Not proved here (named, `OPEN`): that `P₀` generates `E(ℚ)` (`GeneratedByP0`) and that the rank is at
most `1` (`RankAtMostOne`). Both need a full 2-descent over the cubic field `ℚ(θ)`,
`θ³ - θ² - 12 = 0` (class group and units of that field), which is not formalized.
-/

namespace EllipticCurve3936b1.MordellWeil

open WeierstrassCurve WeierstrassCurve.Affine P2qJumps.Curve3936Torsion
  P2qJumps.Curve3936TorsionTrivial

/-- A rational solution of `y² = x³ - x² - 12` with `y ≠ 0` is a nonsingular point of `E`. -/
theorem nonsingular_of_eq {x y : ℚ} (h : y ^ 2 = x ^ 3 - x ^ 2 - 12) (hy : y ≠ 0) :
    E.toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    simp only [E]
    linear_combination h
  · simp only [E]
    intro h0
    apply hy
    linarith

theorem ns_P0 : E.toAffine.Nonsingular 4 6 := nonsingular_of_eq (by norm_num) (by norm_num)

theorem ns_P2 : E.toAffine.Nonsingular (37 / 9) (-172 / 27) :=
  nonsingular_of_eq (by norm_num) (by norm_num)

theorem ns_P3 : E.toAffine.Nonsingular 12388 1378746 :=
  nonsingular_of_eq (by norm_num) (by norm_num)

/-- `P₀ = (4, 6)`, the generator listed by LMFDB for 3936.b1. -/
noncomputable def P0 : Pt := Point.some ns_P0

/-- `(37/9, -172/27)`. -/
noncomputable def P2 : Pt := Point.some ns_P2

/-- `(12388, 1378746)`. -/
noncomputable def P3 : Pt := Point.some ns_P3

theorem some_eq {x y x' y' : ℚ} (h : E.toAffine.Nonsingular x y) (h' : E.toAffine.Nonsingular x' y')
    (hx : x = x') (hy : y = y') : (Point.some h : Pt) = Point.some h' := by
  subst hx
  subst hy
  rfl

theorem P0_ne_zero : P0 ≠ 0 := fun h0 => by cases h0

/-- `P₀` is not a torsion point (from `torsion_trivial`). -/
theorem P0_not_torsion : ¬ IsOfFinAddOrder P0 := fun h => P0_ne_zero (torsion_trivial P0 h)

/-- The multiples `n • P₀` (`n ∈ ℤ`) are pairwise distinct. -/
theorem zsmul_P0_injective : Function.Injective (fun n : ℤ => n • P0) :=
  injective_zsmul_iff_not_isOfFinAddOrder.mpr P0_not_torsion

/-- `E(ℚ)` is infinite. -/
theorem points_infinite : Infinite Pt := Infinite.of_injective _ zsmul_P0_injective

/-- `E(ℚ)` is not finite; in particular its rank is not `0`. -/
theorem not_finite_points : ¬ Finite Pt := not_finite_iff_infinite.mpr points_infinite

/-- The one-element family `P₀` is `ℤ`-linearly independent in `E(ℚ)`. -/
theorem P0_linearIndependent : LinearIndependent ℤ (fun _ : Fin 1 => P0) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_one] at hg
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  by_contra hne
  exact P0_not_torsion (isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨g 0, hne, hg⟩)

/-- `1 ≤ rank_ℤ E(ℚ)`. -/
theorem one_le_rank : 1 ≤ Module.rank ℤ Pt := by
  have h := P0_linearIndependent.cardinal_le_rank
  simpa using h

theorem negY_E (x y : ℚ) : E.toAffine.negY x y = -y := by
  simp only [WeierstrassCurve.Affine.negY, E]
  ring

/-- `2P₀ = (37/9, -172/27)`. -/
theorem two_P0 : P0 + P0 = P2 := by
  have hneg : (6 : ℚ) ≠ E.toAffine.negY 4 6 := by rw [negY_E]; norm_num
  unfold P0 P2
  rw [Point.add_self_of_Y_ne (h₁ := ns_P0) hneg]
  have hs : E.toAffine.slope 4 4 6 6 = 10 / 3 := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hneg, negY_E]
    simp only [E]
    norm_num
  apply some_eq
  · rw [hs]
    simp only [WeierstrassCurve.Affine.addX, E]
    norm_num
  · rw [hs]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, negY_E, E]
    norm_num

/-- `3P₀ = 2P₀ + P₀ = (12388, 1378746)`. -/
theorem three_P0 : P2 + P0 = P3 := by
  have hx : (37 / 9 : ℚ) ≠ 4 := by norm_num
  unfold P0 P2 P3
  rw [Point.add_of_X_ne (h₁ := ns_P2) (h₂ := ns_P0) hx]
  have hs : E.toAffine.slope (37 / 9) 4 (-172 / 27) 6 = -334 / 3 := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    norm_num
  apply some_eq
  · rw [hs]
    simp only [WeierstrassCurve.Affine.addX, E]
    norm_num
  · rw [hs]
    simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, negY_E, E]
    norm_num

/-- `3 • P₀ = (12388, 1378746)`. -/
theorem three_smul_P0 : (3 : ℤ) • P0 = P3 := by
  rw [show (3 : ℤ) • P0 = P0 + P0 + P0 by
        rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_zsmul, add_zsmul, one_zsmul],
    two_P0, three_P0]

/-- OPEN (not proved in this repository): `E(ℚ)` is generated by `P₀`. LMFDB lists `P₀` as a
generator of `E(ℚ) ≅ ℤ`; that is computer data, not a proof. -/
def GeneratedByP0 : Prop := ∀ Q : Pt, ∃ n : ℤ, Q = n • P0

/-- OPEN (not proved in this repository): the Mordell–Weil rank is at most `1`. -/
def RankAtMostOne : Prop := Module.rank ℤ Pt ≤ 1

end EllipticCurve3936b1.MordellWeil
