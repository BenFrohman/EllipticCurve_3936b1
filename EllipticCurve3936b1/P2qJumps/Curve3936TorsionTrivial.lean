/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve3936b1.P2qJumps.Curve3936DupHeight
import EllipticCurve3936b1.P2qJumps.Curve3936Box
import EllipticCurve3936b1.Curve3936b1.DenominatorGrowth
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement

/-!
# P2qJumps.Curve3936TorsionTrivial

`E(ℚ)_tors = {O}` for `E : y² = x³ - x² - 12` (LMFDB 3936.b1), on Mathlib's group law
`WeierstrassCurve.Affine.Point`:

`torsion_trivial (P : E.toAffine.Point) (hP : IsOfFinAddOrder P) : P = 0`.

Route (no Nagell–Lutz, no formal group): the `x`-coordinate of `2P` is
`dupX x = (x⁴ + 96x - 48) / (4 (x³ - x² - 12))` (`double_step`, from Mathlib's `add_self_of_Y_ne`),
and `max |x.num| x.den` satisfies `H(x)⁴ ≤ 57450000 · H(2P)`
(`Curve3936DupHeight.mulHeight_two_nsmul_ge_sharp`). On the finite set `T` of nonzero multiples of
a torsion point, which is closed under doubling, a point of maximal height has `H³ ≤ 57450000`,
so `H ≤ 385` on `T`. The finite box `Curve3936Box.box_points` leaves only `x = 4` and `x = 37/9`,
and `dupX 4 = 37/9`, `dupX (37/9) = 4148641/1065024` has height `4148641 > 385`: contradiction.
-/

namespace P2qJumps.Curve3936TorsionTrivial

open WeierstrassCurve WeierstrassCurve.Affine P2qJumps.Curve3936Torsion

/-- Points of `E` over `ℚ`, in Mathlib's affine coordinates. -/
abbrev Pt : Type := E.toAffine.Point

/-- The `x`-coordinate of `2P` as a function of the `x`-coordinate of `P`. -/
def dupX (x : ℚ) : ℚ := (x ^ 4 + 96 * x - 48) / (4 * (x ^ 3 - x ^ 2 - 12))

theorem curve_eq {x y : ℚ} (h : E.toAffine.Nonsingular x y) : y ^ 2 = x ^ 3 - x ^ 2 - 12 := by
  have h1 := h.1
  rw [WeierstrassCurve.Affine.equation_iff] at h1
  simp [E] at h1
  linear_combination h1

theorem y_ne_zero {x y : ℚ} (h : E.toAffine.Nonsingular x y) : y ≠ 0 := by
  intro hy
  have h1 := curve_eq h
  rw [hy] at h1
  exact cubic_no_rat_root x (by linarith)

/-- Doubling a point of `E` gives a point with `x`-coordinate `dupX x`. -/
theorem double_step {x y : ℚ} (h : E.toAffine.Nonsingular x y) :
    ∃ (y' : ℚ) (h' : E.toAffine.Nonsingular (dupX x) y'),
      (Point.some h : Pt) + Point.some h = Point.some h' := by
  have hy0 := y_ne_zero h
  have hcurve := curve_eq h
  have hneg : y ≠ E.toAffine.negY x y := by
    intro hh
    apply hy0
    simp only [WeierstrassCurve.Affine.negY, E] at hh
    linarith
  have hadd := Point.add_self_of_Y_ne (h₁ := h) hneg
  obtain ⟨x', y', h', hx', hP⟩ : ∃ (x' y' : ℚ) (h' : E.toAffine.Nonsingular x' y'), x' = dupX x ∧
      (Point.some h : Pt) + Point.some h = Point.some h' := by
    refine ⟨_, _, _, ?_, hadd⟩
    have hs : E.toAffine.slope x x y y = (3 * x ^ 2 - 2 * x) / (2 * y) := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hneg]
      simp only [WeierstrassCurve.Affine.negY, E]
      congr 1 <;> ring
    rw [WeierstrassCurve.Affine.addX, hs]
    have hf := Curve3936b1.DenominatorGrowth.doubling_x_formula hcurve hy0
    have h4 : 4 * (x ^ 3 - x ^ 2 - 12) = 4 * y ^ 2 := by rw [hcurve]
    simp only [dupX, h4, E]
    rw [← hf]
    ring
  subst hx'
  exact ⟨y', h', hP⟩

/-- `x`-coordinate of a point (`0` for the point at infinity). -/
def xcoord : Pt → ℚ
  | .zero => 0
  | @Point.some _ _ _ x _ _ => x

/-- Naive height of the `x`-coordinate. -/
def hq (Q : Pt) : ℕ := max (xcoord Q).num.natAbs (xcoord Q).den

theorem hq_pos (Q : Pt) : 1 ≤ hq Q :=
  le_trans (Nat.succ_le_of_lt (xcoord Q).den_pos) (le_max_right _ _)

/-- Doubling a nonzero point: nonzero, `x`-coordinate `dupX`, and the height inequality. -/
theorem double_facts (Q : Pt) (hQ : Q ≠ 0) :
    Q + Q ≠ 0 ∧ xcoord (Q + Q) = dupX (xcoord Q) ∧ (hq Q) ^ 4 ≤ hq (Q + Q) * 57450000 := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some h =>
    rename_i x y
    obtain ⟨y', h', hP⟩ := double_step h
    rw [hP]
    refine ⟨(fun h0 => by cases h0), rfl, ?_⟩
    have hb := P2qJumps.Curve3936DupHeight.mulHeight_two_nsmul_ge_sharp h
    have he : (x ^ 4 + 96 * x - 48) / (4 * y ^ 2) = dupX x := by
      rw [curve_eq h]; rfl
    rw [he] at hb
    exact hb

/-- A nonzero point of height at most `385` has `x = 4` or `x = 37/9`. -/
theorem box_x (Q : Pt) (hQ : Q ≠ 0) (hh : hq Q ≤ 385) : xcoord Q = 4 ∨ xcoord Q = 37 / 9 := by
  cases Q with
  | zero => exact absurd rfl hQ
  | some h =>
    rename_i x y
    change x = 4 ∨ x = 37 / 9
    have hcurve := curve_eq h
    obtain ⟨d, hd1, hxd, hyd⟩ := Curve3936b1.rat_den_square_cube hcurve
    change max x.num.natAbs x.den ≤ 385 at hh
    have hnum : x.num.natAbs ≤ 385 := le_trans (le_max_left _ _) hh
    have hden : x.den ≤ 385 := le_trans (le_max_right _ _) hh
    have hd19 : d ≤ 19 := by
      by_contra hc
      push_neg at hc
      have : 20 * 20 ≤ d * d := Nat.mul_le_mul hc hc
      rw [hxd] at hden
      nlinarith
    -- cleared equation `s² = a³ - a²d² - 12d⁶`
    have hxq : x = (x.num : ℚ) / ((d ^ 2 : ℕ) : ℚ) := by
      rw [← hxd]; exact (Rat.num_div_den x).symm
    have hyq : y = (y.num : ℚ) / ((d ^ 3 : ℕ) : ℚ) := by
      rw [← hyd]; exact (Rat.num_div_den y).symm
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hclear : (y.num : ℚ) ^ 2 = (x.num : ℚ) ^ 3 - (x.num : ℚ) ^ 2 * (d : ℚ) ^ 2 - 12 * (d : ℚ) ^ 6 := by
      rw [hxq, hyq] at hcurve
      push_cast at hcurve
      field_simp at hcurve
      linear_combination hcurve
    have hclearZ : y.num ^ 2 = x.num ^ 3 - x.num ^ 2 * (d : ℤ) ^ 2 - 12 * (d : ℤ) ^ 6 := by
      exact_mod_cast hclear
    have hpos : (d : ℤ) ^ 2 < x.num := by
      by_contra hc
      push_neg at hc
      have hd6 : (0 : ℤ) < (d : ℤ) ^ 6 := by positivity
      nlinarith [sq_nonneg y.num, sq_nonneg x.num, mul_nonneg (sq_nonneg x.num) (sub_nonneg.2 hc)]
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ x.num by nlinarith [sq_nonneg (d : ℤ)])
    have hanat : a ≤ 385 := by
      have : x.num.natAbs = a := by rw [ha]; rfl
      omega
    have hadn : d ^ 2 < a := by
      have : (d : ℤ) ^ 2 < (a : ℤ) := by rw [← ha]; exact hpos
      exact_mod_cast this
    have hcop : Nat.Coprime a d := by
      have h1 := x.reduced
      rw [hxd] at h1
      have : x.num.natAbs = a := by rw [ha]; rfl
      rw [this] at h1
      exact Nat.Coprime.coprime_dvd_right (dvd_pow_self d two_ne_zero) h1
    have hsq : ∃ s : ℤ, s * s = (a : ℤ) ^ 3 - (a : ℤ) ^ 2 * (d : ℤ) ^ 2 - 12 * (d : ℤ) ^ 6 := by
      refine ⟨y.num, ?_⟩
      rw [← ha, ← hclearZ]; ring
    rcases P2qJumps.Curve3936Box.box_points d a hd1 hd19 hadn hanat hsq hcop with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      rw [hxq, ha]; norm_num
    · right
      rw [hxq, ha]; norm_num

theorem dupX_four : dupX 4 = 37 / 9 := by norm_num [dupX]

theorem dupX_box : dupX (37 / 9) = 4148641 / 1065024 := by norm_num [dupX]

theorem height_dupX_box : 385 < max (dupX (37 / 9)).num.natAbs (dupX (37 / 9)).den := by
  rw [dupX_box]
  decide +kernel

/-- **`E(ℚ)_tors = {O}`** for `y² = x³ - x² - 12` (LMFDB 3936.b1): every point of finite order of
Mathlib's `WeierstrassCurve.Affine.Point` group is the point at infinity. -/
theorem torsion_trivial (P : Pt) (hP : IsOfFinAddOrder P) : P = 0 := by
  classical
  by_contra hP0
  have hm : 0 < addOrderOf P := hP.addOrderOf_pos
  let T : Finset Pt := ((Finset.range (addOrderOf P)).image fun n : ℕ => n • P).filter (· ≠ 0)
  have memT : ∀ Q, Q ∈ T ↔ (∃ n, n < addOrderOf P ∧ n • P = Q) ∧ Q ≠ 0 := by
    intro Q
    simp [T]
  have hPT : P ∈ T := by
    refine (memT P).2 ⟨⟨1, ?_, one_nsmul P⟩, hP0⟩
    by_contra hc
    have h1 : addOrderOf P = 1 := by omega
    exact hP0 (AddMonoid.addOrderOf_eq_one_iff.1 h1)
  have hdbl : ∀ Q ∈ T, Q + Q ∈ T := by
    intro Q hQ
    rcases (memT Q).1 hQ with ⟨⟨n, hn, hnQ⟩, hne⟩
    refine (memT _).2 ⟨⟨(n + n) % addOrderOf P, Nat.mod_lt _ hm, ?_⟩, (double_facts Q hne).1⟩
    rw [mod_addOrderOf_nsmul, add_nsmul, hnQ]
  have hne : ∀ Q ∈ T, Q ≠ 0 := fun Q hQ => ((memT Q).1 hQ).2
  obtain ⟨Qm, hQm, hmax⟩ := Finset.exists_max_image T hq ⟨P, hPT⟩
  have hbound : hq Qm ≤ 385 := by
    obtain ⟨-, -, h4⟩ := double_facts Qm (hne Qm hQm)
    have h2 : hq (Qm + Qm) ≤ hq Qm := hmax _ (hdbl _ hQm)
    have h5 : hq Qm ^ 4 ≤ hq Qm * 57450000 :=
      le_trans h4 (Nat.mul_le_mul_right _ h2)
    have h6 : hq Qm ^ 3 ≤ 57450000 := by
      have h7 : hq Qm * hq Qm ^ 3 ≤ hq Qm * 57450000 := by
        calc hq Qm * hq Qm ^ 3 = hq Qm ^ 4 := by ring
          _ ≤ _ := h5
      exact Nat.le_of_mul_le_mul_left h7 (hq_pos Qm)
    by_contra hc
    push_neg at hc
    have h8 : 386 ^ 3 ≤ hq Qm ^ 3 := Nat.pow_le_pow_left hc 3
    omega
  have hall : ∀ Q ∈ T, hq Q ≤ 385 := fun Q hQ => le_trans (hmax Q hQ) hbound
  -- no point of `T` has `x = 37/9`
  have h37 : ∀ Q ∈ T, xcoord Q ≠ 37 / 9 := by
    intro Q hQ hx
    have h1 := hall _ (hdbl Q hQ)
    have h2 := (double_facts Q (hne Q hQ)).2.1
    unfold hq at h1
    rw [h2, hx] at h1
    exact absurd h1 (not_le.2 height_dupX_box)
  rcases box_x P hP0 (hall P hPT) with h4 | h37'
  · -- `x = 4`: then `2P ∈ T` has `x = 37/9`.
    apply h37 (P + P) (hdbl P hPT)
    rw [(double_facts P hP0).2.1, h4, dupX_four]
  · exact h37 P hPT h37'

end P2qJumps.Curve3936TorsionTrivial
