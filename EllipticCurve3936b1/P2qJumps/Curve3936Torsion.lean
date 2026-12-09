/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Coprime.Lemmas
import EllipticCurve3936b1.Curve3936b1.ArithmeticCore

/-!
# P2qJumps.Curve3936Torsion

Machine-checked Lean 4 module.
-/

namespace P2qJumps.Curve3936Torsion

def E : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := -1
  a₃ := 0
  a₄ := 0
  a₆ := -12

theorem E_disc : E.Δ = -62976 := by
  simp [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

theorem resultant_identity (x : ℤ) :
    (3 * x - 164) * (x ^ 3 - x ^ 2 - 12) + (-x ^ 2 + 55 * x - 18) * (3 * x ^ 2 - 2 * x) = 1968 := by
  ring

/-- No rational roots of the cubic, so no rational 2-torsion. -/
theorem cubic_no_rat_root (x : ℚ) : x ^ 3 - x ^ 2 - 12 ≠ 0 :=
  Curve3936b1.cubic_no_rat_root x

/-- Monomial bound: `|a ^ i * u ^ j| ≤ M ^ (i + j)` when `|a|, |u| ≤ M`. -/
theorem abs_monomial_le {a u M : ℤ} (ha : |a| ≤ M) (hu : |u| ≤ M) (i j : ℕ) :
    |a ^ i * u ^ j| ≤ M ^ (i + j) := by
  have hM : 0 ≤ M := le_trans (abs_nonneg a) ha
  rw [abs_mul, abs_pow, abs_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _) (pow_le_pow_left₀ (abs_nonneg _) hu _)
    (by positivity) (pow_nonneg hM _)

/-- Integer core of the doubling height bound. `F/G` is the doubled `x`-coordinate of a point
with `x = a/u` in lowest terms, and `N/D` is that value in lowest terms. -/
theorem dup_height_core {a u N D : ℤ} (hu : 0 < u) (hab : IsCoprime a u) (hD : 0 < D)
    (hND : IsCoprime N D)
    (hG : 4 * u * (a ^ 3 - a ^ 2 * u - 12 * u ^ 3) ≠ 0)
    (hrel : N * (4 * u * (a ^ 3 - a ^ 2 * u - 12 * u ^ 3)) =
      (a ^ 4 + 96 * a * u ^ 3 - 48 * u ^ 4) * D) :
    (max |a| u) ^ 4 ≤ max |N| D * (2 ^ 38 * 1968 ^ 2) := by
  set F := a ^ 4 + 96 * a * u ^ 3 - 48 * u ^ 4 with hF
  set G := 4 * u * (a ^ 3 - a ^ 2 * u - 12 * u ^ 3) with hGdef
  -- `D ∣ G`, so `G = D * k` and `F = N * k`.
  have hDG : D ∣ G := by
    have h1 : D ∣ N * G := ⟨F, by rw [hrel]; ring⟩
    exact hND.symm.dvd_of_dvd_mul_left h1
  obtain ⟨k, hk⟩ := hDG
  have hFk : F = N * k := by
    have h1 : (N * k) * D = F * D := by rw [← hrel, hk]; ring
    exact (mul_right_cancel₀ hD.ne' h1).symm
  have hk0 : k ≠ 0 := by rintro rfl; exact hG (by rw [hk, mul_zero])
  -- Sylvester identities.
  have hs1 : (-12 * a ^ 2 * u + 8 * a * u ^ 2 + 4 * u ^ 3) * F +
      (3 * a ^ 3 + a ^ 2 * u + 324 * u ^ 3) * G = -15744 * u ^ 7 := by rw [hF, hGdef]; ring
  have hs2 : (82 * a ^ 3 - 60 * a ^ 2 * u + 12 * a * u ^ 2 - 864 * u ^ 3) * F +
      (15 * a ^ 3 + 12 * a ^ 2 * u - 1740 * a * u ^ 2 + 864 * u ^ 3) * G = 82 * a ^ 7 := by
    rw [hF, hGdef]; ring
  -- `k ∣ 15744 * 82`.
  have hkR : k ∣ 1291008 := by
    obtain ⟨s, t, hst⟩ := (hab.pow (m := 7) (n := 7))
    have hk1 : k ∣ 82 * a ^ 7 := by
      rw [← hs2, hFk, hk]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left k N) _) (dvd_mul_of_dvd_right (dvd_mul_left k D) _)
    have hk2 : k ∣ -15744 * u ^ 7 := by
      rw [← hs1, hFk, hk]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_left k N) _) (dvd_mul_of_dvd_right (dvd_mul_left k D) _)
    have : (1291008 : ℤ) = 15744 * s * (82 * a ^ 7) - 82 * t * (-15744 * u ^ 7) := by
      linear_combination (-1291008 : ℤ) * hst
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hk1 _) (dvd_mul_of_dvd_right hk2 _)
  have hkle : |k| ≤ 1291008 := by
    have := Int.le_of_dvd (by norm_num) ((abs_dvd k _).2 hkR)
    exact this
  -- Height bookkeeping.
  set H := max |N| D with hHdef
  set M := max |a| u with hMdef
  have hH1 : 1 ≤ H := le_trans (by omega) (le_max_right |N| D)
  have hNH : |N| ≤ H := le_max_left _ _
  have hDH : D ≤ H := le_max_right _ _
  have haM : |a| ≤ M := le_max_left _ _
  have huM : |u| ≤ M := by rw [abs_of_pos hu]; exact le_max_right _ _
  have hM1 : 1 ≤ M := le_trans (by omega) (le_max_right |a| u)
  have hM3 : 0 < M ^ 3 := by positivity
  have hFb : |F| ≤ H * 1291008 := by
    rw [hFk, abs_mul]
    exact mul_le_mul hNH hkle (abs_nonneg _) (by omega)
  have hGb : |G| ≤ H * 1291008 := by
    rw [hk, abs_mul, abs_of_pos hD]
    exact mul_le_mul hDH hkle (abs_nonneg _) (by omega)
  have mb := fun i j => abs_le.mp (abs_monomial_le haM huM i j)
  have m30 := mb 3 0; have m21 := mb 2 1; have m12 := mb 1 2; have m03 := mb 0 3
  simp only [pow_zero, mul_one, one_mul, pow_one] at m30 m21 m12 m03
  norm_num at m30 m21 m12 m03
  obtain ⟨m30a, m30b⟩ := m30
  obtain ⟨m21a, m21b⟩ := m21
  obtain ⟨m12a, m12b⟩ := m12
  obtain ⟨m03a, m03b⟩ := m03
  have hM4 : 0 ≤ M ^ 4 := by positivity
  rcases le_total u |a| with hcase | hcase
  · -- `M = |a|`: use the `a ^ 7` identity.
    have hMa : M = |a| := max_eq_left hcase
    have hP : |82 * a ^ 3 - 60 * a ^ 2 * u + 12 * a * u ^ 2 - 864 * u ^ 3| ≤ 1018 * M ^ 3 := by
      rw [abs_le]; constructor <;> linarith
    have hQ : |15 * a ^ 3 + 12 * a ^ 2 * u - 1740 * a * u ^ 2 + 864 * u ^ 3| ≤ 2631 * M ^ 3 := by
      rw [abs_le]; constructor <;> linarith
    have h7 : 82 * M ^ 7 ≤ (1018 * M ^ 3) * (H * 1291008) + (2631 * M ^ 3) * (H * 1291008) := by
      have e : 82 * M ^ 7 = |82 * a ^ 7| := by rw [abs_mul, abs_pow, hMa]; norm_num
      rw [e, ← hs2]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
        exact mul_le_mul (by assumption) (by assumption) (abs_nonneg _) (by positivity)
    have h7' : M ^ 3 * (82 * M ^ 4) ≤ M ^ 3 * (3649 * 1291008 * H) := by
      have e1 : M ^ 3 * (82 * M ^ 4) = 82 * M ^ 7 := by ring
      have e2 : M ^ 3 * (3649 * 1291008 * H) =
          (1018 * M ^ 3) * (H * 1291008) + (2631 * M ^ 3) * (H * 1291008) := by ring
      rw [e1, e2]; exact h7
    have h4 := le_of_mul_le_mul_left h7' hM3
    linarith
  · -- `M = u`: use the `u ^ 7` identity.
    have hMu : M = u := max_eq_right hcase
    have hP : |-12 * a ^ 2 * u + 8 * a * u ^ 2 + 4 * u ^ 3| ≤ 24 * M ^ 3 := by
      rw [abs_le]; constructor <;> linarith
    have hQ : |3 * a ^ 3 + a ^ 2 * u + 324 * u ^ 3| ≤ 328 * M ^ 3 := by
      rw [abs_le]; constructor <;> linarith
    have h7 : 15744 * M ^ 7 ≤ (24 * M ^ 3) * (H * 1291008) + (328 * M ^ 3) * (H * 1291008) := by
      have e : 15744 * M ^ 7 = |-15744 * u ^ 7| := by
        rw [abs_mul, abs_pow, hMu, abs_of_pos hu]; norm_num
      rw [e, ← hs1]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_) <;> rw [abs_mul] <;>
        exact mul_le_mul (by assumption) (by assumption) (abs_nonneg _) (by positivity)
    have h7' : M ^ 3 * (15744 * M ^ 4) ≤ M ^ 3 * (352 * 1291008 * H) := by
      have e1 : M ^ 3 * (15744 * M ^ 4) = 15744 * M ^ 7 := by ring
      have e2 : M ^ 3 * (352 * 1291008 * H) =
          (24 * M ^ 3) * (H * 1291008) + (328 * M ^ 3) * (H * 1291008) := by ring
      rw [e1, e2]; exact h7
    have h4 := le_of_mul_le_mul_left h7' hM3
    linarith

/-- Rational form of the doubling height bound, with `x = a/u` in lowest terms. -/
theorem dup_height_of_num_den {x y : ℚ} {a u : ℤ} (hu : 0 < u) (hab : IsCoprime a u)
    (hx : x = (a : ℚ) / (u : ℚ)) (hcurve : y ^ 2 = x ^ 3 - x ^ 2 - 12)
    (hcub : x ^ 3 - x ^ 2 - 12 ≠ 0) :
    (max |a| u) ^ 4 ≤ max |((x ^ 4 + 96 * x - 48) / (4 * y ^ 2)).num|
      (((x ^ 4 + 96 * x - 48) / (4 * y ^ 2)).den : ℤ) * (2 ^ 38 * 1968 ^ 2) := by
  subst hx
  set q := (((a : ℚ) / u) ^ 4 + 96 * ((a : ℚ) / u) - 48) / (4 * y ^ 2) with hqdef
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have e : ((a ^ 3 - a ^ 2 * u - 12 * u ^ 3 : ℤ) : ℚ) =
      (((a : ℚ) / u) ^ 3 - ((a : ℚ) / u) ^ 2 - 12) * (u : ℚ) ^ 3 := by
    push_cast; field_simp
  have hc0 : ((a ^ 3 - a ^ 2 * u - 12 * u ^ 3 : ℤ) : ℚ) ≠ 0 := by
    rw [e]; exact mul_ne_zero hcub (pow_ne_zero _ huq)
  have hG : 4 * u * (a ^ 3 - a ^ 2 * u - 12 * u ^ 3) ≠ 0 := by
    have hc0' : a ^ 3 - a ^ 2 * u - 12 * u ^ 3 ≠ 0 := by exact_mod_cast hc0
    exact mul_ne_zero (mul_ne_zero (by norm_num) hu.ne') hc0'
  have hGq : ((4 * u * (a ^ 3 - a ^ 2 * u - 12 * u ^ 3) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hG
  have hqFG : q = ((a ^ 4 + 96 * a * u ^ 3 - 48 * u ^ 4 : ℤ) : ℚ) /
      ((4 * u * (a ^ 3 - a ^ 2 * u - 12 * u ^ 3) : ℤ) : ℚ) := by
    have hy2 : 4 * y ^ 2 = ((4 * u * (a ^ 3 - a ^ 2 * u - 12 * u ^ 3) : ℤ) : ℚ) / (u : ℚ) ^ 4 := by
      rw [hcurve]; push_cast; field_simp
    rw [hqdef, hy2, div_div_eq_mul_div]
    push_cast
    field_simp
  have hD : (0 : ℤ) < (q.den : ℤ) := Int.natCast_pos.mpr q.den_pos
  have hND : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd] using q.reduced
  have hrel : q.num * (4 * u * (a ^ 3 - a ^ 2 * u - 12 * u ^ 3)) =
      (a ^ 4 + 96 * a * u ^ 3 - 48 * u ^ 4) * (q.den : ℤ) := by
    have hDq : (((q.den : ℤ)) : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have h1 : (q.num : ℚ) / ((q.den : ℤ) : ℚ) = ((a ^ 4 + 96 * a * u ^ 3 - 48 * u ^ 4 : ℤ) : ℚ) /
        ((4 * u * (a ^ 3 - a ^ 2 * u - 12 * u ^ 3) : ℤ) : ℚ) := by
      rw [← hqFG]; simpa using (Rat.num_div_den q)
    rw [div_eq_div_iff hDq hGq] at h1
    exact_mod_cast h1
  exact dup_height_core hu hab hD hND hG hrel

/-- Multiplicative height growth under doubling. -/
theorem mulHeight_two_nsmul_ge {x y : ℚ} (hns : E.toAffine.Nonsingular x y) :
    (max x.num.natAbs x.den) ^ 4 ≤ max ((x ^ 4 + 96 * x - 48) / (4 * y ^ 2)).num.natAbs
      ((x ^ 4 + 96 * x - 48) / (4 * y ^ 2)).den * (2 ^ 38 * 1968 ^ 2) := by
  have hcurve : y ^ 2 = x ^ 3 - x ^ 2 - 12 := by
    have h := hns.1
    rw [WeierstrassCurve.Affine.equation_iff] at h
    simp [E] at h
    linear_combination h
  have hu : (0 : ℤ) < (x.den : ℤ) := Int.natCast_pos.mpr x.den_pos
  have hab : IsCoprime x.num (x.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd] using x.reduced
  have hx : x = ((x.num : ℚ)) / (((x.den : ℤ)) : ℚ) := by simpa using (Rat.num_div_den x).symm
  have h := dup_height_of_num_den hu hab hx hcurve (cubic_no_rat_root x)
  zify
  simpa [Nat.cast_max, Int.natCast_natAbs] using h

/-
Trivial torsion `E(ℚ)_tors = {O}` is not proved in this file. It is proved in
`P2qJumps.Curve3936TorsionTrivial.torsion_trivial`, with a sharper doubling-height constant
(`P2qJumps.Curve3936DupHeight`), not by this file's constant `2 ^ 38 * 1968 ^ 2` and not by a
totient bound.
-/

end P2qJumps.Curve3936Torsion
