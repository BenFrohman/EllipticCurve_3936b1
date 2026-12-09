/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Arithmetic core for y² = x³ - x² - 12

Self-contained proofs of the denominator form, the absence of rational
roots, and the resultant identities. These are the arithmetic ingredients
of the torsion argument. The steps that require the group law on
WeierstrassCurve.Affine.Point are not included.
-/

namespace Curve3936b1

theorem nat_cube_eq_sq_imp_pow {u v : ℕ} (hu : 1 ≤ u) (heq : u ^ 3 = v ^ 2) :
    ∃ d : ℕ, 1 ≤ d ∧ u = d ^ 2 ∧ v = d ^ 3 := by
  have hu0 : (u : ℚ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  set q : ℚ := (v : ℚ) / (u : ℚ) with hqdef
  have hq2 : q ^ 2 = (u : ℚ) := by
    rw [hqdef, div_pow]
    have : ((v : ℚ)) ^ 2 = (u : ℚ) ^ 3 := by exact_mod_cast heq.symm
    rw [this]; field_simp
  have hq_den : q.den = 1 := by
    have h1 : (q ^ 2).den = q.den ^ 2 := Rat.den_pow q 2
    rw [hq2, Rat.den_natCast] at h1
    have h2 : q.den ^ 2 = 1 := h1.symm
    exact (pow_eq_one_iff (by norm_num)).1 h2
  have hq_nonneg : 0 ≤ q := div_nonneg (Nat.cast_nonneg v) (Nat.cast_nonneg u)
  have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
  have hqd : q = ((q.num.toNat : ℕ) : ℚ) := by
    have h := Rat.num_div_den q
    rw [hq_den, Nat.cast_one, div_one] at h
    rw [← h]
    have : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnum_nonneg
    exact_mod_cast this.symm
  set d := q.num.toNat
  have hu_eq : u = d ^ 2 := by
    have h : ((d : ℚ)) ^ 2 = (u : ℚ) := by rw [← hqd]; exact hq2
    exact_mod_cast h.symm
  have hv_eq : v = d ^ 3 := by
    have h : ((d : ℚ)) ^ 3 = (v : ℚ) := by
      rw [← hqd, pow_succ, hq2, hqdef]; field_simp
    exact_mod_cast h.symm
  refine ⟨d, ?_, hu_eq, hv_eq⟩
  rcases Nat.eq_zero_or_pos d with h | h
  · rw [h] at hu_eq; omega
  · exact h

theorem cubic_no_int_root (a : ℤ) : a ^ 3 - a ^ 2 - 12 ≠ 0 := by
  intro h
  have hbound : -3 ≤ a ∧ a ≤ 3 := by
    constructor
    · by_contra hlt
      have : a ≤ -4 := by omega
      nlinarith
    · by_contra hgt
      have : 4 ≤ a := by omega
      nlinarith
  have hmem : a ∈ (List.range 7).map (fun n : ℕ => (n : ℤ) - 3) := by
    rw [List.mem_map]
    refine ⟨(a + 3).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega
  have hcheck :
      ((List.range 7).map (fun n : ℕ => (n : ℤ) - 3)).all
        (fun z => decide (z ^ 3 - z ^ 2 - 12 ≠ 0)) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  exact of_decide_eq_true (hcheck a hmem) h

theorem resultant_identity (x : ℤ) :
    (3 * x - 164) * (x ^ 3 - x ^ 2 - 12) +
      (-x ^ 2 + 55 * x - 18) * (3 * x ^ 2 - 2 * x) = 1968 := by
  ring

theorem dup_num_from_deriv (x : ℤ) :
    x ^ 4 + 96 * x - 48 =
      (3 * x ^ 2 - 2 * x) ^ 2 - 4 * (2 * x - 1) * (x ^ 3 - x ^ 2 - 12) := by
  ring


/-- `N(p,q) = p^3 - p^2 q - 12 q^3` is congruent to `p^3` modulo `q`. -/
lemma gcd_cubicN_den (p : ℤ) (q : ℕ) :
    Int.gcd (p ^ 3 - p ^ 2 * (q : ℤ) - 12 * (q : ℤ) ^ 3) (q : ℤ) =
      Int.gcd (p ^ 3) (q : ℤ) := by
  have h : p ^ 3 - p ^ 2 * (q : ℤ) - 12 * (q : ℤ) ^ 3
      = p ^ 3 + (q : ℤ) * (-p ^ 2 - 12 * (q : ℤ) ^ 2) := by ring
  rw [h, Int.gcd_comm, Int.gcd_add_mul_left_right, Int.gcd_comm]

/-- The monic cubic \(t^3-t^2-12\) has no rational root. -/
theorem cubic_no_rat_root (x : ℚ) : x ^ 3 - x ^ 2 - 12 ≠ 0 := by
  intro h0
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt x.den_pos)
  have hclear : (x.num : ℚ) ^ 3 - (x.num : ℚ) ^ 2 * (x.den : ℚ)
      - 12 * (x.den : ℚ) ^ 3 = 0 := by
    have h' : ((x.num : ℚ) / (x.den : ℚ)) ^ 3
        - ((x.num : ℚ) / (x.den : ℚ)) ^ 2 - 12 = 0 := by
      rwa [← hx]
    field_simp [hden0] at h'
    linear_combination h'
  have hint : (x.num : ℤ) ^ 3 - x.num ^ 2 * (x.den : ℤ)
      - 12 * (x.den : ℤ) ^ 3 = 0 := by exact_mod_cast hclear
  have hdiv : (x.den : ℤ) ∣ x.num ^ 3 :=
    ⟨x.num ^ 2 + 12 * (x.den : ℤ) ^ 2, by linear_combination hint⟩
  have hdivN : x.den ∣ x.num.natAbs ^ 3 := by
    have := Int.natAbs_dvd_natAbs.mpr hdiv
    simpa [Int.natAbs_pow, Int.natAbs_natCast] using this
  have hcop : Nat.Coprime (x.num.natAbs ^ 3) x.den := x.reduced.pow_left 3
  have hden1 : x.den = 1 := hcop.symm.eq_one_of_dvd hdivN
  have hinterm : x.num ^ 3 - x.num ^ 2 - 12 = 0 := by
    have : (x.den : ℤ) = 1 := by exact_mod_cast hden1
    simpa [this] using hint
  exact cubic_no_int_root x.num hinterm

/-- If `r^2 q^3 = s^2 N` with `N` coprime to `q` and `r` coprime to `s`, then `s^2 = q^3`. -/
lemma sq_eq_cube_of_cleared {q s : ℕ} {r N : ℤ}
    (heq : (r : ℤ) ^ 2 * (q : ℤ) ^ 3 = (s : ℤ) ^ 2 * N)
    (hNq : Nat.Coprime N.natAbs q) (hrs : Nat.Coprime r.natAbs s) :
    s ^ 2 = q ^ 3 := by
  have hNq' : Nat.Coprime N.natAbs (q ^ 3) := hNq.pow_right 3
  have hq3_dvd : (q : ℤ) ^ 3 ∣ (s : ℤ) ^ 2 * N := ⟨r ^ 2, by linear_combination -heq⟩
  have hq3_dvdN : q ^ 3 ∣ s ^ 2 * N.natAbs := by
    have h' := Int.natAbs_dvd_natAbs.mpr hq3_dvd
    simpa [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] using h'
  have hq3s2 : q ^ 3 ∣ s ^ 2 :=
    Nat.Coprime.dvd_of_dvd_mul_right hNq'.symm hq3_dvdN
  have hs2_dvd : (s : ℤ) ^ 2 ∣ (r : ℤ) ^ 2 * (q : ℤ) ^ 3 := ⟨N, heq⟩
  have hs2_dvdN : s ^ 2 ∣ r.natAbs ^ 2 * q ^ 3 := by
    have h' := Int.natAbs_dvd_natAbs.mpr hs2_dvd
    simpa [Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_mul] using h'
  have hrs' : Nat.Coprime (r.natAbs ^ 2) (s ^ 2) := (hrs.pow_left 2).pow_right 2
  have hs2q3 : s ^ 2 ∣ q ^ 3 := Nat.Coprime.dvd_of_dvd_mul_left hrs'.symm hs2_dvdN
  exact Nat.dvd_antisymm hs2q3 hq3s2

/-- Every rational point on \(y^2 = x^3 - x^2 - 12\) has \(x\)-denominator a square
and \(y\)-denominator a cube. -/
theorem rat_den_square_cube {x y : ℚ} (hcurve : y ^ 2 = x ^ 3 - x ^ 2 - 12) :
    ∃ d : ℕ, 1 ≤ d ∧ x.den = d ^ 2 ∧ y.den = d ^ 3 := by
  have hy0 : y ≠ 0 := by
    intro hy
    have : (0 : ℚ) = x ^ 3 - x ^ 2 - 12 := by rw [← hcurve, hy]; ring
    exact cubic_no_rat_root x this.symm
  have hx : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hy : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
  have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt x.den_pos)
  have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt y.den_pos)
  have hclearr : (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3
      = (y.den : ℚ) ^ 2 * ((x.num : ℚ) ^ 3 - (x.num : ℚ) ^ 2 * (x.den : ℚ)
        - 12 * (x.den : ℚ) ^ 3) := by
    have h' : ((y.num : ℚ) / (y.den : ℚ)) ^ 2
        = ((x.num : ℚ) / (x.den : ℚ)) ^ 3
          - ((x.num : ℚ) / (x.den : ℚ)) ^ 2 - 12 := by
      rwa [← hx, ← hy]
    field_simp [hxd, hyd] at h'
    linear_combination h'
  have heq : (y.num : ℤ) ^ 2 * (x.den : ℤ) ^ 3
      = (y.den : ℤ) ^ 2 * (x.num ^ 3 - x.num ^ 2 * (x.den : ℤ)
        - 12 * (x.den : ℤ) ^ 3) := by exact_mod_cast hclearr
  set N : ℤ := x.num ^ 3 - x.num ^ 2 * (x.den : ℤ) - 12 * (x.den : ℤ) ^ 3
  have hNq : Nat.Coprime N.natAbs x.den := by
    have hg : Int.gcd N (x.den : ℤ) = Int.gcd (x.num ^ 3) (x.den : ℤ) := gcd_cubicN_den _ _
    have hg1 : Int.gcd (x.num ^ 3) (x.den : ℤ) = 1 := by
      rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
      exact (x.reduced.pow_left 3).gcd_eq_one
    have : Int.gcd N (x.den : ℤ) = 1 := by rw [hg, hg1]
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] at this
    exact Nat.coprime_iff_gcd_eq_one.mpr this
  have hss : y.den ^ 2 = x.den ^ 3 :=
    sq_eq_cube_of_cleared (r := y.num) (N := N) (q := x.den) (s := y.den)
      (by simpa [N] using heq) hNq y.reduced
  have hqpos : 1 ≤ x.den := x.den_pos
  obtain ⟨d, hd1, hqd, hsd⟩ := nat_cube_eq_sq_imp_pow (u := x.den) (v := y.den) hqpos hss.symm
  exact ⟨d, hd1, hqd, hsd⟩

end Curve3936b1
