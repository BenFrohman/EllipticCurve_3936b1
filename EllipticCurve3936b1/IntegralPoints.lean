/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve3936b1.P2qJumps.Curve3936Finite
import EllipticCurve3936b1.Curve3936b1.HeightBoxSquares

/-!
# EllipticCurve3936b1.IntegralPoints

Integral points of `E : y² = x³ - x² - 12` (LMFDB 3936.b1).

Kernel-checked here:
* `on_curve`: `(4, ±6)` and `(12388, ±1378746)` are integral points;
* `integral_points_below`: every integral point with `x < 20000` is one of these four. The search is
  a kernel table (`decide +kernel`, no `native_decide`) over `0 ≤ x < 20000`: each non-square value
  `x³ - x² - 12` is certified by a root `r` with `r² < value < (r + 1)²`;
* `complete_of_bound`: the complete list follows from the (OPEN) bound `IntegralXBound`.

The divisor-table results `P2qJumps.Curve3936.integral_point_y_dvd_1968` (only `(4, ±6)` have
`y ∣ 1968`) and `P2qJumps.Curve3936.no_point_integral_doubling` (no integral point has an integral
double) are taken unchanged from `BenFrohman/p2q-jumps-lean`.

Not proved (named, `OPEN`): `IntegralPointsComplete`, i.e. that there is no integral point with
`x ≥ 20000`. A proof needs a bound from linear forms in elliptic logarithms (Baker–David) and a
reduction step, which are not formalized.
-/

namespace EllipticCurve3936b1.IntegralPoints

open Curve3936b1.HeightBoxSquares (sqrtSearch not_square_between)

/-- The four integral points are on the curve. -/
theorem on_curve :
    (6 : ℤ) ^ 2 = 4 ^ 3 - 4 ^ 2 - 12 ∧ (-6 : ℤ) ^ 2 = 4 ^ 3 - 4 ^ 2 - 12 ∧
    (1378746 : ℤ) ^ 2 = 12388 ^ 3 - 12388 ^ 2 - 12 ∧
    (-1378746 : ℤ) ^ 2 = 12388 ^ 3 - 12388 ^ 2 - 12 := by
  norm_num

/-- `x³ - x² - 12` at a natural number `n ≥ 3`, in `ℕ` (truncated subtraction below `3`). -/
def valN (n : ℕ) : ℕ := n ^ 3 - n ^ 2 - 12

/-- Candidate floor square root (witness only; its correctness is not used). -/
def rtN (n : ℕ) : ℕ := sqrtSearch 24 0 4194304 (valN n)

/-- One table entry: `n < 3`, or `n ∈ {4, 12388}`, or `valN n` lies strictly between `rtN n ^ 2`
and `(rtN n + 1) ^ 2`. -/
def ptOk (n : ℕ) : Bool :=
  decide (n < 3) || n == 4 || n == 12388 ||
    (decide (rtN n * rtN n < valN n) && decide (valN n < (rtN n + 1) * (rtN n + 1)))

/-- Block `k` of the table: `1000 k ≤ n < 1000 (k + 1)`. -/
def chunkOk (k : ℕ) : Bool := (List.range 1000).all fun i => ptOk (1000 * k + i)

/-! The twenty blocks, each evaluated by the kernel (`decide +kernel`, no `native_decide`). -/

theorem chunk_0 : chunkOk 0 = true := by decide +kernel
theorem chunk_1 : chunkOk 1 = true := by decide +kernel
theorem chunk_2 : chunkOk 2 = true := by decide +kernel
theorem chunk_3 : chunkOk 3 = true := by decide +kernel
theorem chunk_4 : chunkOk 4 = true := by decide +kernel
theorem chunk_5 : chunkOk 5 = true := by decide +kernel
theorem chunk_6 : chunkOk 6 = true := by decide +kernel
theorem chunk_7 : chunkOk 7 = true := by decide +kernel
theorem chunk_8 : chunkOk 8 = true := by decide +kernel
theorem chunk_9 : chunkOk 9 = true := by decide +kernel
theorem chunk_10 : chunkOk 10 = true := by decide +kernel
theorem chunk_11 : chunkOk 11 = true := by decide +kernel
theorem chunk_12 : chunkOk 12 = true := by decide +kernel
theorem chunk_13 : chunkOk 13 = true := by decide +kernel
theorem chunk_14 : chunkOk 14 = true := by decide +kernel
theorem chunk_15 : chunkOk 15 = true := by decide +kernel
theorem chunk_16 : chunkOk 16 = true := by decide +kernel
theorem chunk_17 : chunkOk 17 = true := by decide +kernel
theorem chunk_18 : chunkOk 18 = true := by decide +kernel
theorem chunk_19 : chunkOk 19 = true := by decide +kernel

theorem chunkOk_lt : ∀ k : ℕ, k < 20 → chunkOk k = true
  | 0, _ => chunk_0
  | 1, _ => chunk_1
  | 2, _ => chunk_2
  | 3, _ => chunk_3
  | 4, _ => chunk_4
  | 5, _ => chunk_5
  | 6, _ => chunk_6
  | 7, _ => chunk_7
  | 8, _ => chunk_8
  | 9, _ => chunk_9
  | 10, _ => chunk_10
  | 11, _ => chunk_11
  | 12, _ => chunk_12
  | 13, _ => chunk_13
  | 14, _ => chunk_14
  | 15, _ => chunk_15
  | 16, _ => chunk_16
  | 17, _ => chunk_17
  | 18, _ => chunk_18
  | 19, _ => chunk_19
  | k + 20, h => absurd h (by omega)

theorem ptOk_lt (n : ℕ) (hn : n < 20000) : ptOk n = true := by
  have h := chunkOk_lt (n / 1000) (by omega)
  simp only [chunkOk, List.all_eq_true, List.mem_range] at h
  have h' := h (n % 1000) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at h'

theorem x_of_ptOk (n : ℕ) (h : ptOk n = true) (hn : 3 ≤ n) (t : ℕ) (ht : t * t = valN n) :
    n = 4 ∨ n = 12388 := by
  unfold ptOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | ⟨h1, h2⟩
  · omega
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    rcases Nat.lt_or_ge (rtN n) t with hlt | hge
    · have := Nat.mul_self_le_mul_self (show rtN n + 1 ≤ t by omega)
      omega
    · have := Nat.mul_self_le_mul_self hge
      omega

/-- Every integral point of `y² = x³ - x² - 12` with `x < 20000` is `(4, ±6)` or
`(12388, ±1378746)`. -/
theorem integral_points_below (x y : ℤ) (h : y ^ 2 = x ^ 3 - x ^ 2 - 12) (hx : x < 20000) :
    (x = 4 ∧ (y = 6 ∨ y = -6)) ∨ (x = 12388 ∧ (y = 1378746 ∨ y = -1378746)) := by
  have h3 : 3 ≤ x := by
    by_contra hc
    push_neg at hc
    rcases (show x ≤ 1 ∨ x = 2 by omega) with h1 | h2
    · nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg x) (show (0 : ℤ) ≤ 1 - x by linarith)]
    · subst h2
      nlinarith [sq_nonneg y]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ x by omega)
  have hn : n < 20000 := by omega
  have hn3 : 3 ≤ n := by omega
  have hZ : ((y.natAbs * y.natAbs + (n ^ 2 + 12) : ℕ) : ℤ) = ((n ^ 3 : ℕ) : ℤ) := by
    have h2 := Int.natAbs_sq y
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linear_combination h2 + h
  have hN : y.natAbs * y.natAbs + (n ^ 2 + 12) = n ^ 3 := by exact_mod_cast hZ
  have hs : y.natAbs * y.natAbs = valN n := by
    unfold valN
    rw [Nat.sub_sub]
    exact (Nat.sub_eq_of_eq_add hN.symm).symm
  rcases x_of_ptOk n (ptOk_lt n hn) hn3 _ hs with rfl | rfl
  · left
    refine ⟨by norm_num, ?_⟩
    push_cast at h
    have h0 : (y - 6) * (y + 6) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h0 with h1 | h1
    · left; linarith
    · right; linarith
  · right
    refine ⟨by norm_num, ?_⟩
    push_cast at h
    have h0 : (y - 1378746) * (y + 1378746) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h0 with h1 | h1
    · left; linarith
    · right; linarith

/-- OPEN (not proved in this repository): every integral point has `x < 20000`. -/
def IntegralXBound : Prop := ∀ x y : ℤ, y ^ 2 = x ^ 3 - x ^ 2 - 12 → x < 20000

/-- OPEN (not proved in this repository): the integral points of 3936.b1 are exactly
`(4, ±6)` and `(12388, ±1378746)`. LMFDB lists these `x`-coordinates; that is computer data, not
a proof. -/
def IntegralPointsComplete : Prop :=
  ∀ x y : ℤ, y ^ 2 = x ^ 3 - x ^ 2 - 12 →
    (x = 4 ∧ (y = 6 ∨ y = -6)) ∨ (x = 12388 ∧ (y = 1378746 ∨ y = -1378746))

/-- Conditional: the bound `IntegralXBound` (an explicit hypothesis) gives the complete list. -/
theorem complete_of_bound (hB : IntegralXBound) : IntegralPointsComplete :=
  fun x y h => integral_points_below x y h (hB x y h)

/-- The converse: the complete list implies the bound, so the two OPEN statements are equivalent. -/
theorem bound_of_complete (hC : IntegralPointsComplete) : IntegralXBound := by
  intro x y h
  rcases hC x y h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num

end EllipticCurve3936b1.IntegralPoints
