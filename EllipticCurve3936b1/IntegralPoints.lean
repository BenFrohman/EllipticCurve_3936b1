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

/-- `x³ - x² - 12` at a natural number. -/
def val (n : ℕ) : ℤ := (n : ℤ) ^ 3 - (n : ℤ) ^ 2 - 12

/-- Candidate floor square root (witness only; its correctness is not used). -/
def rt (n : ℕ) : ℤ := (sqrtSearch 24 0 4194304 (val n).toNat : ℤ)

/-- One table entry: `n ∈ {4, 12388}`, or `val n` lies strictly between `rt n ^ 2` and
`(rt n + 1) ^ 2`, or `val n < 0`. -/
def ptOk (n : ℕ) : Bool :=
  (n == 4 || n == 12388) || decide (val n < 0) ||
    (decide (rt n * rt n < val n) && decide (val n < (rt n + 1) * (rt n + 1)))

/-- Block `k` of the table: `1000 k ≤ n < 1000 (k + 1)`. -/
def chunkOk (k : ℕ) : Bool := (List.range 1000).all fun i => ptOk (1000 * k + i)

/-- The twenty blocks, each evaluated by the kernel (`decide +kernel`). -/
theorem chunkOk_lt (k : ℕ) (hk : k < 20) : chunkOk k = true := by
  interval_cases k <;> decide +kernel

theorem ptOk_lt (n : ℕ) (hn : n < 20000) : ptOk n = true := by
  have h := chunkOk_lt (n / 1000) (by omega)
  simp only [chunkOk, List.all_eq_true, List.mem_range] at h
  have h' := h (n % 1000) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at h'

theorem x_of_ptOk (n : ℕ) (h : ptOk n = true) (hs : ∃ t : ℤ, t * t = val n) :
    n = 4 ∨ n = 12388 := by
  unfold ptOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr h
  · obtain ⟨t, ht⟩ := hs
    nlinarith [mul_self_nonneg t]
  · exact absurd hs (not_square_between (by unfold rt; positivity) h1 h2)

/-- Every integral point of `y² = x³ - x² - 12` with `x < 20000` is `(4, ±6)` or
`(12388, ±1378746)`. -/
theorem integral_points_below (x y : ℤ) (h : y ^ 2 = x ^ 3 - x ^ 2 - 12) (hx : x < 20000) :
    (x = 4 ∧ (y = 6 ∨ y = -6)) ∨ (x = 12388 ∧ (y = 1378746 ∨ y = -1378746)) := by
  have hlo : 0 ≤ x := by
    by_contra hc
    push_neg at hc
    nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg x) (show (0 : ℤ) ≤ 1 - x by linarith)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hlo
  have hn : n < 20000 := by omega
  have hs : ∃ t : ℤ, t * t = val n := ⟨y, by rw [val, ← h]; ring⟩
  rcases x_of_ptOk n (ptOk_lt n hn) hs with rfl | rfl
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
