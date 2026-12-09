/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import EllipticCurve3936b1.P2qJumps.Curve3936

/-!
# P2qJumps.Curve3936Finite

Finite and algebraic facts for `E : y^2 = f(x)`, `f(x) = x^3 - x^2 - 12` (LMFDB 3936.b1), used
by the Nagell–Lutz step. Everything is checked by the Lean kernel (`ring`, `norm_num`,
`decide +kernel`); no `native_decide`, no `bv_decide`.

* `bezout_identity`: `(3x - 164) f(x) + (-x^2 + 55x - 18) f'(x) = 1968`. The cofactors proposed
  in an earlier sketch, `(-27x^2 + 36x - 4) f + (9x^3 - 15x^2 + 2x - 108) f' = 3936`, are wrong:
  `sketch_identity_false` shows the left side is `48` at `x = 0`.
* `dvd_1968_of_dvd_deriv`: if `y^2 = f(x)` and `y ∣ f'(x)` then `y ∣ 1968`.
* `validYList`: the integers `y` with `|y| ≤ 3936` and `y = 0 ∨ y^2 ∣ 3936^2`; the `y = 0` case is
  tested explicitly, because `3936^2 % 0 = 3936^2` in Lean. `validYList_eq` lists it (49 values).
* `point_4_6_in_validYList`, `noIntegralPointsWithDivisorY_false`: the claim "no integer point
  has `y = 0` or `y ∣ 3936`" is FALSE, since `(4, ±6)` lies on `E` and `6 ∣ 3936`. The correct
  finite Nagell–Lutz condition is `y = 0 ∨ y^2 ∣ D` with `D = 3936` (or `y^2 ∣ Δ = 62976`).
* `no_point_y_zero_or_sq_dvd`: no integer point has `y = 0` or `y^2 ∣ 3936`.
* `deltaYSet`, `sq_dvd_delta_iff`: `y = 0 ∨ y^2 ∣ 62976 ↔ y ∈ {0, ±1, ±2, ±4, ±8, ±16}`.
* `no_point_delta_table` (`decide +kernel`), `no_point_y_zero_or_sq_dvd_delta`: no integer point
  has `y = 0` or `y^2 ∣ 62976` (the full Nagell–Lutz set for `Δ = -62976`).
* `doubling_numerator`: `(3x^2 - 2x)^2 - 4 f(x) (2x - 1) = x^4 + 96x - 48` (`ring`).
* `dvd_1968_mem`, `divisor_table_1968` (`decide +kernel`), `integral_point_y_dvd_1968`: the only
  integer points with `y ∣ 1968` are `(4, ±6)`.
* `doubling_4_6_not_integral`, `no_point_integral_doubling`: no integer point `P` of `E` has
  `x(2P)` an integer (via `y ∣ f'(x)`, `bezout_identity`, and the divisor check).
* `dup_bezout_n`, `dup_bezout_m`: homogeneous Bezout identities for the duplication map,
  `F₁ A + G₁ D = 15744 n^7` and `F₂ A + G₂ D = 82 m^7` (`ring`), for the height route.

Not proved here: that a torsion point of `E(ℚ)` is integral and satisfies `y = 0 ∨ y^2 ∣ D`.
-/

namespace P2qJumps.Curve3936

/-- Bezout identity for `f = x^3 - x^2 - 12` and `f' = 3x^2 - 2x`. -/
theorem bezout_identity (x : ℤ) :
    (3 * x - 164) * (x ^ 3 - x ^ 2 - 12) + (-x ^ 2 + 55 * x - 18) * (3 * x ^ 2 - 2 * x)
      = 1968 := by
  ring

/-- The identity proposed in the forwarded sketch does not hold (it gives `48` at `x = 0`). -/
theorem sketch_identity_false :
    ¬ ∀ x : ℤ, (-27 * x ^ 2 + 36 * x - 4) * (x ^ 3 - x ^ 2 - 12) +
      (9 * x ^ 3 - 15 * x ^ 2 + 2 * x - 108) * (3 * x ^ 2 - 2 * x) = 3936 := by
  intro h
  have h0 := h 0
  norm_num at h0

/-- If `y^2 = f(x)` and `y ∣ f'(x)` then `y ∣ 1968`. -/
theorem dvd_1968_of_dvd_deriv (x y : ℤ) (hc : y ^ 2 = x ^ 3 - x ^ 2 - 12)
    (hd : y ∣ 3 * x ^ 2 - 2 * x) : y ∣ 1968 := by
  rw [← bezout_identity x, ← hc]
  exact dvd_add (Dvd.dvd.mul_left (dvd_pow_self y two_ne_zero) _) (Dvd.dvd.mul_left hd _)

/-- Integers `y` with `|y| ≤ 3936` and `y = 0 ∨ y^2 ∣ 3936^2` (the `y = 0` test is explicit). -/
def validYList : List ℤ :=
  (List.range 7873).filterMap fun n =>
    let y : ℤ := (n : ℤ) - 3936
    if y == 0 || (3936 ^ 2) % (y ^ 2) == 0 then some y else none

theorem validYList_eq :
    validYList = [-3936, -1968, -1312, -984, -656, -492, -328, -246, -164, -123,
      -96, -82, -48, -41, -32, -24, -16, -12, -8, -6, -4, -3, -2, -1,
      0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 41, 48, 82, 96, 123, 164,
      246, 328, 492, 656, 984, 1312, 1968, 3936] := by
  decide +kernel

/-- Search over `y ∈ validYList` and `-252 ≤ x ≤ 252` for integer points. -/
def noIntegralPointsWithDivisorY : Bool :=
  validYList.all fun y =>
    (List.range 505).all fun n =>
      let x : ℤ := (n : ℤ) - 252
      decide (y ^ 2 ≠ x ^ 3 - x ^ 2 - 12)

/-- `(4, 6)` is an integer point with `6 ∈ validYList`, i.e. `6 ∣ 3936`. -/
theorem point_4_6_in_validYList :
    (6 : ℤ) ∈ validYList ∧ (6 : ℤ) ^ 2 = 4 ^ 3 - 4 ^ 2 - 12 ∧ (6 : ℤ) ∣ 3936 := by
  rw [validYList_eq]
  decide

/-- The search returns `false`: "no integer point with `y = 0` or `y ∣ 3936`" is false. -/
theorem noIntegralPointsWithDivisorY_false : noIntegralPointsWithDivisorY = false := by
  decide +kernel

/-- **Finite Nagell–Lutz step (correct form).** No integer point of `E` has `y = 0` or
`y^2 ∣ 3936`. -/
theorem no_point_y_zero_or_sq_dvd (x y : ℤ) (h : y ^ 2 = x ^ 3 - x ^ 2 - 12) :
    y ≠ 0 ∧ ¬ y ^ 2 ∣ 3936 := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    have h0 : (0 : ℤ) = x ^ 3 - x ^ 2 - 12 := by rw [← h]; ring
    exact no_point_y_zero x h0
  · intro hd
    have h2 : y.natAbs ^ 2 ∣ 62976 := by
      have h3 : ((y.natAbs : ℤ)) ^ 2 ∣ 62976 := by
        rw [Int.natAbs_sq]
        exact dvd_trans hd ⟨16, by norm_num⟩
      exact_mod_cast h3
    exact no_point_sq_dvd_disc x y h2 h

/-- The full Nagell–Lutz candidate set for `Δ = -62976 = -2^9 * 3 * 41`:
`y = 0` or `y^2 ∣ 62976`, i.e. `y ∈ {0, ±1, ±2, ±4, ±8, ±16}`. -/
def deltaYSet : Finset ℤ := {0, 1, -1, 2, -2, 4, -4, 8, -8, 16, -16}

/-- `y = 0 ∨ y^2 ∣ 62976` iff `y ∈ deltaYSet`. The hard direction goes through `y.natAbs` and the
kernel-decided `sq_dvd_disc` (a search over `y < 251` in `ℕ`). -/
theorem sq_dvd_delta_iff (y : ℤ) : (y = 0 ∨ y ^ 2 ∣ 62976) ↔ y ∈ deltaYSet := by
  constructor
  · rintro (rfl | h)
    · simp [deltaYSet]
    · have hn : y.natAbs ^ 2 ∣ 62976 := by
        have h3 : ((y.natAbs : ℤ)) ^ 2 ∣ 62976 := by
          rw [Int.natAbs_sq]
          exact h
        exact_mod_cast h3
      have hk := sq_dvd_disc y.natAbs hn
      have hv : y = 0 ∨ y = 1 ∨ y = -1 ∨ y = 2 ∨ y = -2 ∨ y = 4 ∨ y = -4 ∨ y = 8 ∨ y = -8 ∨
          y = 16 ∨ y = -16 := by
        omega
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [deltaYSet]
  · intro h
    simp only [deltaYSet, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Kernel table: no `y ∈ deltaYSet` and `n < 8` (with `n : ℕ` bound explicitly, so that the
`Decidable` instance is found) give a point of `E`. -/
theorem no_point_delta_table :
    ∀ y ∈ deltaYSet, ∀ n : ℕ, n < 8 → y ^ 2 ≠ (n : ℤ) ^ 3 - (n : ℤ) ^ 2 - 12 := by
  decide +kernel

/-- No integer point of `E` has `y = 0` or `y^2 ∣ 62976` (the full Nagell–Lutz set for `Δ`). -/
theorem no_point_y_zero_or_sq_dvd_delta (x y : ℤ) (h : y ^ 2 = x ^ 3 - x ^ 2 - 12) :
    ¬ (y = 0 ∨ y ^ 2 ∣ 62976) := by
  intro hy
  have hmem : y ∈ deltaYSet := (sq_dvd_delta_iff y).1 hy
  have hy2 : y ^ 2 ≤ 256 := by
    simp only [deltaYSet, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hlo : 2 ≤ x := by
    by_contra hx
    push_neg at hx
    nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg x) (show (0 : ℤ) ≤ 1 - x by linarith)]
  have hhi : x ≤ 7 := by
    by_contra hx
    push_neg at hx
    nlinarith [mul_nonneg (sq_nonneg x) (show (0 : ℤ) ≤ x - 8 by linarith),
      mul_nonneg (show (0 : ℤ) ≤ x - 8 by linarith) (show (0 : ℤ) ≤ x + 8 by linarith)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ x by omega)
  have hn : n < 8 := by omega
  exact no_point_delta_table y hmem n hn h

/-! ### Doubling step: `P` and `2P` integral forces `y ∣ 1968`, and the finite divisor check -/

/-- Doubling numerator: `(3x^2 - 2x)^2 - 4 f(x) (2x - 1) = x^4 + 96x - 48`. -/
theorem doubling_numerator (x : ℤ) :
    (3 * x ^ 2 - 2 * x) ^ 2 - 4 * (x ^ 3 - x ^ 2 - 12) * (2 * x - 1) = x ^ 4 + 96 * x - 48 := by
  ring

/-- The 20 positive divisors of `1968 = 2^4 * 3 * 41`. -/
def divisors1968 : List ℕ :=
  [1, 2, 3, 4, 6, 8, 12, 16, 24, 41, 48, 82, 123, 164, 246, 328, 492, 656, 984, 1968]

/-- Kernel check: every `k < 1969` dividing `1968` is in `divisors1968`. -/
theorem dvd_1968_mem : ∀ k : ℕ, k < 1969 → k ∣ 1968 → k ∈ divisors1968 := by
  decide +kernel

/-- Kernel table: for `k ∣ 1968` and `0 ≤ n < 158`, `k^2 = f(n)` only at `(n, k) = (4, 6)`. -/
theorem divisor_table_1968 :
    ∀ k ∈ divisors1968, ∀ n : ℕ, n < 158 →
      (k : ℤ) ^ 2 = (n : ℤ) ^ 3 - (n : ℤ) ^ 2 - 12 → n = 4 ∧ k = 6 := by
  decide +kernel

/-- The only integer points of `E` with `y ∣ 1968` are `(4, ±6)`. -/
theorem integral_point_y_dvd_1968 (x y : ℤ) (h : y ^ 2 = x ^ 3 - x ^ 2 - 12) (hd : y ∣ 1968) :
    x = 4 ∧ (y = 6 ∨ y = -6) := by
  have hk : y.natAbs ∣ 1968 := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa using this
  have hkle : y.natAbs ≤ 1968 := Nat.le_of_dvd (by norm_num) hk
  have hmem : y.natAbs ∈ divisors1968 := dvd_1968_mem y.natAbs (by omega) hk
  have hsq : ((y.natAbs : ℤ)) ^ 2 = x ^ 3 - x ^ 2 - 12 := by
    rw [Int.natAbs_sq]
    exact h
  have hk0 : (0 : ℤ) ≤ (y.natAbs : ℤ) := by positivity
  have hk1 : (y.natAbs : ℤ) ≤ 1968 := by exact_mod_cast hkle
  have hy2 : ((y.natAbs : ℤ)) ^ 2 ≤ 1968 ^ 2 := pow_le_pow_left₀ hk0 hk1 2
  have hlo : 2 ≤ x := by
    by_contra hx
    push_neg at hx
    nlinarith [sq_nonneg ((y.natAbs : ℤ)),
      mul_nonneg (sq_nonneg x) (show (0 : ℤ) ≤ 1 - x by linarith)]
  have hhi : x ≤ 157 := by
    by_contra hx
    push_neg at hx
    nlinarith [mul_nonneg (sq_nonneg x) (show (0 : ℤ) ≤ x - 158 by linarith),
      mul_nonneg (show (0 : ℤ) ≤ x - 158 by linarith) (show (0 : ℤ) ≤ x + 158 by linarith)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ x by omega)
  obtain ⟨hn, hk6⟩ := divisor_table_1968 y.natAbs hmem n (by omega) hsq
  subst hn
  refine ⟨rfl, ?_⟩
  omega

/-- `2 * (4, ±6)` is not integral: `4 * 6^2 * (x₂ + 2*4 - 1) = (3*4^2 - 2*4)^2` has no integer
solution (`x₂ = 37/9`). -/
theorem doubling_4_6_not_integral (x₂ : ℤ) :
    4 * 6 ^ 2 * (x₂ + 2 * 4 - 1) ≠ (3 * 4 ^ 2 - 2 * 4 : ℤ) ^ 2 := by
  intro h
  norm_num at h
  omega

/-- Doubling step of Nagell–Lutz for `E`: there is no integer point `(x, y)` of `E` whose double
has integer `x`-coordinate `x₂`, where `x₂` is given by the duplication relation
`4 y^2 (x₂ + 2x - 1) = (3x^2 - 2x)^2` (i.e. `x₂ = λ^2 + 1 - 2x`, `λ = f'(x) / (2y)`). -/
theorem no_point_integral_doubling (x y x₂ : ℤ) (h : y ^ 2 = x ^ 3 - x ^ 2 - 12)
    (hd : 4 * y ^ 2 * (x₂ + 2 * x - 1) = (3 * x ^ 2 - 2 * x) ^ 2) : False := by
  have h2 : (2 * y) ^ 2 ∣ (3 * x ^ 2 - 2 * x) ^ 2 := ⟨x₂ + 2 * x - 1, by rw [← hd]; ring⟩
  have h3 : 2 * y ∣ 3 * x ^ 2 - 2 * x := (Int.pow_dvd_pow_iff two_ne_zero).1 h2
  have h4 : y ∣ 3 * x ^ 2 - 2 * x := dvd_trans (dvd_mul_left y 2) h3
  obtain ⟨rfl, hy⟩ := integral_point_y_dvd_1968 x y h (dvd_1968_of_dvd_deriv x y h h4)
  rcases hy with rfl | rfl
  · exact doubling_4_6_not_integral x₂ (by rw [hd])
  · exact doubling_4_6_not_integral x₂ (by rw [← show (-6 : ℤ) ^ 2 = 6 ^ 2 by norm_num, hd])

/-! ### Homogeneous Bezout identities for the duplication map (height route; `ring` only) -/

/-- With `A = m^4 + 96 m n^3 - 48 n^4` and `D = 4 n (m^3 - m^2 n - 12 n^3)`:
`F₁ A + G₁ D = 15744 n^7`. -/
theorem dup_bezout_n (m n : ℤ) :
    (12 * m ^ 2 * n - 8 * m * n ^ 2 - 4 * n ^ 3) * (m ^ 4 + 96 * m * n ^ 3 - 48 * n ^ 4) +
      (-3 * m ^ 3 - m ^ 2 * n - 324 * n ^ 3) * (4 * n * (m ^ 3 - m ^ 2 * n - 12 * n ^ 3)) =
      15744 * n ^ 7 := by
  ring

/-- `F₂ A + G₂ D = 82 m^7`. -/
theorem dup_bezout_m (m n : ℤ) :
    (82 * m ^ 3 - 60 * m ^ 2 * n + 12 * m * n ^ 2 - 864 * n ^ 3) *
        (m ^ 4 + 96 * m * n ^ 3 - 48 * n ^ 4) +
      (15 * m ^ 3 + 12 * m ^ 2 * n - 1740 * m * n ^ 2 + 864 * n ^ 3) *
        (4 * n * (m ^ 3 - m ^ 2 * n - 12 * n ^ 3)) =
      82 * m ^ 7 := by
  ring

end P2qJumps.Curve3936
