/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve3936b1.Curve3936b1.HeightBoxSquares

/-!
# P2qJumps.Curve3936Box

The finite height box for `y² = x³ - x² - 12`, extended to `d ≤ 19` and `a ≤ 385`.

For `1 ≤ d ≤ 19` and `d² < a ≤ 385`, the integer `a³ - a²d² - 12d⁶` is a perfect square exactly
for the twelve pairs `(d, a)` in `squareCases`. Among them only `(1, 4)` and `(3, 37)` have `a`
coprime to `d`; they are the `x`-coordinates `4` and `37/9`. This is the finite search for
`Curve3936TorsionTrivial`: a rational point `(a / d², y / d³)` in lowest terms with
`max |a| d² ≤ 385` has `x = 4` or `x = 37/9`.

The table is evaluated by the kernel (`decide +kernel`, no `native_decide`); each non-square value
is certified by a root `r` with `r² < value < (r + 1)²`, or by a negative value.
-/

namespace P2qJumps.Curve3936Box

open Curve3936b1.HeightBoxSquares (boxValue sqrtSearch not_square_between)

/-- The exact list of `(d, a)` with `1 ≤ d ≤ 19`, `d² < a ≤ 385` and `a³ - a²d² - 12d⁶` a square. -/
def squareCases : List (ℕ × ℕ) :=
  [(1, 4), (2, 16), (3, 36), (3, 37), (4, 64), (5, 100), (6, 144), (6, 148), (7, 196),
    (8, 256), (9, 324), (9, 333)]

/-- Candidate floor square root of `boxValue d a` (witness only; correctness is not used). -/
def root (d a : ℕ) : ℤ := (sqrtSearch 20 0 16384 (boxValue d a).toNat : ℤ)

/-- One table entry. Outside the box: true. Inside: listed cases have `root² = value`; unlisted
cases have a negative value or lie strictly between `root²` and `(root + 1)²`. -/
def caseOk (d a : ℕ) : Bool :=
  if 1 ≤ d ∧ d ^ 2 < a then
    if (d, a) ∈ squareCases then root d a * root d a == boxValue d a
    else decide (boxValue d a < 0) ||
      (decide (root d a * root d a < boxValue d a) &&
        decide (boxValue d a < (root d a + 1) * (root d a + 1)))
  else true

/-- The whole table over `d < 20`, `a < 386` as one Boolean. -/
def tableB : Bool := (List.range 20).all fun d => (List.range 386).all fun a => caseOk d a

/-- Kernel evaluation of the table (`decide +kernel`, no `native_decide`). -/
theorem tableB_eq_true : tableB = true := by
  decide +kernel

theorem caseOk_table : ∀ d : ℕ, d < 20 → ∀ a : ℕ, a < 386 → caseOk d a = true := by
  intro d hd a ha
  have h := tableB_eq_true
  simp only [tableB, List.all_eq_true, List.mem_range] at h
  exact h d hd a ha

/-- For `1 ≤ d ≤ 19` and `d² < a ≤ 385`, `a³ - a²d² - 12d⁶` is a perfect square exactly when
`(d, a)` is one of the twelve listed cases. -/
theorem box_squares (d a : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 19) (ha : d ^ 2 < a) (ha2 : a ≤ 385) :
    (∃ s : ℤ, s * s = (a : ℤ) ^ 3 - (a : ℤ) ^ 2 * (d : ℤ) ^ 2 - 12 * (d : ℤ) ^ 6) ↔
      (d, a) ∈ squareCases := by
  have h := caseOk_table d (by omega) a (by omega)
  change (∃ s : ℤ, s * s = boxValue d a) ↔ _
  have hroot : 0 ≤ root d a := by unfold root; positivity
  unfold caseOk at h
  rw [if_pos ⟨hd1, ha⟩] at h
  by_cases hm : (d, a) ∈ squareCases
  · rw [if_pos hm] at h
    exact ⟨fun _ => hm, fun _ => ⟨root d a, by simpa using h⟩⟩
  · rw [if_neg hm] at h
    refine ⟨fun hex => ?_, fun h' => absurd h' hm⟩
    exfalso
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hneg | ⟨h1, h2⟩
    · obtain ⟨t, ht⟩ := hex
      nlinarith [mul_self_nonneg t]
    · exact not_square_between hroot h1 h2 hex

/-- A coprime pair `(a, d)` in the box with `a³ - a²d² - 12d⁶` a square is `(4, 1)` or `(37, 3)`:
that is, `x = a / d² ∈ {4, 37/9}`. -/
theorem box_points (d a : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 19) (ha : d ^ 2 < a) (ha2 : a ≤ 385)
    (hs : ∃ s : ℤ, s * s = (a : ℤ) ^ 3 - (a : ℤ) ^ 2 * (d : ℤ) ^ 2 - 12 * (d : ℤ) ^ 6)
    (hc : Nat.Coprime a d) : (d = 1 ∧ a = 4) ∨ (d = 3 ∧ a = 37) := by
  have hm := (box_squares d a hd1 hd ha ha2).1 hs
  simp only [squareCases, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first | (left; exact ⟨rfl, rfl⟩) | (right; exact ⟨rfl, rfl⟩) | (exfalso; revert hc; decide)

end P2qJumps.Curve3936Box
