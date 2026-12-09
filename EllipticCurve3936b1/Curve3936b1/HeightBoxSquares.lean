/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Curve3936b1.HeightBoxSquares

The corrected height box check for y² = x³ - x² - 12. For 1 ≤ d ≤ 14 and d² < a ≤ 204, the integer
a³ - a²d² - 12d⁶ is a perfect square exactly for the nine pairs (d, a) in `squareCases`
(`heightBox_squares`). The finite table is evaluated by the kernel (`decide +kernel`); each
non-square value is certified by a root r with r² < value < (r + 1)² (or a negative value).

This replaces `historical/Curve3936b1/HeightBox.lean.orig`, whose claim that no such square exists
is false (for example (d, a) = (1, 4) gives 36 = 6²).
-/

namespace Curve3936b1.HeightBoxSquares

/-- The exact list of `(d, a)` with `1 ≤ d ≤ 14`, `d² < a ≤ 204` and `a³ - a²d² - 12d⁶` a square. -/
def squareCases : List (ℕ × ℕ) :=
  [(1, 4), (2, 16), (3, 36), (3, 37), (4, 64), (5, 100), (6, 144), (6, 148), (7, 196)]

/-- `a³ - a²d² - 12d⁶` as an integer. -/
def boxValue (d a : ℕ) : ℤ := (a : ℤ) ^ 3 - (a : ℤ) ^ 2 * (d : ℤ) ^ 2 - 12 * (d : ℤ) ^ 6

/-- Binary search for a floor square root, structural in the fuel. Only used to produce
witnesses; the checks below do not rely on its correctness. -/
def sqrtSearch : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, lo, _, _ => lo
  | f + 1, lo, hi, n =>
    if hi ≤ lo + 1 then lo
    else if ((lo + hi) / 2) * ((lo + hi) / 2) ≤ n then sqrtSearch f ((lo + hi) / 2) hi n
    else sqrtSearch f lo ((lo + hi) / 2) n

/-- Candidate root of `boxValue d a`. -/
def root (d a : ℕ) : ℤ := (sqrtSearch 20 0 4096 (boxValue d a).toNat : ℤ)

/-- One table entry. Outside the box: true. Inside: listed cases have `root² = value`;
unlisted cases have a negative value or lie strictly between `root²` and `(root + 1)²`. -/
def caseOk (d a : ℕ) : Bool :=
  if 1 ≤ d ∧ d ^ 2 < a then
    if (d, a) ∈ squareCases then root d a * root d a == boxValue d a
    else decide (boxValue d a < 0) ||
      (decide (root d a * root d a < boxValue d a) &&
        decide (boxValue d a < (root d a + 1) * (root d a + 1)))
  else true

/-- The whole table over `d < 15`, `a < 205` as one Boolean. -/
def tableB : Bool := (List.range 15).all fun d => (List.range 205).all fun a => caseOk d a

/-- Kernel evaluation of the table (`decide +kernel`, no `native_decide`). -/
theorem tableB_eq_true : tableB = true := by
  decide +kernel

theorem caseOk_table : ∀ d : ℕ, d < 15 → ∀ a : ℕ, a < 205 → caseOk d a = true := by
  intro d hd a ha
  have h := tableB_eq_true
  simp only [tableB, List.all_eq_true, List.mem_range] at h
  exact h d hd a ha

/-- No integer squares to a value strictly between two consecutive squares. -/
theorem not_square_between {r s : ℤ} (hs : 0 ≤ s) (h1 : s * s < r) (h2 : r < (s + 1) * (s + 1)) :
    ¬ ∃ t : ℤ, t * t = r := by
  rintro ⟨t, rfl⟩
  have ht : t * t = |t| * |t| := (abs_mul_abs_self t).symm
  rw [ht] at h1 h2
  have h0 := abs_nonneg t
  rcases le_or_gt |t| s with h | h
  · nlinarith
  · have : s + 1 ≤ |t| := h
    nlinarith

/-- For `1 ≤ d ≤ 14` and `d² < a ≤ 204`, `a³ - a²d² - 12d⁶` is a perfect square exactly when
`(d, a)` is one of the nine listed cases. -/
theorem heightBox_squares (d a : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ 14) (ha : d ^ 2 < a) (ha2 : a ≤ 204) :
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

/-- The claim of `historical/Curve3936b1/HeightBox.lean.orig` (`heightBoxCheck = true`): that
`a³ - a²d² - 12d⁶` is never a perfect square for `1 ≤ d ≤ 14`, `d² < a ≤ 204`. It is false:
`(d, a) = (1, 4)` gives `36 = 6²`, the integral point `(4, 6)` of `y² = x³ - x² - 12`. -/
theorem heightBox_original_claim_false :
    ¬ (∀ d a : ℕ, 1 ≤ d → d ≤ 14 → d ^ 2 < a → a ≤ 204 →
      ¬ ∃ s : ℤ, s * s = (a : ℤ) ^ 3 - (a : ℤ) ^ 2 * (d : ℤ) ^ 2 - 12 * (d : ℤ) ^ 6) := by
  intro h
  exact h 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ⟨6, by norm_num⟩

end Curve3936b1.HeightBoxSquares
