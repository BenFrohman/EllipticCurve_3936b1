/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve3936b1.MordellWeil
import EllipticCurve3936b1.IntegralPoints

/-!
# Truth Gate semantics lock for `paper/curve-3936b1.tex`

PAPER_PATH: paper/curve-3936b1.tex
PAPER_SHA256: 9a4b2b5b73b43c2c73d0b90c7f64fb47372a062129af6b83f528dd9bcacf93b2
PAPER_SECTION: Section 2 (Theorems 2.1 to 2.8) and the "Scope of claims" paragraph of Section 1

For every theorem of the paper there is one lock entry `<id>`:
* `paper_claim_<id>`: an independent transcription of the quoted theorem, written in Mathlib terms
  only (the curve is spelled out as `[0, -1, 0, 0, -12]`; no constant of this repository occurs);
* `formal_claim_<id>`: the statement of the Lean theorem(s) named in the paper;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions
  (never by `Iff.rfl`);
* `<id>_locked : paper_claim_<id>`, obtained only as `(intended_correspondence_<id>).mp`.
`formal_claim`, `paper_claim` and `intended_correspondence` are the conjunctions.

The named hypotheses `GeneratedByP0`, `RankAtMostOne`, `IntegralPointsComplete` and
`IntegralXBound` are OPEN; nothing here proves them.

Approval: APPROVED. All 8 paper_claim transcriptions were approved by the author on 2026-12-10:
Benjamin Stanley Frohman signed off in his own typed words at 10:38 AM CT with "i sign off." (Benjamin Stanley Frohman, 2026-12-10 10:38 AM CT; direct reply in his Zenodo Depositor chat quoting a list that included "Curve 3936.b1 draft 25024161 can't publish until you sign off on its 8 transcriptions.").
Scope: the 8 lock entries of this repository only; not p2q-genus3-curve (see TRUTH_GATE.md).
-/

namespace TruthGate

open WeierstrassCurve WeierstrassCurve.Affine
open EllipticCurve3936b1.MordellWeil EllipticCurve3936b1.IntegralPoints

-- TRUTH-GATE LOCK BEGIN
/-- The curve of the paper, `y² = x³ - x² - 12`, spelled out in Mathlib terms. -/
local notation "Ecurve3936" => (WeierstrassCurve.mk 0 (-1) 0 0 (-12) : WeierstrassCurve ℚ)

/-- Paper Theorem `thm:tors`.
PAPER_QUOTE_BEGIN
\begin{theorem}[Trivial torsion]\label{thm:tors}
Let $E\colon y^2=x^3-x^2-12$ over $\Q$. If $P\in E(\Q)$ and $nP=O$ for some integer $n\ge 1$, then $P=O$. Lean: \lean{P2qJumps.Curve3936TorsionTrivial.torsion_trivial}.
\end{theorem}
PAPER_QUOTE_END -/
def paper_claim_tors : Prop :=
  ∀ P : (Ecurve3936).toAffine.Point, ∀ n : ℕ, 1 ≤ n → n • P = 0 → P = 0

/-- Lean statement of `P2qJumps.Curve3936TorsionTrivial.torsion_trivial`. -/
def formal_claim_tors : Prop :=
  ∀ P : P2qJumps.Curve3936TorsionTrivial.Pt, IsOfFinAddOrder P → P = 0

theorem intended_correspondence_tors : formal_claim_tors ↔ paper_claim_tors := by
  constructor
  · intro h P n hn hP
    exact h P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, hP⟩)
  · intro h P hP
    obtain ⟨n, hn, hP'⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hP
    exact h P n hn hP'

theorem tors_locked : paper_claim_tors :=
  (intended_correspondence_tors).mp P2qJumps.Curve3936TorsionTrivial.torsion_trivial

/-- Paper Theorem `thm:inforder`.
PAPER_QUOTE_BEGIN
\begin{theorem}[A point of infinite order]\label{thm:inforder}
The point $P_0=(4,6)$ lies on $E$, and for all integers $m,n$, if $mP_0=nP_0$ then $m=n$. Lean: \lean{EllipticCurve3936b1.MordellWeil.zsmul_P0_injective}.
\end{theorem}
PAPER_QUOTE_END -/
def paper_claim_inforder : Prop :=
  ∃ h : (Ecurve3936).toAffine.Nonsingular 4 6,
    ∀ m n : ℤ, m • (Point.some h) = n • (Point.some h) → m = n

/-- Lean statement of `EllipticCurve3936b1.MordellWeil.zsmul_P0_injective`. -/
def formal_claim_inforder : Prop :=
  Function.Injective (fun n : ℤ => n • EllipticCurve3936b1.MordellWeil.P0)

theorem intended_correspondence_inforder : formal_claim_inforder ↔ paper_claim_inforder := by
  constructor
  · intro h
    refine ⟨EllipticCurve3936b1.MordellWeil.ns_P0, ?_⟩
    intro m n hmn
    exact h hmn
  · rintro ⟨h0, H⟩
    intro m n hmn
    exact H m n hmn

theorem inforder_locked : paper_claim_inforder :=
  (intended_correspondence_inforder).mp EllipticCurve3936b1.MordellWeil.zsmul_P0_injective

/-- Paper Theorem `thm:infinite`.
PAPER_QUOTE_BEGIN
\begin{theorem}[$E(\Q)$ is infinite]\label{thm:infinite}
The set $E(\Q)$ is infinite, and the rank of $E(\Q)$ as a $\Z$-module is not $0$. Lean: \lean{EllipticCurve3936b1.MordellWeil.points_infinite}, \lean{EllipticCurve3936b1.MordellWeil.one_le_rank}.
\end{theorem}
PAPER_QUOTE_END -/
def paper_claim_infinite : Prop :=
  (Set.univ : Set (Ecurve3936).toAffine.Point).Infinite ∧ Module.rank ℤ (Ecurve3936).toAffine.Point ≠ 0

/-- Lean statements of `points_infinite` and `one_le_rank`. -/
def formal_claim_infinite : Prop :=
  Infinite P2qJumps.Curve3936TorsionTrivial.Pt ∧
    1 ≤ Module.rank ℤ P2qJumps.Curve3936TorsionTrivial.Pt

theorem intended_correspondence_infinite : formal_claim_infinite ↔ paper_claim_infinite := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Set.infinite_univ_iff.mpr h1, Cardinal.one_le_iff_ne_zero.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Set.infinite_univ_iff.mp h1, Cardinal.one_le_iff_ne_zero.mpr h2⟩

theorem infinite_locked : paper_claim_infinite :=
  (intended_correspondence_infinite).mp
    ⟨EllipticCurve3936b1.MordellWeil.points_infinite, EllipticCurve3936b1.MordellWeil.one_le_rank⟩

/-- Paper Theorem `thm:multiples`.
PAPER_QUOTE_BEGIN
\begin{theorem}[Multiples of $P_0$]\label{thm:multiples}
The points $(4,6)$, $(37/9,-172/27)$ and $(12388,1378746)$ lie on $E$, and $2P_0=(37/9,-172/27)$ and $3P_0=(12388,1378746)$. Lean: \lean{EllipticCurve3936b1.MordellWeil.two_P0}, \lean{EllipticCurve3936b1.MordellWeil.three_smul_P0}.
\end{theorem}
PAPER_QUOTE_END -/
def paper_claim_multiples : Prop :=
  ∃ (h0 : (Ecurve3936).toAffine.Nonsingular 4 6) (h2 : (Ecurve3936).toAffine.Nonsingular (37 / 9) (-172 / 27))
    (h3 : (Ecurve3936).toAffine.Nonsingular 12388 1378746),
    (2 : ℤ) • (Point.some h0) = Point.some h2 ∧ (3 : ℤ) • (Point.some h0) = Point.some h3

/-- Lean statements of `two_P0` and `three_smul_P0`. -/
def formal_claim_multiples : Prop :=
  EllipticCurve3936b1.MordellWeil.P0 + EllipticCurve3936b1.MordellWeil.P0 =
      EllipticCurve3936b1.MordellWeil.P2 ∧
    (3 : ℤ) • EllipticCurve3936b1.MordellWeil.P0 = EllipticCurve3936b1.MordellWeil.P3

theorem intended_correspondence_multiples : formal_claim_multiples ↔ paper_claim_multiples := by
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨EllipticCurve3936b1.MordellWeil.ns_P0, EllipticCurve3936b1.MordellWeil.ns_P2,
      EllipticCurve3936b1.MordellWeil.ns_P3, ?_, h3⟩
    rw [two_zsmul]
    exact h2
  · rintro ⟨h0, h2, h3, e2, e3⟩
    refine ⟨?_, e3⟩
    rw [two_zsmul] at e2
    exact e2

theorem multiples_locked : paper_claim_multiples :=
  (intended_correspondence_multiples).mp
    ⟨EllipticCurve3936b1.MordellWeil.two_P0, EllipticCurve3936b1.MordellWeil.three_smul_P0⟩

/-- Paper Theorem `thm:intbelow`.
PAPER_QUOTE_BEGIN
\begin{theorem}[Integral points with $x<20000$]\label{thm:intbelow}
If $x,y$ are integers with $y^2=x^3-x^2-12$ and $x<20000$, then $(x,y)$ is one of $(4,6)$, $(4,-6)$, $(12388,1378746)$, $(12388,-1378746)$. Lean: \lean{EllipticCurve3936b1.IntegralPoints.integral_points_below}.
\end{theorem}
PAPER_QUOTE_END -/
def paper_claim_intbelow : Prop :=
  ∀ x y : ℤ, y ^ 2 = x ^ 3 - x ^ 2 - 12 → x < 20000 →
    (x, y) ∈ ({(4, 6), (4, -6), (12388, 1378746), (12388, -1378746)} : Set (ℤ × ℤ))

/-- Lean statement of `EllipticCurve3936b1.IntegralPoints.integral_points_below`. -/
def formal_claim_intbelow : Prop :=
  ∀ x y : ℤ, y ^ 2 = x ^ 3 - x ^ 2 - 12 → x < 20000 →
    (x = 4 ∧ (y = 6 ∨ y = -6)) ∨ (x = 12388 ∧ (y = 1378746 ∨ y = -1378746))

theorem intended_correspondence_intbelow : formal_claim_intbelow ↔ paper_claim_intbelow := by
  constructor
  · intro h x y hc hx
    rcases h x y hc hx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp
  · intro h x y hc hx
    have hm := h x y hc hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

theorem intbelow_locked : paper_claim_intbelow :=
  (intended_correspondence_intbelow).mp EllipticCurve3936b1.IntegralPoints.integral_points_below

/-- Paper Theorem `thm:div1968`.
PAPER_QUOTE_BEGIN
\begin{theorem}[Divisor table of $1968$]\label{thm:div1968}
If $x,y$ are integers with $y^2=x^3-x^2-12$ and $y$ divides $1968$, then $(x,y)=(4,6)$ or $(x,y)=(4,-6)$. Lean: \lean{P2qJumps.Curve3936.integral_point_y_dvd_1968}.
\end{theorem}
PAPER_QUOTE_END -/
def paper_claim_div1968 : Prop :=
  ∀ x y : ℤ, y ^ 2 = x ^ 3 - x ^ 2 - 12 → y ∣ 1968 → (x, y) = (4, 6) ∨ (x, y) = (4, -6)

/-- Lean statement of `P2qJumps.Curve3936.integral_point_y_dvd_1968`. -/
def formal_claim_div1968 : Prop :=
  ∀ x y : ℤ, y ^ 2 = x ^ 3 - x ^ 2 - 12 → y ∣ 1968 → x = 4 ∧ (y = 6 ∨ y = -6)

theorem intended_correspondence_div1968 : formal_claim_div1968 ↔ paper_claim_div1968 := by
  constructor
  · intro h x y hc hd
    obtain ⟨rfl, rfl | rfl⟩ := h x y hc hd
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro h x y hc hd
    rcases h x y hc hd with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      norm_num
    · simp only [Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl⟩ := h1
      norm_num

theorem div1968_locked : paper_claim_div1968 :=
  (intended_correspondence_div1968).mp P2qJumps.Curve3936.integral_point_y_dvd_1968

/-- Paper Theorem `thm:nodouble`.
PAPER_QUOTE_BEGIN
\begin{theorem}[No integral double]\label{thm:nodouble}
There are no integers $x,y,x_2$ with $y^2=x^3-x^2-12$ and $4y^2(x_2+2x-1)=(3x^2-2x)^2$. Lean: \lean{P2qJumps.Curve3936.no_point_integral_doubling}.
\end{theorem}
PAPER_QUOTE_END -/
def paper_claim_nodouble : Prop :=
  ¬ ∃ x y x₂ : ℤ, y ^ 2 = x ^ 3 - x ^ 2 - 12 ∧
    4 * y ^ 2 * (x₂ + 2 * x - 1) = (3 * x ^ 2 - 2 * x) ^ 2

/-- Lean statement of `P2qJumps.Curve3936.no_point_integral_doubling`. -/
def formal_claim_nodouble : Prop :=
  ∀ x y x₂ : ℤ, y ^ 2 = x ^ 3 - x ^ 2 - 12 →
    4 * y ^ 2 * (x₂ + 2 * x - 1) = (3 * x ^ 2 - 2 * x) ^ 2 → False

theorem intended_correspondence_nodouble : formal_claim_nodouble ↔ paper_claim_nodouble := by
  constructor
  · rintro h ⟨x, y, x₂, hc, hd⟩
    exact h x y x₂ hc hd
  · intro h x y x₂ hc hd
    exact h ⟨x, y, x₂, hc, hd⟩

theorem nodouble_locked : paper_claim_nodouble :=
  (intended_correspondence_nodouble).mp P2qJumps.Curve3936.no_point_integral_doubling

/-- Paper Theorem `thm:cond`.
PAPER_QUOTE_BEGIN
\begin{theorem}[Integral points: reduction to a bound]\label{thm:cond}
The following are equivalent: (i) every integral solution of $y^2=x^3-x^2-12$ has $x<20000$; (ii) the integral solutions of $y^2=x^3-x^2-12$ are exactly $(4,\pm 6)$ and $(12388,\pm 1378746)$. Lean: \lean{EllipticCurve3936b1.IntegralPoints.complete_of_bound}, \lean{EllipticCurve3936b1.IntegralPoints.bound_of_complete}.
\end{theorem}
PAPER_QUOTE_END -/
def paper_claim_cond : Prop :=
  (∀ x y : ℤ, y ^ 2 = x ^ 3 - x ^ 2 - 12 → x < 20000) ↔
    (∀ x y : ℤ, y ^ 2 = x ^ 3 - x ^ 2 - 12 →
      (x, y) ∈ ({(4, 6), (4, -6), (12388, 1378746), (12388, -1378746)} : Set (ℤ × ℤ)))

/-- Lean statements of `complete_of_bound` and `bound_of_complete`. -/
def formal_claim_cond : Prop :=
  (EllipticCurve3936b1.IntegralPoints.IntegralXBound →
      EllipticCurve3936b1.IntegralPoints.IntegralPointsComplete) ∧
    (EllipticCurve3936b1.IntegralPoints.IntegralPointsComplete →
      EllipticCurve3936b1.IntegralPoints.IntegralXBound)

theorem intended_correspondence_cond : formal_claim_cond ↔ paper_claim_cond := by
  have key : EllipticCurve3936b1.IntegralPoints.IntegralPointsComplete ↔
      (∀ x y : ℤ, y ^ 2 = x ^ 3 - x ^ 2 - 12 →
        (x, y) ∈ ({(4, 6), (4, -6), (12388, 1378746), (12388, -1378746)} : Set (ℤ × ℤ))) := by
    constructor
    · intro h x y hc
      rcases h x y hc with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp
    · intro h x y hc
      have hm := h x y hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hb => key.mp (h1 hb), fun hc => h2 (key.mpr hc)⟩
  · intro h
    exact ⟨fun hb => key.mpr (h.mp hb), fun hc => h.mpr (key.mp hc)⟩

theorem cond_locked : paper_claim_cond :=
  (intended_correspondence_cond).mp
    ⟨EllipticCurve3936b1.IntegralPoints.complete_of_bound,
      EllipticCurve3936b1.IntegralPoints.bound_of_complete⟩

/-- All paper theorems (conjunction of the entries' transcriptions). -/
def paper_claim : Prop :=
  paper_claim_tors ∧ paper_claim_inforder ∧ paper_claim_infinite ∧ paper_claim_multiples ∧
    paper_claim_intbelow ∧ paper_claim_div1968 ∧ paper_claim_nodouble ∧ paper_claim_cond

/-- All Lean statements (conjunction of the entries' formal claims). -/
def formal_claim : Prop :=
  formal_claim_tors ∧ formal_claim_inforder ∧ formal_claim_infinite ∧ formal_claim_multiples ∧
    formal_claim_intbelow ∧ formal_claim_div1968 ∧ formal_claim_nodouble ∧ formal_claim_cond

theorem intended_correspondence : formal_claim ↔ paper_claim := by
  unfold formal_claim paper_claim
  rw [intended_correspondence_tors, intended_correspondence_inforder,
    intended_correspondence_infinite, intended_correspondence_multiples,
    intended_correspondence_intbelow, intended_correspondence_div1968,
    intended_correspondence_nodouble, intended_correspondence_cond]
-- TRUTH-GATE LOCK END

theorem formal_claim_holds : formal_claim :=
  ⟨P2qJumps.Curve3936TorsionTrivial.torsion_trivial,
    EllipticCurve3936b1.MordellWeil.zsmul_P0_injective,
    ⟨EllipticCurve3936b1.MordellWeil.points_infinite, EllipticCurve3936b1.MordellWeil.one_le_rank⟩,
    ⟨EllipticCurve3936b1.MordellWeil.two_P0, EllipticCurve3936b1.MordellWeil.three_smul_P0⟩,
    EllipticCurve3936b1.IntegralPoints.integral_points_below,
    P2qJumps.Curve3936.integral_point_y_dvd_1968,
    P2qJumps.Curve3936.no_point_integral_doubling,
    ⟨EllipticCurve3936b1.IntegralPoints.complete_of_bound,
      EllipticCurve3936b1.IntegralPoints.bound_of_complete⟩⟩

theorem paper_claim_holds : paper_claim := intended_correspondence.mp formal_claim_holds

end TruthGate
