# TRUTH GATE (load this file first)

The Truth Gate is the highest and final gate of this repository. Only true, honestly proved
theorems pass it. Every agent loads this file before it touches a Lean statement or writes any
public claim (paper, README, Zenodo text) about one.

## The vacuity trap

A paper's claim is written in English, so Lean can only check `formal_claim ↔ paper_claim` once
`paper_claim` is itself written in Lean. If `paper_claim` were defined as `formal_claim`, or merely
unfolded to it, the correspondence would be `Iff.rfl` and the gate would pass anything. That is
forbidden.

## The lock (one entry per paper theorem)

`EllipticCurve3936b1/Semantics.lean` holds, for every theorem of `paper/curve-3936b1.tex`, an entry
`<id>` with:

* `paper_claim_<id>`: an independent, literal Lean transcription of the quoted theorem, written in
  Mathlib terms only (the curve is spelled out as `[0, -1, 0, 0, -12]`); its doc comment carries the
  verbatim theorem environment (PAPER_QUOTE block);
* `formal_claim_<id>`: the statement of the Lean theorem(s) the paper names;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions
  with real reasoning, never `Iff.rfl` or `rfl`;
* `<id>_locked : paper_claim_<id>`, obtained only as `(intended_correspondence_<id>).mp`.

`formal_claim`, `paper_claim`, `intended_correspondence`, `formal_claim_holds` and
`paper_claim_holds` are the conjunctions. `truth-gate.lock.json` stores the sha256 of each entry's
four blocks, of the whole lock region and of the paper, the toolchain and the approver. Regenerate
it only with `python3 scripts/make_lock.py`, and only with the author's approval of the changed
statements.

## What CI checks (truth-gate.yml, `scripts/verify-lock.sh`)

1. `scripts/truth_gate_check.py` (static): paper sha256; one lock entry per theorem environment,
   quoted verbatim in Semantics.lean and below; the Scope of claims paragraph; every block hash; no
   paper transcription mentions `formal_claim` or a name of this development; no `rfl`
   correspondence; every locked theorem is transported; no OPEN hypothesis is stated as proved;
   toolchain; no `sorry`, `admit`, `native_decide` or `axiom`.
2. `lake build` of every module, with a full-log scan for `sorry` and errors.
3. `EllipticCurve3936b1/TruthGateAudit.lean` (Lean kernel audit): types, standard axioms only for
   every lock declaration and main theorem, independence of every `paper_claim_<id>` from the
   repository (checked on the elaborated terms), no definitional equality between the two sides,
   no correspondence that reaches a main theorem, and transport of every locked theorem.

## OPEN hypotheses (never proved, never axioms)

* `EllipticCurve3936b1.MordellWeil.GeneratedByP0`: `E(ℚ) = ℤ·(4, 6)`.
* `EllipticCurve3936b1.MordellWeil.RankAtMostOne`: `rank E(ℚ) ≤ 1`.
* `EllipticCurve3936b1.IntegralPoints.IntegralPointsComplete`: the integral points are exactly
  `(4, ±6)`, `(12388, ±1378746)`.
* `EllipticCurve3936b1.IntegralPoints.IntegralXBound`: every integral point has `x < 20000`
  (equivalent to the previous one, by the locked Theorem 2.8).

LMFDB data agree with all four; that is computer data, not a proof.

## Approval

All 8 `paper_claim` transcriptions (lock entries `tors`, `inforder`, `infinite`, `multiples`,
`intbelow`, `div1968`, `nodouble`, `cond`) were **approved by the author on 2026-12-10**. Benjamin
Stanley Frohman signed off in his own typed words at 10:38 AM CT with "i sign off." (Benjamin Stanley Frohman, 2026-12-10 10:38 AM CT; direct reply in his Zenodo Depositor chat quoting a list that included "Curve 3936.b1 draft 25024161 can't publish until you sign off on its 8 transcriptions."). This is
recorded in `truth-gate.lock.json` (field `approver`, the structured field `approval`, and the
`approval`/`approvalEvidence` fields of every entry). Scope: the 8 lock entries of this repository
only; this sign-off does not cover p2q-genus3-curve. The kernel only certifies that a proof
inhabits the locked proposition; the author's sign-off confirms that each transcription is faithful
to the English quote. A change to a locked statement needs the author's explicit approval again
and a new lock.

## Locked quotes

<!-- QUOTES BEGIN -->
Paper: `paper/curve-3936b1.tex`, sha256 `8975bd9e83e84367ca3b16874968a25219036b57643b9ee5915d9d4511b4840f`.

Scope of claims (verbatim):

```tex
\paragraph{Scope of claims.} The results this paper claims are exactly Theorems~\ref{thm:tors}, \ref{thm:inforder}, \ref{thm:infinite}, \ref{thm:multiples}, \ref{thm:intbelow}, \ref{thm:div1968}, \ref{thm:nodouble} and~\ref{thm:cond}; each is kernel-checked in Lean~4 with the standard axioms only, and the Named hypotheses~\ref{hyp:gen}, \ref{hyp:rank} and~\ref{hyp:int} are open and are not claimed.
```

### `tors` (`thm:tors`): Lean `P2qJumps.Curve3936TorsionTrivial.torsion_trivial`

```tex
\begin{theorem}[Trivial torsion]\label{thm:tors}
Let $E\colon y^2=x^3-x^2-12$ over $\Q$. If $P\in E(\Q)$ and $nP=O$ for some integer $n\ge 1$, then $P=O$. Lean: \lean{P2qJumps.Curve3936TorsionTrivial.torsion_trivial}.
\end{theorem}
```

### `inforder` (`thm:inforder`): Lean `EllipticCurve3936b1.MordellWeil.zsmul_P0_injective`

```tex
\begin{theorem}[A point of infinite order]\label{thm:inforder}
The point $P_0=(4,6)$ lies on $E$, and for all integers $m,n$, if $mP_0=nP_0$ then $m=n$. Lean: \lean{EllipticCurve3936b1.MordellWeil.zsmul_P0_injective}.
\end{theorem}
```

### `infinite` (`thm:infinite`): Lean `EllipticCurve3936b1.MordellWeil.points_infinite`, `EllipticCurve3936b1.MordellWeil.one_le_rank`

```tex
\begin{theorem}[$E(\Q)$ is infinite]\label{thm:infinite}
The set $E(\Q)$ is infinite, and the rank of $E(\Q)$ as a $\Z$-module is not $0$. Lean: \lean{EllipticCurve3936b1.MordellWeil.points_infinite}, \lean{EllipticCurve3936b1.MordellWeil.one_le_rank}.
\end{theorem}
```

### `multiples` (`thm:multiples`): Lean `EllipticCurve3936b1.MordellWeil.two_P0`, `EllipticCurve3936b1.MordellWeil.three_smul_P0`

```tex
\begin{theorem}[Multiples of $P_0$]\label{thm:multiples}
The points $(4,6)$, $(37/9,-172/27)$ and $(12388,1378746)$ lie on $E$, and $2P_0=(37/9,-172/27)$ and $3P_0=(12388,1378746)$. Lean: \lean{EllipticCurve3936b1.MordellWeil.two_P0}, \lean{EllipticCurve3936b1.MordellWeil.three_smul_P0}.
\end{theorem}
```

### `intbelow` (`thm:intbelow`): Lean `EllipticCurve3936b1.IntegralPoints.integral_points_below`

```tex
\begin{theorem}[Integral points with $x<20000$]\label{thm:intbelow}
If $x,y$ are integers with $y^2=x^3-x^2-12$ and $x<20000$, then $(x,y)$ is one of $(4,6)$, $(4,-6)$, $(12388,1378746)$, $(12388,-1378746)$. Lean: \lean{EllipticCurve3936b1.IntegralPoints.integral_points_below}.
\end{theorem}
```

### `div1968` (`thm:div1968`): Lean `P2qJumps.Curve3936.integral_point_y_dvd_1968`

```tex
\begin{theorem}[Divisor table of $1968$]\label{thm:div1968}
If $x,y$ are integers with $y^2=x^3-x^2-12$ and $y$ divides $1968$, then $(x,y)=(4,6)$ or $(x,y)=(4,-6)$. Lean: \lean{P2qJumps.Curve3936.integral_point_y_dvd_1968}.
\end{theorem}
```

### `nodouble` (`thm:nodouble`): Lean `P2qJumps.Curve3936.no_point_integral_doubling`

```tex
\begin{theorem}[No integral double]\label{thm:nodouble}
There are no integers $x,y,x_2$ with $y^2=x^3-x^2-12$ and $4y^2(x_2+2x-1)=(3x^2-2x)^2$. Lean: \lean{P2qJumps.Curve3936.no_point_integral_doubling}.
\end{theorem}
```

### `cond` (`thm:cond`): Lean `EllipticCurve3936b1.IntegralPoints.complete_of_bound`, `EllipticCurve3936b1.IntegralPoints.bound_of_complete`

```tex
\begin{theorem}[Integral points: reduction to a bound]\label{thm:cond}
The following are equivalent: (i) every integral solution of $y^2=x^3-x^2-12$ has $x<20000$; (ii) the integral solutions of $y^2=x^3-x^2-12$ are exactly $(4,\pm 6)$ and $(12388,\pm 1378746)$. Lean: \lean{EllipticCurve3936b1.IntegralPoints.complete_of_bound}, \lean{EllipticCurve3936b1.IntegralPoints.bound_of_complete}.
\end{theorem}
```
<!-- QUOTES END -->
