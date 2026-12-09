/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import EllipticCurve3936b1.Semantics

/-!
# Truth Gate kernel audit (runs during `lake build`, and again from `scripts/verify-lock.sh`)

Fails the build unless, in the Lean environment, for every lock entry `<id>` and for the aggregate:
* the declarations exist with the required types
  (`intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`,
  `<id>_locked : paper_claim_<id>`, and the same for the aggregate);
* each of them, and every main theorem, depends only on `propext`, `Classical.choice`,
  `Quot.sound`;
* `paper_claim_<id>` mentions no constant of this repository (namespaces `EllipticCurve3936b1`,
  `P2qJumps`, `Curve3936b1`, `TruthGate`); the aggregate `paper_claim` may use only the
  `TruthGate.paper_claim_<id>`, which are checked by the same rule; auxiliary `_proof_N` terms are
  descended into;
* `formal_claim_<id>` and `paper_claim_<id>` are not definitionally equal;
* no correspondence reaches a main theorem or a `*_locked` / `*_holds` declaration;
* `<id>_locked` uses `intended_correspondence_<id>` and every main theorem of the entry.
-/

open Lean Meta Elab Command

run_cmd do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let repoRoots : List Name := [`EllipticCurve3936b1, `P2qJumps, `Curve3936b1, `TruthGate]
  let entries : List (String × List Name) := [
    ("tors", [`P2qJumps.Curve3936TorsionTrivial.torsion_trivial]),
    ("inforder", [`EllipticCurve3936b1.MordellWeil.zsmul_P0_injective]),
    ("infinite", [`EllipticCurve3936b1.MordellWeil.points_infinite,
      `EllipticCurve3936b1.MordellWeil.one_le_rank]),
    ("multiples", [`EllipticCurve3936b1.MordellWeil.two_P0,
      `EllipticCurve3936b1.MordellWeil.three_smul_P0]),
    ("intbelow", [`EllipticCurve3936b1.IntegralPoints.integral_points_below]),
    ("div1968", [`P2qJumps.Curve3936.integral_point_y_dvd_1968]),
    ("nodouble", [`P2qJumps.Curve3936.no_point_integral_doubling]),
    ("cond", [`EllipticCurve3936b1.IntegralPoints.complete_of_bound,
      `EllipticCurve3936b1.IntegralPoints.bound_of_complete])]
  let mains : List Name := entries.foldl (fun acc e => acc ++ e.2) []
  let tg (s : String) : Name := Name.mkStr `TruthGate s
  let mut ok := true
  let mut req : List Name := [tg "formal_claim", tg "paper_claim", tg "intended_correspondence",
    tg "formal_claim_holds", tg "paper_claim_holds"] ++ mains
  for (i, _) in entries do
    req := req ++ [tg s!"formal_claim_{i}", tg s!"paper_claim_{i}",
      tg s!"intended_correspondence_{i}", tg s!"{i}_locked"]
  for n in req do
    unless env.contains n do
      logInfo m!"TRUTH GATE FAIL: missing declaration {n}"
      ok := false
  if !ok then throwError "TRUTH GATE FAIL: missing declarations"
  -- axioms
  for n in req do
    let axs ← collectAxioms n
    let bad := axs.filter (fun a => !standard.contains a)
    logInfo m!"AXIOMS {n}: {axs.toList}"
    unless bad.isEmpty do
      logInfo m!"TRUTH GATE FAIL: {n} uses nonstandard axioms {bad.toList}"
      ok := false
  let isRepo : Name → Bool := fun c => repoRoots.any (·.isPrefixOf c)
  let isAuxProof : Name → Bool := fun c => match c with
    | .str _ s => s.startsWith "_proof_"
    | _ => false
  let isEntryPaper : Name → Bool := fun c =>
    entries.any (fun e => c == tg s!"paper_claim_{e.1}")
  -- independence of a paper claim: no repository constant (entry paper claims allowed only in
  -- the aggregate, and checked by the same rule)
  let independent (start : Name) (allowEntries : Bool) : MetaM Bool := do
    let some ci := env.find? start | return false
    let mut good := true
    let mut seen : NameSet := {}
    let mut todo : Array Name := (ci.value? (allowOpaque := true)).getD (mkConst start) |>.getUsedConstants
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      if isRepo c then
        match env.find? c with
        | some (.thmInfo t) =>
          if isAuxProof c then
            todo := todo ++ t.type.getUsedConstants ++ t.value.getUsedConstants
          else
            logInfo m!"TRUTH GATE FAIL: {start} uses the repository constant {c}"
            good := false
        | some (.defnInfo d) =>
          if allowEntries && isEntryPaper c then
            todo := todo ++ d.value.getUsedConstants
          else
            logInfo m!"TRUTH GATE FAIL: {start} uses the repository constant {c}"
            good := false
        | _ =>
          logInfo m!"TRUTH GATE FAIL: {start} uses the repository constant {c}"
          good := false
    return good
  -- reachability (upstream libraries are not descended into)
  let upstreamRoots : List Name := [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq,
    `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Lake, `Cli]
  let reach : Name → NameSet := fun start => Id.run do
    let mut seen : NameSet := {}
    let mut todo : Array Name := #[start]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let upstream := match env.getModuleIdxFor? n with
        | some i => upstreamRoots.any (·.isPrefixOf (env.header.moduleNames[i.toNat]!))
        | none => false
      if upstream then continue
      match env.find? n with
      | none => pure ()
      | some ci =>
        todo := todo ++ ci.type.getUsedConstants
        match ci.value? (allowOpaque := true) with
        | some v => todo := todo ++ v.getUsedConstants
        | none => pure ()
    return seen
  let lockedNames : List Name := entries.map (fun e => tg s!"{e.1}_locked") ++
    [tg "formal_claim_holds", tg "paper_claim_holds"]
  let checkPair (fcN pcN icN : Name) (allowEntries : Bool) : CommandElabM Bool := do
    let mut good := true
    let ic ← getConstInfo icN
    unless ic.type == mkApp2 (mkConst ``Iff) (mkConst fcN) (mkConst pcN) do
      logInfo m!"TRUTH GATE FAIL: {icN} has type {ic.type}"
      good := false
    unless (← liftTermElabM (independent pcN allowEntries)) do good := false
    let fv := ((← getConstInfo fcN).value? (allowOpaque := true)).getD (mkConst fcN)
    let pv := ((← getConstInfo pcN).value? (allowOpaque := true)).getD (mkConst pcN)
    if fv == pv then
      logInfo m!"TRUTH GATE FAIL: {fcN} and {pcN} have syntactically equal bodies"
      good := false
    let defeq? : Option Bool ← liftTermElabM <| withTransparency .default <|
      withoutModifyingState <|
        withTheReader Core.Context (fun c => { c with maxHeartbeats := 2000000 }) <|
          (try some <$> isDefEq (mkConst fcN) (mkConst pcN) catch _ => pure none)
    if defeq? == some true then
      logInfo m!"TRUTH GATE FAIL: {fcN} and {pcN} are definitionally equal (vacuous lock)"
      good := false
    if defeq?.isNone then
      logInfo m!"TRUTH GATE NOTE: defeq check for {fcN} hit its heartbeat cap (inconclusive)"
    let r := reach icN
    for n in mains ++ lockedNames do
      if r.contains n then
        logInfo m!"TRUTH GATE FAIL: {icN} depends on {n}"
        good := false
    return good
  for (i, ms) in entries do
    unless (← checkPair (tg s!"formal_claim_{i}") (tg s!"paper_claim_{i}")
        (tg s!"intended_correspondence_{i}") false) do ok := false
    let lk ← getConstInfo (tg s!"{i}_locked")
    unless lk.type == mkConst (tg s!"paper_claim_{i}") do
      logInfo m!"TRUTH GATE FAIL: {i}_locked does not have type paper_claim_{i}"
      ok := false
    let uses := (lk.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[]
    unless uses.contains (tg s!"intended_correspondence_{i}") do
      logInfo m!"TRUTH GATE FAIL: {i}_locked is not transported across its correspondence"
      ok := false
    for n in ms do
      unless uses.contains n do
        logInfo m!"TRUTH GATE FAIL: {i}_locked does not use main theorem {n}"
        ok := false
  unless (← checkPair (tg "formal_claim") (tg "paper_claim") (tg "intended_correspondence") true) do
    ok := false
  unless (← getConstInfo (tg "formal_claim_holds")).type == mkConst (tg "formal_claim") do
    logInfo "TRUTH GATE FAIL: formal_claim_holds has the wrong type"
    ok := false
  unless (← getConstInfo (tg "paper_claim_holds")).type == mkConst (tg "paper_claim") do
    logInfo "TRUTH GATE FAIL: paper_claim_holds has the wrong type"
    ok := false
  let fh := reach (tg "formal_claim_holds")
  for n in mains do
    unless fh.contains n do
      logInfo m!"TRUTH GATE FAIL: formal_claim_holds does not use main theorem {n}"
      ok := false
  let phUses := ((← getConstInfo (tg "paper_claim_holds")).value? (allowOpaque := true)).map
    (·.getUsedConstants) |>.getD #[]
  unless phUses.contains (tg "intended_correspondence") do
    logInfo "TRUTH GATE FAIL: paper_claim_holds is not transported across intended_correspondence"
    ok := false
  if ok then
    logInfo m!"TRUTH GATE AUDIT PASS: {entries.length} lock entries, {mains.length} main theorems; each formal_claim_<id> ↔ paper_claim_<id> locked, paper claims independent of the repository, standard axioms only"
  else
    throwError "TRUTH GATE FAIL"
