-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean
import Init.Data.BitVec.Basic
import Init.Omega
import Init.Grind
import Anneal.Auto
import AnnealAuto.Core
import AnnealAuto.Plugin

/-!
# In-Tree Compile-Time Guard & Stage Self-Tests (`AnnealAuto.SelfTest`)

Imported by `AnnealAuto.lean` so `ci/test_anneal_auto.py` compiles both
`AnnealAuto.Plugin` and these guard-sensitivity checks inside `bwrap`
(`LeanSandbox`) with `-DwarningAsError=true`.

Every check below is designed to fail compilation if the corresponding guard or
stage in `AnnealAuto.Core` or `AnnealAuto.Plugin` is disabled or weakened:
1. `tree_to_dag` cap enforcement (`omega` rejected on modular alignment at
   `> 50` while an uncapped control accepts the same proof).
2. Proof-only (`<= 25`) vs. uniform statement-inclusive (`<= 50`) anti-bloat
   ordering (a large `goalTy` in `(25, 50]` does not reject `assumption`, while
   a tight proof cap rejects multi-node proofs).
3. `auxLemmasExt` cache and local-declaration expansion (an earlier same-module
   `omega` populating `._proof_k` still triggers `tree_to_dag` rejection, and
   referencing a local `grind`-proved theorem still triggers the `Lean.Grind.*`
   ceiling ban).
4. Direct `Lean.Grind.*` term ban under default ceilings (with `.full` control).
5. Direct `div_lemma` (`runDivLemmaCore`) and `bv_bridge` (`runBvBridgeCore`,
   including after `intro x` for `withMainContext`) stages without fallback.
6. `AnnealAuto.Plugin` fail-closed `.full` rejection, `{propext}` discharge,
   `Iff`-split `Classical.choice` avoidance, and combined `Iff.intro`
   dual-filter rejection when both branches pass `<= 25` individually but the
   combined shared-DAG proof exceeds `25`.
-/

namespace AnnealAuto.SelfTest

open Lean Elab Meta Tactic
open AnnealAuto AnnealAuto.Plugin

/-- Build a shared binary DAG expression of depth `d` over
`op : Nat → Nat → Nat` and leaf `x : Nat`. Depth `d` has tree size
`2^(d+1) - 1` and DAG size `d + 2` (plus `op`), so `d = 6` yields
`tree/dag ≈ 16` per single occurrence (`<= 25`) and `> 30` (`> 25`) when
repeated 4x inside `Iff.intro`. -/
def mkSharedDagExpr (op x : Expr) : Nat → Expr
  | 0 => x
  | d + 1 =>
    let sub := mkSharedDagExpr op x d
    mkApp2 op sub sub

/-- Helper tactic asserting that `tryTacticUnderDualFilter` rejects `omega` on
`tree_to_dag` (`cap = 50`) while accepting it when uncapped (`none`), then
closes the goal via `runDivLemmaCore`. -/
private def assertOmegaT2DRejectedThenDivLemma : TacticM Unit := do
  let omegaTac : TacticM Unit := evalTactic (← `(tactic| omega))
  let s0 ← saveState
  match ← tryTacticUnderDualFilter .propextQuotSound (some fallbackT2DCap) omegaTac with
  | .rejectedByTreeToDag tree dag cap =>
    if cap != fallbackT2DCap || tree <= cap * max 1 dag then
      throwError "SelfTest: unexpected tree_to_dag rejection tuple ({tree}, {dag}, {cap})"
  | other =>
    let msg := match other with
      | .accepted t d => s!"accepted (tree={t}, dag={d})"
      | .tacticFailed => "tacticFailed"
      | .rejectedByCeiling bad => s!"rejectedByCeiling {bad.toList}"
      | .rejectedByTreeToDag t d c => s!"rejectedByTreeToDag ({t}, {d}, {c})"
    throwError "SelfTest: expected omega to be rejectedByTreeToDag (>50), got {msg}"
  restoreState s0
  -- Control: uncapped dual filter admits the exact same omega proof.
  match ← tryTacticUnderDualFilter .propextQuotSound none omegaTac with
  | .accepted _ _ => pure ()
  | _ => throwError "SelfTest: uncapped omega control unexpectedly failed"
  restoreState s0
  -- Positive direct `div_lemma` stage (no `simp`, no `omega`).
  match ← tryTacticUnderDualFilter .propextOnly (some generatedT2DCap) runDivLemmaCore with
  | .accepted _ _ => return
  | _ => throwError "SelfTest: runDivLemmaCore failed under propextOnly/cap-25"

/-! ## 1. `tree_to_dag` Cap, Uncapped Control, & Direct `div_lemma` -/

private theorem selftest_t2d_and_divlemma_right (base slot : Nat) (h : base % 8 = 0) :
    (base + slot * 8) % 8 = 0 := by
  run_tac assertOmegaT2DRejectedThenDivLemma

private theorem selftest_divlemma_left (base slot : Nat) (h : base % 8 = 0) :
    (base + 8 * slot) % 8 = 0 := by
  run_tac do
    match ← tryTacticUnderDualFilter .propextOnly (some generatedT2DCap) runDivLemmaCore with
    | .accepted _ _ => return
    | _ => throwError "SelfTest: runDivLemmaCore failed on left-multiplier variant"

private theorem selftest_divlemma_mul_add (base slot : Nat) (h : base % 8 = 0) :
    (slot * 8 + base) % 8 = 0 := by
  run_tac do
    match ← tryTacticUnderDualFilter .propextOnly (some generatedT2DCap) runDivLemmaCore with
    | .accepted _ _ => return
    | _ => throwError "SelfTest: runDivLemmaCore failed on mul-add variant"

private theorem selftest_divlemma_sum (a b : Nat) (ha : a % 4096 = 0) (hb : b % 4096 = 0) :
    (a + b) % 4096 = 0 := by
  run_tac do
    match ← tryTacticUnderDualFilter .propextOnly (some generatedT2DCap) runDivLemmaCore with
    | .accepted _ _ => return
    | _ => throwError "SelfTest: runDivLemmaCore failed on aligned-sum variant"

/-! ## 2. `auxLemmasExt` Same-Module Cache Bypass Regression -/

/-- Populate Lean's module-wide `auxLemmasExt` cache with `omega`'s bloated
`._proof_k` auxiliary for `(base + slot * 8) % 8 = 0`. -/
private theorem selftest_pte_warmup_aux_cache (base slot : Nat) (h : base % 8 = 0) :
    (base + slot * 8) % 8 = 0 := by
  omega

/-- Identical statement after `selftest_pte_warmup_aux_cache`: `omega` reuses
the cached `._proof_k` already present in `envBefore`, and `proofTreeToDag`
MUST still expand it and reject `tree_to_dag > 50`. -/
private theorem selftest_pte_cached_aux_still_rejected (base slot : Nat) (h : base % 8 = 0) :
    (base + slot * 8) % 8 = 0 := by
  run_tac assertOmegaT2DRejectedThenDivLemma

/-! ## 3. Direct `Lean.Grind.*` Term Ban & Local-Theorem Expansion -/

private theorem selftest_local_grind_helper (f : Nat → Nat) (a b : Nat)
    (h : f (a + 1) = b) : f (1 + a) = b := by
  grind

private theorem selftest_grind_ban_direct_and_local (f : Nat → Nat) (a b : Nat)
    (h : f (a + 1) = b) : f (1 + a) = b := by
  run_tac withMainContext do
    let s0 ← saveState
    -- (a) Direct `grind` MUST be rejected by `Lean.Grind.*` under quotsound.
    match ← tryTacticUnderDualFilter .propextQuotSound (some fallbackT2DCap)
        (evalTactic (← `(tactic| grind))) with
    | .rejectedByCeiling bad =>
      if !bad.any (fun n => n.toString.startsWith "Lean.Grind") then
        throwError "SelfTest: expected Lean.Grind.* rejection, got {bad.toList}"
    | _ => throwError "SelfTest: direct grind was not rejectedByCeiling under quotsound"
    restoreState s0
    -- (b) Indirect reference to a local `grind`-proved helper MUST also fail.
    let lctx ← getLCtx
    let fE := (lctx.findFromUserName? `f).get!.toExpr
    let aE := (lctx.findFromUserName? `a).get!.toExpr
    let bE := (lctx.findFromUserName? `b).get!.toExpr
    let hE := (lctx.findFromUserName? `h).get!.toExpr
    let useLocalHelper : TacticM Unit := do
      let g ← getMainGoal
      g.assign (mkApp4 (mkConst ``selftest_local_grind_helper) fE aE bE hE)
      replaceMainGoal []
    match ← tryTacticUnderDualFilter .propextQuotSound (some fallbackT2DCap) useLocalHelper with
    | .rejectedByCeiling bad =>
      if !bad.any (fun n => n.toString.startsWith "Lean.Grind") then
        throwError "SelfTest: expected local-helper Lean.Grind.* rejection, got {bad.toList}"
    | _ => throwError "SelfTest: local grind helper was not rejectedByCeiling"
    restoreState s0
    -- (c) Control: `.full` ceiling accepts `grind`.
    match ← tryTacticUnderDualFilter .full (some fallbackT2DCap)
        (evalTactic (← `(tactic| grind))) with
    | .accepted _ _ => return
    | _ => throwError "SelfTest: grind control failed under full ceiling"

/-! ## 4. Direct `bv_bridge` Stage & `withMainContext` After `intro x` -/

private theorem selftest_bv_bridge_propext_intro :
    ∀ x : BitVec 64,
      Anneal.BitVec.getMsbD
        (Anneal.BitVec.and
          (Anneal.BitVec.or x (BitVec.ofNat 64 (Nat.shiftLeft 1 63)))
          (Anneal.BitVec.not (BitVec.ofNat 64 (Nat.shiftLeft 1 1)))) 0 = true := by
  intro x
  run_tac do
    match ← tryTacticUnderDualFilter .propextOnly (some generatedT2DCap) runBvBridgeCore with
    | .accepted _ _ => return
    | _ => throwError "SelfTest: runBvBridgeCore failed on Anneal.BitVec after intro"

private theorem selftest_bv_bridge_std_intro :
    ∀ x : BitVec 64,
      ((x ||| (BitVec.ofNat 64 (1 <<< 63))) &&&
        (~~~(BitVec.ofNat 64 (1 <<< 1)))).getMsbD 0 = true := by
  intro x
  run_tac do
    match ← tryTacticUnderDualFilter .propextQuotSound (some generatedT2DCap) runBvBridgeCore with
    | .accepted _ _ => return
    | _ => throwError "SelfTest: runBvBridgeCore failed on std BitVec after intro"

/-! ## 5. Proof-Only vs. Statement Cap & `AnnealAuto.Plugin` Guards -/

set_option linter.unusedVariables false in
private theorem selftest_proof_only_cap_rejects_and_anti_bloat_preserved
    (op : Nat → Nat → Nat) (x : Nat) : True := by
  run_tac withMainContext do
    let env ← getEnv
    let opFVar := (← getLCtx).findFromUserName? `op |>.get! |>.toExpr
    let xFVar := (← getLCtx).findFromUserName? `x |>.get! |>.toExpr
    -- Depth-6 shared DAG yields statement-inclusive ratio ≈ 36, strictly in
    -- `(25, 50]`.
    let d6 := mkSharedDagExpr opFVar xFVar 6
    let eqTy := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) d6 d6
    let (sTree, sDag) ← proofTreeToDag env eqTy (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) d6)
    -- Verify our fixture's statement-inclusive ratio genuinely lies in
    -- `(25, 50]`.
    if sTree <= generatedT2DCap * max 1 sDag || sTree > fallbackT2DCap * max 1 sDag then
      throwError "SelfTest: fixture eqTy ratio ({sTree}/{sDag}) outside (25, 50]"
    -- Create a goal `h : eqTy |- eqTy` and prove it via 1-node `assumption`.
    -- Proof-only cap (25) + uniform statement cap (50) MUST accept
    -- `assumption` (confirming anti-bloat ordering is not inverted when
    -- `goalTy` is in `(25, 50]`).
    withLocalDeclD `hBig eqTy fun hFVar => do
      let g ← mkFreshExprMVar eqTy
      let (pTree, pDag) ← proofOnlyTreeToDag env hFVar
      if pTree > generatedT2DCap * max 1 pDag then
        throwError "SelfTest: 1-node assumption exceeded proof-only cap 25"
      let prevGoals ← getGoals
      setGoals [g.mvarId!]
      match ← tryTacticUnderDualFilter .propextOnly (some generatedT2DCap)
          (evalTactic (← `(tactic| assumption))) with
      | .accepted _ _ => pure ()
      | _ => throwError "SelfTest: assumption rejected on (25, 50] goalTy (anti-bloat inversion)"
      -- Tight proof cap (1) MUST reject `rfl` (`Eq.refl d6` has
      -- `pTree/pDag > 1`).
      let g2 ← mkFreshExprMVar eqTy
      setGoals [g2.mvarId!]
      match ← tryTacticUnderDualFilter .propextOnly (some 1)
          (evalTactic (← `(tactic| rfl))) with
      | .rejectedByTreeToDag _ _ 1 => pure ()
      | _ => throwError "SelfTest: tight proof cap (1) failed to reject Eq.refl d6"
      setGoals prevGoals
  exact trivial

private theorem selftest_plugin_fail_closed_full_and_discharges
    (base slot a b : Nat) (hMod : base % 8 = 0) :
    ((base + slot * 8) % 8 = 0) ∧ ((a + 1 ≤ b) ↔ (a < b)) := by
  constructor
  · run_tac do
      -- `evalPluginAuto .full` MUST fail closed.
      let mut threw := false
      try
        evalPluginAuto .full
      catch e =>
        let msg ← e.toMessageData.toString
        if (msg.splitOn "disabled in the native plugin").length > 1 then
          threw := true
      if !threw then
        throwError "SelfTest: evalPluginAuto .full did not fail closed"
      evalPluginAuto .propextOnly
  · run_tac do
      -- Force `omega`-only stages on `Iff`: unsplit `omega` leaks
      -- `Classical.choice` and is rejected; `iff-split` discharges cleanly.
      runPluginAuto .propextQuotSound
        (do pure #[("omega", some fallbackT2DCap, evalTactic (← `(tactic| omega)))])

set_option linter.unusedVariables false in
private theorem selftest_plugin_iff_split_combined_t2d_recheck
    (op : Nat → Nat → Nat) (f g : Nat → Nat) (x : Nat) : True := by
  run_tac withMainContext do
    let lctx ← getLCtx
    let opE := (lctx.findFromUserName? `op).get!.toExpr
    let fE := (lctx.findFromUserName? `f).get!.toExpr
    let gE := (lctx.findFromUserName? `g).get!.toExpr
    let xE := (lctx.findFromUserName? `x).get!.toExpr
    -- Depth-6 shared DAG: single branch `Eq.refl (f d6)` has
    -- `pTree/pDag ≈ 16 <= 25`, while combined `Iff.intro` repeats `d6` 4x so
    -- `pTree/pDag > 25`.
    let d6 := mkSharedDagExpr opE xE 6
    let fd6 := mkApp fE d6
    let gd6 := mkApp gE d6
    let pTy := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) fd6 fd6
    let qTy := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) gd6 gd6
    let iffTy := mkApp2 (mkConst ``Iff) pTy qTy
    let goalMVar ← mkFreshExprMVar iffTy
    let prevGoals ← getGoals
    setGoals [goalMVar.mvarId!]
    let rflOnly : TacticM (Array (String × Option Nat × TacticM Unit)) := do
      pure #[("rfl", some generatedT2DCap, evalTactic (← `(tactic| rfl)))]
    let mut rejectedCombined := false
    try
      runPluginAuto .propextOnly rflOnly
    catch e =>
      let msg ← e.toMessageData.toString
      if (msg.splitOn "iff-split: tree_to_dag=").length > 1 &&
          (msg.splitOn "> cap 25").length > 1 then
        rejectedCombined := true
      else
        throwError "SelfTest: unexpected plugin iff-split error:\n{msg}"
    if !rejectedCombined then
      throwError "SelfTest: plugin iff-split failed to reject combined tree_to_dag > 25"
    setGoals prevGoals
  exact trivial

end AnnealAuto.SelfTest
