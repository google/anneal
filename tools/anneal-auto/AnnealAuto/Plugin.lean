-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean
import AnnealAuto.Core

/-!
# Builtin-Registered Native Plugin for `Anneal.Auto` (`AnnealAuto.Plugin`)

Compiles into a standalone shared library (`libAnnealAuto_Plugin.so`) linking
solely against `libleanshared` (zero `import Anneal.*`, no `Init.Grind`,
zero `import Init.Data.BitVec.Lemmas`). When built and loaded manually via
`lean --plugin=libAnnealAuto_Plugin.so`, proof files import **only**
object-level `Anneal.Auto` (or `Anneal.Auto.LinCert`) — zero `import Lean` —
matching `omega`'s elaboration wall time and RSS (`cargo-anneal` target-build
wiring and sandboxed CI `.so` harnesses remain separate follow-up work) while
delivering:

1. **Strict Anti-Bloat Discharge Ordering (Zero `grind`, Zero `bv_decide`):**
   - `rfl/assumption` (`{propext}`, `tree_to_dag <= 25`)
   - closed ground `decide` (`{propext}`, `tree_to_dag <= 25`)
   - `div_lemma` (`{propext}`, `tree_to_dag <= 25`)
   - `bv_bridge` (`{propext}` / statement-imposed `{propext, Quot.sound}`,
     `tree_to_dag <= 25`, zero `Classical.choice`)
   - `lin_cert` (`{propext}`, `tree_to_dag <= 25`)
   - dual-filtered `omega` / `bv_omega` (`{propext, Quot.sound}`,
     aux-inclusive `tree_to_dag <= 50`, with `Iff` splitting and combined
     dual-filter verification on the assembled `Iff.intro` proof).
2. **Mandatory Aux-Inclusive Dual Post-Tactic Filter:**
   Rejects any candidate proof whose transitive axioms violate the ceiling,
   whose constants touch `Lean.Grind.*` or compiler reflection, whose
   proof-and-auxiliary `tree_to_dag` ratio exceeds the stage cap (`<= 25`
   generated, `<= 50` fallback), or whose statement-inclusive `tree_to_dag`
   ratio exceeds the uniform cap (`<= 50`). No `tree_to_dag`-bypassing or
   `grind`-enabling tactic is registered in the production plugin binary.
3. **Out-of-Tree Builtin Registration:**
   Registers parsers via `@[builtin_tactic_parser]` and elaborators via
   `builtin_initialize tacticElabAttribute.addBuiltin` (avoiding
   `@[builtin_tactic]`'s compile-time syntax-kind check on out-of-tree plugins).
-/

namespace AnnealAuto.Plugin

open Lean Elab Meta Tactic
open AnnealAuto

/-- Runtime provenance tag distinguishing native plugin execution. -/
@[noinline] def pluginImplTag (_ : Unit) : String := "NATIVE_PLUGIN"

private def formatRatioX100 (tree dag : Nat) : String :=
  let r := tree * 100 / max 1 dag
  s!"{r / 100}.{(r % 100) / 10}{r % 10}"

/-- Run the dual-filtered plugin discharge chain on the current main goal.
Builds stages per goal via `mkStages` (so split `Iff` subgoals evaluate
`isClosedGroundGoal` independently for `decide`), never invokes `grind` or
`bv_decide`, and re-checks the assembled `Iff.intro` proof under the combined
dual filter when `Iff` splitting fires (propagating inner branch rejection and
budget diagnostics when `iff-split` fails). -/
partial def runPluginAuto (ceiling : AxiomCeiling)
    (mkStages : TacticM (Array (String × Option Nat × TacticM Unit)))
    (allowIffSplit : Bool := true)
    (subDiagRef? : Option (IO.Ref (Array String × Array String × Bool)) := none) :
    TacticM Unit := focus do
  if ceiling == .full then
    throwError "anneal_auto ({pluginImplTag ()}): ceiling 'full' / grind is disabled in the native plugin (expected propext or quotsound)"
  let origMvar ← getMainGoal
  let origTrackedMVars ← collectGoalContextMVars origMvar
  let envBeforeAll ← getEnv
  let stagesSpec ← mkStages
  let mut tried : Array String := #[]
  let mut rejectedCeiling : Array String := #[]
  let mut rejectedT2D : Array String := #[]
  let mut budgetExhausted : Bool := false

  let canIffSplit :=
    allowIffSplit && ((← instantiateMVars (← getMainTarget)).consumeMData).isAppOfArity ``Iff 2
  let iffReserve := if canIffSplit then 2 else 0

  for idx in [:stagesSpec.size] do
    let ctx ← readThe Core.Context
    if ctx.maxHeartbeats > 0 then
      let cur ← IO.getNumHeartbeats
      if cur - ctx.initHeartbeats >= ctx.maxHeartbeats then
        budgetExhausted := true
        break
    let (label, cap?, tac) := stagesSpec[idx]!
    let remainingStages := stagesSpec.size - idx + iffReserve
    tried := tried.push label
    match ← tryTacticUnderDualFilter ceiling cap? tac remainingStages with
    | .accepted _ _ => return
    | .tacticFailed => pure ()
    | .rejectedByCeiling bad =>
      rejectedCeiling := rejectedCeiling.push s!"{label}: {bad.toList}"
    | .rejectedByTreeToDag tree dag cap =>
      rejectedT2D := rejectedT2D.push
        s!"{label}: tree_to_dag={formatRatioX100 tree dag} (tree={tree}, dag={dag}) > cap {cap}"

  if !budgetExhausted then
    let ctx ← readThe Core.Context
    if ctx.maxHeartbeats > 0 then
      let cur ← IO.getNumHeartbeats
      if cur - ctx.initHeartbeats >= ctx.maxHeartbeats then
        budgetExhausted := true

  if canIffSplit && !budgetExhausted then
    tried := tried.push "iff-split"
    let s ← saveState
    let subDiagRef ← IO.mkRef (#[], #[], false)
    let hasT2DCap := stagesSpec.any (fun (_, c?, _) => c?.isSome)
    let combinedCap? : Option Nat :=
      if !hasT2DCap then none
      else if ceiling == .propextOnly then some generatedT2DCap
      else some fallbackT2DCap
    try
      runOnSplitIff
        (runPluginAuto ceiling mkStages (allowIffSplit := false) (subDiagRef? := some subDiagRef))
      match ← checkGoalAndProofUnderDualFilter ceiling envBeforeAll combinedCap?
          origMvar origTrackedMVars with
      | .accepted _ _ => return
      | .tacticFailed =>
        restoreState s
      | .rejectedByCeiling bad =>
        restoreState s
        rejectedCeiling := rejectedCeiling.push s!"iff-split: {bad.toList}"
      | .rejectedByTreeToDag tree dag cap =>
        restoreState s
        rejectedT2D := rejectedT2D.push
          s!"iff-split: tree_to_dag={formatRatioX100 tree dag} (tree={tree}, dag={dag}) > cap {cap}"
    catch e =>
      if e.isInterrupt then
        throw e
      restoreState s
      let (subRej, subT2D, subBudget) ← subDiagRef.get
      for r in subRej do
        rejectedCeiling := rejectedCeiling.push s!"iff-split/{r}"
      for t in subT2D do
        rejectedT2D := rejectedT2D.push s!"iff-split/{t}"
      if subBudget then
        budgetExhausted := true

  if let some ref := subDiagRef? then
    ref.modify fun (prevRej, prevT2D, prevBudget) =>
      (prevRej ++ rejectedCeiling, prevT2D ++ rejectedT2D, prevBudget || budgetExhausted)

  let tgt ← instantiateMVars (← getMainTarget)
  let mut notes := ""
  if !rejectedCeiling.isEmpty then
    notes := notes ++ s!"\n  rejected by ceiling: {rejectedCeiling.toList}"
  if !rejectedT2D.isEmpty then
    notes := notes ++ s!"\n  rejected by tree_to_dag: {rejectedT2D.toList}"
  if budgetExhausted then
    notes := notes ++ "\n  stopped: declaration maxHeartbeats budget exhausted"
  throwError "anneal_auto ({pluginImplTag ()}) failed under axiom ceiling {ceiling.label}\n  tried: {tried.toList}{notes}\n  remaining goal: {tgt}"

/-- Build the anti-bloat stage sequence:
`rfl/assumption` -> `decide` -> `div_lemma` -> `bv_bridge` -> `lin_cert` ->
dual-filtered `omega` -> dual-filtered `bv_omega` (no `grind`/`bv_decide`). -/
private def mkStandardStages (ceiling : AxiomCeiling) (useT2D : Bool := true) :
    TacticM (Array (String × Option Nat × TacticM Unit)) := do
  let genCap := if useT2D then some generatedT2DCap else none
  let fbCap := if useT2D then some fallbackT2DCap else none
  let mut stages : Array (String × Option Nat × TacticM Unit) := #[
    ("rfl/assumption", genCap, evalTactic (← `(tactic| first | rfl | assumption)))
  ]
  if ← isClosedGroundGoal then
    stages := stages.push ("decide", genCap, evalTactic (← `(tactic| decide)))
  stages := stages.push ("div_lemma", genCap, runDivLemmaCore)
  stages := stages.push ("bv_bridge", genCap, runBvBridgeCore)
  stages := stages.push ("lin_cert", genCap, runLinCertCore)
  if ceiling == .propextQuotSound then
    stages := stages.push ("omega", fbCap, evalTactic (← `(tactic| omega)))
    stages := stages.push ("bv_omega", fbCap, evalTactic (← `(tactic| bv_omega)))
  return stages

def evalPluginAuto (ceiling : AxiomCeiling) : TacticM Unit := do
  if ceiling == .full then
    throwError "anneal_auto ({pluginImplTag ()}): ceiling 'full' / grind is disabled in the native plugin (expected propext or quotsound)"
  runPluginAuto ceiling (mkStandardStages ceiling (useT2D := true))

def evalPluginLinCertOnly : TacticM Unit := do
  runPluginAuto .propextOnly (pure #[("lin_cert", some generatedT2DCap, runLinCertCore)])

open Lean.Parser in
@[builtin_tactic_parser] def stxAnnealAuto :=
  leading_parser nonReservedSymbol "anneal_auto" >>
    optional (atomic ("(" >> nonReservedSymbol "ceiling") >> ":=" >> ident >> ")")

open Lean.Parser in
@[builtin_tactic_parser] def stxAnnealAutoPropext :=
  leading_parser nonReservedSymbol "anneal_auto_propext"

open Lean.Parser in
@[builtin_tactic_parser] def stxAnnealAutoLinCertOnly :=
  leading_parser nonReservedSymbol "anneal_auto_lincert_only"

open Lean.Parser in
@[builtin_tactic_parser] def stxLinCert :=
  leading_parser nonReservedSymbol "lin_cert"

open Lean.Parser in
@[builtin_tactic_parser] def stxDivLemma :=
  leading_parser nonReservedSymbol "div_lemma"

open Lean.Parser in
@[builtin_tactic_parser] def stxBvBridge :=
  leading_parser nonReservedSymbol "bv_bridge"

def bEvalAnnealAuto : Tactic := fun stx => do
  let optArg := stx[1]
  let ceiling ←
    if optArg.isNone then
      pure AxiomCeiling.propextQuotSound
    else
      let idStx := if optArg.getNumArgs == 5 then optArg[3] else optArg[0][3]
      match idStx.getId with
      | `propext => pure AxiomCeiling.propextOnly
      | `quotsound => pure AxiomCeiling.propextQuotSound
      | other =>
        throwErrorAt idStx
          "unknown anneal_auto plugin ceiling '{other}' (expected propext or quotsound; grind/full is disabled in the native plugin)"
  evalPluginAuto ceiling

def bEvalAnnealAutoPropext : Tactic := fun _ => evalPluginAuto .propextOnly
def bEvalAnnealAutoLinCertOnly : Tactic := fun _ => evalPluginLinCertOnly
def bEvalLinCert : Tactic := fun _ =>
  runPluginAuto .propextOnly
    (pure #[("lin_cert", some generatedT2DCap, runLinCertCore)])
    (allowIffSplit := false)
def bEvalDivLemma : Tactic := fun _ =>
  runPluginAuto .propextOnly
    (pure #[("div_lemma", some generatedT2DCap, runDivLemmaCore)])
    (allowIffSplit := false)
def bEvalBvBridge : Tactic := fun _ =>
  runPluginAuto .propextQuotSound
    (pure #[("bv_bridge", some generatedT2DCap, runBvBridgeCore)])
    (allowIffSplit := false)

-- Out-of-tree plugins cannot use `@[builtin_tactic]` (its compile-time
-- syntax-kind check only sees core parser tables); register elaborators
-- directly via `tacticElabAttribute.addBuiltin`.
builtin_initialize
  tacticElabAttribute.addBuiltin `AnnealAuto.Plugin.stxAnnealAuto
    `AnnealAuto.Plugin.bEvalAnnealAuto bEvalAnnealAuto
  tacticElabAttribute.addBuiltin `AnnealAuto.Plugin.stxAnnealAutoPropext
    `AnnealAuto.Plugin.bEvalAnnealAutoPropext bEvalAnnealAutoPropext
  tacticElabAttribute.addBuiltin `AnnealAuto.Plugin.stxAnnealAutoLinCertOnly
    `AnnealAuto.Plugin.bEvalAnnealAutoLinCertOnly bEvalAnnealAutoLinCertOnly
  tacticElabAttribute.addBuiltin `AnnealAuto.Plugin.stxLinCert
    `AnnealAuto.Plugin.bEvalLinCert bEvalLinCert
  tacticElabAttribute.addBuiltin `AnnealAuto.Plugin.stxDivLemma
    `AnnealAuto.Plugin.bEvalDivLemma bEvalDivLemma
  tacticElabAttribute.addBuiltin `AnnealAuto.Plugin.stxBvBridge
    `AnnealAuto.Plugin.bEvalBvBridge bEvalBvBridge

end AnnealAuto.Plugin
