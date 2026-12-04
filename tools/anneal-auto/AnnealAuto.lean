-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean
import Lean.Replay
import Init.Data.BitVec.Basic
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.Int.Lemmas
import Init.Data.Int.Order
import Init.Omega
import Init.Grind
import Anneal.Auto
import AnnealAuto.SimpAttr
import AnnealAuto.Core
import AnnealAuto.SelfTest

/-!
# Untrusted Residual-Obligation Discharger & Deferred Certificate Helper (`AnnealAuto`)

Lives under `tools/anneal-auto/` (outside Pass-1 `theory/`) so
`TrustedBoundary.lean`'s Pass-1 `theory/` syntax and import allowlists remain
untouched and zero-TCB. This frontend is standalone (not yet bundled into
`cargo-anneal` target builds or wired into `con-ron`; integrating it into crate
verification is future work).

For standalone zero-`import Lean` elaboration matching `omega`'s wall time and
RSS, `AnnealAuto.Plugin` (`tools/anneal-auto/AnnealAuto/Plugin.lean`) can be
built manually into `libAnnealAuto_Plugin.so` and loaded via
`lean --plugin=libAnnealAuto_Plugin.so` so proof files import only object-level
`Anneal.Auto` (`cargo-anneal` `--plugin` wiring and sandboxed CI `.so` harness
integration remain separate follow-up work).

Provides:
1. **`@[anneal_simp]` curated simp set:** populated with `{propext}`-only
   `Anneal.BitVec`, `Anneal.Auto.LinCert`, `Anneal.Auto`, and core `Nat`/`Bool`
   lemmas, plus `*_std` syntax bridges for `Init.Data.BitVec.Basic`'s
   `&&&`/`|||`/`^^^`/`~~~` operators (gated by `AxiomCeiling`).
2. **Dual Post-Tactic Filter (via `AnnealAuto.Core`):** walks every candidate
   proof term and stage-added auxiliary declaration before accepting it,
   enforcing BOTH `Lean.collectAxioms` (`{propext}` / `{propext, Quot.sound}` /
   explicit opt-in `full`, unconditionally banning compiler reflection and
   banning `Lean.Grind.*` on default ceilings) AND aux-inclusive
   `tree_to_dag` bounds (`<= 25` for generated `Anneal.Auto` stages, `<= 50`
   for `omega`/`bv_omega`).
3. **Anti-Bloat Discharge Ordering (`anneal_auto`):**
   - `{propext}`: `rfl`/`assumption` -> closed ground `decide` ->
     `div_lemma` -> `bv_bridge` -> `simp only [anneal_simp, *]` -> `lin_cert`.
   - `{propext, Quot.sound}` (default): above + dual-filtered `omega` /
     `bv_omega` (with `Iff` split fallback preventing `Classical.choice` leaks).
   - Explicit opt-in `(ceiling := full)`: retains `grind` solely for explicit
     opt-in congruence-closure tests; never enabled under default ceilings and
     omitted entirely from `AnnealAuto.Plugin`.
4. **Core `Lean.addDecl` deferred certificate helper (`addDeferredThm`,
   `addDeferredEqThm`, `replayDiffCheck`).**
-/

namespace AnnealAuto

open Lean Elab Meta Tactic
open Anneal.InitLemmas Anneal.BitVec Anneal.Auto.LinCert Anneal.Auto

/-! ## 1. Constructive `@[anneal_simp]` Lemmas (`{propext}`-only) -/

attribute [anneal_simp]
  Bool.true_and Bool.and_true Bool.false_and Bool.and_false
  Bool.true_or Bool.or_true Bool.false_or Bool.or_false
  Bool.not_true Bool.not_false Bool.not_not
  Anneal.BitVec.getLsbD_ofNat Anneal.BitVec.getLsbD_zero Anneal.BitVec.getLsbD_allOnes
  Anneal.BitVec.getLsbD_and Anneal.BitVec.getLsbD_or Anneal.BitVec.getLsbD_xor
  Anneal.BitVec.getLsbD_not Anneal.BitVec.getLsbD_shl Anneal.BitVec.getLsbD_ushr
  Anneal.BitVec.getLsbD_setWidth
  Anneal.BitVec.getMsbD_ofNat Anneal.BitVec.getMsbD_zero Anneal.BitVec.getMsbD_allOnes
  Anneal.BitVec.getMsbD_and Anneal.BitVec.getMsbD_or Anneal.BitVec.getMsbD_xor
  Anneal.BitVec.getMsbD_not Anneal.BitVec.getMsbD_shl Anneal.BitVec.getMsbD_ushr
  Anneal.BitVec.getMsbD_setWidth
  Anneal.BitVec.and_allOnes Anneal.BitVec.allOnes_and
  Anneal.BitVec.and_zero Anneal.BitVec.zero_and
  Anneal.BitVec.or_zero Anneal.BitVec.zero_or
  Anneal.BitVec.xor_zero Anneal.BitVec.zero_xor
  Anneal.BitVec.not_zero_eq_allOnes Anneal.BitVec.not_allOnes_eq_zero
  Anneal.Auto.LinCert.nat_add_mul_mod_self_right
  Anneal.Auto.LinCert.nat_add_mul_mod_self_left
  Anneal.Auto.LinCert.nat_mul_add_mod_self_left
  Anneal.Auto.LinCert.nat_mul_add_mod_self_right
  Anneal.Auto.LinCert.nat_mul_mod_left
  Anneal.Auto.LinCert.nat_mul_mod_right
  Anneal.Auto.bv_toNat_lt Anneal.Auto.int_not_ofNat_lt_zero
  Nat.add_zero Nat.zero_add Nat.mul_zero Nat.zero_mul Nat.mul_one Nat.one_mul
  Nat.mod_self Nat.zero_mod

/-- Definitional bridges so `simp only [anneal_simp]` matches
`Init.Data.BitVec.Basic` syntax (`x &&& y`, `x ||| y`, `x ^^^ y`, `~~~x`,
`x.getMsbD i`, `x.getLsbD i`). These `*_std` bridge statements reference the
core `BitVec` operators (which themselves depend on `Quot.sound` in Lean) and
only fire on goals already using those operators; `anneal_auto`'s axiom gate
rejects them under `(ceiling := propext)` and admits them under
`(ceiling := quotsound)`. Goals stated with `Anneal.BitVec.{and,or,not}` use
the `{propext}`-only `Anneal.BitVec.*` lemmas directly. -/
@[anneal_simp] theorem bv_getMsbD_and_std {w : Nat} (a b : BitVec w) (i : Nat) :
    (a &&& b).getMsbD i = (a.getMsbD i && b.getMsbD i) :=
  Anneal.BitVec.getMsbD_and a b i

@[anneal_simp] theorem bv_getMsbD_or_std {w : Nat} (a b : BitVec w) (i : Nat) :
    (a ||| b).getMsbD i = (a.getMsbD i || b.getMsbD i) :=
  Anneal.BitVec.getMsbD_or a b i

@[anneal_simp] theorem bv_getMsbD_xor_std {w : Nat} (a b : BitVec w) (i : Nat) :
    (a ^^^ b).getMsbD i = (a.getMsbD i != b.getMsbD i) :=
  Anneal.BitVec.getMsbD_xor a b i

@[anneal_simp] theorem bv_getMsbD_not_std {w : Nat} (a : BitVec w) (i : Nat) :
    (~~~a).getMsbD i = (decide (i < w) && !a.getMsbD i) :=
  Anneal.BitVec.getMsbD_not a i

@[anneal_simp] theorem bv_getMsbD_ofNat_std (w n i : Nat) :
    (BitVec.ofNat w n).getMsbD i = (decide (i < w) && n.testBit (w - 1 - i)) :=
  Anneal.BitVec.getMsbD_ofNat w n i

@[anneal_simp] theorem bv_getLsbD_and_std {w : Nat} (a b : BitVec w) (i : Nat) :
    (a &&& b).getLsbD i = (a.getLsbD i && b.getLsbD i) :=
  Anneal.BitVec.getLsbD_and a b i

@[anneal_simp] theorem bv_getLsbD_or_std {w : Nat} (a b : BitVec w) (i : Nat) :
    (a ||| b).getLsbD i = (a.getLsbD i || b.getLsbD i) :=
  Anneal.BitVec.getLsbD_or a b i

@[anneal_simp] theorem bv_getLsbD_xor_std {w : Nat} (a b : BitVec w) (i : Nat) :
    (a ^^^ b).getLsbD i = (a.getLsbD i != b.getLsbD i) :=
  Anneal.BitVec.getLsbD_xor a b i

@[anneal_simp] theorem bv_getLsbD_not_std {w : Nat} (a : BitVec w) (i : Nat) :
    (~~~a).getLsbD i = (decide (i < w) && !a.getLsbD i) :=
  Anneal.BitVec.getLsbD_not a i

@[anneal_simp] theorem bv_getLsbD_ofNat_std (w n i : Nat) :
    (BitVec.ofNat w n).getLsbD i = (decide (i < w) && n.testBit i) :=
  Anneal.BitVec.getLsbD_ofNat w n i

@[anneal_simp] theorem nat_add_mul_mod_self_right_std (a b c : Nat) :
    (a + b * c) % c = a % c :=
  Anneal.Auto.LinCert.nat_add_mul_mod_self_right a b c

/-! ## 2. Standalone Tactics (`lin_cert`, `div_lemma`, `bv_bridge`) -/

private def formatRatioX100 (tree dag : Nat) : String :=
  let r := tree * 100 / max 1 dag
  s!"{r / 100}.{(r % 100) / 10}{r % 10}"

/-- Run a single standalone tactic under the mandatory dual post-tactic filter
(`CollectAxioms <= ceiling` AND aux-inclusive `tree_to_dag <= generatedT2DCap`),
matching `AnnealAuto.Plugin`'s standalone tactic invariants. -/
private def runStandaloneDualFiltered (label : String) (ceiling : AxiomCeiling)
    (tac : TacticM Unit) : TacticM Unit := focus do
  match ← tryTacticUnderDualFilter ceiling (some generatedT2DCap) tac with
  | .accepted _ _ => return
  | .tacticFailed =>
    let tgt ← instantiateMVars (← getMainTarget)
    throwError "{label} failed under axiom ceiling {ceiling.label}\n  remaining goal: {tgt}"
  | .rejectedByCeiling bad =>
    throwError "{label} rejected under axiom ceiling {ceiling.label}: {bad.toList}"
  | .rejectedByTreeToDag tree dag cap =>
    throwError "{label} rejected by tree_to_dag={formatRatioX100 tree dag} (tree={tree}, dag={dag}) > cap {cap}"

/-- Focus on the main goal and discharge it with `Anneal.Auto.LinCert` under
the `{propext}` dual filter while keeping sibling goals in the goal list. -/
def runLinCert : TacticM Unit :=
  runStandaloneDualFiltered "lin_cert" .propextOnly runLinCertCore

elab "lin_cert" : tactic => runLinCert
elab "div_lemma" : tactic =>
  runStandaloneDualFiltered "div_lemma" .propextOnly runDivLemmaCore
elab "bv_bridge" : tactic =>
  runStandaloneDualFiltered "bv_bridge" .propextQuotSound runBvBridgeCore

/-! ## 3. `anneal_auto` Discharge Chain with Dual Post-Tactic Filter -/

/-- Run the dual-filtered discharge chain focused on the current main goal,
keeping sibling goals in the goal list and gating `using` hints, post-tactic
metavariable assignments, transitive axioms (including `Lean.Grind.*` ban on
default ceilings), and aux-inclusive `tree_to_dag` bounds (proof + aux `<= 25`
generated / `<= 50` fallback, uniform statement + proof + aux `<= 50`). -/
partial def runAnnealAuto (ceiling : AxiomCeiling) (usingTerms : Array Term := #[])
    (allowIffSplit : Bool := true)
    (subDiagRef? : Option (IO.Ref (Array String × Array String × Bool)) := none) :
    TacticM Unit := focus do
  let origMvar ← getMainGoal
  let origTrackedMVars ← collectGoalContextMVars origMvar
  let envBeforeAll ← getEnv
  for idx in [:usingTerms.size] do
    let hName := Name.mkSimple s!"_anneal_hint_{idx}"
    let t := usingTerms[idx]!
    let (hintExpr, hintTy) ← withMainContext do
      let e ← Term.elabTerm t none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      let ty ← instantiateMVars (← inferType e)
      if e.hasSorry || e.hasSyntheticSorry then
        throwError "anneal_auto failed under axiom ceiling {ceiling.label}\n  rejected by ceiling: [sorryAx] (using hint)"
      if e.hasExprMVar || ty.hasExprMVar then
        throwError "anneal_auto failed under axiom ceiling {ceiling.label}: using hint has unassigned metavariables"
      let badHint ← disallowedExprAxiomsWithAux ceiling (some envBeforeAll) e
      let badHintTy ← disallowedExprAxiomsWithAux ceiling (some envBeforeAll) ty
      let bad := badHint ++ badHintTy
      if !bad.isEmpty then
        throwError "anneal_auto failed under axiom ceiling {ceiling.label}\n  rejected by ceiling: {bad.toList} (using hint)"
      return (e, ty)
    let mvar ← getMainGoal
    let (_, mvar') ← mvar.note hName hintExpr hintTy
    replaceMainGoal [mvar']

  let checkOrigProof (t2dCap? : Option Nat) : TacticM DualFilterResult :=
    checkGoalAndProofUnderDualFilter ceiling envBeforeAll t2dCap? origMvar origTrackedMVars

  let mut tried : Array String := #[]
  let mut rejected : Array String := #[]
  let mut rejectedT2D : Array String := #[]
  let mut budgetExhausted : Bool := false

  let runStage (label : String) (cap? : Option Nat) (tac : TacticM Unit)
      (remainingStages : Nat) (rej : Array String) (rejT2D : Array String) :
      TacticM (Bool × Array String × Array String) := do
    let s ← saveState
    match ← tryTacticUnderDualFilter ceiling cap? tac remainingStages with
    | .tacticFailed => return (false, rej, rejT2D)
    | .rejectedByCeiling bad =>
      return (false, rej.push s!"{label}: {bad.toList}", rejT2D)
    | .rejectedByTreeToDag tree dag cap =>
      return (false, rej, rejT2D.push
        s!"{label}: tree_to_dag={formatRatioX100 tree dag} (tree={tree}, dag={dag}) > cap {cap}")
    | .accepted _ _ =>
      match ← checkOrigProof cap? with
      | .accepted _ _ => return (true, rej, rejT2D)
      | .tacticFailed =>
        restoreState s
        return (false, rej, rejT2D)
      | .rejectedByCeiling bad =>
        restoreState s
        return (false, rej.push s!"{label}: {bad.toList}", rejT2D)
      | .rejectedByTreeToDag tree dag cap =>
        restoreState s
        return (false, rej, rejT2D.push
          s!"{label}: tree_to_dag={formatRatioX100 tree dag} (tree={tree}, dag={dag}) > cap {cap}")

  let genCap := some generatedT2DCap
  let fbCap := some fallbackT2DCap
  let mut stages : Array (String × Option Nat × TacticM Unit) := #[
    -- Stage 1 ({propext}): rfl / assumption
    ("rfl/assumption", genCap, evalTactic (← `(tactic| first | rfl | assumption)))
  ]
  -- Stage 2 ({propext}): closed ground decide (avoids Decidable towers).
  if ← isClosedGroundGoal then
    stages := stages.push ("decide", genCap, evalTactic (← `(tactic| decide)))
  -- Stage 3 ({propext}): `DivLemma` compact modular alignment stage.
  stages := stages.push ("div_lemma", genCap, runDivLemmaCore)
  -- Stage 4 ({propext} / statement-imposed `{propext, Quot.sound}`):
  -- funext-free `BitVec` <-> `Nat.testBit` bridge (no `BitVec.Lemmas`).
  stages := stages.push ("bv_bridge", genCap, runBvBridgeCore)
  -- Stage 5 ({propext}): `simp only [anneal_simp, *]`, ground Bool, `rfl`.
  stages := stages.push ("simp only [anneal_simp, *]", genCap, do
    evalTactic (← `(tactic| simp only [anneal_simp, *]))
    if !(← getGoals).isEmpty then
      reduceClosedBoolsInGoal
      evalTactic (← `(tactic| try simp only [anneal_simp, *]))
    if !(← getGoals).isEmpty then
      evalTactic (← `(tactic| first | rfl | assumption | decide)))
  -- Stage 6 ({propext}): `Anneal.Auto.LinCert` reflective Farkas checker.
  stages := stages.push ("lin_cert", genCap, runLinCertCore)
  -- Stage 7 ({propext, Quot.sound}): dual-filtered `omega` / `bv_omega`.
  if ceiling == .propextQuotSound || ceiling == .full then
    stages := stages.push ("omega", fbCap, evalTactic (← `(tactic| omega)))
    stages := stages.push ("bv_omega", fbCap, evalTactic (← `(tactic| bv_omega)))
  -- Stage 8 (explicit opt-in `full` only): `grind` (banned on default ceilings
  -- and omitted entirely from `AnnealAuto.Plugin`).
  if ceiling == .full then
    stages := stages.push ("grind", fbCap, evalTactic (← `(tactic| grind)))

  let canIffSplit :=
    allowIffSplit && ((← instantiateMVars (← getMainTarget)).consumeMData).isAppOfArity ``Iff 2
  let iffReserve := if canIffSplit then 2 else 0

  for idx in [:stages.size] do
    let ctx ← readThe Core.Context
    if ctx.maxHeartbeats > 0 then
      let cur ← IO.getNumHeartbeats
      if cur - ctx.initHeartbeats >= ctx.maxHeartbeats then
        budgetExhausted := true
        break
    let (label, cap?, tac) := stages[idx]!
    let remainingStages := stages.size - idx + iffReserve
    tried := tried.push label
    let (ok, rej', rejT2D') ← runStage label cap? tac remainingStages rejected rejectedT2D
    rejected := rej'
    rejectedT2D := rejT2D'
    if ok then return

  if !budgetExhausted then
    let ctx ← readThe Core.Context
    if ctx.maxHeartbeats > 0 then
      let cur ← IO.getNumHeartbeats
      if cur - ctx.initHeartbeats >= ctx.maxHeartbeats then
        budgetExhausted := true

  -- If an unsplit `<->` goal failed (e.g. `omega` leaked `Classical.choice`),
  -- split via `Iff.intro` and discharge each direction independently.
  if canIffSplit && !budgetExhausted then
    tried := tried.push "iff-split"
    let s ← saveState
    let subDiagRef ← IO.mkRef (#[], #[], false)
    let iffCap := if ceiling == .propextOnly then genCap else fbCap
    try
      runOnSplitIff
        (runAnnealAuto ceiling #[] (allowIffSplit := false) (subDiagRef? := some subDiagRef))
      match ← checkOrigProof iffCap with
      | .accepted _ _ => return
      | .tacticFailed => restoreState s
      | .rejectedByCeiling bad =>
        restoreState s
        rejected := rejected.push s!"iff-split: {bad.toList}"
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
        rejected := rejected.push s!"iff-split/{r}"
      for t in subT2D do
        rejectedT2D := rejectedT2D.push s!"iff-split/{t}"
      if subBudget then
        budgetExhausted := true

  if let some ref := subDiagRef? then
    ref.modify fun (prevRej, prevT2D, prevBudget) =>
      (prevRej ++ rejected, prevT2D ++ rejectedT2D, prevBudget || budgetExhausted)

  let tgt ← instantiateMVars (← getMainTarget)
  let budgetNote := if budgetExhausted then "\n  stopped: declaration maxHeartbeats budget exhausted" else ""
  let t2dNote := if !rejectedT2D.isEmpty then s!"\n  rejected by tree_to_dag: {rejectedT2D.toList}" else ""
  if !rejected.isEmpty then
    throwError "anneal_auto failed under axiom ceiling {ceiling.label}\n  tried: {tried.toList}\n  rejected by ceiling: {rejected.toList}{t2dNote}{budgetNote}\n  remaining goal: {tgt}"
  throwError "anneal_auto failed under axiom ceiling {ceiling.label}\n  tried: {tried.toList}{t2dNote}{budgetNote}\n  remaining goal: {tgt}"

declare_syntax_cat annealAutoCeiling
syntax "(" &"ceiling" ":=" ident ")" : annealAutoCeiling
syntax "anneal_auto" (annealAutoCeiling)? ("using" "[" term,* "]")? : tactic

private def parseCeiling (stx? : Option (TSyntax `annealAutoCeiling)) :
    TacticM AxiomCeiling := do
  match stx? with
  | none => return .propextQuotSound
  | some spec =>
    match spec with
    | `(annealAutoCeiling| (ceiling := $id:ident)) =>
      match id.getId with
      | `propext => return .propextOnly
      | `quotsound => return .propextQuotSound
      | `full => return .full
      | other =>
        throwErrorAt id "unknown anneal_auto ceiling '{other}' (expected propext, quotsound, or full)"
    | _ => throwError "malformed ceiling specification"

elab_rules : tactic
  | `(tactic| anneal_auto $[$c?]? $[using [$ts,*]]?) => do
    let ceil ← parseCeiling c?
    let hints := match ts with
      | some elems => elems.getElems
      | none => #[]
    runAnnealAuto ceil hints

/-! ## 4. Core `Lean.addDecl` Deferred Certificate Helper (Zero Elaborator Reduction) -/

/-- Construct an `Eq.refl` proof term directly without invoking
`Meta.isDefEq`. -/
def mkDeferredReflProof (ty lhs : Expr) (u : Level := Level.one) : Expr :=
  mkApp2 (mkConst ``Eq.refl [u]) ty lhs

/-- Register a theorem directly via Core `Lean.addDecl` without elaborator
`ensureHasType` / `Meta.isDefEq` reduction.

When run under `debug.skipKernelTC = true`, this avoids duplicating closed
reductions in the elaborator; soundness and axiom ceilings are enforced when
the resulting environment is replayed through `replayDiffCheck`
(`Environment.replay` + `Lean.collectAxioms`). -/
def addDeferredThm (name : Name) (type proof : Expr)
    (levelParams : List Name := []) : CoreM Unit := do
  let decl := Declaration.thmDecl {
    name := name
    levelParams := levelParams
    type := type
    value := proof
  }
  Lean.addDecl decl

/-- Register a closed-computation equality theorem `name : lhs = rhs` whose
proof term is `Eq.refl lhs`, bypassing elaborator definitional unfolding. -/
def addDeferredEqThm (name : Name) (ty lhs rhs : Expr)
    (u : Level := Level.one) : CoreM Unit := do
  let eqTy := mkApp3 (mkConst ``Eq [u]) ty lhs rhs
  let pf := mkDeferredReflProof ty lhs u
  addDeferredThm name eqTy pf

set_option linter.deprecated false in
/-- Replay every declaration added between `baseEnv` and `fullEnv` (across both
imported `map₁` and local `map₂` constants) through Lean's kernel
(`Environment.replay`, kernel typechecking always enabled), failing closed on
an empty diff, new axioms or quotient primitives, `unsafe`/`partial`
declarations, and any axiom outside `ceiling` (including `sorryAx`,
`Lean.ofReduceBool`, `Lean.ofReduceNat`, and `Lean.trustCompiler`). Returns
`Except.ok count` (`count ≥ 1`) on acceptance or `Except.error msg` on
rejection. -/
def replayDiffCheck (baseEnv fullEnv : Environment)
    (ceiling : AxiomCeiling := .propextQuotSound) : IO (Except String Nat) := do
  let mut diffMap : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in fullEnv.constants.map₁.toList do
    if (baseEnv.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then
        return .error s!"disallowed unsafe/partial declaration: {n}"
      if let .axiomInfo _ := ci then
        return .error s!"disallowed new axiom declaration: {n}"
      if let .quotInfo _ := ci then
        return .error s!"disallowed new quotient declaration: {n}"
      diffMap := diffMap.insert n ci
  for (n, ci) in fullEnv.constants.map₂.toList do
    if (baseEnv.find? n).isNone then
      if ci.isUnsafe || ci.isPartial then
        return .error s!"disallowed unsafe/partial declaration: {n}"
      if let .axiomInfo _ := ci then
        return .error s!"disallowed new axiom declaration: {n}"
      if let .quotInfo _ := ci then
        return .error s!"disallowed new quotient declaration: {n}"
      diffMap := diffMap.insert n ci
  if diffMap.isEmpty then
    return .error "replayDiffCheck: empty diff between baseEnv and fullEnv"
  try
    let replayedEnv ← baseEnv.replay diffMap
    for (n, ci) in diffMap.toList do
      for dep in ci.getUsedConstantsAsSet do
        if !ceiling.allowsConst dep then
          return .error s!"disallowed forbidden constant {dep} in {n}"
      let (axs, _) ← (Lean.collectAxioms n : CoreM (Array Name)).toIO
        { fileName := "replayDiffCheck", fileMap := default }
        { env := replayedEnv }
      let bad := axs.filter (fun ax => !ceiling.allows ax)
      if !bad.isEmpty then
        return .error s!"disallowed axiom(s) {bad.toList} in {n} under ceiling {ceiling.label}"
    return .ok diffMap.size
  catch e =>
    return .error e.toString

/-! ## 5. In-Tree Compile-Time `runAnnealAuto` `Iff`-Split Self-Test -/

set_option linter.unusedVariables false in
/-- Guard-sensitivity self-test compiled by `ci/test_anneal_auto.py`: verifies
that `runAnnealAuto`'s combined `checkOrigProof iffCap` rejects an `Iff` goal
where each split direction passes `rfl` under proof-only cap `25` (`~16 <= 25`)
but the assembled `Iff.intro` duplicates the shared DAG 4x (`> 25`). -/
private theorem selftest_anneal_auto_iff_split_combined_t2d_recheck
    (op : Nat → Nat → Nat) (f g : Nat → Nat) (x : Nat) : True := by
  run_tac withMainContext do
    let lctx ← getLCtx
    let opE := (lctx.findFromUserName? `op).get!.toExpr
    let fE := (lctx.findFromUserName? `f).get!.toExpr
    let gE := (lctx.findFromUserName? `g).get!.toExpr
    let xE := (lctx.findFromUserName? `x).get!.toExpr
    let d6 := AnnealAuto.SelfTest.mkSharedDagExpr opE xE 6
    let fd6 := mkApp fE d6
    let gd6 := mkApp gE d6
    let pTy := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) fd6 fd6
    let qTy := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) gd6 gd6
    let iffTy := mkApp2 (mkConst ``Iff) pTy qTy
    let goalMVar ← mkFreshExprMVar iffTy
    let prevGoals ← getGoals
    setGoals [goalMVar.mvarId!]
    let mut rejectedCombined := false
    try
      runAnnealAuto .propextOnly #[]
    catch e =>
      let msg ← e.toMessageData.toString
      if (msg.splitOn "iff-split: tree_to_dag=").length > 1 &&
          (msg.splitOn "> cap 25").length > 1 then
        rejectedCombined := true
      else
        throwError "SelfTest: unexpected runAnnealAuto iff-split error:\n{msg}"
    if !rejectedCombined then
      throwError "SelfTest: runAnnealAuto iff-split failed to reject combined tree_to_dag > 25"
    setGoals prevGoals
  exact trivial

end AnnealAuto
