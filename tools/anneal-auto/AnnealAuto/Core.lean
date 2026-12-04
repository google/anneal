-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

import Lean

/-!
# Decoupled Zero-TCB Core Engine (`AnnealAuto.Core`)

Imports strictly `Lean` (zero `import Anneal.*`, zero `import Init.Grind`, zero
`import Init.Data.BitVec.Lemmas`) and references bundled reflection lemmas in
`Anneal.Auto`, `Anneal.Auto.LinCert`, `Anneal.BitVec`, `Anneal.InitLemmas`, and
`Anneal.Framework.StepWp` strictly by unchecked fully-qualified `Name`.

This decoupling allows `AnnealAuto.Plugin` to be compiled into a standalone
builtin native plugin (`libAnnealAuto_Plugin.so`) linking only against
`libleanshared`, so standalone proof files loaded manually via
`lean --plugin=libAnnealAuto_Plugin.so` import only object-level `Anneal.Auto`
/ `Anneal.Auto.LinCert` (zero `import Lean`; `cargo-anneal` `--plugin` wiring
and CI `.so` harness integration are separate follow-up work).

Provides:
1. **Dual Post-Tactic Filter (`AxiomCeiling`, `proofTreeToDag`,
   `tryTacticUnderDualFilter`):** enforces BOTH exact axiom closure
   (`Lean.collectAxioms`, banning compiler reflection unconditionally and
   banning `Lean.Grind.*` under default ceilings) AND aux-inclusive
   `tree_to_dag` bounds (`<= 25` for generated `Anneal.Auto` stages, `<= 50`
   for fallback `omega`/`bv_omega`, covering statement + proof + every
   stage-added auxiliary declaration such as `omega`'s `_proof_k`).
2. **Constructive `{propext}` `DivLemma` Stage (`runDivLemmaCore`):** closes
   linear divisibility/alignment obligations (`(base + slot * k) % k = 0`,
   `(k * slot + base) % k = 0`, `(a + b) % k = 0`, `(a * b) % b = 0`) using
   direct `Anneal.Auto.LinCert` proofs (`tree_to_dag << 25`, zero axioms).
3. **Constructive `{propext}` `BitVec` ↔ `Nat.testBit` Bridge Stage
   (`runBvBridgeCore`):** reduces `getMsbD`/`getLsbD` over `&&&`/`|||`/`^^^`/
   `~~~` (both `Anneal.BitVec` and `Init.Data.BitVec.Basic` via definitional
   equality) using `Anneal.Auto.bv_getMsbD_eq_testBit`, `nat_testBit_land`,
   `nat_testBit_lor`, `nat_testBit_xor`, and `Anneal.BitVec.getLsbD_not_of_lt`
   with zero `Classical.choice` and zero `Init.Data.BitVec.Lemmas` constants.
4. **Pure-Lean Fourier-Motzkin Farkas Oracle (`runLinCertCore`):** synthesizes
   nonnegative integer Farkas certificates (`maxRows := 4000`) and emits
   `Anneal.Auto.LinCert.farkas_contradiction` + `BoolCertCut.seal` terms using
   strictly `{propext}`.
-/

namespace AnnealAuto

open Lean Elab Meta Tactic

/-! ## 1. Axiom Ceilings & Aux-Inclusive `tree_to_dag` Dual Filter -/

/-- Default `tree_to_dag` cap for generated `Anneal.Auto` stages (`LinCert`,
`DivLemma`, `BitVec` bridge, `rfl`/`decide`/`anneal_simp`). -/
def generatedT2DCap : Nat := 25

/-- Default `tree_to_dag` cap for general fallback stages (`omega` /
`bv_omega`). -/
def fallbackT2DCap : Nat := 50

/-- Configured axiom ceiling for `anneal_auto`. -/
inductive AxiomCeiling where
  /-- Strictly `{propext}` (zero `Quot.sound`, zero `Classical.choice`). -/
  | propextOnly
  /-- `{propext, Quot.sound}` (ratified default). -/
  | propextQuotSound
  /-- `{propext, Quot.sound, Classical.choice}`. -/
  | full
  deriving Repr, BEq

def AxiomCeiling.label : AxiomCeiling → String
  | .propextOnly => "{propext}"
  | .propextQuotSound => "{propext, Quot.sound}"
  | .full => "{propext, Quot.sound, Classical.choice}"

/-- Compiler-reflection and escape-hatch constants forbidden under every
ceiling. -/
def isForbiddenConstant (n : Name) : Bool :=
  n == `Lean.ofReduceBool ||
  n == `Lean.ofReduceNat ||
  n == `Lean.trustCompiler ||
  n == `Lean.reduceBool ||
  n == `Lean.reduceNat ||
  n == ``sorryAx

/-- Returns `true` iff `n` belongs to the `Lean.Grind.*` namespace. -/
def isGrindConstant (n : Name) : Bool :=
  (`Lean.Grind).isPrefixOf n

def AxiomCeiling.allows (c : AxiomCeiling) (ax : Name) : Bool :=
  if isForbiddenConstant ax then
    false
  else
    match c with
    | .propextOnly => ax == ``propext
    | .propextQuotSound => ax == ``propext || ax == ``Quot.sound
    | .full => ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice

/-- Check whether a constant reference `n` is permitted directly under `c`.
Under `.propextOnly` and `.propextQuotSound` (default), `Lean.Grind.*`
constants are rejected at the term level independently of axiom collection. -/
def AxiomCeiling.allowsConst (c : AxiomCeiling) (n : Name) : Bool :=
  if isForbiddenConstant n then
    false
  else if isGrindConstant n then
    c == .full
  else
    true

/-- Collect all axioms (and any forbidden compiler-reflection constants)
transitively referenced by an elaborated expression `e`, using Lean's exact
module-aware `Lean.collectAxioms`. Normalizes `setExporting false` so private
module-mode auxiliaries remain visible. -/
def collectExprAxioms (e : Expr) : MetaM (Array Name) := do
  let env := (← getEnv).setExporting false
  withEnv env do
    let mut out : NameSet := {}
    for c in e.getUsedConstants do
      if isForbiddenConstant c then
        out := out.insert c
      let axs ← Lean.collectAxioms c
      for ax in axs do
        out := out.insert ax
    return out.toArray

/-- Collect disallowed axioms and disallowed direct constant references
(including `Lean.Grind.*` under non-`full` ceilings and compiler-reflection
constants under all ceilings) across `e`, any current-module declaration
(`!env.isImportedConst c`), and any newly added auxiliary declarations
reachable from `e` in `env \ envBefore`. Expanding current-module declarations
prevents Lean's module-wide `auxLemmasExt` cache or earlier local theorems
from hiding `Lean.Grind.*` or reflection references across declarations.
Normalizes `setExporting false` so private `_private.*._proof_k` auxiliaries
remain visible in Lean 4 `module`-mode files. -/
def disallowedExprAxiomsWithAux (ceiling : AxiomCeiling)
    (envBefore? : Option Environment) (e : Expr) : MetaM (Array Name) := do
  let env := (← getEnv).setExporting false
  let envBefore? := envBefore?.map (fun eb => eb.setExporting false)
  withEnv env do
    let mut badSet : NameSet := {}
    let mut seen : NameSet := {}
    let mut work : Array Name := e.getUsedConstants
    while 0 < work.size do
      let c := work.back!
      work := work.pop
      if seen.contains c then continue
      seen := seen.insert c
      if !ceiling.allowsConst c then
        badSet := badSet.insert c
      let axs ← Lean.collectAxioms c
      for ax in axs do
        if !ceiling.allows ax then
          badSet := badSet.insert ax
      let isNewAux := match envBefore? with
        | some envBefore => !envBefore.contains c
        | none => false
      let isLocalOrNew := !env.isImportedConst c || isNewAux
      if isLocalOrNew then
        if let some ci := env.find? c then
          work := work ++ ci.type.getUsedConstants
          if let some v := ci.value? (allowOpaque := true) then
            work := work ++ v.getUsedConstants
    return badSet.toArray.qsort Name.lt

/-- Return the disallowed axioms (and forbidden constants) of `e` under
`ceiling` (empty iff admitted). -/
def disallowedExprAxioms (ceiling : AxiomCeiling) (e : Expr) : MetaM (Array Name) :=
  disallowedExprAxiomsWithAux ceiling none e

/-- Structural tree node count of `e`, memoized by `Expr` equality. -/
private partial def exprTreeSize (e : Expr) : StateM (Std.HashMap Expr Nat) Nat := do
  match (← get)[e]? with
  | some n => pure n
  | none =>
    let n ← match e with
      | .app f a => do pure (1 + (← exprTreeSize f) + (← exprTreeSize a))
      | .lam _ t b _ => do pure (1 + (← exprTreeSize t) + (← exprTreeSize b))
      | .forallE _ t b _ => do pure (1 + (← exprTreeSize t) + (← exprTreeSize b))
      | .letE _ t v b _ => do pure (1 + (← exprTreeSize t) + (← exprTreeSize v) + (← exprTreeSize b))
      | .proj _ _ b => do pure (1 + (← exprTreeSize b))
      | .mdata _ b => exprTreeSize b
      | _ => pure 1
    modify (·.insert e n)
    pure n

/-- Structural DAG node collection of `e` (counting unique subexpressions so
`tree_to_dag = tree / max 1 dag` measures structural sharing, skipping `.mdata`
wrappers consistently with `exprTreeSize`). -/
private partial def exprDagInsert (e : Expr) : StateM (Std.HashSet Expr) Unit := do
  match e with
  | .mdata _ b => exprDagInsert b
  | _ =>
    if (← get).contains e then return
    modify (·.insert e)
    match e with
    | .app f a => do exprDagInsert f; exprDagInsert a
    | .lam _ t b _ => do exprDagInsert t; exprDagInsert b
    | .forallE _ t b _ => do exprDagInsert t; exprDagInsert b
    | .letE _ t v b _ => do exprDagInsert t; exprDagInsert v; exprDagInsert b
    | .proj _ _ b => exprDagInsert b
    | _ => pure ()

/-- Return `true` when `c` has a `_proof_*` internal auxiliary component. -/
private def isInternalProofAux : Name → Bool
  | .str p s => s.startsWith "_proof_" || isInternalProofAux p
  | .num p _ => isInternalProofAux p
  | .anonymous => false

/-- Compute `(tree, dag)` over `seedRoots` plus every newly added declaration
(`env \ envBefore`) and every reachable current-module auxiliary proof cached
in `Lean.Meta.auxLemmasExt` or named `_proof_*` (`!env.isImportedConst c`).
Expanding newly added and cached/internal auxiliaries catches hidden blowups
such as `omega`'s `._proof_k` reused across declarations via `auxLemmasExt`,
without folding unrelated earlier user theorems in the same module into the
current goal's `tree_to_dag` measurement. -/
private def rootsTreeToDag (envBefore : Environment)
    (seedRoots : Array Expr) : MetaM (Nat × Nat) := do
  let env := (← getEnv).setExporting false
  let envBefore := envBefore.setExporting false
  let auxCacheNames : NameSet :=
    (Lean.Meta.auxLemmasExt.getState env).lemmas.foldl
      (fun acc _ (n, _) => acc.insert n) {}
  let mut roots : Array Expr := seedRoots
  let mut seen : NameSet := {}
  let mut work : Array Name := #[]
  for r in seedRoots do
    work := work ++ r.getUsedConstants
  while 0 < work.size do
    let c := work.back!
    work := work.pop
    if seen.contains c then continue
    let isNew := !envBefore.contains c
    let isLocal := !env.isImportedConst c
    if !isNew && !isLocal then continue
    seen := seen.insert c
    let shouldExpand :=
      isNew || (isLocal && (auxCacheNames.contains c || isInternalProofAux c))
    if shouldExpand then
      if let some ci := env.find? c then
        roots := roots.push ci.type
        work := work ++ ci.type.getUsedConstants
        if let some v := ci.value? (allowOpaque := true) then
          roots := roots.push v
          work := work ++ v.getUsedConstants
  let (tree, _) := (roots.foldlM (fun acc r => do pure (acc + (← exprTreeSize r))) 0).run {}
  let ((), dset) := (roots.forM exprDagInsert).run {}
  return (tree, dset.size)

/-- Statement-inclusive `(tree, dag)` over `goalTy`, `pf`, `extraRoots`, and
expanded newly-added / current-module auxiliary proofs. -/
def proofTreeToDag (envBefore : Environment) (goalTy pf : Expr)
    (extraRoots : Array Expr := #[]) : MetaM (Nat × Nat) :=
  rootsTreeToDag envBefore (#[goalTy, pf] ++ extraRoots)

/-- Proof-and-auxiliary `(tree, dag)` over `pf`, `extraRoots`, and expanded
newly-added / current-module auxiliary proofs (excluding `goalTy` so large goal
statements never reject compact generated stages or invert anti-bloat ordering
against fallback stages). -/
def proofOnlyTreeToDag (envBefore : Environment) (pf : Expr)
    (extraRoots : Array Expr := #[]) : MetaM (Nat × Nat) :=
  rootsTreeToDag envBefore (#[pf] ++ extraRoots)

/-- Outcome of running one candidate discharge stage under an `AxiomCeiling`
(3-constructor API preserved for callers). -/
inductive StageResult where
  | accepted
  | tacticFailed
  | rejectedByCeiling (disallowed : Array Name)

/-- Outcome of running one candidate discharge stage under the dual filter
(`CollectAxioms` AND aux-inclusive `tree_to_dag <= cap`). -/
inductive DualFilterResult where
  | accepted (tree dag : Nat)
  | tacticFailed
  | rejectedByCeiling (disallowed : Array Name)
  | rejectedByTreeToDag (tree dag cap : Nat)

/-- Collect every unassigned expression metavariable occurring in `mvar`'s
target type or local-context declarations (types and let-values). -/
def collectGoalContextMVars (mvar : MVarId) : MetaM (Array MVarId) := do
  let mdecl ← mvar.getDecl
  let mut seen : NameSet := {}
  let mut out : Array MVarId := #[]
  let pushMVars (e : Expr) (seen : NameSet) (out : Array MVarId) :
      MetaM (NameSet × Array MVarId) := do
    let mvs ← Meta.getMVars (← instantiateMVars e)
    let mut s := seen
    let mut a := out
    for mv in mvs do
      if !s.contains mv.name then
        s := s.insert mv.name
        a := a.push mv
    return (s, a)
  (seen, out) ← pushMVars mdecl.type seen out
  for ldecl in mdecl.lctx do
    if !ldecl.isImplementationDetail then
      (seen, out) ← pushMVars ldecl.type seen out
      if let some val := ldecl.value? then
        (seen, out) ← pushMVars val seen out
  return out

/-- Gate every newly assigned expression metavariable in `trackedMVars`
against `ceiling`. -/
private def checkTrackedMVarsUnderCeiling (ceiling : AxiomCeiling)
    (envBefore? : Option Environment) (trackedMVars : Array MVarId) :
    MetaM StageResult := do
  let mut bad : Array Name := #[]
  for mv in trackedMVars do
    if ← mv.isAssigned then
      let val ← instantiateMVars (mkMVar mv)
      if val.hasSorry || val.hasSyntheticSorry then
        return .rejectedByCeiling #[`sorryAx]
      let badVal ← disallowedExprAxiomsWithAux ceiling envBefore? val
      bad := bad ++ badVal
  if !bad.isEmpty then
    return .rejectedByCeiling bad
  return .accepted

/-- Gate a closed goal's proof term, post-tactic instantiated goal target,
non-implementation-detail local-context hypotheses (types and let-values),
any newly assigned metavariables in `trackedMVars`, and aux-inclusive
`tree_to_dag` ratio against `ceiling` and `t2dCap?`. -/
def checkGoalAndProofUnderDualFilter (ceiling : AxiomCeiling)
    (envBefore : Environment) (t2dCap? : Option Nat)
    (mvar : MVarId) (trackedMVars : Array MVarId) :
    MetaM DualFilterResult := do
  let proof ← instantiateMVars (mkMVar mvar)
  let mdecl ← mvar.getDecl
  let goalTy ← instantiateMVars mdecl.type
  if proof.hasSorry || proof.hasSyntheticSorry then
    return .rejectedByCeiling #[`sorryAx]
  if proof.hasExprMVar || goalTy.hasExprMVar then
    return .tacticFailed
  let mut bad := (← disallowedExprAxiomsWithAux ceiling (some envBefore) proof) ++
    (← disallowedExprAxiomsWithAux ceiling (some envBefore) goalTy)
  for ldecl in mdecl.lctx do
    if !ldecl.isImplementationDetail then
      let hypTy ← instantiateMVars ldecl.type
      if hypTy.hasSorry || hypTy.hasSyntheticSorry then
        return .rejectedByCeiling #[`sorryAx]
      bad := bad ++ (← disallowedExprAxiomsWithAux ceiling (some envBefore) hypTy)
      if let some hypVal := ldecl.value? then
        let hypVal ← instantiateMVars hypVal
        if hypVal.hasSorry || hypVal.hasSyntheticSorry then
          return .rejectedByCeiling #[`sorryAx]
        bad := bad ++ (← disallowedExprAxiomsWithAux ceiling (some envBefore) hypVal)
  match ← checkTrackedMVarsUnderCeiling ceiling (some envBefore) trackedMVars with
  | .accepted => pure ()
  | .tacticFailed => return .tacticFailed
  | .rejectedByCeiling badMV => bad := bad ++ badMV
  if !bad.isEmpty then
    return .rejectedByCeiling bad
  let mut extraRoots : Array Expr := #[]
  for mv in trackedMVars do
    if ← mv.isAssigned then
      extraRoots := extraRoots.push (← instantiateMVars (mkMVar mv))
  let (pTree, pDag) ← proofOnlyTreeToDag envBefore proof extraRoots
  let (tree, dag) ← proofTreeToDag envBefore goalTy proof extraRoots
  if let some cap := t2dCap? then
    if pTree > cap * max 1 pDag then
      return .rejectedByTreeToDag pTree pDag cap
    let stmtCap := max cap fallbackT2DCap
    if tree > stmtCap * max 1 dag then
      return .rejectedByTreeToDag tree dag stmtCap
  return .accepted tree dag

/-- Run tactic `tac` focused on the current main goal under the dual filter
(`CollectAxioms ⊆ ceiling` AND aux-inclusive `tree_to_dag ≤ t2dCap?`), keeping
sibling goals intact and isolating the stage within its fractional share of the
declaration's remaining `maxHeartbeats` budget. -/
def tryTacticUnderDualFilter (ceiling : AxiomCeiling) (t2dCap? : Option Nat)
    (tac : TacticM Unit) (remainingStages : Nat := 1) :
    TacticM DualFilterResult := do
  let s ← saveState
  let envBefore ← getEnv
  let goals ← getGoals
  let mvar :: siblings := goals
    | return .tacticFailed
  let trackedMVars ← collectGoalContextMVars mvar
  setGoals [mvar]
  let ctx ← readThe Core.Context
  let runBody : TacticM DualFilterResult := do
    tac
    pruneSolvedGoals
    let remaining ← getGoals
    if !remaining.isEmpty then
      restoreState s
      return .tacticFailed
    match ← checkGoalAndProofUnderDualFilter ceiling envBefore t2dCap? mvar trackedMVars with
    | .accepted tree dag =>
      setGoals siblings
      return .accepted tree dag
    | .tacticFailed =>
      restoreState s
      return .tacticFailed
    | .rejectedByCeiling bad =>
      restoreState s
      return .rejectedByCeiling bad
    | .rejectedByTreeToDag tree dag cap =>
      restoreState s
      return .rejectedByTreeToDag tree dag cap
  let runCapped : TacticM DualFilterResult := do
    if ctx.maxHeartbeats == 0 then
      runBody
    else
      let cur ← IO.getNumHeartbeats
      let used := cur - ctx.initHeartbeats
      if used >= ctx.maxHeartbeats then
        restoreState s
        return .tacticFailed
      let remaining := ctx.maxHeartbeats - used
      let share := max 1 (remaining / max 1 remainingStages)
      withTheReader Core.Context
        (fun c => { c with toCold := { c.toCold with initHeartbeats := cur, maxHeartbeats := share } })
        runBody
  tryCatchRuntimeEx runCapped (fun e => do
    if e.isInterrupt then
      throw e
    restoreState s
    return .tacticFailed)

/-- Backwards-compatible axiom-ceiling wrapper over `tryTacticUnderDualFilter`
(no `tree_to_dag` cap). -/
def tryTacticUnderCeiling (ceiling : AxiomCeiling) (tac : TacticM Unit)
    (remainingStages : Nat := 1) : TacticM StageResult := do
  match ← tryTacticUnderDualFilter ceiling none tac remainingStages with
  | .accepted _ _ => return .accepted
  | .tacticFailed => return .tacticFailed
  | .rejectedByCeiling bad => return .rejectedByCeiling bad
  | .rejectedByTreeToDag _ _ _ => return .tacticFailed

/-! ## 2. Pure-Lean Decoupled Farkas Oracle (`runLinCertCore`) -/

/-- Local mirror of `Anneal.Auto.LinCert.ILinExpr` so `AnnealAuto.Core` does
not import `Anneal.Auto.LinCert`. -/
private inductive LinExpr where
  | const (c : Int)
  | var (idx : Nat)
  | add (a b : LinExpr)
  | sub (a b : LinExpr)
  | neg (a : LinExpr)
  | scaleNat (k : Nat) (a : LinExpr)
  | scaleInt (k : Int) (a : LinExpr)
  deriving Inhabited

private structure LinearAtomTable where
  atoms : Array Expr := #[]
  nonnegProofs : Array (Nat × Expr) := #[]

private def findOrInsertAtom (tbl : LinearAtomTable) (intExpr : Expr)
    (nonnegProof? : Option Expr := none) : MetaM (Nat × LinearAtomTable) := do
  for i in [:tbl.atoms.size] do
    if ← isDefEq tbl.atoms[i]! intExpr then
      return (i, tbl)
  let idx := tbl.atoms.size
  let atoms := tbl.atoms.push intExpr
  let nonnegProofs := match nonnegProof? with
    | some pf => tbl.nonnegProofs.push (idx, pf)
    | none => tbl.nonnegProofs
  return (idx, { atoms, nonnegProofs })

/-- Evaluate closed ground `Nat` expressions (`Nat` literals, `Nat.pow`, `+`,
`-`, `*`, `<<<`). -/
private partial def evalGroundNat? (e : Expr) : MetaM (Option Nat) := do
  let e ← whnfR e
  if let some n := e.rawNatLit? then
    return some n
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := e.getArg! 1 |>.rawNatLit? then
      return some n
  if e.isAppOfArity ``Nat.pow 2 then
    let some a ← evalGroundNat? (e.getArg! 0) | return none
    let some b ← evalGroundNat? (e.getArg! 1) | return none
    if b ≤ 256 then return some (Nat.pow a b) else return none
  if e.isAppOfArity ``HPow.hPow 6 then
    let some a ← evalGroundNat? (e.getArg! 4) | return none
    let some b ← evalGroundNat? (e.getArg! 5) | return none
    if b ≤ 256 then return some (Nat.pow a b) else return none
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let some a ← evalGroundNat? (e.getArg! 4) | return none
    let some b ← evalGroundNat? (e.getArg! 5) | return none
    return some (a + b)
  if e.isAppOfArity ``HSub.hSub 6 then
    let some a ← evalGroundNat? (e.getArg! 4) | return none
    let some b ← evalGroundNat? (e.getArg! 5) | return none
    return some (a - b)
  if e.isAppOfArity ``HMul.hMul 6 then
    let some a ← evalGroundNat? (e.getArg! 4) | return none
    let some b ← evalGroundNat? (e.getArg! 5) | return none
    return some (a * b)
  if e.isAppOfArity ``Nat.add 2 then
    let some a ← evalGroundNat? (e.getArg! 0) | return none
    let some b ← evalGroundNat? (e.getArg! 1) | return none
    return some (a + b)
  if e.isAppOfArity ``Nat.mul 2 then
    let some a ← evalGroundNat? (e.getArg! 0) | return none
    let some b ← evalGroundNat? (e.getArg! 1) | return none
    return some (a * b)
  if e.isAppOfArity ``Nat.succ 1 then
    let some a ← evalGroundNat? (e.getArg! 0) | return none
    return some (a + 1)
  if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 then
    let some a ← evalGroundNat? (e.getArg! 4) | return none
    let some b ← evalGroundNat? (e.getArg! 5) | return none
    if b ≤ 256 then return some (Nat.shiftLeft a b) else return none
  if e.isAppOfArity ``Nat.shiftLeft 2 then
    let some a ← evalGroundNat? (e.getArg! 0) | return none
    let some b ← evalGroundNat? (e.getArg! 1) | return none
    if b ≤ 256 then return some (Nat.shiftLeft a b) else return none
  return none

/-- Evaluate closed ground `Int` expressions. -/
private partial def evalGroundInt? (e : Expr) : MetaM (Option Int) := do
  let e ← whnfR e
  if e.isAppOfArity ``Int.ofNat 1 then
    return (← evalGroundNat? (e.getArg! 0)).map Int.ofNat
  if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3 then
    if ← isDefEq (e.getArg! 0) (mkConst ``Int) then
      return (← evalGroundNat? (e.getArg! 2)).map Int.ofNat
  if e.isAppOfArity ``Int.cast 3 || e.isAppOfArity ``IntCast.intCast 3 then
    if ← isDefEq (e.getArg! 0) (mkConst ``Int) then
      return ← evalGroundInt? (e.getArg! 2)
  if e.isAppOfArity ``Int.negSucc 1 then
    return (← evalGroundNat? (e.getArg! 0)).map Int.negSucc
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := e.getArg! 1 |>.rawNatLit? then
      return some (Int.ofNat n)
  if e.isAppOfArity ``Neg.neg 3 then
    return (← evalGroundInt? (e.getArg! 2)).map (fun v => -v)
  if e.isAppOfArity ``Int.neg 1 then
    return (← evalGroundInt? (e.getArg! 0)).map (fun v => -v)
  if e.isAppOfArity ``HPow.hPow 6 then
    let some a ← evalGroundInt? (e.getArg! 4) | return none
    let some b ← evalGroundNat? (e.getArg! 5) | return none
    if b ≤ 256 && a ≥ 0 then
      return some (Int.ofNat (Nat.pow a.toNat b))
    else return none
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let some a ← evalGroundInt? (e.getArg! 4) | return none
    let some b ← evalGroundInt? (e.getArg! 5) | return none
    return some (a + b)
  if e.isAppOfArity ``HSub.hSub 6 then
    let some a ← evalGroundInt? (e.getArg! 4) | return none
    let some b ← evalGroundInt? (e.getArg! 5) | return none
    return some (a - b)
  if e.isAppOfArity ``HMul.hMul 6 then
    let some a ← evalGroundInt? (e.getArg! 4) | return none
    let some b ← evalGroundInt? (e.getArg! 5) | return none
    return some (a * b)
  return none

private def mkIntLit (k : Int) : Expr :=
  match k with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)

private def mkILinExprSyntax : LinExpr → Expr
  | .const c => mkApp (mkConst `Anneal.Auto.LinCert.ILinExpr.const) (mkIntLit c)
  | .var i => mkApp (mkConst `Anneal.Auto.LinCert.ILinExpr.var) (mkNatLit i)
  | .add a b => mkApp2 (mkConst `Anneal.Auto.LinCert.ILinExpr.add) (mkILinExprSyntax a) (mkILinExprSyntax b)
  | .sub a b => mkApp2 (mkConst `Anneal.Auto.LinCert.ILinExpr.sub) (mkILinExprSyntax a) (mkILinExprSyntax b)
  | .neg a => mkApp (mkConst `Anneal.Auto.LinCert.ILinExpr.neg) (mkILinExprSyntax a)
  | .scaleNat k a => mkApp2 (mkConst `Anneal.Auto.LinCert.ILinExpr.scaleNat) (mkNatLit k) (mkILinExprSyntax a)
  | .scaleInt k a => mkApp2 (mkConst `Anneal.Auto.LinCert.ILinExpr.scaleInt) (mkIntLit k) (mkILinExprSyntax a)

private def mkEnvExpr (atoms : Array Expr) : Expr :=
  let body := Id.run do
    let mut acc : Expr := mkIntLit 0
    for revIdx in [:atoms.size] do
      let idx := atoms.size - 1 - revIdx
      let cond := mkApp2 (mkConst ``Nat.beq) (mkBVar 0) (mkNatLit idx)
      acc := mkApp4 (mkConst ``cond [Level.one]) (mkConst ``Int) cond atoms[idx]! acc
    return acc
  mkLambda `i BinderInfo.default (mkConst ``Nat) body

private inductive ReifStep where
  | const (orig : Expr) (c : Int)
  | var (idx : Nat) (orig : Expr)
  | add (orig : Expr) (a b : ReifStep) (isNatLift : Bool) (natA natB : Expr)
  | sub (orig : Expr) (a b : ReifStep) (natSubLe? : Option (Expr × Expr × Expr))
  | neg (orig : Expr) (a : ReifStep)
  | scaleNat (orig : Expr) (k : Nat) (a : ReifStep) (commNat? : Option (Expr × Expr))
  | scaleInt (orig : Expr) (k : Int) (a : ReifStep) (commInt : Bool)
  deriving Inhabited

private def ReifStep.toLinExpr : ReifStep → LinExpr
  | .const _ c => .const c
  | .var i _ => .var i
  | .add _ a b _ _ _ => .add a.toLinExpr b.toLinExpr
  | .sub _ a b _ => .sub a.toLinExpr b.toLinExpr
  | .neg _ a => .neg a.toLinExpr
  | .scaleNat _ k a _ => .scaleNat k a.toLinExpr
  | .scaleInt _ k a _ => .scaleInt k a.toLinExpr

private def findNatLeProof? (lctx : LocalContext) (b a : Expr) : MetaM (Option Expr) := do
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).consumeMData
    if ty.isAppOfArity ``LE.le 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if (← isDefEq lhs b) && (← isDefEq rhs a) then
        return some decl.toExpr
    else if ty.isAppOfArity ``GE.ge 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if (← isDefEq rhs b) && (← isDefEq lhs a) then
        return some decl.toExpr
    else if ty.isAppOfArity ``LT.lt 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if (← isDefEq lhs b) && (← isDefEq rhs a) then
        return some (mkApp3 (mkConst ``Nat.le_of_lt) lhs rhs decl.toExpr)
    else if ty.isAppOfArity ``GT.gt 4 then
      let lhs := ty.getArg! 2
      let rhs := ty.getArg! 3
      if (← isDefEq rhs b) && (← isDefEq lhs a) then
        return some (mkApp3 (mkConst ``Nat.le_of_lt) rhs lhs decl.toExpr)
  return none

private structure ReifState where
  tbl : LinearAtomTable := {}
  extraHyps : Array (ReifStep × Expr) := #[]

private partial def reifyNat (e : Expr) (st : ReifState) :
    MetaM (ReifStep × ReifState) := do
  let e := e.consumeMData
  if let some n ← evalGroundNat? e then
    let orig := mkApp (mkConst ``Int.ofNat) e
    return (.const orig (Int.ofNat n), st)
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let a := e.getArg! 4
    let b := e.getArg! 5
    let (ra, st) ← reifyNat a st
    let (rb, st) ← reifyNat b st
    return (.add (mkApp (mkConst ``Int.ofNat) e) ra rb true a b, st)
  if e.isAppOfArity ``Nat.add 2 then
    let a := e.getArg! 0
    let b := e.getArg! 1
    let (ra, st) ← reifyNat a st
    let (rb, st) ← reifyNat b st
    return (.add (mkApp (mkConst ``Int.ofNat) e) ra rb true a b, st)
  if e.isAppOfArity ``Nat.succ 1 then
    let a := e.getArg! 0
    let (ra, st) ← reifyNat a st
    let one := mkNatLit 1
    let r1 := ReifStep.const (mkApp (mkConst ``Int.ofNat) one) 1
    return (.add (mkApp (mkConst ``Int.ofNat) e) ra r1 true a one, st)
  if e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``Nat.sub 2 then
    let (a, b) :=
      if e.isAppOfArity ``HSub.hSub 6 then (e.getArg! 4, e.getArg! 5)
      else (e.getArg! 0, e.getArg! 1)
    let lctx ← getLCtx
    if let some hLe ← findNatLeProof? lctx b a then
      let (ra, st) ← reifyNat a st
      let (rb, st) ← reifyNat b st
      return (.sub (mkApp (mkConst ``Int.ofNat) e) ra rb (some (a, b, hLe)), st)
    else
      let orig := mkApp (mkConst ``Int.ofNat) e
      let pfNonneg := mkApp (mkConst `Anneal.Auto.LinCert.int_nonneg_of_nat_zero_le) e
      let (idx, tbl) ← findOrInsertAtom st.tbl orig (some pfNonneg)
      let st := { st with tbl }
      let (ra, st) ← reifyNat a st
      let (rb, st) ← reifyNat b st
      let diffStep := ReifStep.sub
        (mkApp (mkApp (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) a)) (mkApp (mkConst ``Int.ofNat) b))
        ra rb none
      let boundStep := ReifStep.sub
        (mkApp (mkApp (mkConst ``Int.sub) orig)
          (mkApp (mkApp (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) a)) (mkApp (mkConst ``Int.ofNat) b)))
        (.var idx orig) diffStep none
      let pfBound := mkApp2 (mkConst `Anneal.Auto.LinCert.int_nonneg_of_nat_sub_ge) a b
      let upperStep := ReifStep.sub
        (mkApp (mkApp (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) a)) orig)
        ra (.var idx orig) none
      let pfUpper := mkApp3 (mkConst `Anneal.Auto.LinCert.int_nonneg_of_nat_le) e a (mkApp2 (mkConst ``Nat.sub_le) a b)
      let st := { st with extraHyps := (st.extraHyps.push (boundStep, pfBound)).push (upperStep, pfUpper) }
      return (.var idx orig, st)
  if e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``Nat.mul 2 then
    let (a, b) :=
      if e.isAppOfArity ``HMul.hMul 6 then (e.getArg! 4, e.getArg! 5)
      else (e.getArg! 0, e.getArg! 1)
    if let some k ← evalGroundNat? a then
      let (rb, st) ← reifyNat b st
      return (.scaleNat (mkApp (mkConst ``Int.ofNat) e) k rb none, st)
    if let some k ← evalGroundNat? b then
      let (ra, st) ← reifyNat a st
      return (.scaleNat (mkApp (mkConst ``Int.ofNat) e) k ra (some (a, b)), st)
  let orig := mkApp (mkConst ``Int.ofNat) e
  let pfNonneg := mkApp (mkConst `Anneal.Auto.LinCert.int_nonneg_of_nat_zero_le) e
  let (idx, tbl) ← findOrInsertAtom st.tbl orig (some pfNonneg)
  let mut st := { st with tbl }
  if e.isAppOfArity ``BitVec.toNat 2 then
    let wExpr := e.getArg! 0
    let xExpr := e.getArg! 1
    if let some w ← evalGroundNat? wExpr then
      if w ≤ 256 then
        let pow2w := Nat.pow 2 w
        let boundExpr :=
          ReifStep.sub
            (mkApp (mkApp (mkConst ``Int.sub)
              (mkApp (mkApp (mkConst ``Int.sub)
                (mkApp (mkConst ``Int.ofNat) (mkApp2 (mkConst ``Nat.pow) (mkNatLit 2) wExpr)))
                orig))
              (mkIntLit 1))
            (ReifStep.sub
              (mkApp (mkApp (mkConst ``Int.sub)
                (mkApp (mkConst ``Int.ofNat) (mkApp2 (mkConst ``Nat.pow) (mkNatLit 2) wExpr)))
                orig)
              (.const (mkApp (mkConst ``Int.ofNat) (mkApp2 (mkConst ``Nat.pow) (mkNatLit 2) wExpr)) (Int.ofNat pow2w))
              (.var idx orig) none)
            (.const (mkIntLit 1) 1) none
        let pfBv := mkApp2 (mkConst `Anneal.Auto.LinCert.int_nonneg_of_bv_lt) wExpr xExpr
        st := { st with extraHyps := st.extraHyps.push (boundExpr, pfBv) }
  return (.var idx orig, st)

private partial def reifyInt (e : Expr) (st : ReifState) :
    MetaM (ReifStep × ReifState) := do
  let e := e.consumeMData
  if let some c ← evalGroundInt? e then
    return (.const e c, st)
  if e.isAppOfArity ``Int.ofNat 1 then
    return ← reifyNat (e.getArg! 0) st
  if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3 then
    if ← isDefEq (e.getArg! 0) (mkConst ``Int) then
      return ← reifyNat (e.getArg! 2) st
  if e.isAppOfArity ``Int.cast 3 || e.isAppOfArity ``IntCast.intCast 3 then
    if ← isDefEq (e.getArg! 0) (mkConst ``Int) then
      return ← reifyInt (e.getArg! 2) st
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Int.add 2 then
    let (a, b) :=
      if e.isAppOfArity ``HAdd.hAdd 6 then (e.getArg! 4, e.getArg! 5)
      else (e.getArg! 0, e.getArg! 1)
    let (ra, st) ← reifyInt a st
    let (rb, st) ← reifyInt b st
    return (.add e ra rb false a b, st)
  if e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``Int.sub 2 then
    let (a, b) :=
      if e.isAppOfArity ``HSub.hSub 6 then (e.getArg! 4, e.getArg! 5)
      else (e.getArg! 0, e.getArg! 1)
    let (ra, st) ← reifyInt a st
    let (rb, st) ← reifyInt b st
    return (.sub e ra rb none, st)
  if e.isAppOfArity ``Neg.neg 3 || e.isAppOfArity ``Int.neg 1 then
    let a := if e.isAppOfArity ``Neg.neg 3 then e.getArg! 2 else e.getArg! 0
    let (ra, st) ← reifyInt a st
    return (.neg e ra, st)
  if e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``Int.mul 2 then
    let (a, b) :=
      if e.isAppOfArity ``HMul.hMul 6 then (e.getArg! 4, e.getArg! 5)
      else (e.getArg! 0, e.getArg! 1)
    if let some k ← evalGroundInt? a then
      let (rb, st) ← reifyInt b st
      return (.scaleInt e k rb false, st)
    if let some k ← evalGroundInt? b then
      let (ra, st) ← reifyInt a st
      return (.scaleInt e k ra true, st)
  let (idx, tbl) ← findOrInsertAtom st.tbl e none
  return (.var idx e, { st with tbl })

private partial def buildReifEq (envExpr : Expr) : ReifStep → MetaM Expr
  | .const orig _ =>
    mkEqRefl orig
  | .var _ orig =>
    mkEqRefl orig
  | .add _ a b isNatLift natA natB => do
    let pa ← buildReifEq envExpr a
    let pb ← buildReifEq envExpr b
    let pAdd ← mkCongr (← mkCongrArg (mkConst ``Int.add) pa) pb
    if isNatLift then
      let pLift := mkApp2 (mkConst `Anneal.InitLemmas.int_ofNat_add) natA natB
      let pSym ← mkEqSymm pLift
      mkEqTrans pSym pAdd
    else
      return pAdd
  | .sub _ a b natSubLe? => do
    let pa ← buildReifEq envExpr a
    let pb ← buildReifEq envExpr b
    let pSub ← mkCongr (← mkCongrArg (mkConst ``Int.sub) pa) pb
    match natSubLe? with
    | none => return pSub
    | some (natA, natB, hLe) =>
      let pLift := mkApp3 (mkConst `Anneal.InitLemmas.int_ofNat_sub_of_le) natA natB hLe
      let pSym ← mkEqSymm pLift
      mkEqTrans pSym pSub
  | .neg _ a => do
    let pa ← buildReifEq envExpr a
    mkCongrArg (mkConst ``Int.neg) pa
  | .scaleNat _ k a commNat? => do
    let pa ← buildReifEq envExpr a
    let pMul ← mkCongrArg (mkApp (mkConst ``Int.mul) (mkIntLit (Int.ofNat k))) pa
    match commNat? with
    | none => return pMul
    | some (natA, natB) =>
      let pComm := mkApp2 (mkConst ``Nat.mul_comm) natA natB
      let pLift ← mkCongrArg (mkConst ``Int.ofNat) pComm
      mkEqTrans pLift pMul
  | .scaleInt _ k a commInt => do
    let pa ← buildReifEq envExpr a
    let pMul ← mkCongrArg (mkApp (mkConst ``Int.mul) (mkIntLit k)) pa
    if commInt then
      let xTy ← inferType pa
      let xOrig := xTy.getArg! 1
      let pComm := mkApp2 (mkConst `Anneal.Auto.LinCert.int_mul_comm) xOrig (mkIntLit k)
      mkEqTrans pComm pMul
    else
      return pMul

private structure FmRow where
  const : Int
  coeffs : Array Int
  weights : Array Nat

private def natGcdList (xs : Array Nat) : Nat :=
  xs.foldl (init := 0) Nat.gcd

private def normalizeFmRow (r : FmRow) : FmRow :=
  let gW := natGcdList r.weights
  if gW > 1 then
    let gC := r.coeffs.foldl (init := r.const.natAbs) (fun acc c => Nat.gcd acc c.natAbs)
    let g := Nat.gcd gW gC
    if g > 1 then
      let gi := Int.ofNat g
      { const := r.const / gi
        coeffs := r.coeffs.map (· / gi)
        weights := r.weights.map (· / g) }
    else r
  else r

/-- Pure-Lean bounded Fourier-Motzkin Farkas oracle (`maxRows := 4000`,
`maxPairs := 16000`). Runs in `CoreM` with periodic `Core.checkMaxHeartbeats`
checks and `Std.HashSet` O(1) row deduplication so fractional heartbeat caps
interrupt cleanly on non-Farkas goals. -/
private def findFarkasWeights (nVars : Nat) (initialRows : Array (Int × Array Int))
    (maxRows : Nat := 4000) (maxPairs : Nat := 16000) :
    CoreM (Option (Array Nat)) := do
  let nHyps := initialRows.size
  let mut rows : Array FmRow := #[]
  for i in [:nHyps] do
    let (c, cs) := initialRows[i]!
    let mut w := Array.replicate nHyps 0
    w := w.set! i 1
    let row : FmRow := { const := c, coeffs := cs, weights := w }
    if cs.all (· == 0) && c < 0 then
      return some w
    rows := rows.push row
  let mut totalPairs : Nat := 0
  for v in [:nVars] do
    let mut zeroRows : Array FmRow := #[]
    let mut posRows : Array FmRow := #[]
    let mut negRows : Array FmRow := #[]
    for r in rows do
      let cv := r.coeffs[v]!
      if cv == 0 then zeroRows := zeroRows.push r
      else if cv > 0 then posRows := posRows.push r
      else negRows := negRows.push r
    let mut nextRows : Array FmRow := zeroRows
    let mut seenKeys : Std.HashSet (Int × Array Int) := {}
    for r in zeroRows do
      seenKeys := seenKeys.insert (r.const, r.coeffs)
    for p in posRows do
      if nextRows.size ≥ maxRows || totalPairs ≥ maxPairs then break
      let cp := p.coeffs[v]!.natAbs
      for n in negRows do
        if nextRows.size ≥ maxRows || totalPairs ≥ maxPairs then break
        totalPairs := totalPairs + 1
        if totalPairs % 64 == 0 then
          Core.checkMaxHeartbeats "lin_cert"
        let cn := n.coeffs[v]!.natAbs
        let g := Nat.gcd cp cn
        let kp := cn / g
        let kn := cp / g
        let newConst := Int.ofNat kp * p.const + Int.ofNat kn * n.const
        let mut newCoeffs := Array.replicate nVars (0 : Int)
        for j in [:nVars] do
          newCoeffs := newCoeffs.set! j (Int.ofNat kp * p.coeffs[j]! + Int.ofNat kn * n.coeffs[j]!)
        let mut newWeights := Array.replicate nHyps 0
        for i in [:nHyps] do
          newWeights := newWeights.set! i (kp * p.weights[i]! + kn * n.weights[i]!)
        let comb := normalizeFmRow { const := newConst, coeffs := newCoeffs, weights := newWeights }
        if comb.coeffs.all (· == 0) && comb.const < 0 then
          return some comb.weights
        let key := (comb.const, comb.coeffs)
        if !seenKeys.contains key then
          seenKeys := seenKeys.insert key
          nextRows := nextRows.push comb
    rows := nextRows
  for r in rows do
    if r.coeffs.all (· == 0) && r.const < 0 then
      return some r.weights
  return none

private def exprToDense (nVars : Nat) (e : LinExpr) : Int × Array Int :=
  let rec go (scale : Int) : LinExpr → Int × Array Int → Int × Array Int
    | .const c, (k, cs) => (k + scale * c, cs)
    | .var idx, (k, cs) =>
      if idx < nVars then (k, cs.set! idx (cs[idx]! + scale)) else (k, cs)
    | .add a b, acc => go scale b (go scale a acc)
    | .sub a b, acc => go (-scale) b (go scale a acc)
    | .neg a, acc => go (-scale) a acc
    | .scaleNat m a, acc => go (scale * Int.ofNat m) a acc
    | .scaleInt m a, acc => go (scale * m) a acc
  go 1 e (0, Array.replicate nVars (0 : Int))

/-- Close a `False` goal from linear inequalities in the local context via
`Anneal.Auto.LinCert.farkas_contradiction` and
`BoolCertCut.seal farkasCheck _ rfl`. -/
private def closeFalseWithLinCert : TacticM Unit := withMainContext do
  let env ← getEnv
  if !env.contains `Anneal.Auto.LinCert.farkas_contradiction then
    throwError "lin_cert: Anneal.Auto.LinCert is not imported in the current environment"
  let lctx ← getLCtx
  let mut st : ReifState := {}
  let mut hypList : Array (ReifStep × Expr) := #[]

  let addIntNonneg (e : Expr) (pf : Expr) (st : ReifState)
      (hl : Array (ReifStep × Expr)) : MetaM (ReifState × Array (ReifStep × Expr)) := do
    let (r, st) ← reifyInt e st
    return (st, hl.push (r, pf))

  let addLe (α a b hExpr : Expr) (st : ReifState)
      (hl : Array (ReifStep × Expr)) : MetaM (ReifState × Array (ReifStep × Expr)) := do
    if ← isDefEq α (mkConst ``Nat) then
      let pf := mkApp3 (mkConst `Anneal.Auto.LinCert.int_nonneg_of_nat_le) a b hExpr
      let diff := mkApp2 (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) b) (mkApp (mkConst ``Int.ofNat) a)
      addIntNonneg diff pf st hl
    else if ← isDefEq α (mkConst ``Int) then
      if (← evalGroundInt? a) == some 0 then
        addIntNonneg b hExpr st hl
      else
        let pf := mkApp3 (mkConst `Anneal.Auto.LinCert.int_nonneg_of_le_basic) a b hExpr
        let diff := mkApp2 (mkConst ``Int.sub) b a
        addIntNonneg diff pf st hl
    else
      return (st, hl)

  let addLt (α a b hExpr : Expr) (st : ReifState)
      (hl : Array (ReifStep × Expr)) : MetaM (ReifState × Array (ReifStep × Expr)) := do
    if ← isDefEq α (mkConst ``Nat) then
      let pf := mkApp3 (mkConst `Anneal.Auto.LinCert.int_nonneg_of_nat_lt) a b hExpr
      let diff := mkApp2 (mkConst ``Int.sub)
        (mkApp2 (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) b) (mkApp (mkConst ``Int.ofNat) a))
        (mkIntLit 1)
      addIntNonneg diff pf st hl
    else if ← isDefEq α (mkConst ``Int) then
      let pf := mkApp3 (mkConst `Anneal.Auto.LinCert.int_nonneg_of_lt_basic) a b hExpr
      let diff := mkApp2 (mkConst ``Int.sub) (mkApp2 (mkConst ``Int.sub) b a) (mkIntLit 1)
      addIntNonneg diff pf st hl
    else
      return (st, hl)

  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).consumeMData
    if ty.isAppOfArity ``LE.le 4 then
      (st, hypList) ← addLe (ty.getArg! 0) (ty.getArg! 2) (ty.getArg! 3) decl.toExpr st hypList
    else if ty.isAppOfArity ``GE.ge 4 then
      (st, hypList) ← addLe (ty.getArg! 0) (ty.getArg! 3) (ty.getArg! 2) decl.toExpr st hypList
    else if ty.isAppOfArity ``LT.lt 4 then
      (st, hypList) ← addLt (ty.getArg! 0) (ty.getArg! 2) (ty.getArg! 3) decl.toExpr st hypList
    else if ty.isAppOfArity ``GT.gt 4 then
      (st, hypList) ← addLt (ty.getArg! 0) (ty.getArg! 3) (ty.getArg! 2) decl.toExpr st hypList
    else if ty.isAppOfArity ``Nat.le 2 then
      (st, hypList) ← addLe (mkConst ``Nat) (ty.getArg! 0) (ty.getArg! 1) decl.toExpr st hypList
    else if ty.isAppOfArity ``Nat.lt 2 then
      (st, hypList) ← addLt (mkConst ``Nat) (ty.getArg! 0) (ty.getArg! 1) decl.toExpr st hypList
    else if ty.isAppOfArity ``Eq 3 then
      let α := ty.getArg! 0
      let a := ty.getArg! 1
      let b := ty.getArg! 2
      if ← isDefEq α (mkConst ``Nat) then
        let pf1 := mkApp3 (mkConst `Anneal.Auto.LinCert.int_nonneg_of_nat_eq_le) a b decl.toExpr
        let diff1 := mkApp2 (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) b) (mkApp (mkConst ``Int.ofNat) a)
        (st, hypList) ← addIntNonneg diff1 pf1 st hypList
        let pf2 := mkApp3 (mkConst `Anneal.Auto.LinCert.int_nonneg_of_nat_eq_ge) a b decl.toExpr
        let diff2 := mkApp2 (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) a) (mkApp (mkConst ``Int.ofNat) b)
        (st, hypList) ← addIntNonneg diff2 pf2 st hypList
      else if ← isDefEq α (mkConst ``Int) then
        let pf1 := mkApp3 (mkConst `Anneal.Auto.LinCert.int_nonneg_of_int_eq_le) a b decl.toExpr
        let diff1 := mkApp2 (mkConst ``Int.sub) b a
        (st, hypList) ← addIntNonneg diff1 pf1 st hypList
        let pf2 := mkApp3 (mkConst `Anneal.Auto.LinCert.int_nonneg_of_int_eq_ge) a b decl.toExpr
        let diff2 := mkApp2 (mkConst ``Int.sub) a b
        (st, hypList) ← addIntNonneg diff2 pf2 st hypList

  for (idx, pf) in st.tbl.nonnegProofs do
    hypList := hypList.push (.var idx st.tbl.atoms[idx]!, pf)
  for extra in st.extraHyps do
    hypList := hypList.push extra

  let nVars := st.tbl.atoms.size
  let denseRows := hypList.map fun (r, _) => exprToDense nVars r.toLinExpr
  let some weights ← findFarkasWeights nVars denseRows
    | throwError "lin_cert: no Farkas contradiction certificate found"

  let envExpr := mkEnvExpr st.tbl.atoms
  let mut selected : Array (Nat × ReifStep × Expr) := #[]
  for i in [:weights.size] do
    let w := weights[i]!
    if w > 0 then
      let (r, pf) := hypList[i]!
      selected := selected.push (w, r, pf)

  let iLinTy := mkConst `Anneal.Auto.LinCert.ILinExpr
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) iLinTy
  let mut psExpr : Expr := mkApp (mkConst ``List.nil [Level.zero]) pairTy
  let mut allExpr : Expr := mkApp (mkConst `Anneal.Auto.LinCert.AllGeZero.nil) envExpr
  for revIdx in [:selected.size] do
    let idx := selected.size - 1 - revIdx
    let (w, r, pf) := selected[idx]!
    let linExpr := r.toLinExpr
    let linExprStx := mkILinExprSyntax linExpr
    let eqPf ← buildReifEq envExpr r
    let eqTy ← inferType eqPf
    let xOrig := eqTy.getArg! 1
    let gePf := mkApp5 (mkConst `Anneal.Auto.LinCert.nonneg_eval_of_eq) envExpr linExprStx xOrig pf eqPf
    let wExpr := mkNatLit w
    let pairExpr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      (mkConst ``Nat) iLinTy wExpr linExprStx
    allExpr := mkApp6 (mkConst `Anneal.Auto.LinCert.AllGeZero.cons) envExpr wExpr linExprStx psExpr gePf allExpr
    psExpr := mkApp3 (mkConst ``List.cons [Level.zero]) pairTy pairExpr psExpr

  let certCheck := mkConst `Anneal.Auto.LinCert.farkasCheck
  let boolTrue := mkConst ``Bool.true
  let rflPf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) boolTrue
  let sealPf := mkApp4 (mkConst `Anneal.Framework.StepWp.BoolCertCut.seal)
    (mkApp (mkConst ``List [Level.zero]) pairTy) certCheck psExpr rflPf
  let finalPf := mkApp4 (mkConst `Anneal.Auto.LinCert.farkas_contradiction) envExpr psExpr allExpr sealPf
  let mvar ← getMainGoal
  Meta.check finalPf
  let pfTy ← inferType finalPf
  let goalTy ← mvar.getType
  if !(← isDefEq pfTy goalTy) then
    throwError "lin_cert: constructed Farkas proof type mismatch"
  mvar.assign finalPf
  replaceMainGoal []

/-- Apply a refutation lemma `lemmaName` that reduces the main goal to one or
more `(0 ≤ _) → False` subgoals, introduce each negated hypothesis, and close
every subgoal with `closeFalseWithLinCert`. -/
private def applyRefutationAndClose (lemmaName : Name) : TacticM Unit := do
  let mvar ← getMainGoal
  let gs ← mvar.apply (mkConst lemmaName)
  for g in gs do
    let (_, g') ← g.intro1
    setGoals [g']
    closeFalseWithLinCert
  setGoals []

/-- Discharge linear arithmetic goals (`≤`, `<`, `≥`, `>`, `=`, `↔`, `¬`,
`False`) using reflective `Anneal.Auto.LinCert` Farkas certificates under
`{propext}` only, focused strictly on the main goal. -/
private partial def runLinCertFocused : TacticM Unit := withMainContext do
  let mvar ← getMainGoal
  let tgt := (← instantiateMVars (← mvar.getType)).consumeMData
  if tgt.isAppOfArity ``Iff 2 then
    let gs ← mvar.apply (mkConst ``Iff.intro)
    for g in gs do
      let (_, g') ← g.intro1
      setGoals [g']
      runLinCertFocused
    setGoals []
    return
  if tgt.isAppOfArity ``And 2 then
    let gs ← mvar.apply (mkConst ``And.intro)
    for g in gs do
      setGoals [g]
      runLinCertFocused
    setGoals []
    return
  if tgt.isConstOf ``False then
    closeFalseWithLinCert
    return
  if tgt.isAppOfArity ``Not 1 then
    let inner := (tgt.getArg! 0).consumeMData
    if inner.isAppOfArity ``LT.lt 4 || inner.isAppOfArity ``GT.gt 4 then
      let α := inner.getArg! 0
      if ← isDefEq α (mkConst ``Int) then
        applyRefutationAndClose `Anneal.Auto.LinCert.int_not_lt_of_farkas; return
      if ← isDefEq α (mkConst ``Nat) then
        applyRefutationAndClose `Anneal.Auto.LinCert.nat_not_lt_of_farkas; return
    if inner.isAppOfArity ``LE.le 4 || inner.isAppOfArity ``GE.ge 4 then
      let α := inner.getArg! 0
      if ← isDefEq α (mkConst ``Int) then
        applyRefutationAndClose `Anneal.Auto.LinCert.int_not_le_of_farkas; return
      if ← isDefEq α (mkConst ``Nat) then
        applyRefutationAndClose `Anneal.Auto.LinCert.nat_not_le_of_farkas; return
  if tgt.isAppOfArity ``LE.le 4 || tgt.isAppOfArity ``GE.ge 4 then
    let α := tgt.getArg! 0
    if ← isDefEq α (mkConst ``Nat) then
      applyRefutationAndClose `Anneal.Auto.LinCert.nat_le_of_not_lt_farkas; return
    if ← isDefEq α (mkConst ``Int) then
      applyRefutationAndClose `Anneal.Auto.LinCert.int_le_of_not_lt_farkas; return
  if tgt.isAppOfArity ``Nat.le 2 then
    applyRefutationAndClose `Anneal.Auto.LinCert.nat_le_of_not_lt_farkas; return
  if tgt.isAppOfArity ``LT.lt 4 || tgt.isAppOfArity ``GT.gt 4 then
    let α := tgt.getArg! 0
    if ← isDefEq α (mkConst ``Nat) then
      applyRefutationAndClose `Anneal.Auto.LinCert.nat_lt_of_not_le_farkas; return
    if ← isDefEq α (mkConst ``Int) then
      applyRefutationAndClose `Anneal.Auto.LinCert.int_lt_of_not_le_farkas; return
  if tgt.isAppOfArity ``Nat.lt 2 then
    applyRefutationAndClose `Anneal.Auto.LinCert.nat_lt_of_not_le_farkas; return
  if tgt.isAppOfArity ``Eq 3 then
    let α := tgt.getArg! 0
    if ← isDefEq α (mkConst ``Nat) then
      applyRefutationAndClose `Anneal.Auto.LinCert.nat_eq_of_farkas; return
    if ← isDefEq α (mkConst ``Int) then
      applyRefutationAndClose `Anneal.Auto.LinCert.int_eq_of_farkas; return
  throwError "lin_cert: unsupported goal shape: {tgt}"

/-- Focus on the main goal and discharge it with `Anneal.Auto.LinCert` while
keeping sibling goals in the goal list. -/
def runLinCertCore : TacticM Unit := focus runLinCertFocused

/-! ## 3. Constructive `{propext}` `DivLemma` Stage (`runDivLemmaCore`) -/

private def hasModConstant (e : Expr) : Bool :=
  e.getUsedConstants.any fun c => c == ``Nat.mod || c == ``HMod.hMod

private def tryApplyConst (g : MVarId) (lemmaName : Name) : MetaM (Option (List MVarId)) := do
  let env ← getEnv
  if !env.contains lemmaName then return none
  let s ← saveState
  try
    let gs ← g.apply (mkConst lemmaName)
    return some gs
  catch e =>
    if e.isInterrupt then
      throw e
    restoreState s
    Core.checkMaxHeartbeats "div_lemma"
    return none

/-- Recursively close modular alignment / divisibility goals (`%` or `Nat.mod`)
using zero-axiom `Anneal.Auto.LinCert` lemmas (`nat_add_mul_mod_eq_of_mod_eq*`,
`nat_mul_add_mod_eq_of_mod_eq*`, `nat_mul_mod_*`,
`nat_add_mod_eq_zero_of_mod_eq_zero`, `nat_mod_eq_of_lt_bound`,
`nat_mod_lt_of_le_bound`). Produces compact direct proof terms (`tree_to_dag`
typically `~3–6`) with zero `Quot.sound` and zero `Classical.choice`. -/
private partial def closeDivLemmaGoal (fuel : Nat) (g : MVarId) : MetaM Bool := do
  Core.checkMaxHeartbeats "div_lemma"
  g.withContext do
    if ← g.assumptionCore then
      return true
    let sRefl ← saveState
    try
      g.refl
      return true
    catch e =>
      if e.isInterrupt then
        throw e
      restoreState sRefl
      Core.checkMaxHeartbeats "div_lemma"
    if fuel == 0 then
      return false
    -- Try single-step zero-subgoal modular identities first.
    for directLemma in #[
      `Anneal.Auto.LinCert.nat_mul_mod_left,
      `Anneal.Auto.LinCert.nat_mul_mod_right,
      ``Nat.mod_self,
      ``Nat.zero_mod
    ] do
      let s ← saveState
      if let some [] ← tryApplyConst g directLemma then
        return true
      restoreState s
    -- Try structural congruence / reduction lemmas and recurse on subgoals.
    for stepLemma in #[
      `Anneal.Auto.LinCert.nat_add_mul_mod_eq_of_mod_eq,
      `Anneal.Auto.LinCert.nat_add_mul_mod_eq_of_mod_eq_left,
      `Anneal.Auto.LinCert.nat_mul_add_mod_eq_of_mod_eq_right,
      `Anneal.Auto.LinCert.nat_mul_add_mod_eq_of_mod_eq_left,
      `Anneal.Auto.LinCert.nat_add_mod_eq_zero_of_mod_eq_zero,
      `Anneal.Auto.LinCert.nat_mod_eq_of_lt_bound,
      `Anneal.Auto.LinCert.nat_mod_lt_of_le_bound
    ] do
      let s ← saveState
      if let some gs ← tryApplyConst g stepLemma then
        let mut allOk := true
        for sub in gs do
          if !(← closeDivLemmaGoal (fuel - 1) sub) then
            allOk := false
            break
        if allOk then
          return true
      restoreState s
    return false

/-- Focused `{propext}` `DivLemma` tactic stage. -/
def runDivLemmaCore : TacticM Unit := focus do
  let mvar ← getMainGoal
  let tgt ← instantiateMVars (← mvar.getType)
  if !hasModConstant tgt then
    throwError "div_lemma: goal contains no modular arithmetic"
  if ← closeDivLemmaGoal 6 mvar then
    replaceMainGoal []
  else
    throwError "div_lemma: could not discharge modular goal"

/-! ## 4. Constructive `{propext}` `BitVec` ↔ `Nat.testBit` Bridge (`runBvBridgeCore`) -/

/-- Reduce closed ground `Bool`-typed subterms in `e` to `Bool.true` or
`Bool.false` via kernel definitional equality (`rfl`), producing a zero-axiom
congruence proof `e = e'`. -/
partial def reduceClosedBoolExpr (e : Expr) : MetaM (Expr × Option Expr) := do
  if !e.hasFVar && !e.hasMVar then
    let ty ← inferType e
    if ty.isConstOf ``Bool then
      if e.isConstOf ``Bool.true || e.isConstOf ``Bool.false then
        return (e, none)
      let reduced ← whnf e
      if reduced.isConstOf ``Bool.true || reduced.isConstOf ``Bool.false then
        let pf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) reduced
        return (reduced, some pf)
  match e with
  | .app f a =>
    let (f', pfF?) ← reduceClosedBoolExpr f
    let (a', pfA?) ← reduceClosedBoolExpr a
    match pfF?, pfA? with
    | none, none => return (e, none)
    | some pfF, none => return (.app f' a, some (← mkCongrFun pfF a))
    | none, some pfA => return (.app f a', some (← mkCongrArg f pfA))
    | some pfF, some pfA => return (.app f' a', some (← mkCongr pfF pfA))
  | _ => return (e, none)

/-- Simplify a `Bool` expression containing `&&`, `||`, `!`, `xor` and
`Bool.true`/`Bool.false`, returning `(simplified, proof : e = simplified)`. -/
private partial def simpBoolExpr (e : Expr) : MetaM (Expr × Expr) := do
  let e := e.consumeMData
  if !e.hasFVar && !e.hasMVar then
    let reduced ← whnf e
    if reduced.isConstOf ``Bool.true || reduced.isConstOf ``Bool.false then
      return (reduced, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) reduced)
  if e.isAppOfArity ``Bool.and 2 then
    let (a', pa) ← simpBoolExpr (e.getArg! 0)
    let (b', pb) ← simpBoolExpr (e.getArg! 1)
    let pCongr ← mkCongr (← mkCongrArg (mkConst ``Bool.and) pa) pb
    if a'.isConstOf ``Bool.true then
      return (b', ← mkEqTrans pCongr (mkApp (mkConst ``Bool.true_and) b'))
    if b'.isConstOf ``Bool.true then
      return (a', ← mkEqTrans pCongr (mkApp (mkConst ``Bool.and_true) a'))
    if a'.isConstOf ``Bool.false then
      return (mkConst ``Bool.false, ← mkEqTrans pCongr (mkApp (mkConst ``Bool.false_and) b'))
    if b'.isConstOf ``Bool.false then
      return (mkConst ``Bool.false, ← mkEqTrans pCongr (mkApp (mkConst ``Bool.and_false) a'))
    return (mkApp2 (mkConst ``Bool.and) a' b', pCongr)
  if e.isAppOfArity ``Bool.or 2 then
    let (a', pa) ← simpBoolExpr (e.getArg! 0)
    let (b', pb) ← simpBoolExpr (e.getArg! 1)
    let pCongr ← mkCongr (← mkCongrArg (mkConst ``Bool.or) pa) pb
    if a'.isConstOf ``Bool.true then
      return (mkConst ``Bool.true, ← mkEqTrans pCongr (mkApp (mkConst ``Bool.true_or) b'))
    if b'.isConstOf ``Bool.true then
      return (mkConst ``Bool.true, ← mkEqTrans pCongr (mkApp (mkConst ``Bool.or_true) a'))
    if a'.isConstOf ``Bool.false then
      return (b', ← mkEqTrans pCongr (mkApp (mkConst ``Bool.false_or) b'))
    if b'.isConstOf ``Bool.false then
      return (a', ← mkEqTrans pCongr (mkApp (mkConst ``Bool.or_false) a'))
    return (mkApp2 (mkConst ``Bool.or) a' b', pCongr)
  if e.isAppOfArity ``Bool.not 1 then
    let (a', pa) ← simpBoolExpr (e.getArg! 0)
    let pCongr ← mkCongrArg (mkConst ``Bool.not) pa
    if a'.isConstOf ``Bool.true then
      return (mkConst ``Bool.false, ← mkEqTrans pCongr (mkConst ``Bool.not_true))
    if a'.isConstOf ``Bool.false then
      return (mkConst ``Bool.true, ← mkEqTrans pCongr (mkConst ``Bool.not_false))
    return (mkApp (mkConst ``Bool.not) a', pCongr)
  if e.isAppOfArity ``bne 4 then
    let (a', pa) ← simpBoolExpr (e.getArg! 2)
    let (b', pb) ← simpBoolExpr (e.getArg! 3)
    let bneFn := mkApp2 (mkConst ``bne [Level.zero]) (e.getArg! 0) (e.getArg! 1)
    let pCongr ← mkCongr (← mkCongrArg bneFn pa) pb
    if a'.isConstOf ``Bool.false then
      return (b', ← mkEqTrans pCongr (mkApp (mkConst `Anneal.Auto.bool_false_bne) b'))
    if b'.isConstOf ``Bool.false then
      return (a', ← mkEqTrans pCongr (mkApp (mkConst `Anneal.Auto.bool_bne_false) a'))
    return (mkApp2 bneFn a' b', pCongr)
  return (e, ← mkEqRefl e)

/-- Extract `(widthExpr, innerBvExpr, bitIdxExpr)` from `BitVec.getMsbD` or
`getLsbD` (or `Anneal.BitVec` equivalents), together with a proof
`lhs = bv.toNat.testBit bitIdx`. -/
private def unfoldBvBitQuery? (lhs : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let lhs := lhs.consumeMData
  if lhs.isAppOfArity ``BitVec.getMsbD 3 || lhs.isAppOfArity `Anneal.BitVec.getMsbD 3 then
    let wExpr := lhs.getArg! 0
    let bv := lhs.getArg! 1
    let iExpr := lhs.getArg! 2
    let some w ← evalGroundNat? wExpr | return none
    let some i ← evalGroundNat? iExpr | return none
    if !(i < w) then return none
    let bitIdx := mkNatLit (w - 1 - i)
    -- `of_decide_eq_true (rfl : decide (i < w) = true)` proves `i < w`
    -- with zero axioms.
    let hiPf := mkApp3 (mkConst ``of_decide_eq_true)
      (mkApp4 (mkConst ``LT.lt [Level.zero]) (mkConst ``Nat) (mkConst ``instLTNat) iExpr wExpr)
      (mkApp2 (mkConst ``Nat.decLt) iExpr wExpr)
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    let stepPf := mkApp4 (mkConst `Anneal.Auto.bv_getMsbD_eq_testBit) wExpr bv iExpr hiPf
    return some (wExpr, bv, bitIdx, stepPf)
  if lhs.isAppOfArity ``BitVec.getLsbD 3 || lhs.isAppOfArity `Anneal.BitVec.getLsbD 3 then
    let wExpr := lhs.getArg! 0
    let bv := lhs.getArg! 1
    let iExpr := lhs.getArg! 2
    let some _ ← evalGroundNat? wExpr | return none
    let some i ← evalGroundNat? iExpr | return none
    let bitIdx := mkNatLit i
    let stepPf := mkApp3 (mkConst `Anneal.Auto.bv_getLsbD_eq_testBit) wExpr bv iExpr
    return some (wExpr, bv, bitIdx, stepPf)
  return none

/-- Recursively reduce `Nat.testBit (bv.toNat) bitIdx` to a simplified `Bool`
expression using only `Anneal.Auto.nat_testBit_{land,lor,xor}` and
`Anneal.BitVec.getLsbD_not_of_lt` (funext-free `{propext}`, zero
`Init.Data.BitVec.Lemmas`, zero `Classical.choice`). -/
private partial def reduceBvTestBit (wExpr bv bitIdx : Expr) :
    MetaM (Expr × Expr) := do
  let bv := bv.consumeMData
  let toNat := mkApp2 (mkConst ``BitVec.toNat) wExpr bv
  let tbExpr := mkApp2 (mkConst ``Nat.testBit) toNat bitIdx
  -- Fast path for closed ground bitvectors (`BitVec.ofNat 64 ...`, `~~~const`).
  if !bv.hasFVar && !bv.hasMVar then
    let reduced ← whnf tbExpr
    if reduced.isConstOf ``Bool.true || reduced.isConstOf ``Bool.false then
      return (reduced, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) reduced)
  let tryBinOp (a b : Expr) (bridgeLemma : Name) (boolOpFn : Expr) : MetaM (Expr × Expr) := do
    let aNat := mkApp2 (mkConst ``BitVec.toNat) wExpr a
    let bNat := mkApp2 (mkConst ``BitVec.toNat) wExpr b
    let pBridge := mkApp3 (mkConst bridgeLemma) aNat bNat bitIdx
    let (ra, pa) ← reduceBvTestBit wExpr a bitIdx
    let (rb, pb) ← reduceBvTestBit wExpr b bitIdx
    let pCongr ← mkCongr (← mkCongrArg boolOpFn pa) pb
    let combined := mkApp2 boolOpFn ra rb
    let (simpRes, pSimp) ← simpBoolExpr combined
    return (simpRes, ← mkEqTrans pBridge (← mkEqTrans pCongr pSimp))
  let beqBool ← Meta.synthInstance (mkApp (mkConst ``BEq [Level.zero]) (mkConst ``Bool))
  let bneBoolFn := mkApp2 (mkConst ``bne [Level.zero]) (mkConst ``Bool) beqBool
  if bv.isAppOfArity ``HAnd.hAnd 6 then
    return ← tryBinOp (bv.getArg! 4) (bv.getArg! 5) `Anneal.Auto.nat_testBit_land (mkConst ``Bool.and)
  if bv.isAppOfArity `Anneal.BitVec.and 3 || bv.isAppOfArity ``BitVec.and 3 then
    return ← tryBinOp (bv.getArg! 1) (bv.getArg! 2) `Anneal.Auto.nat_testBit_land (mkConst ``Bool.and)
  if bv.isAppOfArity ``HOr.hOr 6 then
    return ← tryBinOp (bv.getArg! 4) (bv.getArg! 5) `Anneal.Auto.nat_testBit_lor (mkConst ``Bool.or)
  if bv.isAppOfArity `Anneal.BitVec.or 3 || bv.isAppOfArity ``BitVec.or 3 then
    return ← tryBinOp (bv.getArg! 1) (bv.getArg! 2) `Anneal.Auto.nat_testBit_lor (mkConst ``Bool.or)
  if bv.isAppOfArity ``HXor.hXor 6 then
    return ← tryBinOp (bv.getArg! 4) (bv.getArg! 5) `Anneal.Auto.nat_testBit_xor bneBoolFn
  if bv.isAppOfArity `Anneal.BitVec.xor 3 || bv.isAppOfArity ``BitVec.xor 3 then
    return ← tryBinOp (bv.getArg! 1) (bv.getArg! 2) `Anneal.Auto.nat_testBit_xor bneBoolFn
  if bv.isAppOfArity ``Complement.complement 3 || bv.isAppOfArity `Anneal.BitVec.not 2 || bv.isAppOfArity ``BitVec.not 2 then
    let a := if bv.isAppOfArity ``Complement.complement 3 then bv.getArg! 2 else bv.getArg! 1
    let some w ← evalGroundNat? wExpr | return (tbExpr, ← mkEqRefl tbExpr)
    let some k ← evalGroundNat? bitIdx | return (tbExpr, ← mkEqRefl tbExpr)
    if k < w then
      let hkPf := mkApp3 (mkConst ``of_decide_eq_true)
        (mkApp4 (mkConst ``LT.lt [Level.zero]) (mkConst ``Nat) (mkConst ``instLTNat) bitIdx wExpr)
        (mkApp2 (mkConst ``Nat.decLt) bitIdx wExpr)
        (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
      let pNot := mkApp4 (mkConst `Anneal.BitVec.getLsbD_not_of_lt) wExpr a bitIdx hkPf
      let (ra, pa) ← reduceBvTestBit wExpr a bitIdx
      let pCongr ← mkCongrArg (mkConst ``Bool.not) pa
      let (simpRes, pSimp) ← simpBoolExpr (mkApp (mkConst ``Bool.not) ra)
      return (simpRes, ← mkEqTrans pNot (← mkEqTrans pCongr pSimp))
  return (tbExpr, ← mkEqRefl tbExpr)

/-- Focused constructive `{propext}` `BitVec` ↔ `Nat.testBit` bridge tactic.
Discharges bit-mask goals over `Anneal.BitVec` (`{propext}`-only) and standard
`Init.Data.BitVec.Basic` `&&&`/`|||`/`^^^`/`~~~` (statement-imposed
`{propext, Quot.sound}`, zero `Classical.choice`, no `BitVec.Lemmas`). -/
def runBvBridgeCore : TacticM Unit := focus <| withMainContext do
  let env ← getEnv
  if !env.contains `Anneal.Auto.bv_getMsbD_eq_testBit then
    throwError "bv_bridge: Anneal.Auto is not imported in the current environment"
  let mvar ← getMainGoal
  let tgt := (← instantiateMVars (← mvar.getType)).consumeMData
  if !tgt.isAppOfArity ``Eq 3 then
    throwError "bv_bridge: expected equality goal"
  let α := tgt.getArg! 0
  if !(← isDefEq α (mkConst ``Bool)) then
    throwError "bv_bridge: expected Bool equality goal"
  let lhs := tgt.getArg! 1
  let rhs := tgt.getArg! 2
  let some (wExpr, bv, bitIdx, pUnfold) ← unfoldBvBitQuery? lhs
    | throwError "bv_bridge: goal LHS is not a concrete-index BitVec getMsbD/getLsbD query"
  let (resLhs, pRed) ← reduceBvTestBit wExpr bv bitIdx
  let pf ← mkEqTrans pUnfold pRed
  if ← isDefEq resLhs rhs then
    Meta.check pf
    mvar.assign pf
    replaceMainGoal []
  else
    throwError "bv_bridge: reduced LHS {resLhs} does not match RHS {rhs}"

/-! ## 5. Shared Stage Utilities -/

/-- Check if the main goal is a closed ground proposition safe for kernel-fast
`decide`. -/
def isClosedGroundGoal : TacticM Bool := do
  let tgt ← instantiateMVars (← getMainTarget)
  return !tgt.hasFVar && !tgt.hasMVar

/-- Replace closed ground `Bool`-typed subterms in the main goal target via
kernel `rfl`. -/
def reduceClosedBoolsInGoal : TacticM Unit := withMainContext do
  let mvar ← getMainGoal
  let tgt ← instantiateMVars (← mvar.getType)
  let (tgt', pf?) ← reduceClosedBoolExpr tgt
  match pf? with
  | none => return ()
  | some pf =>
    let mvar' ← mvar.replaceTargetEq tgt' pf
    replaceMainGoal [mvar']

/-- Run a tactic on an `Iff` goal by splitting via `Iff.intro`, introducing
each side's hypothesis, and running `subTac` on each direction independently
(avoiding `omega`'s `Classical.choice` leak on unsplit `<->` goals). -/
def runOnSplitIff (subTac : TacticM Unit) : TacticM Unit :=
  focus <| withMainContext do
    let mvar ← getMainGoal
    let tgt := (← instantiateMVars (← mvar.getType)).consumeMData
    if !tgt.isAppOfArity ``Iff 2 then
      throwError "not an Iff goal"
    let gs ← mvar.apply (mkConst ``Iff.intro)
    for g in gs do
      let (_, g') ← g.intro1
      setGoals [g']
      withMainContext subTac
    setGoals []

end AnnealAuto
