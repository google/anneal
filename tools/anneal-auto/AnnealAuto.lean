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

/-!
# Untrusted Residual-Obligation Discharger & Deferred Certificate Helper (`AnnealAuto`)

Lives under `tools/anneal-auto/` (outside Pass-1 `theory/`) so
`TrustedBoundary.lean`'s Pass-1 `theory/` syntax and import allowlists remain
untouched and zero-TCB.

Provides:
1. **`@[anneal_simp]` curated simp set:** populated with `{propext}`-only
   `Anneal.BitVec`, `Anneal.Auto.LinCert`, `Anneal.Auto`, and core `Nat`/`Bool`
   lemmas, plus `*_std` syntax bridges for `Init.Data.BitVec.Basic`'s
   `&&&`/`|||`/`^^^`/`~~~` operators (which carry those core operators'
   `Quot.sound` in their statements and only fire on goals already containing
   those operators, remaining gated by `AxiomCeiling`).
2. **Early axiom-ceiling gating (`AxiomCeiling`, `collectExprAxioms`):**
   walks every candidate proof term's constant closure before accepting it,
   enforcing `{propext}`, `{propext, Quot.sound}`, or
   `{propext, Quot.sound, Classical.choice}` and unconditionally rejecting
   `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`, and `sorryAx`.
3. **Pure-Lean Farkas oracle (`lin_cert`):** synthesizes nonnegative integer
   Farkas multipliers via Fourier-Motzkin elimination and emits a
   kernel-checkable `Anneal.Auto.LinCert.farkas_contradiction` term sealed
   behind `BoolCertCut` using strictly `{propext}` (zero `Quot.sound`, zero
   `Classical.choice`).
4. **`anneal_auto` discharger:** implements the ceiling-gated discharge chain:
   - `{propext}`: `rfl` / `assumption` -> closed ground `decide` ->
     `simp only [anneal_simp, *]` (+ `rfl`/`decide`) -> `lin_cert`.
   - `{propext, Quot.sound}`: above + `omega` + `bv_omega`.
   - `{propext, Quot.sound, Classical.choice}`: above + `grind`.
5. **Core `Lean.addDecl` deferred certificate helper (`addDeferredThm`,
   `addDeferredEqThm`, `replayDiffCheck`):** emits `Declaration.thmDecl`
   directly via Core `Lean.addDecl` without elaborator `Meta.isDefEq`
   unfolding, leaving kernel soundness and axiom-ceiling checking to
   `replayDiffCheck` (`Environment.replay` + `Lean.collectAxioms`). Note:
   `tools/anneal-auto/` is a standalone untrusted frontend exercised by
   `ci/test_anneal_auto.py`; integration with `cargo-anneal` target builds is
   future work.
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

/-! ## 2. Early Axiom-Ceiling Gating -/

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

def AxiomCeiling.allows (c : AxiomCeiling) (ax : Name) : Bool :=
  if isForbiddenConstant ax then
    false
  else
    match c with
    | .propextOnly => ax == ``propext
    | .propextQuotSound => ax == ``propext || ax == ``Quot.sound
    | .full => ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice

/-- Collect all axioms (and any forbidden compiler-reflection constants)
transitively referenced by an elaborated expression `e`, using Lean's exact
module-aware `Lean.collectAxioms`. -/
def collectExprAxioms (e : Expr) : MetaM (Array Name) := do
  let mut out : NameSet := {}
  for c in e.getUsedConstants do
    if isForbiddenConstant c then
      out := out.insert c
    let axs ← Lean.collectAxioms c
    for ax in axs do
      out := out.insert ax
  return out.toArray

/-- Return the disallowed axioms of `e` under `ceiling` (empty iff admitted). -/
def disallowedExprAxioms (ceiling : AxiomCeiling) (e : Expr) : MetaM (Array Name) := do
  let axs ← collectExprAxioms e
  return axs.filter (fun ax => !ceiling.allows ax)

/-- Outcome of running one candidate discharge stage under an `AxiomCeiling`. -/
inductive StageResult where
  | accepted
  | tacticFailed
  | rejectedByCeiling (disallowed : Array Name)

/-- Collect every unassigned expression metavariable occurring in `mvar`'s
target type or local-context declarations (types and let-values). -/
private def collectGoalContextMVars (mvar : MVarId) : MetaM (Array MVarId) := do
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
(collected from a goal's target and local-context hypotheses) against
`ceiling`. -/
private def checkTrackedMVarsUnderCeiling (ceiling : AxiomCeiling)
    (trackedMVars : Array MVarId) : MetaM StageResult := do
  let mut bad : Array Name := #[]
  for mv in trackedMVars do
    if ← mv.isAssigned then
      let val ← instantiateMVars (mkMVar mv)
      if val.hasSorry || val.hasSyntheticSorry then
        return .rejectedByCeiling #[`sorryAx]
      let badVal ← disallowedExprAxioms ceiling val
      bad := bad ++ badVal
  if !bad.isEmpty then
    return .rejectedByCeiling bad
  return .accepted

/-- Gate a closed goal's proof term, post-tactic instantiated goal target,
non-implementation-detail local-context hypotheses (types and let-values), and
any newly assigned metavariables in `trackedMVars` against `ceiling`. -/
private def checkGoalAndProofUnderCeiling (ceiling : AxiomCeiling)
    (mvar : MVarId) (trackedMVars : Array MVarId) : MetaM StageResult := do
  let proof ← instantiateMVars (mkMVar mvar)
  let mdecl ← mvar.getDecl
  let goalTy ← instantiateMVars mdecl.type
  if proof.hasSorry || proof.hasSyntheticSorry then
    return .rejectedByCeiling #[`sorryAx]
  if proof.hasExprMVar || goalTy.hasExprMVar then
    return .tacticFailed
  let mut bad := (← disallowedExprAxioms ceiling proof) ++
    (← disallowedExprAxioms ceiling goalTy)
  for ldecl in mdecl.lctx do
    if !ldecl.isImplementationDetail then
      let hypTy ← instantiateMVars ldecl.type
      if hypTy.hasSorry || hypTy.hasSyntheticSorry then
        return .rejectedByCeiling #[`sorryAx]
      bad := bad ++ (← disallowedExprAxioms ceiling hypTy)
      if let some hypVal := ldecl.value? then
        let hypVal ← instantiateMVars hypVal
        if hypVal.hasSorry || hypVal.hasSyntheticSorry then
          return .rejectedByCeiling #[`sorryAx]
        bad := bad ++ (← disallowedExprAxioms ceiling hypVal)
  match ← checkTrackedMVarsUnderCeiling ceiling trackedMVars with
  | .accepted => pure ()
  | .tacticFailed => return .tacticFailed
  | .rejectedByCeiling badMV => bad := bad ++ badMV
  if !bad.isEmpty then
    return .rejectedByCeiling bad
  return .accepted

/-- Run tactic `tac` focused on the current main goal and accept its proof only
if it closes the main goal, keeps sibling goals in the goal list, leaves no
expression metavariables in the goal type or proof term, and keeps the proof
term, post-tactic instantiated goal target, non-implementation-detail
local-context hypotheses, and any shared metavariables assigned during `tac`
strictly within `ceiling`. When the enclosing declaration sets a nonzero
`maxHeartbeats` budget, this stage receives at most
`remaining / max 1 remainingStages` of the remaining declaration heartbeat
budget so that a multi-stage chain stays within the declaration's `1x`
`maxHeartbeats` limit while preventing an early stage timeout from starving
later stages. Non-interrupt runtime exceptions (such as heartbeat or recursion
limits) are caught and converted to `.tacticFailed`. -/
def tryTacticUnderCeiling (ceiling : AxiomCeiling) (tac : TacticM Unit)
    (remainingStages : Nat := 1) : TacticM StageResult := do
  let s ← saveState
  let goals ← getGoals
  let mvar :: siblings := goals
    | return .tacticFailed
  let trackedMVars ← collectGoalContextMVars mvar
  setGoals [mvar]
  let ctx ← readThe Core.Context
  let runBody : TacticM StageResult := do
    tac
    pruneSolvedGoals
    let remaining ← getGoals
    if !remaining.isEmpty then
      restoreState s
      return .tacticFailed
    match ← checkGoalAndProofUnderCeiling ceiling mvar trackedMVars with
    | .accepted =>
      setGoals siblings
      return .accepted
    | .tacticFailed =>
      restoreState s
      return .tacticFailed
    | .rejectedByCeiling bad =>
      restoreState s
      return .rejectedByCeiling bad
  let runCapped : TacticM StageResult := do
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

/-! ## 3. Pure-Lean Farkas Oracle & `lin_cert` Tactic (`{propext}`-only) -/

private structure LinearAtomTable where
  /-- Integer-typed expressions representing each variable index `0, 1, ...`. -/
  atoms : Array Expr := #[]
  /-- Indices of atoms known to be `Int.ofNat _` (nonnegative). -/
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

private def mkILinExprSyntax : ILinExpr → Expr
  | .const c => mkApp (mkConst ``ILinExpr.const) (mkIntLit c)
  | .var i => mkApp (mkConst ``ILinExpr.var) (mkNatLit i)
  | .add a b => mkApp2 (mkConst ``ILinExpr.add) (mkILinExprSyntax a) (mkILinExprSyntax b)
  | .sub a b => mkApp2 (mkConst ``ILinExpr.sub) (mkILinExprSyntax a) (mkILinExprSyntax b)
  | .neg a => mkApp (mkConst ``ILinExpr.neg) (mkILinExprSyntax a)
  | .scaleNat k a => mkApp2 (mkConst ``ILinExpr.scaleNat) (mkNatLit k) (mkILinExprSyntax a)
  | .scaleInt k a => mkApp2 (mkConst ``ILinExpr.scaleInt) (mkIntLit k) (mkILinExprSyntax a)

private def mkEnvExpr (atoms : Array Expr) : Expr :=
  let body := Id.run do
    let mut acc : Expr := mkIntLit 0
    for revIdx in [:atoms.size] do
      let idx := atoms.size - 1 - revIdx
      let cond := mkApp2 (mkConst ``Nat.beq) (mkBVar 0) (mkNatLit idx)
      acc := mkApp4 (mkConst ``cond [Level.one]) (mkConst ``Int) cond atoms[idx]! acc
    return acc
  mkLambda `i BinderInfo.default (mkConst ``Nat) body

/-- Reification result for an `Int` expression `x`: returns `(linExpr, eqProof)`
where `eqProof : x = linExpr.eval env` (built lazily once `env` is fixed). -/
private inductive ReifStep where
  | const (orig : Expr) (c : Int)
  | var (idx : Nat) (orig : Expr)
  | add (orig : Expr) (a b : ReifStep) (isNatLift : Bool) (natA natB : Expr)
  | sub (orig : Expr) (a b : ReifStep) (natSubLe? : Option (Expr × Expr × Expr))
  | neg (orig : Expr) (a : ReifStep)
  | scaleNat (orig : Expr) (k : Nat) (a : ReifStep) (commNat? : Option (Expr × Expr))
  | scaleInt (orig : Expr) (k : Int) (a : ReifStep) (commInt : Bool)
  deriving Inhabited

private def ReifStep.toILinExpr : ReifStep → ILinExpr
  | .const _ c => .const c
  | .var i _ => .var i
  | .add _ a b _ _ _ => .add a.toILinExpr b.toILinExpr
  | .sub _ a b _ => .sub a.toILinExpr b.toILinExpr
  | .neg _ a => .neg a.toILinExpr
  | .scaleNat _ k a _ => .scaleNat k a.toILinExpr
  | .scaleInt _ k a _ => .scaleInt k a.toILinExpr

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
  /-- Extra `0 ≤ e` facts discovered during reification (e.g. `Nat`
  nonnegativity, `BitVec.isLt`, saturating subtraction bounds). -/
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
      -- Saturating subtraction: treat `Int.ofNat (a - b)` as a nonnegative atom
      -- AND record `0 ≤ Int.ofNat (a - b) - (Int.ofNat a - Int.ofNat b)`.
      let orig := mkApp (mkConst ``Int.ofNat) e
      let pfNonneg := mkApp (mkConst ``int_nonneg_of_nat_zero_le) e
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
      let pfBound := mkApp2 (mkConst ``int_nonneg_of_nat_sub_ge) a b
      let upperStep := ReifStep.sub
        (mkApp (mkApp (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) a)) orig)
        ra (.var idx orig) none
      let pfUpper := mkApp3 (mkConst ``int_nonneg_of_nat_le) e a (mkApp2 (mkConst ``Nat.sub_le) a b)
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
  -- Atomic `Nat` expression (including `BitVec.toNat` and non-linear products)
  let orig := mkApp (mkConst ``Int.ofNat) e
  let pfNonneg := mkApp (mkConst ``int_nonneg_of_nat_zero_le) e
  let (idx, tbl) ← findOrInsertAtom st.tbl orig (some pfNonneg)
  let mut st := { st with tbl }
  -- If `e` is `BitVec.toNat x` with concrete width `w`, also add
  -- `x.toNat < 2^w`.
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
        let pfBv := mkApp2 (mkConst ``int_nonneg_of_bv_lt) wExpr xExpr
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

/-- Build a proof of `x = step.toILinExpr.eval env` using strictly `{propext}`
(in fact zero-axiom) congruence lemmas. -/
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
      let pLift := mkApp2 (mkConst ``Anneal.InitLemmas.int_ofNat_add) natA natB
      -- `int_ofNat_add : Int.ofNat natA + Int.ofNat natB = Int.ofNat (natA + natB)`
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
      -- `int_ofNat_sub_of_le : Int.ofNat natA - Int.ofNat natB = Int.ofNat (natA - natB)`
      let pLift := mkApp3 (mkConst ``Anneal.InitLemmas.int_ofNat_sub_of_le) natA natB hLe
      let pSym ← mkEqSymm pLift
      mkEqTrans pSym pSub
  | .neg _ a => do
    let pa ← buildReifEq envExpr a
    mkCongrArg (mkConst ``Int.neg) pa
  | .scaleNat _ k a commNat? => do
    let pa ← buildReifEq envExpr a
    let pMul ← mkCongrArg (mkApp (mkConst ``Int.mul) (mkIntLit (Int.ofNat k))) pa
    match commNat? with
    | none =>
      -- `Int.ofNat (k * x)` is definitionally `Int.ofNat k * Int.ofNat x`.
      return pMul
    | some (natA, natB) =>
      -- `Int.ofNat (natA * natB) = Int.ofNat (natB * natA)` via `Nat.mul_comm`.
      let pComm := mkApp2 (mkConst ``Nat.mul_comm) natA natB
      let pLift ← mkCongrArg (mkConst ``Int.ofNat) pComm
      mkEqTrans pLift pMul
  | .scaleInt _ k a commInt => do
    let pa ← buildReifEq envExpr a
    let pMul ← mkCongrArg (mkApp (mkConst ``Int.mul) (mkIntLit k)) pa
    if commInt then
      -- `x * k = k * x` via `Int.mul_comm`.
      let xTy ← inferType pa
      let xOrig := xTy.getArg! 1
      let pComm := mkApp2 (mkConst ``Int.mul_comm) xOrig (mkIntLit k)
      mkEqTrans pComm pMul
    else
      return pMul

/-- Sparse linear row for the untrusted Fourier-Motzkin Farkas oracle:
represents `0 ≤ const + Σ_j coeffs[j] * x_j` derived as
`Σ_i weights[i] * row_i`. -/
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

/-- Pure-Lean Fourier-Motzkin Farkas oracle: given `nVars` and `rows` (each
`0 ≤ const + Σ c_j x_j`), returns a nonnegative integer weight vector `w` such
that `Σ w_i * row_i` cancels all variables and has strictly negative constant,
or `none` if none is found within the row budget. -/
private def findFarkasWeights (nVars : Nat) (initialRows : Array (Int × Array Int))
    (maxRows : Nat := 128) : Option (Array Nat) := Id.run do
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
    for p in posRows do
      let cp := p.coeffs[v]!.natAbs
      for n in negRows do
        if nextRows.size ≥ maxRows then break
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
        -- Simple deduplication
        if !nextRows.any (fun r => r.const == comb.const && r.coeffs == comb.coeffs) then
          nextRows := nextRows.push comb
    rows := nextRows
  for r in rows do
    if r.coeffs.all (· == 0) && r.const < 0 then
      return some r.weights
  return none

private def exprToDense (nVars : Nat) (e : ILinExpr) : Int × Array Int :=
  let rec go (scale : Int) : ILinExpr → Int × Array Int → Int × Array Int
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
      let pf := mkApp3 (mkConst ``int_nonneg_of_nat_le) a b hExpr
      let diff := mkApp2 (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) b) (mkApp (mkConst ``Int.ofNat) a)
      addIntNonneg diff pf st hl
    else if ← isDefEq α (mkConst ``Int) then
      if (← evalGroundInt? a) == some 0 then
        addIntNonneg b hExpr st hl
      else
        let pf := mkApp3 (mkConst ``int_nonneg_of_le_basic) a b hExpr
        let diff := mkApp2 (mkConst ``Int.sub) b a
        addIntNonneg diff pf st hl
    else
      return (st, hl)

  let addLt (α a b hExpr : Expr) (st : ReifState)
      (hl : Array (ReifStep × Expr)) : MetaM (ReifState × Array (ReifStep × Expr)) := do
    if ← isDefEq α (mkConst ``Nat) then
      let pf := mkApp3 (mkConst ``int_nonneg_of_nat_lt) a b hExpr
      let diff := mkApp2 (mkConst ``Int.sub)
        (mkApp2 (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) b) (mkApp (mkConst ``Int.ofNat) a))
        (mkIntLit 1)
      addIntNonneg diff pf st hl
    else if ← isDefEq α (mkConst ``Int) then
      let pf := mkApp3 (mkConst ``int_nonneg_of_lt_basic) a b hExpr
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
        let pf1 := mkApp3 (mkConst ``int_nonneg_of_nat_eq_le) a b decl.toExpr
        let diff1 := mkApp2 (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) b) (mkApp (mkConst ``Int.ofNat) a)
        (st, hypList) ← addIntNonneg diff1 pf1 st hypList
        let pf2 := mkApp3 (mkConst ``int_nonneg_of_nat_eq_ge) a b decl.toExpr
        let diff2 := mkApp2 (mkConst ``Int.sub) (mkApp (mkConst ``Int.ofNat) a) (mkApp (mkConst ``Int.ofNat) b)
        (st, hypList) ← addIntNonneg diff2 pf2 st hypList
      else if ← isDefEq α (mkConst ``Int) then
        let pf1 := mkApp3 (mkConst ``Anneal.Auto.LinCert.int_nonneg_of_int_eq_le) a b decl.toExpr
        let diff1 := mkApp2 (mkConst ``Int.sub) b a
        (st, hypList) ← addIntNonneg diff1 pf1 st hypList
        let pf2 := mkApp3 (mkConst ``Anneal.Auto.LinCert.int_nonneg_of_int_eq_ge) a b decl.toExpr
        let diff2 := mkApp2 (mkConst ``Int.sub) a b
        (st, hypList) ← addIntNonneg diff2 pf2 st hypList

  -- Append atom nonnegativity proofs (`0 ≤ Int.ofNat v`) and extra bounds.
  for (idx, pf) in st.tbl.nonnegProofs do
    hypList := hypList.push (.var idx st.tbl.atoms[idx]!, pf)
  for extra in st.extraHyps do
    hypList := hypList.push extra

  let nVars := st.tbl.atoms.size
  let denseRows := hypList.map fun (r, _) => exprToDense nVars r.toILinExpr
  let some weights := findFarkasWeights nVars denseRows
    | throwError "lin_cert: no Farkas contradiction certificate found"

  let envExpr := mkEnvExpr st.tbl.atoms
  let mut selected : Array (Nat × ReifStep × Expr) := #[]
  for i in [:weights.size] do
    let w := weights[i]!
    if w > 0 then
      let (r, pf) := hypList[i]!
      selected := selected.push (w, r, pf)

  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``ILinExpr)
  let mut psExpr : Expr := mkApp (mkConst ``List.nil [Level.zero]) pairTy
  let mut allExpr : Expr := mkApp (mkConst ``AllGeZero.nil) envExpr
  for revIdx in [:selected.size] do
    let idx := selected.size - 1 - revIdx
    let (w, r, pf) := selected[idx]!
    let linExpr := r.toILinExpr
    let linExprStx := mkILinExprSyntax linExpr
    let eqPf ← buildReifEq envExpr r
    let eqTy ← inferType eqPf
    let xOrig := eqTy.getArg! 1
    let gePf := mkApp5 (mkConst ``nonneg_eval_of_eq) envExpr linExprStx xOrig pf eqPf
    let wExpr := mkNatLit w
    let pairExpr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      (mkConst ``Nat) (mkConst ``ILinExpr) wExpr linExprStx
    allExpr := mkApp6 (mkConst ``AllGeZero.cons) envExpr wExpr linExprStx psExpr gePf allExpr
    psExpr := mkApp3 (mkConst ``List.cons [Level.zero]) pairTy pairExpr psExpr

  let certCheck := mkConst ``farkasCheck
  let boolTrue := mkConst ``Bool.true
  let rflPf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) boolTrue
  let sealPf := mkApp4 (mkConst ``Anneal.Framework.StepWp.BoolCertCut.seal)
    (mkApp (mkConst ``List [Level.zero]) pairTy) certCheck psExpr rflPf
  let finalPf := mkApp4 (mkConst ``farkas_contradiction) envExpr psExpr allExpr sealPf
  let mvar ← getMainGoal
  Meta.check finalPf
  let pfTy ← inferType finalPf
  let goalTy ← mvar.getType
  if !(← isDefEq pfTy goalTy) then
    throwError "lin_cert: constructed Farkas proof type mismatch"
  mvar.assign finalPf
  replaceMainGoal []

/-- Discharge linear arithmetic goals (`≤`, `<`, `≥`, `>`, `=`, `↔`, `¬`,
`False`) using reflective `Anneal.Auto.LinCert` Farkas certificates under
`{propext}` only, focused strictly on the main goal. -/
private partial def runLinCertFocused : TacticM Unit := withMainContext do
  let mvar ← getMainGoal
  let tgt := (← instantiateMVars (← mvar.getType)).consumeMData
  if tgt.isAppOfArity ``Iff 2 then
    evalTactic (← `(tactic| constructor <;> intro _h))
    let goals ← getGoals
    for g in goals do
      setGoals [g]
      runLinCertFocused
    setGoals []
    return
  if tgt.isAppOfArity ``And 2 then
    evalTactic (← `(tactic| constructor))
    let goals ← getGoals
    for g in goals do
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
        evalTactic (← `(tactic| refine Anneal.Auto.LinCert.int_not_lt_of_farkas (fun _hNeg => ?_)))
        closeFalseWithLinCert; return
      if ← isDefEq α (mkConst ``Nat) then
        evalTactic (← `(tactic| refine Anneal.Auto.LinCert.nat_not_lt_of_farkas (fun _hNeg => ?_)))
        closeFalseWithLinCert; return
    if inner.isAppOfArity ``LE.le 4 || inner.isAppOfArity ``GE.ge 4 then
      let α := inner.getArg! 0
      if ← isDefEq α (mkConst ``Int) then
        evalTactic (← `(tactic| refine Anneal.Auto.LinCert.int_not_le_of_farkas (fun _hNeg => ?_)))
        closeFalseWithLinCert; return
      if ← isDefEq α (mkConst ``Nat) then
        evalTactic (← `(tactic| refine Anneal.Auto.LinCert.nat_not_le_of_farkas (fun _hNeg => ?_)))
        closeFalseWithLinCert; return
  if tgt.isAppOfArity ``LE.le 4 || tgt.isAppOfArity ``GE.ge 4 then
    let α := tgt.getArg! 0
    if ← isDefEq α (mkConst ``Nat) then
      evalTactic (← `(tactic| refine Anneal.Auto.LinCert.nat_le_of_not_lt_farkas (fun _hNeg => ?_)))
      closeFalseWithLinCert; return
    if ← isDefEq α (mkConst ``Int) then
      evalTactic (← `(tactic| refine Anneal.Auto.LinCert.int_le_of_not_lt_farkas (fun _hNeg => ?_)))
      closeFalseWithLinCert; return
  if tgt.isAppOfArity ``LT.lt 4 || tgt.isAppOfArity ``GT.gt 4 then
    let α := tgt.getArg! 0
    if ← isDefEq α (mkConst ``Nat) then
      evalTactic (← `(tactic| refine Anneal.Auto.LinCert.nat_lt_of_not_le_farkas (fun _hNeg => ?_)))
      closeFalseWithLinCert; return
    if ← isDefEq α (mkConst ``Int) then
      evalTactic (← `(tactic| refine Anneal.Auto.LinCert.int_lt_of_not_le_farkas (fun _hNeg => ?_)))
      closeFalseWithLinCert; return
  if tgt.isAppOfArity ``Eq 3 then
    let α := tgt.getArg! 0
    if ← isDefEq α (mkConst ``Nat) then
      evalTactic (← `(tactic| refine Anneal.Auto.LinCert.nat_eq_of_farkas (fun _hNeg => ?_) (fun _hNeg => ?_)))
      let goals ← getGoals
      for g in goals do
        setGoals [g]
        closeFalseWithLinCert
      setGoals []
      return
    if ← isDefEq α (mkConst ``Int) then
      evalTactic (← `(tactic| refine Anneal.Auto.LinCert.int_eq_of_farkas (fun _hNeg => ?_) (fun _hNeg => ?_)))
      let goals ← getGoals
      for g in goals do
        setGoals [g]
        closeFalseWithLinCert
      setGoals []
      return
  throwError "lin_cert: unsupported goal shape: {tgt}"

/-- Focus on the main goal and discharge it with `Anneal.Auto.LinCert` while
keeping sibling goals in the goal list. -/
def runLinCert : TacticM Unit := focus runLinCertFocused

elab "lin_cert" : tactic => runLinCert

/-! ## 4. `anneal_auto` Discharge Chain with Early Axiom-Ceiling Gating -/

/-- Check if a goal is a closed ground proposition safe for kernel-fast
`decide`. -/
private def isClosedGroundGoal : TacticM Bool := do
  let tgt ← instantiateMVars (← getMainTarget)
  return !tgt.hasFVar && !tgt.hasMVar

/-- Replace closed ground `Bool`-typed subterms in `e` with `Bool.true` or
`Bool.false` via kernel definitional equality (`rfl`), producing a zero-axiom
congruence proof `e = e'`. -/
private partial def reduceClosedBoolExpr (e : Expr) : MetaM (Expr × Option Expr) := do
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

private def reduceClosedBoolsInGoal : TacticM Unit := withMainContext do
  let mvar ← getMainGoal
  let tgt ← instantiateMVars (← mvar.getType)
  let (tgt', pf?) ← reduceClosedBoolExpr tgt
  match pf? with
  | none => return ()
  | some pf =>
    let mvar' ← mvar.replaceTargetEq tgt' pf
    replaceMainGoal [mvar']

/-- Run the ceiling-gated discharge chain focused on the current main goal,
keeping sibling goals in the goal list and gating `using` hints and any
post-tactic metavariable assignments against `ceiling`. -/
def runAnnealAuto (ceiling : AxiomCeiling) (usingTerms : Array Term := #[]) :
    TacticM Unit := focus do
  let origMvar ← getMainGoal
  let origTrackedMVars ← collectGoalContextMVars origMvar
  -- Elaborate each caller hint once (`anneal_auto using [h1, h2]`), synthesize
  -- any postponed metavariables, gate the exact elaborated term against
  -- `ceiling`, and introduce that exact term via `MVarId.note`.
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
      let badHint ← disallowedExprAxioms ceiling e
      let badHintTy ← disallowedExprAxioms ceiling ty
      let bad := badHint ++ badHintTy
      if !bad.isEmpty then
        throwError "anneal_auto failed under axiom ceiling {ceiling.label}\n  rejected by ceiling: {bad.toList} (using hint)"
      return (e, ty)
    let mvar ← getMainGoal
    let (_, mvar') ← mvar.note hName hintExpr hintTy
    replaceMainGoal [mvar']

  let checkOrigProof : TacticM StageResult :=
    checkGoalAndProofUnderCeiling ceiling origMvar origTrackedMVars

  let mut tried : Array String := #[]
  let mut rejected : Array String := #[]
  let mut budgetExhausted : Bool := false

  let runStage (label : String) (tac : TacticM Unit) (remainingStages : Nat)
      (rej : Array String) : TacticM (Bool × Array String) := do
    let s ← saveState
    match ← tryTacticUnderCeiling ceiling tac remainingStages with
    | .tacticFailed => return (false, rej)
    | .rejectedByCeiling bad =>
      return (false, rej.push s!"{label}: {bad.toList}")
    | .accepted =>
      match ← checkOrigProof with
      | .accepted => return (true, rej)
      | .tacticFailed =>
        restoreState s
        return (false, rej)
      | .rejectedByCeiling bad =>
        restoreState s
        return (false, rej.push s!"{label}: {bad.toList}")

  let mut stages : Array (String × TacticM Unit) := #[
    -- Stage 1 ({propext}): rfl / assumption
    ("rfl/assumption", evalTactic (← `(tactic| first | rfl | assumption)))
  ]
  -- Stage 2 ({propext}): closed ground decide (avoids Decidable towers).
  if ← isClosedGroundGoal then
    stages := stages.push ("decide", evalTactic (← `(tactic| decide)))
  -- Stage 3 ({propext}): `simp only [anneal_simp, *]`, ground Bool, `rfl`.
  stages := stages.push ("simp only [anneal_simp, *]", do
    evalTactic (← `(tactic| simp only [anneal_simp, *]))
    if !(← getGoals).isEmpty then
      reduceClosedBoolsInGoal
      evalTactic (← `(tactic| try simp only [anneal_simp, *]))
    if !(← getGoals).isEmpty then
      evalTactic (← `(tactic| first | rfl | assumption | decide)))
  -- Stage 4 ({propext}): `Anneal.Auto.LinCert` reflective Farkas checker.
  stages := stages.push ("lin_cert", runLinCert)
  -- Stage 5 ({propext, Quot.sound}): `omega` / `bv_omega` (gated early).
  if ceiling == .propextQuotSound || ceiling == .full then
    stages := stages.push ("omega", evalTactic (← `(tactic| omega)))
    stages := stages.push ("bv_omega", evalTactic (← `(tactic| bv_omega)))
  -- Stage 6 ({propext, Quot.sound, Classical.choice}): `grind` (gated early).
  if ceiling == .full then
    stages := stages.push ("grind", evalTactic (← `(tactic| grind)))

  for idx in [:stages.size] do
    let ctx ← readThe Core.Context
    if ctx.maxHeartbeats > 0 then
      let cur ← IO.getNumHeartbeats
      if cur - ctx.initHeartbeats >= ctx.maxHeartbeats then
        budgetExhausted := true
        break
    let (label, tac) := stages[idx]!
    let remainingStages := stages.size - idx
    tried := tried.push label
    let (ok, rej') ← runStage label tac remainingStages rejected
    rejected := rej'
    if ok then return

  let tgt ← instantiateMVars (← getMainTarget)
  let budgetNote := if budgetExhausted then "\n  stopped: declaration maxHeartbeats budget exhausted" else ""
  if !rejected.isEmpty then
    throwError "anneal_auto failed under axiom ceiling {ceiling.label}\n  tried: {tried.toList}\n  rejected by ceiling: {rejected.toList}{budgetNote}\n  remaining goal: {tgt}"
  throwError "anneal_auto failed under axiom ceiling {ceiling.label}\n  tried: {tried.toList}{budgetNote}\n  remaining goal: {tgt}"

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

/-! ## 5. Core `Lean.addDecl` Deferred Certificate Helper (Zero Elaborator Reduction) -/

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
        if isForbiddenConstant dep then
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

end AnnealAuto
