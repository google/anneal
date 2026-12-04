-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.MirWp
public import Anneal.MirWp.V2Memory
public import Anneal.MirWp.V2ReturnMem
public import Anneal.MirWp.V2StepShield
public import Anneal.LoopInvV2
public import Anneal.SccSharding.BinChunkTree
public import Anneal.MirSymExec.V2.BinTreeLocals
public import Anneal.MirSymExec.V2.MemLaws
public import Anneal.MirSymExec.V2.Values
public import Anneal.MirSymExec.V2.Exec
public import Anneal.MirSymExec.V2.SoundnessHelpers
public import Anneal.MirSymExec.V2.SoundnessStmt

public section

/-!
# Top-Level Soundness & Adequacy (`Anneal.MirSymExec.V2.Soundness`)

Pass-1 (`0` `._unsafe_rec`, `0` `_sparseCasesOn`, `0` `AST_REC`,
`{propext}`-only) soundness theorems lifting symbolic execution trees
(`symExecTreeV2` and `symExecFromCutStepV2`) into
`Anneal.LoopInvV2.wpUntilOkV2`, `RunsV2`,
`WellFormedV2`, `BehaviorV2`, and `SatisfiesPostV2`, covering:

1. Caller-scope `.return_` (`memInCallerScope`), `.goto`, boolean and integer
   `SwitchInt`, passing `.assert`, modular `.cutBlock`/`.cutCall`, `.coreCall`
   (`.intToLeBytes`, `.intFromLeBytes`, `.sliceLen`, `.ptrAdd`, `.memSizeOf`),
   and `.sysrootCall` (checked/wrapping `core::num` ops).
2. Entry `BinTree` concretization (`initSymFrameV2_concretize`), end-to-end
   adequacy (`symExecV2_exact_of_tree`), and universal identity-body
   discharge (`symExecV2_identity_verified`).
-/

namespace Anneal.MirSymExec.V2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.SccSharding

/-! ## 1. Single-Step Terminator & Immediate-Write Bridges -/

/-- Write a validated value into an unprojected immediate or partially moved
tuple local in Profile v2. -/
theorem writePlaceV2_immOrPartial_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {val : Val} {old : LocalSlot}
    (hCheck : checkValV2 val ty = true)
    (hSlot : Trusted.MirSemantics.getElem? locals lid = some old)
    (hKind : (∃ optV, old = .immediate optV) ∨ (∃ fs, old = .partialTuple fs))
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate (some val)) =
      some locals') :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val =
      .ok (locals', mem) := by
  unfold writePlaceV2
  rw [resolvePlaceDestV2_local_ok]
  exact writePlaceDestV2_immOrPartial_ok hCheck hSlot hKind hSet

/-- Single-step Profile v2 `.return_` from any memory state satisfying
`memInCallerScope`, discharging `refsStayInCallerMem`, `hasEscapingRodataPtr`,
and `extractReturnMemoryV2` universally for any `MirTy`. -/
theorem evalStepV2_return_callerScope {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {retTy : MirTy} {retVal : Val}
    (hScope : memInCallerScope cm m)
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 =
      some (.immediate (some retVal)))
    (hValid : refsValidInMem m retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans m retTy retVal) = true)
    (hTracked : refsTrackedByValidV2 retTy = true := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .done (.returned ⟨retVal, extractCallerMemory cm m⟩) := by
  have hStay := refsStayInCallerMem_of_callerScope_refsValid cm m hScope retTy
    retVal hTracked hValid
  have hNoRo := hasEscapingRodataPtr_of_callerScope hScope retTy retVal
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  exact evalTerminatorV2_return_ok_of_retMem hTerm hCleanup hRetTy hRetSlot
    hNoRo hStay hValid hDisj (extractReturnMemoryV2_of_callerScope l hScope)

/-- Single-step Profile v2 `.return_` from `entryMemoryWithCaller cm`, returning
`cm` directly when `validCallerMemory cm = true`. -/
theorem evalStepV2_return_entry_any {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {b i : Nat} {l : List LocalSlot}
    {cm : CallerMemory} {retTy : MirTy} {retVal : Val}
    (hCM : validCallerMemory cm = true)
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 =
      some (.immediate (some retVal)))
    (hValid : refsValidInMem (entryMemoryWithCaller cm) retTy retVal = true)
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) retTy retVal) = true)
    (hTracked : refsTrackedByValidV2 retTy = true := by rfl) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm (entryMemoryWithCaller cm)) =
      .done (.returned ⟨retVal, cm⟩) := by
  rw [evalStepV2_return_callerScope (memInCallerScope_entry cm) hBody hBB hStmt
      hEnd hTerm hCleanup hRetTy hRetSlot hValid hDisj hTracked,
    extractCallerMemory_entry cm hCM]

/-- One boolean `.switchInt` step for a single-frame state. -/
theorem evalStepV2_switchInt_bool {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {discr : Operand}
    {targets : SwitchTargets} {bv : Bool} {target : BasicBlockId}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hOp : evalPrimitiveOperandV2 body.locals l m discr = .ok (.bool bv, l1, m))
    (hTgt : evalBoolSwitchBranches bv targets.otherwise targets.branches =
      .ok target) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l1) cm m) := by
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hOp]
  dsimp only
  rw [hTgt]
  rfl

/-- One scalar integer `.switchInt` step for a single-frame state. -/
theorem evalStepV2_switchInt_scalar {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {discr : Operand}
    {targets : SwitchTargets} {sv : ScalarVal} {target : BasicBlockId}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .switchInt discr targets)
    (hOp : evalPrimitiveOperandV2 body.locals l m discr =
      .ok (.scalar sv, l1, m))
    (hTgt : evalSwitchBranches sv.width sv.bits targets.otherwise
      targets.branches = .ok target) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l1) cm m) := by
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hOp]
  dsimp only
  rw [hTgt]
  rfl

/-- One passing `.assert` step for a single-frame state. -/
theorem evalStepV2_assert_bool_ok {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {cond : Operand} {expected : Bool}
    {msg : AssertKind} {target : BasicBlockId} {unwind : UnwindAction}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .assert cond expected msg target unwind)
    (hOp : evalPrimitiveOperandV2 body.locals l m cond =
      .ok (.bool expected, l1, m)) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l1) cm m) := by
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hOp]
  dsimp only
  rw [beq_self_eq_true]
  rfl

/-- Supported `CoreCallOp` predicate for `Anneal.MirSymExec.V2` (`0`
`_sparseCasesOn`). -/
@[expose] def isSymSupportedCoreCallV2 : CoreCallOp → Bool
  | .sliceLen => true
  | .sliceGetUncheckedRangeTo => false
  | .sliceGetUncheckedRangeFrom => false
  | .sliceGetUncheckedRange => false
  | .sliceGetUncheckedIndex => false
  | .sliceIndexRange _ _ => false
  | .sliceIndexRangeFrom _ _ => false
  | .sliceIsEmpty _ => false
  | .sliceSplitAt _ _ => false
  | .numIsMultipleOf _ _ => false
  | .numNextMultipleOf _ _ => false
  | .numDivCeil _ _ => false
  | .numCheckedAdd _ _ => false
  | .numCheckedMul _ _ => false
  | .numCheckedSub _ _ => false
  | .numCheckedShl _ _ => false
  | .numSaturatingAdd _ _ => false
  | .numWrappingShl _ _ => false
  | .numWrappingShr _ _ => false
  | .numLeadingZeros _ _ => false
  | .numCountOnes _ _ => false
  | .numTrailingZeros _ _ => false
  | .numNextPowerOfTwo _ _ => false
  | .numIsPowerOfTwo _ => false
  | .numOverflowingAdd _ _ => false
  | .numOverflowingSub _ _ => false
  | .numOverflowingMul _ _ => false
  | .nonZeroGet _ _ => false
  | .nonZeroNew _ _ => false
  | .nonZeroNewUnchecked _ _ => false
  | .cmpMin _ _ => false
  | .cmpMax _ _ => false
  | .memReplace _ => false
  | .memSizeOf _ => true
  | .memZeroed _ => false
  | .memSizeOfVal _ => false
  | .strAsBytes => false
  | .ptrCast _ => false
  | .optionIsSome _ => false
  | .optionIsNone _ => false
  | .optionTake _ => false
  | .optionUnwrap _ => false
  | .tryBranchResult _ _ => false
  | .tryBranchOption _ => false
  | .fromResidualResult _ _ => false
  | .fromResidualOption _ => false
  | .defaultVal _ => false
  | .refIntPartialEq _ _ _ => false
  | .unitPartialEq _ => false
  | .scalarClone _ => false
  | .ptrAdd _ _ => true
  | .ptrIsNull _ _ => false
  | .ptrIsAligned _ _ => false
  | .ptrReadUnaligned _ _ => false
  | .ptrWriteUnaligned _ => false
  | .ptrCopyNonoverlapping _ _ => false
  | .ptrCopyFromNonoverlapping _ => false
  | .usizeUncheckedSub => false
  | .intToLeBytes _ _ => true
  | .intFromLeBytes _ _ => true
  | .intToBeBytes _ _ => true
  | .intFromBeBytes _ _ => true
  | .intToNeBytes _ _ => true
  | .intFromNeBytes _ _ => true
  | .arrayEq _ _ => false
  | .panicAbort => false
  | .vecNew _ => false
  | .vecWithCapacity _ => false
  | .vecLen => false
  | .vecPush => false
  | .vecResize => false
  | .vecExtendFromSlice => false
  | .vecIndex => false
  | .vecIndexMut => false
  | .vecDeref => false
  | .vecDerefMut => false
  | .vecReserve => false
  | .boxFromVec => false
  | .boxDeref => false
  | .boxDerefMut => false
  | .boxClone => false
  | .boxNew _ => false
  | .partialEqNe _ => false

private theorem execCoreCallOpWithMemOutcome_of_pure {m : MemoryState}
    {op : CoreCallOp} {typedArgs : List (MirTy × Val)} {dstTy : MirTy}
    {resVal : Val}
    (hOpKind : isSymSupportedCoreCallV2 op = true)
    (hExec : execCoreCallOp m op typedArgs dstTy = .ok resVal) :
    execCoreCallOpWithMemOutcome m op typedArgs dstTy = .ok resVal m := by
  cases op with
  | intToLeBytes _ _ | intFromLeBytes _ _
  | intToBeBytes _ _ | intFromBeBytes _ _
  | intToNeBytes _ _ | intFromNeBytes _ _
  | sliceLen | ptrAdd _ _ | memSizeOf _ =>
    dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
      execAllocCoreCallInfallible, execCoreCallWithMemOutcome]
    rw [hExec]
  | sliceGetUncheckedRangeTo | sliceGetUncheckedRangeFrom
  | sliceGetUncheckedRange | sliceGetUncheckedIndex | sliceIndexRange _ _
  | sliceIndexRangeFrom _ _ | sliceIsEmpty _ | sliceSplitAt _ _
  | numIsMultipleOf _ _ | numNextMultipleOf _ _ | numDivCeil _ _
  | numCheckedAdd _ _ | numCheckedMul _ _ | numCheckedSub _ _
  | numCheckedShl _ _ | numSaturatingAdd _ _ | numWrappingShl _ _
  | numWrappingShr _ _ | numLeadingZeros _ _ | numCountOnes _ _
  | numTrailingZeros _ _ | numNextPowerOfTwo _ _ | numOverflowingAdd _ _
  | numOverflowingSub _ _ | numOverflowingMul _ _ | cmpMin _ _ | cmpMax _ _
  | memReplace _ | memZeroed _ | memSizeOfVal _ | strAsBytes | ptrCast _
  | optionIsSome _ | optionIsNone _ | optionTake _ | optionUnwrap _
  | ptrIsNull _ _ | ptrIsAligned _ _ | ptrReadUnaligned _ _
  | ptrWriteUnaligned _ | ptrCopyNonoverlapping _ _
  | ptrCopyFromNonoverlapping _
  | tryBranchResult _ _ | tryBranchOption _ | fromResidualResult _ _
  | fromResidualOption _ | defaultVal _ | refIntPartialEq _ _ _
  | unitPartialEq _ | scalarClone _ | usizeUncheckedSub | arrayEq _ _
  | panicAbort | vecNew _ | vecWithCapacity _ | vecLen | vecPush
  | vecResize | vecExtendFromSlice | vecIndex | vecIndexMut | vecDeref
  | vecDerefMut | vecReserve | boxFromVec | boxDeref | boxDerefMut
  | boxClone | boxNew _ | partialEqNe _
  | numIsPowerOfTwo _ | nonZeroGet _ _ | nonZeroNew _ _
  | nonZeroNewUnchecked _ _ => cases hOpKind

private theorem coreCallOperandsAdmittedV2_of_symSupported
    {locals : List LocalSlot} {op : CoreCallOp} {args : List Operand}
    {dst : Place} (hOpKind : isSymSupportedCoreCallV2 op = true) :
    coreCallOperandsAdmittedV2 locals op args dst = true := by
  cases op with
  | intToLeBytes _ _ | intFromLeBytes _ _
  | intToBeBytes _ _ | intFromBeBytes _ _
  | intToNeBytes _ _ | intFromNeBytes _ _
  | sliceLen | ptrAdd _ _ | memSizeOf _ => rfl
  | sliceGetUncheckedRangeTo | sliceGetUncheckedRangeFrom
  | sliceGetUncheckedRange | sliceGetUncheckedIndex | sliceIndexRange _ _
  | sliceIndexRangeFrom _ _ | sliceIsEmpty _ | sliceSplitAt _ _
  | numIsMultipleOf _ _ | numNextMultipleOf _ _ | numDivCeil _ _
  | numCheckedAdd _ _ | numCheckedMul _ _ | numCheckedSub _ _
  | numCheckedShl _ _ | numSaturatingAdd _ _ | numWrappingShl _ _
  | numWrappingShr _ _ | numLeadingZeros _ _ | numCountOnes _ _
  | numTrailingZeros _ _ | numNextPowerOfTwo _ _ | numOverflowingAdd _ _
  | numOverflowingSub _ _ | numOverflowingMul _ _ | cmpMin _ _ | cmpMax _ _
  | memReplace _ | memZeroed _ | memSizeOfVal _ | strAsBytes | ptrCast _
  | optionIsSome _ | optionIsNone _ | optionTake _ | optionUnwrap _
  | ptrIsNull _ _ | ptrIsAligned _ _ | ptrReadUnaligned _ _
  | ptrWriteUnaligned _ | ptrCopyNonoverlapping _ _
  | ptrCopyFromNonoverlapping _
  | tryBranchResult _ _ | tryBranchOption _ | fromResidualResult _ _
  | fromResidualOption _ | defaultVal _ | refIntPartialEq _ _ _
  | unitPartialEq _ | scalarClone _ | usizeUncheckedSub | arrayEq _ _
  | panicAbort | vecNew _ | vecWithCapacity _ | vecLen | vecPush
  | vecResize | vecExtendFromSlice | vecIndex | vecIndexMut | vecDeref
  | vecDerefMut | vecReserve | boxFromVec | boxDeref | boxDerefMut
  | boxClone | boxNew _ | partialEqNe _
  | numIsPowerOfTwo _ | nonZeroGet _ _ | nonZeroNew _ _
  | nonZeroNewUnchecked _ _ => cases hOpKind

/-- One `.coreCall` step for `.int{To,From}{Le,Be,Ne}Bytes`, `.sliceLen`,
`.ptrAdd`, or `.memSizeOf` on a single-frame state. -/
private theorem evalStepV2_coreCall_pure_ok {p : Program} {body : Body} {bb : BasicBlock}
    {defId : DefId} {b i : Nat} {l l1 l2 : List LocalSlot}
    {cm : CallerMemory} {m : MemoryState} {op : CoreCallOp}
    {args : List Operand} {dstLid : LocalId} {target : BasicBlockId}
    {unwind : UnwindAction} {dstTy : MirTy} {typedArgs : List (MirTy × Val)}
    {oldSlot : LocalSlot} {resVal : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .coreCall op args ⟨dstLid, []⟩ (some target) unwind)
    (hOpKind : isSymSupportedCoreCallV2 op = true)
    (hDstTy : Trusted.MirSemantics.getElem? body.locals dstLid = some dstTy)
    (hArgs : evalArgOperandsV2 body.locals l m args = .ok (typedArgs, l1, m))
    (hDstSlot : Trusted.MirSemantics.getElem? l1 dstLid = some oldSlot)
    (hKind : (∃ optV, oldSlot = .immediate optV) ∨
      (∃ fs, oldSlot = .partialTuple fs))
    (hExec : execCoreCallOp m op typedArgs dstTy = .ok resVal)
    (hCheck : checkValV2 resVal dstTy = true)
    (hSet : Trusted.MirSemantics.setElem? l1 dstLid (.immediate (some resVal)) =
      some l2) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l2) cm m) := by
  have hAdm : coreCallOperandsAdmittedV2 l op args ⟨dstLid, []⟩ = true :=
    coreCallOperandsAdmittedV2_of_symSupported hOpKind
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [ite_bool_false (by rw [hAdm]; rfl)]
  rw [hDstTy]
  dsimp only
  rw [hArgs]
  dsimp only
  rw [hDstSlot]
  have hOut := execCoreCallOpWithMemOutcome_of_pure hOpKind hExec
  have hWrite := writePlaceV2_immOrPartial_ok (bodyLocals := body.locals)
    (mem := m) hCheck hDstSlot hKind hSet
  cases hKind with
  | inl hI =>
    let ⟨_, hEq⟩ := hI; subst hEq
    rw [hOut]; dsimp only; rw [hWrite]; rfl
  | inr hP =>
    let ⟨_, hEq⟩ := hP; subst hEq
    rw [hOut]; dsimp only; rw [hWrite]; rfl

/-- One returning `.sysrootCall` step on a single-frame state. -/
theorem evalStepV2_sysrootCall_ok {p : Program} {body : Body}
    {bb : BasicBlock} {defId : DefId} {b i : Nat}
    {l l1 l2 : List LocalSlot} {cm : CallerMemory} {m : MemoryState}
    {op : SysrootNumOp} {args : List Operand} {dstLid : LocalId}
    {target : BasicBlockId} {unwind : UnwindAction} {t1 t2 : MirTy}
    {v1 v2 : Val} {oldSlot : LocalSlot} {resVal : Val}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator =
      .sysrootCall op args ⟨dstLid, []⟩ (some target) unwind)
    (hAdm : callTargetAdmitted body bb (sysrootNumBody op) args ⟨dstLid, []⟩
      (some target) unwind = true)
    (hArgs : evalArgOperandsV2 body.locals l m args =
      .ok ([(t1, v1), (t2, v2)], l1, m))
    (hBin : evalBinOp (sysrootNumBinOp op.kind) v1 v2 = .ok resVal)
    (hCheck : checkValV2 resVal (.int op.width op.signed) = true)
    (hDstSlot : Trusted.MirSemantics.getElem? l1 dstLid = some oldSlot)
    (hKind : (∃ optV, oldSlot = .immediate optV) ∨
      (∃ fs, oldSlot = .partialTuple fs))
    (hSet : Trusted.MirSemantics.setElem? l1 dstLid (.immediate (some resVal)) =
      some l2) :
    evalStepV2 p (stateV2 (frameV2 defId b i l) cm m) =
      .step (stateV2 (frameV2 defId target 0 l2) cm m) := by
  rw [evalStepV2_term hBody hBB hStmt hEnd (by rw [hTerm]; rfl)]
  unfold evalTerminatorV2
  rw [hTerm]
  dsimp only
  rw [hAdm, Bool.not_true, ite_bool_false rfl]
  rw [hArgs]
  dsimp only
  rw [hBin]
  dsimp only
  rw [writePlaceV2_immOrPartial_ok (bodyLocals := body.locals) (mem := m)
    hCheck hDstSlot hKind hSet]
  rfl

/-! ## 2. `symEvalCoreCallV2` & Integer Switch-Branch Soundness -/

private theorem symEvalIntToBytesArg?_sound (args : List Val)
    (base : MemoryState) {endian : TargetEndian} {w : IntWidth} {s : Bool}
    {typedArgs : List (MirTy × SymValV2)} {dstTy : MirTy} {argSv : SymValV2}
    {resVal : Val}
    (hArg : symEvalIntToBytesArg? w s typedArgs dstTy = some argSv)
    (hEv : (match argSv.evalFrom args base with
      | some v => valIntToBytes? endian w s v
      | none => none) = some resVal) :
    ∃ vs, evalSymValsV2From args base (typedArgs.map Prod.snd) = some vs ∧
      ∀ typedVals,
        argValues typedVals = vs →
        typedVals.map Prod.fst = typedArgs.map Prod.fst →
        execIntToBytes endian w s typedVals dstTy = .ok resVal := by
  dsimp only [symEvalIntToBytesArg?] at hArg
  cases typedArgs with
  | nil => cases hArg
  | cons p rest =>
    cases rest with
    | cons _ _ => cases hArg
    | nil =>
      let (argTy, sv0) := p
      cases argTy with
      | int argW argS =>
        dsimp only [asIntTy?] at hArg
        cases hCond : (IntWidth.beq w argW && (s == argS) &&
            symMirTyEq dstTy (.array (.int .i8 false) w.byteSize)) with
        | false => rw [hCond, ite_bool_false rfl] at hArg; cases hArg
        | true =>
          rw [hCond, ite_bool_true rfl] at hArg; cases hArg
          cases hEvA : argSv.evalFrom args base with
          | none => rw [hEvA] at hEv; cases hEv
          | some av =>
            rw [hEvA] at hEv
            cases av with
            | scalar sv =>
              dsimp only [valIntToBytes?] at hEv
              cases hSv : (IntWidth.beq sv.width w && (sv.signed == s) && sv.wf) with
              | false => rw [hSv, ite_bool_false rfl] at hEv; cases hEv
              | true =>
                rw [hSv, ite_bool_true rfl] at hEv; cases hEv
                have hWArg : IntWidth.beq w argW = true :=
                  symBoolAndLeft (symBoolAndLeft hCond)
                have hSArg : (s == argS) = true :=
                  symBoolAndRight (symBoolAndLeft hCond)
                have hDst : MirTy.beq dstTy (.array (.int .i8 false) w.byteSize) = true :=
                  symMirTyEq_mirTyBeq (symBoolAndRight hCond)
                have hSvW : IntWidth.beq sv.width w = true :=
                  symBoolAndLeft (symBoolAndLeft hSv)
                have hSvS : (sv.signed == s) = true :=
                  symBoolAndRight (symBoolAndLeft hSv)
                have hSvWf : sv.wf = true := symBoolAndRight hSv
                refine ⟨[.scalar sv], ?_, ?_⟩
                · change (match argSv.evalFrom args base with
                    | none => none
                    | some vh => some [vh]) = some [.scalar sv]
                  rw [hEvA]
                · intro typedVals hArgVs hTys
                  cases typedVals with
                  | nil => cases hArgVs
                  | cons tv restT =>
                    cases restT with
                    | cons _ _ => injection hArgVs with _ hRest; cases hRest
                    | nil =>
                      cases tv with
                      | mk t0 v0 =>
                        injection hArgVs with hV0 _
                        injection hTys with hT0 _
                        subst hV0; subst hT0
                        dsimp only [execIntToBytes]
                        have hGuard :
                            (!IntWidth.beq w argW || !IntWidth.beq sv.width w ||
                              (s != argS) || (sv.signed != s) ||
                              !MirTy.beq dstTy (.array (.int .i8 false) w.byteSize) ||
                              !sv.wf) = false := by
                          have hNe1 : (s != argS) = false := by
                            unfold bne; rw [hSArg]; rfl
                          have hNe2 : (sv.signed != s) = false := by
                            unfold bne; rw [hSvS]; rfl
                          rw [hWArg, hSvW, hNe1, hNe2, hDst, hSvWf]; rfl
                        rw [ite_bool_false hGuard]
            | bool _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
            | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
            | ordering _ | unit | enumVal _ _ | tuple _ | array _
            | adtVal _ _ | bytes _ => cases hEv
      | bool | unit | never | char | ordering | enum _ | tuple _ | ref _ _
      | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
      | recSelf _ | nonZero _ _ | adtEnum _ _ | unsupported => cases hArg

private theorem symEvalIntFromBytesArg?_sound (args : List Val)
    (base : MemoryState) {endian : TargetEndian} {w : IntWidth} {s : Bool}
    {typedArgs : List (MirTy × SymValV2)} {dstTy : MirTy} {argSv : SymValV2}
    {resVal : Val}
    (hArg : symEvalIntFromBytesArg? w s typedArgs dstTy = some argSv)
    (hEv : (match argSv.evalFrom args base with
      | some v => valIntFromBytes? endian w s v
      | none => none) = some resVal) :
    ∃ vs, evalSymValsV2From args base (typedArgs.map Prod.snd) = some vs ∧
      ∀ typedVals,
        argValues typedVals = vs →
        typedVals.map Prod.fst = typedArgs.map Prod.fst →
        execIntFromBytes endian w s typedVals dstTy = .ok resVal := by
  dsimp only [symEvalIntFromBytesArg?] at hArg
  cases typedArgs with
  | nil => cases hArg
  | cons p rest =>
    cases rest with
    | cons _ _ => cases hArg
    | nil =>
      let (argTy, sv0) := p
      cases argTy with
      | array elemTy len =>
        dsimp only [asArrayTy?] at hArg
        cases hCond : (symMirTyEq elemTy (.int .i8 false) &&
            Nat.beq len w.byteSize && symMirTyEq dstTy (.int w s)) with
        | false => rw [hCond, ite_bool_false rfl] at hArg; cases hArg
        | true =>
          rw [hCond, ite_bool_true rfl] at hArg; cases hArg
          cases hEvA : argSv.evalFrom args base with
          | none => rw [hEvA] at hEv; cases hEv
          | some av =>
            rw [hEvA] at hEv
            cases av with
            | array vs =>
              dsimp only [valIntFromBytes?] at hEv
              cases hVsLen : Nat.beq vs.length w.byteSize with
              | false => rw [hVsLen, ite_bool_false rfl] at hEv; cases hEv
              | true =>
                rw [hVsLen, ite_bool_true rfl] at hEv
                cases hBs : byteArrayVals? vs with
                | none => rw [hBs] at hEv; cases hEv
                | some bs =>
                  rw [hBs] at hEv; cases hEv
                  have hElemEq : elemTy = .int .i8 false :=
                    symMirTyEq_sound (symBoolAndLeft (symBoolAndLeft hCond))
                  have hLenEq : Nat.beq len w.byteSize = true :=
                    symBoolAndRight (symBoolAndLeft hCond)
                  have hDst : MirTy.beq dstTy (.int w s) = true :=
                    symMirTyEq_mirTyBeq (symBoolAndRight hCond)
                  subst hElemEq
                  refine ⟨[.array vs], ?_, ?_⟩
                  · change (match argSv.evalFrom args base with
                      | none => none
                      | some vh => some [vh]) = some [.array vs]
                    rw [hEvA]
                  · intro typedVals hArgVs hTys
                    cases typedVals with
                    | nil => cases hArgVs
                    | cons tv restT =>
                      cases restT with
                      | cons _ _ => injection hArgVs with _ hRest; cases hRest
                      | nil =>
                        cases tv with
                        | mk t0 v0 =>
                          injection hArgVs with hV0 _
                          injection hTys with hT0 _
                          subst hV0; subst hT0
                          dsimp only [execIntFromBytes]
                          have hGuard :
                              (!Nat.beq len w.byteSize ||
                                !Nat.beq vs.length w.byteSize ||
                                !MirTy.beq dstTy (.int w s)) = false := by
                            rw [hLenEq, hVsLen, hDst]; rfl
                          rw [ite_bool_false hGuard, hBs]
            | bool _ | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _
            | boxPtr _ _ | rangeTo _ | rangeFrom _ | range _ _
            | optionVal _ | char _ | ordering _ | unit | enumVal _ _
            | tuple _ | adtVal _ _ | bytes _ => cases hEv
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | str | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
      | recSelf _ | nonZero _ _ | adtEnum _ _ | unsupported => cases hArg

theorem symEvalCoreCallV2_sound {args : List Val} {base : MemoryState}
    {m : SymMemV2} {memState : MemoryState} {op : CoreCallOp}
    {typedArgs : List (MirTy × SymValV2)} {dstTy : MirTy}
    {resSv : SymValV2} {callObs : List SymObligationV2} {resVal : Val}
    (hMem : m.evalFrom args base = some memState)
    (hCore : symEvalCoreCallV2 m op typedArgs dstTy = some (resSv, callObs))
    (hObs : symObligationsHoldV2From args base callObs)
    (hEv : resSv.evalFrom args base = some resVal) :
    isSymSupportedCoreCallV2 op = true ∧
    ∃ vs, evalSymValsV2From args base (typedArgs.map Prod.snd) = some vs ∧
      ∀ typedVals,
        argValues typedVals = vs →
        typedVals.map Prod.fst = typedArgs.map Prod.fst →
        execCoreCallOp memState op typedVals dstTy = .ok resVal := by
  cases op with
  | intToLeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntToBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intToBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntToBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | intFromLeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntFromBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intFromBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntFromBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | intToBeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntToBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intToBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntToBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | intFromBeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntFromBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intFromBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntFromBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | intToNeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntToBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intToBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntToBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | intFromNeBytes w s =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases hA : symEvalIntFromBytesArg? w s typedArgs dstTy with
    | none => rw [hA] at hCore; cases hCore
    | some argSv =>
      rw [hA] at hCore; cases hCore
      rw [SymValV2.evalFrom_intFromBytes] at hEv
      let ⟨vs, hEvVs, hExec⟩ := symEvalIntFromBytesArg?_sound args base hA hEv
      exact ⟨rfl, vs, hEvVs, hExec⟩
  | sliceLen =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases typedArgs with
    | nil => cases hCore
    | cons p rest =>
      cases rest with
      | cons _ _ => cases hCore
      | nil =>
        let (argTy, argSv) := p
        cases argTy with
        | ref reqMut pt =>
          cases pt with
          | slice elem =>
            dsimp only [asRefTy?, asSliceTy?] at hCore
            cases hEq : symMirTyEq dstTy (.int .isize false) with
            | false => rw [hEq, ite_bool_false rfl] at hCore; cases hCore
            | true =>
              rw [hEq, ite_bool_true rfl] at hCore; cases hCore
              rw [SymValV2.evalFrom_sliceLen] at hEv
              cases hEvA : argSv.evalFrom args base with
              | none => rw [hEvA] at hEv; cases hEv
              | some av =>
                rw [hEvA] at hEv
                cases av with
                | slicePtr sp slen =>
                  cases hEv
                  let ⟨⟨ms0, v0, hM0, hEv0, hRefOk⟩, _⟩ := hObs
                  rw [hMem] at hM0; cases hM0
                  rw [hEvA] at hEv0; cases hEv0
                  have hDst : MirTy.beq dstTy (.int .isize false) = true :=
                    symMirTyEq_mirTyBeq hEq
                  refine ⟨rfl, [.slicePtr sp slen], ?_, ?_⟩
                  · change (match argSv.evalFrom args base with
                      | none => none
                      | some vh => some [vh]) = some [.slicePtr sp slen]
                    rw [hEvA]
                  · intro typedVals hArgVs hTys
                    cases typedVals with
                    | nil => cases hArgVs
                    | cons tv restT =>
                      cases restT with
                      | cons _ _ =>
                        injection hArgVs with _ hRest; cases hRest
                      | nil =>
                        cases tv with
                        | mk t0 v0 =>
                          injection hArgVs with hV0 _
                          injection hTys with hT0 _
                          subst hV0; subst hT0
                          dsimp only [execCoreCallOp]
                          rw [ite_bool_false (by rw [hDst]; rfl), hRefOk]
                | bool _ | scalar _ | ptr _ | vec _ _ _ | boxPtr _ _
                | rangeTo _ | rangeFrom _ | range _ _ | optionVal _ | char _
                | ordering _ | unit | enumVal _ _ | tuple _ | array _
                | adtVal _ _ | bytes _ => cases hEv
          | bool | int _ _ | unit | never | char | str | ordering | enum _
          | tuple _ | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _
          | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
          | recAdt _ _ | recSelf _ | nonZero _ _ | adtEnum _ _ | unsupported => cases hCore
        | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
        | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
        | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
        | recSelf _ | nonZero _ _ | adtEnum _ _ | unsupported => cases hCore
  | ptrAdd reqMut pointee =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases typedArgs with
    | nil => cases hCore
    | cons p1 rest1 =>
      cases rest1 with
      | nil => cases hCore
      | cons p2 rest2 =>
        cases rest2 with
        | cons _ _ => cases hCore
        | nil =>
          let (ptrTy, ptrSv) := p1
          let (cntTy, cntSv) := p2
          cases ptrTy with
          | rawPtr argMut argPt =>
            dsimp only [asRawPtrTy?] at hCore
            cases hCond : (Mutability.beq reqMut argMut &&
                symMirTyEq pointee argPt &&
                symMirTyEq dstTy (.rawPtr reqMut pointee) &&
                !isUnsizedTy pointee &&
                (layoutOfTyV2 pointee).isSome) with
            | false => rw [hCond, ite_bool_false rfl] at hCore; cases hCore
            | true =>
              rw [hCond, ite_bool_true rfl] at hCore
              cases cntTy with
              | int cw cs =>
                dsimp only [asIntTy?] at hCore
                cases cw with
                | isize =>
                  cases cs with
                  | true => cases hCore
                  | false =>
                    cases hCore
                    have hCond1 := symBoolAndLeft hCond
                    have hLaySome := symBoolAndRight hCond
                    have hCond2 := symBoolAndLeft hCond1
                    have hUns := bool_not_true_eq_false (symBoolAndRight hCond1)
                    have hCond3 := symBoolAndLeft hCond2
                    have hDst := symMirTyEq_mirTyBeq (symBoolAndRight hCond2)
                    have hMut := symBoolAndLeft hCond3
                    have hPt := symBoolAndRight hCond3
                    let ⟨⟨ms0, lay, pv, cSv, p', hM0, hLay, hEvP, hEvC, hAdd⟩, _⟩ :=
                      hObs
                    rw [hMem] at hM0; cases hM0
                    rw [SymValV2.evalFrom_ptrAdd, hMem, hEvP, hEvC] at hEv
                    dsimp only [valPtrAddMem?] at hEv
                    rw [hLay] at hEv; dsimp only at hEv; rw [hAdd] at hEv; cases hEv
                    refine ⟨rfl,
                      [.ptr pv, .scalar cSv], ?_, ?_⟩
                    · change (match ptrSv.evalFrom args base with
                        | none => none
                        | some vh1 =>
                          match (match cntSv.evalFrom args base with
                            | none => none
                            | some vh2 => some [vh2]) with
                          | none => none
                          | some vt => some (vh1 :: vt)) =
                        some [.ptr pv, .scalar cSv]
                      rw [hEvP, hEvC]
                    · intro typedVals hArgVs hTys
                      cases typedVals with
                      | nil => cases hArgVs
                      | cons tv1 r1 =>
                        cases r1 with
                        | nil =>
                          injection hArgVs with _ hR; cases hR
                        | cons tv2 r2 =>
                          cases r2 with
                          | cons _ _ =>
                            injection hArgVs with _ hR
                            injection hR with _ hR2; cases hR2
                          | nil =>
                            cases tv1 with
                            | mk t0 v0 =>
                              cases tv2 with
                              | mk t1 v1 =>
                                injection hArgVs with hV0 hR1
                                injection hR1 with hV1 _
                                injection hTys with hT0 hRT1
                                injection hRT1 with hT1 _
                                subst hV0; subst hV1; subst hT0; subst hT1
                                dsimp only [execCoreCallOp]
                                have hGuard :
                                    (!Mutability.beq reqMut argMut ||
                                      !MirTy.beq pointee argPt ||
                                      !MirTy.beq dstTy
                                        (.rawPtr reqMut pointee) ||
                                      isUnsizedTy pointee) = false := by
                                  rw [hMut, symMirTyEq_mirTyBeq hPt, hDst, hUns]
                                  rfl
                                rw [ite_bool_false hGuard, hLay]
                                dsimp only
                                rw [hAdd]
                | i8 | i16 | i32 | i64 | i128 => cases hCore
              | bool | unit | never | char | ordering | enum _ | tuple _
              | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _
              | box _ | rangeTo _ | rangeFrom _ | range _ | option _
              | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | adtEnum _ _
              | unsupported => cases hCore
          | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
          | ref _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
          | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
          | recSelf _ | nonZero _ _ | adtEnum _ _ | unsupported => cases hCore
  | memSizeOf ty =>
    dsimp only [symEvalCoreCallV2] at hCore
    cases typedArgs with
    | cons _ _ => cases hCore
    | nil =>
      cases hCond : (symMirTyEq dstTy (.int .isize false) && !isUnsizedTy ty &&
          isSupportedV2LocalTy ty) with
      | false => rw [hCond, ite_bool_false rfl] at hCore; cases hCore
      | true =>
        rw [hCond, ite_bool_true rfl] at hCore
        cases hLay : layoutOfTyV2 ty with
        | none => rw [hLay] at hCore; cases hCore
        | some lay =>
          rw [hLay] at hCore
          dsimp only at hCore
          cases hBl : Nat.blt lay.size isizeMaxBytes with
          | false => rw [hBl, ite_bool_false rfl] at hCore; cases hCore
          | true =>
            rw [hBl, ite_bool_true rfl] at hCore; cases hCore
            cases hEv
            have hC1 := symBoolAndLeft hCond
            have hSup := symBoolAndRight hCond
            have hDst := symMirTyEq_mirTyBeq (symBoolAndLeft hC1)
            have hUns := bool_not_true_eq_false (symBoolAndRight hC1)
            refine ⟨rfl, [], rfl, ?_⟩
            intro typedVals hArgVs _
            cases typedVals with
            | cons _ _ => cases hArgVs
            | nil =>
              dsimp only [execCoreCallOp]
              have hGuard :
                  (!MirTy.beq dstTy (.int .isize false) || isUnsizedTy ty ||
                    !isSupportedV2LocalTy ty) = false := by
                rw [hDst, hUns, hSup]; rfl
              rw [ite_bool_false hGuard, hLay]
              dsimp only
              rw [hBl]
              rfl
  | sliceGetUncheckedRangeTo | sliceGetUncheckedRangeFrom
  | sliceGetUncheckedRange | sliceGetUncheckedIndex | sliceIndexRange _ _
  | sliceIndexRangeFrom _ _ | sliceIsEmpty _ | sliceSplitAt _ _
  | numIsMultipleOf _ _ | numNextMultipleOf _ _ | numDivCeil _ _
  | numCheckedAdd _ _ | numCheckedMul _ _ | numCheckedSub _ _
  | numCheckedShl _ _ | numSaturatingAdd _ _ | numWrappingShl _ _
  | numWrappingShr _ _ | numLeadingZeros _ _ | numCountOnes _ _
  | numTrailingZeros _ _ | numNextPowerOfTwo _ _ | numOverflowingAdd _ _
  | numOverflowingSub _ _ | numOverflowingMul _ _ | cmpMin _ _ | cmpMax _ _
  | memReplace _ | memZeroed _ | memSizeOfVal _ | strAsBytes | ptrCast _
  | optionIsSome _ | optionIsNone _
  | optionTake _ | optionUnwrap _ | tryBranchResult _ _
  | tryBranchOption _ | fromResidualResult _ _ | fromResidualOption _
  | defaultVal _ | refIntPartialEq _ _ _
  | unitPartialEq _ | scalarClone _
  | ptrIsNull _ _ | ptrIsAligned _ _ | ptrReadUnaligned _ _
  | ptrWriteUnaligned _ | ptrCopyNonoverlapping _ _
  | ptrCopyFromNonoverlapping _ | usizeUncheckedSub | arrayEq _ _
  | panicAbort | vecNew _ | vecWithCapacity _ | vecLen | vecPush
  | vecResize | vecExtendFromSlice | vecIndex | vecIndexMut | vecDeref
  | vecDerefMut | vecReserve | boxFromVec | boxDeref | boxDerefMut
  | boxClone | boxNew _ | partialEqNe _
  | numIsPowerOfTwo _ | nonZeroGet _ _ | nonZeroNew _ _
  | nonZeroNewUnchecked _ _ => cases hCore

private theorem symExecSwitchBranchesV2_select {p : Program} {q : Query}
    {base : MemoryState}
    {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {execRec : SymFrameV2 → List SymObligationV2 → Except SymErrV2 SymTreeV2}
    {f : SymFrameV2} {slots1 : BinTree SymSlotV2} {otherwise : BasicBlockId}
    {w : IntWidth} {discrBits : BitVec 128} :
    ∀ {branches : List (BitVec 128 × BasicBlockId)}
      {bTree : SymSwitchBranchesV2},
      switchCaseBitsValid w branches = true →
      symExecSwitchBranchesV2 execRec f slots1 otherwise branches = .ok bTree →
      symSwitchBranchesHoldV2From p q base post onCutBlock onCutCall bTree w discrBits →
      ∃ tgt subTree,
        evalSwitchBranches w discrBits otherwise branches = .ok tgt ∧
        execRec ⟨f.defId, tgt, 0, slots1, f.mem⟩ [] = .ok subTree ∧
        SymTreeHoldsV2From p q base post onCutBlock onCutCall subTree
  | [], bTree, _, hExec, hHolds => by
    dsimp only [symExecSwitchBranchesV2] at hExec
    cases hO : execRec ⟨f.defId, otherwise, 0, slots1, f.mem⟩ [] with
    | error _ => rw [hO] at hExec; cases hExec
    | ok tOther =>
      rw [hO] at hExec; cases hExec
      exact ⟨otherwise, tOther, rfl, hO, hHolds⟩
  | (caseBits, tgt) :: rest, bTree, hCB, hExec, hHolds => by
    dsimp only [switchCaseBitsValid] at hCB
    have hCase := symBoolAndLeft hCB
    have hRestCB := symBoolAndRight hCB
    dsimp only [symExecSwitchBranchesV2] at hExec
    cases hT : execRec ⟨f.defId, tgt, 0, slots1, f.mem⟩ [] with
    | error _ => rw [hT] at hExec; cases hExec
    | ok tr =>
      rw [hT] at hExec
      cases hR : symExecSwitchBranchesV2 execRec f slots1 otherwise rest with
      | error _ => rw [hR] at hExec; cases hExec
      | ok trRest =>
        rw [hR] at hExec; cases hExec
        have hNotNeq : (truncateBits w caseBits != caseBits) = false := by
          unfold bne; rw [hCase]; rfl
        dsimp only [evalSwitchBranches]
        rw [ite_bool_false hNotNeq]
        change (if truncateBits w discrBits == truncateBits w caseBits then
            SymTreeHoldsV2From p q base post onCutBlock onCutCall tr
          else
            symSwitchBranchesHoldV2From p q base post onCutBlock onCutCall trRest w
              discrBits) at hHolds
        cases hHit : (truncateBits w discrBits == truncateBits w caseBits) with
        | true =>
          rw [ite_bool_true hHit] at hHolds
          exact ⟨tgt, tr, rfl, hT, hHolds⟩
        | false =>
          rw [ite_bool_false hHit] at hHolds
          rw [ite_bool_false rfl]
          exact symExecSwitchBranchesV2_select hRestCB hR hHolds

/-! ## 3. Core Recursive `wpUntilOkV2` & `RunsV2` Soundness -/

private theorem symExecTreeV2WithTrees_extractObs {p : Program} {body : Body}
    {q : Query} {base : MemoryState} {cuts : SymCutConfigV2} {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop} :
    ∀ {bypass : Bool} {fl : Nat} {fx : SymFrameV2}
      {ox : List SymObligationV2} {tx : SymTreeV2},
      symExecTreeV2WithTrees body (binTreeOfList body.locals)
          (binTreeOfList body.basicBlocks) cuts bypass fl fx ox = .ok tx →
      SymTreeHoldsV2From p q base post onCutBlock onCutCall tx →
      symObligationsHoldV2From q.args base ox
  | _, 0, _, _, _, h, _ => by cases h
  | bypass, fl' + 1, fx, ox, tx, hEx, hHo => by
    dsimp only [symExecTreeV2WithTrees] at hEx
    cases hC : (!bypass && isCutSiteV2 cuts fx.blockIdx fx.stmtIdx) with
    | true => rw [hC, ite_bool_true rfl] at hEx; cases hEx; exact hHo.1
    | false =>
      rw [hC, ite_bool_false rfl] at hEx
      cases hB0 : binTreeGet? (binTreeOfList body.basicBlocks) fx.blockIdx with
      | none => rw [hB0] at hEx; cases hEx
      | some bb0 =>
        rw [hB0] at hEx; dsimp only at hEx
        cases hS0 : symGetElem? bb0.statements fx.stmtIdx with
        | some st0 =>
          rw [hS0] at hEx; dsimp only at hEx
          cases hSt0 : symStepStmtWithTreesV2 (binTreeOfList body.locals) fx st0 with
          | error _ => rw [hSt0] at hEx; cases hEx
          | ok r0 =>
            rw [hSt0] at hEx; dsimp only at hEx
            exact (symObligationsHoldV2_appendObs.mp
              (symExecTreeV2WithTrees_extractObs hEx hHo)).1
        | none =>
          rw [hS0] at hEx; dsimp only at hEx
          cases hLen0 : Nat.beq fx.stmtIdx bb0.statements.length with
          | false => rw [hLen0, Bool.not_false, ite_bool_true rfl] at hEx; cases hEx
          | true =>
            rw [hLen0, Bool.not_true, ite_bool_false rfl] at hEx
            dsimp only [symStepTermWithTreesV2] at hEx
            cases hT0 : bb0.terminator with
            | goto tgt0 =>
              rw [hT0] at hEx; exact symExecTreeV2WithTrees_extractObs hEx hHo
            | return_ =>
              rw [hT0] at hEx; dsimp only at hEx
              cases hCl0 : bb0.cleanup with
              | true => rw [hCl0, ite_bool_true rfl] at hEx; cases hEx
              | false =>
                rw [hCl0, ite_bool_false rfl] at hEx
                cases hR0 : binTreeGet? (binTreeOfList body.locals) 0 with
                | none => rw [hR0] at hEx; cases hEx
                | some retTy0 =>
                  rw [hR0] at hEx; dsimp only at hEx
                  cases hTr0 : refsTrackedByValidV2 retTy0 with
                  | false =>
                    rw [hTr0, Bool.not_false, ite_bool_true rfl] at hEx
                    cases hEx
                  | true =>
                    rw [hTr0, Bool.not_true, ite_bool_false rfl] at hEx
                    cases hL0 : binTreeGet? fx.locals 0 with
                    | none => rw [hL0] at hEx; cases hEx
                    | some sl0 =>
                      rw [hL0] at hEx
                      cases sl0 with
                      | val _ => cases hEx; exact hHo.1
                      | dead | uninit _ | partialTuple _ => cases hEx
            | switchInt discr0 tgts0 =>
              rw [hT0] at hEx; dsimp only at hEx
              cases hOp0 : symEvalOperandWithTreesV2 (binTreeOfList body.locals)
                  fx.locals fx.mem discr0 with
              | none => rw [hOp0] at hEx; cases hEx
              | some ro =>
                let (ty0, discrSv0, s10, opObs0) := ro
                rw [hOp0] at hEx; dsimp only at hEx
                cases hBool0 : isBoolTy ty0 with
                | true =>
                  rw [hBool0, ite_bool_true rfl] at hEx
                  cases hBF : evalBoolSwitchBranches false tgts0.otherwise
                      tgts0.branches with
                  | error _ => rw [hBF] at hEx; cases hEx
                  | ok tF0 =>
                    rw [hBF] at hEx
                    cases hBT : evalBoolSwitchBranches true tgts0.otherwise
                        tgts0.branches with
                    | error _ => rw [hBT] at hEx; cases hEx
                    | ok tT0 =>
                      rw [hBT] at hEx; dsimp only at hEx
                      cases hEF : symExecTreeV2WithTrees body
                          (binTreeOfList body.locals)
                          (binTreeOfList body.basicBlocks) cuts false fl' _ [] with
                      | error _ => rw [hEF] at hEx; cases hEx
                      | ok trF =>
                        rw [hEF] at hEx
                        cases hET : symExecTreeV2WithTrees body
                            (binTreeOfList body.locals)
                            (binTreeOfList body.basicBlocks) cuts false fl' _ [] with
                        | error _ => rw [hET] at hEx; cases hEx
                        | ok trT =>
                          rw [hET] at hEx; cases hEx
                          exact (symObligationsHoldV2_appendObs.mp hHo.1).1
                | false =>
                  rw [hBool0, ite_bool_false rfl] at hEx
                  cases hInt0 : asIntTy? ty0 with
                  | none => rw [hInt0] at hEx; cases hEx
                  | some wi0 =>
                    rw [hInt0] at hEx; dsimp only at hEx
                    cases hValid0 : switchCaseBitsValid wi0.1 tgts0.branches with
                    | false =>
                      rw [hValid0, Bool.not_false, ite_bool_true rfl] at hEx
                      cases hEx
                    | true =>
                      rw [hValid0, Bool.not_true, ite_bool_false rfl] at hEx
                      cases hBr0 : symExecSwitchBranchesV2 _ fx s10
                          tgts0.otherwise tgts0.branches with
                      | error _ => rw [hBr0] at hEx; cases hEx
                      | ok brTree0 =>
                        rw [hBr0] at hEx; cases hEx
                        exact (symObligationsHoldV2_appendObs.mp hHo.1).1
            | assert cond0 exp0 _ tgt0 _ =>
              rw [hT0] at hEx; dsimp only at hEx
              cases hOp0 : symEvalOperandWithTreesV2 (binTreeOfList body.locals)
                  fx.locals fx.mem cond0 with
              | none => rw [hOp0] at hEx; cases hEx
              | some ro =>
                let (ty0, _, s10, _) := ro
                rw [hOp0] at hEx; dsimp only at hEx
                cases hBool0 : isBoolTy ty0 with
                | false => rw [hBool0, ite_bool_false rfl] at hEx; cases hEx
                | true =>
                  rw [hBool0, ite_bool_true rfl] at hEx
                  cases hEN : symExecTreeV2WithTrees body
                      (binTreeOfList body.locals)
                      (binTreeOfList body.basicBlocks) cuts false fl'
                      ⟨fx.defId, tgt0, 0, s10, fx.mem⟩ [] with
                  | error _ => rw [hEN] at hEx; cases hEx
                  | ok trN =>
                    rw [hEN] at hEx; cases hEx
                    exact (symObligationsHoldV2_appendObs.mp hHo.1).1
            | call cal0 args0 dst0 optT0 _ =>
              rw [hT0] at hEx
              cases dst0 with
              | mk dl0 dp0 =>
                cases dp0 with
                | cons _ _ => cases hEx
                | nil =>
                  cases optT0 with
                  | none => cases hEx
                  | some _ =>
                    dsimp only at hEx
                    cases hCC : natElem cal0 cuts.cutCalls with
                    | false => rw [hCC, ite_bool_false rfl] at hEx; cases hEx
                    | true =>
                      rw [hCC, ite_bool_true rfl] at hEx
                      cases hAs : symEvalOperandsWithTreesV2
                          (binTreeOfList body.locals) fx.mem fx.locals args0 with
                      | none => rw [hAs] at hEx; cases hEx
                      | some _ =>
                        rw [hAs] at hEx; cases hEx
                        exact (symObligationsHoldV2_appendObs.mp hHo.1).1
            | coreCall op0 args0 dst0 optT0 uw0 =>
              rw [hT0] at hEx
              cases dst0 with
              | mk dl0 dp0 =>
                cases dp0 with
                | cons _ _ => cases hEx
                | nil =>
                  cases optT0 with
                  | none => cases hEx
                  | some tgt0 =>
                    dsimp only at hEx
                    cases hDT : binTreeGet? (binTreeOfList body.locals) dl0 with
                    | none => rw [hDT] at hEx; cases hEx
                    | some dstTy0 =>
                      rw [hDT] at hEx
                      cases hAs : symEvalOperandsWithTreesV2
                          (binTreeOfList body.locals) fx.mem fx.locals args0 with
                      | none => rw [hAs] at hEx; cases hEx
                      | some ra =>
                        let (typedArgs0, slots10, argsObs0) := ra
                        rw [hAs] at hEx; dsimp only at hEx
                        cases hDS : binTreeGet? slots10 dl0 with
                        | none => rw [hDS] at hEx; cases hEx
                        | some dsl0 =>
                          rw [hDS] at hEx; dsimp only at hEx
                          cases hImm0 : isImmediateSlot dsl0 with
                          | false =>
                            rw [hImm0, Bool.not_false, ite_bool_true rfl] at hEx
                            cases hEx
                          | true =>
                            rw [hImm0, Bool.not_true, ite_bool_false rfl] at hEx
                            cases hCore0 : symEvalCoreCallV2 fx.mem op0 typedArgs0
                                dstTy0 with
                            | none => rw [hCore0] at hEx; cases hEx
                            | some rc0 =>
                              let (resSv0, callObs0) := rc0
                              rw [hCore0] at hEx; dsimp only at hEx
                              cases hSet0 : binTreeSet? slots10 dl0
                                  (.val resSv0) with
                              | none => rw [hSet0] at hEx; cases hEx
                              | some slots20 =>
                                rw [hSet0] at hEx; dsimp only at hEx
                                exact (symObligationsHoldV2_appendObs.mp
                                  (symExecTreeV2WithTrees_extractObs hEx hHo)).1
            | sysrootCall op0 args0 dst0 optT0 uw0 =>
              rw [hT0] at hEx
              cases dst0 with
              | mk dl0 dp0 =>
                cases dp0 with
                | cons _ _ => cases hEx
                | nil =>
                  cases optT0 with
                  | none => cases hEx
                  | some tgt0 =>
                    dsimp only at hEx
                    cases hAdm0 : callTargetAdmitted body bb0 (sysrootNumBody op0)
                        args0 ⟨dl0, []⟩ (some tgt0) uw0 with
                    | false =>
                      rw [hAdm0, Bool.not_false, ite_bool_true rfl] at hEx
                      cases hEx
                    | true =>
                      rw [hAdm0, Bool.not_true, ite_bool_false rfl] at hEx
                      cases hDT : binTreeGet? (binTreeOfList body.locals) dl0 with
                      | none => rw [hDT] at hEx; cases hEx
                      | some dstTy0 =>
                        rw [hDT] at hEx; dsimp only at hEx
                        cases hEq0 : symMirTyEq dstTy0
                            (.int op0.width op0.signed) with
                        | false =>
                          rw [hEq0, Bool.not_false, ite_bool_true rfl] at hEx
                          cases hEx
                        | true =>
                          rw [hEq0, Bool.not_true, ite_bool_false rfl] at hEx
                          cases hAs : symEvalOperandsWithTreesV2
                              (binTreeOfList body.locals) fx.mem fx.locals args0 with
                          | none => rw [hAs] at hEx; cases hEx
                          | some ra =>
                            let (typedArgs0, slots10, argsObs0) := ra
                            rw [hAs] at hEx
                            cases typedArgs0 with
                            | nil => cases hEx
                            | cons p1 r1 =>
                              cases r1 with
                              | nil => cases hEx
                              | cons p2 r2 =>
                                cases r2 with
                                | cons _ _ => cases hEx
                                | nil =>
                                  dsimp only at hEx
                                  cases hArgEq : (!symMirTyEq p1.1
                                      (.int op0.width op0.signed) ||
                                      !symMirTyEq p2.1
                                      (.int op0.width op0.signed)) with
                                  | true =>
                                    rw [hArgEq, ite_bool_true rfl] at hEx
                                    cases hEx
                                  | false =>
                                    rw [hArgEq, ite_bool_false rfl] at hEx
                                    cases hDS : binTreeGet? slots10 dl0 with
                                    | none => rw [hDS] at hEx; cases hEx
                                    | some dsl0 =>
                                      rw [hDS] at hEx; dsimp only at hEx
                                      cases hImm0 : isImmediateSlot dsl0 with
                                      | false =>
                                        rw [hImm0, Bool.not_false, ite_bool_true rfl]
                                          at hEx
                                        cases hEx
                                      | true =>
                                        rw [hImm0, Bool.not_true, ite_bool_false rfl]
                                          at hEx
                                        cases hSet0 : binTreeSet? slots10 dl0 _ with
                                        | none => rw [hSet0] at hEx; cases hEx
                                        | some _ =>
                                          rw [hSet0] at hEx; dsimp only at hEx
                                          exact (symObligationsHoldV2_appendObs.mp
                                            (symExecTreeV2WithTrees_extractObs
                                              hEx hHo)).1
            | unreachable | unwindResume | callNe _ _ _ _ _
            | callVia _ _ _ _ _ _ | drop _ _ _ | unsupported =>
              rw [hT0] at hEx; cases hEx

/-- Core fuel-parametric `wpUntilOkV2` soundness of `symExecTreeV2WithTrees`
with arbitrary checkpoint predicate `stop` and `(frame, mem)` cut handlers. -/
theorem symExecTreeV2WithTrees_wpUntilOkV2 {p : Program} {body : Body}
    {q : Query} {base : MemoryState} {cuts : SymCutConfigV2} {stop : State → Prop}
    {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    (hCM : validCallerMemory q.callerMem = true)
    (hBaseScope : memInCallerScope q.callerMem base)
    (hCutBlock : ∀ bb fr memState, onCutBlock bb fr memState →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState))
    (hCutCall : ∀ callee argVals dst tgt fr memState,
      onCutCall callee argVals dst tgt fr memState →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState)) :
    ∀ {bypass : Bool} {fuel : Nat} {f : SymFrameV2}
      {accObs : List SymObligationV2} {memState : MemoryState}
      {ls : List LocalSlot} {tree : SymTreeV2},
      Trusted.MirSemantics.getElem? p.bodies f.defId = some body →
      f.mem.evalFrom q.args base = some memState →
      BinChunkTree.wf f.locals = true →
      concretizeLocalsV2From q.args base f.locals = some ls →
      symExecTreeV2WithTrees body (binTreeOfList body.locals)
          (binTreeOfList body.basicBlocks) cuts bypass fuel f accObs = .ok tree →
      SymTreeHoldsV2From p q base post onCutBlock onCutCall tree →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) q.callerMem memState)
  | _, 0, _, _, _, _, _, _, _, _, _, hExec, _ => by cases hExec
  | bypass, fuel + 1, f, accObs, memState, ls, tree,
      hBody, hMem, hWf, hConc, hExec, hHolds => by
    dsimp only [symExecTreeV2WithTrees] at hExec
    cases hCut : (!bypass && isCutSiteV2 cuts f.blockIdx f.stmtIdx) with
    | true =>
      rw [hCut, ite_bool_true rfl] at hExec; cases hExec
      let ⟨_, memState0, fr, hM0, hFrConc, hCB⟩ := hHolds
      rw [hMem] at hM0; cases hM0
      dsimp only [SymFrameV2.concretizeFrom] at hFrConc
      rw [hConc] at hFrConc; cases hFrConc
      exact hCutBlock f.blockIdx _ memState hCB
    | false =>
      rw [hCut, ite_bool_false rfl] at hExec
      cases hBB : binTreeGet? (binTreeOfList body.basicBlocks) f.blockIdx with
      | none => rw [hBB] at hExec; cases hExec
      | some bb =>
        rw [hBB] at hExec; dsimp only at hExec
        have hBB' : Trusted.MirSemantics.getElem? body.basicBlocks f.blockIdx =
            some bb := by
          rw [← binTreeGet?_ofList]; exact hBB
        cases hStmt : symGetElem? bb.statements f.stmtIdx with
        | some stmt =>
          rw [hStmt] at hExec; dsimp only at hExec
          have hStmt' : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx =
              some stmt := by
            rw [← symGetElem?_eq]; exact hStmt
          cases hSt : symStepStmtWithTreesV2 (binTreeOfList body.locals) f stmt with
          | error _ => rw [hSt] at hExec; cases hExec
          | ok r =>
            let (f', stepObs) := r
            rw [hSt] at hExec; dsimp only at hExec
            have hStepObs := (symObligationsHoldV2_appendObs.mp
              (symExecTreeV2WithTrees_extractObs hExec hHolds)).2
            let ⟨memNext, ls', hMem', hWf', hConc', hDefEq, _, _, hEvalStep⟩ :=
              symStepStmtWithTreesV2_sound (cm := q.callerMem) (base := base)
                hBody hBB' hStmt' hMem hWf hConc hSt hStepObs
            rw [← hDefEq] at hBody
            let ⟨fTail, hTail⟩ := symExecTreeV2WithTrees_wpUntilOkV2 hCM hBaseScope hCutBlock
              hCutCall hBody hMem' hWf' hConc' hExec hHolds
            exact ⟨fTail + 1, wpUntilV2_step_eq hEvalStep hTail⟩
        | none =>
          rw [hStmt] at hExec; dsimp only at hExec
          have hStmt' : Trusted.MirSemantics.getElem? bb.statements f.stmtIdx =
              none := by
            rw [← symGetElem?_eq]; exact hStmt
          cases hEnd : Nat.beq f.stmtIdx bb.statements.length with
          | false => rw [hEnd, Bool.not_false, ite_bool_true rfl] at hExec; cases hExec
          | true =>
            rw [hEnd, Bool.not_true, ite_bool_false rfl] at hExec
            dsimp only [symStepTermWithTreesV2] at hExec
            cases hTerm : bb.terminator with
            | goto target =>
              rw [hTerm] at hExec
              let ⟨fTail, hTail⟩ := symExecTreeV2WithTrees_wpUntilOkV2
                (f := { f with blockIdx := target, stmtIdx := 0 })
                hCM hBaseScope hCutBlock hCutCall hBody hMem hWf hConc hExec hHolds
              exact ⟨fTail + 1, wpUntilV2_step_eq
                (evalStepV2_goto hBody hBB' hStmt' hEnd hTerm) hTail⟩
            | return_ =>
              rw [hTerm] at hExec; dsimp only at hExec
              cases hCl : bb.cleanup with
              | true => rw [hCl, ite_bool_true rfl] at hExec; cases hExec
              | false =>
                rw [hCl, ite_bool_false rfl] at hExec
                cases hRetTy : binTreeGet? (binTreeOfList body.locals) 0 with
                | none => rw [hRetTy] at hExec; cases hExec
                | some retTy =>
                  rw [hRetTy] at hExec; dsimp only at hExec
                  cases hTr : refsTrackedByValidV2 retTy with
                  | false =>
                    rw [hTr, Bool.not_false, ite_bool_true rfl] at hExec
                    cases hExec
                  | true =>
                    rw [hTr, Bool.not_true, ite_bool_false rfl] at hExec
                    cases hRetSl : binTreeGet? f.locals 0 with
                    | none => rw [hRetSl] at hExec; cases hExec
                    | some retSl =>
                      rw [hRetSl] at hExec
                      cases retSl with
                      | dead | uninit _ | partialTuple _ => cases hExec
                      | val retSv =>
                        cases hExec
                        let ⟨_, memEnd, retVal, hMEnd, hEvRet, hRefV, hDisjV,
                            hPostV⟩ := hHolds
                        rw [hMem] at hMEnd; cases hMEnd
                        let ⟨c0, hC0, hLs0⟩ :=
                          binTreeToListMapOpt_get? hWf hConc hRetSl
                        dsimp only [SymSlotV2.concretizeFrom] at hC0
                        rw [hEvRet] at hC0; cases hC0
                        rw [binTreeGet?_ofList] at hRetTy
                        have hScope := symMemEvalFrom_callerScope q.args q.callerMem hBaseScope hMem
                        exact ⟨1, wpUntilV2_done_eq
                          (evalStepV2_return_callerScope hScope hBody hBB' hStmt'
                            hEnd hTerm hCl hRetTy hLs0 hRefV hDisjV hTr)
                          hPostV⟩
            | switchInt discr targets =>
              rw [hTerm] at hExec; dsimp only at hExec
              cases hOp : symEvalOperandWithTreesV2 (binTreeOfList body.locals)
                  f.locals f.mem discr with
              | none => rw [hOp] at hExec; cases hExec
              | some r =>
                let (dTy, discrSv, slots1, opObs) := r
                rw [hOp] at hExec; dsimp only at hExec
                cases hBool : isBoolTy dTy with
                | true =>
                  rw [hBool, ite_bool_true rfl] at hExec
                  have hDTyBool : dTy = .bool := by
                    cases dTy <;> first | rfl | cases hBool
                  subst hDTyBool
                  cases hBF : evalBoolSwitchBranches false targets.otherwise
                      targets.branches with
                  | error _ => rw [hBF] at hExec; cases hExec
                  | ok tgtF =>
                    rw [hBF] at hExec
                    cases hBT : evalBoolSwitchBranches true targets.otherwise
                        targets.branches with
                    | error _ => rw [hBT] at hExec; cases hExec
                    | ok tgtT =>
                      rw [hBT] at hExec; dsimp only at hExec
                      cases hEF : symExecTreeV2WithTrees body
                          (binTreeOfList body.locals)
                          (binTreeOfList body.basicBlocks) cuts false fuel
                          ⟨f.defId, tgtF, 0, slots1, f.mem⟩ [] with
                      | error _ => rw [hEF] at hExec; cases hExec
                      | ok trF =>
                        rw [hEF] at hExec
                        cases hET : symExecTreeV2WithTrees body
                            (binTreeOfList body.locals)
                            (binTreeOfList body.basicBlocks) cuts false fuel
                            ⟨f.defId, tgtT, 0, slots1, f.mem⟩ [] with
                        | error _ => rw [hET] at hExec; cases hExec
                        | ok trT =>
                          rw [hET] at hExec; cases hExec
                          let ⟨hAllObs, b, hEvB, hOnF, hOnT⟩ := hHolds
                          have hOpObs :=
                            (symObligationsHoldV2_appendObs.mp hAllObs).2
                          let ⟨ls1, hWf1, hConc1, hSlot1⟩ :=
                            symEvalOperandWithTreesV2_sound hMem hWf hConc hOp
                              hOpObs hEvB
                          have hPrim := evalPrimitiveOperandV2_of_slot hSlot1
                          cases b with
                          | false =>
                            let ⟨fTail, hTail⟩ :=
                              symExecTreeV2WithTrees_wpUntilOkV2
                                (f := ⟨f.defId, tgtF, 0, slots1, f.mem⟩)
                                hCM hBaseScope hCutBlock hCutCall hBody hMem hWf1 hConc1
                                hEF (hOnF rfl)
                            exact ⟨fTail + 1, wpUntilV2_step_eq
                              (evalStepV2_switchInt_bool hBody hBB' hStmt' hEnd
                                hTerm hPrim hBF)
                              hTail⟩
                          | true =>
                            let ⟨fTail, hTail⟩ :=
                              symExecTreeV2WithTrees_wpUntilOkV2
                                (f := ⟨f.defId, tgtT, 0, slots1, f.mem⟩)
                                hCM hBaseScope hCutBlock hCutCall hBody hMem hWf1 hConc1
                                hET (hOnT rfl)
                            exact ⟨fTail + 1, wpUntilV2_step_eq
                              (evalStepV2_switchInt_bool hBody hBB' hStmt' hEnd
                                hTerm hPrim hBT)
                              hTail⟩
                | false =>
                  rw [hBool, ite_bool_false rfl] at hExec
                  cases dTy with
                  | int w s =>
                    dsimp only [asIntTy?] at hExec
                    cases hValid : switchCaseBitsValid w targets.branches with
                    | false =>
                      rw [hValid, Bool.not_false, ite_bool_true rfl] at hExec
                      cases hExec
                    | true =>
                      rw [hValid, Bool.not_true, ite_bool_false rfl] at hExec
                      cases hBr : symExecSwitchBranchesV2
                          (symExecTreeV2WithTrees body
                            (binTreeOfList body.locals)
                            (binTreeOfList body.basicBlocks) cuts false fuel)
                          f slots1 targets.otherwise targets.branches with
                      | error _ => rw [hBr] at hExec; cases hExec
                      | ok brTree =>
                        rw [hBr] at hExec; cases hExec
                        let ⟨hAllObs, sv, hEvSv, hSvW, hSvS, hSvWf, hBrH⟩ :=
                          hHolds
                        have hOpObs :=
                          (symObligationsHoldV2_appendObs.mp hAllObs).2
                        let ⟨ls1, hWf1, hConc1, hSlot1⟩ :=
                          symEvalOperandWithTreesV2_sound hMem hWf hConc hOp
                            hOpObs hEvSv
                        have hPrim := evalPrimitiveOperandV2_of_slot_ty rfl hSlot1
                        have hBrH' : symSwitchBranchesHoldV2From p q base post onCutBlock
                            onCutCall brTree w sv.bits := hBrH
                        let ⟨tgt, subTree, hEvalBr, hExecSub, hSubH⟩ :=
                          symExecSwitchBranchesV2_select hValid hBr hBrH'
                        have hEvalBrSv :
                            evalSwitchBranches sv.width sv.bits targets.otherwise
                              targets.branches = .ok tgt := by
                          rw [hSvW]; exact hEvalBr
                        let ⟨fTail, hTail⟩ := symExecTreeV2WithTrees_wpUntilOkV2
                          (f := ⟨f.defId, tgt, 0, slots1, f.mem⟩)
                          hCM hBaseScope hCutBlock hCutCall hBody hMem hWf1 hConc1
                          hExecSub hSubH
                        exact ⟨fTail + 1, wpUntilV2_step_eq
                          (evalStepV2_switchInt_scalar hBody hBB' hStmt' hEnd
                            hTerm hPrim hEvalBrSv)
                          hTail⟩
                  | bool | unit | never | char | ordering | enum _ | tuple _
                  | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _
                  | box _ | rangeTo _ | rangeFrom _ | range _ | option _
                  | struct_ _ _ | recAdt _ _ | recSelf _ | nonZero _ _ | adtEnum _ _
                  | unsupported => cases hExec
            | assert cond expected msg target unwind =>
              rw [hTerm] at hExec; dsimp only at hExec
              cases hOp : symEvalOperandWithTreesV2 (binTreeOfList body.locals)
                  f.locals f.mem cond with
              | none => rw [hOp] at hExec; cases hExec
              | some r =>
                let (cTy, condSv, slots1, opObs) := r
                rw [hOp] at hExec; dsimp only at hExec
                cases hBool : isBoolTy cTy with
                | false => rw [hBool, ite_bool_false rfl] at hExec; cases hExec
                | true =>
                  rw [hBool, ite_bool_true rfl] at hExec
                  have hCTyBool : cTy = .bool := by
                    cases cTy <;> first | rfl | cases hBool
                  subst hCTyBool
                  cases hEN : symExecTreeV2WithTrees body
                      (binTreeOfList body.locals)
                      (binTreeOfList body.basicBlocks) cuts false fuel
                      ⟨f.defId, target, 0, slots1, f.mem⟩ [] with
                  | error _ => rw [hEN] at hExec; cases hExec
                  | ok trN =>
                    rw [hEN] at hExec; cases hExec
                    let ⟨hAllObs, hEvExp, hNextH⟩ := hHolds
                    have hOpObs := (symObligationsHoldV2_appendObs.mp hAllObs).2
                    let ⟨ls1, hWf1, hConc1, hSlot1⟩ :=
                      symEvalOperandWithTreesV2_sound hMem hWf hConc hOp hOpObs
                        hEvExp
                    have hPrim := evalPrimitiveOperandV2_of_slot hSlot1
                    let ⟨fTail, hTail⟩ := symExecTreeV2WithTrees_wpUntilOkV2
                      (f := ⟨f.defId, target, 0, slots1, f.mem⟩)
                      hCM hBaseScope hCutBlock hCutCall hBody hMem hWf1 hConc1 hEN hNextH
                    exact ⟨fTail + 1, wpUntilV2_step_eq
                      (evalStepV2_assert_bool_ok hBody hBB' hStmt' hEnd hTerm
                        hPrim)
                      hTail⟩
            | call callee args dst optTgt _ =>
              rw [hTerm] at hExec
              cases dst with
              | mk dstLid dstProj =>
                cases dstProj with
                | cons _ _ => cases hExec
                | nil =>
                  cases optTgt with
                  | none => cases hExec
                  | some target =>
                    dsimp only at hExec
                    cases hCC : natElem callee cuts.cutCalls with
                    | false => rw [hCC, ite_bool_false rfl] at hExec; cases hExec
                    | true =>
                      rw [hCC, ite_bool_true rfl] at hExec
                      cases hAs : symEvalOperandsWithTreesV2
                          (binTreeOfList body.locals) f.mem f.locals args with
                      | none => rw [hAs] at hExec; cases hExec
                      | some _ =>
                        rw [hAs] at hExec; cases hExec
                        let ⟨_, memState0, argVals, fr, hM0, _, hFrC, hCallH⟩ :=
                          hHolds
                        rw [hMem] at hM0; cases hM0
                        dsimp only [SymFrameV2.concretizeFrom] at hFrC
                        rw [hConc] at hFrC; cases hFrC
                        exact hCutCall callee argVals dstLid target
                          (frameV2 f.defId f.blockIdx f.stmtIdx ls) memState
                          hCallH
            | coreCall op args dst optTgt uw =>
              rw [hTerm] at hExec
              cases dst with
              | mk dstLid dstProj =>
                cases dstProj with
                | cons _ _ => cases hExec
                | nil =>
                  cases optTgt with
                  | none => cases hExec
                  | some target =>
                    dsimp only at hExec
                    cases hDT : binTreeGet? (binTreeOfList body.locals) dstLid with
                    | none => rw [hDT] at hExec; cases hExec
                    | some dstTy =>
                      rw [hDT] at hExec
                      cases hAs : symEvalOperandsWithTreesV2
                          (binTreeOfList body.locals) f.mem f.locals args with
                      | none => rw [hAs] at hExec; cases hExec
                      | some ra =>
                        let (typedArgs, slots1, argsObs) := ra
                        rw [hAs] at hExec; dsimp only at hExec
                        cases hDS : binTreeGet? slots1 dstLid with
                        | none => rw [hDS] at hExec; cases hExec
                        | some dstSl =>
                          rw [hDS] at hExec; dsimp only at hExec
                          cases hImm : isImmediateSlot dstSl with
                          | false =>
                            rw [hImm, Bool.not_false, ite_bool_true rfl] at hExec
                            cases hExec
                          | true =>
                            rw [hImm, Bool.not_true, ite_bool_false rfl] at hExec
                            cases hCore : symEvalCoreCallV2 f.mem op typedArgs
                                dstTy with
                            | none => rw [hCore] at hExec; cases hExec
                            | some rc =>
                              let (resSv, callObs) := rc
                              rw [hCore] at hExec; dsimp only at hExec
                              cases hSet : binTreeSet? slots1 dstLid
                                  (.val resSv) with
                              | none => rw [hSet] at hExec; cases hExec
                              | some slots2 =>
                                rw [hSet] at hExec; dsimp only at hExec
                                have hStepObs := (symObligationsHoldV2_appendObs.mp
                                  (symExecTreeV2WithTrees_extractObs hExec
                                    hHolds)).2
                                let ⟨hArgsObs, hRestObs⟩ :=
                                  symObligationsHoldV2_appendObs.mp hStepObs
                                let ⟨hCallObs, hChkObs⟩ :=
                                  symObligationsHoldV2_appendObs.mp hRestObs
                                let ⟨resVal, hEvRes, hChkRes⟩ := hChkObs.1
                                let ⟨hOpKind, vs, hEvVs, hCoreExec⟩ :=
                                  symEvalCoreCallV2_sound hMem hCore hCallObs hEvRes
                                let ⟨typedVals, ls1, hArgVs, hTysEq, hWf1,
                                    hConc1, hEvalArgs⟩ :=
                                  symEvalOperandsWithTreesV2_sound hMem hWf hConc
                                    hAs hArgsObs hEvVs
                                let ⟨oldC, hOldC, hLs1Get⟩ :=
                                  binTreeToListMapOpt_get? hWf1 hConc1 hDS
                                have hOldKind :=
                                  immediateOrPartial_of_concretize hImm hOldC
                                have hNewSl :
                                    (SymSlotV2.val resSv).concretizeFrom q.args
                                      base =
                                      some (.immediate (some resVal)) := by
                                  dsimp only [SymSlotV2.concretizeFrom]; rw [hEvRes]
                                let ⟨ls2, hSetLs2, hConc2, hWf2⟩ :=
                                  binTreeToListMapOpt_set? hWf1 hConc1 hSet hNewSl
                                rw [binTreeGet?_ofList] at hDT
                                have hStepOk := evalStepV2_coreCall_pure_ok
                                  (cm := q.callerMem) hBody hBB'
                                  hStmt' hEnd hTerm hOpKind hDT hEvalArgs hLs1Get
                                  hOldKind (hCoreExec typedVals hArgVs hTysEq)
                                  hChkRes hSetLs2
                                let ⟨fTail, hTail⟩ :=
                                  symExecTreeV2WithTrees_wpUntilOkV2
                                    (f := ⟨f.defId, target, 0, slots2, f.mem⟩)
                                    hCM hBaseScope hCutBlock hCutCall hBody hMem hWf2 hConc2
                                    hExec hHolds
                                exact ⟨fTail + 1, wpUntilV2_step_eq hStepOk hTail⟩
            | sysrootCall op args dst optTgt uw =>
              rw [hTerm] at hExec
              cases dst with
              | mk dstLid dstProj =>
                cases dstProj with
                | cons _ _ => cases hExec
                | nil =>
                  cases optTgt with
                  | none => cases hExec
                  | some target =>
                    dsimp only at hExec
                    cases hAdm : callTargetAdmitted body bb (sysrootNumBody op)
                        args ⟨dstLid, []⟩ (some target) uw with
                    | false =>
                      rw [hAdm, Bool.not_false, ite_bool_true rfl] at hExec
                      cases hExec
                    | true =>
                      rw [hAdm, Bool.not_true, ite_bool_false rfl] at hExec
                      cases hDT : binTreeGet? (binTreeOfList body.locals) dstLid with
                      | none => rw [hDT] at hExec; cases hExec
                      | some dstTy =>
                        rw [hDT] at hExec; dsimp only at hExec
                        cases hEq : symMirTyEq dstTy
                            (.int op.width op.signed) with
                        | false =>
                          rw [hEq, Bool.not_false, ite_bool_true rfl] at hExec
                          cases hExec
                        | true =>
                          rw [hEq, Bool.not_true, ite_bool_false rfl] at hExec
                          cases hAs : symEvalOperandsWithTreesV2
                              (binTreeOfList body.locals) f.mem f.locals args with
                          | none => rw [hAs] at hExec; cases hExec
                          | some ra =>
                            let (typedArgs, slots1, argsObs) := ra
                            rw [hAs] at hExec
                            cases typedArgs with
                            | nil => cases hExec
                            | cons p1 r1 =>
                              cases r1 with
                              | nil => cases hExec
                              | cons p2 r2 =>
                                cases r2 with
                                | cons _ _ => cases hExec
                                | nil =>
                                  let (t1, sv1) := p1
                                  let (t2, sv2) := p2
                                  dsimp only at hExec
                                  cases hArgEq : (!symMirTyEq t1
                                      (.int op.width op.signed) ||
                                      !symMirTyEq t2
                                      (.int op.width op.signed)) with
                                  | true =>
                                    rw [hArgEq, ite_bool_true rfl] at hExec
                                    cases hExec
                                  | false =>
                                    rw [hArgEq, ite_bool_false rfl] at hExec
                                    cases hDS : binTreeGet? slots1 dstLid with
                                    | none => rw [hDS] at hExec; cases hExec
                                    | some dstSl =>
                                      rw [hDS] at hExec; dsimp only at hExec
                                      cases hImm : isImmediateSlot dstSl with
                                      | false =>
                                        rw [hImm, Bool.not_false, ite_bool_true rfl]
                                          at hExec
                                        cases hExec
                                      | true =>
                                        rw [hImm, Bool.not_true, ite_bool_false rfl]
                                          at hExec
                                        cases hSet : binTreeSet? slots1 dstLid
                                            (.val (.binOp (sysrootNumBinOp op.kind)
                                              sv1 sv2)) with
                                        | none => rw [hSet] at hExec; cases hExec
                                        | some slots2 =>
                                          rw [hSet] at hExec; dsimp only at hExec
                                          let resSv : SymValV2 :=
                                            .binOp (sysrootNumBinOp op.kind) sv1 sv2
                                          have hStepObs :=
                                            (symObligationsHoldV2_appendObs.mp
                                              (symExecTreeV2WithTrees_extractObs
                                                hExec hHolds)).2
                                          let ⟨hArgsObs, hChkObs⟩ :=
                                            symObligationsHoldV2_appendObs.mp
                                              hStepObs
                                          let ⟨resVal, hEvRes, hChkRes⟩ := hChkObs.1
                                          have hEvBin := hEvRes
                                          rw [SymValV2.evalFrom_binOp] at hEvBin
                                          cases hE1 : sv1.evalFrom q.args base with
                                          | none => rw [hE1] at hEvBin; cases hEvBin
                                          | some v1 =>
                                            rw [hE1] at hEvBin
                                            cases hE2 : sv2.evalFrom q.args base with
                                            | none => rw [hE2] at hEvBin; cases hEvBin
                                            | some v2 =>
                                              rw [hE2] at hEvBin
                                              dsimp only [valBinOp?] at hEvBin
                                              cases hBin : evalBinOp
                                                  (sysrootNumBinOp op.kind) v1 v2 with
                                              | error _ => rw [hBin] at hEvBin; cases hEvBin
                                              | ok res0 =>
                                                rw [hBin] at hEvBin; cases hEvBin
                                                have hEvPair :
                                                    evalSymValsV2From q.args
                                                      base [sv1, sv2] =
                                                      some [v1, v2] := by
                                                  change (match sv1.evalFrom q.args
                                                      base with
                                                    | none => none
                                                    | some vh1 =>
                                                      match (match sv2.evalFrom q.args
                                                          base with
                                                        | none => none
                                                        | some vh2 => some [vh2]) with
                                                      | none => none
                                                      | some vt => some (vh1 :: vt)) =
                                                      some [v1, v2]
                                                  rw [hE1, hE2]
                                                let ⟨typedVals, ls1, hArgVs,
                                                    hTysEq, hWf1, hConc1, hEvalArgs⟩ :=
                                                  symEvalOperandsWithTreesV2_sound
                                                    hMem hWf hConc hAs hArgsObs
                                                    hEvPair
                                                cases typedVals with
                                                | nil => cases hArgVs
                                                | cons tv1 tvRest1 =>
                                                  cases tvRest1 with
                                                  | nil =>
                                                    injection hArgVs with _ hR
                                                    cases hR
                                                  | cons tv2 tvRest2 =>
                                                    cases tvRest2 with
                                                    | cons _ _ =>
                                                      injection hArgVs with _ hR
                                                      injection hR with _ hR2
                                                      cases hR2
                                                    | nil =>
                                                      cases tv1 with
                                                      | mk tv1Ty tv1Val =>
                                                        cases tv2 with
                                                        | mk tv2Ty tv2Val =>
                                                          injection hArgVs with hV1Eq
                                                            hVRest
                                                          injection hVRest with hV2Eq _
                                                          subst hV1Eq; subst hV2Eq
                                                          let ⟨oldC, hOldC, hLs1Get⟩ :=
                                                            binTreeToListMapOpt_get?
                                                              hWf1 hConc1 hDS
                                                          have hOldKind :=
                                                            immediateOrPartial_of_concretize
                                                              hImm hOldC
                                                          have hNewSl :
                                                              (SymSlotV2.val resSv).concretizeFrom
                                                                q.args base =
                                                                some (.immediate
                                                                  (some resVal)) := by
                                                            dsimp only [SymSlotV2.concretizeFrom]
                                                            rw [hEvRes]
                                                          let ⟨ls2, hSetLs2, hConc2, hWf2⟩ :=
                                                            binTreeToListMapOpt_set?
                                                              hWf1 hConc1 hSet hNewSl
                                                          have hStepOk :=
                                                            evalStepV2_sysrootCall_ok
                                                              (cm := q.callerMem)
                                                              hBody hBB' hStmt' hEnd
                                                              hTerm hAdm hEvalArgs
                                                              hBin hChkRes hLs1Get
                                                              hOldKind hSetLs2
                                                          let ⟨fTail, hTail⟩ :=
                                                            symExecTreeV2WithTrees_wpUntilOkV2
                                                              (f := ⟨f.defId, target,
                                                                0, slots2, f.mem⟩)
                                                              hCM hBaseScope hCutBlock hCutCall
                                                              hBody hMem hWf2 hConc2
                                                              hExec hHolds
                                                          exact ⟨fTail + 1,
                                                            wpUntilV2_step_eq hStepOk
                                                              hTail⟩
            | unreachable | unwindResume | callNe _ _ _ _ _
            | callVia _ _ _ _ _ _ | drop _ _ _ | unsupported =>
              rw [hTerm] at hExec; cases hExec

/-- Top-level `RunsV2` soundness of `symExecTreeV2` starting from an arbitrary
caller-scoped base memory `base` (such as `entryMemoryWithCaller q.callerMem`
or `entryMemoryForArgsV2 q.callerMem paramTys q.args`). -/
theorem symExecTreeV2_sound_from {p : Program} {body : Body} {q : Query}
    {base : MemoryState} {cuts : SymCutConfigV2} {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {fuel : Nat} {f : SymFrameV2} {accObs : List SymObligationV2}
    {memState : MemoryState} {ls : List LocalSlot} {tree : SymTreeV2}
    (hCM : validCallerMemory q.callerMem = true)
    (hBaseScope : memInCallerScope q.callerMem base)
    (hCutBlock : ∀ bb fr memState0, onCutBlock bb fr memState0 →
      RunsV2 p post (stateV2 fr q.callerMem memState0))
    (hCutCall : ∀ callee argVals dst tgt fr memState0,
      onCutCall callee argVals dst tgt fr memState0 →
      RunsV2 p post (stateV2 fr q.callerMem memState0))
    (hBody : Trusted.MirSemantics.getElem? p.bodies f.defId = some body)
    (hMem : f.mem.evalFrom q.args base = some memState)
    (hWf : BinChunkTree.wf f.locals = true)
    (hConc : concretizeLocalsV2From q.args base f.locals = some ls)
    (hExec : symExecTreeV2 body cuts fuel f accObs = .ok tree)
    (hHolds : SymTreeHoldsV2From p q base post onCutBlock onCutCall tree) :
    RunsV2 p post
      (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) q.callerMem memState) :=
  wpUntilV2_to_runsV2
    (symExecTreeV2WithTrees_wpUntilOkV2 (stop := RunsV2 p post) hCM hBaseScope
      (fun bb fr ms h => ⟨0, wpUntilV2_stop (hCutBlock bb fr ms h)⟩)
      (fun cal av d t fr ms h => ⟨0, wpUntilV2_stop (hCutCall cal av d t fr ms h)⟩)
      hBody hMem hWf hConc hExec hHolds)
    (fun _ hRuns => hRuns)

/-- Top-level `RunsV2` soundness of `symExecTreeV2` over arbitrary `SymMemV2`
states and `(frame, mem)` cut handlers starting at
`entryMemoryWithCaller q.callerMem`. -/
theorem symExecTreeV2_sound {p : Program} {body : Body} {q : Query}
    {cuts : SymCutConfigV2} {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {fuel : Nat} {f : SymFrameV2} {accObs : List SymObligationV2}
    {memState : MemoryState} {ls : List LocalSlot} {tree : SymTreeV2}
    (hCM : validCallerMemory q.callerMem = true)
    (hCutBlock : ∀ bb fr memState0, onCutBlock bb fr memState0 →
      RunsV2 p post (stateV2 fr q.callerMem memState0))
    (hCutCall : ∀ callee argVals dst tgt fr memState0,
      onCutCall callee argVals dst tgt fr memState0 →
      RunsV2 p post (stateV2 fr q.callerMem memState0))
    (hBody : Trusted.MirSemantics.getElem? p.bodies f.defId = some body)
    (hMem : f.mem.eval q.args q.callerMem = some memState)
    (hWf : BinChunkTree.wf f.locals = true)
    (hConc : concretizeLocalsV2 q.args q.callerMem f.locals = some ls)
    (hExec : symExecTreeV2 body cuts fuel f accObs = .ok tree)
    (hHolds : SymTreeHoldsV2 p q post onCutBlock onCutCall tree) :
    RunsV2 p post
      (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) q.callerMem memState) :=
  symExecTreeV2_sound_from hCM (memInCallerScope_entry q.callerMem)
    hCutBlock hCutCall hBody hMem hWf hConc hExec hHolds

/-- Checkpoint `wpUntilOkV2` soundness starting from a modular cutpoint `f`
over an arbitrary caller-scoped base memory `base`. -/
theorem symExecFromCutStepV2_wpUntilOkV2_from {p : Program} {body : Body}
    {q : Query} {base : MemoryState} {cuts : SymCutConfigV2}
    {stop : State → Prop} {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {fuel : Nat} {f : SymFrameV2} {accObs : List SymObligationV2}
    {memState : MemoryState} {ls : List LocalSlot} {tree : SymTreeV2}
    (hCM : validCallerMemory q.callerMem = true)
    (hBaseScope : memInCallerScope q.callerMem base)
    (hCutBlock : ∀ bb fr memState0, onCutBlock bb fr memState0 →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState0))
    (hCutCall : ∀ callee argVals dst tgt fr memState0,
      onCutCall callee argVals dst tgt fr memState0 →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState0))
    (hBody : Trusted.MirSemantics.getElem? p.bodies f.defId = some body)
    (hMem : f.mem.evalFrom q.args base = some memState)
    (hWf : BinChunkTree.wf f.locals = true)
    (hConc : concretizeLocalsV2From q.args base f.locals = some ls)
    (hExec : symExecFromCutStepV2 body cuts fuel f accObs = .ok tree)
    (hHolds : SymTreeHoldsV2From p q base post onCutBlock onCutCall tree) :
    ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
      (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) q.callerMem memState) :=
  symExecTreeV2WithTrees_wpUntilOkV2 hCM hBaseScope hCutBlock hCutCall hBody
    hMem hWf hConc hExec hHolds

/-- Checkpoint `wpUntilOkV2` soundness starting from a modular cutpoint
`f` (`bypassCut = true` at statement `0` of `f.blockIdx`), stepping one or
more blocks until reaching the next cutpoint, return, or checkpoint `stop`. -/
theorem symExecFromCutStepV2_wpUntilOkV2 {p : Program} {body : Body}
    {q : Query} {cuts : SymCutConfigV2} {stop : State → Prop}
    {post : TerminalOut → Prop}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    {fuel : Nat} {f : SymFrameV2} {accObs : List SymObligationV2}
    {memState : MemoryState} {ls : List LocalSlot} {tree : SymTreeV2}
    (hCM : validCallerMemory q.callerMem = true)
    (hCutBlock : ∀ bb fr memState0, onCutBlock bb fr memState0 →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState0))
    (hCutCall : ∀ callee argVals dst tgt fr memState0,
      onCutCall callee argVals dst tgt fr memState0 →
      ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
        (stateV2 fr q.callerMem memState0))
    (hBody : Trusted.MirSemantics.getElem? p.bodies f.defId = some body)
    (hMem : f.mem.eval q.args q.callerMem = some memState)
    (hWf : BinChunkTree.wf f.locals = true)
    (hConc : concretizeLocalsV2 q.args q.callerMem f.locals = some ls)
    (hExec : symExecFromCutStepV2 body cuts fuel f accObs = .ok tree)
    (hHolds : SymTreeHoldsV2 p q post onCutBlock onCutCall tree) :
    ∃ stepFuel, wpUntilOkV2 p stop post stepFuel
      (stateV2 (frameV2 f.defId f.blockIdx f.stmtIdx ls) q.callerMem memState) :=
  symExecFromCutStepV2_wpUntilOkV2_from hCM (memInCallerScope_entry q.callerMem)
    hCutBlock hCutCall hBody hMem hWf hConc hExec hHolds

/-! ## 4. Entry Frame Concretization & High-Level Adequacy Theorems -/

private theorem initSymLocalsLoopV2_concretizeFrom (body : Body) (args : List Val)
    (base : MemoryState) :
    ∀ (tys : List MirTy) (idx : Nat),
      (∀ k, idx ≤ k → k ≤ body.argumentCount → 0 < k →
        ∃ v, Trusted.MirSemantics.getElem? args (k - 1) = some v) →
      listMapOpt (SymSlotV2.concretizeFrom args base)
          (initSymLocalsLoopV2 body idx tys) =
        some (initLocalsLoop body args idx tys)
  | [], _, _ => rfl
  | ty :: rest, idx, hArgs => by
    have ih := initSymLocalsLoopV2_concretizeFrom body args base rest (idx + 1)
      (fun k hLo hHi hPos => hArgs k (Nat.le_of_succ_le hLo) hHi hPos)
    have hCons : ∀ (x : SymSlotV2) (xs : List SymSlotV2),
        listMapOpt (SymSlotV2.concretizeFrom args base) (x :: xs) =
          match SymSlotV2.concretizeFrom args base x with
          | none => none
          | some b =>
            match listMapOpt (SymSlotV2.concretizeFrom args base) xs with
            | none => none
            | some bs => some (b :: bs) := by
      intro x xs
      dsimp only [listMapOpt, List.foldr]
      cases SymSlotV2.concretizeFrom args base x with
      | none => rfl
      | some b =>
        dsimp only
        cases hXs : listMapOpt (SymSlotV2.concretizeFrom args base) xs with
        | none =>
          dsimp only [listMapOpt] at hXs
          rw [hXs]
        | some bs =>
          dsimp only [listMapOpt] at hXs
          rw [hXs]
    dsimp only [initSymLocalsLoopV2, initLocalsLoop]
    cases hZ : Nat.beq idx 0 with
    | true =>
      rw [ite_bool_true rfl, ite_bool_true rfl, hCons, ih]; rfl
    | false =>
      rw [ite_bool_false rfl, ite_bool_false rfl]
      cases hLe : Nat.ble idx body.argumentCount with
      | true =>
        rw [ite_bool_true rfl, ite_bool_true rfl, hCons, ih]
        have hPos : 0 < idx := by
          cases idx with
          | zero => cases hZ
          | succ _ => exact Nat.zero_lt_succ _
        let ⟨v, hGet⟩ := hArgs idx (Nat.le_refl _)
          (Nat.le_of_ble_eq_true hLe) hPos
        have hSl : SymSlotV2.concretizeFrom args base (.val (.arg (idx - 1))) =
            some (.immediate (some v)) := by
          dsimp only [SymSlotV2.concretizeFrom, SymValV2.evalFrom_arg]
          change (match Trusted.MirSemantics.getElem? args (idx - 1) with
            | some v => some (LocalSlot.immediate (some v))
            | none => none) = some (LocalSlot.immediate (some v))
          rw [hGet]
        rw [hSl, hGet]
      | false =>
        rw [ite_bool_false rfl, ite_bool_false rfl]
        cases hSto : hasStorageAnnotation body idx with
        | true =>
          rw [ite_bool_true rfl, ite_bool_true rfl, hCons, ih]; rfl
        | false =>
          rw [ite_bool_false rfl, ite_bool_false rfl, hCons, ih]; rfl

/-- `concretizeLocalsV2` on `(initSymFrameV2 defId body).locals` equals
`initLocalsLoop` whenever `q.args` has at least `body.argumentCount` elements.
-/
theorem initSymFrameV2_concretizeFrom {defId : DefId} {body : Body}
    {args : List Val} {base : MemoryState}
    (hLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args k = some v) :
    concretizeLocalsV2From args base (initSymFrameV2 defId body).locals =
      some (initLocalsLoop body args 0 body.locals) := by
  dsimp only [concretizeLocalsV2From, initSymFrameV2]
  rw [binTreeToListMapOpt_ofList]
  exact initSymLocalsLoopV2_concretizeFrom body args base body.locals 0
    (fun k _ hHi hPos => by
      cases k with
      | zero => cases hPos
      | succ k' => exact hLen k' (Nat.lt_of_succ_le hHi))

/-- `concretizeLocalsV2` on `(initSymFrameV2 defId body).locals` equals
`initLocalsLoop` whenever `q.args` has at least `body.argumentCount` elements.
-/
theorem initSymFrameV2_concretize {defId : DefId} {body : Body}
    {args : List Val} {cm : CallerMemory}
    (hLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? args k = some v) :
    concretizeLocalsV2 args cm (initSymFrameV2 defId body).locals =
      some (initLocalsLoop body args 0 body.locals) :=
  initSymFrameV2_concretizeFrom hLen

/-- Top-level adequacy for `symExecTreeV2` over arbitrary parameter types
(including raw pointers): connects `initStateV2` directly to `WellFormedV2`,
exact `BehaviorV2`, and `SatisfiesPostV2` using `entryMemoryForArgsV2`. -/
theorem symExecV2_exact_of_tree_forArgs {p : Program} {defId : DefId}
    {body : Body} {q : Query} {cuts : SymCutConfigV2} {fuel : Nat}
    {tree : SymTreeV2} {out : TerminalOut}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v)
    (hExec : symExecTreeV2 body cuts fuel (initSymFrameV2 defId body) [] =
      .ok tree)
    (hCutBlock : ∀ bb fr memState, onCutBlock bb fr memState →
      RunsV2 (entryProgForBody p defId) (fun o => o = out)
        (stateV2 fr q.callerMem memState))
    (hCutCall : ∀ callee argVals dst tgt fr memState,
      onCutCall callee argVals dst tgt fr memState →
      RunsV2 (entryProgForBody p defId) (fun o => o = out)
        (stateV2 fr q.callerMem memState))
    (hHolds : SymTreeHoldsV2From (entryProgForBody p defId) q
      (entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args)
      (fun o => o = out) onCutBlock onCutCall tree) :
    WellFormedV2 (entryProgForBody p defId) q ∧
      BehaviorV2 (entryProgForBody p defId) q out ∧
      SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out) := by
  let ctx : BodyCtx := ⟨p, defId, body⟩
  have hInit := ctx.initStateV2_ok_frameV2_forArgs hBody hAdm hValid
  let base := entryMemoryForArgsV2 q.callerMem
    ((body.locals.drop 1).take body.argumentCount) q.args
  have hConc := initSymFrameV2_concretizeFrom (defId := defId) (base := base) hArgLen
  have hWf := initSymFrameV2_locals_wf defId body
  have hBody' : Trusted.MirSemantics.getElem? (entryProgForBody p defId).bodies defId =
      some body := hBody
  have hScope := memInCallerScope_entryForArgs q.callerMem
    ((body.locals.drop 1).take body.argumentCount) q.args
  have hRuns := symExecTreeV2_sound_from hValid.1 hScope hCutBlock hCutCall hBody'
    rfl hWf hConc hExec hHolds
  let ⟨_, hExecProg⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, _, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExecProg
  exact ⟨hWf, hBeh, hPost (fun o => o = out) rfl⟩

/-- Top-level adequacy for `symExecTreeV2`: derives `WellFormedV2`, exact
`BehaviorV2`, and `SatisfiesPostV2` from a verified `SymTreeV2`. -/
theorem symExecV2_exact_of_tree {p : Program} {defId : DefId} {body : Body}
    {q : Query} {cuts : SymCutConfigV2} {fuel : Nat} {tree : SymTreeV2}
    {out : TerminalOut}
    {onCutBlock : BasicBlockId → FrameState → MemoryState → Prop}
    {onCutCall :
      DefId → List Val → LocalId → BasicBlockId → FrameState → MemoryState → Prop}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoRaw : tyListHasRawPtrV2
      ((body.locals.drop 1).take body.argumentCount) = false)
    (hArgLen : ∀ k, k < body.argumentCount →
      ∃ v, Trusted.MirSemantics.getElem? q.args k = some v)
    (hExec : symExecTreeV2 body cuts fuel (initSymFrameV2 defId body) [] =
      .ok tree)
    (hCutBlock : ∀ bb fr memState, onCutBlock bb fr memState →
      RunsV2 (entryProgForBody p defId) (fun o => o = out)
        (stateV2 fr q.callerMem memState))
    (hCutCall : ∀ callee argVals dst tgt fr memState,
      onCutCall callee argVals dst tgt fr memState →
      RunsV2 (entryProgForBody p defId) (fun o => o = out)
        (stateV2 fr q.callerMem memState))
    (hHolds : SymTreeHoldsV2 (entryProgForBody p defId) q (fun o => o = out)
      onCutBlock onCutCall tree) :
    WellFormedV2 (entryProgForBody p defId) q ∧
      BehaviorV2 (entryProgForBody p defId) q out ∧
      SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out) := by
  let ctx : BodyCtx := ⟨p, defId, body⟩
  have hInit := ctx.initStateV2_ok_frameV2 hBody hAdm hValid hNoRaw
  have hConc := initSymFrameV2_concretize (defId := defId) (cm := q.callerMem) hArgLen
  have hWf := initSymFrameV2_locals_wf defId body
  have hBody' : Trusted.MirSemantics.getElem? (entryProgForBody p defId).bodies defId =
      some body := hBody
  have hRuns := symExecTreeV2_sound hValid.1 hCutBlock hCutCall hBody' rfl hWf
    hConc hExec hHolds
  let ⟨_, hExecProg⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨hWf, hBeh, _, hPost⟩ := spec_and_behaviorV2_of_exec_eq hExecProg
  exact ⟨hWf, hBeh, hPost (fun o => o = out) rfl⟩

/-- One-call verification theorem for any 1-argument Profile v2 identity body
(`fn f<T>(x: T) -> T { x }`, whether `.use` or `.useRetag`) discharged purely
by `symExecTreeV2` + `refsStayInCallerMem_of_entry_refsValid`. -/
theorem symExecV2_identity_verified {p : Program} {defId : DefId} {body : Body}
    {t : MirTy} {fuel : Nat} {obs : List SymObligationV2}
    (hBody : Trusted.MirSemantics.getElem? p.bodies defId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hParams : (body.locals.drop 1).take body.argumentCount = [t])
    (hArgCnt : body.argumentCount = 1)
    (hNoRaw : tyListHasRawPtrV2 [t] = false)
    (hExec : symExecTreeV2 body SymCutConfigV2.empty fuel
      (initSymFrameV2 defId body) [] = .ok (.ret t (.arg 0) obs .entry))
    (hObsForm : obs = [.checkVal (.arg 0) t] ∨
      obs = [.refsValid (.arg 0) t .entry, .checkVal (.arg 0) t]) :
    BodyVerifiedV2 p defId body (fun _ => True) ∧
    (∀ q : Query, ValidEntryArgsV2 body q →
      ∃ v : Val, q.args = [v] ∧
        BehaviorV2 (entryProgForBody p defId) q (.returned ⟨v, q.callerMem⟩) ∧
        SatisfiesPostV2 (entryProgForBody p defId) q
          (fun o => o = .returned ⟨v, q.callerMem⟩)) := by
  have hCore : ∀ q : Query, ValidEntryArgsV2 body q →
      ∃ v : Val, q.args = [v] ∧
        WellFormedV2 (entryProgForBody p defId) q ∧
        BehaviorV2 (entryProgForBody p defId) q (.returned ⟨v, q.callerMem⟩) ∧
        SatisfiesPostV2 (entryProgForBody p defId) q
          (fun o => o = .returned ⟨v, q.callerMem⟩) := by
    intro q hValid
    have hMatch : checkArgsMatchV2 q.args [t] = true := by
      have h := hValid.2.1; rw [hParams] at h; exact h
    let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hMatch
    have hRV : refsValidInMem (entryMemoryWithCaller q.callerMem) t v = true := by
      have h := hValid.2.2.1
      rw [hParams, hArgs] at h
      change (refsValidInMem (entryMemoryWithCaller q.callerMem) t v && true) = true at h
      exact symBoolAndLeft h
    have hDisj :
        spansPairwiseDisjoint
          (valueAccessSpans (entryMemoryWithCaller q.callerMem) t v) = true := by
      have h := hValid.2.2.2.1
      rw [hParams, hArgs] at h
      change spansPairwiseDisjoint
        (if !(tyHasNestedHeapHandleV2 t || false) then
          refAccessSpans t v ++ []
        else
          (nestedOwnedAccessSpans (entryMemoryWithCaller q.callerMem) t v ++ []) ++
            (refAccessSpans t v ++ [])) = true at h
      change spansPairwiseDisjoint
        (if !tyHasNestedHeapHandleV2 t then
          refAccessSpans t v
        else
          nestedOwnedAccessSpans (entryMemoryWithCaller q.callerMem) t v ++
            refAccessSpans t v) = true
      rw [List.append_nil, List.append_nil] at h
      cases hB : tyHasNestedHeapHandleV2 t with
      | false => rw [hB] at h; exact h
      | true => rw [hB] at h; exact h
    have hNoRaw' : tyListHasRawPtrV2
        ((body.locals.drop 1).take body.argumentCount) = false := by
      rw [hParams]; exact hNoRaw
    have hArgLen : ∀ k, k < body.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      rw [hArgCnt] at hk
      cases k with
      | zero => rw [hArgs]; exact ⟨v, rfl⟩
      | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
    have hEval0 : (SymValV2.arg 0).evalInMem q.args q.callerMem = some v := by
      rw [SymValV2.evalInMem_arg, hArgs]; rfl
    have hObsHold : symObligationsHoldV2 q.args q.callerMem obs := by
      cases hObsForm with
      | inl h1 => rw [h1]; exact ⟨⟨v, hEval0, hCheck⟩, trivial⟩
      | inr h2 =>
        rw [h2]
        exact ⟨⟨entryMemoryWithCaller q.callerMem, v, rfl, hEval0, hRV⟩,
          ⟨v, hEval0, hCheck⟩, trivial⟩
    have hRes := symExecV2_exact_of_tree
      (onCutBlock := fun _ _ _ => False)
      (onCutCall := fun _ _ _ _ _ _ => False)
      hBody hAdm hValid hNoRaw' hArgLen hExec
      (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
      (SymTreeHoldsV2.ret_entry hObsHold hValid.1 hEval0 hRV hDisj rfl)
    exact ⟨v, hArgs, hRes⟩
  exact ⟨⟨hBody, hAdm, fun q hValid _ =>
    let ⟨_, _, hWf, _, _⟩ := hCore q hValid; hWf⟩,
    fun q hValid =>
      let ⟨v, hArgs, _, hBeh, hSat⟩ := hCore q hValid
      ⟨v, hArgs, hBeh, hSat⟩⟩

end Anneal.MirSymExec.V2

end
