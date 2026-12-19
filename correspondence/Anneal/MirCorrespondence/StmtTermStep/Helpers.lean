-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Init.Data.Int.Basic
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Control.Except
import Trusted
import Trusted.Correspondence
import Anneal.MirWp
import Anneal.MirCorrespondence.Codec
import Anneal.MirCorrespondence.SimHelpers
import Anneal.MirCorrespondence.ScalarEquiv
import Anneal.MirCorrespondence.EnumEquiv
import Anneal.MirCorrespondence.MemRoundTrip
import Anneal.MirCorrespondence.RvalueStep

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter

/-!
# List, Codec, Step-Invariant, and Cache-Touch Helpers
(`Anneal.MirCorrespondence.StmtTermStep.Helpers`)

Foundational list, codec-inversion, step-invariant (`evalStatement_step_inv`,
`evalTerminator_step_inv`, `evalStep_step_inv`), and cache-touch helpers for
`Anneal.MirCorrespondence.StmtTermStep`.
-/

namespace StmtTermStepInternal
abbrev MiriStepState :=
  Miri.Interpreter.MachineHooks.State Unit RefUser
end StmtTermStepInternal

open StmtTermStepInternal

theorem getElem?_none_of_setElem?_none {α : Type} {xs : List α} {i : Nat}
    {v : α}
    (h : MirSemantics.setElem? xs i v = none) :
    MirSemantics.getElem? xs i = none := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    cases i with
    | zero => cases h
    | succ j =>
      dsimp only [MirSemantics.setElem?] at h
      cases h_r : MirSemantics.setElem? rest j v with
      | some _ => rw [h_r] at h; cases h
      | none => exact ih h_r

theorem getElem?_some_of_setElem?_some {α : Type} {xs xs' : List α} {i : Nat}
    {v : α}
    (h : MirSemantics.setElem? xs i v = some xs') :
    ∃ x : α, MirSemantics.getElem? xs i = some x := by
  induction xs generalizing xs' i with
  | nil => cases h
  | cons x rest ih =>
    cases i with
    | zero => exact ⟨x, rfl⟩
    | succ j =>
      dsimp only [MirSemantics.setElem?] at h
      cases h_r : MirSemantics.setElem? rest j v with
      | none => rw [h_r] at h; cases h
      | some _ => exact ih h_r

theorem decodeBasicBlock_inv {ts : List MirTy} {rbb : RefBasicBlock}
    {bb : BasicBlock}
    (h : decodeBasicBlock ts rbb = some bb) :
    mapOption (decodeStmt ts) rbb.statements = some bb.statements ∧
    decodeTerminator ts rbb.terminator = some bb.terminator ∧
    rbb.cleanup = bb.cleanup := by
  dsimp only [decodeBasicBlock, optMap2] at h
  cases h₁ : mapOption (decodeStmt ts) rbb.statements with
  | none => rw [h₁] at h; cases h
  | some stmts =>
    cases h₂ : decodeTerminator ts rbb.terminator with
    | none => rw [h₁, h₂] at h; cases h
    | some term =>
      rw [h₁, h₂] at h
      injection h with h_eq
      rw [← h_eq]
      exact ⟨rfl, rfl, rfl⟩

theorem decodeBody_inv {ts : List MirTy} {rbody : RefBody} {body : Body}
    (h : decodeBody ts rbody = some body) :
    rbody.argumentCount = body.argumentCount ∧
    decodeLocalTys ts rbody.locals = some body.locals ∧
    mapOption (decodeBasicBlock ts) rbody.basicBlocks = some body.basicBlocks ∧
    rbody.isUnsafe = body.isUnsafe ∧
    rbody.identity = body.identity := by
  dsimp only [decodeBody, optMap2] at h
  cases h₁ : decodeLocalTys ts rbody.locals with
  | none => rw [h₁] at h; cases h
  | some locals =>
    cases h₂ : mapOption (decodeBasicBlock ts) rbody.basicBlocks with
    | none => rw [h₁, h₂] at h; cases h
    | some bbs =>
      rw [h₁, h₂] at h
      cases h₃ : mapOption (decodeVTableDesc ts) rbody.vtables with
      | none => rw [h₃] at h; cases h
      | some _ =>
        rw [h₃] at h
        injection h with h_eq
        rw [← h_eq]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem decodeBody_requiredTargetFeatures {ts : List MirTy} {rbody : RefBody}
    {body : Body} (h : decodeBody ts rbody = some body) :
    rbody.requiredTargetFeatures = body.requiredTargetFeatures := by
  dsimp only [decodeBody, optMap2] at h
  cases h₁ : decodeLocalTys ts rbody.locals with
  | none => rw [h₁] at h; cases h
  | some locals =>
    cases h₂ : mapOption (decodeBasicBlock ts) rbody.basicBlocks with
    | none => rw [h₁, h₂] at h; cases h
    | some bbs =>
      rw [h₁, h₂] at h
      cases h₃ : mapOption (decodeVTableDesc ts) rbody.vtables with
      | none => rw [h₃] at h; cases h
      | some _ =>
        rw [h₃] at h
        injection h with h_eq
        rw [← h_eq]

theorem decodeBody_isExternal {ts : List MirTy} {rbody : RefBody} {body : Body}
    (h : decodeBody ts rbody = some body) :
    rbody.isExternal = body.isExternal := by
  dsimp only [decodeBody, optMap2] at h
  cases h₁ : decodeLocalTys ts rbody.locals with
  | none => rw [h₁] at h; cases h
  | some locals =>
    cases h₂ : mapOption (decodeBasicBlock ts) rbody.basicBlocks with
    | none => rw [h₁, h₂] at h; cases h
    | some bbs =>
      rw [h₁, h₂] at h
      cases h₃ : mapOption (decodeVTableDesc ts) rbody.vtables with
      | none => rw [h₃] at h; cases h
      | some _ =>
        rw [h₃] at h
        injection h with h_eq
        rw [← h_eq]

theorem decodeProg_inv {rp : RefProg} {p : Program}
    (h : decodeProg rp = some p) :
    rp.entryDefId = p.entryDefId ∧
    rp.pointerWidthBits = p.pointerWidthBits ∧
    rp.mirProfileVersion = p.mirProfileVersion ∧
    rp.scope = p.scope ∧
    mapOption (decodeBody rp.types) rp.bodies = some p.bodies := by
  dsimp only [decodeProg, optMap] at h
  cases h_b : mapOption (decodeBody rp.types) rp.bodies with
  | none => rw [h_b] at h; cases h
  | some b' =>
    rw [h_b] at h
    cases h_vts : mapOption (decodeVTableDesc rp.types) rp.vtables with
    | none => rw [h_vts] at h; cases h
    | some _ =>
      rw [h_vts] at h
      injection h with h_eq
      rw [← h_eq]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem decodeProg_panicStrategy {rp : RefProg} {p : Program}
    (h : decodeProg rp = some p) :
    rp.panicStrategy = p.panicStrategy ∧
    rp.hasLocalPanicHandler = p.hasLocalPanicHandler := by
  dsimp only [decodeProg, optMap] at h
  cases h_b : mapOption (decodeBody rp.types) rp.bodies with
  | none => rw [h_b] at h; cases h
  | some b' =>
    rw [h_b] at h
    cases h_vts : mapOption (decodeVTableDesc rp.types) rp.vtables with
    | none => rw [h_vts] at h; cases h
    | some _ =>
      rw [h_vts] at h
      injection h with h_eq
      rw [← h_eq]
      exact ⟨rfl, rfl⟩

namespace StmtTermStepInternal
theorem discriminantTypesValid_stmt {body : Body} {bb : BasicBlock}
    {blockIdx : BasicBlockId} {stmtIdx : Nat} {dst : Place} {rv : Rvalue}
    (h_dv : discriminantTypesValid body = true)
    (h_bb : MirSemantics.getElem? body.basicBlocks blockIdx = some bb)
    (h_st : MirSemantics.getElem? bb.statements stmtIdx = some (.assign dst rv)) :
    ∀ (src : Place) (srcTy : MirTy) (ety : EnumTy) (dstTy : MirTy),
      rv = .discriminant src →
      dst.projection.isEmpty = true →
      src.projection.isEmpty = true →
      MirSemantics.getElem? body.locals src.localId = some srcTy →
      refAsEnumTy? srcTy = some ety →
      MirSemantics.getElem? body.locals dst.localId = some dstTy →
      enumAdmitted ety = true →
      dstTy = .int ety.discrWidth ety.discrSigned := by
  intro src srcTy ety dstTy h_rv h_dpe h_spe h_sty h_as h_dty h_adm
  subst h_rv
  have h_bb_ok := list_all_mirGetElem? h_dv h_bb
  have h_st_ok := list_all_mirGetElem? h_bb_ok h_st
  change
    (if (dst.projection.isEmpty && src.projection.isEmpty) = true then
      match MirSemantics.getElem? body.locals src.localId with
      | some srcTy =>
        match srcTy with
        | .enum ety =>
          match MirSemantics.getElem? body.locals dst.localId with
          | some dstTy =>
            if enumAdmitted ety then
              MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned)
            else true
          | none => true
        | .ordering =>
          match MirSemantics.getElem? body.locals dst.localId with
          | some dstTy => MirTy.beq dstTy (.int .i8 true)
          | none => true
        | _ => true
      | none => true
    else true) = true at h_st_ok
  rw [h_dpe, h_spe, Bool.and_self, ite_true_eq, h_sty] at h_st_ok
  cases srcTy with
  | enum _ =>
    cases h_as
    dsimp only at h_st_ok
    rw [h_dty] at h_st_ok
    change
      (if enumAdmitted ety = true then
        MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned)
      else true) = true at h_st_ok
    rw [h_adm, ite_true_eq] at h_st_ok
    exact MirTy.eq_of_beq h_st_ok
  | ordering =>
    cases h_as
    dsimp only at h_st_ok
    rw [h_dty] at h_st_ok
    exact MirTy.eq_of_beq h_st_ok
  | _ => cases h_as
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem castTypesValid_stmt {body : Body} {bb : BasicBlock}
    {blockIdx : BasicBlockId} {stmtIdx : Nat} {dst : Place} {rv : Rvalue}
    (h_cv : castTypesValid body = true)
    (h_bb : MirSemantics.getElem? body.basicBlocks blockIdx = some bb)
    (h_st :
      MirSemantics.getElem? bb.statements stmtIdx = some (.assign dst rv)) :
    ∀ (opnd : Operand) (castTy dstTy : MirTy),
      rv = .cast .intToInt opnd castTy →
      dst.projection.isEmpty = true →
      MirSemantics.getElem? body.locals dst.localId = some dstTy →
      dstTy = castTy := by
  intro opnd castTy dstTy h_rv h_dpe h_dty
  subst h_rv
  have h_bb_ok := list_all_mirGetElem? h_cv h_bb
  have h_st_ok := list_all_mirGetElem? h_bb_ok h_st
  change
    (if dst.projection.isEmpty = true then
      match MirSemantics.getElem? body.locals dst.localId with
      | some dstTy => MirTy.beq dstTy castTy
      | none => true
    else true) = true at h_st_ok
  rw [h_dpe, ite_true_eq] at h_st_ok
  change
    (match MirSemantics.getElem? body.locals dst.localId with
     | some dstTy => MirTy.beq dstTy castTy
     | none => true) = true at h_st_ok
  rw [h_dty] at h_st_ok
  exact MirTy.eq_of_beq h_st_ok
end StmtTermStepInternal

theorem assignTypesValid_stmt {body : Body} {bb : BasicBlock}
    {blockIdx : BasicBlockId} {stmtIdx : Nat} {stmt : StatementKind}
    (h_av : assignTypesValid body = true)
    (h_bb : MirSemantics.getElem? body.basicBlocks blockIdx = some bb)
    (h_st : MirSemantics.getElem? bb.statements stmtIdx = some stmt) :
    mirAssignStmtOk body.locals stmt = true := by
  dsimp only [assignTypesValid] at h_av
  have h_bb_ok := list_all_mirGetElem? h_av h_bb
  exact list_all_mirGetElem? h_bb_ok h_st

/-- Under `SlotsMatchTys`, replacing a local's value never deallocates:
`deallocateLocal` only acts on `.indirect` slots. -/
theorem deallocateLocal_eq_ok_of_slotsMatchTys {tys : List MirTy}
    {slots : List LocalSlot} {i : Nat} {slot : LocalSlot} {ty : MirTy}
    (amem : MemoryState)
    (h_inv : SlotsMatchTys tys slots)
    (h_ty : MirSemantics.getElem? tys i = some ty)
    (h_sl : MirSemantics.getElem? slots i = some slot) :
    deallocateLocal amem slot = .ok amem := by
  cases slot with
  | indirect _ => exact False.elim (SlotsMatchTys.not_indirect h_inv h_ty h_sl)
  | partialTuple _ =>
    exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_ty h_sl)
  | movedEnumDiscr _ =>
    exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_ty h_sl)
  | dead => rfl
  | immediate _ => rfl

theorem evalStatement_step_inv {body : Body} {bb : BasicBlock}
    {f : FrameState} {amem : MemoryState} {callerMem : CallerMemory}
    {stmt : StatementKind} {s' : State}
    (h_bb : MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb)
    (h_st : MirSemantics.getElem? bb.statements f.stmtIdx = some stmt)
    (h_inv : SlotsMatchTys body.locals f.locals)
    (h_step : evalStatement body f amem callerMem stmt = .step s') :
    ∃ f' : FrameState,
      s' = { frames := [f'], callerMem := callerMem, mem := amem } ∧
      f'.defId = f.defId ∧
      SlotsMatchTys body.locals f'.locals ∧
      FramePcInBounds body f' := by
  have h_pc' : ∀ (locs : List LocalSlot),
      FramePcInBounds body { f with stmtIdx := f.stmtIdx + 1, locals := locs } := by
    intro locs bb' h_bb'
    rw [h_bb] at h_bb'
    injection h_bb' with h_eq
    subst h_eq
    exact mirGetElem?_lt_of_some h_st
  cases stmt with
  | nop =>
    injection h_step with h_eq
    refine ⟨{ f with stmtIdx := f.stmtIdx + 1 }, h_eq.symm, rfl, h_inv,
      h_pc' f.locals⟩
  | storageLive localId =>
    dsimp only [evalStatement] at h_step
    cases h_ty : MirSemantics.getElem? body.locals localId with
    | none => rw [h_ty] at h_step; cases h_step
    | some localTy =>
      rw [h_ty] at h_step
      dsimp only at h_step
      cases h_old : MirSemantics.getElem? f.locals localId with
      | none => rw [h_old] at h_step; cases h_step
      | some old =>
      rw [h_old] at h_step
      dsimp only at h_step
      cases h_set :
          MirSemantics.setElem? f.locals localId (liveUninitSlot localTy) with
      | none => rw [h_set] at h_step; cases h_step
      | some locals' =>
        rw [h_set] at h_step
        dsimp only at h_step
        rw [deallocateLocal_eq_ok_of_slotsMatchTys amem h_inv h_ty h_old]
          at h_step
        injection h_step with h_eq
        refine ⟨{ f with stmtIdx := f.stmtIdx + 1, locals := locals' },
          h_eq.symm, rfl,
          SlotsMatchTys.setElem? h_inv h_ty
            (slotMatchesTy_liveUninitSlot localTy) h_set,
          h_pc' locals'⟩
  | storageDead localId =>
    dsimp only [evalStatement] at h_step
    cases h0 : Nat.beq localId 0 <;> rw [h0] at h_step
    · cases h_old : MirSemantics.getElem? f.locals localId with
      | none => rw [h_old] at h_step; cases h_step
      | some old =>
      rw [h_old] at h_step
      dsimp only at h_step
      cases h_set : MirSemantics.setElem? f.locals localId .dead with
      | none => rw [h_set] at h_step; cases h_step
      | some locals' =>
        rw [h_set] at h_step
        let ⟨localTy, h_ty⟩ := getElem?_some_of_length_eq
          (SlotsMatchTys.length_eq h_inv) h_old
        dsimp only at h_step
        rw [deallocateLocal_eq_ok_of_slotsMatchTys amem h_inv h_ty h_old]
          at h_step
        injection h_step with h_eq
        refine ⟨{ f with stmtIdx := f.stmtIdx + 1, locals := locals' },
          h_eq.symm, rfl,
          SlotsMatchTys.setElem? h_inv h_ty (slot' := .dead) True.intro h_set,
          h_pc' locals'⟩
    · cases h_step
  | assign dst rvalue =>
    dsimp only [evalStatement] at h_step
    cases h_emp : dst.projection.isEmpty <;> rw [h_emp] at h_step
    · cases h_step
    · cases h_ty : MirSemantics.getElem? body.locals dst.localId with
      | none => rw [h_ty] at h_step; cases h_step
      | some dstTy =>
        rw [h_ty] at h_step
        dsimp only at h_step
        cases h_rv : evalRvalue body.locals f.locals amem dstTy rvalue with
        | error _ => rw [h_rv] at h_step; cases h_step
        | ok res =>
          rw [h_rv] at h_step
          cases res with | mk val rest =>
          cases rest with | mk localsAfterRval memAfterRval =>
          dsimp only at h_step
          cases h_wr : writePlace localsAfterRval memAfterRval dst.localId dstTy
              val with
          | error _ => rw [h_wr] at h_step; cases h_step
          | ok pair =>
            cases pair with | mk localsAfterWrite memAfterWrite =>
            rw [h_wr] at h_step
            injection h_step with h_eq
            let ⟨h_inv₁, h_m₁⟩ := evalRvalue_slotsMatchTys h_inv h_rv
            let ⟨h_inv₂, h_m₂⟩ := writePlace_slotsMatchTys h_inv₁ h_ty h_wr
            rw [h_m₂, h_m₁] at h_eq
            refine ⟨{ f with
                stmtIdx := f.stmtIdx + 1, locals := localsAfterWrite },
              h_eq.symm, rfl, h_inv₂, h_pc' localsAfterWrite⟩
  | _ => cases h_step

theorem evalTerminator_step_inv {body : Body} {bb : BasicBlock}
    {f : FrameState} {amem : MemoryState} {callerMem : CallerMemory}
    {ps : PanicStrategy} {lh : Bool} {s' : State}
    (h_inv : SlotsMatchTys body.locals f.locals)
    (h_step : evalTerminator body bb f amem callerMem ps lh = .step s') :
    ∃ f' : FrameState,
      s' = { frames := [f'], callerMem := callerMem, mem := amem } ∧
      f'.defId = f.defId ∧
      SlotsMatchTys body.locals f'.locals ∧
      FramePcInBounds body f' := by
  have h_pc0 : ∀ (tgt : BasicBlockId) (locs : List LocalSlot),
      FramePcInBounds body { f with blockIdx := tgt, stmtIdx := 0, locals := locs } :=
    fun _ _ _ _ => Nat.zero_le _
  cases bb with | mk stmts term cleanup =>
  cases term with
  | goto target =>
    injection h_step with h_eq
    refine ⟨{ f with blockIdx := target, stmtIdx := 0 }, h_eq.symm, rfl, h_inv,
      h_pc0 target f.locals⟩
  | return_ =>
    dsimp only [evalTerminator] at h_step
    cases cleanup
    · cases h_sl : MirSemantics.getElem? f.locals 0 with
      | none => rw [h_sl] at h_step; cases h_step
      | some s =>
        rw [h_sl] at h_step
        cases s with
        | dead => cases h_step
        | immediate o => cases o <;> cases h_step
        | indirect _ =>
          let ⟨_, h_ty⟩ := getElem?_some_of_length_eq
            (SlotsMatchTys.length_eq h_inv) h_sl
          exact False.elim (SlotsMatchTys.not_indirect h_inv h_ty h_sl)
        | partialTuple _ =>
          let ⟨_, h_ty⟩ := getElem?_some_of_length_eq
            (SlotsMatchTys.length_eq h_inv) h_sl
          exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_ty h_sl)
        | movedEnumDiscr _ =>
          let ⟨_, h_ty⟩ := getElem?_some_of_length_eq
            (SlotsMatchTys.length_eq h_inv) h_sl
          exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_ty h_sl)
    · cases h_step
  | unreachable | unwindResume | call _ _ _ _ _ | coreCall _ _ _ _ _
  | sysrootCall _ _ _ _ _ | unsupported | callNe _ _ _ _ _
  | callVia _ _ _ _ _ _ | vtableCall _ _ _ _ _ _ | callIndirect _ _ _ _ _ _
  | drop _ _ _ | osSync _ _ _ _ _ =>
    cases h_step
  | assert cond expected _ target _ =>
    dsimp only [evalTerminator] at h_step
    cases h_c : evalPrimitiveOperand body.locals f.locals amem cond with
    | error _ => rw [h_c] at h_step; cases h_step
    | ok res =>
      rw [h_c] at h_step
      cases res with | mk condVal rest =>
      cases rest with | mk localsAfterCond amemAfterCond =>
      let ⟨h_inv₁, h_m₁⟩ := evalPrimitiveOperand_slotsMatchTys h_inv h_c
      rw [h_m₁] at h_step
      dsimp only at h_step
      cases condVal with
      | bool b =>
        dsimp only at h_step
        cases h_b : (b == expected) with
        | true =>
          rw [h_b] at h_step
          injection h_step with h_eq
          refine ⟨_, h_eq.symm, rfl, h_inv₁, h_pc0 target localsAfterCond⟩
        | false =>
          rw [h_b] at h_step
          cases h_step
      | scalar _ | char _ | unit | enumVal _ _ | tuple _ | ptr _ | slicePtr _ _
      | rangeTo _ | rangeFrom _ | bytes _ | array _ | ordering _ | optionVal _ | range _ _
      | boxPtr _ _ | vec _ _ _
      | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
        cases h_step
  | switchInt discr targets =>
    dsimp only [evalTerminator] at h_step
    cases h_d : evalPrimitiveOperand body.locals f.locals amem discr with
    | error _ => rw [h_d] at h_step; cases h_step
    | ok res =>
      rw [h_d] at h_step
      cases res with | mk discrVal rest =>
      cases rest with | mk localsAfterDiscr memAfterDiscr =>
      let ⟨h_inv₁, h_m₁⟩ := evalPrimitiveOperand_slotsMatchTys h_inv h_d
      rw [h_m₁] at h_step
      dsimp only at h_step
      cases discrVal with
      | scalar sv =>
        dsimp only at h_step
        cases h_sw : evalSwitchBranches sv.width sv.bits targets.otherwise
            targets.branches <;>
          rw [h_sw] at h_step
        · cases h_step
        · injection h_step with h_eq
          refine ⟨_, h_eq.symm, rfl, h_inv₁, h_pc0 _ localsAfterDiscr⟩
      | bool b =>
        dsimp only at h_step
        cases h_sw : evalBoolSwitchBranches b targets.otherwise
            targets.branches <;>
          rw [h_sw] at h_step
        · cases h_step
        · injection h_step with h_eq
          refine ⟨_, h_eq.symm, rfl, h_inv₁, h_pc0 _ localsAfterDiscr⟩
      | char ch =>
        dsimp only at h_step
        cases h_sw : evalCharSwitchBranches ch targets.otherwise
            targets.branches <;>
          rw [h_sw] at h_step
        · cases h_step
        · injection h_step with h_eq
          refine ⟨_, h_eq.symm, rfl, h_inv₁, h_pc0 _ localsAfterDiscr⟩
      | unit | enumVal _ _ | tuple _ | array _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _ | rangeTo _
      | adtVal _ _ | dynPtr _ _ | dynMeta _
      | rangeFrom _ | range _ _ | optionVal _ | bytes _ | ordering _ =>
        dsimp only at h_step
        cases h_br : targets.branches with
        | cons _ _ => rw [h_br] at h_step; cases h_step
        | nil =>
          rw [h_br] at h_step
          injection h_step with h_eq
          refine ⟨_, h_eq.symm, rfl, h_inv₁, h_pc0 _ localsAfterDiscr⟩

theorem evalStep_step_inv {p : Program} {c : Choice} {s s' : State}
    {f : FrameState} {body : Body}
    (hs : s.frames = [f])
    (h_body : activeFrameBody p f = some body)
    (h_inv : SlotsMatchTys body.locals f.locals)
    (h_nc : ∀ bb, MirSemantics.getElem? body.basicBlocks f.blockIdx = some bb →
      (∀ callee args dst tgt uw, bb.terminator ≠ .call callee args dst tgt uw) ∧
      (∀ op args dst tgt uw, bb.terminator ≠ .sysrootCall op args dst tgt uw))
    (h_step : evalStep p c s = .step s') :
    ∃ f' : FrameState,
      s' = { frames := [f'], callerMem := s.callerMem, mem := s.mem } ∧
      f'.defId = f.defId ∧
      SlotsMatchTys body.locals f'.locals ∧
      FramePcInBounds body f' := by
  unfold evalStep at h_step
  rw [hs] at h_step
  dsimp only at h_step
  rw [h_body] at h_step
  dsimp only at h_step
  cases h_bb : MirSemantics.getElem? body.basicBlocks f.blockIdx with
  | none => rw [h_bb] at h_step; cases h_step
  | some bb =>
    rw [h_bb] at h_step
    dsimp only at h_step
    cases h_st : MirSemantics.getElem? bb.statements f.stmtIdx with
    | none =>
      rw [h_st] at h_step
      dsimp only at h_step
      cases h_end : Nat.beq f.stmtIdx bb.statements.length with
      | false => rw [h_end] at h_step; cases h_step
      | true =>
        rw [h_end] at h_step
        cases h_bt : bb.terminator with
        | call callee args dst tgt uw =>
          exact False.elim ((h_nc bb h_bb).1 callee args dst tgt uw h_bt)
        | sysrootCall op args dst tgt uw =>
          exact False.elim ((h_nc bb h_bb).2 op args dst tgt uw h_bt)
        | return_ =>
          rw [h_bt] at h_step
          cases h_cl : bb.cleanup <;> dsimp only [evalTerminator] at h_step
          · rw [h_bt, h_cl] at h_step
            cases h0 : MirSemantics.getElem? f.locals 0 with
            | none => rw [h0] at h_step; cases h_step
            | some sl =>
              rw [h0] at h_step
              cases sl with
              | dead => cases h_step
              | immediate o => cases o <;> cases h_step
              | partialTuple _ =>
                let ⟨_, h_ty⟩ := getElem?_some_of_length_eq
                  (SlotsMatchTys.length_eq h_inv) h0
                exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_ty h0)
              | movedEnumDiscr _ =>
                let ⟨_, h_ty⟩ := getElem?_some_of_length_eq
                  (SlotsMatchTys.length_eq h_inv) h0
                exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_ty h0)
              | indirect _ =>
                let ⟨_, h_ty⟩ := getElem?_some_of_length_eq
                  (SlotsMatchTys.length_eq h_inv) h0
                exact False.elim (SlotsMatchTys.not_indirect h_inv h_ty h0)
          · rw [h_bt, h_cl] at h_step; cases h_step
        | _ =>
          rw [h_bt] at h_step
          dsimp only at h_step
          cases h_ev : evalTerminator body bb f s.mem s.callerMem
              p.panicStrategy p.hasLocalPanicHandler with
          | fault _ => rw [h_ev] at h_step; cases h_step
          | done _ => rw [h_ev] at h_step; cases h_step
          | step s₁ =>
            rw [h_ev] at h_step
            dsimp only [attachCallers] at h_step
            injection h_step with h_eq
            subst h_eq
            have h_ev' : evalTerminator body bb f s.mem s.callerMem
                p.panicStrategy p.hasLocalPanicHandler = .step s₁ := h_ev
            let ⟨f', hs₁, hdef, hinv', hpc'⟩ := evalTerminator_step_inv h_inv h_ev'
            rw [hs₁]
            exact ⟨f', rfl, hdef, hinv', hpc'⟩
    | some stmt =>
      rw [h_st] at h_step
      dsimp only at h_step
      cases h_ev : evalStatement body f s.mem s.callerMem stmt with
      | fault _ => rw [h_ev] at h_step; cases h_step
      | done _ => rw [h_ev] at h_step; cases h_step
      | step s₁ =>
        rw [h_ev] at h_step
        dsimp only [attachCallers] at h_step
        injection h_step with h_eq
        subst h_eq
        let ⟨f', hs₁, hdef, hinv', hpc'⟩ := evalStatement_step_inv h_bb h_st h_inv h_ev
        rw [hs₁]
        exact ⟨f', rfl, hdef, hinv', hpc'⟩

theorem refControlValid_nextRefControlForStep {body : Body} {f : FrameState}
    {ctrl : Miri.Interpreter.TerminatorMachine.Control Unit}
    (h : RefControlValid ctrl) :
    RefControlValid (nextRefControlForStep body f ctrl) := by
  dsimp only [nextRefControlForStep]
  cases MirSemantics.getElem? body.basicBlocks f.blockIdx with
  | none => exact h
  | some bb =>
    dsimp only
    cases MirSemantics.getElem? bb.statements f.stmtIdx with
    | some _ => exact h
    | none =>
      dsimp only
      cases Nat.beq f.stmtIdx bb.statements.length with
      | false => exact h
      | true => exact refControlValid_advance h

noncomputable def updateCacheLoop (touched : Nat → Bool) (idx : Nat) :
    List Bool → List Bool
  | [] => []
  | b :: bs => (b || touched idx) :: updateCacheLoop touched (idx + 1) bs

theorem updateCacheLoop_length (touched : Nat → Bool) (idx : Nat) :
    ∀ cache : List Bool, (updateCacheLoop touched idx cache).length = cache.length
  | [] => rfl
  | _ :: bs => congrArg Nat.succ (updateCacheLoop_length touched (idx + 1) bs)

theorem getElem?_updateCacheLoop (touched : Nat → Bool) (idx : Nat) :
    ∀ (cache : List Bool) (i : Nat),
      MirSemantics.getElem? (updateCacheLoop touched idx cache) i =
        (MirSemantics.getElem? cache i).map (fun b => b || touched (idx + i))
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, i + 1 => by
    have ih := getElem?_updateCacheLoop touched (idx + 1) bs i
    have h_add : idx + 1 + i = idx + (i + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 i]
    rw [h_add] at ih
    exact ih

theorem list_eq_of_getElem?_eq {α : Type} :
    ∀ {xs ys : List α},
      xs.length = ys.length →
      (∀ i : Nat, MirSemantics.getElem? xs i = MirSemantics.getElem? ys i) →
      xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hget => by
    have h0 : some x = some y := hget 0
    injection h0 with hxy
    subst hxy
    have htl := list_eq_of_getElem?_eq (Nat.succ.inj hlen) (fun i => hget (i + 1))
    rw [htl]

theorem updateMiriLocalsLoop_liftLocalsCached (types : List MirTy)
    (touched : Nat → Bool) (idx : Nat) :
    ∀ (tys : List MirTy) (newSlots oldSlots : List LocalSlot)
      (cache : List Bool),
      tys.length = newSlots.length →
      newSlots.length = oldSlots.length →
      oldSlots.length = cache.length →
      updateMiriLocalsLoop types touched idx tys newSlots
        (liftLocalsCached types tys oldSlots cache) =
      liftLocalsCached types tys newSlots
        (updateCacheLoop touched idx cache)
  | [], [], [], [], _, _, _ => rfl
  | ty :: tys, newSlot :: newSlots, oldSlot :: oldSlots, cached :: cache,
      h1, h2, h3 => by
    dsimp only [liftLocalsCached, updateMiriLocalsLoop, updateCacheLoop]
    have h_ls :
        ((refLocalStateOfSlotWithCache types ty oldSlot cached).layout.isSome ||
          touched idx) = (cached || touched idx) := by
      cases cached <;> rfl
    rw [h_ls]
    have h_tail := updateMiriLocalsLoop_liftLocalsCached types touched (idx + 1)
      tys newSlots oldSlots cache (Nat.succ.inj h1) (Nat.succ.inj h2)
      (Nat.succ.inj h3)
    rw [h_tail]

theorem updateCacheLoop_false (touched : Nat → Bool) (idx : Nat)
    (cache : List Bool) (h_false : ∀ i, idx ≤ i → touched i = false) :
    updateCacheLoop touched idx cache = cache := by
  apply list_eq_of_getElem?_eq (updateCacheLoop_length touched idx cache)
  intro i
  rw [getElem?_updateCacheLoop]
  cases hc : MirSemantics.getElem? cache i with
  | none => rfl
  | some b =>
    dsimp only [Option.map]
    rw [h_false (idx + i) (Nat.le_add_right idx i), Bool.or_false]

theorem updateCacheLoop_comp (t₁ t₂ : Nat → Bool) (idx : Nat)
    (cache : List Bool) :
    updateCacheLoop t₂ idx (updateCacheLoop t₁ idx cache) =
      updateCacheLoop (fun i => t₁ i || t₂ i) idx cache := by
  apply list_eq_of_getElem?_eq
  · rw [updateCacheLoop_length, updateCacheLoop_length, updateCacheLoop_length]
  · intro i
    rw [getElem?_updateCacheLoop, getElem?_updateCacheLoop, getElem?_updateCacheLoop]
    cases MirSemantics.getElem? cache i with
    | none => rfl
    | some b =>
      dsimp only [Option.map]
      rw [Bool.or_assoc]

namespace StmtTermStepInternal
theorem getElem?_cacheTouch_ne :
    ∀ {cache : List Bool} {i id : Nat},
      id ≠ i →
      MirSemantics.getElem? (cacheTouch cache id) i =
        MirSemantics.getElem? cache i
  | [], _, _, _ => rfl
  | _ :: _, 0, 0, h => False.elim (h rfl)
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: _, _ + 1, 0, _ => rfl
  | _ :: rest, i + 1, j + 1, h =>
    @getElem?_cacheTouch_ne rest i j (fun h_eq => h (congrArg Nat.succ h_eq))
end StmtTermStepInternal

theorem updateCacheLoop_cacheTouch (cache : List Bool) (id : Nat) :
    updateCacheLoop (fun i => Nat.beq id i) 0 cache = cacheTouch cache id := by
  apply list_eq_of_getElem?_eq
  · rw [updateCacheLoop_length, cacheTouch_length]
  · intro i
    rw [getElem?_updateCacheLoop]
    rw [Nat.zero_add]
    cases hc : MirSemantics.getElem? cache i with
    | none =>
      have h_ge := mirGetElem?_ge_of_none hc
      have h_ge' : (cacheTouch cache id).length ≤ i := by
        rw [cacheTouch_length]; exact h_ge
      rw [mirGetElem?_none_of_ge h_ge']
      rfl
    | some b =>
      dsimp only [Option.map]
      cases h_b : Nat.beq id i with
      | true =>
        rw [Bool.or_true]
        have h_eq : id = i := Nat.eq_of_beq_eq_true h_b
        subst h_eq
        rw [getElem?_cacheTouch_self hc]
      | false =>
        have h_ne : id ≠ i := fun h_eq => by
          subst h_eq; rw [Nat.beq_refl] at h_b; cases h_b
        rw [Bool.or_false, getElem?_cacheTouch_ne h_ne, hc]

theorem updateCacheLoop_operandCacheTouch (cache : List Bool)
    (opnd : Operand) :
    updateCacheLoop (fun i => operandTouchesLocal opnd i) 0 cache =
      operandCacheTouch cache opnd := by
  cases opnd with
  | copy p | move p =>
    exact updateCacheLoop_cacheTouch cache p.localId
  | constant _ =>
    exact updateCacheLoop_false _ 0 cache (fun _ _ => rfl)

theorem updateCacheLoop_rvalueCacheTouch (dstId : LocalId) (rv : Rvalue)
    (cache : List Bool) :
    updateCacheLoop (fun i => Nat.beq dstId i || rvalueTouchesLocal rv i) 0
        cache =
      rvalueCacheTouch dstId rv cache := by
  rw [← updateCacheLoop_comp (fun i => Nat.beq dstId i)
    (rvalueTouchesLocal rv) 0 cache, updateCacheLoop_cacheTouch]
  cases rv with
  | use op =>
    have h_f : rvalueTouchesLocal (.use op) = operandTouchesLocal op := rfl
    dsimp only [rvalueCacheTouch]
    rw [h_f]
    exact updateCacheLoop_operandCacheTouch (cacheTouch cache dstId) op
  | binaryOp op lhs rhs =>
    have h_f : rvalueTouchesLocal (.binaryOp op lhs rhs) =
        fun i => operandTouchesLocal lhs i || operandTouchesLocal rhs i := rfl
    dsimp only [rvalueCacheTouch]
    rw [h_f, ← updateCacheLoop_comp (operandTouchesLocal lhs)
      (operandTouchesLocal rhs) 0 (cacheTouch cache dstId),
      updateCacheLoop_operandCacheTouch, updateCacheLoop_operandCacheTouch]
  | unaryOp op opnd =>
    have h_f : rvalueTouchesLocal (.unaryOp op opnd) = operandTouchesLocal opnd := rfl
    dsimp only [rvalueCacheTouch]
    rw [h_f]
    exact updateCacheLoop_operandCacheTouch (cacheTouch cache dstId) opnd
  | cast kind op ty =>
    cases kind with
    | intToInt =>
      have h_f : rvalueTouchesLocal (.cast .intToInt op ty) = operandTouchesLocal op := rfl
      dsimp only [rvalueCacheTouch]
      rw [h_f]
      exact updateCacheLoop_operandCacheTouch (cacheTouch cache dstId) op
    | _ =>
      change updateCacheLoop (fun _ => false) 0 (cacheTouch cache dstId) =
        cacheTouch cache dstId
      exact updateCacheLoop_false _ 0 _ (fun _ _ => rfl)
  | discriminant p =>
    have h_f : rvalueTouchesLocal (.discriminant p) = fun i => Nat.beq p.localId i := rfl
    dsimp only [rvalueCacheTouch]
    rw [h_f]
    exact updateCacheLoop_cacheTouch (cacheTouch cache dstId) p.localId
  | _ =>
    change updateCacheLoop (fun _ => false) 0 (cacheTouch cache dstId) =
      cacheTouch cache dstId
    exact updateCacheLoop_false _ 0 _ (fun _ _ => rfl)

noncomputable def stmtCacheTouch (stmt : StatementKind) (cache : List Bool) :
    List Bool :=
  match stmt with
  | .assign dst rv => rvalueCacheTouch dst.localId rv cache
  | _ => cache

theorem stmtCacheTouch_length (stmt : StatementKind) (cache : List Bool) :
    (stmtCacheTouch stmt cache).length = cache.length := by
  cases stmt with
  | assign dst rv => exact rvalueCacheTouch_length dst.localId rv cache
  | _ => rfl

private theorem mapOption_resolveTy_map_canonical (ts : List MirTy) :
    ∀ (tids : List TyId) (locs : List MirTy),
      decodeLocalTys ts tids = some locs →
      (tids.map (canonicalTyId ts)).filterMap (resolveTy ts) = locs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | tid :: tids, locs, h => by
    dsimp only [decodeLocalTys, mapOption, optMap2] at h
    cases h_g : MirSemantics.getElem? ts tid with
    | none => rw [h_g] at h; cases h
    | some ty =>
      cases h_rest : mapOption (MirSemantics.getElem? ts) tids with
      | none => rw [h_g, h_rest] at h; cases h
      | some rest =>
        rw [h_g, h_rest] at h
        injection h with h_eq
        have h_rest' : decodeLocalTys ts tids = some rest := h_rest
        let ⟨_, _, h_res_can⟩ := canonicalTyId_of_some h_g
        dsimp only [List.map, List.filterMap]
        rw [h_res_can]
        dsimp only [List.filterMap]
        rw [← h_eq, mapOption_resolveTy_map_canonical ts tids rest h_rest']

theorem toMiriBody_locals_filterMap_resolveTy {ts : List MirTy}
    {rbody : RefBody} {body : Body}
    (h_dec : decodeBody ts rbody = some body) :
    (toMiriBody ts rbody).locals.toList.filterMap (resolveTy ts) =
      body.locals := by
  let ⟨_, h_locs, _, _, _⟩ := decodeBody_inv h_dec
  exact mapOption_resolveTy_map_canonical ts rbody.locals body.locals h_locs

noncomputable def termCacheTouch : TerminatorKind → List Bool → List Bool
  | .switchInt discr _, cache => operandCacheTouch cache discr
  | .assert cond _ _ _ _, cache => operandCacheTouch cache cond
  | _, cache => cache

end Anneal.MirCorrespondence
