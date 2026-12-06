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
import Anneal.MirCorrespondence.ValidateLocal
import Anneal.MirCorrespondence.RvalueStep.Frame
import Anneal.MirCorrespondence.RvalueStep.Operand
import Anneal.MirCorrespondence.RvalueStep.ScalarOps

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open RvalueStepInternal

/-!
# `PlaceDynamic.evalPlace` and Local Writes
(`Anneal.MirCorrespondence.RvalueStep.Place`)

`PlaceDynamic.evalPlace` local/out-of-bounds lemmas, immediate local
writes, and `copyRuntimePlace` into locals.
-/

/-! ## Section 6: `PlaceDynamic.evalPlace`, Writes, and `evalRvalueIntoPlace` -/

theorem placeHooks_frameIndex_ok (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) :
    (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.frameIndex
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
          mem ctrl cm) =
      .ok ctx.below.size
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
          mem ctrl cm) := by
  dsimp only [Miri.Interpreter.ExecutionMachine.projectionHooks, refExecCfg,
    Miri.Interpreter.ExecutionMachine.withValidation, refExecutionConfig,
    refPlaceProjectionHooks, Miri.Interpreter.PlaceMachine.placeHooks,
    bind, Bind.bind, get, getThe, MonadStateOf.get, EStateM.get, pure, Pure.pure,
    EStateM.pure, EStateM.bind]
  dsimp only [mkGenSimState, mkRefMiriStackState]
  rw [stack_frameIndex_push]
  rfl

private theorem localToPlace_ok (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (ty : MirTy) (slot : LocalSlot)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some slot) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    Miri.Interpreter.localToPlace
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
        c id st =
      .ok ⟨.local ctx.below.size id none (LocalsIdentity.ofAllocationToken 0),
        refLocalLayoutForTy rp.types ty⟩
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
          (cacheTouch cache id) mem ctrl cm) := by
  intro st
  let ⟨b, h_c⟩ := getElem?_some_of_length_eq h_c_len.symm h_ty
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm
  have h_gl := mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache id ty slot b h_ty h_sl h_c
  have h_sz : (refLocalLayoutForTy rp.types ty).layout.isSized = true :=
    refLayoutDataForTy_isSized ty
  have h_pl :
      Miri.Interpreter.placeLayoutOfLocal
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
        c id st =
      .ok (refLocalLayoutForTy rp.types ty)
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
          (cacheTouch cache id) mem ctrl cm) := by
    cases b with
    | true =>
      rw [cacheTouch_eq_self_of_true h_c]
      dsimp only [Miri.Interpreter.placeLayoutOfLocal, bind, Bind.bind, pure, Pure.pure]
      have h_gf : (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.getFrame st =
          .ok (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache) st := h_cf
      rw [eStateM_bind_ok h_gf, h_gl]; rfl
    | false =>
      have h_rl :
          (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.resolveLayout c id st =
            .ok (refLocalLayoutForTy rp.types ty) st :=
        operandHooks_compiler_layout_ok rp ctx c rbody blockIdx stmtIdx
          bodyLocals slots cache mem ctrl cm id ty h_locs h_ty
      have h_gc := mkGenSimFrame_getOrCacheLocalLayout_some rp ctx rbody blockIdx
        stmtIdx bodyLocals slots cache id ty slot false
        (refLocalLayoutForTy rp.types ty) h_ty h_sl h_c (fun _ => rfl)
      have h_set := setCurrentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
        bodyLocals slots slots cache (cacheTouch cache id) mem ctrl cm
      dsimp only [Miri.Interpreter.placeLayoutOfLocal, bind, Bind.bind, pure, Pure.pure]
      have h_gf : (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.getFrame st =
          .ok (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache) st := h_cf
      rw [eStateM_bind_ok h_gf, h_gl]
      dsimp only [refLocalStateOfSlotWithCache]
      rw [ite_false_eq]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      dsimp only
      rw [eStateM_bind_ok h_rl, eStateM_bind_ok h_gf, h_gc]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      dsimp only
      have h_sf : (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.setFrame
          (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots (cacheTouch cache id)) st =
          .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
            (cacheTouch cache id) mem ctrl cm) := h_set
      rw [eStateM_bind_ok h_sf]
      rfl
  let st' := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
    (cacheTouch cache id) mem ctrl cm
  have h_fi := placeHooks_frameIndex_ok rp ctx rbody blockIdx stmtIdx bodyLocals
    slots (cacheTouch cache id) mem ctrl cm
  have h_cf' := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots (cacheTouch cache id) mem ctrl cm
  have h_gf' : (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.getFrame st' =
      .ok (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots
        (cacheTouch cache id)) st' := h_cf'
  dsimp only [Miri.Interpreter.localToPlace, bind, Bind.bind, pure, Pure.pure]
  rw [eStateM_bind_ok h_pl]
  simp only [h_sz, ite_true]
  rw [eStateM_bind_ok h_fi, eStateM_bind_ok h_gf']
  rfl

private theorem localToPlace_oob (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId)
    (h_oob : MirSemantics.getElem? bodyLocals id = none ∨
      MirSemantics.getElem? slots id = none) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    Miri.Interpreter.localToPlace
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
        c id st =
      .error (.stack (.invalidLocal id (liftLocalsCached rp.types bodyLocals slots cache).length)) st := by
  intro st
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm
  have h_gl :
      (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache).getLocal id =
        .error (.invalidLocal id (liftLocalsCached rp.types bodyLocals slots cache).length) := by
    cases h_oob with
    | inl h =>
      exact mkGenSimFrame_getLocal_none_left rp ctx rbody blockIdx
        stmtIdx bodyLocals slots cache id h
    | inr h =>
      exact mkGenSimFrame_getLocal_none_right rp ctx rbody blockIdx
        stmtIdx bodyLocals slots cache id h
  have h_pl :
      Miri.Interpreter.placeLayoutOfLocal
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
        c id st =
      .error (.stack (.invalidLocal id (liftLocalsCached rp.types bodyLocals slots cache).length)) st := by
    dsimp only [Miri.Interpreter.placeLayoutOfLocal, bind, Bind.bind, pure, Pure.pure]
    have h_gf : (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.getFrame st =
        .ok (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache) st := h_cf
    rw [eStateM_bind_ok h_gf, h_gl]; rfl
  dsimp only [Miri.Interpreter.localToPlace, bind, Bind.bind]
  rw [eStateM_bind_err h_pl]

theorem placeDynamic_evalPlace_local_ok (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (skip : Bool) (ty : MirTy) (slot : LocalSlot)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some slot) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    Miri.Interpreter.PlaceDynamic.evalPlace
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
        c ⟨id, Array.empty⟩ skip st =
      .ok ⟨.local ctx.below.size id none (LocalsIdentity.ofAllocationToken 0),
        refLocalLayoutForTy rp.types ty⟩
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
          (cacheTouch cache id) mem ctrl cm) := by
  intro st
  have h_lp := localToPlace_ok rp c ctx rbody blockIdx stmtIdx bodyLocals slots
    cache mem ctrl cm id ty slot h_locs h_c_len h_ty h_sl
  let st' := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
    (cacheTouch cache id) mem ctrl cm
  dsimp only [Miri.Interpreter.PlaceDynamic.evalPlace, bind, Bind.bind]
  rw [eStateM_bind_ok h_lp]
  have h_arr_ne : (Array.empty == Array.mk [Miri.MIR.ProjectionElem.Deref]) = false := rfl
  rw [h_arr_ne, Bool.and_false, ite_false_eq]
  rw [eStateM_bind_ok (array_forIn_empty _ _ st')]
  rfl

theorem placeDynamic_evalPlace_oob (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (pl : Miri.MIR.Place) (skip : Bool)
    (h_oob : MirSemantics.getElem? bodyLocals pl.localId = none ∨
      MirSemantics.getElem? slots pl.localId = none) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    Miri.Interpreter.PlaceDynamic.evalPlace
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
        c pl skip st =
      .error (.stack (.invalidLocal pl.localId (liftLocalsCached rp.types bodyLocals slots cache).length)) st := by
  intro st
  have h_lp := localToPlace_oob rp c ctx rbody blockIdx stmtIdx bodyLocals slots
    cache mem ctrl cm pl.localId h_oob
  dsimp only [Miri.Interpreter.PlaceDynamic.evalPlace, bind, Bind.bind]
  rw [eStateM_bind_err h_lp]

namespace RvalueStepInternal
theorem placeDynamic_evalPlace_deref_err (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (ty : MirTy) (slot : LocalSlot)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some slot) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    Miri.Interpreter.PlaceDynamic.evalPlace
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp))
        c ⟨id, Array.mk [.Deref]⟩ true st =
      .error (.unsupported "projections unsupported on Day 1")
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
          (cacheTouch cache id) mem ctrl cm) := by
  intro st
  have h_lp := localToPlace_ok rp c ctx rbody blockIdx stmtIdx bodyLocals slots
    cache mem ctrl cm id ty slot h_locs h_c_len h_ty h_sl
  dsimp only [Miri.Interpreter.PlaceDynamic.evalPlace, bind, Bind.bind]
  rw [eStateM_bind_ok h_lp]
  rfl
end RvalueStepInternal

private theorem writePlaceImmediateNoValidate_local_dead (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (ty : MirTy) (b : Bool)
    (imm : Miri.Interpreter.Immediate Miri.Memory.Provenance)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some .dead)
    (h_c : MirSemantics.getElem? cache id = some b) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    Miri.Interpreter.writePlaceImmediateNoValidate
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
        c imm ⟨.local ctx.below.size id none (LocalsIdentity.ofAllocationToken 0),
          refLocalLayoutForTy rp.types ty⟩ st =
      .error (.stack (.localExpectedLive id)) st := by
  intro st
  have h_sz : (refLocalLayoutForTy rp.types ty).layout.isSized = true :=
    refLayoutDataForTy_isSized ty
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm
  have h_go := mkGenSimFrame_getLocalOperand_dead rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache id ty b h_ty h_sl h_c
  have h_fi := placeHooks_frameIndex_ok rp ctx rbody blockIdx stmtIdx bodyLocals
    slots cache mem ctrl cm
  have h_as :
      Miri.Interpreter.asMplaceOrMutableLocal
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place c
        ⟨.local ctx.below.size id none (LocalsIdentity.ofAllocationToken 0),
          refLocalLayoutForTy rp.types ty⟩ st =
      .error (.stack (.localExpectedLive id)) st := by
    dsimp only [Miri.Interpreter.asMplaceOrMutableLocal, Option.isSome]
    rw [ite_false_eq, Miri.Interpreter.requireCurrent_eq]
    dsimp only [bind, Bind.bind, pure, Pure.pure]
    rw [eStateM_bind_assoc, eStateM_bind_ok h_fi, bne_self_eq_false]
    simp only [Bool.false_eq_true, ite_false]
    rw [eStateM_bind_pure]
    have h_da : (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.debugAssertions = false := rfl
    rw [Miri.Interpreter.checkLocalIdentity_debugOff _ _ h_da]
    dsimp only [pure, Pure.pure]
    rw [eStateM_bind_pure]
    simp only [h_da, Bool.false_eq_true, ite_false]
    have h_gf : (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.getFrame st =
        .ok (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache) st := h_cf
    rw [eStateM_bind_ok h_gf, h_go]; rfl
  dsimp only [Miri.Interpreter.writePlaceImmediateNoValidate, bind, Bind.bind]
  simp only [h_sz, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [eStateM_bind_err h_as]

private theorem writePlaceImmediateNoValidate_local_live (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots slots' : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (ty : MirTy) (optVal optVal' : Option Val)
    (b : Bool)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some (.immediate optVal))
    (h_c : MirSemantics.getElem? cache id = some b)
    (h_set : MirSemantics.setElem? slots id (.immediate optVal') = some slots') :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    Miri.Interpreter.writePlaceImmediateNoValidate
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
        c (optValToMiriImm ty optVal')
        ⟨.local ctx.below.size id none (LocalsIdentity.ofAllocationToken 0),
          refLocalLayoutForTy rp.types ty⟩ st =
      .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache
        mem ctrl cm) := by
  intro st
  have h_sz : (refLocalLayoutForTy rp.types ty).layout.isSized = true :=
    refLayoutDataForTy_isSized ty
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm
  have h_go := mkGenSimFrame_getLocalOperand_live rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache id ty optVal b h_ty h_sl h_c
  have h_so := mkGenSimFrame_setLocalOperand_some rp ctx rbody blockIdx stmtIdx
    bodyLocals slots slots' cache id ty optVal optVal' b h_ty h_sl h_c h_set
  have h_set_fr := setCurrentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots slots' cache cache mem ctrl cm
  have h_fi := placeHooks_frameIndex_ok rp ctx rbody blockIdx stmtIdx bodyLocals
    slots cache mem ctrl cm
  have h_as :
      Miri.Interpreter.asMplaceOrMutableLocal
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place c
        ⟨.local ctx.below.size id none (LocalsIdentity.ofAllocationToken 0),
          refLocalLayoutForTy rp.types ty⟩ st =
      .ok (.immediateLocal id (refLocalLayoutForTy rp.types ty)) st := by
    dsimp only [Miri.Interpreter.asMplaceOrMutableLocal, Option.isSome]
    rw [ite_false_eq, Miri.Interpreter.requireCurrent_eq]
    dsimp only [bind, Bind.bind, pure, Pure.pure]
    rw [eStateM_bind_assoc, eStateM_bind_ok h_fi, bne_self_eq_false]
    simp only [Bool.false_eq_true, ite_false]
    rw [eStateM_bind_pure]
    have h_da : (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.debugAssertions = false := rfl
    rw [Miri.Interpreter.checkLocalIdentity_debugOff _ _ h_da]
    dsimp only [pure, Pure.pure]
    rw [eStateM_bind_pure]
    simp only [h_da, Bool.false_eq_true, ite_false]
    have h_gf : (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.getFrame st =
        .ok (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache) st := h_cf
    rw [eStateM_bind_ok h_gf, h_go]; rfl
  dsimp only [Miri.Interpreter.writePlaceImmediateNoValidate, bind, Bind.bind]
  simp only [h_sz, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [eStateM_bind_ok h_as]
  dsimp only
  have h_wl :
      (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.writeLocalImmediate
        c id (refLocalLayoutForTy rp.types ty) (optValToMiriImm ty optVal') st =
      Miri.Interpreter.placeWriteLocalImmediate
        Miri.Interpreter.MachineHooks.currentFrame
        Miri.Interpreter.MachineHooks.setCurrentFrame
        (EStateM.pure false)
        Miri.Interpreter.MachineHooks.afterLocalWrite
        (fun _ _ => EStateM.pure ())
        id (refLocalLayoutForTy rp.types ty) (optValToMiriImm ty optVal') st := rfl
  rw [h_wl]
  dsimp only [Miri.Interpreter.placeWriteLocalImmediate, bind, Bind.bind, pure, Pure.pure]
  simp only [h_sz, Bool.not_true, Bool.false_eq_true, ite_false]
  rw [eStateM_bind_ok h_cf, h_go]
  change (EStateM.bind (EStateM.pure _) _ st) = _
  rw [eStateM_bind_pure]
  dsimp only
  rw [h_so]
  change (EStateM.bind (EStateM.pure _) _ st) = _
  rw [eStateM_bind_pure]
  rw [eStateM_bind_ok h_set_fr, eStateM_bind_pure]
  rw [ite_false_eq, eStateM_bind_ok (afterLocalWrite_mkGenSimState rp ctx rbody blockIdx
    stmtIdx bodyLocals slots' cache mem ctrl cm id false)]
  rfl

private theorem writePlaceImmediate_local_ok (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots slots' : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (ty : MirTy) (optVal : Option Val) (v : Val)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some (.immediate optVal))
    (h_c : MirSemantics.getElem? cache id = some true)
    (h_set : MirSemantics.setElem? slots id (.immediate (some v)) = some slots')
    (h_cv : checkVal v ty = true)
    (h_res : resolveTy rp.types (tyIdFor rp.types ty) = some ty) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    let st' := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache
      mem ctrl cm
    Miri.Interpreter.writePlaceImmediate
        (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
        c (valToMiriImmediate ty v)
        ⟨.local ctx.below.size id none (LocalsIdentity.ofAllocationToken 0),
          refLocalLayoutForTy rp.types ty⟩ st =
      .ok () st' := by
  intro st st'
  have h_nv := writePlaceImmediateNoValidate_local_live rp c ctx rbody
    blockIdx stmtIdx bodyLocals slots slots' cache mem ctrl cm id ty
    optVal (some v) true h_ty h_sl h_c h_set
  have h_ev :
      (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.enforceValidity
        c (refLocalLayoutForTy rp.types ty) st' = .ok true st' := rfl
  have h_v :
      (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place.validate
        c ⟨.local ctx.below.size id none (LocalsIdentity.ofAllocationToken 0),
          refLocalLayoutForTy rp.types ty⟩ st' =
      Miri.Interpreter.ValidityVisitor.validatePlace
        (Miri.Interpreter.TypedMachineBindings.bindValidity
          (refValidityHooks rp.types) refRetagHooks 8)
        c 8 ⟨.local ctx.below.size id none (LocalsIdentity.ofAllocationToken 0),
          refLocalLayoutForTy rp.types ty⟩ false true st' := rfl
  have h_sl' : MirSemantics.getElem? slots' id = some (.immediate (some v)) := by
    have h_aux : ∀ (xs xs' : List LocalSlot) (i : Nat) (x : LocalSlot),
        MirSemantics.setElem? xs i x = some xs' →
        MirSemantics.getElem? xs' i = some x := by
      intro xs
      induction xs with
      | nil => intro xs' i x h; cases h
      | cons hd tl ih =>
        intro xs' i x h
        cases i with
        | zero => injection h with hx; subst hx; rfl
        | succ j =>
          dsimp only [MirSemantics.setElem?] at h
          cases h_r : MirSemantics.setElem? tl j x with
          | none => rw [h_r] at h; cases h
          | some tl' =>
            rw [h_r] at h; injection h with hx; subst hx
            exact ih tl' j x h_r
    exact h_aux slots slots' id (.immediate (some v)) h_set
  have h_curr' : st'.stack.currentFrame? =
      some (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache) := by
    dsimp only [st', mkGenSimState, mkRefMiriStackState]
    exact stack_currentFrame?_push _ _
  have h_fidx' : st'.stack.frameIndex = .ok ctx.below.size := by
    dsimp only [st', mkGenSimState, mkRefMiriStackState]
    exact stack_frameIndex_push _ _
  have h_val := validatePlace_local_ok rp.types c ctx.below.size id ty v
    (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache) st'
    h_curr' h_fidx' rfl rfl
    (mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx bodyLocals slots'
      cache id ty (.immediate (some v)) true h_ty h_sl' h_c)
    h_cv h_res
  dsimp only [optValToMiriImm] at h_nv
  dsimp only [Miri.Interpreter.writePlaceImmediate, bind, Bind.bind, EStateM.bind]
  rw [h_nv]
  dsimp only [bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure]
  rw [h_ev]
  dsimp only [bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure]
  simp only [ite_true]
  rw [h_v]
  exact h_val

private theorem copyRuntimePlace_imm_to_local_gen (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (amem : MemoryState)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (dstId : LocalId) (srcTy dstTy : MirTy)
    (optVal : Option Val) (dstSlot : LocalSlot) (allowTransmute : Bool)
    (h_dst_ty : MirSemantics.getElem? bodyLocals dstId = some dstTy)
    (h_dst_sl : MirSemantics.getElem? slots dstId = some dstSlot)
    (h_dst_c : MirSemantics.getElem? cache dstId = some true)
    (h_src_res : resolveTy rp.types (tyIdFor rp.types srcTy) = some srcTy)
    (h_dst_res : resolveTy rp.types (tyIdFor rp.types dstTy) = some dstTy)
    (h_dst_supp : isSupportedScalarOrUnitTy dstTy = true)
    (h_inv : SlotsMatchTys bodyLocals slots)
    (h_sm : SlotMatchesTy srcTy (.immediate optVal))
    (h_compat : allowTransmute = false ∨ MirTy.beq srcTy dstTy = true) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    let h := refExecCfg rp
    let res := Miri.Interpreter.copyRuntimePlace
      (Miri.Interpreter.ExecutionMachine.projectionHooks h).place h.copy c
      ⟨.immediate (optValToMiriImm srcTy optVal), refLocalLayoutForTy rp.types srcTy⟩
      ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
        refLocalLayoutForTy rp.types dstTy⟩ allowTransmute st
    if !(MirTy.beq srcTy dstTy) then
      ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some .unsupported
    else
      match optVal with
      | none =>
        ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some .undefined
      | some v =>
        match writePlace slots amem dstId dstTy v with
        | .error k =>
          ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
        | .ok (slots', _) =>
          res = .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals
            slots' cache mem ctrl cm) := by
  intro st h res
  have h_compat_eq :
      h.copy.compatible (refLocalLayoutForTy rp.types srcTy)
        (refLocalLayoutForTy rp.types dstTy) =
        .ok (MirTy.beq srcTy dstTy) := by
    dsimp only [h, refExecCfg, Miri.Interpreter.ExecutionMachine.withValidation,
      Miri.Interpreter.TypedMachineBindings.bindValidation,
      refExecutionConfig, refPlaceCopyHooks, refLocalLayoutForTy]
    cases h_b : MirTy.beq srcTy dstTy with
    | true =>
      have h_eq := MirTy.eq_of_beq h_b
      subst h_eq
      rw [beq_self_eq_true]
    | false =>
      cases h_tid : (tyIdFor rp.types srcTy == tyIdFor rp.types dstTy) with
      | false => rfl
      | true =>
        have h_eq := (tyIdFor_eq_iff_of_resolve h_src_res h_dst_res).mp (eq_of_beq h_tid)
        subst h_eq
        rw [MirTy.beq_refl] at h_b
        cases h_b
  cases h_ty_eq : MirTy.beq srcTy dstTy with
  | false =>
    cases h_compat with
    | inr h_t => rw [h_t] at h_ty_eq; cases h_ty_eq
    | inl h_fa =>
      subst h_fa
      rw [h_ty_eq] at h_compat_eq
      dsimp only [Bool.not, ite_true_eq]
      have h_err : res = .error (.invalidProgram "copy type mismatch") st := by
        dsimp only [res, Miri.Interpreter.copyRuntimePlace,
          Miri.Interpreter.copyRuntimePlaceNoValidate, bind, Bind.bind]
        rw [h_compat_eq]
        rfl
      exact ⟨_, _, h_err, rfl⟩
  | true =>
    have h_st_eq := MirTy.eq_of_beq h_ty_eq
    subst h_st_eq
    rw [h_ty_eq] at h_compat_eq
    dsimp only [Bool.not, ite_false_eq]
    have h_sz := refLayoutDataForTy_isSized srcTy
    have h_take : Miri.Interpreter.PlaceMachine.takePendingMoveDeinit true st = .ok false st := rfl
    have h_rr : Miri.Interpreter.PlaceMachine.readRaw refAccessConfig
        ⟨.immediate (optValToMiriImm srcTy optVal), refLocalLayoutForTy rp.types srcTy⟩ st =
        .ok (.immediate ⟨optValToMiriImm srcTy optVal,
          localMemoryLayout (refLocalLayoutForTy rp.types srcTy)⟩) st := rfl
    have h_nv_eq :
        Miri.Interpreter.copyRuntimePlaceNoValidate
          (Miri.Interpreter.ExecutionMachine.projectionHooks h).place h.copy c
          ⟨.immediate (optValToMiriImm srcTy optVal), refLocalLayoutForTy rp.types srcTy⟩
          ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
            refLocalLayoutForTy rp.types srcTy⟩ allowTransmute st =
        Miri.Interpreter.writePlaceImmediateNoValidate
          (Miri.Interpreter.ExecutionMachine.projectionHooks h).place c
          (optValToMiriImm srcTy optVal)
          ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
            refLocalLayoutForTy rp.types srcTy⟩ st := by
      dsimp only [Miri.Interpreter.copyRuntimePlaceNoValidate,
        Miri.Interpreter.ExecutionMachine.projectionHooks, bind, Bind.bind]
      rw [h_compat_eq]
      change (EStateM.bind (EStateM.pure true) _ st) = _
      rw [eStateM_bind_pure]
      simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
      let ⟨pb, h_pad⟩ := refHasPadding_ok rp.types srcTy
      have h_pad' : h.copy.hasPadding (refLocalLayoutForTy rp.types srcTy) =
          .ok pb := h_pad
      rw [h_pad']
      change (EStateM.bind (EStateM.pure pb) _ st) = _
      rw [eStateM_bind_pure]
      change (EStateM.bind
        (Miri.Interpreter.PlaceMachine.takePendingMoveDeinit true) _ st) = _
      rw [eStateM_bind_ok h_take]
      have h_sz' : (refLocalLayoutForTy rp.types srcTy).layout.isSized = true :=
        h_sz
      cases pb with
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        change (EStateM.bind
          (Miri.Interpreter.PlaceMachine.readRaw refAccessConfig _) _ st) = _
        rw [eStateM_bind_ok h_rr]
        simp only [h_sz', bne_self_eq_false, Bool.false_eq_true, ite_false,
          ite_true]
        rfl
      | true =>
        rw [ite_true_eq]
        change (EStateM.bind (EStateM.pure (ImmediateOrPlace.immediate
          ⟨optValToMiriImm srcTy optVal,
            localMemoryLayout (refLocalLayoutForTy rp.types srcTy)⟩)) _ st) = _
        rw [eStateM_bind_pure]
        simp only [h_sz', bne_self_eq_false, Bool.false_eq_true, ite_false,
          ite_true]
        rfl
    cases dstSlot with
    | dead =>
      have h_dead := writePlaceImmediateNoValidate_local_dead rp c ctx rbody
        blockIdx stmtIdx bodyLocals slots cache mem ctrl cm dstId srcTy true
        (optValToMiriImm srcTy optVal) h_dst_ty h_dst_sl h_dst_c
      have h_res_dead : res = .error (.stack (.localExpectedLive dstId)) st := by
        dsimp only [res, Miri.Interpreter.copyRuntimePlace, bind, Bind.bind, EStateM.bind]
        rw [h_nv_eq, h_dead]
      cases optVal with
      | none => exact ⟨_, _, h_res_dead, rfl⟩
      | some v =>
        dsimp only [writePlace]
        rw [h_sm, ite_not_true_eq, h_dst_sl]
        exact ⟨_, _, h_res_dead, rfl⟩
    | indirect _ =>
      exact False.elim (SlotsMatchTys.not_indirect h_inv h_dst_ty h_dst_sl)
    | partialTuple _ =>
      exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_dst_ty h_dst_sl)
    | movedEnumDiscr _ =>
      exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_dst_ty h_dst_sl)
    | immediate dstOpt =>
      let ⟨slots', h_set⟩ := mirSetElem?_some_of_lt slots dstId (.immediate optVal)
        (mirGetElem?_lt_of_some h_dst_sl)
      have h_nv_ok := writePlaceImmediateNoValidate_local_live rp c ctx rbody
        blockIdx stmtIdx bodyLocals slots slots' cache mem ctrl cm dstId srcTy
        dstOpt optVal true h_dst_ty h_dst_sl h_dst_c h_set
      let st' := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots'
        cache mem ctrl cm
      have h_ev :
          (Miri.Interpreter.ExecutionMachine.projectionHooks h).place.enforceValidity
            c (refLocalLayoutForTy rp.types srcTy) st' = .ok true st' := rfl
      have h_v :
          (Miri.Interpreter.ExecutionMachine.projectionHooks h).place.validate
            c ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
              refLocalLayoutForTy rp.types srcTy⟩ st' =
          Miri.Interpreter.ValidityVisitor.validatePlace
            (Miri.Interpreter.TypedMachineBindings.bindValidity
              (refValidityHooks rp.types) refRetagHooks 8)
            c 8 ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
              refLocalLayoutForTy rp.types srcTy⟩ false true st' := rfl
      have h_sl' : MirSemantics.getElem? slots' dstId = some (.immediate optVal) := by
        have h_aux : ∀ (xs xs' : List LocalSlot) (i : Nat) (x : LocalSlot),
            MirSemantics.setElem? xs i x = some xs' →
            MirSemantics.getElem? xs' i = some x := by
          intro xs
          induction xs with
          | nil => intro xs' i x h; cases h
          | cons hd tl ih =>
            intro xs' i x h
            cases i with
            | zero => injection h with hx; subst hx; rfl
            | succ j =>
              dsimp only [MirSemantics.setElem?] at h
              cases h_r : MirSemantics.setElem? tl j x with
              | none => rw [h_r] at h; cases h
              | some tl' =>
                rw [h_r] at h; injection h with hx; subst hx
                exact ih tl' j x h_r
        exact h_aux slots slots' dstId (.immediate optVal) h_set
      have h_res_val :
          res =
            Miri.Interpreter.ValidityVisitor.validatePlace
              (Miri.Interpreter.TypedMachineBindings.bindValidity
                (refValidityHooks rp.types) refRetagHooks 8)
              c 8 ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
                refLocalLayoutForTy rp.types srcTy⟩ false true st' := by
        dsimp only [res, Miri.Interpreter.copyRuntimePlace, bind, Bind.bind, EStateM.bind]
        rw [h_nv_eq, h_nv_ok]
        dsimp only [bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure]
        rw [h_ev]
        dsimp only [bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure]
        simp only [ite_true]
        rw [bne_self_eq_false, ite_false_eq, h_v]
      have h_curr' : st'.stack.currentFrame? =
          some (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache) := by
        dsimp only [st', mkGenSimState, mkRefMiriStackState]
        exact stack_currentFrame?_push _ _
      have h_fidx' : st'.stack.frameIndex = .ok ctx.below.size := by
        dsimp only [st', mkGenSimState, mkRefMiriStackState]
        exact stack_frameIndex_push _ _
      cases optVal with
      | none =>
        let ⟨msg, st'', h_ub⟩ := validatePlace_local_uninit_ub rp.types c
          ctx.below.size dstId srcTy
          (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache) st'
          h_curr' h_fidx' rfl
          (mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx bodyLocals slots'
            cache dstId srcTy (.immediate none) true h_dst_ty h_sl' h_dst_c)
          h_sm h_dst_supp h_dst_res
        exact ⟨_, _, h_res_val.trans h_ub, rfl⟩
      | some v =>
        dsimp only [writePlace]
        rw [h_sm, ite_not_true_eq, h_dst_sl, h_set]
        have h_ok := validatePlace_local_ok rp.types c ctx.below.size dstId srcTy v
          (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots' cache) st'
          h_curr' h_fidx' rfl rfl
          (mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx bodyLocals slots'
            cache dstId srcTy (.immediate (some v)) true h_dst_ty h_sl' h_dst_c)
          h_sm h_dst_res
        exact h_res_val.trans h_ok

theorem copyRuntimePlace_imm_to_local (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (amem : MemoryState)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (dstId : LocalId) (srcTy dstTy : MirTy)
    (optVal : Option Val) (dstSlot : LocalSlot)
    (h_dst_ty : MirSemantics.getElem? bodyLocals dstId = some dstTy)
    (h_dst_sl : MirSemantics.getElem? slots dstId = some dstSlot)
    (h_dst_c : MirSemantics.getElem? cache dstId = some true)
    (h_src_res : resolveTy rp.types (tyIdFor rp.types srcTy) = some srcTy)
    (h_dst_res : resolveTy rp.types (tyIdFor rp.types dstTy) = some dstTy)
    (h_dst_supp : isSupportedScalarOrUnitTy dstTy = true)
    (h_inv : SlotsMatchTys bodyLocals slots)
    (h_sm : SlotMatchesTy srcTy (.immediate optVal)) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    let h := refExecCfg rp
    let res := Miri.Interpreter.copyRuntimePlace
      (Miri.Interpreter.ExecutionMachine.projectionHooks h).place h.copy c
      ⟨.immediate (optValToMiriImm srcTy optVal), refLocalLayoutForTy rp.types srcTy⟩
      ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
        refLocalLayoutForTy rp.types dstTy⟩ false st
    if !(MirTy.beq srcTy dstTy) then
      ∃ err st', res = .error err st' ∧
        stepErrorFaultKind err = some .unsupported
    else
      match optVal with
      | none =>
        ∃ err st', res = .error err st' ∧
          stepErrorFaultKind err = some .undefined
      | some v =>
        match writePlace slots amem dstId dstTy v with
        | .error k =>
          ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
        | .ok (slots', _) =>
          res = .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals
            slots' cache mem ctrl cm) :=
  copyRuntimePlace_imm_to_local_gen rp c ctx rbody blockIdx stmtIdx bodyLocals
    slots cache amem mem ctrl cm dstId srcTy dstTy optVal dstSlot false
    h_dst_ty h_dst_sl h_dst_c h_src_res h_dst_res h_dst_supp h_inv h_sm
    (Or.inl rfl)

theorem copyRuntimePlace_imm_to_local_transmute (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (amem : MemoryState)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (dstId : LocalId) (srcTy dstTy : MirTy)
    (optVal : Option Val) (dstSlot : LocalSlot)
    (h_dst_ty : MirSemantics.getElem? bodyLocals dstId = some dstTy)
    (h_dst_sl : MirSemantics.getElem? slots dstId = some dstSlot)
    (h_dst_c : MirSemantics.getElem? cache dstId = some true)
    (h_src_res : resolveTy rp.types (tyIdFor rp.types srcTy) = some srcTy)
    (h_dst_res : resolveTy rp.types (tyIdFor rp.types dstTy) = some dstTy)
    (h_dst_supp : isSupportedScalarOrUnitTy dstTy = true)
    (h_inv : SlotsMatchTys bodyLocals slots)
    (h_sm : SlotMatchesTy srcTy (.immediate optVal))
    (h_eq_ty : MirTy.beq srcTy dstTy = true) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    let h := refExecCfg rp
    let res := Miri.Interpreter.copyRuntimePlace
      (Miri.Interpreter.ExecutionMachine.projectionHooks h).place h.copy c
      ⟨.immediate (optValToMiriImm srcTy optVal), refLocalLayoutForTy rp.types srcTy⟩
      ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
        refLocalLayoutForTy rp.types dstTy⟩ true st
    match optVal with
    | none =>
      ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some .undefined
    | some v =>
      match writePlace slots amem dstId dstTy v with
      | .error k =>
        ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
      | .ok (slots', _) =>
        res = .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals
          slots' cache mem ctrl cm) := by
  have h := copyRuntimePlace_imm_to_local_gen rp c ctx rbody blockIdx stmtIdx
    bodyLocals slots cache amem mem ctrl cm dstId srcTy dstTy optVal dstSlot
    true h_dst_ty h_dst_sl h_dst_c h_src_res h_dst_res h_dst_supp h_inv h_sm
    (Or.inr h_eq_ty)
  dsimp only at h
  dsimp only
  rw [h_eq_ty] at h
  exact h

namespace RvalueStepInternal
/-- Write a validated primitive/discriminant value `v` of type `resTy` into
destination local `dstId` of type `dstTy`, matching `assertRvalueLayout` +
`writePlaceImmediate` against `writePlace`. -/
theorem assertAndWrite_local_eq (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (amem : MemoryState)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (dstId : LocalId) (resTy dstTy : MirTy) (v : Val)
    (dstSlot : LocalSlot)
    (h_dst_ty : MirSemantics.getElem? bodyLocals dstId = some dstTy)
    (h_dst_sl : MirSemantics.getElem? slots dstId = some dstSlot)
    (h_dst_c : MirSemantics.getElem? cache dstId = some true)
    (h_dst_res : resolveTy rp.types (tyIdFor rp.types dstTy) = some dstTy)
    (h_inv : SlotsMatchTys bodyLocals slots)
    (h_cv : checkVal v resTy = true) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
      mem ctrl cm
    let res :=
      if (refLocalLayoutForTy rp.types resTy == refLocalLayoutForTy rp.types dstTy) then
        Miri.Interpreter.writePlaceImmediate
          (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
          c (valToMiriImmediate resTy v)
          ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
            refLocalLayoutForTy rp.types dstTy⟩ st
      else
        .error (.invalidProgram "rvalue result layout mismatch") st
    match writePlace slots amem dstId dstTy v with
    | .error k =>
      ∃ err st', res = .error err st' ∧ stepErrorFaultKind err = some k
    | .ok (slots', _) =>
      res = .ok () (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots'
        cache mem ctrl cm) := by
  intro st res
  have h_cv_iff : checkVal v dstTy = MirTy.beq resTy dstTy := by
    have h_vty : v.ty? = some resTy := by
      dsimp only [checkVal] at h_cv
      cases h_t : v.ty? with
      | none => rw [h_t] at h_cv; cases h_cv
      | some t =>
        rw [h_t] at h_cv
        have h_eq := MirTy.eq_of_beq h_cv
        subst h_eq
        rfl
    dsimp only [checkVal]
    rw [h_vty]
  have h_lay_eq :
      (refLocalLayoutForTy rp.types resTy == refLocalLayoutForTy rp.types dstTy) =
        MirTy.beq resTy dstTy := by
    cases h_b : MirTy.beq resTy dstTy with
    | true =>
      have h_eq := MirTy.eq_of_beq h_b
      subst h_eq
      exact beq_self_eq_true _
    | false =>
      cases h_l : (refLocalLayoutForTy rp.types resTy == refLocalLayoutForTy rp.types dstTy) with
      | false => rfl
      | true =>
        have h_le := eq_of_beq h_l
        have h_tid : tyIdFor rp.types resTy = tyIdFor rp.types dstTy :=
          congrArg Miri.ABI.TyAndLayout.ty h_le
        have h_r : resolveTy rp.types (tyIdFor rp.types resTy) = some dstTy := by
          rw [h_tid]; exact h_dst_res
        have h_eq : dstTy = resTy := resolveTy_tyIdFor_some_eq h_r
        subst h_eq
        rw [MirTy.beq_refl] at h_b
        cases h_b
  dsimp only [writePlace, res]
  rw [h_cv_iff, h_lay_eq]
  cases h_b : MirTy.beq resTy dstTy with
  | false => exact ⟨_, _, rfl, rfl⟩
  | true =>
    have h_eq := MirTy.eq_of_beq h_b
    subst h_eq
    dsimp only [ite_true_eq, ite_not_true_eq]
    rw [h_dst_sl]
    cases dstSlot with
    | dead =>
      have h_dead := writePlaceImmediateNoValidate_local_dead rp c ctx rbody
        blockIdx stmtIdx bodyLocals slots cache mem ctrl cm dstId resTy true
        (valToMiriImmediate resTy v) h_dst_ty h_dst_sl h_dst_c
      have h_err :
          Miri.Interpreter.writePlaceImmediate
            (Miri.Interpreter.ExecutionMachine.projectionHooks (refExecCfg rp)).place
            c (valToMiriImmediate resTy v)
            ⟨.local ctx.below.size dstId none (LocalsIdentity.ofAllocationToken 0),
              refLocalLayoutForTy rp.types resTy⟩ st =
          .error (.stack (.localExpectedLive dstId)) st := by
        dsimp only [Miri.Interpreter.writePlaceImmediate, bind, Bind.bind, EStateM.bind]
        rw [h_dead]
      exact ⟨_, _, h_err, rfl⟩
    | indirect _ =>
      exact False.elim (SlotsMatchTys.not_indirect h_inv h_dst_ty h_dst_sl)
    | partialTuple _ =>
      exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_dst_ty h_dst_sl)
    | movedEnumDiscr _ =>
      exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_dst_ty h_dst_sl)
    | immediate optVal =>
      let ⟨slots', h_set⟩ := mirSetElem?_some_of_lt slots dstId (.immediate (some v))
        (mirGetElem?_lt_of_some h_dst_sl)
      rw [h_set]
      exact writePlaceImmediate_local_ok rp c ctx rbody blockIdx stmtIdx
        bodyLocals slots slots' cache mem ctrl cm dstId resTy optVal v
        h_dst_ty h_dst_sl h_dst_c h_set h_cv h_dst_res
end RvalueStepInternal

end Anneal.MirCorrespondence
