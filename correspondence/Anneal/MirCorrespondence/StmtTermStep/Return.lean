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
import Anneal.MirCorrespondence.StmtTermStep.Helpers

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Miri.ABI Miri.Memory Miri.Interpreter
open StmtTermStepInternal

/-!
# Frame Return and Non-Root Return Correspondence
(`Anneal.MirCorrespondence.StmtTermStep.Return`)

Local-place operand projection, frame pop, `returnFromCurrentFrame_ref_eq`,
and non-root caller return simulation (`nonRootReturn_ref_eq`).
-/

namespace StmtTermStepInternal
theorem placeMachine_localToOp_live (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (ty : MirTy) (optVal : Option Val)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some (.immediate optVal)) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
      cache mem ctrl cm
    Miri.Interpreter.PlaceMachine.localToOp (refExecCfg rp).compiler c id st =
      .ok ⟨.immediate (optValToMiriImm ty optVal),
        refLocalLayoutForTy rp.types ty⟩
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
          (cacheTouch cache id) mem ctrl cm) := by
  intro st
  let ⟨b, h_c⟩ := getElem?_some_of_length_eq h_c_len.symm h_ty
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm
  have h_gl := mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache id ty (.immediate optVal) b h_ty h_sl h_c
  have h_c' := getElem?_cacheTouch_self h_c
  have h_cf' := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots (cacheTouch cache id) mem ctrl cm
  have h_go' := mkGenSimFrame_getLocalOperand_live rp ctx rbody blockIdx stmtIdx
    bodyLocals slots (cacheTouch cache id) id ty optVal true h_ty h_sl h_c'
  have h_sz : (refLocalLayoutForTy rp.types ty).layout.isSized = true :=
    refLayoutDataForTy_isSized ty
  cases b with
  | true =>
    rw [cacheTouch_eq_self_of_true h_c] at h_cf'
    rw [cacheTouch_eq_self_of_true h_c] at h_go'
    rw [cacheTouch_eq_self_of_true h_c]
    have h_ll :
        Miri.Interpreter.PlaceMachine.layoutLocal (refExecCfg rp).compiler c id st =
          .ok (refLocalLayoutForTy rp.types ty) st := by
      dsimp only [Miri.Interpreter.PlaceMachine.layoutLocal, bind, Bind.bind,
        pure, Pure.pure]
      rw [eStateM_bind_ok h_cf, h_gl]
      rfl
    dsimp only [Miri.Interpreter.PlaceMachine.localToOp,
      Miri.Interpreter.PlaceMachine.localToOpCore, bind, Bind.bind, pure, Pure.pure]
    rw [eStateM_bind_ok h_ll, eStateM_bind_ok h_cf, h_go']
    dsimp only
    change EStateM.bind (EStateM.pure _) _ _ = _
    rw [eStateM_bind_pure]
    simp only [h_sz, Bool.not_true, Bool.false_eq_true, ite_false]
    have h_vip : (refExecCfg rp).compiler.validationInProgress st = .ok false st := rfl
    rw [eStateM_bind_ok h_vip]
    rw [ite_false_eq, eStateM_bind_ok (afterLocalRead_mkGenSimState rp ctx rbody
      blockIdx stmtIdx bodyLocals slots cache mem ctrl cm id)]
    rfl
  | false =>
    have h_st_cf : st.stack.currentFrame? =
        some (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache) :=
      stack_currentFrame?_push _ _
    have h_rl : (refExecCfg rp).compiler.layout c id st =
        .ok (refLocalLayoutForTy rp.types ty) st := by
      dsimp only [refExecCfg, Miri.Interpreter.ExecutionMachine.withValidation,
        refExecutionConfig, refCompilerHooks,
        Miri.Interpreter.TypedMachineBindings.bindValidation,
        refBaseCompilerHooks]
      rw [h_st_cf]
      dsimp only
      let ⟨tid, h_rloc, h_ts⟩ := decodeLocalTys_mirGetElem? h_locs h_ty
      let ⟨h_can, _, h_res⟩ := canonicalTyId_of_some h_ts
      have h_m : MirSemantics.getElem? (rbody.locals.map (canonicalTyId rp.types)) id =
          some (canonicalTyId rp.types tid) := by
        rw [mirGetElem?_map, h_rloc]; rfl
      dsimp only [mkGenSimFrame, toMiriBody]
      rw [array_getElem?_eq_mirGetElem?, h_m, h_can]
      dsimp only
      rw [h_can] at h_res
      rw [refLayoutOfTyId_tyIdFor_of_resolve h_res]
    have h_gc := mkGenSimFrame_getOrCacheLocalLayout_some rp ctx rbody blockIdx
      stmtIdx bodyLocals slots cache id ty (.immediate optVal) false
      (refLocalLayoutForTy rp.types ty) h_ty h_sl h_c (fun _ => rfl)
    have h_set := setCurrentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
      bodyLocals slots slots cache (cacheTouch cache id) mem ctrl cm
    let st' := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
      (cacheTouch cache id) mem ctrl cm
    have h_ll :
        Miri.Interpreter.PlaceMachine.layoutLocal (refExecCfg rp).compiler c id st =
          .ok (refLocalLayoutForTy rp.types ty) st' := by
      dsimp only [Miri.Interpreter.PlaceMachine.layoutLocal, bind, Bind.bind,
        pure, Pure.pure]
      rw [eStateM_bind_ok h_cf, h_gl]
      dsimp only [refLocalStateOfSlotWithCache]
      rw [ite_false_eq]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      dsimp only
      rw [eStateM_bind_ok h_rl, eStateM_bind_ok h_cf, h_gc]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure, eStateM_bind_ok h_set]
      rfl
    dsimp only [Miri.Interpreter.PlaceMachine.localToOp,
      Miri.Interpreter.PlaceMachine.localToOpCore, bind, Bind.bind, pure, Pure.pure]
    rw [eStateM_bind_ok h_ll, eStateM_bind_ok h_cf', h_go']
    dsimp only
    change EStateM.bind (EStateM.pure _) _ _ = _
    rw [eStateM_bind_pure]
    simp only [h_sz, Bool.not_true, Bool.false_eq_true, ite_false]
    have h_vip : (refExecCfg rp).compiler.validationInProgress st' = .ok false st' := rfl
    rw [eStateM_bind_ok h_vip]
    rw [ite_false_eq, eStateM_bind_ok (afterLocalRead_mkGenSimState rp ctx rbody
      blockIdx stmtIdx bodyLocals slots (cacheTouch cache id) mem ctrl cm id)]
    rfl
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem placeMachine_localToOp_dead (rp : RefProg) (c : Choice)
    (ctx : SimFrameCtx) (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (id : LocalId) (ty : MirTy)
    (h_locs : decodeLocalTys rp.types rbody.locals = some bodyLocals)
    (h_c_len : cache.length = bodyLocals.length)
    (h_ty : MirSemantics.getElem? bodyLocals id = some ty)
    (h_sl : MirSemantics.getElem? slots id = some .dead) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
      cache mem ctrl cm
    ∃ st',
      Miri.Interpreter.PlaceMachine.localToOp (refExecCfg rp).compiler c id st =
        .error (.stack (.localExpectedLive id)) st' := by
  intro st
  let ⟨b, h_c⟩ := getElem?_some_of_length_eq h_c_len.symm h_ty
  have h_cf := currentFrame_mkGenSimState rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache mem ctrl cm
  have h_gl := mkGenSimFrame_getLocal_some rp ctx rbody blockIdx stmtIdx
    bodyLocals slots cache id ty .dead b h_ty h_sl h_c
  cases b with
  | true =>
    have h_go := mkGenSimFrame_getLocalOperand_dead rp ctx rbody blockIdx stmtIdx
      bodyLocals slots cache id ty true h_ty h_sl h_c
    have h_ll :
        Miri.Interpreter.PlaceMachine.layoutLocal (refExecCfg rp).compiler c id st =
          .ok (refLocalLayoutForTy rp.types ty) st := by
      dsimp only [Miri.Interpreter.PlaceMachine.layoutLocal, bind, Bind.bind,
        pure, Pure.pure]
      rw [eStateM_bind_ok h_cf, h_gl]
      rfl
    refine ⟨st, ?_⟩
    dsimp only [Miri.Interpreter.PlaceMachine.localToOp,
      Miri.Interpreter.PlaceMachine.localToOpCore, bind, Bind.bind, pure, Pure.pure]
    rw [eStateM_bind_ok h_ll, eStateM_bind_ok h_cf, h_go]
    rfl
  | false =>
    have h_st_cf : st.stack.currentFrame? =
        some (mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache) :=
      stack_currentFrame?_push _ _
    have h_rl : (refExecCfg rp).compiler.layout c id st =
        .ok (refLocalLayoutForTy rp.types ty) st := by
      dsimp only [refExecCfg, Miri.Interpreter.ExecutionMachine.withValidation,
        refExecutionConfig, refCompilerHooks,
        Miri.Interpreter.TypedMachineBindings.bindValidation,
        refBaseCompilerHooks]
      rw [h_st_cf]
      dsimp only
      let ⟨tid, h_rloc, h_ts⟩ := decodeLocalTys_mirGetElem? h_locs h_ty
      let ⟨h_can, _, h_res⟩ := canonicalTyId_of_some h_ts
      have h_m : MirSemantics.getElem? (rbody.locals.map (canonicalTyId rp.types)) id =
          some (canonicalTyId rp.types tid) := by
        rw [mirGetElem?_map, h_rloc]; rfl
      dsimp only [mkGenSimFrame, toMiriBody]
      rw [array_getElem?_eq_mirGetElem?, h_m, h_can]
      dsimp only
      rw [h_can] at h_res
      rw [refLayoutOfTyId_tyIdFor_of_resolve h_res]
    let ⟨fr', h_gc, h_go'⟩ := mkGenSimFrame_getOrCacheLocalLayout_dead rp ctx rbody
      blockIdx stmtIdx bodyLocals slots cache id ty false
      (refLocalLayoutForTy rp.types ty) h_ty h_sl h_c
    let st' := mkRefMiriStackState (ctx.below.push fr') ctx.topRel? mem ctrl cm
    have h_set' : Miri.Interpreter.MachineHooks.setCurrentFrame fr' st = .ok () st' := by
      dsimp only [Miri.Interpreter.MachineHooks.setCurrentFrame, get, getThe,
        MonadStateOf.get, set, MonadStateOf.set, EStateM.get, EStateM.set,
        st, st', mkGenSimState, mkRefMiriStackState, bind, Bind.bind, pure, Pure.pure,
        EStateM.bind, EStateM.pure]
      rw [array_isEmpty_push_false]
      simp only [Bool.false_eq_true, ite_false]
      rw [array_pop_push_eq]
      rfl
    have h_cf' : Miri.Interpreter.MachineHooks.currentFrame st' = .ok fr' st' := by
      dsimp only [Miri.Interpreter.MachineHooks.currentFrame, st', mkRefMiriStackState,
        bind, Bind.bind, EStateM.bind, pure, Pure.pure, EStateM.pure,
        get, getThe, MonadStateOf.get, EStateM.get]
      rw [stack_currentFrame?_push]
      rfl
    have h_ll :
        Miri.Interpreter.PlaceMachine.layoutLocal (refExecCfg rp).compiler c id st =
          .ok (refLocalLayoutForTy rp.types ty) st' := by
      dsimp only [Miri.Interpreter.PlaceMachine.layoutLocal, bind, Bind.bind,
        pure, Pure.pure]
      rw [eStateM_bind_ok h_cf, h_gl]
      dsimp only [refLocalStateOfSlotWithCache]
      rw [ite_false_eq]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure]
      dsimp only
      rw [eStateM_bind_ok h_rl, eStateM_bind_ok h_cf, h_gc]
      change (EStateM.bind (EStateM.pure _) _ st) = _
      rw [eStateM_bind_pure, eStateM_bind_ok h_set']
      rfl
    refine ⟨st', ?_⟩
    dsimp only [Miri.Interpreter.PlaceMachine.localToOp,
      Miri.Interpreter.PlaceMachine.localToOpCore, bind, Bind.bind, pure, Pure.pure]
    rw [eStateM_bind_ok h_ll, eStateM_bind_ok h_cf', h_go']
    rfl
end StmtTermStepInternal

private theorem computeTop_push_of_back {below : Array (Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra)}
    {fr bfr : Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra}
    (h_back : below.back? = some bfr)
    (h_rel : bfr.extra.userRelevance = 255) :
    Miri.Interpreter.FrameRelevance.computeTop ⟨below.push fr⟩ 1 =
      some (below.size - 1) := by
  have h_pos : 0 < below.size := by
    cases h_sz : below.size with
    | zero =>
      have h_b : below.back? = none := by
        dsimp only [Array.back?]
        rw [Array.getElem?_eq_none (by rw [h_sz]; exact Nat.zero_le _)]
      rw [h_b] at h_back; cases h_back
    | succ n => exact Nat.zero_lt_succ n
  have h_idx : below[below.size - 1]? = some bfr := by
    dsimp only [Array.back?] at h_back
    exact h_back
  have h_lt : below.size - 1 < below.size := Nat.sub_lt h_pos (Nat.zero_lt_succ 0)
  have h_frame_idx : (below.push fr)[below.size - 1]? = some bfr := by
    rw [Array.getElem?_push_lt h_lt, ← Array.getElem?_eq_getElem h_lt]
    exact h_idx
  have h_drop : ((List.range (below.push fr).size).reverse.drop 1) =
      (below.size - 1) :: (List.range (below.size - 1)).reverse := by
    rw [Array.size_push]
    have h_sz_eq : below.size = (below.size - 1) + 1 := (Nat.sub_add_cancel h_pos).symm
    rw [h_sz_eq, List.range_succ, List.range_succ, List.reverse_append,
      List.reverse_append]
    rfl
  dsimp only [Miri.Interpreter.FrameRelevance.computeTop, Id.run]
  rw [h_drop, List.forIn_cons]
  dsimp only [bind, Bind.bind, pure, Pure.pure]
  rw [h_frame_idx]
  dsimp only
  rw [h_rel]
  rfl

private theorem popRaw_mkGenSimState (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory)
    (h_tr : refTopRelevanceValid (ctx.below.size + 1) ctx.topRel?)
    (h_back : ctx.below.isEmpty = false →
      ∃ bfr, ctx.below.back? = some bfr ∧ bfr.extra.userRelevance = 255) :
    let st := mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots
      cache mem ctrl cm
    let fr := mkGenSimFrame rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
    let topRel' : Option Nat :=
      if ctx.below.isEmpty then none else some (ctx.below.size - 1)
    ∃ stPop : Miri.Interpreter.MachineHooks.State Unit RefUser,
      Miri.Interpreter.TypedMachineBindings.popRaw
          (Miri.Interpreter.TypedMachineBindings.retagHooks
            (refExecCfg rp).access (refExecCfg rp).retag) st =
        .ok fr stPop ∧
      stPop.stack.frames = ctx.below ∧
      stPop.machine.memory = mem ∧
      stPop.machine.dataRace = none ∧
      stPop.machine.pendingMoveDeinit = false ∧
      stPop.machine.user.callerMem = cm ∧
      stPop.machine.threads =
        { Miri.Concurrency.ThreadManager.initial true with
          threads := (Miri.Concurrency.ThreadManager.initial true).threads.mapIdx
            fun index thread =>
              if index == (Miri.Concurrency.ThreadManager.initial true).activeThread.toNat then
                { thread with topUserRelevantFrame := topRel' }
              else thread } ∧
      stPop = mkRefMiriStackState ctx.below topRel' mem ctrl cm := by
  intro st fr topRel'
  refine ⟨mkRefMiriStackState ctx.below topRel' mem ctrl cm, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have h_bp :
      Miri.Interpreter.FrameRelevance.beforeStackPop st =
        .ok () (mkRefMiriStackState (ctx.below.push fr) topRel' mem ctrl cm) := by
    cases h_emp : ctx.below.isEmpty with
    | true =>
      have h_e : ctx.below = Array.empty := Array.isEmpty_iff.mp h_emp
      have h_z : ctx.below.size = 0 := by rw [h_e]; rfl
      cases h_rel : ctx.topRel? with
      | none =>
        dsimp only [st, mkGenSimState, topRel']
        rw [h_emp, ite_true_eq, h_e, h_rel]
        rfl
      | some idx =>
        rw [h_rel, h_z] at h_tr
        have h_eq : idx = 0 := by
          dsimp only [refTopRelevanceValid] at h_tr; exact h_tr.2
        subst h_eq
        dsimp only [st, mkGenSimState, topRel']
        rw [h_emp, ite_true_eq, h_e, h_rel]
        rfl
    | false =>
      cases h_rel : ctx.topRel? with
      | none =>
        rw [h_rel] at h_tr
        dsimp only [refTopRelevanceValid] at h_tr
        have h_z : ctx.below.size = 0 := Nat.succ_inj.mp h_tr
        have h_emp_t : ctx.below.isEmpty = true := Array.isEmpty_iff.mpr (Array.eq_empty_iff_size_eq_zero.mpr h_z)
        rw [h_emp_t] at h_emp; cases h_emp
      | some idx =>
        rw [h_rel] at h_tr
        have h_eq : idx = ctx.below.size := by
          dsimp only [refTopRelevanceValid] at h_tr
          rw [Nat.add_sub_cancel] at h_tr
          exact h_tr.2
        subst h_eq
        let ⟨bfr, h_b, h_r⟩ := h_back h_emp
        have h_comp := computeTop_push_of_back (fr := fr) h_b h_r
        have h_comp_eq : Miri.Interpreter.FrameRelevance.computeTop ⟨ctx.below.push fr⟩ 1 = topRel' := by
          dsimp only [topRel']; rw [h_emp, ite_false_eq]; exact h_comp
        have h_bp_ex : ∃ (act noop : Miri.Interpreter.MachineHooks.M Unit RefUser Unit),
            Miri.Interpreter.FrameRelevance.beforeStackPop
                (mkRefMiriStackState (ctx.below.push fr) (some ctx.below.size) mem ctrl cm) =
              (if (ctx.below.size == (ctx.below.push fr).size - 1) = true then
                act else noop)
                (mkRefMiriStackState (ctx.below.push fr) (some ctx.below.size) mem ctrl cm) ∧
            act (mkRefMiriStackState (ctx.below.push fr) (some ctx.below.size) mem ctrl cm) =
              .ok () (mkRefMiriStackState (ctx.below.push fr)
                (Miri.Interpreter.FrameRelevance.computeTop ⟨ctx.below.push fr⟩ 1) mem ctrl cm) :=
          ⟨_, _, rfl, rfl⟩
        let ⟨act, noop, h_bp1, h_bp2⟩ := h_bp_ex
        rw [Array.size_push, Nat.add_sub_cancel, beq_self_eq_true, ite_true_eq] at h_bp1
        dsimp only [st, mkGenSimState]
        rw [h_rel, h_bp1, h_bp2, h_comp_eq]
  have h_bt : Miri.Interpreter.MachineHooks.beforeStackPopWithEnsure
      (Miri.Interpreter.TypedMachineBindings.retagHooks (refExecCfg rp).access (refExecCfg rp).retag).ensureTreeExtra st =
      .ok () st := rfl
  have h_pop :
      st.stack.popFrame = .ok (⟨ctx.below⟩, fr) := by
    dsimp only [st, mkGenSimState, mkRefMiriStackState, Miri.Interpreter.Stack.popFrame]
    have h_back_push : (ctx.below.push fr).back? = some fr := by
      dsimp only [Array.back?]
      rw [Array.size_push, Nat.add_sub_cancel, Array.getElem?_push_size]
    rw [h_back_push]
    dsimp only [pure, Pure.pure, Except.pure]
    rw [array_pop_push_eq]
  dsimp only [Miri.Interpreter.TypedMachineBindings.popRaw, bind, Bind.bind,
    pure, Pure.pure]
  rw [eStateM_bind_ok h_bt, eStateM_bind_ok h_bp]
  have h_get : (get : Miri.Interpreter.MachineHooks.M Unit RefUser
        (Miri.Interpreter.MachineHooks.State Unit RefUser))
        (mkRefMiriStackState (ctx.below.push fr) topRel' mem ctrl cm) =
      .ok (mkRefMiriStackState (ctx.below.push fr) topRel' mem ctrl cm)
        (mkRefMiriStackState (ctx.below.push fr) topRel' mem ctrl cm) := rfl
  rw [eStateM_bind_ok h_get]
  have h_pop2 :
      (mkRefMiriStackState (ctx.below.push fr) topRel' mem ctrl cm).stack.popFrame =
        .ok (⟨ctx.below⟩, fr) := h_pop
  rw [h_pop2]
  dsimp only [Except.pure]
  change EStateM.bind (EStateM.pure _) _ _ = _
  rw [eStateM_bind_pure]
  have h_set : (set (mkRefMiriStackState ctx.below topRel' mem ctrl cm) :
        Miri.Interpreter.MachineHooks.M Unit RefUser Unit)
        (mkRefMiriStackState (ctx.below.push fr) topRel' mem ctrl cm) =
      .ok () (mkRefMiriStackState ctx.below topRel' mem ctrl cm) := rfl
  dsimp only
  have h_mach_eq :
      ({ stack := ({ frames := ctx.below } : Miri.Interpreter.Stack _ _ _),
         machine := (mkRefMiriStackState (ctx.below.push fr) topRel' mem ctrl cm).machine } :
          Miri.Interpreter.MachineHooks.State Unit RefUser) =
        mkRefMiriStackState ctx.below topRel' mem ctrl cm := rfl
  rw [h_mach_eq, eStateM_bind_ok h_set]
  rfl

namespace StmtTermStepInternal
theorem returnFromCurrentFrame_ref_eq (rp : RefProg) (c : Choice)
    (defId : DefId) (rbody : RefBody) (body : Body) (rbb : RefBasicBlock)
    (bb : BasicBlock) (f : FrameState) (retTy : MirTy) (cache : List Bool)
    (topRel? : Option Nat) (retPlace : MPlaceTy Miri.Memory.Provenance)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (amem : MemoryState)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_c_len : cache.length = body.locals.length)
    (h_rbb : MirSemantics.getElem? rbody.basicBlocks f.blockIdx = some rbb)
    (h_rbb_dec : decodeBasicBlock rp.types rbb = some bb)
    (h_rterm : rbb.terminator = .return_)
    (h_ret_ty : MirSemantics.getElem? body.locals 0 = some retTy)
    (h_init : refInitMemoryAndRetPlace rp.types retTy = .ok (mem, retPlace))
    (h_tr : refTopRelevanceValid 1 topRel?)
    (h_supp : body.locals.all isSupportedScalarOrUnitTy = true)
    (h_inv : SlotsMatchTys body.locals f.locals)
    (ps : PanicStrategy := .unwind) (lh : Bool := true) :
    let ctx : SimFrameCtx :=
      { below := Array.empty
        topRel? := topRel?
        fnTag := defId
        retCont := .stop false
        retPlace := .memory retPlace }
    let st := mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals
      cache mem ctrl cm
    let res := (Miri.Interpreter.ExecutionMachine.stepHooks
      (refExecutionConfig rp) refLimits).terminator c
      (toMiriTerminator rp.types .return_) st
    match evalTerminator body bb f amem cm ps lh with
    | .fault k =>
      ∃ err st', res = (st', .error err) ∧ stepErrorFaultKind err = some k
    | .done (.returned ⟨v, cm'⟩) =>
      ∃ st',
        res = (st', .ok ()) ∧
        st'.stack.frames.isEmpty = true ∧
        refReadReturnVal st'.machine.memory retTy retPlace = .ok v ∧
        st'.machine.user.callerMem = cm'
    | .done (.aborted cm') =>
      ∃ st',
        res = (st', .error (.termination (.abort "panic abort"))) ∧
        st'.machine.user.callerMem = cm'
    | .done (.unwound _) => False
    | .step s' =>
      ∃ tgt slots',
        s' = { frames := [{ f with blockIdx := tgt, stmtIdx := 0, locals := slots' }],
               callerMem := cm, mem := amem } ∧
        res = (mkGenSimState rp ctx rbody tgt 0 body.locals slots' cache
          mem ctrl cm, .ok ()) := by
  intro ctx st res
  let ⟨_, h_term_dec, h_cl_eq⟩ := decodeBasicBlock_inv h_rbb_dec
  rw [h_rterm] at h_term_dec
  injection h_term_dec with h_bb_term
  have h_st_cf :
      st.stack.currentFrame? =
        some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache) :=
    rfl
  have h_mf_loc :
      (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).location =
        .mir ⟨f.blockIdx, f.stmtIdx⟩ := rfl
  have h_mb :
      (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).body.basicBlocks[f.blockIdx]? =
        some (toMiriBasicBlock rp.types rbb) := by
    dsimp only [mkGenSimFrame, toMiriBody]
    rw [array_getElem?_eq_mirGetElem?, mirGetElem?_map, h_rbb]
    rfl
  have h_len := SlotsMatchTys.length_eq h_inv
  have h_locs := (decodeBody_inv h_bdec).2.1
  have h_ret_supp : isSupportedScalarOrUnitTy retTy = true :=
    list_all_mirGetElem? (p := isSupportedScalarOrUnitTy) h_supp h_ret_ty
  have h_ret_res : resolveTy rp.types (tyIdFor rp.types retTy) = some retTy := by
    let ⟨_, _, h_ts⟩ := decodeBody_local_mem_types h_bdec h_ret_ty
    exact (resolveTy_tyIdFor_of_mem h_ts).2
  cases h_cl : bb.cleanup with
  | true =>
    have h_rcl : rbb.cleanup = true := h_cl_eq.trans h_cl
    have h_ev_t : evalTerminator body bb f amem cm ps lh = .fault .unsupported := by
      dsimp only [evalTerminator]; rw [← h_bb_term, h_cl]; rfl
    rw [h_ev_t]
    have h_err :
        res = (st, .error (.invalidProgram "return/unwind cleanup assertion failed")) := by
      dsimp only [res, Miri.Interpreter.ExecutionMachine.stepHooks,
        Miri.Interpreter.ControlFlow.evalTerminator,
        Miri.Interpreter.ControlFlow.returnFromCurrentFrame,
        toMiriTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
      rw [h_st_cf]
      dsimp only
      rw [h_mf_loc]
      dsimp only
      rw [h_mb]
      dsimp only [toMiriBasicBlock]
      rw [h_rcl]
      rfl
    exact ⟨_, _, h_err, rfl⟩
  | false =>
    have h_rcl : rbb.cleanup = false := h_cl_eq.trans h_cl
    let ⟨slot₀, h_sl₀⟩ := getElem?_some_of_length_eq h_len.symm h_ret_ty
    cases slot₀ with
    | indirect _ =>
      exact False.elim (SlotsMatchTys.not_indirect h_inv h_ret_ty h_sl₀)
    | partialTuple _ =>
      exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_ret_ty h_sl₀)
    | movedEnumDiscr _ =>
      exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_ret_ty h_sl₀)
    | dead =>
      have h_ev_t : evalTerminator body bb f amem cm ps lh = .fault .undefined := by
        dsimp only [evalTerminator]
        rw [← h_bb_term]
        dsimp only
        rw [h_cl, ite_false_eq, h_sl₀]
      rw [h_ev_t]
      let ⟨st', h_ro⟩ := placeMachine_localToOp_dead rp c ctx rbody f.blockIdx f.stmtIdx
        body.locals f.locals cache mem ctrl cm 0 retTy h_locs h_c_len h_ret_ty h_sl₀
      have h_ro' :
          (Miri.Interpreter.ExecutionMachine.projectionHooks
            (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits)).place.localToOp
            c 0 st = .error (.stack (.localExpectedLive 0)) st' := h_ro
      have h_err : res = (st', .error (.stack (.localExpectedLive 0))) := by
        dsimp only [res, Miri.Interpreter.ExecutionMachine.stepHooks,
          Miri.Interpreter.ControlFlow.evalTerminator,
          Miri.Interpreter.ControlFlow.returnFromCurrentFrame,
          Miri.Interpreter.ExecutionControl.hooks,
          Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run,
          toMiriTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
        rw [h_st_cf]
        dsimp only
        rw [h_mf_loc]
        dsimp only
        rw [h_mb]
        dsimp only [toMiriBasicBlock]
        rw [h_rcl, h_ro']
        rfl
      exact ⟨_, _, h_err, rfl⟩
    | immediate optVal =>
      have h_ro := placeMachine_localToOp_live rp c ctx rbody f.blockIdx f.stmtIdx
        body.locals f.locals cache mem ctrl cm 0 retTy optVal h_locs h_c_len
        h_ret_ty h_sl₀
      let ⟨stPop, h_pop, h_pop_fr, h_pop_mem, h_pop_dr, h_pop_pmd, h_pop_cm, _, _⟩ :=
        popRaw_mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals
          (cacheTouch cache 0) mem ctrl cm h_tr (fun h => by cases h)
      have h_ro' :
          (Miri.Interpreter.ExecutionMachine.projectionHooks
            (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits)).place.localToOp
            c 0 st =
          .ok ⟨.immediate (optValToMiriImm retTy optVal),
            refLocalLayoutForTy rp.types retTy⟩
            (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals
              (cacheTouch cache 0) mem ctrl cm) := h_ro
      have h_pop' :
          Miri.Interpreter.TypedMachineBindings.popRaw
            (Miri.Interpreter.TypedMachineBindings.retagHooks
              (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).access
              (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).retag)
            (mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals
              (cacheTouch cache 0) mem ctrl cm) =
          .ok (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals
            (cacheTouch cache 0)) stPop := h_pop
      have h_step_copy_err :
          ∀ (e : Miri.Interpreter.StepError) (st₁ : Miri.Interpreter.MachineHooks.State Unit RefUser),
            Miri.Interpreter.copyRuntimePlace
                (Miri.Interpreter.ExecutionMachine.projectionHooks
                  (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits)).place
                (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).copy c
                ⟨.immediate (optValToMiriImm retTy optVal),
                  refLocalLayoutForTy rp.types retTy⟩
                ⟨.memory retPlace.mplace, retPlace.layout⟩ true stPop = .error e st₁ →
            res = (st₁, Except.error e) := by
        intro e st₁ h_cp
        dsimp only [res, Miri.Interpreter.ExecutionMachine.stepHooks,
          Miri.Interpreter.ControlFlow.evalTerminator,
          Miri.Interpreter.ControlFlow.returnFromCurrentFrame,
          Miri.Interpreter.ExecutionControl.hooks,
          Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run,
          toMiriTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
        rw [h_st_cf]
        dsimp only
        rw [h_mf_loc]
        dsimp only
        rw [h_mb]
        dsimp only [toMiriBasicBlock]
        rw [h_rcl, h_ro']
        dsimp only
        rw [h_pop']
        dsimp only [mkGenSimFrame, ctx,
          Miri.Interpreter.RuntimeStackPlace.toRuntimePlace]
        simp only [h_cp]
        rfl
      have h_step_copy_ok :
          ∀ (st₁ : Miri.Interpreter.MachineHooks.State Unit RefUser),
            Miri.Interpreter.copyRuntimePlace
                (Miri.Interpreter.ExecutionMachine.projectionHooks
                  (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits)).place
                (Miri.Interpreter.ExecutionMachine.withValidation (refExecutionConfig rp) refLimits).copy c
                ⟨.immediate (optValToMiriImm retTy optVal),
                  refLocalLayoutForTy rp.types retTy⟩
                ⟨.memory retPlace.mplace, retPlace.layout⟩ true stPop = .ok () st₁ →
            res =
              if (!st₁.stack.frames.isEmpty) = true then
                (st₁, Except.error (.invalidProgram "NoCleanup requires empty stack and normal return"))
              else (st₁, Except.ok ()) := by
        intro st₁ h_cp
        dsimp only [res, Miri.Interpreter.ExecutionMachine.stepHooks,
          Miri.Interpreter.ControlFlow.evalTerminator,
          Miri.Interpreter.ControlFlow.returnFromCurrentFrame,
          Miri.Interpreter.ExecutionControl.hooks,
          Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run,
          toMiriTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
        rw [h_st_cf]
        dsimp only
        rw [h_mf_loc]
        dsimp only
        rw [h_mb]
        dsimp only [toMiriBasicBlock]
        rw [h_rcl, h_ro']
        dsimp only
        rw [h_pop']
        dsimp only [mkGenSimFrame, ctx,
          Miri.Interpreter.RuntimeStackPlace.toRuntimePlace]
        simp only [h_cp, Bool.or_false]
        rfl
      have h_sm := SlotsMatchTys.getElem? h_inv h_ret_ty h_sl₀
      cases optVal with
      | none =>
        have h_ev_t : evalTerminator body bb f amem cm ps lh = .fault .undefined := by
          dsimp only [evalTerminator]
          rw [← h_bb_term]
          dsimp only
          rw [h_cl, ite_false_eq, h_sl₀]
        rw [h_ev_t]
        let ⟨msg, st', h_ub⟩ := copyReturn_uninit_ub rp c retTy mem retPlace stPop
          h_init h_pop_mem h_pop_dr h_pop_pmd h_sm h_ret_supp h_ret_res
        exact ⟨_, _, h_step_copy_err _ _ h_ub, rfl⟩
      | some v =>
        have h_ev_t : evalTerminator body bb f amem cm ps lh = .done (.returned ⟨v, cm⟩) := by
          dsimp only [evalTerminator]
          rw [← h_bb_term]
          dsimp only
          rw [h_cl, ite_false_eq, h_sl₀]
        rw [h_ev_t]
        let ⟨mem', h_ok, h_rd⟩ := copyReturn_ok rp c retTy v mem retPlace stPop
          h_init h_pop_mem h_pop_dr h_pop_pmd h_sm h_ret_res
        rw [h_step_copy_ok _ h_ok]
        dsimp only
        rw [h_pop_fr]
        exact ⟨_, rfl, by dsimp only; rw [h_pop_fr]; rfl, h_rd, h_pop_cm⟩
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem goToBlock_mkGenSimState (rp : RefProg) (ctx : SimFrameCtx)
    (rbody : RefBody) (blockIdx tgt : BasicBlockId) (stmtIdx : Nat)
    (bodyLocals : List MirTy) (slots : List LocalSlot) (cache : List Bool)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit) (cm : CallerMemory)
    (h_loc : ctx.locOverride = none) :
    Miri.Interpreter.ControlFlow.goToBlock tgt
        (mkGenSimState rp ctx rbody blockIdx stmtIdx bodyLocals slots cache
          mem ctrl cm) =
      (mkGenSimState rp ctx rbody tgt 0 bodyLocals slots cache mem ctrl cm, .ok ()) := by
  dsimp only [Miri.Interpreter.ControlFlow.goToBlock,
    Miri.Interpreter.ControlFlow.setLocation, mkGenSimState, mkRefMiriStackState]
  rw [stack_currentFrame?_push]
  dsimp only
  rw [array_pop_push_eq]
  dsimp only [mkGenSimFrame]
  rw [h_loc]
end StmtTermStepInternal

namespace StmtTermStepInternal
theorem evalRefStep_of_err (rp : RefProg) (c : Choice) (rs : RefState)
    (st' : MiriStepState) (err : Miri.Interpreter.StepError) (k : FaultKind)
    (h_lt : Nat.blt rs.stepsExecuted rs.maxSteps = true)
    (h_fk : stepErrorFaultKind err = some k)
    (h_step : Miri.Interpreter.ExecutionMachine.step
        (refExecutionConfig rp) refLimits c rs.miri = (st', .error err)) :
    evalRefStep rp c rs = faultToRefOutcome k := by
  dsimp only [evalRefStep]
  rw [h_lt, ite_not_true_eq, h_step]
  cases err with
  | undefinedBehavior _ => cases h_fk; rfl
  | stack se => cases se <;> cases h_fk <;> rfl
  | termination te => cases te <;> cases h_fk <;> rfl
  | _ => cases h_fk; rfl
end StmtTermStepInternal

private theorem forIn_list_yield_noop {ε σ α : Type}
    (f : α → Unit → EStateM ε σ (ForInStep Unit))
    (h_f : ∀ a st, f a () st = .ok (.yield ()) st) :
    ∀ (xs : List α) (st : σ),
      forIn xs () f st = .ok () st
  | [], _ => rfl
  | a :: rest, st => by
    rw [List.forIn_cons]
    dsimp only [bind, Bind.bind]
    rw [eStateM_bind_ok (h_f a st)]
    exact forIn_list_yield_noop f h_f rest st

private theorem forIn_array_yield_noop {ε σ α : Type} (xs : Array α)
    (f : α → Unit → EStateM ε σ (ForInStep Unit))
    (h_f : ∀ a st, f a () st = .ok (.yield ()) st) (st : σ) :
    forIn xs () f st = .ok () st := by
  rw [← Array.forIn_toList]
  exact forIn_list_yield_noop f h_f xs.toList st

private theorem cleanup_goto_noop (rp : RefProg) (c : Choice)
    (retTarget? : Option BasicBlockId) (unwind : Miri.MIR.UnwindAction)
    (fr : Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra)
    (st : MiriStepState)
    (h_cont : fr.returnContinuation = .goto retTarget? unwind) :
    Miri.Interpreter.CallMachine.cleanup (refLifecycle rp.types) c false fr st =
      .ok .normal st := by
  dsimp only [Miri.Interpreter.CallMachine.cleanup, bind, Bind.bind,
    pure, Pure.pure, EStateM.pure]
  rw [h_cont]
  dsimp only
  rw [ite_not_true_eq]
  rw [eStateM_bind_ok (forIn_array_yield_noop fr.locals _
    (fun (slot : Miri.Interpreter.LocalState Miri.Memory.Provenance
        Miri.Interpreter.LocalLayout) st0 => by
      cases hv : slot.value with
      | dead => rfl
      | live lv => cases lv <;> rfl) st)]
  rw [eStateM_bind_ok (forIn_array_yield_noop fr.vaList _ (fun _ _ => rfl) st)]
  rfl

private theorem writePlace_ok_mem_eq_of_slotsMatchTys {tys : List MirTy}
    {slots slots' : List LocalSlot} {amem amem' : MemoryState}
    {dstId : LocalId} {dstTy : MirTy} {v : Val}
    (h_inv : SlotsMatchTys tys slots)
    (h_ty : MirSemantics.getElem? tys dstId = some dstTy)
    (h_wp : writePlace slots amem dstId dstTy v = .ok (slots', amem')) :
    amem' = amem := by
  dsimp only [writePlace] at h_wp
  cases h_cv : checkVal v dstTy with
  | false =>
    have h_nt : (!false) = true := rfl
    rw [h_cv, h_nt, ite_true_eq] at h_wp
    cases h_wp
  | true =>
    have h_nf : (!true) = false := rfl
    rw [h_cv, h_nf, ite_false_eq] at h_wp
    cases h_sl : MirSemantics.getElem? slots dstId with
    | none => rw [h_sl] at h_wp; cases h_wp
    | some sl =>
      rw [h_sl] at h_wp
      cases sl with
      | dead => cases h_wp
      | indirect _ => exact False.elim (SlotsMatchTys.not_indirect h_inv h_ty h_sl)
      | partialTuple _ =>
        exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_ty h_sl)
      | movedEnumDiscr _ =>
        exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_ty h_sl)
      | immediate _ =>
        cases h_set : MirSemantics.setElem? slots dstId (.immediate (some v)) with
        | none => rw [h_set] at h_wp; cases h_wp
        | some _ =>
          rw [h_set] at h_wp
          cases h_wp
          rfl

private theorem machineHooks_run_ok {K U A : Type}
    {m : Miri.Interpreter.MachineHooks.M K U A}
    {s s' : Miri.Interpreter.MachineHooks.State K U} {a : A}
    (h : m s = .ok a s') :
    Miri.Interpreter.MachineHooks.run m s = (s', .ok a) := by
  dsimp only [Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
  rw [h]

private theorem machineHooks_run_error {K U A : Type}
    {m : Miri.Interpreter.MachineHooks.M K U A}
    {s s' : Miri.Interpreter.MachineHooks.State K U} {e : Miri.Interpreter.StepError}
    (h : m s = .error e s') :
    Miri.Interpreter.MachineHooks.run m s = (s', .error e) := by
  dsimp only [Miri.Interpreter.MachineHooks.run, Miri.Interpreter.Call.run]
  rw [h]

private theorem returnFromCurrentFrame_copy_err
    {P L E M C Op : Type}
    (hooks : Miri.Interpreter.ControlHooks P L E M C Op)
    (c : C) (st st₁ st₂ st' : Miri.Interpreter.StepState P L E M)
    (frame frame' : Miri.Interpreter.Frame P L E)
    (blk si : Nat) (bb : Miri.MIR.BasicBlock) (val : Op)
    (e : Miri.Interpreter.StepError)
    (h_cf : st.stack.currentFrame? = some frame)
    (h_loc : frame.location = .mir ⟨blk, si⟩)
    (h_bb : frame.body.basicBlocks[blk]? = some bb)
    (h_clean : bb.cleanup = false)
    (h_ro : hooks.returnOperand c st = (st₁, .ok val))
    (h_pop : hooks.popFrame c st₁ = (st₂, .ok frame'))
    (h_cp : hooks.copyReturn c val frame'.returnPlace st₂ = (st', .error e)) :
    Miri.Interpreter.ControlFlow.returnFromCurrentFrame hooks c false st =
      (st', .error e) := by
  simp only [Miri.Interpreter.ControlFlow.returnFromCurrentFrame,
    Id.run, bind, Bind.bind, pure, Pure.pure,
    h_cf, h_loc, h_bb, h_clean, h_ro, h_pop, h_cp]
  rfl

private theorem returnFromCurrentFrame_goto_ok
    {P L E M C Op : Type}
    (hooks : Miri.Interpreter.ControlHooks P L E M C Op)
    (c : C) (st st₁ st₂ st₃ st₄ : Miri.Interpreter.StepState P L E M)
    (frame frame' : Miri.Interpreter.Frame P L E)
    (blk si : Nat) (bb : Miri.MIR.BasicBlock) (val : Op)
    (ret : Option Nat) (unwind : Miri.MIR.UnwindAction)
    (h_cf : st.stack.currentFrame? = some frame)
    (h_loc : frame.location = .mir ⟨blk, si⟩)
    (h_bb : frame.body.basicBlocks[blk]? = some bb)
    (h_clean : bb.cleanup = false)
    (h_ro : hooks.returnOperand c st = (st₁, .ok val))
    (h_pop : hooks.popFrame c st₁ = (st₂, .ok frame'))
    (h_cp : hooks.copyReturn c val frame'.returnPlace st₂ = (st₃, .ok ()))
    (h_cleanup : hooks.cleanupFrame c false frame' st₃ = (st₄, .ok .normal))
    (h_rc : frame'.returnContinuation = .goto ret unwind) :
    Miri.Interpreter.ControlFlow.returnFromCurrentFrame hooks c false st =
      Miri.Interpreter.ControlFlow.returnToBlock ret st₄ := by
  simp only [Miri.Interpreter.ControlFlow.returnFromCurrentFrame,
    Id.run, bind, Bind.bind, pure, Pure.pure,
    h_cf, h_loc, h_bb, h_clean, h_ro, h_pop, h_cp, h_cleanup, h_rc]
  rfl

namespace StmtTermStepInternal
theorem nonRootReturn_ref_eq (rp : RefProg) (p : Program) (c : Choice)
    (ctx callerCtx : SimFrameCtx) (rbody callerRbody : RefBody)
    (body callerBody : Body) (rbb : RefBasicBlock) (bb : BasicBlock)
    (f caller : FrameState) (retTy dstTy : MirTy)
    (cache callerCache : List Bool)
    (rcaller : Miri.Interpreter.Frame Miri.Memory.Provenance
      Miri.Interpreter.LocalLayout Miri.Interpreter.MachineHooks.FrameExtra)
    (restCallers : List FrameState)
    (mem : Miri.Memory.MemoryState Miri.Memory.Provenance
      Miri.TreeBorrows.BorrowTree Unit)
    (ctrl : Miri.Interpreter.TerminatorMachine.Control Unit)
    (cm : CallerMemory) (amem : MemoryState) (dst : Place)
    (h_bdec : decodeBody rp.types rbody = some body)
    (h_cbdec : decodeBody rp.types callerRbody = some callerBody)
    (h_c_len : cache.length = body.locals.length)
    (h_rbb : MirSemantics.getElem? rbody.basicBlocks f.blockIdx = some rbb)
    (h_rbb_dec : decodeBasicBlock rp.types rbb = some bb)
    (h_rterm : rbb.terminator = .return_)
    (h_ret_ty : MirSemantics.getElem? body.locals 0 = some retTy)
    (h_dst_ty : MirSemantics.getElem? callerBody.locals dst.localId = some dstTy)
    (h_eq_ty : MirTy.beq retTy dstTy = true)
    (h_dst_c : MirSemantics.getElem? callerCache dst.localId = some true)
    (h_ret_dst : f.retDst? = some dst)
    (h_dst_proj : dst.projection.isEmpty = true)
    (h_caller_body : activeFrameBody p caller = some callerBody)
    (h_supp : body.locals.all isSupportedScalarOrUnitTy = true)
    (h_csupp : callerBody.locals.all isSupportedScalarOrUnitTy = true)
    (h_inv : SlotsMatchTys body.locals f.locals)
    (h_cinv : SlotsMatchTys callerBody.locals caller.locals)
    (h_rcaller_eq : rcaller = mkGenSimFrame rp callerCtx callerRbody
      caller.blockIdx caller.stmtIdx callerBody.locals caller.locals callerCache)
    (h_ctx_below : ctx.below = callerCtx.below.push rcaller)
    (h_ctx_tr : ctx.topRel? = some ctx.below.size)
    (h_ctx_rc : ctx.retCont = .goto f.retTarget? .Unreachable)
    (h_ctx_rp : ctx.retPlace = .frameLocal callerCtx.below.size dst.localId none
      (refLocalLayoutForTy rp.types dstTy)
      (Miri.Interpreter.LocalsIdentity.ofAllocationToken 0))
    (h_ctx_loc : ctx.locOverride = none)
    (h_caller_loc : callerCtx.locOverride = none) :
    let st := mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals
      f.locals cache mem ctrl cm
    let res := (Miri.Interpreter.ExecutionMachine.stepHooks
      (refExecutionConfig rp) refLimits).terminator c
      (toMiriTerminator rp.types .return_) st
    match evalNonRootReturn p body bb f caller restCallers amem cm with
    | .fault k =>
      ∃ err st', res = (st', .error err) ∧ stepErrorFaultKind err = some k
    | .done _ => False
    | .step s' =>
      ∃ tgt callerLocals',
        s' = { frames := { caller with blockIdx := tgt, stmtIdx := 0, locals := callerLocals' } :: restCallers,
               callerMem := cm, mem := amem } ∧
        res = (mkGenSimState rp { callerCtx with topRel? := some callerCtx.below.size }
          callerRbody tgt 0 callerBody.locals callerLocals' callerCache mem ctrl cm,
          .ok ()) := by
  intro st res
  have h_b_inv := decodeBody_inv h_bdec
  have h_cb_inv := decodeBody_inv h_cbdec
  let ⟨_, h_rbb_term, h_rbb_clean⟩ := decodeBasicBlock_inv h_rbb_dec
  rw [h_rterm] at h_rbb_term
  injection h_rbb_term with h_term_eq
  have h_st_cf :
      st.stack.currentFrame? =
        some (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals
          f.locals cache) := by
    dsimp only [st, mkGenSimState, mkRefMiriStackState]
    exact stack_currentFrame?_push _ _
  have h_mf_loc :
      (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals cache).location =
        .mir ⟨f.blockIdx, f.stmtIdx⟩ := by
    dsimp only [mkGenSimFrame]; rw [h_ctx_loc]
  have h_mf_bb :
      (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals f.locals
          cache).body.basicBlocks[f.blockIdx]? =
        some (toMiriBasicBlock rp.types rbb) := by
    dsimp only [mkGenSimFrame, toMiriBody]
    rw [array_getElem?_eq_mirGetElem?, mirGetElem?_map, h_rbb]
    rfl
  cases h_cl : bb.cleanup with
  | true =>
    have h_rcl : rbb.cleanup = true := h_rbb_clean.trans h_cl
    dsimp only [evalNonRootReturn]
    rw [h_cl, Bool.true_or, ite_true_eq]
    have h_err :
        res = (st, .error (.invalidProgram "return/unwind cleanup assertion failed")) := by
      dsimp only [res, Miri.Interpreter.ExecutionMachine.stepHooks,
        Miri.Interpreter.ControlFlow.evalTerminator,
        Miri.Interpreter.ControlFlow.returnFromCurrentFrame,
        toMiriTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
      rw [h_st_cf]
      dsimp only
      rw [h_mf_loc]
      dsimp only
      rw [h_mf_bb]
      dsimp only [toMiriBasicBlock]
      rw [h_rcl]
      rfl
    exact ⟨_, _, h_err, rfl⟩
  | false =>
    have h_rcl : rbb.cleanup = false := h_rbb_clean.trans h_cl
    have h_len := SlotsMatchTys.length_eq h_inv
    cases getElem?_some_of_length_eq h_len.symm h_ret_ty with
    | intro sl0 h_sl0 =>
    dsimp only [evalNonRootReturn]
    rw [h_cl, SlotsMatchTys.localsHaveIndirect_false h_inv, Bool.false_or,
      ite_false_eq, h_sl0]
    cases sl0 with
    | partialTuple _ =>
      exact False.elim (SlotsMatchTys.not_partialTuple h_inv h_ret_ty h_sl0)
    | movedEnumDiscr _ =>
      exact False.elim (SlotsMatchTys.not_movedEnumDiscr h_inv h_ret_ty h_sl0)
    | indirect _ =>
      exact False.elim (SlotsMatchTys.not_indirect h_inv h_ret_ty h_sl0)
    | dead =>
      cases placeMachine_localToOp_dead rp c ctx rbody
        f.blockIdx f.stmtIdx body.locals f.locals cache mem ctrl cm 0 retTy
        h_b_inv.2.1 h_c_len h_ret_ty h_sl0 with
      | intro st₁ h_dead =>
      have h_ro' :
          (Miri.Interpreter.ExecutionMachine.projectionHooks
            (Miri.Interpreter.ExecutionMachine.withValidation
              (refExecutionConfig rp) refLimits)).place.localToOp c 0 st =
            .error (.stack (.localExpectedLive 0)) st₁ := h_dead
      have h_ro_run :
          Miri.Interpreter.MachineHooks.run
            ((Miri.Interpreter.ExecutionMachine.projectionHooks
              (Miri.Interpreter.ExecutionMachine.withValidation
                (refExecutionConfig rp) refLimits)).place.localToOp c 0) st =
            (st₁, .error (.stack (.localExpectedLive 0))) :=
        machineHooks_run_error h_ro'
      have h_err : res = (st₁, .error (.stack (.localExpectedLive 0))) := by
        dsimp only [res, Miri.Interpreter.ExecutionMachine.stepHooks,
          Miri.Interpreter.ControlFlow.evalTerminator,
          Miri.Interpreter.ControlFlow.returnFromCurrentFrame,
          Miri.Interpreter.ExecutionControl.hooks,
          toMiriTerminator, Id.run, bind, Bind.bind, pure, Pure.pure]
        rw [h_st_cf]
        dsimp only
        rw [h_mf_loc]
        dsimp only
        rw [h_mf_bb]
        dsimp only [toMiriBasicBlock]
        rw [h_rcl, h_ro_run]
        rfl
      exact ⟨_, _, h_err, rfl⟩
    | immediate optRet =>
      have h_ro := placeMachine_localToOp_live rp c ctx rbody
        f.blockIdx f.stmtIdx body.locals f.locals cache mem ctrl cm 0 retTy optRet
        h_b_inv.2.1 h_c_len h_ret_ty h_sl0
      let cache₁ := cacheTouch cache 0
      let st₁ := mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals
        f.locals cache₁ mem ctrl cm
      have h_ro' :
          (Miri.Interpreter.ExecutionMachine.projectionHooks
            (Miri.Interpreter.ExecutionMachine.withValidation
              (refExecutionConfig rp) refLimits)).place.localToOp c 0 st =
            .ok ⟨.immediate (optValToMiriImm retTy optRet),
              refLocalLayoutForTy rp.types retTy⟩ st₁ := h_ro
      have h_tr_ctx : refTopRelevanceValid (ctx.below.size + 1) ctx.topRel? := by
        rw [h_ctx_tr]; dsimp only [refTopRelevanceValid]
        exact ⟨Nat.succ_pos _, Nat.add_sub_cancel _ 1⟩
      have h_back_ctx : ctx.below.isEmpty = false →
          ∃ bfr, ctx.below.back? = some bfr ∧ bfr.extra.userRelevance = 255 := by
        intro _
        refine ⟨rcaller, ?_, ?_⟩
        · rw [h_ctx_below]
          dsimp only [Array.back?]
          rw [Array.size_push, Nat.add_sub_cancel, Array.getElem?_push_size]
        · rw [h_rcaller_eq]; rfl
      cases popRaw_mkGenSimState rp ctx rbody f.blockIdx f.stmtIdx body.locals
          f.locals cache₁ mem ctrl cm h_tr_ctx h_back_ctx with
      | intro stPop h_pop_rest =>
      have h_pop_raw := h_pop_rest.1
      have h_stPop_eq := h_pop_rest.2.2.2.2.2.2.2
      have h_topRel_pop :
          (if ctx.below.isEmpty then none else some (ctx.below.size - 1)) =
            some callerCtx.below.size := by
        rw [h_ctx_below, array_isEmpty_push_false, ite_false_eq,
          Array.size_push, Nat.add_sub_cancel]
      let callerCtx' := { callerCtx with topRel? := some callerCtx.below.size }
      have h_stPop_caller :
          stPop = mkGenSimState rp callerCtx'
            callerRbody caller.blockIdx caller.stmtIdx callerBody.locals
            caller.locals callerCache mem ctrl cm := by
        rw [h_stPop_eq, h_topRel_pop, h_ctx_below, h_rcaller_eq]
        rfl
      have h_pop' :
          Miri.Interpreter.TypedMachineBindings.popRaw
            (Miri.Interpreter.TypedMachineBindings.retagHooks
              (Miri.Interpreter.ExecutionMachine.withValidation
                (refExecutionConfig rp) refLimits).access
              (Miri.Interpreter.ExecutionMachine.withValidation
                (refExecutionConfig rp) refLimits).retag) st₁ =
            .ok (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals
              f.locals cache₁) stPop := h_pop_raw
      have h_ro_run :
          Miri.Interpreter.MachineHooks.run
            ((Miri.Interpreter.ExecutionMachine.projectionHooks
              (Miri.Interpreter.ExecutionMachine.withValidation
                (refExecutionConfig rp) refLimits)).place.localToOp c 0) st =
            (st₁, .ok ⟨.immediate (optValToMiriImm retTy optRet),
              refLocalLayoutForTy rp.types retTy⟩) :=
        machineHooks_run_ok h_ro'
      have h_pop_run :
          Miri.Interpreter.MachineHooks.run
            (Miri.Interpreter.TypedMachineBindings.popRaw
              (Miri.Interpreter.TypedMachineBindings.retagHooks
                (Miri.Interpreter.ExecutionMachine.withValidation
                  (refExecutionConfig rp) refLimits).access
                (Miri.Interpreter.ExecutionMachine.withValidation
                  (refExecutionConfig rp) refLimits).retag)) st₁ =
            (stPop, .ok (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals
              f.locals cache₁)) :=
        machineHooks_run_ok h_pop'
      let vh := Miri.Interpreter.ExecutionMachine.withValidation
        (refExecutionConfig rp) refLimits
      let ctrlHooks := Miri.Interpreter.ExecutionControl.hooks
        vh.control.bodySpan vh.lifecycle vh.access
        (Miri.Interpreter.ExecutionMachine.projectionHooks vh).place vh.copy vh.retag
        (Miri.Interpreter.ExecutionCalls.helpers vh.helpers
          (Miri.Interpreter.ExecutionMachine.callHooks vh refLimits))
        vh.unwindTerminateFunction
      have h_res_ctrl :
          res = Miri.Interpreter.ControlFlow.returnFromCurrentFrame ctrlHooks c false st := rfl
      have h_step_copy_err :
          ∀ (e : Miri.Interpreter.StepError) (st' : MiriStepState),
            Miri.Interpreter.copyRuntimePlace
                (Miri.Interpreter.ExecutionMachine.projectionHooks
                  (Miri.Interpreter.ExecutionMachine.withValidation
                    (refExecutionConfig rp) refLimits)).place
                (Miri.Interpreter.ExecutionMachine.withValidation
                  (refExecutionConfig rp) refLimits).copy c
                ⟨.immediate (optValToMiriImm retTy optRet),
                  refLocalLayoutForTy rp.types retTy⟩
                ⟨.local callerCtx.below.size dst.localId none
                  (Miri.Interpreter.LocalsIdentity.ofAllocationToken 0),
                  refLocalLayoutForTy rp.types dstTy⟩ true stPop = .error e st' →
            res = (st', Except.error e) := by
        intro e st' h_cp
        have h_cp_run :
            ctrlHooks.copyReturn c
              ⟨.immediate (optValToMiriImm retTy optRet),
                refLocalLayoutForTy rp.types retTy⟩
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals
                f.locals cache₁).returnPlace stPop = (st', .error e) := by
          dsimp only [ctrlHooks, vh, Miri.Interpreter.ExecutionControl.hooks, mkGenSimFrame]
          rw [h_ctx_rp]
          dsimp only [Miri.Interpreter.RuntimeStackPlace.toRuntimePlace]
          exact machineHooks_run_error h_cp
        rw [h_res_ctrl]
        exact returnFromCurrentFrame_copy_err ctrlHooks c st st₁ stPop st' _ _
          f.blockIdx f.stmtIdx (toMiriBasicBlock rp.types rbb) _ e
          h_st_cf h_mf_loc h_mf_bb (by dsimp only [toMiriBasicBlock]; exact h_rcl)
          h_ro_run h_pop_run h_cp_run
      have h_step_copy_ok :
          ∀ (stCopied : MiriStepState),
            Miri.Interpreter.copyRuntimePlace
                (Miri.Interpreter.ExecutionMachine.projectionHooks
                  (Miri.Interpreter.ExecutionMachine.withValidation
                    (refExecutionConfig rp) refLimits)).place
                (Miri.Interpreter.ExecutionMachine.withValidation
                  (refExecutionConfig rp) refLimits).copy c
                ⟨.immediate (optValToMiriImm retTy optRet),
                  refLocalLayoutForTy rp.types retTy⟩
                ⟨.local callerCtx.below.size dst.localId none
                  (Miri.Interpreter.LocalsIdentity.ofAllocationToken 0),
                  refLocalLayoutForTy rp.types dstTy⟩ true stPop = .ok () stCopied →
            res =
              Miri.Interpreter.ControlFlow.returnToBlock f.retTarget? stCopied := by
        intro stCopied h_cp
        have h_cp_run :
            ctrlHooks.copyReturn c
              ⟨.immediate (optValToMiriImm retTy optRet),
                refLocalLayoutForTy rp.types retTy⟩
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals
                f.locals cache₁).returnPlace stPop = (stCopied, .ok ()) := by
          dsimp only [ctrlHooks, vh, Miri.Interpreter.ExecutionControl.hooks, mkGenSimFrame]
          rw [h_ctx_rp]
          dsimp only [Miri.Interpreter.RuntimeStackPlace.toRuntimePlace]
          exact machineHooks_run_ok h_cp
        have h_clean := cleanup_goto_noop rp c f.retTarget? .Unreachable
          (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals
            f.locals cache₁) stCopied (by dsimp only [mkGenSimFrame]; exact h_ctx_rc)
        have h_clean' :
            Miri.Interpreter.CallMachine.cleanup
              (Miri.Interpreter.ExecutionMachine.withValidation
                (refExecutionConfig rp) refLimits).lifecycle c false
              (mkGenSimFrame rp ctx rbody f.blockIdx f.stmtIdx body.locals
                f.locals cache₁) stCopied = .ok .normal stCopied := h_clean
        have h_clean_run := machineHooks_run_ok h_clean'
        rw [h_res_ctrl]
        exact returnFromCurrentFrame_goto_ok ctrlHooks c st st₁ stPop stCopied stCopied _ _
          f.blockIdx f.stmtIdx (toMiriBasicBlock rp.types rbb) _ f.retTarget? .Unreachable
          h_st_cf h_mf_loc h_mf_bb (by dsimp only [toMiriBasicBlock]; exact h_rcl)
          h_ro_run h_pop_run h_cp_run h_clean_run (by dsimp only [mkGenSimFrame]; exact h_ctx_rc)
      cases decodeBody_local_mem_types h_bdec h_ret_ty with
      | intro _ h_ret_tid =>
      cases decodeBody_local_mem_types h_cbdec h_dst_ty with
      | intro _ h_dst_tid =>
      have h_ret_res := resolveTy_tyIdFor_of_mem h_ret_tid.2
      have h_dst_res := resolveTy_tyIdFor_of_mem h_dst_tid.2
      have h_clen := SlotsMatchTys.length_eq h_cinv
      cases getElem?_some_of_length_eq h_clen.symm h_dst_ty with
      | intro dstSlot h_dst_sl =>
      have h_ret_supp : isSupportedScalarOrUnitTy retTy = true :=
        list_all_mirGetElem? h_supp h_ret_ty
      have h_dst_supp : isSupportedScalarOrUnitTy dstTy = true :=
        list_all_mirGetElem? h_csupp h_dst_ty
      have h_sm_ret : SlotMatchesTy retTy (.immediate optRet) :=
        SlotsMatchTys.getElem? h_inv h_ret_ty h_sl0
      have h_copy := copyRuntimePlace_imm_to_local_transmute rp c
        callerCtx'
        callerRbody caller.blockIdx caller.stmtIdx callerBody.locals
        caller.locals callerCache amem mem ctrl cm dst.localId retTy dstTy
        optRet dstSlot h_dst_ty h_dst_sl h_dst_c h_ret_res.2 h_dst_res.2
        h_dst_supp h_cinv h_sm_ret h_eq_ty
      dsimp only [callerCtx'] at h_copy
      rw [← h_stPop_caller] at h_copy
      cases optRet with
      | none =>
        cases h_copy with
        | intro err h_rest =>
          cases h_rest with
          | intro st' h_pair =>
            exact ⟨err, st', h_step_copy_err err st' h_pair.1, h_pair.2⟩
      | some retVal =>
        dsimp only
        rw [h_ret_dst]
        dsimp only
        rw [h_dst_proj]
        dsimp only [Bool.not, ite_false_eq]
        rw [h_caller_body]
        dsimp only
        rw [h_dst_ty]
        dsimp only
        dsimp only at h_copy
        cases h_wp : writePlace caller.locals amem dst.localId dstTy retVal with
        | error k =>
          rw [h_wp] at h_copy
          cases h_copy with
          | intro err h_rest =>
            cases h_rest with
            | intro st' h_pair =>
              exact ⟨err, st', h_step_copy_err err st' h_pair.1, h_pair.2⟩
        | ok pair =>
          cases pair with
          | mk callerLocals' amem' =>
            have h_amem' : amem' = amem :=
              writePlace_ok_mem_eq_of_slotsMatchTys h_cinv h_dst_ty h_wp
            rw [h_amem'] at h_wp
            rw [h_wp] at h_copy
            dsimp only at h_copy
            let stCopied := mkGenSimState rp callerCtx'
              callerRbody caller.blockIdx caller.stmtIdx callerBody.locals
              callerLocals' callerCache mem ctrl cm
            have h_res_ret := h_step_copy_ok stCopied h_copy
            cases h_rtgt : f.retTarget? with
            | none =>
              rw [h_rtgt] at h_res_ret
              exact ⟨_, _, h_res_ret, rfl⟩
            | some tgt =>
              refine ⟨tgt, callerLocals', ?_, ?_⟩
              · rw [h_amem']
              rw [h_rtgt] at h_res_ret
              rw [h_res_ret]
              exact goToBlock_mkGenSimState rp callerCtx'
                callerRbody caller.blockIdx tgt caller.stmtIdx callerBody.locals
                callerLocals' callerCache mem ctrl cm h_caller_loc
end StmtTermStepInternal

end Anneal.MirCorrespondence
