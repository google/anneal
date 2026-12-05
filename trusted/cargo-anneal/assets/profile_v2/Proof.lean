-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Spec
public import Expected
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem ite_bool_false {α : Type u} {b : Bool} {t f : α}
    (h : b = false) : (if b = true then t else f) = f := by
  rw [h]
  rfl

private theorem nat_max_zero (n : Nat) : Nat.max n 0 = n := by
  change (if n ≤ 0 then 0 else n) = n
  cases n with
  | zero => rfl
  | succ k =>
    have hGt : ¬ (k + 1 ≤ 0) := fun h => nomatch h
    change (if k + 1 ≤ 0 then 0 else k + 1) = k + 1
    exact if_neg hGt

private theorem loadU32_ok (cm : CallerMemory) (pv : PtrVal) (aid : AllocId)
    (a : Allocation)
    (hFind : findAllocation aid cm.allocations = some a)
    (hLive : a.live = true)
    (hBounds : isInBounds a pv.offsetBytes.toNat 4 = true)
    (hAlign : isAligned a pv.offsetBytes.toNat 2 = true)
    (hInit : isSliceAllInit ((a.bytes.drop pv.offsetBytes.toNat).take 4) = true) :
    ∃ sv : ScalarVal,
      loadIndirectV2 (entryMemoryWithCaller cm) (.int .i32 false)
        ⟨aid, pv.offsetBytes.toNat⟩ = .ok (some (.scalar sv)) ∧
      checkValV2 (.scalar sv) (.int .i32 false) = true := by
  unfold loadIndirectV2
  rw [show layoutOfTyV2 (.int .i32 false) = some ⟨4, 2⟩ from rfl]
  dsimp only
  have hRead : readBytes (entryMemoryWithCaller cm) ⟨aid, pv.offsetBytes.toNat⟩ 4 2 =
      .ok ((a.bytes.drop pv.offsetBytes.toNat).take 4) :=
    readBytes_ok_of_alloc (m := entryMemoryWithCaller cm) hFind hLive hBounds hAlign
  rw [hRead]
  have hLe : pv.offsetBytes.toNat + 4 ≤ a.bytes.length := by
    unfold isInBounds at hBounds
    exact Nat.le_of_ble_eq_true hBounds
  have hTakeLen := list_drop_take_four_len pv.offsetBytes.toNat a.bytes hLe
  match isSliceAllInit_take_four _ hTakeLen hInit with
  | ⟨b0, b1, b2, b3, p0, p1, p2, p3, hEq⟩ =>
    rw [hEq]
    have hTrunc := truncateBits_i32_of_lt (decodeUInt_little_four_lt b0 b1 b2 b3)
    have hBne :
        (truncateBits IntWidth.i32
            (BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3])) !=
          BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3])) = false := by
      rw [hTrunc]
      exact bne_self_eq_false _
    have hDec : decodeValV2 profileV2TargetEndian (.int .i32 false)
        [.init b0 p0, .init b1 p1, .init b2 p2, .init b3 p3] =
        .ok (some (.scalar ⟨.i32, false,
          truncateBits .i32
            (BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3]))⟩)) := by
      change (match (if (truncateBits .i32
            (BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3])) !=
            BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3])) then
            Except.error FaultKind.unsupported
          else
            Except.ok (Val.scalar ⟨.i32, false,
              truncateBits .i32
                (BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3]))⟩)) with
        | Except.ok v => Except.ok (some v)
        | Except.error k => Except.error k) = _
      rw [ite_bool_false hBne]
    refine ⟨_, hDec, ?_⟩
    unfold checkValV2 checkVal Val.ty?
    dsimp only
    rw [hTrunc]
    have hEq :
        (truncateBits .i32
            (BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3])) ==
          BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3])) = true := by
      rw [hTrunc]; exact beq_self_eq_true _
    change (match (if (truncateBits .i32
          (BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3])) ==
          BitVec.ofNat 128 (decodeUInt TargetEndian.little [b0, b1, b2, b3])) then
          some (MirTy.int .i32 false) else none) with
      | some vTy => MirTy.beq vTy (.int .i32 false)
      | none => false) = true
    rw [hEq]; rfl

private theorem loadU32_correct (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q)
    (hSafe : Spec.loadU32Safety q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q ∧
    match q.args with
    | [.ptr pv] =>
      match pv.allocId with
      | none => False
      | some aid =>
        ∃ v : Val,
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.int .i32 false)
            ⟨aid, pv.offsetBytes.toNat⟩ = .ok (some v) ∧
          BehaviorV2 (entryProgForBody Captured.program 0) q
            (TerminalOut.returned ⟨v, q.callerMem⟩)
    | _ => False := by
  have hCallerValid := hValid.1
  have hArgsMatch := hValid.2.1
  have hRefs := hValid.2.2.1
  have hDisj := hValid.2.2.2.1
  cases q with
  | mk args cm =>
    dsimp only at hCallerValid hArgsMatch hRefs hDisj
    unfold Spec.loadU32Safety at hSafe
    dsimp only at hSafe
    cases args with
    | nil => exact False.elim hSafe
    | cons a0 rest =>
      cases rest with
      | cons _ _ => cases a0 <;> (change False at hSafe; exact False.elim hSafe)
      | nil =>
        cases a0 with
        | scalar _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _ | rangeTo _
        | rangeFrom _ | range _ _
        | optionVal _ | bool _ | char _ | ordering _ | unit | enumVal _ _
        | tuple _ | array _ | bytes _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => exact False.elim hSafe
        | ptr pv =>
          dsimp only at hSafe
          cases hAid : pv.allocId with
          | none => rw [hAid] at hSafe; exact False.elim hSafe
          | some aid =>
            rw [hAid] at hSafe
            dsimp only at hSafe
            match hSafe with
            | ⟨a, hFind, hLive, hBounds, hAlign, hInit⟩ =>
              match loadU32_ok cm pv aid a hFind hLive hBounds hAlign hInit with
              | ⟨sv, hLoad, hVWf⟩ =>
                have hEntryEq0 :
                    entryMemoryForArgsV2 cm
                      ((Captured.body_0.locals.drop 1).take Captured.body_0.argumentCount)
                      [.ptr pv] = entryMemoryWithCaller cm := by
                  apply entryMemoryForArgsV2_eq_entryMemoryWithCaller
                  dsimp only [maxValPtrAllocIdList, maxValPtrAllocId]
                  rw [hAid]
                  dsimp only [Option.getD]
                  have hMax0 : Nat.max aid 0 = aid := nat_max_zero aid
                  rw [hMax0]
                  exact entryMemoryWithCaller_nextAllocId_ge_succ hFind
                have hStep0 :
                    initStateV2 (entryProgForBody Captured.program 0) ⟨[.ptr pv], cm⟩ =
                      .ok (stateV2
                        (frameV2 0 0 0 [.immediate none, .immediate (some (.ptr pv))])
                        cm (entryMemoryWithCaller cm)) := by
                  rw [← hEntryEq0]
                  exact initStateV2_ok_of (p := entryProgForBody Captured.program 0)
                    (q := ⟨[.ptr pv], cm⟩) (body := Captured.body_0)
                    rfl rfl hCallerValid rfl rfl rfl rfl rfl rfl rfl rfl
                    hArgsMatch hRefs hDisj
                have hReadP : readPlaceV2 Captured.body_0.locals
                    [.immediate none, .immediate (some (.ptr pv))]
                    (entryMemoryWithCaller cm) false ⟨1, [.deref]⟩ =
                    .ok (.int .i32 false, some (.scalar sv),
                      [.immediate none, .immediate (some (.ptr pv))],
                      entryMemoryWithCaller cm) := by
                  unfold readPlaceV2
                  change (match pv.allocId with
                    | none => _
                    | some aid =>
                      match loadIndirectV2 (entryMemoryWithCaller cm)
                          (MirTy.int IntWidth.i32 false) ⟨aid, pv.offsetBytes.toNat⟩ with
                      | Except.error k => Except.error k
                      | Except.ok optVal =>
                        Except.ok (MirTy.int IntWidth.i32 false, optVal,
                          [LocalSlot.immediate none, LocalSlot.immediate (some (Val.ptr pv))],
                          entryMemoryWithCaller cm)) = _
                  rw [hAid]
                  dsimp only
                  rw [hLoad]
                have hStep1 : evalStepV2 (entryProgForBody Captured.program 0)
                    (stateV2
                      (frameV2 0 0 0 [.immediate none, .immediate (some (.ptr pv))])
                      cm (entryMemoryWithCaller cm)) =
                    .step (stateV2
                      (frameV2 0 0 1
                        [.immediate (some (Val.scalar sv)), .immediate (some (.ptr pv))])
                      cm (entryMemoryWithCaller cm)) := by
                  refine evalStepV2_assign_local rfl rfl rfl rfl ?_
                    (writePlaceDestV2_immediate_ok
                      (locals := [.immediate none, .immediate (some (.ptr pv))]) hVWf rfl rfl)
                  unfold evalRvalueV2 evalOperandToSlotV2
                  dsimp only
                  rw [hReadP]; rfl
                have hStep2 : evalStepV2 (entryProgForBody Captured.program 0)
                    (stateV2
                      (frameV2 0 0 1
                        [.immediate (some (Val.scalar sv)), .immediate (some (.ptr pv))])
                      cm (entryMemoryWithCaller cm)) =
                    .done (.returned ⟨.scalar sv, cm⟩) := by
                  change StepResult.done
                    (TerminalOut.returned
                      ⟨.scalar sv,
                        extractReturnMemoryV2 cm (entryMemoryWithCaller cm) _⟩) = _
                  rw [extractReturnMemoryV2_entry_eq _ hCallerValid]
                have hRes := wellFormed_and_behaviorV2_of_runsV2 hStep0
                  (runsV2_step hStep1 (runsV2_done hStep2 rfl))
                refine ⟨hRes.1, ?_⟩
                dsimp only
                rw [hAid]
                exact ⟨.scalar sv, hLoad, hRes.2⟩

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hFound
    cases defId with
    | zero =>
      have hEq : Captured.body_0 = body := Option.some.inj hFound
      subst hEq
      refine ⟨hFound, rfl, fun q hValid hSafe => ?_⟩
      exact (loadU32_correct q hValid (hSafe rfl)).1
    | succ _ => cases hFound
  · intro q hValid hSafe
    exact (loadU32_correct q hValid hSafe).2

end Proof
