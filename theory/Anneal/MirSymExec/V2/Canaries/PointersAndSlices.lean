-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2
public import Anneal.MirSymExec.V2.Canaries.Common

/-!
# Pointer Arithmetic, Slice Deref & Aliasing Canaries (`Anneal.MirSymExec.V2.Canaries.PointersAndSlices`)

Exercises `.coreCall .ptrAdd`, `.cast .ptrToPtr`, `.fakeAddressOf`,
`.unaryOp .ptrMetadata`, dynamic and constant-index slice element derefs,
and fail-closed promoted-indirect and aliasing negative controls (Canary 13).
-/

public section

namespace Anneal.MirSymExec.V2.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.MirSymExec.V2

/-! ## Canary 13: Pointer Arithmetic, Casts, Slices, & Fail-Closed Negative Controls -/

@[expose] def ptrOpsBody : Body :=
  mkCanaryBody "canary::ptr_ops"
    [u8Ty, ptrConstU32Ty, .int .isize false, .rawPtr .shared u8Ty, u8Ty, .unit] 2
    [ { statements := [.storageLive 3, .storageLive 4, .storageLive 5]
        terminator := .coreCall (.ptrAdd .shared u32Ty)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨1, []⟩ (some 1) .continue_ }
    , { statements :=
          [ .assign ⟨3, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr .shared u8Ty))
          , .assign ⟨5, []⟩ (.unaryOp .ptrMetadata (.copy ⟨3, []⟩))
          , .assign ⟨0, []⟩ (.use (.copy ⟨3, [.deref]⟩))
          , .storageDead 5, .storageDead 4, .storageDead 3 ]
        terminator := .return_ } ]

@[expose] def ptrOpsProg : Program := mkCanaryProg ptrOpsBody

private theorem canary_ptr_ops_tree :
    symExecTreeV2 ptrOpsBody SymCutConfigV2.empty 16
        (initSymFrameV2 0 ptrOpsBody) [] =
      .ok (.ret u8Ty (.load .entry (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
          (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) u8Ty)
        [ .ptrAddInBounds .entry u32Ty (.arg 0) (.arg 1)
        , .checkVal (.ptrAdd .entry u32Ty (.arg 0) (.arg 1)) ptrConstU32Ty
        , .checkVal (.ptrAdd .entry u32Ty (.arg 0) (.arg 1)) ptrConstU32Ty
        , .checkVal (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
            (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) (.rawPtr .shared u8Ty)
        , .checkVal (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
            (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) (.rawPtr .shared u8Ty)
        , .checkVal (.conc .unit) .unit
        , .readable .entry (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
            (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) u8Ty
        , .checkVal (.load .entry (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
            (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) u8Ty) u8Ty ] .entry) := rfl

/-- End-to-end Stage-B verification of `ptrOpsBody` (`.ptrAdd` + `.ptrToPtr` +
`.ptrMetadata` + load) via `symExecV2_exact_of_tree_forArgs`. -/
theorem canary_ptr_ops_verified (q : Query)
    (hValid : ValidEntryArgsV2 ptrOpsBody q)
    (p p' : PtrVal) (cntSv bSv : ScalarVal)
    (hArgs : q.args = [.ptr p, .scalar cntSv])
    (hAdd : ptrAddInMem
      (entryMemoryForArgsV2 q.callerMem
        [ptrConstU32Ty, .int .isize false] q.args)
      4 p cntSv.bits.toNat = .ok p')
    (hRead : readMemPtrV2
      (entryMemoryForArgsV2 q.callerMem
        [ptrConstU32Ty, .int .isize false] q.args)
      u8Ty p' = .ok (.scalar bSv))
    (hChkB : checkValV2 (.scalar bSv) u8Ty = true) :
    WellFormedV2 (entryProgForBody ptrOpsProg 0) q ∧
      BehaviorV2 (entryProgForBody ptrOpsProg 0) q
        (.returned ⟨.scalar bSv, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody ptrOpsProg 0) q
        (fun o => o = .returned ⟨.scalar bSv, q.callerMem⟩) := by
  let base := entryMemoryForArgsV2 q.callerMem
    [ptrConstU32Ty, .int .isize false] q.args
  have hMatch : checkArgsMatchV2 [.ptr p, .scalar cntSv]
      [ptrConstU32Ty, .int .isize false] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  have hChkP : checkValV2 (.ptr p) ptrConstU32Ty = true :=
    ((Bool.and_eq_true _ _).mp hMatch).1
  have hWidthEq : p'.width = p.width := by
    unfold ptrAddInMem at hAdd
    dsimp only at hAdd
    cases hLt : Nat.blt (cntSv.bits.toNat * 4) isizeMaxBytes with
    | false => rw [hLt, Bool.not_false, ite_bool_true rfl] at hAdd; cases hAdd
    | true =>
      rw [hLt, Bool.not_true, ite_bool_false rfl] at hAdd
      cases hAid : p.allocId with
      | none =>
        rw [hAid] at hAdd
        dsimp only at hAdd
        cases hZ : Nat.beq (cntSv.bits.toNat * 4) 0 with
        | false => rw [hZ, ite_bool_false rfl] at hAdd; cases hAdd
        | true => rw [hZ, ite_bool_true rfl] at hAdd; cases hAdd; rfl
      | some aid =>
        rw [hAid] at hAdd
        dsimp only at hAdd
        cases hFind : findAllocation aid
            (entryMemoryForArgsV2 q.callerMem
              [ptrConstU32Ty, .int .isize false] q.args).allocations with
        | none => rw [hFind] at hAdd; cases hAdd
        | some a =>
          rw [hFind] at hAdd
          dsimp only at hAdd
          cases hLive : (!a.live || !Nat.ble (p.offsetBytes.toNat + cntSv.bits.toNat * 4)
              a.bytes.length) with
          | true => rw [hLive, ite_bool_true rfl] at hAdd; cases hAdd
          | false => rw [hLive, ite_bool_false rfl] at hAdd; cases hAdd; rfl
  have hChkP'U32 : checkValV2 (.ptr p') ptrConstU32Ty = true := by
    dsimp only [checkValV2, ptrConstU32Ty, u32Ty, isUnsizedTy] at hChkP
    dsimp only [checkValV2, ptrConstU32Ty, u32Ty, isUnsizedTy]
    rw [hWidthEq]; exact hChkP
  have hChkP'U8 : checkValV2 (.ptr p') (.rawPtr .shared u8Ty) = true := by
    dsimp only [checkValV2, ptrConstU32Ty, u32Ty, u8Ty, isUnsizedTy] at hChkP
    dsimp only [checkValV2, ptrConstU32Ty, u32Ty, u8Ty, isUnsizedTy]
    rw [hWidthEq]; exact hChkP
  have hArgLen : ∀ k, k < ptrOpsBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.ptr p, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.scalar cntSv, rfl⟩
      | succ k2 =>
        exact False.elim (Nat.not_lt_zero k2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  have hEv0 : (SymValV2.arg 0).evalFrom q.args base = some (.ptr p) := by
    rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hEv1 : (SymValV2.arg 1).evalFrom q.args base = some (.scalar cntSv) := by
    rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hEvAdd : (SymValV2.ptrAdd .entry u32Ty (.arg 0) (.arg 1)).evalFrom
      q.args base = some (.ptr p') := by
    rw [SymValV2.evalFrom_ptrAdd]
    change (match (SymMemV2.entry).evalFrom q.args base with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalFrom q.args base with
        | none => none
        | some pv =>
          match (SymValV2.arg 1).evalFrom q.args base with
          | none => none
          | some cv => valPtrAddMem? ms u32Ty pv cv) = some (.ptr p')
    rw [show (SymMemV2.entry).evalFrom q.args base = some base from rfl,
      hEv0, hEv1]
    dsimp only [valPtrAddMem?]
    rw [show layoutOfTyV2 u32Ty = some ⟨4, 2⟩ from rfl]
    dsimp only
    rw [hAdd]
  have hEvCast : (SymValV2.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
      (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))).evalFrom q.args base =
        some (.ptr p') := by
    rw [SymValV2.evalFrom_ptrToPtr, hEvAdd]
    rfl
  have hEvLoad : (SymValV2.load .entry
      (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
        (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) u8Ty).evalFrom
      q.args base = some (.scalar bSv) := by
    rw [SymValV2.evalFrom_load]
    change (match (SymMemV2.entry).evalFrom q.args base with
      | none => none
      | some ms =>
        match (SymValV2.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
            (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))).evalFrom q.args base with
        | none => none
        | some pv => valLoadMem? ms u8Ty pv) = some (.scalar bSv)
    rw [show (SymMemV2.entry).evalFrom q.args base = some base from rfl,
      hEvCast]
    dsimp only [valLoadMem?]
    rw [hRead]
  exact symExecV2_exact_of_tree_forArgs
    (p := ptrOpsProg) (defId := 0) (body := ptrOpsBody) (q := q)
    (out := .returned ⟨.scalar bSv, q.callerMem⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid hArgLen canary_ptr_ops_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    (SymTreeHoldsV2From.ret_entry
      ⟨⟨base, ⟨4, 2⟩, p, cntSv, p', rfl, rfl, hEv0, hEv1, hAdd⟩,
        ⟨.ptr p', hEvAdd, hChkP'U32⟩, ⟨.ptr p', hEvAdd, hChkP'U32⟩,
        ⟨.ptr p', hEvCast, hChkP'U8⟩, ⟨.ptr p', hEvCast, hChkP'U8⟩,
        ⟨.unit, rfl, rfl⟩,
        ⟨base, p', .scalar bSv, rfl, hEvCast, hRead⟩,
        ⟨.scalar bSv, hEvLoad, hChkB⟩, trivial⟩
      (extractCallerMemory_entryForArgs q.callerMem
        [ptrConstU32Ty, .int .isize false] q.args hValid.1)
      hEvLoad rfl rfl rfl)

@[expose] def sliceDynElemBody : Body :=
  mkCanaryBody "canary::slice_dyn_elem"
    [u8Ty, .ref .mut (.slice u8Ty), .int .isize false] 2
    [ { statements :=
          [ .assign ⟨1, [.deref, .index 2]⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 7)⟩))
          , .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .index 2]⟩)) ]
        terminator := .return_ } ]

@[expose] def sliceDynElemProg : Program := mkCanaryProg sliceDynElemBody

@[expose] def sliceConstIdxBody : Body :=
  mkCanaryBody "canary::slice_const_idx"
    [u8Ty, .ref .mut (.slice u8Ty)] 1
    [ { statements :=
          [ .assign ⟨1, [.deref, .constantIndex 0 2 false]⟩
              (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 9)⟩))
          , .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .constantIndex 0 2 false]⟩)) ]
        terminator := .return_ } ]

@[expose] def sliceConstIdxProg : Program := mkCanaryProg sliceConstIdxBody

private theorem canary_slice_elem_trees :
    (let ptr0 := SymValV2.sliceDynElemPtr .entry u8Ty (.arg 0) (.arg 1)
     let v7 := SymValV2.conc (.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩)
     let mem1 := SymMemV2.store .entry ptr0 u8Ty v7
     let ptr1 := SymValV2.sliceDynElemPtr mem1 u8Ty (.arg 0) (.arg 1)
     symExecTreeV2 sliceDynElemBody SymCutConfigV2.empty 10
         (initSymFrameV2 0 sliceDynElemBody) [] =
       .ok (.ret u8Ty (.load mem1 ptr1 u8Ty)
         [ .sliceDynElemValid .entry u8Ty (.arg 0) (.arg 1)
         , .writable .entry ptr0 u8Ty v7
         , .sliceDynElemValid mem1 u8Ty (.arg 0) (.arg 1)
         , .readable mem1 ptr1 u8Ty
         , .checkVal (.load mem1 ptr1 u8Ty) u8Ty ] mem1)) ∧
    (let ptr0 := SymValV2.sliceConstElemPtr .entry u8Ty (.arg 0) 0 2 false
     let v9 := SymValV2.conc (.scalar ⟨.i8, false, BitVec.ofNat 128 9⟩)
     let mem1 := SymMemV2.store .entry ptr0 u8Ty v9
     let ptr1 := SymValV2.sliceConstElemPtr mem1 u8Ty (.arg 0) 0 2 false
     symExecTreeV2 sliceConstIdxBody SymCutConfigV2.empty 10
         (initSymFrameV2 0 sliceConstIdxBody) [] =
       .ok (.ret u8Ty (.load mem1 ptr1 u8Ty)
         [ .sliceConstElemValid .entry u8Ty (.arg 0) 0 2 false
         , .writable .entry ptr0 u8Ty v9
         , .sliceConstElemValid mem1 u8Ty (.arg 0) 0 2 false
         , .readable mem1 ptr1 u8Ty
         , .checkVal (.load mem1 ptr1 u8Ty) u8Ty ] mem1)) := ⟨rfl, rfl⟩

/-- End-to-end Stage-B verification of `sliceDynElemBody` (`[.deref, .index]`
store followed by read-after-write load). -/
theorem canary_slice_dyn_elem_verified (q : Query)
    (hValid : ValidEntryArgsV2 sliceDynElemBody q)
    (p : PtrVal) (len : UInt64) (idxSv : ScalarVal)
    (aid : AllocId) (offOut : Nat) (mem1 : MemoryState)
    (hArgs : q.args = [.slicePtr p len, .scalar idxSv])
    (hAddr0 : sliceElemAddrV2 (entryMemoryWithCaller q.callerMem) u8Ty p
      len.toNat [.constantIndex idxSv.bits.toNat (idxSv.bits.toNat + 1) false] =
        .ok (u8Ty, aid, offOut))
    (hOff : Nat.blt offOut (Nat.pow 2 64) = true)
    (hWr : writeMemPtrV2 (entryMemoryWithCaller q.callerMem) u8Ty
      ⟨some aid, UInt64.ofNat offOut, .isize⟩
      (.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩) = .ok mem1)
    (hAddr1 : sliceElemAddrV2 mem1 u8Ty p len.toNat
      [.constantIndex idxSv.bits.toNat (idxSv.bits.toNat + 1) false] =
        .ok (u8Ty, aid, offOut)) :
    let out : TerminalOut :=
      .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩,
        extractCallerMemory q.callerMem mem1⟩
    WellFormedV2 (entryProgForBody sliceDynElemProg 0) q ∧
      BehaviorV2 (entryProgForBody sliceDynElemProg 0) q out ∧
      SatisfiesPostV2 (entryProgForBody sliceDynElemProg 0) q (fun o => o = out) := by
  have hMatch : checkArgsMatchV2 [.slicePtr p len, .scalar idxSv]
      [.ref .mut (.slice u8Ty), .int .isize false] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  have hChkIdx : checkValV2 (.scalar idxSv) (.int .isize false) = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).1
  let ⟨idxSv', hEqI, hWI, hSI, _⟩ := checkValV2_int_inv hChkIdx
  cases hEqI
  have hArgLen : ∀ k, k < sliceDynElemBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.slicePtr p len, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.scalar idxSv, rfl⟩
      | succ k2 =>
        exact False.elim (Nat.not_lt_zero k2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  let v7 : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 7⟩
  let ptrV : PtrVal := ⟨some aid, UInt64.ofNat offOut, .isize⟩
  let ptr0 := SymValV2.sliceDynElemPtr .entry u8Ty (.arg 0) (.arg 1)
  let mem1S := SymMemV2.store .entry ptr0 u8Ty (.conc v7)
  let ptr1 := SymValV2.sliceDynElemPtr mem1S u8Ty (.arg 0) (.arg 1)
  have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
      some (.slicePtr p len) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEv1 : (SymValV2.arg 1).evalInMem q.args q.callerMem =
      some (.scalar idxSv) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEvPtr0 : ptr0.evalInMem q.args q.callerMem = some (.ptr ptrV) := by
    rw [SymValV2.evalInMem_sliceDynElemPtr]
    change (match (SymMemV2.entry).eval q.args q.callerMem with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalInMem q.args q.callerMem with
        | none => none
        | some sv =>
          match (SymValV2.arg 1).evalInMem q.args q.callerMem with
          | none => none
          | some iv => valSliceDynElemPtr? ms u8Ty sv iv) = some (.ptr ptrV)
    rw [show (SymMemV2.entry).eval q.args q.callerMem =
      some (entryMemoryWithCaller q.callerMem) from rfl, hEv0, hEv1]
    dsimp only [valSliceDynElemPtr?]
    rw [hWI, hSI]
    rw [ite_bool_true (show (IntWidth.beq .isize .isize && !false) = true from rfl)]
    dsimp only [valSliceConstElemPtr?]
    rw [hAddr0]
    dsimp only
    rw [ite_bool_true hOff]
  have hMem1 : mem1S.eval q.args q.callerMem = some mem1 := by
    rw [SymMemV2.eval_store]
    change (match (SymMemV2.entry).eval q.args q.callerMem with
      | none => none
      | some ms =>
        match ptr0.evalInMem q.args q.callerMem with
        | none => none
        | some pv =>
          match (SymValV2.conc v7).evalInMem q.args q.callerMem with
          | none => none
          | some v => valStoreMem? ms u8Ty pv v) = some mem1
    rw [show (SymMemV2.entry).eval q.args q.callerMem =
      some (entryMemoryWithCaller q.callerMem) from rfl, hEvPtr0,
      SymValV2.evalInMem_conc]
    dsimp only [valStoreMem?]
    rw [hWr]
  have hEvPtr1 : ptr1.evalInMem q.args q.callerMem = some (.ptr ptrV) := by
    rw [SymValV2.evalInMem_sliceDynElemPtr]
    change (match mem1S.eval q.args q.callerMem with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalInMem q.args q.callerMem with
        | none => none
        | some sv =>
          match (SymValV2.arg 1).evalInMem q.args q.callerMem with
          | none => none
          | some iv => valSliceDynElemPtr? ms u8Ty sv iv) = some (.ptr ptrV)
    rw [hMem1, hEv0, hEv1]
    dsimp only [valSliceDynElemPtr?]
    rw [hWI, hSI]
    rw [ite_bool_true (show (IntWidth.beq .isize .isize && !false) = true from rfl)]
    dsimp only [valSliceConstElemPtr?]
    rw [hAddr1]
    dsimp only
    rw [ite_bool_true hOff]
  have hReadSame : readMemPtrV2 mem1 u8Ty ptrV = .ok v7 :=
    readMemPtrV2_writeMemPtrV2_int_same hWr
  have hEvLoad : (SymValV2.load mem1S ptr1 u8Ty).evalInMem q.args q.callerMem =
      some v7 := by
    rw [SymValV2.evalInMem_load, hMem1, hEvPtr1]
    dsimp only [valLoadMem?]
    rw [hReadSame]
  exact symExecV2_exact_of_tree
    (p := sliceDynElemProg) (defId := 0) (body := sliceDynElemBody) (q := q)
    (out := .returned ⟨v7, extractCallerMemory q.callerMem mem1⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_slice_elem_trees.1
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨entryMemoryWithCaller q.callerMem, p, len, idxSv, aid, offOut,
        rfl, hEv0, hEv1, hWI, hSI, hAddr0, hOff⟩,
      ⟨entryMemoryWithCaller q.callerMem, ptrV, v7, mem1,
        rfl, hEvPtr0, rfl, rfl, hWr⟩,
      ⟨mem1, p, len, idxSv, aid, offOut,
        hMem1, hEv0, hEv1, hWI, hSI, hAddr1, hOff⟩,
      ⟨mem1, ptrV, v7, hMem1, hEvPtr1, hReadSame⟩,
      ⟨v7, hEvLoad, rfl⟩, trivial⟩,
      mem1, v7, hMem1, hEvLoad, rfl, rfl, rfl⟩

/-- End-to-end Stage-B verification of `sliceConstIdxBody`
(`[.deref, .constantIndex]` store followed by read-after-write load). -/
theorem canary_slice_const_idx_verified (q : Query)
    (hValid : ValidEntryArgsV2 sliceConstIdxBody q)
    (p : PtrVal) (len : UInt64) (aid : AllocId) (offOut : Nat)
    (mem1 : MemoryState)
    (hArgs : q.args = [.slicePtr p len])
    (hAddr0 : sliceElemAddrV2 (entryMemoryWithCaller q.callerMem) u8Ty p
      len.toNat [.constantIndex 0 2 false] = .ok (u8Ty, aid, offOut))
    (hOff : Nat.blt offOut (Nat.pow 2 64) = true)
    (hWr : writeMemPtrV2 (entryMemoryWithCaller q.callerMem) u8Ty
      ⟨some aid, UInt64.ofNat offOut, .isize⟩
      (.scalar ⟨.i8, false, BitVec.ofNat 128 9⟩) = .ok mem1)
    (hAddr1 : sliceElemAddrV2 mem1 u8Ty p len.toNat
      [.constantIndex 0 2 false] = .ok (u8Ty, aid, offOut)) :
    let out : TerminalOut :=
      .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 9⟩,
        extractCallerMemory q.callerMem mem1⟩
    WellFormedV2 (entryProgForBody sliceConstIdxProg 0) q ∧
      BehaviorV2 (entryProgForBody sliceConstIdxProg 0) q out ∧
      SatisfiesPostV2 (entryProgForBody sliceConstIdxProg 0) q (fun o => o = out) := by
  have hArgLen : ∀ k, k < sliceConstIdxBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.slicePtr p len, rfl⟩
    | succ k1 => exact False.elim (Nat.not_lt_zero k1 (Nat.lt_of_succ_lt_succ hk))
  let v9 : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 9⟩
  let ptrV : PtrVal := ⟨some aid, UInt64.ofNat offOut, .isize⟩
  let ptr0 := SymValV2.sliceConstElemPtr .entry u8Ty (.arg 0) 0 2 false
  let mem1S := SymMemV2.store .entry ptr0 u8Ty (.conc v9)
  let ptr1 := SymValV2.sliceConstElemPtr mem1S u8Ty (.arg 0) 0 2 false
  have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
      some (.slicePtr p len) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEvPtr0 : ptr0.evalInMem q.args q.callerMem = some (.ptr ptrV) := by
    rw [SymValV2.evalInMem_sliceConstElemPtr]
    change (match (SymMemV2.entry).eval q.args q.callerMem with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalInMem q.args q.callerMem with
        | none => none
        | some sv => valSliceConstElemPtr? ms u8Ty sv 0 2 false) = some (.ptr ptrV)
    rw [show (SymMemV2.entry).eval q.args q.callerMem =
      some (entryMemoryWithCaller q.callerMem) from rfl, hEv0]
    dsimp only [valSliceConstElemPtr?]
    rw [hAddr0]; dsimp only; rw [ite_bool_true hOff]
  have hMem1 : mem1S.eval q.args q.callerMem = some mem1 := by
    rw [SymMemV2.eval_store]
    change (match (SymMemV2.entry).eval q.args q.callerMem with
      | none => none
      | some ms =>
        match ptr0.evalInMem q.args q.callerMem with
        | none => none
        | some pv =>
          match (SymValV2.conc v9).evalInMem q.args q.callerMem with
          | none => none
          | some v => valStoreMem? ms u8Ty pv v) = some mem1
    rw [show (SymMemV2.entry).eval q.args q.callerMem =
      some (entryMemoryWithCaller q.callerMem) from rfl, hEvPtr0,
      SymValV2.evalInMem_conc]
    dsimp only [valStoreMem?]
    rw [hWr]
  have hEvPtr1 : ptr1.evalInMem q.args q.callerMem = some (.ptr ptrV) := by
    rw [SymValV2.evalInMem_sliceConstElemPtr]
    change (match mem1S.eval q.args q.callerMem with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalInMem q.args q.callerMem with
        | none => none
        | some sv => valSliceConstElemPtr? ms u8Ty sv 0 2 false) = some (.ptr ptrV)
    rw [hMem1, hEv0]
    dsimp only [valSliceConstElemPtr?]
    rw [hAddr1]; dsimp only; rw [ite_bool_true hOff]
  have hReadSame : readMemPtrV2 mem1 u8Ty ptrV = .ok v9 :=
    readMemPtrV2_writeMemPtrV2_int_same hWr
  have hEvLoad : (SymValV2.load mem1S ptr1 u8Ty).evalInMem q.args q.callerMem =
      some v9 := by
    rw [SymValV2.evalInMem_load, hMem1, hEvPtr1]
    dsimp only [valLoadMem?]
    rw [hReadSame]
  exact symExecV2_exact_of_tree
    (p := sliceConstIdxProg) (defId := 0) (body := sliceConstIdxBody) (q := q)
    (out := .returned ⟨v9, extractCallerMemory q.callerMem mem1⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_slice_elem_trees.2
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨entryMemoryWithCaller q.callerMem, p, len, aid, offOut,
        rfl, hEv0, hAddr0, hOff⟩,
      ⟨entryMemoryWithCaller q.callerMem, ptrV, v9, mem1,
        rfl, hEvPtr0, rfl, rfl, hWr⟩,
      ⟨mem1, p, len, aid, offOut, hMem1, hEv0, hAddr1, hOff⟩,
      ⟨mem1, ptrV, v9, hMem1, hEvPtr1, hReadSame⟩,
      ⟨v9, hEvLoad, rfl⟩, trivial⟩,
      mem1, v9, hMem1, hEvLoad, rfl, rfl, rfl⟩

@[expose] def fakeAddrBody : Body :=
  mkCanaryBody "canary::fake_addr_of"
    [.unit, .rawPtr .mut u8Ty, .rawPtr .shared u8Ty] 1
    [ { statements :=
          [ .storageLive 2
          , .assign ⟨2, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩)
          , .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.copy ⟨2, []⟩))
          , .storageDead 2 ]
        terminator := .return_ } ]

@[expose] def fakeAddrProg : Program := mkCanaryProg fakeAddrBody

private theorem canary_fake_addr_tree :
    symExecTreeV2 fakeAddrBody SymCutConfigV2.empty 8
        (initSymFrameV2 0 fakeAddrBody) [] =
      .ok (.ret .unit (.conc .unit)
        [ .checkVal (.arg 0) (.rawPtr .shared u8Ty)
        , .checkVal (.arg 0) (.rawPtr .shared u8Ty)
        , .checkVal (.conc .unit) .unit ] .entry) := rfl

/-- End-to-end Stage-B verification of a non-dereferencing raw-pointer body
(`fakeAddrBody`) via `symExecV2_exact_of_tree_forArgs`, holding unconditionally
even when the raw-pointer argument carries dangling provenance absent from
`q.callerMem.allocations` (`entryMemoryForArgsV2 ≠ entryMemoryWithCaller`). -/
theorem canary_fake_addr_verified (q : Query)
    (hValid : ValidEntryArgsV2 fakeAddrBody q) :
    ∃ p : PtrVal,
      q.args = [.ptr p] ∧
      WellFormedV2 (entryProgForBody fakeAddrProg 0) q ∧
      BehaviorV2 (entryProgForBody fakeAddrProg 0) q
        (.returned ⟨.unit, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody fakeAddrProg 0) q
        (fun o => o = .returned ⟨.unit, q.callerMem⟩) := by
  cases hArgs : q.args with
  | nil => have h := hValid.2.1; rw [hArgs] at h; cases h
  | cons a rest =>
    cases rest with
    | cons _ _ =>
      have h := hValid.2.1; rw [hArgs] at h
      have hR := ((Bool.and_eq_true _ _).mp h).2
      cases hR
    | nil =>
      have hMatch : checkArgsMatchV2 [a] [.rawPtr .mut u8Ty] = true := by
        have h := hValid.2.1; rw [hArgs] at h; exact h
      have hCa : checkValV2 a (.rawPtr .mut u8Ty) = true :=
        ((Bool.and_eq_true _ _).mp hMatch).1
      cases a with
      | ptr p =>
        let base := entryMemoryForArgsV2 q.callerMem [.rawPtr .mut u8Ty] q.args
        have hArgLen : ∀ k, k < fakeAddrBody.argumentCount →
            ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
          intro k hk
          cases k with
          | zero => rw [hArgs]; exact ⟨.ptr p, rfl⟩
          | succ k1 =>
            exact False.elim (Nat.not_lt_zero k1 (Nat.lt_of_succ_lt_succ hk))
        have hEv0 : (SymValV2.arg 0).evalFrom q.args base = some (.ptr p) := by
          rw [SymValV2.evalFrom_arg, hArgs]; rfl
        refine ⟨p, rfl, ?_⟩
        exact symExecV2_exact_of_tree_forArgs
          (p := fakeAddrProg) (defId := 0) (body := fakeAddrBody) (q := q)
          (out := .returned ⟨.unit, q.callerMem⟩)
          (onCutBlock := fun _ _ _ => False)
          (onCutCall := fun _ _ _ _ _ _ => False)
          rfl (by decide) hValid hArgLen canary_fake_addr_tree
          (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
          (SymTreeHoldsV2From.ret_entry
            ⟨⟨.ptr p, hEv0, hCa⟩, ⟨.ptr p, hEv0, hCa⟩, ⟨.unit, rfl, rfl⟩,
              trivial⟩
            (extractCallerMemory_entryForArgs q.callerMem
              [.rawPtr .mut u8Ty] q.args hValid.1)
            rfl rfl rfl rfl)
      | boxPtr _ optLen => cases optLen <;> cases hCa
      | optionVal optV => cases optV <;> cases hCa
      | bool _ | scalar _ | slicePtr _ _ | vec _ _ _
      | rangeTo _ | rangeFrom _ | range _ _ | char _
      | ordering _ | unit | enumVal _ _ | tuple _ | array _
      | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hCa

@[expose] def promotedIndirectBody : Body :=
  mkCanaryBody "canary::neg_promoted_indirect"
    [.rawPtr .shared u8Ty, u8Ty] 1
    [ { statements := [.assign ⟨0, []⟩ (.addressOf .shared ⟨1, []⟩)]
        terminator := .return_ } ]

/-- Negative control: taking the address of a local without `.deref` (promoted
`.indirect` slot) fails closed. -/
theorem canary_neg_promoted_indirect :
    symExecTreeV2 promotedIndirectBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 promotedIndirectBody) [] =
      .error (.unsupportedStmt (.assign ⟨0, []⟩ (.addressOf .shared ⟨1, []⟩))) :=
  rfl

@[expose] def arr4U8Ty : MirTy := .array u8Ty 4
@[expose] def ptrMutArr4Ty : MirTy := .rawPtr .mut arr4U8Ty

@[expose] def aliasCopyBody : Body :=
  mkCanaryBody "canary::neg_aliasing_deref" [u8Ty, ptrMutArr4Ty] 1
    [ { statements :=
          [ .assign ⟨1, [.deref]⟩ (.use (.copy ⟨1, [.deref]⟩))
          , .assign ⟨0, []⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 0)⟩)) ]
        terminator := .return_ } ]

/-- Pin that executing `*p = *p` (`memoryCopy` on `[u8; 4]`) emits the exact
`.nonOverlapping .entry (.arg 0) arr4U8Ty (.arg 0) arr4U8Ty` side obligation. -/
private theorem canary_alias_copy_tree_emits_nonoverlapping :
    let loadSv := SymValV2.load .entry (.arg 0) arr4U8Ty
    let z0 := SymValV2.conc (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩)
    symExecTreeV2 aliasCopyBody SymCutConfigV2.empty 6
        (initSymFrameV2 0 aliasCopyBody) [] =
      .ok (.ret u8Ty z0
        [ .nonOverlapping .entry (.arg 0) arr4U8Ty (.arg 0) arr4U8Ty
        , .readable .entry (.arg 0) arr4U8Ty
        , .writable .entry (.arg 0) arr4U8Ty loadSv
        , .checkVal z0 u8Ty ] (.store .entry (.arg 0) arr4U8Ty loadSv)) := rfl

/-- Negative control: the `.nonOverlapping` obligation emitted by
`canary_alias_copy_tree_emits_nonoverlapping` is unprovable for every
provenance pointer `p`. -/
theorem canary_neg_aliasing_obligation_false (q : Query) (p : PtrVal)
    (aid : AllocId) (hArgs : q.args = [.ptr p]) (hAid : p.allocId = some aid) :
    ¬ symObligationHoldsV2 q.args q.callerMem
        (.nonOverlapping .entry (.arg 0) arr4U8Ty (.arg 0) arr4U8Ty) := by
  intro hNon
  let ⟨_, _, _, pDst, pSrc, aidDst, aidSrc, _, hLD, hLS, hEvD, hEvS, hAD, hAS, hOv⟩ :=
    hNon
  rw [show layoutOfTyV2 arr4U8Ty = some ⟨4, 0⟩ from rfl] at hLD hLS
  cases hLD; cases hLS
  rw [SymValV2.evalFrom_arg, hArgs] at hEvD hEvS
  cases hEvD; cases hEvS
  rw [hAid] at hAD hAS
  cases hAD; cases hAS
  unfold copySpansOverlapV2 at hOv
  dsimp only at hOv
  rw [Nat.beq_refl, Bool.true_and] at hOv
  have hPlus : Nat.blt p.offsetBytes.toNat (p.offsetBytes.toNat + 4) = true :=
    Nat.ble_eq.mpr (Nat.lt_add_of_pos_right (by decide))
  rw [show (Nat.blt 0 4 && Nat.blt 0 4) = true from rfl, Bool.true_and,
    hPlus, Bool.true_and] at hOv
  cases hOv

end Anneal.MirSymExec.V2.Canaries

end
