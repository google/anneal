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
# Memory & Struct Aggregate Canaries (`Anneal.MirSymExec.V2.Canaries.MemoryAndStructs`)

Exercises `SymMemV2` store and read-after-write reasoning, `StructVal`
field projections, `.zeroSized` empty structs, fail-closed struct field move
rejection, and memory-copy struct construction (Canaries 10, 11, 16).
-/

public section

namespace Anneal.MirSymExec.V2.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.MirSymExec.V2

/-! ## Canary 10: `SymMemV2` Store & Read-After-Write (`*p = v; *p + *q`) -/

@[expose] def derefWriteReadBody : Body :=
  mkCanaryBody "canary::deref_write_read"
    [u32Ty, ptrMutU32Ty, ptrConstU32Ty, u32Ty, u32Ty, u32Ty] 3
    [ { statements :=
          [ .storageLive 4
          , .storageLive 5
          , .assign ⟨1, [.deref]⟩ (.use (.copy ⟨3, []⟩))
          , .assign ⟨4, []⟩ (.use (.copy ⟨1, [.deref]⟩))
          , .assign ⟨5, []⟩ (.use (.copy ⟨2, [.deref]⟩))
          , .assign ⟨0, []⟩ (.binaryOp .add (.move ⟨4, []⟩) (.move ⟨5, []⟩))
          , .storageDead 5
          , .storageDead 4 ]
        terminator := .return_ } ]

@[expose] def derefWriteReadProg : Program := mkCanaryProg derefWriteReadBody

@[expose] def dwrMem1 : SymMemV2 := .store .entry (.arg 0) u32Ty (.arg 2)
@[expose] def dwrLoad1 : SymValV2 := .load dwrMem1 (.arg 0) u32Ty
@[expose] def dwrLoad2 : SymValV2 := .load dwrMem1 (.arg 1) u32Ty
@[expose] def dwrSum : SymValV2 := .binOp .add dwrLoad1 dwrLoad2

private theorem canary_deref_write_read_tree :
    symExecTreeV2 derefWriteReadBody SymCutConfigV2.empty 16
        (initSymFrameV2 0 derefWriteReadBody) [] =
      .ok (.ret u32Ty dwrSum
        [ .writable .entry (.arg 0) u32Ty (.arg 2)
        , .readable dwrMem1 (.arg 0) u32Ty
        , .checkVal dwrLoad1 u32Ty
        , .readable dwrMem1 (.arg 1) u32Ty
        , .checkVal dwrLoad2 u32Ty
        , .checkVal dwrSum u32Ty ] dwrMem1) := rfl

theorem canary_deref_write_read_verified
    (q : Query) (hValid : ValidEntryArgsV2 derefWriteReadBody q)
    (p1 p2 : PtrVal) (sv1 sv2 : ScalarVal) (mem1 : MemoryState)
    (hArgs : q.args = [.ptr p1, .ptr p2, .scalar sv1])
    (hWrite : writeMemPtrV2
      (entryMemoryForArgsV2 q.callerMem
        [ptrMutU32Ty, ptrConstU32Ty, u32Ty] q.args)
      u32Ty p1 (.scalar sv1) = .ok mem1)
    (hDisj :
      match p1.allocId, p2.allocId with
      | none, _ => True
      | some _, none => True
      | some a1, some a2 =>
        a1 ≠ a2 ∨
        p1.offsetBytes.toNat + 4 ≤ p2.offsetBytes.toNat ∨
        p2.offsetBytes.toNat + 4 ≤ p1.offsetBytes.toNat)
    (hRead2 : readMemPtrV2
      (entryMemoryForArgsV2 q.callerMem
        [ptrMutU32Ty, ptrConstU32Ty, u32Ty] q.args)
      u32Ty p2 = .ok (.scalar sv2))
    (hChk2 : checkValV2 (.scalar sv2) u32Ty = true) :
    let sumV : Val := .scalar ⟨.i32, false, truncateBits .i32 (bvOfInt 128
      (Int.ofNat sv1.bits.toNat + Int.ofNat sv2.bits.toNat))⟩
    let out : TerminalOut := .returned ⟨sumV, extractCallerMemory q.callerMem mem1⟩
    WellFormedV2 (entryProgForBody derefWriteReadProg 0) q ∧
      BehaviorV2 (entryProgForBody derefWriteReadProg 0) q out ∧
      SatisfiesPostV2 (entryProgForBody derefWriteReadProg 0) q (fun o => o = out) := by
  let base := entryMemoryForArgsV2 q.callerMem
    [ptrMutU32Ty, ptrConstU32Ty, u32Ty] q.args
  have hMatch :
      checkArgsMatchV2 [.ptr p1, .ptr p2, .scalar sv1]
        [ptrMutU32Ty, ptrConstU32Ty, u32Ty] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  have hChk1 : checkValV2 (.scalar sv1) u32Ty = true :=
    ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).2).1
  let ⟨sv1', hEq1, hW1, hS1, hWf1⟩ := checkValV2_int_inv hChk1
  let ⟨sv2', hEq2, hW2, hS2, hWf2⟩ := checkValV2_int_inv hChk2
  cases hEq1; cases hEq2
  have hArgLen : ∀ k, k < derefWriteReadBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.ptr p1, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.ptr p2, rfl⟩
      | succ k2 =>
        cases k2 with
        | zero => rw [hArgs]; exact ⟨.scalar sv1, rfl⟩
        | succ k3 =>
          exact False.elim (Nat.not_lt_zero k3
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ hk))))
  have hEv0 : (SymValV2.arg 0).evalFrom q.args base = some (.ptr p1) := by
    rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hEv1 : (SymValV2.arg 1).evalFrom q.args base = some (.ptr p2) := by
    rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hEv2 : (SymValV2.arg 2).evalFrom q.args base =
      some (.scalar sv1) := by
    rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hMem1 : dwrMem1.evalFrom q.args base = some mem1 := by
    rw [dwrMem1, SymMemV2.evalFrom_store]
    change (match (SymMemV2.entry).evalFrom q.args base with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalFrom q.args base with
        | none => none
        | some pv =>
          match (SymValV2.arg 2).evalFrom q.args base with
          | none => none
          | some v => valStoreMem? ms u32Ty pv v) = some mem1
    rw [show (SymMemV2.entry).evalFrom q.args base = some base from rfl,
      hEv0, hEv2]
    dsimp only [valStoreMem?]
    rw [hWrite]
  have hReadSame : readMemPtrV2 mem1 u32Ty p1 = .ok (.scalar sv1) :=
    readMemPtrV2_writeMemPtrV2_int_same hWrite
  let ⟨wBs, hWEnc, hWLen, _⟩ := decodeValV2_encodeValV2_int hChk1
  have hDisj' :
      match p1.allocId, p2.allocId with
      | none, _ => True
      | some _, none => True
      | some a1, some a2 =>
        a1 ≠ a2 ∨
        p1.offsetBytes.toNat + wBs.length ≤ p2.offsetBytes.toNat ∨
        p2.offsetBytes.toNat + (intLayout .i32).size ≤ p1.offsetBytes.toNat := by
    rw [hWLen]; exact hDisj
  have hReadOther : readMemPtrV2 mem1 u32Ty p2 = .ok (.scalar sv2) := by
    rw [readMemPtrV2_writeMemPtrV2_disjoint (rLay := intLayout .i32)
      rfl rfl hWEnc hDisj' hWrite, hRead2]
  have hEvLoad1 : dwrLoad1.evalFrom q.args base = some (.scalar sv1) := by
    rw [dwrLoad1, SymValV2.evalFrom_load, hMem1, hEv0]
    dsimp only [valLoadMem?]; rw [hReadSame]
  have hEvLoad2 : dwrLoad2.evalFrom q.args base = some (.scalar sv2) := by
    rw [dwrLoad2, SymValV2.evalFrom_load, hMem1, hEv1]
    dsimp only [valLoadMem?]; rw [hReadOther]
  have hTrunc1 : truncateBits .i32 sv1.bits = sv1.bits := by
    unfold ScalarVal.wf at hWf1; rw [hW1] at hWf1; exact eq_of_beq hWf1
  have hTrunc2 : truncateBits .i32 sv2.bits = sv2.bits := by
    unfold ScalarVal.wf at hWf2; rw [hW2] at hWf2; exact eq_of_beq hWf2
  let sumBits := truncateBits .i32 (bvOfInt 128
    (Int.ofNat sv1.bits.toNat + Int.ofNat sv2.bits.toNat))
  let sumV : Val := .scalar ⟨.i32, false, sumBits⟩
  have hEvSum : dwrSum.evalFrom q.args base = some sumV := by
    rw [dwrSum, SymValV2.evalFrom_binOp, hEvLoad1, hEvLoad2]
    dsimp only [valBinOp?, evalBinOp, decodeScalar]
    rw [hW1, hW2, hS1, hS2]
    rw [ite_bool_false rfl, ite_bool_false rfl, hTrunc1, hTrunc2]
    have hSumLt128 : sv1.bits.toNat + sv2.bits.toNat < Nat.pow 2 128 := by
      have h1 : sv1.bits.toNat < intWidthModulus .i32 := by
        rw [← hTrunc1, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
      have h2 : sv2.bits.toNat < intWidthModulus .i32 := by
        rw [← hTrunc2, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add h1 h2) (by decide)
    have hGe0 : ¬ (Int.ofNat (sv1.bits.toNat + sv2.bits.toNat) < 0) :=
      fun h => by cases h
    have hLt128I : ¬ (Int.ofNat (sv1.bits.toNat + sv2.bits.toNat) ≥
        HPow.hPow (2 : Int) 128) := by
      intro hGe
      exact Nat.not_le_of_gt hSumLt128
        ((int_ofNat_le_iff (Nat.pow 2 128) (sv1.bits.toNat + sv2.bits.toNat)).mp hGe)
    have hShift : BinOp.add.isShift = false := rfl
    have hTyBad : (!(IntWidth.beq .i32 .i32 && (false == false))) = false := rfl
    rw [ite_bool_false hShift, ite_bool_false hTyBad]
    dsimp only [evalArithOp, truncateScalar]
    have hDiv : (false && (Int.ofNat sv2.bits.toNat == 0)) = false := rfl
    have hMin : (false && false &&
        (Int.ofNat sv1.bits.toNat == signedMinInt .i32 &&
         Int.ofNat sv2.bits.toNat == Neg.neg 1)) = false := rfl
    rw [ite_bool_false hDiv, ite_bool_false hMin, ite_bool_false rfl]
    dsimp only
    have hAddInt :
        Int.ofNat sv1.bits.toNat + Int.ofNat sv2.bits.toNat =
          Int.ofNat (sv1.bits.toNat + sv2.bits.toNat) := rfl
    rw [hAddInt, decide_eq_false hGe0, decide_eq_false hLt128I]
    have hUnchk : BinOp.add.isUnchecked = false := rfl
    have hOv : BinOp.add.isOverflowing = false := rfl
    rw [hUnchk, Bool.and_false, ite_bool_false rfl, ite_bool_false hOv]
    rfl
  have hChkSum : checkValV2 sumV u32Ty = true := by
    dsimp only [sumV, u32Ty, checkValV2, checkVal, Val.ty?]
    rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
  exact symExecV2_exact_of_tree_forArgs
    (p := derefWriteReadProg) (defId := 0) (body := derefWriteReadBody) (q := q)
    (out := .returned ⟨sumV, extractCallerMemory q.callerMem mem1⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid hArgLen canary_deref_write_read_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨base, p1, .scalar sv1, mem1, rfl, hEv0, hEv2, hChk1, hWrite⟩,
      ⟨mem1, p1, .scalar sv1, hMem1, hEv0, hReadSame⟩,
      ⟨_, hEvLoad1, hChk1⟩,
      ⟨mem1, p2, .scalar sv2, hMem1, hEv1, hReadOther⟩,
      ⟨_, hEvLoad2, hChk2⟩,
      ⟨sumV, hEvSum, hChkSum⟩, trivial⟩,
      mem1, sumV, hMem1, hEvSum, rfl, rfl, rfl⟩

/-! ## Canary 11: `StructVal`, `.field` Copy, `.zeroSized` Struct, & `.move` Reject -/

@[expose] def pointStructLay : StructLayout := ⟨1, 8, 2, [0, 4]⟩
@[expose] def pointStructTy : MirTy := .struct_ pointStructLay [u32Ty, u32Ty]
@[expose] def zstStructTy : MirTy := .struct_ ⟨2, 0, 0, []⟩ []

@[expose] def structSumBody : Body :=
  mkCanaryBody "canary::struct_sum"
    [u32Ty, u32Ty, u32Ty, pointStructTy, zstStructTy, u32Ty, u32Ty] 2
    [ { statements :=
          [ .storageLive 3
          , .storageLive 4
          , .storageLive 5
          , .storageLive 6
          , .assign ⟨3, []⟩ (.aggregateStruct pointStructTy
              [.copy ⟨1, []⟩, .copy ⟨2, []⟩])
          , .assign ⟨4, []⟩ (.use (.constant ⟨zstStructTy, .zeroSized⟩))
          , .assign ⟨5, []⟩ (.use (.copy ⟨3, [.field 0 u32Ty]⟩))
          , .assign ⟨6, []⟩ (.use (.copy ⟨3, [.field 1 u32Ty]⟩))
          , .assign ⟨0, []⟩ (.binaryOp .add (.move ⟨5, []⟩) (.move ⟨6, []⟩))
          , .storageDead 6
          , .storageDead 5
          , .storageDead 4
          , .storageDead 3 ]
        terminator := .return_ } ]

@[expose] def structSumProg : Program := mkCanaryProg structSumBody

@[expose] def stPtSym : SymValV2 := .structVal pointStructTy [.arg 0, .arg 1]

private theorem canary_struct_sum_tree :
    symExecTreeV2 structSumBody SymCutConfigV2.empty 20
        (initSymFrameV2 0 structSumBody) [] =
      .ok (.ret u32Ty (.binOp .add (.arg 0) (.arg 1))
        [ .checkVal (.arg 0) u32Ty
        , .checkVal (.arg 1) u32Ty
        , .checkVal stPtSym pointStructTy
        , .checkVal (.conc (.tuple [])) zstStructTy
        , .checkVal (.arg 0) u32Ty
        , .checkVal (.arg 1) u32Ty
        , .checkVal (.binOp .add (.arg 0) (.arg 1)) u32Ty ] .entry) := rfl

theorem canary_struct_sum_verified (q : Query)
    (hValid : ValidEntryArgsV2 structSumBody q)
    (a b : ScalarVal) (hArgs : q.args = [.scalar a, .scalar b]) :
    let sumV : Val := .scalar ⟨.i32, false, truncateBits .i32 (bvOfInt 128
      (Int.ofNat a.bits.toNat + Int.ofNat b.bits.toNat))⟩
    WellFormedV2 (entryProgForBody structSumProg 0) q ∧
    BehaviorV2 (entryProgForBody structSumProg 0) q
      (.returned ⟨sumV, q.callerMem⟩) ∧
    SatisfiesPostV2 (entryProgForBody structSumProg 0) q
      (fun o => o = .returned ⟨sumV, q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 [.scalar a, .scalar b] [u32Ty, u32Ty] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  have hCa : checkValV2 (.scalar a) u32Ty = true :=
    ((Bool.and_eq_true _ _).mp hMatch).1
  have hCb : checkValV2 (.scalar b) u32Ty = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).1
  let ⟨a', hAEq, hAw, hAs, hAwf⟩ := checkValV2_int_inv hCa
  let ⟨b', hBEq, hBw, hBs, hBwf⟩ := checkValV2_int_inv hCb
  cases hAEq; cases hBEq
  have hArgLen : ∀ k, k < structSumBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.scalar a, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.scalar b, rfl⟩
      | succ k2 =>
        exact False.elim (Nat.not_lt_zero k2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
      some (.scalar a) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEv1 : (SymValV2.arg 1).evalInMem q.args q.callerMem =
      some (.scalar b) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEvPt : stPtSym.evalInMem q.args q.callerMem =
      some (.tuple [.scalar a, .scalar b]) := by
    rw [stPtSym, SymValV2.evalInMem_structVal]
    dsimp only [evalSymValsV2InMem, evalSymValsV2From, List.foldr]
    rw [SymValV2.evalFrom_arg, SymValV2.evalFrom_arg, hArgs]; rfl
  have hChkPt :
      checkValV2 (.tuple [.scalar a, .scalar b]) pointStructTy = true := by
    dsimp only [pointStructTy, checkValV2, checkValV2List]
    rw [hCa, hCb]; rfl
  have hTruncA : truncateBits .i32 a.bits = a.bits := by
    unfold ScalarVal.wf at hAwf; rw [hAw] at hAwf; exact eq_of_beq hAwf
  have hTruncB : truncateBits .i32 b.bits = b.bits := by
    unfold ScalarVal.wf at hBwf; rw [hBw] at hBwf; exact eq_of_beq hBwf
  let sumBits := truncateBits .i32 (bvOfInt 128
    (Int.ofNat a.bits.toNat + Int.ofNat b.bits.toNat))
  let sumV : Val := .scalar ⟨.i32, false, sumBits⟩
  have hEvSum : (SymValV2.binOp .add (.arg 0) (.arg 1)).evalInMem q.args
      q.callerMem = some sumV := by
    rw [SymValV2.evalInMem_binOp, hEv0, hEv1]
    dsimp only [valBinOp?, evalBinOp, decodeScalar]
    rw [hAw, hBw, hAs, hBs, ite_bool_false rfl, ite_bool_false rfl,
      hTruncA, hTruncB]
    have hSumLt128 : a.bits.toNat + b.bits.toNat < Nat.pow 2 128 := by
      have h1 : a.bits.toNat < intWidthModulus .i32 := by
        rw [← hTruncA, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
      have h2 : b.bits.toNat < intWidthModulus .i32 := by
        rw [← hTruncB, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add h1 h2) (by decide)
    have hGe0 : ¬ (Int.ofNat (a.bits.toNat + b.bits.toNat) < 0) :=
      fun h => by cases h
    have hLt128I : ¬ (Int.ofNat (a.bits.toNat + b.bits.toNat) ≥
        HPow.hPow (2 : Int) 128) := by
      intro hGe
      exact Nat.not_le_of_gt hSumLt128
        ((int_ofNat_le_iff (Nat.pow 2 128) (a.bits.toNat + b.bits.toNat)).mp hGe)
    have hShift : BinOp.add.isShift = false := rfl
    have hTyBad : (!(IntWidth.beq .i32 .i32 && (false == false))) = false := rfl
    rw [ite_bool_false hShift, ite_bool_false hTyBad]
    dsimp only [evalArithOp, truncateScalar]
    have hDiv : (false && (Int.ofNat b.bits.toNat == 0)) = false := rfl
    have hMin : (false && false &&
        (Int.ofNat a.bits.toNat == signedMinInt .i32 &&
         Int.ofNat b.bits.toNat == Neg.neg 1)) = false := rfl
    rw [ite_bool_false hDiv, ite_bool_false hMin, ite_bool_false rfl]
    dsimp only
    have hAddInt :
        Int.ofNat a.bits.toNat + Int.ofNat b.bits.toNat =
          Int.ofNat (a.bits.toNat + b.bits.toNat) := rfl
    rw [hAddInt, decide_eq_false hGe0, decide_eq_false hLt128I]
    have hUnchk : BinOp.add.isUnchecked = false := rfl
    have hOv : BinOp.add.isOverflowing = false := rfl
    rw [hUnchk, Bool.and_false, ite_bool_false rfl, ite_bool_false hOv]
    rfl
  have hChkSum : checkValV2 sumV u32Ty = true := by
    dsimp only [sumV, u32Ty, checkValV2, checkVal, Val.ty?]
    rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
  exact symExecV2_exact_of_tree
    (p := structSumProg) (defId := 0) (body := structSumBody) (q := q)
    (out := .returned ⟨sumV, q.callerMem⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_struct_sum_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    (SymTreeHoldsV2.ret_entry
      ⟨⟨_, hEv0, hCa⟩, ⟨_, hEv1, hCb⟩, ⟨_, hEvPt, hChkPt⟩,
        ⟨.tuple [], rfl, rfl⟩, ⟨_, hEv0, hCa⟩, ⟨_, hEv1, hCb⟩,
        ⟨sumV, hEvSum, hChkSum⟩, trivial⟩
      hValid.1 hEvSum rfl rfl rfl)

@[expose] def badStructMoveBody : Body :=
  mkCanaryBody "canary::bad_struct_field_move" [u32Ty, pointStructTy] 1
    [ { statements := [.assign ⟨0, []⟩ (.use (.move ⟨1, [.field 0 u32Ty]⟩))]
        terminator := .return_ } ]

theorem canary_neg_struct_field_move :
    symExecTreeV2 badStructMoveBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badStructMoveBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.use (.move ⟨1, [.field 0 u32Ty]⟩)))) := rfl

/-! ## Canary 16: Memory-Copy Aggregate Struct `(u8, u32)` Construction -/

@[expose] def structTy : MirTy :=
  .struct_ { id := 1, size := 8, alignLog2 := 2, fieldOffsets := [4, 0] }
    [.int .i8 false, .int .i32 false]

@[expose] def structBody : Body :=
  mkCanaryBody "canary::mk_struct"
    [structTy, .int .i8 false, .int .i32 false] 2
    [ { statements :=
          [ .assign ⟨0, []⟩ (.aggregateStruct structTy [.copy ⟨1, []⟩, .copy ⟨2, []⟩]) ]
        terminator := .return_ } ]

@[expose] def structProg : Program := mkCanaryProg structBody

theorem canary_struct_tree :
    symExecTreeV2 structBody SymCutConfigV2.empty 6 (initSymFrameV2 0 structBody) [] =
      .ok (.ret structTy (.structVal structTy [.arg 0, .arg 1])
        [ .checkVal (.arg 0) (.int .i8 false)
        , .checkVal (.arg 1) (.int .i32 false)
        , .checkVal (.structVal structTy [.arg 0, .arg 1]) structTy ] .entry) := rfl

theorem canary_struct_verified (q : Query) (hValid : ValidEntryArgsV2 structBody q) :
    ∃ a b : Val, q.args = [a, b] ∧
      WellFormedV2 (entryProgForBody structProg 0) q ∧
      BehaviorV2 (entryProgForBody structProg 0) q
        (.returned ⟨.tuple [a, b], q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody structProg 0) q
        (fun o => o = .returned ⟨.tuple [a, b], q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 q.args [.int .i8 false, .int .i32 false] = true :=
    hValid.2.1
  cases hArgs : q.args with
  | nil => rw [hArgs] at hMatch; cases hMatch
  | cons a rest =>
    rw [hArgs] at hMatch
    have hCa : checkValV2 a (.int .i8 false) = true :=
      ((Bool.and_eq_true _ _).mp hMatch).1
    have hMatchRest : checkArgsMatchV2 rest [.int .i32 false] = true :=
      ((Bool.and_eq_true _ _).mp hMatch).2
    let ⟨b, hRestEq, hCb⟩ := checkArgsMatchV2_singleton_inv hMatchRest
    rw [hRestEq] at hArgs
    have hCt : checkValV2 (.tuple [a, b]) structTy = true := by
      dsimp only [structTy, checkValV2, checkValV2List]
      rw [hCa, hCb]; rfl
    have hArgLen : ∀ k, k < structBody.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      cases k with
      | zero => rw [hArgs]; exact ⟨a, rfl⟩
      | succ k1 =>
        cases k1 with
        | zero => rw [hArgs]; exact ⟨b, rfl⟩
        | succ k2 =>
          exact False.elim (Nat.not_lt_zero k2
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
    have hEvA : (SymValV2.arg 0).evalInMem q.args q.callerMem = some a := by
      rw [SymValV2.evalInMem_arg, hArgs]; rfl
    have hEvB : (SymValV2.arg 1).evalInMem q.args q.callerMem = some b := by
      rw [SymValV2.evalInMem_arg, hArgs]; rfl
    have hEvT : (SymValV2.structVal structTy [.arg 0, .arg 1]).evalInMem q.args
        q.callerMem = some (.tuple [a, b]) := by
      rw [SymValV2.evalInMem_structVal]
      dsimp only [evalSymValsV2InMem, evalSymValsV2From, List.foldr]
      rw [SymValV2.evalFrom_arg, SymValV2.evalFrom_arg, hArgs]; rfl
    have hRefT : refsValidInMem (entryMemoryWithCaller q.callerMem) structTy
        (.tuple [a, b]) = true := by
      cases a <;> cases b <;> rfl
    have hDisjT : spansPairwiseDisjoint
        (valueAccessSpans (entryMemoryWithCaller q.callerMem) structTy
          (.tuple [a, b])) = true := by
      cases a <;> cases b <;> rfl
    have hRes := symExecV2_exact_of_tree
      (p := structProg) (defId := 0) (body := structBody) (q := q)
      (out := .returned ⟨.tuple [a, b], q.callerMem⟩)
      (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
      rfl (by decide) hValid rfl hArgLen canary_struct_tree
      (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
      (SymTreeHoldsV2.ret_entry
        ⟨⟨a, hEvA, hCa⟩, ⟨b, hEvB, hCb⟩, ⟨.tuple [a, b], hEvT, hCt⟩, trivial⟩
        hValid.1 hEvT hRefT hDisjT rfl)
    exact ⟨a, b, by rw [hRestEq], hRes⟩

end Anneal.MirSymExec.V2.Canaries

end
