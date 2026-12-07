-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Anneal.Stdlib.Common
public import Anneal.Stdlib.Slice

public section

namespace Anneal.Stdlib.SliceLen

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.Slice

/-!
# Zero-TCB Verified `core::slice::<impl [T]>::len` Contracts
  (`Anneal.Stdlib.SliceLen`)

Pure logical slice-length specification, algebraic laws, direct trusted
`CoreCallOp.sliceLen` bridges, and Profile v2 operational models completing
slice-family `CoreCallOp` coverage alongside `Anneal.Stdlib.Slice` and
`Anneal.Stdlib.SliceExt`:

- **Pure specification & laws:** `specSliceLen`, equivalence with
  `specSliceIsEmpty`, and length compatibility with `List.drop`, `List.take`,
  and `specSliceSplitAt`.
- **Direct `CoreCallOp.sliceLen` bridges:** `coreCall_sliceLen_eq_len` for
  shared and mutable slices, `coreCall_sliceLen_badRef_err` (propagating
  `refValidInMem` faults such as null/dangling/overflowed slice pointers), and
  `coreCall_sliceLen_badDst_unsupported`.
- **Operational Profile v2 models (`stdlibProg`):**
  - `sliceLenCallBody muta elem`: invokes `CoreCallOp.sliceLen`, proved via
    `sliceLenCall_exec` (`PureStdlibResultV2`) and paired with a fail-closed
    null-pointer `¬ WellFormedV2` witness (`sliceLenCall_null_not_wf`).
  - `sliceLenPtrMetaBody muta elem`: pure-MIR `UnOp.ptrMetadata` lowering
    (`sliceLenPtrMeta_exec`), matching `sliceLenCall_exec` without invoking
    `CoreCallOp`.

First-customer note: operational wrappers use synthetic
`anneal::stdlib_model::slice_len::*` single-block bodies rather than
sysroot `core` or `zerocopy` MIR directly, and assume `isSizedNoRefV2Ty elem`.
-/

/-! ## Pure Specification & Algebraic Laws -/

/-- Pure logical slice length specification (`xs.length`). -/
@[expose] def specSliceLen {α : Type} (xs : List α) : Nat :=
  xs.length

/-- `specSliceIsEmpty xs = true` iff `specSliceLen xs = 0`. -/
theorem specSliceIsEmpty_iff_specSliceLen_zero {α : Type} (xs : List α) :
    specSliceIsEmpty xs = true ↔ specSliceLen xs = 0 := by
  unfold specSliceIsEmpty specSliceLen
  cases xs <;> constructor <;> intro h <;> first | rfl | cases h

private theorem sl_take_length_of_le {α : Type} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => by cases h
  | n + 1, _ :: rest, h =>
    congrArg Nat.succ
      (sl_take_length_of_le n rest (Nat.le_of_succ_le_succ h))

private theorem sl_take_append_drop {α : Type} :
    ∀ (n : Nat) (xs : List α), xs.take n ++ xs.drop n = xs
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: rest => congrArg (x :: ·) (sl_take_append_drop n rest)

/-- `specSliceLen` under `specSliceSplitAt` adds the prefix and suffix lengths
when `mid ≤ specSliceLen xs`. -/
theorem specSliceLen_splitAt {α : Type} {xs l r : List α} {mid : Nat}
    (hSplit : specSliceSplitAt xs mid = some (l, r)) :
    specSliceLen l = mid ∧ specSliceLen l + specSliceLen r = specSliceLen xs := by
  have hB : Nat.ble mid xs.length = true := by
    unfold specSliceSplitAt at hSplit
    cases hb : Nat.ble mid xs.length with
    | true => rfl
    | false => rw [hb] at hSplit; cases hSplit
  have hLe : mid ≤ xs.length := (nat_ble_iff _ _).mp hB
  unfold specSliceSplitAt at hSplit
  rw [hB] at hSplit
  injection hSplit with hPair
  have hl : l = xs.take mid := congrArg Prod.fst hPair.symm
  have hr : r = xs.drop mid := congrArg Prod.snd hPair.symm
  have hTakeLen : (xs.take mid).length = mid :=
    sl_take_length_of_le mid xs hLe
  have hJoin : (xs.take mid).length + (xs.drop mid).length = xs.length := by
    rw [← List.length_append, sl_take_append_drop]
  unfold specSliceLen
  rw [hl, hr]
  exact ⟨hTakeLen, hJoin⟩

/-! ## Local Helpers -/

private theorem sl_mirTy_int_isize_beq_refl :
    MirTy.beq (.int .isize false) (.int .isize false) = true :=
  mirTy_int_beq_refl .isize false

private theorem sl_tyHasHeapHandle_false_of_sizedNoRef :
    ∀ (ty : MirTy), isSizedNoRefV2Ty ty = true → tyHasHeapHandleV2 ty = false
  | .bool => fun _ => rfl
  | .int _ _ => fun _ => rfl
  | .nonZero _ _ => fun _ => rfl
  | .char => fun _ => rfl
  | .ordering => fun _ => rfl
  | .unit => fun _ => rfl
  | .never => fun _ => rfl
  | .enum _ => fun _ => rfl
  | .option inner => fun h => by
    unfold isSizedNoRefV2Ty at h
    cases hi : isSizedNoRefV2Ty inner with
    | false => rw [hi] at h; cases h
    | true => exact sl_tyHasHeapHandle_false_of_sizedNoRef inner hi
  | .tuple _ | .array _ _ | .vec _ | .box _ | .ref _ _
  | .rawPtr _ _ | .slice _ | .unsupported | .str
  | .rangeTo _ | .rangeFrom _ | .range _ | .struct_ _ _
  | .recAdt _ _ | .recSelf _ | .adtEnum _ _ => fun h => by cases h

private theorem sl_isSupportedV2LocalTy_refSlice {muta : Mutability}
    {elem : MirTy} (hElem : isSizedNoRefV2Ty elem = true) :
    isSupportedV2LocalTy (.ref muta (.slice elem)) = true := by
  change (isSizedNoRefV2Ty elem || isOwnedDataTyV2 elem) = true
  rw [hElem]
  rfl

private theorem sl_disj_refSlice (cm : CallerMemory) (muta : Mutability)
    (elem : MirTy) (p : PtrVal) (len : UInt64)
    (hElem : isSizedNoRefV2Ty elem = true) :
    spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.ref muta (.slice elem)] [.slicePtr p len]) =
      true := by
  have hNoNest : tyListHasNestedHeapHandleV2 [.ref muta (.slice elem)] = false := by
    unfold tyListHasNestedHeapHandleV2 tyHasNestedHeapHandleV2
    rw [sl_tyHasHeapHandle_false_of_sizedNoRef elem hElem]
    rfl
  unfold valueAccessSpansList
  rw [hNoNest, ite_bool_true (by rfl)]
  unfold refAccessSpansList refAccessSpans
  cases layoutOfTyV2 elem <;> cases p.allocId <;> rfl

private theorem sl_evalOperandToSlotV2_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : Nat} {ty : MirTy}
    {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSupp : isSupportedV2LocalTy ty = true) :
    evalOperandToSlotV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (ty, some v, locals, mem) := by
  unfold evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false (by rw [hSupp]; rfl)]
  rfl

private theorem sl_writePlaceV2_local_imm {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem : MemoryState} {lid : Nat}
    {dstTy : MirTy} {val : Val} {old : Option Val}
    (hChk : checkValV2 val dstTy = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate old))
    (hSet : setElem? locals lid (.immediate (some val)) = some locals1) :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ dstTy val =
      .ok (locals1, mem) := by
  unfold writePlaceV2 resolvePlaceDestV2
  exact stdlib_writePlaceDestV2_local_imm hChk hGet hSet

/-! ## Direct Trusted `CoreCallOp.sliceLen` Bridges -/

/-- Direct bridge for `CoreCallOp.sliceLen`: on any valid `&[elem]` or
`&mut [elem]` reference, returns `.scalar (mkUint .isize len.toNat)`. -/
theorem coreCall_sliceLen_eq_len {m : MemoryState} {reqMut : Mutability}
    {elem : MirTy} {p : PtrVal} {len : UInt64}
    (hRef : refValidInMem m reqMut (.slice elem) (.slicePtr p len) = .ok ()) :
    execCoreCallOp m .sliceLen
        [(.ref reqMut (.slice elem), .slicePtr p len)] (.int .isize false) =
      .ok (.scalar (mkUint .isize len.toNat)) := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (by rw [sl_mirTy_int_isize_beq_refl]; rfl), hRef]
  rfl

/-- Decoded `uintVal` of `CoreCallOp.sliceLen` matches `len.toNat` directly. -/
theorem coreCall_sliceLen_uintVal_eq {len : UInt64} :
    uintVal (mkUint .isize len.toNat) = len.toNat := by
  rw [uintVal_mkUint]
  exact nat_mod_eq_of_lt (u64_toNat_lt len)

/-- Fail-closed reference propagation for `CoreCallOp.sliceLen`: whenever
`refValidInMem` fails with fault `k`, `execCoreCallOp` returns `.error k`. -/
theorem coreCall_sliceLen_badRef_err {m : MemoryState} {reqMut : Mutability}
    {elem : MirTy} {p : PtrVal} {len : UInt64} {k : FaultKind}
    (hRef : refValidInMem m reqMut (.slice elem) (.slicePtr p len) = .error k) :
    execCoreCallOp m .sliceLen
        [(.ref reqMut (.slice elem), .slicePtr p len)] (.int .isize false) =
      .error k := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (by rw [sl_mirTy_int_isize_beq_refl]; rfl), hRef]

/-- Fail-closed destination-type guard for `CoreCallOp.sliceLen`: any return
type other than `usize` yields `.error .unsupported`. -/
theorem coreCall_sliceLen_badDst_unsupported (m : MemoryState)
    (reqMut : Mutability) (elem : MirTy) (p : PtrVal) (len : UInt64)
    (dstTy : MirTy) (hBad : MirTy.beq dstTy (.int .isize false) = false) :
    execCoreCallOp m .sliceLen
        [(.ref reqMut (.slice elem), .slicePtr p len)] dstTy =
      .error .unsupported := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_true (by rw [hBad]; rfl)]

/-! ## Operational Profile v2 Wrappers (`CoreCallOp.sliceLen` & Pure-MIR `ptrMetadata`) -/

/-- Synthetic Profile v2 `Body` invoking `CoreCallOp.sliceLen`.
Locals: `_0 : usize`, `_1 : &[elem]` / `&mut [elem]`. -/
@[expose] noncomputable def sliceLenCallBody (muta : Mutability)
    (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::slice_len::len"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .isize false, .ref muta (.slice elem)]
    basicBlocks := [
      { statements := []
        terminator := .coreCall .sliceLen [.copy ⟨1, []⟩] ⟨0, []⟩
          (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Pure-MIR (`CoreCallOp`-free) `Body` computing slice length via
`UnOp.ptrMetadata`. Locals: `_0 : usize`, `_1 : &/mut [elem]`. -/
@[expose] noncomputable def sliceLenPtrMetaBody (muta : Mutability)
    (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::slice_len::len_ptr_metadata"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .isize false, .ref muta (.slice elem)]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Operational execution theorem for `sliceLenCallBody muta elem`: on any valid
caller memory and valid `&[elem]` / `&mut [elem]` slice reference, executes
cleanly via `CoreCallOp.sliceLen` (`PureStdlibResultV2`), preserves caller
memory, and returns `.scalar (mkUint .isize len.toNat)`. -/
theorem sliceLenCall_exec (cm : CallerMemory) (muta : Mutability) (elem : MirTy)
    (p : PtrVal) (len : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hW : IntWidth.beq p.width .isize = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p len) = .ok ()) :
    PureStdlibResultV2 (sliceLenCallBody muta elem)
      { args := [.slicePtr p len], callerMem := cm }
      (.scalar (mkUint .isize len.toNat)) := by
  let b := sliceLenCallBody muta elem
  have hSuppRef := sl_isSupportedV2LocalTy_refSlice (muta := muta) hElem
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change true && (isSupportedV2LocalTy (.ref muta (.slice elem)) && true) = true
    rw [hSuppRef]; rfl
  have hChkArgs : checkArgsMatchV2 [.slicePtr p len] [.ref muta (.slice elem)] =
      true := by
    change IntWidth.beq p.width .isize && true = true
    rw [hW]; rfl
  have hRefsArgs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref muta (.slice elem)] [.slicePtr p len] = true := by
    unfold refsValidInMemList refsValidInMem
    rw [hRef]; rfl
  have hDisjArgs := sl_disj_refSlice cm muta elem p len hElem
  have hNoRaw : tyListHasRawPtrV2 [.ref muta (.slice elem)] = false := rfl
  have hInit : initStateV2 (stdlibProg b)
      { args := [.slicePtr p len], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none, .immediate (some (.slicePtr p len))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hChkArgs hRefsArgs
      hDisjArgs hNoRaw rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hEvalArgs : evalArgOperandsV2 b.locals
      [.immediate none, .immediate (some (.slicePtr p len))]
      (entryMemoryWithCaller cm) [.copy ⟨1, []⟩] =
      .ok ([(.ref muta (.slice elem), .slicePtr p len)],
        [.immediate none, .immediate (some (.slicePtr p len))],
        entryMemoryWithCaller cm) := by
    unfold evalArgOperandsV2
    rw [sl_evalOperandToSlotV2_copy_local rfl rfl hSuppRef]
    rfl
  let resVal : Val := .scalar (mkUint .isize len.toNat)
  have hOut : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm) .sliceLen
      [(.ref muta (.slice elem), .slicePtr p len)] (.int .isize false) =
      .ok resVal (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome
    dsimp only
    rw [coreCall_sliceLen_eq_len hRef]
    rfl
  have hWr := sl_writePlaceV2_local_imm (bodyLocals := b.locals)
    (locals := [.immediate none, .immediate (some (.slicePtr p len))])
    (mem := entryMemoryWithCaller cm) (lid := 0) (dstTy := .int .isize false)
    (val := resVal) (checkValV2_mkUint .isize len.toNat) rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some resVal), .immediate (some (.slicePtr p len))])
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b)
      (callers := []) rfl rfl rfl rfl rfl rfl rfl hEvalArgs hOut hWr rfl
  apply runsV2_done (out := .returned ⟨resVal, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Negative soundness witness for `sliceLenCallBody muta elem`: passing a
null `&[elem]` or `&mut [elem]` slice pointer fails `initStateV2` and refutes
`WellFormedV2`. -/
theorem sliceLenCall_null_not_wf (cm : CallerMemory) (muta : Mutability)
    (elem : MirTy) (len : UInt64) (hElem : isSizedNoRefV2Ty elem = true) :
    ¬ WellFormedV2 (stdlibProg (sliceLenCallBody muta elem))
      { args := [.slicePtr ⟨none, 0, .isize⟩ len], callerMem := cm } := by
  intro ⟨⟨_, hInit, _⟩, _⟩
  let body := sliceLenCallBody muta elem
  have hRefNull : ∃ k, refValidInMem (entryMemoryWithCaller cm) muta
      (.slice elem) (.slicePtr ⟨none, 0, .isize⟩ len) = .error k := by
    unfold refValidInMem sliceFromRawPartsCheck sliceRefRawCheck
    dsimp only
    have hNotPt : (!isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem) = false := by
      rw [hElem]; rfl
    rw [ite_bool_false hNotPt]
    cases hL : layoutOfTyV2 elem with
    | none => exact ⟨_, rfl⟩
    | some lay =>
      cases elem with
      | int _ _ =>
        dsimp only
        cases hB : Nat.blt (len.toNat * lay.size) isizeMaxBytes with
        | false => exact ⟨_, by rw [ite_bool_true (by rfl)]⟩
        | true =>
          exact ⟨_, by rw [ite_bool_false (by rfl), ite_bool_true (by rfl)]⟩
      | bool | char | ordering | unit | never | enum _ | nonZero _ _
      | rangeTo _ | rangeFrom _ | range _ | array _ _ | struct_ _ _
      | tuple _ | option _ | ref _ _ | rawPtr _ _ | slice _ | str
      | vec _ | box _ | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported =>
        dsimp only
        cases hInh : (Nat.blt 0 len.toNat && !isInhabitedV2Ty _) with
        | true => exact ⟨_, by rw [ite_bool_true (by rfl)]⟩
        | false =>
          rw [ite_bool_false (by rfl)]
          cases hB : Nat.blt (len.toNat * lay.size) isizeMaxBytes with
          | false => exact ⟨_, by rw [ite_bool_true (by rfl)]⟩
          | true =>
            exact ⟨_, by rw [ite_bool_false (by rfl), ite_bool_true (by rfl)]⟩
  have hRefsBad : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref muta (.slice elem)] [.slicePtr ⟨none, 0, .isize⟩ len] = false := by
    have hRb : refsValidInMem (entryMemoryWithCaller cm)
        (.ref muta (.slice elem)) (.slicePtr ⟨none, 0, .isize⟩ len) = false := by
      let ⟨k, hK⟩ := hRefNull
      unfold refsValidInMem
      rw [hK]
    unfold refsValidInMemList
    rw [hRb]
    rfl
  unfold initStateV2 at hInit
  have hHdrV2 : (!Nat.beq (stdlibProg body).pointerWidthBits 64 ||
      !Nat.beq (stdlibProg body).mirProfileVersion 2) = false := rfl
  rw [ite_bool_false hHdrV2] at hInit
  cases hv : validCallerMemory cm with
  | false =>
    have hVFalse : (!validCallerMemory cm) = true := by rw [hv]; rfl
    rw [ite_bool_true hVFalse] at hInit
    cases hInit
  | true =>
    have hCM' : (!validCallerMemory cm) = false := by rw [hv]; rfl
    have hExtEmp : (body.isExternal || body.basicBlocks.isEmpty) = false := rfl
    have hArgLt : (!Nat.blt body.argumentCount body.locals.length) = false := rfl
    have hSto : (!storageAnnotationsInBounds body) = false := rfl
    have hDisc : (!discriminantTypesValidV2 body) = false := rfl
    have hCast : (!castTypesValid body) = false := rfl
    have hAct : (!assertConditionTypesValid body) = false := rfl
    have hLocs : (!body.locals.all isSupportedV2LocalTy) = false := by
      dsimp only [body, sliceLenCallBody, List.all]
      rw [sl_isSupportedV2LocalTy_refSlice (muta := muta) hElem]
      rfl
    rw [ite_bool_false hCM'] at hInit
    dsimp only [stdlibProg, stdlibProgWith, body, Trusted.MirSemantics.getElem?] at hInit
    rw [ite_bool_false hExtEmp, ite_bool_false hArgLt, ite_bool_false hSto,
      ite_bool_false hDisc, ite_bool_false hCast, ite_bool_false hAct,
      ite_bool_false hLocs] at hInit
    have hChkFalse : (!checkArgsMatchV2 [Val.slicePtr ⟨none, 0, .isize⟩ len]
        (List.take (sliceLenCallBody muta elem).argumentCount
          (List.drop 1 (sliceLenCallBody muta elem).locals))) = false := rfl
    rw [ite_bool_false hChkFalse] at hInit
    have hMemEq : entryMemoryForArgsV2 cm
        (List.take (sliceLenCallBody muta elem).argumentCount
          (List.drop 1 (sliceLenCallBody muta elem).locals))
        [Val.slicePtr ⟨none, 0, .isize⟩ len] = entryMemoryWithCaller cm := rfl
    have hPtsEq : List.take (sliceLenCallBody muta elem).argumentCount
        (List.drop 1 (sliceLenCallBody muta elem).locals) =
        [.ref muta (.slice elem)] := rfl
    have hCondTrue : (!refsValidInMemList (entryMemoryForArgsV2 cm
        (List.take (sliceLenCallBody muta elem).argumentCount
          (List.drop 1 (sliceLenCallBody muta elem).locals))
        [Val.slicePtr ⟨none, 0, .isize⟩ len])
        (List.take (sliceLenCallBody muta elem).argumentCount
          (List.drop 1 (sliceLenCallBody muta elem).locals))
        [Val.slicePtr ⟨none, 0, .isize⟩ len] ||
        !spansPairwiseDisjoint (valueAccessSpansList (entryMemoryForArgsV2 cm
          (List.take (sliceLenCallBody muta elem).argumentCount
            (List.drop 1 (sliceLenCallBody muta elem).locals))
          [Val.slicePtr ⟨none, 0, .isize⟩ len])
          (List.take (sliceLenCallBody muta elem).argumentCount
            (List.drop 1 (sliceLenCallBody muta elem).locals))
          [Val.slicePtr ⟨none, 0, .isize⟩ len])) = true := by
      rw [hMemEq, hPtsEq, hRefsBad]
      rfl
    rw [ite_bool_true hCondTrue] at hInit
    cases hInit

/-- Operational execution theorem for pure-MIR `sliceLenPtrMetaBody muta elem`:
returns `.scalar (mkUint .isize len.toNat)` directly via `UnOp.ptrMetadata`
without invoking `CoreCallOp`. -/
theorem sliceLenPtrMeta_exec (cm : CallerMemory) (muta : Mutability)
    (elem : MirTy) (p : PtrVal) (len : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hW : IntWidth.beq p.width .isize = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) muta (.slice elem)
      (.slicePtr p len) = .ok ()) :
    PureStdlibResultV2 (sliceLenPtrMetaBody muta elem)
      { args := [.slicePtr p len], callerMem := cm }
      (.scalar (mkUint .isize len.toNat)) := by
  let b := sliceLenPtrMetaBody muta elem
  have hSuppRef := sl_isSupportedV2LocalTy_refSlice (muta := muta) hElem
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change true && (isSupportedV2LocalTy (.ref muta (.slice elem)) && true) = true
    rw [hSuppRef]; rfl
  have hChkArgs : checkArgsMatchV2 [.slicePtr p len] [.ref muta (.slice elem)] =
      true := by
    change IntWidth.beq p.width .isize && true = true
    rw [hW]; rfl
  have hRefsArgs : refsValidInMemList (entryMemoryWithCaller cm)
      [.ref muta (.slice elem)] [.slicePtr p len] = true := by
    unfold refsValidInMemList refsValidInMem
    rw [hRef]; rfl
  have hDisjArgs := sl_disj_refSlice cm muta elem p len hElem
  have hNoRaw : tyListHasRawPtrV2 [.ref muta (.slice elem)] = false := rfl
  have hInit : initStateV2 (stdlibProg b)
      { args := [.slicePtr p len], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none, .immediate (some (.slicePtr p len))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hChkArgs hRefsArgs
      hDisjArgs hNoRaw rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  let resVal : Val := .scalar (mkUint .isize len.toNat)
  have hRv : evalRvalueV2 b.locals
      [.immediate none, .immediate (some (.slicePtr p len))]
      (entryMemoryWithCaller cm) (.int .isize false)
      (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)) =
      .ok (resVal, [.immediate none, .immediate (some (.slicePtr p len))],
        entryMemoryWithCaller cm) := by
    unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
    dsimp only [b, sliceLenPtrMetaBody, Trusted.MirSemantics.getElem?]
    rw [ite_bool_false (by rw [hSuppRef]; rfl)]
    rw [ite_bool_false (by rfl)]
    dsimp only
    rw [hRef]
    rfl
  have hWr : writePlaceDestV2
      [.immediate none, .immediate (some (.slicePtr p len))]
      (entryMemoryWithCaller cm) (.local 0) (.int .isize false) resVal =
      .ok ([.immediate (some resVal), .immediate (some (.slicePtr p len))],
        entryMemoryWithCaller cm) :=
    stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize len.toNat)
      rfl rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some resVal), .immediate (some (.slicePtr p len))])
  · exact stdlib_assign_local_ok rfl rfl rfl hRv hWr rfl
  apply runsV2_done (out := .returned ⟨resVal, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

end Anneal.Stdlib.SliceLen

end
