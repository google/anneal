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
public import Anneal.Stdlib.Mem

public section

namespace Anneal.Stdlib.SliceCopy

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.Mem

/-!
# Zero-TCB Verified `core::slice::[T]::copy_from_slice` & `mem::size_of_val`
  (`Anneal.Stdlib.SliceCopy`)

Pure byte/slice copy specifications and algebraic read-back laws, direct
trusted `CoreCallOp.memSizeOfVal` bridges (for unsized `.slice elem` and sized
pointees, complementing `.str` in `Anneal.Stdlib.Str`), and operational
Profile v2 MIR models:

- **Pure specs & laws:** `specSliceCopyFrom?`, `specSliceRangesDisjoint`,
  `specSliceWrite`, and `specSliceReplaceBytesAlloc` with length preservation,
  mismatch rejection, and read-back identities (`specSliceWrite_readBack`).
- **Direct `CoreCallOp.memSizeOfVal` bridges:**
  - `coreCall_memSizeOfVal_slice_ok`, `_bad_ref`, `_size_overflow`: dynamic byte
    length `len.toNat * elemLay.size` for `&[elem]` slices.
  - `coreCall_memSizeOfVal_sized_ok`, `_bad_ref`: static layout size `lay.size`
    for sized `&T` pointees.
  - `coreCall_memSizeOfVal_mutRef_err`: fail-closed rejection when `&mut` is
    passed in place of `&T`.
- **Operational Profile v2 models (`stdlibProg` / `stdlibAbortProg`):**
  - `memSizeOfValBody`: returns dynamic slice/sized byte sizes cleanly and
    refutes `WellFormedV2` on null `&[T]`.
  - `rawSliceCopyBody`: models `[T]::copy_from_slice` (`(*mut [T], *const [T])`)
    by reading slice metadata via `UnOp.ptrMetadata`, checking equal
    lengths with `SwitchInt`, aborting cleanly via `CoreCallOp.panicAbort`
    under `--panic abort` on length mismatch (`rawSliceCopy_mismatch_aborts`),
    casting wide slice pointers to thin pointers via `CastKind.ptrToPtr`,
    copying via `CoreCallOp.ptrCopyFromNonoverlapping` with updated caller
    memory (`rawSliceCopy_eq_len_exec`), and rejecting same-allocation
    overlapping spans as `.fault .undefined` (`rawSliceCopy_overlap_ub`).

Zero TCB files are modified. Gap: `memSizeOfValBody` and `rawSliceCopyBody` use
synthetic `anneal::stdlib_model::slice_copy::*` identities rather than captured
sysroot `core` MIR, `rawSliceCopyBody` accepts raw `*mut [T]`/`*const [T]`
slice pointers rather than `&mut [T]`/`&[T]` (because `&raw mut *dst` requires
borrow-level alias modeling beyond Profile v2), and non-overlapping byte copy
rejects bytes carrying pointer provenance (`anyByteHasProv`).
-/

/-! ## Pure Specifications & Byte-Slice Algebraic Laws -/

/-- Pure length-checked `[T]::copy_from_slice` specification: succeeds with
`some src` iff `dst.length = src.length`. -/
@[expose] def specSliceCopyFrom? {α : Type} (dst src : List α) :
    Option (List α) :=
  if Nat.beq dst.length src.length then some src else none

/-- Total byte size of `len` elements of byte size `elemSize`. -/
@[expose] def specSliceByteLen (len elemSize : Nat) : Nat :=
  len * elemSize

/-- Half-open allocation range disjointness for `[sOff, sOff + totalBytes)`
and `[dOff, dOff + totalBytes)`. -/
@[expose] def specSliceRangesDisjoint (sOff dOff totalBytes : Nat) : Bool :=
  Nat.ble (sOff + totalBytes) dOff || Nat.ble (dOff + totalBytes) sOff

/-- Byte-slice overwrite `orig[off .. off + wrote.length] := wrote`. -/
@[expose] def specSliceWrite (orig wrote : List AllocByte) (off : Nat) :
    List AllocByte :=
  orig.take off ++ wrote ++ orig.drop (off + wrote.length)

/-- Allocation update replacing bytes `[off .. off + wrote.length)` with
`wrote`. -/
@[expose] def specSliceReplaceBytesAlloc (a : Allocation) (off : Nat)
    (wrote : List AllocByte) : Allocation :=
  { a with bytes := specSliceWrite a.bytes wrote off }

/-- Result contract for memory-updating `SliceCopy` models returning
`(retVal, cmOut)`. -/
@[expose] def SliceCopyMemResultV2 (b : Body) (q : Query) (retVal : Val)
    (cmOut : CallerMemory) : Prop :=
  WellFormedV2 (stdlibProg b) q ∧
    BehaviorV2 (stdlibProg b) q (.returned ⟨retVal, cmOut⟩) ∧
    ¬ DivergesV2 (stdlibProg b) q

theorem specSliceCopyFrom_self {α : Type} (xs : List α) :
    specSliceCopyFrom? xs xs = some xs := by
  unfold specSliceCopyFrom?
  rw [nat_beq_refl]
  rfl

theorem specSliceCopyFrom_eq_len {α : Type} {dst src out : List α}
    (h : specSliceCopyFrom? dst src = some out) :
    out = src ∧ out.length = dst.length := by
  unfold specSliceCopyFrom? at h
  cases hEq : Nat.beq dst.length src.length with
  | false => rw [hEq] at h; cases h
  | true =>
    rw [hEq] at h
    injection h with hOut
    subst hOut
    exact ⟨rfl, ((nat_beq_iff _ _).mp hEq).symm⟩

theorem specSliceCopyFrom_mismatch {α : Type} {dst src : List α}
    (hNe : dst.length ≠ src.length) :
    specSliceCopyFrom? dst src = none := by
  unfold specSliceCopyFrom?
  cases hEq : Nat.beq dst.length src.length with
  | false => rfl
  | true => exact False.elim (hNe ((nat_beq_iff _ _).mp hEq))

theorem specSliceRangesDisjoint_symm (sOff dOff totalBytes : Nat) :
    specSliceRangesDisjoint sOff dOff totalBytes =
      specSliceRangesDisjoint dOff sOff totalBytes := by
  unfold specSliceRangesDisjoint
  cases Nat.ble (sOff + totalBytes) dOff <;>
    cases Nat.ble (dOff + totalBytes) sOff <;> rfl

theorem specSliceRangesDisjoint_self_false {off totalBytes : Nat}
    (hPos : 0 < totalBytes) :
    specSliceRangesDisjoint off off totalBytes = false := by
  unfold specSliceRangesDisjoint
  have hFalse : Nat.ble (off + totalBytes) off = false := by
    cases hB : Nat.ble (off + totalBytes) off with
    | false => rfl
    | true =>
      have hLe : off + totalBytes ≤ off := Nat.le_of_ble_eq_true hB
      have hLt : off < off + totalBytes :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hPos off) (Nat.le_refl _)
      exact False.elim (Nat.not_le_of_gt hLt hLe)
  rw [hFalse]
  rfl

private theorem sc_drop_take_prefix {α : Type} :
    ∀ (off : Nat) (xs tail : List α),
      off ≤ xs.length → (xs.take off ++ tail).drop off = tail
  | 0, _, _, _ => rfl
  | _ + 1, [], _, h => by cases h
  | n + 1, _ :: rest, tail, h =>
    sc_drop_take_prefix n rest tail (Nat.le_of_succ_le_succ h)

private theorem sc_take_append_exact {α : Type} :
    ∀ (xs tail : List α), (xs ++ tail).take xs.length = xs
  | [], _ => rfl
  | x :: rest, tail => congrArg (List.cons x) (sc_take_append_exact rest tail)

private theorem sc_take_len_of_le {α : Type} :
    ∀ (n : Nat) (xs : List α), n ≤ xs.length → (xs.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => by cases h
  | n + 1, _ :: rest, h =>
    congrArg Nat.succ (sc_take_len_of_le n rest (Nat.le_of_succ_le_succ h))

private theorem sc_drop_len {α : Type} :
    ∀ (n : Nat) (xs : List α), (xs.drop n).length = xs.length - n
  | 0, xs => (Nat.sub_zero xs.length).symm
  | n + 1, [] => (Nat.zero_sub (n + 1)).symm
  | n + 1, _ :: rest => by
    change (rest.drop n).length = (rest.length + 1) - (n + 1)
    rw [sc_drop_len n rest, Nat.succ_sub_succ]

/-- Reading back `wrote.length` bytes at `off` after `specSliceWrite` yields
`wrote` identically whenever `off + wrote.length ≤ orig.length`. -/
theorem specSliceWrite_readBack (orig wrote : List AllocByte) (off : Nat)
    (hBound : off + wrote.length ≤ orig.length) :
    ((specSliceWrite orig wrote off).drop off).take wrote.length = wrote := by
  have hOff : off ≤ orig.length := Nat.le_trans (Nat.le_add_right _ _) hBound
  unfold specSliceWrite
  rw [List.append_assoc, sc_drop_take_prefix off orig _ hOff,
    sc_take_append_exact wrote _]

/-- `specSliceWrite` preserves length if `off + wrote.length ≤ orig.length`. -/
theorem specSliceWrite_length (orig wrote : List AllocByte) (off : Nat)
    (hBound : off + wrote.length ≤ orig.length) :
    (specSliceWrite orig wrote off).length = orig.length := by
  have hOff : off ≤ orig.length := Nat.le_trans (Nat.le_add_right _ _) hBound
  unfold specSliceWrite
  rw [List.length_append, List.length_append, sc_take_len_of_le off orig hOff,
    sc_drop_len (off + wrote.length) orig]
  exact Nat.add_sub_of_le hBound

/-! ## Direct Trusted `CoreCallOp.memSizeOfVal` Bridges -/

private theorem sc_isUnsizedTy_slice_false {elem : MirTy} :
    MirTy.beq (.slice elem) (.slice elem) = true :=
  mirTy_beq_refl (.slice elem)

/-- Bridge for `CoreCallOp.memSizeOfVal (.slice elem)`: validates `&[elem]` and
returns `len.toNat * elemLay.size : usize` when `< isizeMaxBytes`. -/
theorem coreCall_memSizeOfVal_slice_ok {m : MemoryState} {elem : MirTy}
    {elemLay : LayoutData} {p : PtrVal} {len : UInt64}
    (hRef : refValidInMem m .shared (.slice elem) (.slicePtr p len) = .ok ())
    (hLay : layoutOfTyV2 elem = some elemLay)
    (hBound : len.toNat * elemLay.size < isizeMaxBytes) :
    execCoreCallOp m (.memSizeOfVal (.slice elem))
        [(.ref .shared (.slice elem), .slicePtr p len)] (.int .isize false) =
      .ok (.scalar (mkUint .isize (len.toNat * elemLay.size))) := by
  have hTyEq := mirTy_beq_refl (.slice elem)
  have hBoundB : Nat.blt (len.toNat * elemLay.size) isizeMaxBytes = true :=
    (nat_blt_iff _ _).mpr hBound
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (by rw [hTyEq]; rfl), hRef]
  dsimp only
  rw [hLay]
  dsimp only
  rw [ite_bool_false (by rw [hBoundB]; rfl)]
  rfl

/-- Failure bridge for `CoreCallOp.memSizeOfVal (.slice elem)` when
`refValidInMem` fails with fault `k`. -/
theorem coreCall_memSizeOfVal_slice_bad_ref {m : MemoryState} {elem : MirTy}
    {p : PtrVal} {len : UInt64} {k : FaultKind}
    (hRef : refValidInMem m .shared (.slice elem) (.slicePtr p len) = .error k) :
    execCoreCallOp m (.memSizeOfVal (.slice elem))
        [(.ref .shared (.slice elem), .slicePtr p len)] (.int .isize false) =
      .error k := by
  have hTyEq := mirTy_beq_refl (.slice elem)
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (by rw [hTyEq]; rfl), hRef]

/-- Fail-closed bridge for `CoreCallOp.memSizeOfVal (.slice elem)` when the
slice byte size reaches `isizeMaxBytes`: `refValidInMem` catches the overflow
and fails with `.error .undefined`. -/
theorem coreCall_memSizeOfVal_slice_overflow {m : MemoryState} {elem : MirTy}
    {elemLay : LayoutData} {p : PtrVal} {len : UInt64}
    (hPt : isSizedNoRefV2Ty elem = true)
    (hLay : layoutOfTyV2 elem = some elemLay)
    (_hW : p.width = .isize)
    (hOvf : isizeMaxBytes ≤ len.toNat * elemLay.size) :
    execCoreCallOp m (.memSizeOfVal (.slice elem))
        [(.ref .shared (.slice elem), .slicePtr p len)] (.int .isize false) =
      .error .undefined := by
  have hNotPt : (!isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem) = false := by
    rw [hPt]; rfl
  have hNlt : Nat.blt (len.toNat * elemLay.size) isizeMaxBytes = false := by
    cases hb : Nat.blt (len.toNat * elemLay.size) isizeMaxBytes with
    | false => rfl
    | true =>
      have hLt := (nat_blt_iff (len.toNat * elemLay.size) isizeMaxBytes).mp hb
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hOvf hLt))
  have hRefErr : refValidInMem m .shared (.slice elem) (.slicePtr p len) =
      .error .undefined := by
    unfold refValidInMem
    dsimp only
    rw [ite_bool_false hNotPt, hLay]
    dsimp only
    cases elem with
    | int _ _ =>
      unfold sliceFromRawPartsCheck sliceRefRawCheck
      dsimp only
      rw [ite_bool_true (by rw [hNlt]; rfl)]
    | bool | char | ordering | unit | never | enum _ | nonZero _ _
    | rangeTo _ | rangeFrom _ | range _ | array _ _ | struct_ _ _
    | tuple _ | option _ | ref _ _ | rawPtr _ _ | slice _ | str
    | vec _ | box _ | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported =>
      dsimp only
      cases hInh : (Nat.blt 0 len.toNat && !isInhabitedV2Ty _) with
      | true => rw [ite_bool_true rfl]
      | false =>
        rw [ite_bool_false rfl]
        unfold sliceRefRawCheck
        dsimp only
        rw [ite_bool_true (by rw [hNlt]; rfl)]
  exact coreCall_memSizeOfVal_slice_bad_ref hRefErr

/-- Bridge for `CoreCallOp.memSizeOfVal pointee` on any sized `pointee`:
validates `&pointee` and returns `lay.size : usize` when `< isizeMaxBytes`. -/
theorem coreCall_memSizeOfVal_sized_ok {m : MemoryState} {pointee : MirTy}
    {lay : LayoutData} {p : PtrVal}
    (hUns : isUnsizedTy pointee = false)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hBound : lay.size < isizeMaxBytes)
    (hRef : refValidInMem m .shared pointee (.ptr p) = .ok ()) :
    execCoreCallOp m (.memSizeOfVal pointee)
        [(.ref .shared pointee, .ptr p)] (.int .isize false) =
      .ok (.scalar (mkUint .isize lay.size)) := by
  have hTyEq := mirTy_beq_refl pointee
  have hBoundB : Nat.blt lay.size isizeMaxBytes = true :=
    (nat_blt_iff _ _).mpr hBound
  cases pointee with
  | slice _ | str => cases hUns
  | unit | bool | char | ordering | int _ _ | nonZero _ _ | enum _
  | rangeTo _ | rangeFrom _ | range _ | array _ _ | tuple _ | option _
  | ref _ _ | rawPtr _ _ | vec _ | box _ | struct_ _ _ | adtEnum _ _
  | recAdt _ _ | recSelf _ | never | unsupported =>
    have hNotBound : (!Nat.blt lay.size isizeMaxBytes) = false := by
      rw [hBoundB]; rfl
    unfold execCoreCallOp
    dsimp only
    rw [ite_bool_false (by rw [hTyEq]; rfl), hRef]
    dsimp only
    rw [ite_bool_false hUns, hLay]
    dsimp only [Option.map]
    rw [ite_bool_false hNotBound]
    rfl

/-- Failure bridge for `CoreCallOp.memSizeOfVal pointee` on a sized pointee
when `refValidInMem` fails with fault `k`. -/
theorem coreCall_memSizeOfVal_sized_bad_ref {m : MemoryState} {pointee : MirTy}
    {p : PtrVal} {k : FaultKind}
    (hRef : refValidInMem m .shared pointee (.ptr p) = .error k) :
    execCoreCallOp m (.memSizeOfVal pointee)
        [(.ref .shared pointee, .ptr p)] (.int .isize false) =
      .error k := by
  have hTyEq := mirTy_beq_refl pointee
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (by rw [hTyEq]; rfl), hRef]

/-- `CoreCallOp.memSizeOfVal` fails closed with `.error .unsupported` when
passed a `&mut` reference instead of `&T`. -/
theorem coreCall_memSizeOfVal_mutRef_err (m : MemoryState) (pointee : MirTy)
    (argVal : Val) (dstTy : MirTy) :
    execCoreCallOp m (.memSizeOfVal pointee)
        [(.ref .mut pointee, argVal)] dstTy = .error .unsupported :=
  rfl

/-! ## Operational `mem::size_of_val` Profile v2 Model -/

/-- Synthetic Profile v2 `Body` invoking `CoreCallOp.memSizeOfVal pointee`.
Locals: `_0 : usize`, `_1 : &pointee`. -/
@[expose] noncomputable def memSizeOfValBody (pointee : MirTy) : Body :=
  { identity := "anneal::stdlib_model::slice_copy::mem_size_of_val"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .isize false, .ref .shared pointee]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.memSizeOfVal pointee)
          [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

private theorem sc_evalArg1_copy {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : Nat} {ty : MirTy}
    {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSupp : isSupportedV2LocalTy ty = true) :
    evalArgOperandsV2 bodyLocals locals mem [.copy ⟨lid, []⟩] =
      .ok ([(ty, v)], locals, mem) := by
  unfold evalArgOperandsV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false (by rw [hSupp]; rfl)]
  rfl

private theorem memSizeOfVal_exec_core {pointee : MirTy} {cm : CallerMemory}
    {argVal : Val} {sz : Nat}
    (hCM : validCallerMemory cm = true)
    (hSupp : isSupportedV2LocalTy (.ref .shared pointee) = true)
    (hChk : checkValV2 argVal (.ref .shared pointee) = true)
    (hRefV : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared pointee)
      argVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.ref .shared pointee] [argVal]) = true)
    (hNoRaw : tyHasRawPtrV2 (.ref .shared pointee) = false)
    (hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.memSizeOfVal pointee) [(.ref .shared pointee, argVal)]
      (.int .isize false) =
      .ok (.scalar (mkUint .isize sz)) (entryMemoryWithCaller cm)) :
    PureStdlibResultV2 (memSizeOfValBody pointee)
      { args := [argVal], callerMem := cm } (.scalar (mkUint .isize sz)) := by
  let b := memSizeOfValBody pointee
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change true && (isSupportedV2LocalTy (.ref .shared pointee) && true) = true
    rw [hSupp]; rfl
  have hArgs : checkArgsMatchV2 [argVal]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change checkValV2 argVal (.ref .shared pointee) && true = true
    rw [hChk]; rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      ((b.locals.drop 1).take b.argumentCount) [argVal] = true := by
    change refsValidInMem (entryMemoryWithCaller cm) (.ref .shared pointee)
      argVal && true = true
    rw [hRefV]; rfl
  have hNoRawL : tyListHasRawPtrV2
      ((b.locals.drop 1).take b.argumentCount) = false := by
    change (tyHasRawPtrV2 (.ref .shared pointee) || false) = false
    rw [hNoRaw]; rfl
  have hInit : initStateV2 (stdlibProg b) { args := [argVal], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none, .immediate (some argVal)]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hArgs hRefs hDisj
      hNoRawL rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hEvalArg := sc_evalArg1_copy (bodyLocals := b.locals)
    (locals := [.immediate none, .immediate (some argVal)])
    (mem := entryMemoryWithCaller cm) (lid := 1) rfl rfl hSupp
  have hWr : writePlaceV2 b.locals [.immediate none, .immediate (some argVal)]
      (entryMemoryWithCaller cm) ⟨0, []⟩ (.int .isize false)
      (.scalar (mkUint .isize sz)) =
      .ok ([.immediate (some (.scalar (mkUint .isize sz))),
        .immediate (some argVal)], entryMemoryWithCaller cm) :=
    writePlaceV2_immediate_ok (checkValV2_mkUint .isize sz) rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.scalar (mkUint .isize sz))),
     .immediate (some argVal)])
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hEvalArg hCall hWr rfl
  apply runsV2_done
      (out := .returned ⟨.scalar (mkUint .isize sz), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

private theorem sc_isSizedNoRef_unsized_false :
    ∀ {ty : MirTy}, isSizedNoRefV2Ty ty = true → isUnsizedTy ty = false
  | .slice _, h | .str, h => by cases h
  | .bool, _ | .int _ _, _ | .nonZero _ _, _ | .char, _ | .ordering, _
  | .unit, _ | .never, _ | .enum _, _ | .option _, _ | .tuple _, _
  | .array _ _, _ | .vec _, _ | .box _, _ | .ref _ _, _ | .rawPtr _ _, _
  | .rangeTo _, _ | .rangeFrom _, _ | .range _, _ | .struct_ _ _, _
  | .adtEnum _ _, _ | .recAdt _ _, _ | .recSelf _, _ | .unsupported, _ => rfl

private theorem sc_isSupportedV2PointeeTy_of_sizedNoRef {pt : MirTy}
    (h : isSizedNoRefV2Ty pt = true) :
    isSupportedV2PointeeTy pt = true := by
  unfold isSupportedV2PointeeTy
  rw [h]
  rfl

private theorem sc_tyHasHeapHandle_false_of_sizedNoRef :
    ∀ {ty : MirTy}, isSizedNoRefV2Ty ty = true → tyHasHeapHandleV2 ty = false
  | .bool, _ | .int _ _, _ | .nonZero _ _, _ | .char, _ | .ordering, _
  | .unit, _ | .never, _ | .enum _, _ => rfl
  | .option inner, h => by
    unfold isSizedNoRefV2Ty at h
    cases hi : isSizedNoRefV2Ty inner with
    | false => rw [hi] at h; cases h
    | true =>
      unfold tyHasHeapHandleV2
      exact sc_tyHasHeapHandle_false_of_sizedNoRef hi
  | .slice _, h | .str, h | .tuple _, h | .array _ _, h | .vec _, h
  | .box _, h | .ref _ _, h | .rawPtr _ _, h | .rangeTo _, h | .rangeFrom _, h
  | .range _, h | .struct_ _ _, h | .adtEnum _ _, h | .recAdt _ _, h
  | .recSelf _, h | .unsupported, h => by cases h

/-- Executing `memSizeOfValBody (.slice elem)` returns
`len.toNat * elemLay.size : usize` when `refValidInMem` holds and is bounded. -/
theorem memSizeOfVal_slice_exec (cm : CallerMemory) {elem : MirTy}
    {elemLay : LayoutData} (p : PtrVal) (len : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hPW : p.width = .isize)
    (hLay : layoutOfTyV2 elem = some elemLay)
    (hBound : len.toNat * elemLay.size < isizeMaxBytes)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.slice elem)
      (.slicePtr p len) = .ok ()) :
    PureStdlibResultV2 (memSizeOfValBody (.slice elem))
      { args := [.slicePtr p len], callerMem := cm }
      (.scalar (mkUint .isize (len.toNat * elemLay.size))) := by
  have hSupp : isSupportedV2LocalTy (.ref .shared (.slice elem)) = true := by
    unfold isSupportedV2LocalTy; rw [hElem]; rfl
  have hChk : checkValV2 (.slicePtr p len) (.ref .shared (.slice elem)) = true := by
    unfold checkValV2; rw [hPW]; rfl
  have hRefV : refsValidInMem (entryMemoryWithCaller cm)
      (.ref .shared (.slice elem)) (.slicePtr p len) = true := by
    unfold refsValidInMem; rw [hRef]
  have hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.ref .shared (.slice elem)]
      [.slicePtr p len]) = true := by
    have hN : tyListHasNestedHeapHandleV2 [.ref .shared (.slice elem)] = false := by
      change (tyHasHeapHandleV2 elem || false) = false
      rw [sc_tyHasHeapHandle_false_of_sizedNoRef hElem]; rfl
    unfold valueAccessSpansList
    rw [ite_bool_true (by rw [hN]; rfl)]
    change spansPairwiseDisjoint
      (refAccessSpans (.ref .shared (.slice elem)) (.slicePtr p len) ++ []) = true
    unfold refAccessSpans
    rw [hLay]
    cases p.allocId <;> rfl
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.memSizeOfVal (.slice elem))
      [(.ref .shared (.slice elem), .slicePtr p len)] (.int .isize false) =
      .ok (.scalar (mkUint .isize (len.toNat * elemLay.size)))
        (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [coreCall_memSizeOfVal_slice_ok hRef hLay hBound]
  exact memSizeOfVal_exec_core hCM hSupp hChk hRefV hDisj rfl hCall

/-- Executing `memSizeOfValBody pointee` on a sized `SizedNoRefV2` pointee
returns `lay.size : usize` cleanly. -/
theorem memSizeOfVal_sized_exec (cm : CallerMemory) {pointee : MirTy}
    {lay : LayoutData} (p : PtrVal)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty pointee = true)
    (hPW : p.width = .isize)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hBound : lay.size < isizeMaxBytes)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared pointee (.ptr p) =
      .ok ()) :
    PureStdlibResultV2 (memSizeOfValBody pointee)
      { args := [.ptr p], callerMem := cm } (.scalar (mkUint .isize lay.size)) := by
  have hUns := sc_isSizedNoRef_unsized_false hElem
  have hSupp : isSupportedV2LocalTy (.ref .shared pointee) = true := by
    cases pointee with
    | bool | int _ _ | nonZero _ _ | char | ordering | unit | never => rfl
    | enum _ =>
      change ((isSizedNoRefV2Ty (.enum _) || isSupportedV2DataTy (.enum _)) ||
        isOwnedDataTyV2 (.enum _)) = true
      rw [hElem]; rfl
    | option inner =>
      change ((isSizedNoRefV2Ty (.option inner) ||
        isSupportedV2DataTy (.option inner)) ||
        isOwnedDataTyV2 (.option inner)) = true
      rw [hElem]; rfl
    | slice _ | str | tuple _ | array _ _ | vec _ | box _ | ref _ _
    | rawPtr _ _ | rangeTo _ | rangeFrom _ | range _ | struct_ _ _
    | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported => cases hElem
  have hChk : checkValV2 (.ptr p) (.ref .shared pointee) = true := by
    cases pointee with
    | bool | int _ _ | nonZero _ _ | char | ordering | unit | never
    | enum _ | option _ =>
      unfold checkValV2; rw [hPW]; rfl
    | slice _ | str | tuple _ | array _ _ | vec _ | box _ | ref _ _
    | rawPtr _ _ | rangeTo _ | rangeFrom _ | range _ | struct_ _ _
    | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported => cases hElem
  have hRefV : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared pointee)
      (.ptr p) = true := by
    cases pointee with
    | bool | int _ _ | nonZero _ _ | char | ordering | unit | never
    | enum _ | option _ =>
      unfold refsValidInMem; rw [hRef]
    | slice _ | str | tuple _ | array _ _ | vec _ | box _ | ref _ _
    | rawPtr _ _ | rangeTo _ | rangeFrom _ | range _ | struct_ _ _
    | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported => cases hElem
  have hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.ref .shared pointee] [.ptr p]) = true := by
    have hNoNest : tyListHasNestedHeapHandleV2 [.ref .shared pointee] = false := by
      have hT := sc_tyHasHeapHandle_false_of_sizedNoRef hElem
      cases pointee with
      | bool | int _ _ | nonZero _ _ | char | ordering | unit | never
      | enum _ => rfl
      | option inner =>
        change (tyHasHeapHandleV2 (.option inner) || false) = false
        rw [hT]; rfl
      | slice _ | str | tuple _ | array _ _ | vec _ | box _ | ref _ _
      | rawPtr _ _ | rangeTo _ | rangeFrom _ | range _ | struct_ _ _
      | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported => cases hElem
    unfold valueAccessSpansList
    rw [ite_bool_true (by rw [hNoNest]; rfl)]
    cases pointee with
    | bool | int _ _ | nonZero _ _ | char | ordering | unit | never
    | enum _ | option _ =>
      unfold refAccessSpansList refAccessSpans
      rw [hLay]
      cases p.allocId <;> rfl
    | slice _ | str | tuple _ | array _ _ | vec _ | box _ | ref _ _
    | rawPtr _ _ | rangeTo _ | rangeFrom _ | range _ | struct_ _ _
    | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported => cases hElem
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.memSizeOfVal pointee) [(.ref .shared pointee, .ptr p)]
      (.int .isize false) =
      .ok (.scalar (mkUint .isize lay.size)) (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
    dsimp only
    rw [coreCall_memSizeOfVal_sized_ok hUns hLay hBound hRef]
  exact memSizeOfVal_exec_core hCM hSupp hChk hRefV hDisj rfl hCall

/-- Fail-closed negative UB witness: calling `memSizeOfValBody (.slice elem)`
with a null slice pointer refutes `WellFormedV2`. -/
theorem memSizeOfVal_slice_null_not_wf (cm : CallerMemory) {elem : MirTy}
    (len : UInt64) (hPt : isSizedNoRefV2Ty elem = true) :
    ¬ WellFormedV2 (stdlibProg (memSizeOfValBody (.slice elem)))
      { args := [.slicePtr ⟨none, 0, .isize⟩ len], callerMem := cm } := by
  intro ⟨⟨_, hInit, _⟩, _⟩
  let body := memSizeOfValBody (.slice elem)
  have hRefNull : ∃ k, refValidInMem (entryMemoryWithCaller cm) .shared
      (.slice elem) (.slicePtr ⟨none, 0, .isize⟩ len) = .error k := by
    unfold refValidInMem sliceFromRawPartsCheck sliceRefRawCheck
    dsimp only
    have hNotPt : (!isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem) = false := by
      rw [hPt]; rfl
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
      [.ref .shared (.slice elem)] [.slicePtr ⟨none, 0, .isize⟩ len] = false := by
    have hRb : refsValidInMem (entryMemoryWithCaller cm)
        (.ref .shared (.slice elem)) (.slicePtr ⟨none, 0, .isize⟩ len) = false := by
      let ⟨k, hK⟩ := hRefNull
      unfold refsValidInMem
      rw [hK]
    unfold refsValidInMemList
    rw [hRb]
    rfl
  have hHdrV2 : (!Nat.beq (stdlibProg body).pointerWidthBits 64 ||
      !Nat.beq (stdlibProg body).mirProfileVersion 2) = false := rfl
  have hExtEmp : (body.isExternal || body.basicBlocks.isEmpty) = false := rfl
  have hArgLt : (!Nat.blt body.argumentCount body.locals.length) = false := rfl
  have hSto : (!storageAnnotationsInBounds body) = false := rfl
  have hDisc : (!discriminantTypesValidV2 body) = false := rfl
  have hCast : (!castTypesValid body) = false := rfl
  have hAct : (!assertConditionTypesValid body) = false := rfl
  unfold initStateV2 at hInit
  dsimp only at hInit
  rw [ite_bool_false hHdrV2] at hInit
  dsimp only [stdlibProg, stdlibProgWith, ValidEntryArgsV2] at hInit
  cases hCM : validCallerMemory cm with
  | false => rw [hCM] at hInit; cases hInit
  | true =>
    rw [ite_bool_false (by rw [hCM]; rfl)] at hInit
    dsimp only [Trusted.MirSemantics.getElem?] at hInit
    rw [ite_bool_false hExtEmp, ite_bool_false hArgLt, ite_bool_false hSto,
      ite_bool_false hDisc, ite_bool_false hCast, ite_bool_false hAct] at hInit
    have hRefSupp : isSupportedV2LocalTy (.ref .shared (.slice elem)) = true := by
      unfold isSupportedV2LocalTy
      rw [hPt]; rfl
    have hLocs : body.locals.all isSupportedV2LocalTy = true := by
      change isSupportedV2LocalTy (.int .isize false) &&
        (isSupportedV2LocalTy (.ref .shared (.slice elem)) && true) = true
      rw [hRefSupp]; rfl
    have hNotLocs : (!body.locals.all isSupportedV2LocalTy) = false := by
      rw [hLocs]; rfl
    rw [ite_bool_false hNotLocs] at hInit
    have hArgTys : (body.locals.drop 1).take body.argumentCount =
        [.ref .shared (.slice elem)] := rfl
    rw [hArgTys] at hInit
    have hChk : checkArgsMatchV2 [.slicePtr ⟨none, 0, .isize⟩ len]
        [.ref .shared (.slice elem)] = true := rfl
    rw [ite_bool_false (by rw [hChk]; rfl)] at hInit
    unfold entryMemoryForArgsV2 at hInit
    rw [show (if (!tyListHasRawPtrV2 [.ref .shared (.slice elem)]) = true then
        entryMemoryWithCaller cm
      else
        { nextAllocId := Nat.max (entryMemoryWithCaller cm).nextAllocId
            (maxValPtrAllocIdList [.slicePtr ⟨none, 0, .isize⟩ len] + 1),
          allocations := (entryMemoryWithCaller cm).allocations }) =
        entryMemoryWithCaller cm from rfl, hRefsBad] at hInit
    cases hInit

/-! ## Operational `[T]::copy_from_slice` Model (`UnOp.ptrMetadata` + Panic Guard + `ptrToPtr` + `ptrCopyFromNonoverlapping`) -/

/-- Valid UTF-8 message bytes for `"slice len mismatch"` (length 18) emitted
when `rawSliceCopyBody` detects unequal slice lengths. -/
@[expose] noncomputable def sliceCopyMismatchMsgBytes : List RodataByte :=
  [.init 115, .init 108, .init 105, .init 99, .init 101, .init 32, .init 108,
   .init 101, .init 110, .init 32, .init 109, .init 105, .init 115, .init 109,
   .init 97, .init 116, .init 99, .init 104]

/-- `&'static str` constant operand `"slice len mismatch"` for
`rawSliceCopyBody`'s length-mismatch `panicAbort`. -/
@[expose] noncomputable def sliceCopyMismatchMsgConst : ConstOperand :=
  ⟨.ref .shared .str, .rodataRef sliceCopyMismatchMsgBytes 0 0 (some 18)⟩

/-- Operational Profile v2 `Body` modeling `[T]::copy_from_slice` over
`(*mut [elem], *const [elem])`: extracts both slice lengths with
`UnOp.ptrMetadata`, compares them with `BinOp.eq` + `SwitchInt`, aborts cleanly
via `CoreCallOp.panicAbort` on mismatch, casts wide pointers to thin
`.rawPtr .mut elem` / `.rawPtr .shared elem` with `CastKind.ptrToPtr`, and
invokes `CoreCallOp.ptrCopyFromNonoverlapping`.
Locals: `_0 : ()`, `_1 : *mut [elem]` (`dst`), `_2 : *const [elem]` (`src`),
`_3 : usize` (`dst_len`), `_4 : usize` (`src_len`), `_5 : bool` (`same_len`),
`_6 : *mut elem`, `_7 : *const elem`, `_8 : !`. -/
@[expose] noncomputable def rawSliceCopyBody (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::slice_copy::raw_copy_from_slice"
    argumentCount := 2
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.unit, .rawPtr .mut (.slice elem), .rawPtr .shared (.slice elem),
      .int .isize false, .int .isize false, .bool, .rawPtr .mut elem,
      .rawPtr .shared elem, .never]
    basicBlocks := [
      -- bb0: _3 = ptrMetadata(_1); _4 = ptrMetadata(_2); _5 = eq(_3, _4);
      -- switchInt(_5) [0: bb2 (mismatch), _: bb1 (equal)]
      { statements := [
          .assign ⟨3, []⟩ (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)),
          .assign ⟨4, []⟩ (.unaryOp .ptrMetadata (.copy ⟨2, []⟩)),
          .assign ⟨5, []⟩ (.binaryOp .eq (.copy ⟨3, []⟩) (.copy ⟨4, []⟩))
        ]
        terminator := .switchInt (.copy ⟨5, []⟩)
          { branches := [(0, 2)], otherwise := 1 } },
      -- bb1 (equal lengths): _6 = ptrToPtr(_1); _7 = ptrToPtr(_2);
      -- copy_from_nonoverlapping(_6, _7, _3) -> bb3
      { statements := [
          .assign ⟨6, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr .mut elem)),
          .assign ⟨7, []⟩ (.cast .ptrToPtr (.copy ⟨2, []⟩) (.rawPtr .shared elem))
        ]
        terminator := .coreCall (.ptrCopyFromNonoverlapping elem)
          [.copy ⟨6, []⟩, .copy ⟨7, []⟩, .copy ⟨3, []⟩]
          ⟨0, []⟩ (some 3) .continue_ },
      -- bb2 (length mismatch): panic_abort("slice len mismatch")
      { statements := []
        terminator := .coreCall .panicAbort
          [.constant sliceCopyMismatchMsgConst] ⟨8, []⟩ none .unreachable },
      -- bb3: return ()
      { statements := []
        terminator := .return_ }
    ] }

private noncomputable def scEntryMem (cm : CallerMemory) (body : Body)
    (args : List Val) : MemoryState :=
  entryMemoryForArgsV2 cm ((body.locals.drop 1).take body.argumentCount) args

private noncomputable def scState (cm : CallerMemory) (m : MemoryState)
    (blk stmt : Nat) (locs : List LocalSlot) : State :=
  stateV2 (frameV2 0 blk stmt locs) cm m

private theorem scEntryMem_allocations_eq (cm : CallerMemory) (body : Body)
    (args : List Val) :
    (scEntryMem cm body args).allocations = cm.allocations :=
  entryMemoryForArgsV2_allocations_eq cm
    ((body.locals.drop 1).take body.argumentCount) args

private theorem sc_notElem_cons {x hd : AllocId} {seen : List AllocId}
    (h : natNotElem x (hd :: seen) = true) :
    hd ≠ x ∧ natNotElem x seen = true := by
  unfold natNotElem at h
  cases hEq : Nat.beq x hd <;> rw [hEq] at h
  · exact ⟨fun heq => (by rw [heq, nat_beq_refl] at hEq; cases hEq), h⟩
  · cases h

private theorem sc_allocIdsValid_not_mem_seen :
    ∀ {allocs : List Allocation} {seen : List AllocId} {c : Allocation},
      allocIdsValid seen allocs = true → c ∈ allocs →
      natNotElem c.allocId seen = true
  | [], _, _, _, hMem => by cases hMem
  | x :: xs, seen, c, hAll, hMem => by
    unfold allocIdsValid at hAll
    cases hNZ : !Nat.beq x.allocId 0 with
    | false => rw [hNZ] at hAll; cases hAll
    | true =>
      cases hNot : natNotElem x.allocId seen with
      | false => rw [hNZ, hNot] at hAll; cases hAll
      | true =>
        cases hLt : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hNZ, hNot, hLt] at hAll; cases hAll
        | true =>
          cases hAl : Nat.ble x.alignLog2 29 with
          | false => rw [hNZ, hNot, hLt, hAl] at hAll; cases hAll
          | true =>
            rw [hNZ, hNot, hLt, hAl] at hAll
            cases hMem with
            | head _ => exact hNot
            | tail _ hIn =>
              exact (sc_notElem_cons (sc_allocIdsValid_not_mem_seen hAll hIn)).2

private theorem sc_allocIdsValid_findSelf {seen : List AllocId} :
    ∀ {allocs : List Allocation} {c : Allocation},
      allocIdsValid seen allocs = true → c ∈ allocs →
      findAllocation c.allocId allocs = some c
  | [], _, _, hMem => by cases hMem
  | x :: xs, c, hAll, hMem => by
    unfold allocIdsValid at hAll
    cases hNZ : !Nat.beq x.allocId 0 with
    | false => rw [hNZ] at hAll; cases hAll
    | true =>
      cases hNot : natNotElem x.allocId seen with
      | false => rw [hNZ, hNot] at hAll; cases hAll
      | true =>
        cases hLt : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hNZ, hNot, hLt] at hAll; cases hAll
        | true =>
          cases hAl : Nat.ble x.alignLog2 29 with
          | false => rw [hNZ, hNot, hLt, hAl] at hAll; cases hAll
          | true =>
            rw [hNZ, hNot, hLt, hAl] at hAll
            cases hMem with
            | head _ => exact findAllocation_cons_eq (nat_beq_refl x.allocId)
            | tail _ hIn =>
              have hNeX : x.allocId ≠ c.allocId :=
                (sc_notElem_cons (sc_allocIdsValid_not_mem_seen hAll hIn)).1
              exact (findAllocation_cons_ne hNeX).trans
                (sc_allocIdsValid_findSelf hAll hIn)

private theorem sc_mem_of_allocIdsOf :
    ∀ {aid : AllocId} {xs : List Allocation},
      aid ∈ allocIdsOf xs → ∃ c, c ∈ xs ∧ c.allocId = aid
  | _, [], h => by cases h
  | _, x :: rest, h => by
    unfold allocIdsOf at h
    cases h with
    | head _ => exact ⟨x, .head _, rfl⟩
    | tail _ hIn =>
      let ⟨c, hcMem, hcId⟩ := sc_mem_of_allocIdsOf hIn
      exact ⟨c, .tail _ hcMem, hcId⟩

private theorem sc_isRodata_false {cm : CallerMemory} {mem : MemoryState}
    (hCM : validCallerMemory cm = true)
    (hSub : ∀ a, a ∈ mem.allocations → a.allocId ∈ allocIdsOf cm.allocations) :
    ∀ ids : List AllocId, anyRodataAllocId cm mem ids = false
  | [] => rfl
  | aid :: rest => by
    have hHead : isRodataAllocId cm mem aid = false := by
      unfold isRodataAllocId
      cases hFindC : findAllocation aid cm.allocations with
      | some _ => rfl
      | none =>
        cases hFindM : findAllocation aid mem.allocations with
        | none => rfl
        | some a =>
          have hMem := findAllocation_mem hFindM
          have hId := findAllocation_allocId_eq hFindM
          have hAid : aid ∈ allocIdsOf cm.allocations := by
            rw [← hId]; exact hSub a hMem
          let ⟨c, hcMem, hcId⟩ := sc_mem_of_allocIdsOf hAid
          have hFindSelf := sc_allocIdsValid_findSelf hCM hcMem
          rw [hcId] at hFindSelf
          rw [hFindSelf] at hFindC
          cases hFindC
    unfold anyRodataAllocId
    rw [hHead, sc_isRodata_false hCM hSub rest]
    rfl

private theorem sc_findAllocation_replaceAllocation_same (a' : Allocation) :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation a'.allocId allocs = some a →
      findAllocation a'.allocId (replaceAllocation a' allocs) = some a'
  | [], _, h => by cases h
  | x :: rest, a, h => by
    unfold findAllocation at h
    unfold replaceAllocation
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      rw [ite_bool_true rfl]
      unfold findAllocation
      rw [ite_bool_true (by rw [nat_beq_refl])]
    | false =>
      rw [ite_bool_false rfl]
      rw [ite_bool_false hEq] at h
      unfold findAllocation
      rw [ite_bool_false hEq]
      exact sc_findAllocation_replaceAllocation_same a' h

private theorem sc_findAllocation_replaceAllocation_ne (id : AllocId)
    (a' : Allocation) (hNe : id ≠ a'.allocId) :
    ∀ allocs : List Allocation,
      findAllocation id (replaceAllocation a' allocs) = findAllocation id allocs
  | [] => rfl
  | x :: rest => by
    have hCons : ∀ (y : Allocation) (ys : List Allocation),
        findAllocation id (y :: ys) =
          if Nat.beq y.allocId id = true then some y else findAllocation id ys :=
      fun _ _ => rfl
    unfold replaceAllocation
    cases hEq : Nat.beq x.allocId a'.allocId with
    | true =>
      have hXEq : x.allocId = a'.allocId := (nat_beq_iff _ _).mp hEq
      have hNeX : Nat.beq x.allocId id = false := by
        cases hb : Nat.beq x.allocId id with
        | false => rfl
        | true =>
          have hEqX := (nat_beq_iff _ _).mp hb
          exact False.elim (hNe (hEqX.symm.trans hXEq))
      rw [ite_bool_true rfl, hCons, hCons]
      rw [ite_bool_false
        (show Nat.beq a'.allocId id = false from by rw [← hXEq]; exact hNeX),
        ite_bool_false hNeX]
    | false =>
      rw [ite_bool_false rfl, hCons, hCons]
      cases hIdX : Nat.beq x.allocId id with
      | true => rw [ite_bool_true rfl, ite_bool_true rfl]
      | false =>
        rw [ite_bool_false rfl, ite_bool_false rfl]
        exact sc_findAllocation_replaceAllocation_ne id a' hNe rest

private theorem sc_extractCallerAllocations_eq (m : MemoryState) :
    ∀ xs : List Allocation,
      (∀ c, c ∈ xs → findAllocation c.allocId m.allocations = some c) →
      extractCallerAllocations m xs = xs
  | [], _ => rfl
  | x :: rest, h => by
    unfold extractCallerAllocations
    rw [h x (.head _),
      sc_extractCallerAllocations_eq m rest (fun c hc => h c (.tail _ hc))]
    rfl

private theorem sc_replaceAllocation_cons (a' x : Allocation)
    (rest : List Allocation) :
    replaceAllocation a' (x :: rest) =
      if Nat.beq x.allocId a'.allocId then a' :: rest
      else x :: replaceAllocation a' rest := rfl

private theorem sc_extractCallerAllocations_replace (nid : Nat)
    (full : List Allocation) (a' : Allocation)
    (hFull : ∃ a, findAllocation a'.allocId full = some a) :
    ∀ (seen : List AllocId) (xs : List Allocation),
      allocIdsValid seen xs = true →
      (∀ c, c ∈ xs → findAllocation c.allocId full = some c) →
      extractCallerAllocations ⟨nid, replaceAllocation a' full⟩ xs =
        replaceAllocation a' xs
  | _, [], _, _ => rfl
  | seen, x :: rest, hAll, hFound => by
    unfold allocIdsValid at hAll
    cases hNZ : !Nat.beq x.allocId 0 with
    | false => rw [hNZ] at hAll; cases hAll
    | true =>
      cases hNot : natNotElem x.allocId seen with
      | false => rw [hNZ, hNot] at hAll; cases hAll
      | true =>
        cases hLt : Nat.blt x.bytes.length isizeMaxBytes with
        | false => rw [hNZ, hNot, hLt] at hAll; cases hAll
        | true =>
          cases hAl : Nat.ble x.alignLog2 29 with
          | false => rw [hNZ, hNot, hLt, hAl] at hAll; cases hAll
          | true =>
            rw [hNZ, hNot, hLt, hAl] at hAll
            unfold extractCallerAllocations
            dsimp only
            cases hEq : Nat.beq x.allocId a'.allocId with
            | true =>
              have hXEq : x.allocId = a'.allocId := (nat_beq_iff _ _).mp hEq
              have hSame : findAllocation x.allocId
                  (replaceAllocation a' full) = some a' := by
                rw [hXEq]
                let ⟨a, ha⟩ := hFull
                exact sc_findAllocation_replaceAllocation_same a' ha
              have hRestEq :
                  extractCallerAllocations
                    ⟨nid, replaceAllocation a' full⟩ rest = rest := by
                apply sc_extractCallerAllocations_eq
                intro c hc
                have hNeX : x.allocId ≠ c.allocId :=
                  (sc_notElem_cons (sc_allocIdsValid_not_mem_seen hAll hc)).1
                have hCNe : c.allocId ≠ a'.allocId :=
                  fun h => hNeX (hXEq.trans h.symm)
                rw [sc_findAllocation_replaceAllocation_ne
                  c.allocId a' hCNe full]
                exact hFound c (.tail _ hc)
              rw [hSame, hRestEq, sc_replaceAllocation_cons, ite_bool_true hEq]
              rfl
            | false =>
              have hXNe : x.allocId ≠ a'.allocId := fun h => by
                rw [h, nat_beq_refl] at hEq; cases hEq
              have hSelf : findAllocation x.allocId
                  (replaceAllocation a' full) = some x := by
                rw [sc_findAllocation_replaceAllocation_ne
                  x.allocId a' hXNe full]
                exact hFound x (.head _)
              rw [hSelf,
                sc_extractCallerAllocations_replace nid full a' hFull
                  (x.allocId :: seen) rest hAll
                  (fun c hc => hFound c (.tail _ hc)),
                sc_replaceAllocation_cons, ite_bool_false hEq]
              rfl

private theorem sc_return_replaced_ok {body : Body} {bb : BasicBlock}
    {b i : Nat} {l : List LocalSlot} {cm : CallerMemory} {a' : Allocation}
    {aid : AllocId} {nid : Nat}
    (hCM : validCallerMemory cm = true)
    (hId : a'.allocId = aid)
    (hFind : ∃ a, findAllocation aid cm.allocations = some a)
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some .unit)
    (hRetSlot : Trusted.MirSemantics.getElem? l 0 =
      some (.immediate (some .unit))) :
    evalStepV2 (stdlibProg body)
        (scState cm
          { nextAllocId := nid
            allocations := replaceAllocation a' cm.allocations } b i l) =
      .done (.returned ⟨.unit, ⟨replaceAllocation a' cm.allocations⟩⟩) := by
  let m : MemoryState :=
    { nextAllocId := nid, allocations := replaceAllocation a' cm.allocations }
  have hSub : ∀ a, a ∈ m.allocations → a.allocId ∈ allocIdsOf cm.allocations :=
    mem_replaceAllocation_ids (fun _ hx => mem_allocIdsOf hx)
  have hNoRodata : hasEscapingRodataPtr cm m .unit .unit = false :=
    sc_isRodata_false hCM hSub (ptrOrRefAllocIds .unit .unit)
  have hRet := evalStepV2_return_ok_of_noRodata (p := stdlibProg body)
    (body := body) (defId := 0) (b := b) (i := i) (m := m)
    rfl hBB hStmt hEnd hTerm hCleanup hRetTy hRetSlot hNoRodata rfl rfl rfl
  have hFull : ∃ a, findAllocation a'.allocId cm.allocations = some a := by
    rw [hId]; exact hFind
  have hExtRet : extractReturnMemoryV2 cm m l =
      ⟨replaceAllocation a' cm.allocations⟩ := by
    rw [extractReturnMemoryV2_of_sub l hSub]
    cases cm with
    | mk allocs =>
      unfold extractCallerMemory
      have hRep := sc_extractCallerAllocations_replace nid allocs a' hFull
        [] allocs hCM (fun c hc => sc_allocIdsValid_findSelf hCM hc)
      exact congrArg CallerMemory.mk hRep
  rw [hExtRet] at hRet
  exact hRet

private theorem sc_mem_result_of_runs {b : Body} {q : Query} {ret : Val}
    {cmOut : CallerMemory} {s₀ : State}
    (hInit : initStateV2 (stdlibProg b) q = .ok s₀)
    (hRuns : RunsV2 (stdlibProg b) (fun o => o = .returned ⟨ret, cmOut⟩) s₀) :
    SliceCopyMemResultV2 b q ret cmOut :=
  let ⟨fuel, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
  let ⟨post, term, _out, beh, eq⟩ :=
    wellFormed_and_spec_of_execV2 (stdlibProg b) q fuel
      (fun o => o = .returned ⟨ret, cmOut⟩) hExec
  ⟨post.1, eq ▸ beh, term⟩

private theorem sc_evalPtrToPtr_slice_to_thin {srcMut dstMut : Mutability}
    {elem : MirTy} {p : PtrVal} {len : UInt64}
    (hNoEsc : (Mutability.beq srcMut .shared && Mutability.beq dstMut .mut) =
      false)
    (hUns : isUnsizedTy elem = false) :
    evalPtrToPtrCastV2 (.rawPtr srcMut (.slice elem)) (.slicePtr p len)
        (.rawPtr dstMut elem) = .ok (.ptr p) := by
  have hConst : (isConstRawPtrTy (.rawPtr srcMut (.slice elem)) &&
      Mutability.beq dstMut .mut) = false := by
    cases srcMut <;> exact hNoEsc
  unfold evalPtrToPtrCastV2
  dsimp only
  rw [ite_bool_false hConst]
  cases elem with
  | slice _ | str => cases hUns
  | unit | bool | char | ordering | int _ _ | nonZero _ _ | enum _
  | rangeTo _ | rangeFrom _ | range _ | array _ _ | tuple _ | option _
  | ref _ _ | rawPtr _ _ | vec _ | box _ | struct_ _ _ | adtEnum _ _
  | recAdt _ _ | recSelf _ | never | unsupported =>
    dsimp only
    rw [ite_bool_false hUns]

private theorem sc_evalRvalue_ptrMetadata {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} (lid : Nat)
    {muta : Mutability} {elem : MirTy} {p : PtrVal} {len : UInt64}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (.rawPtr muta (.slice elem)))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.slicePtr p len))))
    (hSupp : isSupportedV2LocalTy (.rawPtr muta (.slice elem)) = true) :
    evalRvalueV2 bodyLocals locals mem (.int .isize false)
        (.unaryOp .ptrMetadata (.copy ⟨lid, []⟩)) =
      .ok (.scalar (mkUint .isize len.toNat), locals, mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false (by rw [hSupp]; rfl)]
  rw [ite_bool_false (by rfl)]
  rfl

private theorem sc_evalOperandToSlotV2_copy_local {bodyLocals : List MirTy}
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

private theorem sc_evalRvalue_ptrToPtr_slice {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} (lid : Nat)
    {srcMut dstMut : Mutability} {elem : MirTy} {p : PtrVal} {len : UInt64}
    (hUns : isUnsizedTy elem = false)
    (hNoEsc : (Mutability.beq srcMut .shared && Mutability.beq dstMut .mut) =
      false)
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (.rawPtr srcMut (.slice elem)))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.slicePtr p len))))
    (hSupp : isSupportedV2LocalTy (.rawPtr srcMut (.slice elem)) = true) :
    evalRvalueV2 bodyLocals locals mem (.rawPtr dstMut elem)
        (.cast .ptrToPtr (.copy ⟨lid, []⟩) (.rawPtr dstMut elem)) =
      .ok (.ptr p, locals, mem) := by
  have hTyEq :
      (!MirTy.beq (.rawPtr dstMut elem) (.rawPtr dstMut elem)) = false := by
    rw [mirTy_beq_refl (.rawPtr dstMut elem)]; rfl
  have hCast := sc_evalPtrToPtr_slice_to_thin (srcMut := srcMut)
    (dstMut := dstMut) (elem := elem) (p := p) (len := len) hNoEsc hUns
  unfold evalRvalueV2
  dsimp only
  rw [ite_bool_false hTyEq,
    sc_evalOperandToSlotV2_copy_local hTy hSlot hSupp]
  dsimp only
  rw [hCast]

private theorem sc_evalArgOperands3_copy {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState}
    (l0 l1 l2 : Nat) {t0 t1 t2 : MirTy} {v0 v1 v2 : Val}
    (hT0 : Trusted.MirSemantics.getElem? bodyLocals l0 = some t0)
    (hT1 : Trusted.MirSemantics.getElem? bodyLocals l1 = some t1)
    (hT2 : Trusted.MirSemantics.getElem? bodyLocals l2 = some t2)
    (hS0 : Trusted.MirSemantics.getElem? locals l0 = some (.immediate (some v0)))
    (hS1 : Trusted.MirSemantics.getElem? locals l1 = some (.immediate (some v1)))
    (hS2 : Trusted.MirSemantics.getElem? locals l2 = some (.immediate (some v2)))
    (hU0 : isSupportedV2LocalTy t0 = true)
    (hU1 : isSupportedV2LocalTy t1 = true)
    (hU2 : isSupportedV2LocalTy t2 = true) :
    evalArgOperandsV2 bodyLocals locals mem
        [.copy ⟨l0, []⟩, .copy ⟨l1, []⟩, .copy ⟨l2, []⟩] =
      .ok ([(t0, v0), (t1, v1), (t2, v2)], locals, mem) := by
  unfold evalArgOperandsV2
  rw [sc_evalOperandToSlotV2_copy_local hT0 hS0 hU0]
  dsimp only
  unfold evalArgOperandsV2
  rw [sc_evalOperandToSlotV2_copy_local hT1 hS1 hU1]
  dsimp only
  unfold evalArgOperandsV2
  rw [sc_evalOperandToSlotV2_copy_local hT2 hS2 hU2]
  rfl

private theorem sc_evalBinOp_eq_usize_u64 (a b : UInt64) :
    evalBinOp .eq
      (.scalar (mkUint .isize a.toNat))
      (.scalar (mkUint .isize b.toNat)) =
      .ok (.bool (Nat.beq a.toNat b.toNat)) := by
  have hALt : a.toNat < uintMod .isize := u64_toNat_lt a
  have hBLt : b.toNat < uintMod .isize := u64_toNat_lt b
  unfold evalBinOp mkUint decodeScalar
  dsimp only
  rw [truncateBits_idem, truncateBits_idem, truncateBits_ofNat_toNat,
    truncateBits_ofNat_toNat, nat_mod_eq_of_lt hALt, nat_mod_eq_of_lt hBLt]
  change Except.ok (Val.bool (decide (Int.ofNat a.toNat = Int.ofNat b.toNat))) =
    Except.ok (Val.bool (Nat.beq a.toNat b.toNat))
  cases h : Nat.beq a.toNat b.toNat with
  | true => rw [(nat_beq_iff _ _).mp h, decide_eq_true rfl]
  | false =>
    have hNe : ¬ (Int.ofNat a.toNat = Int.ofNat b.toNat) := fun hi => by
      have hN : a.toNat = b.toNat := Int.ofNat.inj hi
      have ht := (nat_beq_iff a.toNat b.toNat).mpr hN
      rw [h] at ht; cases ht
    rw [decide_eq_false hNe]

private theorem sc_isSupportedV2LocalTy_rawPtr {muta : Mutability}
    {elem : MirTy} (hElem : isSizedNoRefV2Ty elem = true) :
    isSupportedV2LocalTy (.rawPtr muta elem) = true := by
  have hPt := sc_isSupportedV2PointeeTy_of_sizedNoRef hElem
  cases elem with
  | slice _ | str => cases hElem
  | bool | int _ _ | nonZero _ _ | char | ordering | unit | never
  | enum _ | option _ | tuple _ | array _ _ | vec _ | box _ | ref _ _
  | rawPtr _ _ | rangeTo _ | rangeFrom _ | range _ | struct_ _ _
  | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported => exact hPt

private theorem sc_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ if a ≤ b then b else a
  cases Nat.lt_or_ge b a with
  | inl hLt =>
    rw [ite_prop_false (Nat.not_le_of_gt hLt)]
    exact Nat.le_refl a
  | inr hLe =>
    rw [ite_prop_true hLe]
    exact hLe

private theorem sc_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ if a ≤ b then b else a
  cases Nat.lt_or_ge b a with
  | inl hLt =>
    rw [ite_prop_false (Nat.not_le_of_gt hLt)]
    exact Nat.le_of_lt hLt
  | inr hLe =>
    rw [ite_prop_true hLe]
    exact Nat.le_refl b

private theorem sc_lt_entryMemoryForArgsV2_nextAllocId (cm : CallerMemory)
    (ptys : List MirTy) (args : List Val) :
    maxAllocId cm.allocations < (entryMemoryForArgsV2 cm ptys args).nextAllocId := by
  have hBase : maxAllocId cm.allocations < (entryMemoryWithCaller cm).nextAllocId :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
      (Nat.le_trans (Nat.succ_le_succ (sc_le_max_left _ _)) (sc_le_max_right _ _))
  unfold entryMemoryForArgsV2
  cases tyListHasRawPtrV2 ptys with
  | false => exact hBase
  | true => exact Nat.lt_of_lt_of_le hBase (sc_le_max_left _ _)

private theorem sc_init_rawSliceCopy {elem : MirTy} {ps : PanicStrategy}
    {hlph : Bool} {cm : CallerMemory} {dstPtr srcPtr : PtrVal}
    {dstLen srcLen : UInt64}
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hDW : IntWidth.beq dstPtr.width .isize = true)
    (hSW : IntWidth.beq srcPtr.width .isize = true) :
    initStateV2 (stdlibProgWith (rawSliceCopyBody elem) ps hlph)
        { args := [.slicePtr dstPtr dstLen, .slicePtr srcPtr srcLen],
          callerMem := cm } =
      .ok (scState cm
        (scEntryMem cm (rawSliceCopyBody elem)
          [.slicePtr dstPtr dstLen, .slicePtr srcPtr srcLen])
        0 0
        [.immediate (some .unit),
         .immediate (some (.slicePtr dstPtr dstLen)),
         .immediate (some (.slicePtr srcPtr srcLen)),
         .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none, .immediate none]) := by
  let b := rawSliceCopyBody elem
  have hSuppD : isSupportedV2LocalTy (.rawPtr .mut (.slice elem)) = true := by
    change isSizedNoRefV2Ty elem = true; exact hElem
  have hSuppS : isSupportedV2LocalTy (.rawPtr .shared (.slice elem)) = true := by
    change isSizedNoRefV2Ty elem = true; exact hElem
  have hSuppPtD : isSupportedV2LocalTy (.rawPtr .mut elem) = true :=
    sc_isSupportedV2LocalTy_rawPtr hElem
  have hSuppPtS : isSupportedV2LocalTy (.rawPtr .shared elem) = true :=
    sc_isSupportedV2LocalTy_rawPtr hElem
  have hLocs : b.locals.all isSupportedV2LocalTy = true := by
    change true && (isSupportedV2LocalTy (.rawPtr .mut (.slice elem)) &&
      (isSupportedV2LocalTy (.rawPtr .shared (.slice elem)) &&
      (true && (true && (true && (isSupportedV2LocalTy (.rawPtr .mut elem) &&
      (isSupportedV2LocalTy (.rawPtr .shared elem) && (true && true)))))))) =
      true
    rw [hSuppD, hSuppS, hSuppPtD, hSuppPtS]; rfl
  have hArgs : checkArgsMatchV2
      [.slicePtr dstPtr dstLen, .slicePtr srcPtr srcLen]
      ((b.locals.drop 1).take b.argumentCount) = true := by
    change IntWidth.beq dstPtr.width .isize &&
      (IntWidth.beq srcPtr.width .isize && true) = true
    rw [hDW, hSW]; rfl
  have hCast : castTypesValid b = true := rfl
  have hInit := initStateV2_ok_of (p := stdlibProgWith b ps hlph)
    (q := { args := [.slicePtr dstPtr dstLen, .slicePtr srcPtr srcLen],
            callerMem := cm })
    (body := b) rfl rfl hCM rfl rfl rfl rfl rfl hCast rfl hLocs
    hArgs rfl rfl rfl
  have hLocs0 : initLocalsLoop b
      [.slicePtr dstPtr dstLen, .slicePtr srcPtr srcLen] 0 b.locals =
      [.immediate (some .unit),
       .immediate (some (.slicePtr dstPtr dstLen)),
       .immediate (some (.slicePtr srcPtr srcLen)),
       .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none, .immediate none] := rfl
  rw [hLocs0] at hInit
  exact hInit

private theorem sc_rawSliceCopy_bb0_runs {elem : MirTy} {ps : PanicStrategy}
    {hlph : Bool} {cm : CallerMemory} {m : MemoryState}
    {dstPtr srcPtr : PtrVal} {dstLen srcLen : UInt64}
    (hElem : isSizedNoRefV2Ty elem = true) :
    let locs0 : List LocalSlot :=
      [.immediate (some .unit),
       .immediate (some (.slicePtr dstPtr dstLen)),
       .immediate (some (.slicePtr srcPtr srcLen)),
       .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none, .immediate none]
    let locsEnd : List LocalSlot :=
      [.immediate (some .unit),
       .immediate (some (.slicePtr dstPtr dstLen)),
       .immediate (some (.slicePtr srcPtr srcLen)),
       .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
       .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
       .immediate (some (.bool (Nat.beq dstLen.toNat srcLen.toNat))),
       .immediate none, .immediate none, .immediate none]
    let tgt : BasicBlockId := if Nat.beq dstLen.toNat srcLen.toNat then 1 else 2
    evalStepV2 (stdlibProgWith (rawSliceCopyBody elem) ps hlph)
        (scState cm m 0 0 locs0) =
      .step (scState cm m 0 1
        [.immediate (some .unit),
         .immediate (some (.slicePtr dstPtr dstLen)),
         .immediate (some (.slicePtr srcPtr srcLen)),
         .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
         .immediate none, .immediate none, .immediate none, .immediate none,
         .immediate none]) ∧
    evalStepV2 (stdlibProgWith (rawSliceCopyBody elem) ps hlph)
        (scState cm m 0 1
          [.immediate (some .unit),
           .immediate (some (.slicePtr dstPtr dstLen)),
           .immediate (some (.slicePtr srcPtr srcLen)),
           .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
           .immediate none, .immediate none, .immediate none, .immediate none,
           .immediate none]) =
      .step (scState cm m 0 2
        [.immediate (some .unit),
         .immediate (some (.slicePtr dstPtr dstLen)),
         .immediate (some (.slicePtr srcPtr srcLen)),
         .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
         .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
         .immediate none, .immediate none, .immediate none, .immediate none]) ∧
    evalStepV2 (stdlibProgWith (rawSliceCopyBody elem) ps hlph)
        (scState cm m 0 2
          [.immediate (some .unit),
           .immediate (some (.slicePtr dstPtr dstLen)),
           .immediate (some (.slicePtr srcPtr srcLen)),
           .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
           .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
           .immediate none, .immediate none, .immediate none, .immediate none]) =
      .step (scState cm m 0 3 locsEnd) ∧
    evalStepV2 (stdlibProgWith (rawSliceCopyBody elem) ps hlph)
        (scState cm m 0 3 locsEnd) =
      .step (scState cm m tgt 0 locsEnd) := by
  let b := rawSliceCopyBody elem
  have hSuppD : isSupportedV2LocalTy (.rawPtr .mut (.slice elem)) = true := by
    change isSizedNoRefV2Ty elem = true; exact hElem
  have hSuppS : isSupportedV2LocalTy (.rawPtr .shared (.slice elem)) = true := by
    change isSizedNoRefV2Ty elem = true; exact hElem
  have hRv0 : evalRvalueV2 b.locals
      [.immediate (some .unit),
       .immediate (some (.slicePtr dstPtr dstLen)),
       .immediate (some (.slicePtr srcPtr srcLen)),
       .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none, .immediate none]
      m (.int .isize false) (.unaryOp .ptrMetadata (.copy ⟨1, []⟩)) =
      .ok (.scalar (mkUint .isize dstLen.toNat),
        [.immediate (some .unit),
         .immediate (some (.slicePtr dstPtr dstLen)),
         .immediate (some (.slicePtr srcPtr srcLen)),
         .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none, .immediate none], m) :=
    sc_evalRvalue_ptrMetadata 1 rfl rfl hSuppD
  have hWr0 : writePlaceDestV2
      [.immediate (some .unit),
       .immediate (some (.slicePtr dstPtr dstLen)),
       .immediate (some (.slicePtr srcPtr srcLen)),
       .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none, .immediate none]
      m (.local 3) (.int .isize false)
      (.scalar (mkUint .isize dstLen.toNat)) =
      .ok ([.immediate (some .unit),
        .immediate (some (.slicePtr dstPtr dstLen)),
        .immediate (some (.slicePtr srcPtr srcLen)),
        .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
        .immediate none, .immediate none, .immediate none, .immediate none,
        .immediate none], m) :=
    stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize dstLen.toNat)
      rfl rfl
  have hSt0 := evalStepV2_assign_local (p := stdlibProgWith b ps hlph)
    (body := b) (defId := 0) (b := 0) (i := 0) (cm := cm) (m := m)
    rfl rfl rfl rfl hRv0 hWr0 rfl
  have hRv1 : evalRvalueV2 b.locals
      [.immediate (some .unit),
       .immediate (some (.slicePtr dstPtr dstLen)),
       .immediate (some (.slicePtr srcPtr srcLen)),
       .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
       .immediate none, .immediate none, .immediate none, .immediate none,
       .immediate none]
      m (.int .isize false) (.unaryOp .ptrMetadata (.copy ⟨2, []⟩)) =
      .ok (.scalar (mkUint .isize srcLen.toNat),
        [.immediate (some .unit),
         .immediate (some (.slicePtr dstPtr dstLen)),
         .immediate (some (.slicePtr srcPtr srcLen)),
         .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
         .immediate none, .immediate none, .immediate none, .immediate none,
         .immediate none], m) :=
    sc_evalRvalue_ptrMetadata 2 rfl rfl hSuppS
  have hWr1 : writePlaceDestV2
      [.immediate (some .unit),
       .immediate (some (.slicePtr dstPtr dstLen)),
       .immediate (some (.slicePtr srcPtr srcLen)),
       .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
       .immediate none, .immediate none, .immediate none, .immediate none,
       .immediate none]
      m (.local 4) (.int .isize false)
      (.scalar (mkUint .isize srcLen.toNat)) =
      .ok ([.immediate (some .unit),
        .immediate (some (.slicePtr dstPtr dstLen)),
        .immediate (some (.slicePtr srcPtr srcLen)),
        .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
        .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
        .immediate none, .immediate none, .immediate none, .immediate none], m) :=
    stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .isize srcLen.toNat)
      rfl rfl
  have hSt1 := evalStepV2_assign_local (p := stdlibProgWith b ps hlph)
    (body := b) (defId := 0) (b := 0) (i := 1) (cm := cm) (m := m)
    rfl rfl rfl rfl hRv1 hWr1 rfl
  let locs2 : List LocalSlot :=
    [.immediate (some .unit),
     .immediate (some (.slicePtr dstPtr dstLen)),
     .immediate (some (.slicePtr srcPtr srcLen)),
     .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
     .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
     .immediate none, .immediate none, .immediate none, .immediate none]
  have hRv2 : evalRvalueV2 b.locals locs2 m .bool
      (.binaryOp .eq (.copy ⟨3, []⟩) (.copy ⟨4, []⟩)) =
      .ok (.bool (Nat.beq dstLen.toNat srcLen.toNat), locs2, m) := by
    have hL := stdlib_evalPrimitiveOperandV2_copy_local
      (bodyLocals := b.locals) (locals := locs2) (mem := m) (lid := 3)
      rfl rfl rfl rfl
    have hR := stdlib_evalPrimitiveOperandV2_copy_local
      (bodyLocals := b.locals) (locals := locs2) (mem := m) (lid := 4)
      rfl rfl rfl rfl
    exact stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h) hL hR
      (sc_evalBinOp_eq_usize_u64 dstLen srcLen)
  let locsEnd : List LocalSlot :=
    [.immediate (some .unit),
     .immediate (some (.slicePtr dstPtr dstLen)),
     .immediate (some (.slicePtr srcPtr srcLen)),
     .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
     .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
     .immediate (some (.bool (Nat.beq dstLen.toNat srcLen.toNat))),
     .immediate none, .immediate none, .immediate none]
  have hWr2 : writePlaceDestV2 locs2 m (.local 5) .bool
      (.bool (Nat.beq dstLen.toNat srcLen.toNat)) = .ok (locsEnd, m) :=
    stdlib_writePlaceDestV2_local_imm rfl rfl rfl
  have hSt2 := evalStepV2_assign_local (p := stdlibProgWith b ps hlph)
    (body := b) (defId := 0) (b := 0) (i := 2) (cm := cm) (m := m)
    rfl rfl rfl rfl hRv2 hWr2 rfl
  have hDiscr : evalPrimitiveOperandV2 b.locals locsEnd m (.copy ⟨5, []⟩) =
      .ok (.bool (Nat.beq dstLen.toNat srcLen.toNat), locsEnd, m) :=
    stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl
  have hBr : evalBoolSwitchBranches (Nat.beq dstLen.toNat srcLen.toNat) 1
      [(0, 2)] = .ok (if Nat.beq dstLen.toNat srcLen.toNat then 1 else 2) := by
    cases Nat.beq dstLen.toNat srcLen.toNat <;> rfl
  have hSt3 := evalStepV2_switchInt_bool (p := stdlibProgWith b ps hlph)
    (body := b) (defId := 0) (bIdx := 0) (i := 3) (cm := cm) (m := m)
    rfl rfl rfl rfl rfl hDiscr hBr
  exact ⟨hSt0, hSt1, hSt2, hSt3⟩

/-- Panic-abort witness for `rawSliceCopyBody elem`: whenever
`dstLen.toNat ≠ srcLen.toNat`, `--panic abort` (`stdlibAbortProg`) extracts
both slice lengths without dereferencing and aborts cleanly via
`CoreCallOp.panicAbort` (`PureStdlibAbortV2`). -/
theorem rawSliceCopy_mismatch_aborts (cm : CallerMemory) (elem : MirTy)
    (dstPtr srcPtr : PtrVal) (dstLen srcLen : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hDW : IntWidth.beq dstPtr.width .isize = true)
    (hSW : IntWidth.beq srcPtr.width .isize = true)
    (hNe : dstLen.toNat ≠ srcLen.toNat) :
    PureStdlibAbortV2 (rawSliceCopyBody elem)
      { args := [.slicePtr dstPtr dstLen, .slicePtr srcPtr srcLen],
        callerMem := cm } := by
  let b := rawSliceCopyBody elem
  let m0 := scEntryMem cm b [.slicePtr dstPtr dstLen, .slicePtr srcPtr srcLen]
  have hEq0 : m0.allocations = cm.allocations :=
    scEntryMem_allocations_eq cm b [.slicePtr dstPtr dstLen, .slicePtr srcPtr srcLen]
  have hInit := sc_init_rawSliceCopy (elem := elem) (ps := .abort) (hlph := false)
    (dstPtr := dstPtr) (srcPtr := srcPtr) (dstLen := dstLen) (srcLen := srcLen)
    hCM hElem hDW hSW
  apply pureStdlibAbortV2_of_runs hInit
  have hNeB : Nat.beq dstLen.toNat srcLen.toNat = false := by
    cases hb : Nat.beq dstLen.toNat srcLen.toNat with
    | false => rfl
    | true => exact False.elim (hNe ((nat_beq_iff _ _).mp hb))
  let ⟨hSt0, hSt1, hSt2, hSt3⟩ :=
    sc_rawSliceCopy_bb0_runs (elem := elem) (ps := .abort) (hlph := false)
      (cm := cm) (m := m0) (dstPtr := dstPtr) (srcPtr := srcPtr)
      (dstLen := dstLen) (srcLen := srcLen) hElem
  rw [hNeB] at hSt2 hSt3
  rw [ite_bool_false rfl] at hSt3
  apply runsV2_step hSt0
  apply runsV2_step hSt1
  apply runsV2_step hSt2
  apply runsV2_step hSt3
  let locsEnd : List LocalSlot :=
    [.immediate (some .unit),
     .immediate (some (.slicePtr dstPtr dstLen)),
     .immediate (some (.slicePtr srcPtr srcLen)),
     .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
     .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
     .immediate (some (.bool false)),
     .immediate none, .immediate none, .immediate none]
  have hPanic : evalStepV2 (stdlibAbortProg b) (scState cm m0 2 0 locsEnd) =
      .done (.aborted cm) := by
    let nid := m0.nextAllocId
    let allocBytes := sliceCopyMismatchMsgBytes.map rodataByteToAllocByte
    let roAlloc : Allocation := {
      allocId := nid, bytes := allocBytes, alignLog2 := 0,
      mutability := .shared, live := true }
    let m1 : MemoryState := {
      nextAllocId := nid + 1, allocations := roAlloc :: m0.allocations }
    let ptr : PtrVal := ⟨some nid, UInt64.ofNat 0, .isize⟩
    let len64 : UInt64 := UInt64.ofNat 18
    have hFindRo : findAllocation nid m1.allocations = some roAlloc := by
      change (if Nat.beq nid nid = true then some roAlloc
        else findAllocation nid m0.allocations) = some roAlloc
      rw [Nat.beq_refl]; rfl
    have hAlign0 : isAligned roAlloc (UInt64.ofNat 0).toNat 0 = true := by
      unfold isAligned
      have hMod : Nat.mod (UInt64.ofNat 0).toNat (Nat.pow 2 0) = 0 :=
        Nat.mod_one _
      rw [hMod]; rfl
    have hRefOk : refValidInMem m1 .shared .str (.slicePtr ptr len64) =
        .ok () := by
      unfold refValidInMem sliceFromRawPartsCheck sliceRefRawCheck
      dsimp only [ptr, len64]
      rw [ite_bool_false (b := Mutability.beq .shared .mut) rfl]
      have hBnd18 : (!Nat.blt ((UInt64.ofNat 18).toNat * 1) isizeMaxBytes) = false := by
        rw [(nat_blt_iff _ _).mpr (Nat.le_of_ble_eq_true rfl)]
        rfl
      rw [ite_bool_false hBnd18, hFindRo]
      dsimp only
      have hInB : isInBounds roAlloc (UInt64.ofNat 0).toNat
          (len64.toNat * 1) = true := rfl
      rw [ite_bool_false (by rw [hInB, hAlign0]; rfl)]
      rw [ite_bool_false (b := false && Nat.blt 0 (len64.toNat * 1) &&
        !Mutability.beq roAlloc.mutability .mut) rfl]
      dsimp only
      rw [ite_bool_false (by rfl)]
    have hUtf8Ok : strSliceUtf8InMem m1 ptr len64 = true := by
      unfold strSliceUtf8InMem
      dsimp only [ptr, len64]
      rw [ite_bool_false (by rfl), hFindRo]
      dsimp only [roAlloc, allocBytes]
      rw [ite_bool_false (by rfl)]
      decide
    have hOp : evalOperandToSlotV2 b.locals locsEnd m0
        (.constant sliceCopyMismatchMsgConst) =
        .ok (.ref .shared .str, some (.slicePtr ptr len64), locsEnd, m1) := by
      unfold evalOperandToSlotV2 evalRodataRefConstV2 sliceCopyMismatchMsgConst
      dsimp only
      have hHdr18 : (!Nat.blt sliceCopyMismatchMsgBytes.length isizeMaxBytes ||
          !Nat.ble 0 29 || !Nat.blt 0 (Nat.pow 2 64)) = false := by
        rw [(nat_blt_iff _ _).mpr (Nat.le_of_ble_eq_true rfl),
          (nat_blt_iff 0 (Nat.pow 2 64)).mpr (Nat.le_of_ble_eq_true rfl)]
        rfl
      rw [ite_bool_false hHdr18]
      dsimp only [allocRodataMemory, MemoryState.reserveAllocId]
      have hLen18 : (!Nat.blt 18 (Nat.pow 2 64)) = false := by
        rw [(nat_blt_iff 18 (Nat.pow 2 64)).mpr (Nat.le_of_ble_eq_true rfl)]
        rfl
      rw [ite_bool_false hLen18]
      change (match refValidInMem m1 .shared .str (.slicePtr ptr len64) with
        | .error k => Except.error k
        | .ok () =>
          if !strSliceUtf8InMem m1 ptr len64 then
            Except.error FaultKind.unsupported
          else
            Except.ok (MirTy.ref Mutability.shared MirTy.str,
              some (Val.slicePtr ptr len64), locsEnd, m1)) = _
      rw [hRefOk]
      dsimp only
      rw [ite_bool_false (by rw [hUtf8Ok]; rfl)]
    have hArgs : evalArgOperandsV2 b.locals locsEnd m0
        [.constant sliceCopyMismatchMsgConst] =
        .ok ([(.ref .shared .str, .slicePtr ptr len64)], locsEnd, m1) := by
      unfold evalArgOperandsV2; rw [hOp]; rfl
    have hVal : validatePanicAbortArgs m1
        [(.ref .shared .str, .slicePtr ptr len64)] = .ok () := by
      unfold validatePanicAbortArgs
      dsimp only
      rw [ite_bool_false (b := !IntWidth.beq ptr.width .isize) rfl, hRefOk]
      dsimp only
      rw [ite_bool_false (by rw [hUtf8Ok]; rfl)]
    have hCore := evalStepV2_coreCall_panicAbort_ok
      (p := stdlibAbortProg b) (body := b)
      (f := frameV2 0 2 0 locsEnd) (callers := []) (cm := cm) (m := m0)
      (m1 := m1) rfl rfl rfl rfl rfl rfl rfl rfl rfl hArgs hVal rfl rfl
      rfl
    have hGt : maxAllocId cm.allocations < roAlloc.allocId :=
      sc_lt_entryMemoryForArgsV2_nextAllocId cm
        ((b.locals.drop 1).take b.argumentCount)
        [.slicePtr dstPtr dstLen, .slicePtr srcPtr srcLen]
    have hExt : extractCallerMemory cm m1 = cm := by
      have hM1Eq : m1 = ⟨nid + 1, roAlloc :: cm.allocations⟩ := by
        exact congrArg (fun allocs =>
          ({ nextAllocId := nid + 1, allocations := roAlloc :: allocs } : MemoryState))
          hEq0
      rw [hM1Eq, extractCallerMemory_cons_fresh hGt]
      exact congrArg CallerMemory.mk
        (sc_extractCallerAllocations_eq (entryMemoryWithCaller cm)
          cm.allocations (fun c hc => sc_allocIdsValid_findSelf hCM hc))
    rw [hExt] at hCore
    exact hCore
  exact runsV2_done hPanic rfl

private theorem sc_rawSliceCopy_bb1_prefix {elem : MirTy} {ps : PanicStrategy}
    {hlph : Bool} {cm : CallerMemory} {m : MemoryState}
    {dstPtr srcPtr : PtrVal} {dstLen srcLen : UInt64}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hDW : IntWidth.beq dstPtr.width .isize = true)
    (hSW : IntWidth.beq srcPtr.width .isize = true) :
    let locsIn : List LocalSlot :=
      [.immediate (some .unit),
       .immediate (some (.slicePtr dstPtr dstLen)),
       .immediate (some (.slicePtr srcPtr srcLen)),
       .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
       .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
       .immediate (some (.bool (Nat.beq dstLen.toNat srcLen.toNat))),
       .immediate none, .immediate none, .immediate none]
    let locsMid : List LocalSlot :=
      [.immediate (some .unit),
       .immediate (some (.slicePtr dstPtr dstLen)),
       .immediate (some (.slicePtr srcPtr srcLen)),
       .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
       .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
       .immediate (some (.bool (Nat.beq dstLen.toNat srcLen.toNat))),
       .immediate (some (.ptr dstPtr)),
       .immediate none, .immediate none]
    let locsOut : List LocalSlot :=
      [.immediate (some .unit),
       .immediate (some (.slicePtr dstPtr dstLen)),
       .immediate (some (.slicePtr srcPtr srcLen)),
       .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
       .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
       .immediate (some (.bool (Nat.beq dstLen.toNat srcLen.toNat))),
       .immediate (some (.ptr dstPtr)),
       .immediate (some (.ptr srcPtr)),
       .immediate none]
    evalStepV2 (stdlibProgWith (rawSliceCopyBody elem) ps hlph)
        (scState cm m 1 0 locsIn) = .step (scState cm m 1 1 locsMid) ∧
    evalStepV2 (stdlibProgWith (rawSliceCopyBody elem) ps hlph)
        (scState cm m 1 1 locsMid) = .step (scState cm m 1 2 locsOut) := by
  let b := rawSliceCopyBody elem
  have hUns := sc_isSizedNoRef_unsized_false hElem
  have hSuppD : isSupportedV2LocalTy (.rawPtr .mut (.slice elem)) = true := by
    change isSizedNoRefV2Ty elem = true; exact hElem
  have hSuppS : isSupportedV2LocalTy (.rawPtr .shared (.slice elem)) = true := by
    change isSizedNoRefV2Ty elem = true; exact hElem
  have hChkPtD : checkValV2 (.ptr dstPtr) (.rawPtr .mut elem) = true := by
    unfold checkValV2; rw [hUns, hDW]; rfl
  have hChkPtS : checkValV2 (.ptr srcPtr) (.rawPtr .shared elem) = true := by
    unfold checkValV2; rw [hUns, hSW]; rfl
  have hDstRefl : (!MirTy.beq (.rawPtr .mut elem) (.rawPtr .mut elem)) = false := by
    rw [mirTy_beq_refl (.rawPtr .mut elem)]; rfl
  have hSrcRefl :
      (!MirTy.beq (.rawPtr .shared elem) (.rawPtr .shared elem)) = false := by
    rw [mirTy_beq_refl (.rawPtr .shared elem)]; rfl
  let locsIn : List LocalSlot :=
    [.immediate (some .unit),
     .immediate (some (.slicePtr dstPtr dstLen)),
     .immediate (some (.slicePtr srcPtr srcLen)),
     .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
     .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
     .immediate (some (.bool (Nat.beq dstLen.toNat srcLen.toNat))),
     .immediate none, .immediate none, .immediate none]
  let locsMid : List LocalSlot :=
    [.immediate (some .unit),
     .immediate (some (.slicePtr dstPtr dstLen)),
     .immediate (some (.slicePtr srcPtr srcLen)),
     .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
     .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
     .immediate (some (.bool (Nat.beq dstLen.toNat srcLen.toNat))),
     .immediate (some (.ptr dstPtr)),
     .immediate none, .immediate none]
  let locsOut : List LocalSlot :=
    [.immediate (some .unit),
     .immediate (some (.slicePtr dstPtr dstLen)),
     .immediate (some (.slicePtr srcPtr srcLen)),
     .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
     .immediate (some (.scalar (mkUint .isize srcLen.toNat))),
     .immediate (some (.bool (Nat.beq dstLen.toNat srcLen.toNat))),
     .immediate (some (.ptr dstPtr)),
     .immediate (some (.ptr srcPtr)),
     .immediate none]
  have hRv0 : evalRvalueV2 b.locals locsIn m (.rawPtr .mut elem)
      (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr .mut elem)) =
      .ok (.ptr dstPtr, locsIn, m) :=
    sc_evalRvalue_ptrToPtr_slice 1 hUns rfl rfl rfl hSuppD
  have hWr0 : writePlaceDestV2 locsIn m (.local 6) (.rawPtr .mut elem)
      (.ptr dstPtr) = .ok (locsMid, m) :=
    stdlib_writePlaceDestV2_local_imm hChkPtD rfl rfl
  have hSt0 := evalStepV2_assign_local (p := stdlibProgWith b ps hlph)
    (body := b) (defId := 0) (b := 1) (i := 0) (cm := cm) (m := m)
    rfl rfl rfl rfl hRv0 hWr0 rfl
  have hRv1 : evalRvalueV2 b.locals locsMid m (.rawPtr .shared elem)
      (.cast .ptrToPtr (.copy ⟨2, []⟩) (.rawPtr .shared elem)) =
      .ok (.ptr srcPtr, locsMid, m) :=
    sc_evalRvalue_ptrToPtr_slice 2 hUns rfl rfl rfl hSuppS
  have hWr1 : writePlaceDestV2 locsMid m (.local 7) (.rawPtr .shared elem)
      (.ptr srcPtr) = .ok (locsOut, m) :=
    stdlib_writePlaceDestV2_local_imm hChkPtS rfl rfl
  have hSt1 := evalStepV2_assign_local (p := stdlibProgWith b ps hlph)
    (body := b) (defId := 0) (b := 1) (i := 1) (cm := cm) (m := m)
    rfl rfl rfl rfl hRv1 hWr1 rfl
  exact ⟨hSt0, hSt1⟩

/-- Operational `[T]::copy_from_slice` contract on equal-length, aligned,
non-overlapping, provenance-free slices (`rawSliceCopyBody elem`): updates
destination allocation `dAid` in `CallerMemory` cleanly via
`SliceCopyMemResultV2`. -/
theorem rawSliceCopy_eq_len_exec (cm : CallerMemory) (elem : MirTy)
    (lay : LayoutData) (dstPtr srcPtr : PtrVal) (dstLen srcLen : UInt64)
    (sAid dAid : AllocId) (srcAlloc dstAlloc : Allocation)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hDW : IntWidth.beq dstPtr.width .isize = true)
    (hSW : IntWidth.beq srcPtr.width .isize = true)
    (hLenEq : dstLen = srcLen)
    (hLay : layoutOfTyV2 elem = some lay)
    (hBoundTot : dstLen.toNat * lay.size < isizeMaxBytes)
    (hTotPos : 0 < dstLen.toNat * lay.size)
    (hSAid : srcPtr.allocId = some sAid)
    (hDAid : dstPtr.allocId = some dAid)
    (hDisj : sAid ≠ dAid ∨
      specSliceRangesDisjoint srcPtr.offsetBytes.toNat dstPtr.offsetBytes.toNat
        (dstLen.toNat * lay.size) = true)
    (hSFind : findAllocation sAid cm.allocations = some srcAlloc)
    (hSLive : srcAlloc.live = true)
    (hSBound : srcPtr.offsetBytes.toNat + dstLen.toNat * lay.size ≤
      srcAlloc.bytes.length)
    (hSAl : isAligned srcAlloc srcPtr.offsetBytes.toNat lay.alignLog2 = true)
    (hNoProv : anyByteHasProv ((srcAlloc.bytes.drop
      srcPtr.offsetBytes.toNat).take (dstLen.toNat * lay.size)) = false)
    (hDFind : findAllocation dAid cm.allocations = some dstAlloc)
    (hDLive : dstAlloc.live = true)
    (hDMut : dstAlloc.mutability = .mut)
    (hDBound : dstPtr.offsetBytes.toNat + dstLen.toNat * lay.size ≤
      dstAlloc.bytes.length)
    (hDAl : isAligned dstAlloc dstPtr.offsetBytes.toNat lay.alignLog2 = true) :
    let slice := (srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).take
      (dstLen.toNat * lay.size)
    let dst' := specSliceReplaceBytesAlloc dstAlloc dstPtr.offsetBytes.toNat slice
    SliceCopyMemResultV2 (rawSliceCopyBody elem)
      { args := [.slicePtr dstPtr dstLen, .slicePtr srcPtr srcLen],
        callerMem := cm }
      .unit ⟨replaceAllocation dst' cm.allocations⟩ := by
  subst hLenEq
  dsimp only
  let b := rawSliceCopyBody elem
  let slice := (srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).take
    (dstLen.toNat * lay.size)
  let dst' := specSliceReplaceBytesAlloc dstAlloc dstPtr.offsetBytes.toNat slice
  let m0 := scEntryMem cm b [.slicePtr dstPtr dstLen, .slicePtr srcPtr dstLen]
  have hEq0 : m0.allocations = cm.allocations :=
    scEntryMem_allocations_eq cm b
      [.slicePtr dstPtr dstLen, .slicePtr srcPtr dstLen]
  have hSFindM0 : findAllocation sAid m0.allocations = some srcAlloc := by
    rw [hEq0]; exact hSFind
  have hDFindM0 : findAllocation dAid m0.allocations = some dstAlloc := by
    rw [hEq0]; exact hDFind
  have hUns := sc_isSizedNoRef_unsized_false hElem
  have hPt := sc_isSupportedV2PointeeTy_of_sizedNoRef hElem
  have hSuppPtD : isSupportedV2LocalTy (.rawPtr .mut elem) = true :=
    sc_isSupportedV2LocalTy_rawPtr hElem
  have hSuppPtS : isSupportedV2LocalTy (.rawPtr .shared elem) = true :=
    sc_isSupportedV2LocalTy_rawPtr hElem
  have hInit := sc_init_rawSliceCopy (elem := elem) (ps := .unwind) (hlph := true)
    (dstPtr := dstPtr) (srcPtr := srcPtr) (dstLen := dstLen) (srcLen := dstLen)
    hCM hElem hDW hSW
  apply sc_mem_result_of_runs hInit
  let ⟨hSt0, hSt1, hSt2, hSt3⟩ :=
    sc_rawSliceCopy_bb0_runs (elem := elem) (ps := .unwind) (hlph := true)
      (cm := cm) (m := m0) (dstPtr := dstPtr) (srcPtr := srcPtr)
      (dstLen := dstLen) (srcLen := dstLen) hElem
  rw [nat_beq_refl] at hSt2 hSt3
  rw [ite_bool_true rfl] at hSt3
  let ⟨hB10, hB11⟩ :=
    sc_rawSliceCopy_bb1_prefix (elem := elem) (ps := .unwind) (hlph := true)
      (cm := cm) (m := m0) (dstPtr := dstPtr) (srcPtr := srcPtr)
      (dstLen := dstLen) (srcLen := dstLen) hElem hDW hSW
  rw [nat_beq_refl] at hB10 hB11
  apply runsV2_step hSt0
  apply runsV2_step hSt1
  apply runsV2_step hSt2
  apply runsV2_step hSt3
  apply runsV2_step hB10
  apply runsV2_step hB11
  let locsOut : List LocalSlot :=
    [.immediate (some .unit),
     .immediate (some (.slicePtr dstPtr dstLen)),
     .immediate (some (.slicePtr srcPtr dstLen)),
     .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
     .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.ptr dstPtr)),
     .immediate (some (.ptr srcPtr)),
     .immediate none]
  have hArgOp : evalArgOperandsV2 b.locals locsOut m0
      [.copy ⟨6, []⟩, .copy ⟨7, []⟩, .copy ⟨3, []⟩] =
      .ok ([(.rawPtr .mut elem, .ptr dstPtr),
            (.rawPtr .shared elem, .ptr srcPtr),
            (.int .isize false, .scalar (mkUint .isize dstLen.toNat))],
           locsOut, m0) :=
    sc_evalArgOperands3_copy 6 7 3 rfl rfl rfl rfl rfl rfl hSuppPtD hSuppPtS rfl
  let m1 : MemoryState :=
    { nextAllocId := m0.nextAllocId
      allocations := replaceAllocation dst' cm.allocations }
  have hTotEq : (truncateBits .isize (mkUint .isize dstLen.toNat).bits).toNat *
      lay.size = dstLen.toNat * lay.size := by
    have hTr : (truncateBits .isize (mkUint .isize dstLen.toNat).bits).toNat =
        dstLen.toNat := by
      have hModLt : dstLen.toNat < uintMod .isize := u64_toNat_lt dstLen
      unfold mkUint
      dsimp only
      rw [truncateBits_idem, truncateBits_ofNat_toNat, nat_mod_eq_of_lt hModLt]
    rw [hTr]
  have hCall : execCoreCallOpWithMemOutcome m0
      (.ptrCopyFromNonoverlapping elem)
      [(.rawPtr .mut elem, .ptr dstPtr),
       (.rawPtr .shared elem, .ptr srcPtr),
       (.int .isize false, .scalar (mkUint .isize dstLen.toNat))] .unit =
      .ok .unit m1 := by
    have hDisp : execCoreCallOpWithMemOutcome m0
        (.ptrCopyFromNonoverlapping elem)
        [(.rawPtr .mut elem, .ptr dstPtr),
         (.rawPtr .shared elem, .ptr srcPtr),
         (.int .isize false, .scalar (mkUint .isize dstLen.toNat))] .unit =
        CoreCallOutcome.ofExcept (execCoreContractOpInfallible m0
          (.ptrCopyFromNonoverlapping elem)
          [(.rawPtr .mut elem, .ptr dstPtr),
           (.rawPtr .shared elem, .ptr srcPtr),
           (.int .isize false, .scalar (mkUint .isize dstLen.toNat))] .unit) :=
      rfl
    have hWfCnt : (mkUint .isize dstLen.toNat).wf = true := by
      unfold mkUint ScalarVal.wf
      dsimp only
      rw [truncateBits_idem]
      exact beq_self_eq_true _
    have hNoOv : (Nat.beq sAid dAid &&
        !(Nat.ble (srcPtr.offsetBytes.toNat + dstLen.toNat * lay.size)
            dstPtr.offsetBytes.toNat ||
          Nat.ble (dstPtr.offsetBytes.toNat + dstLen.toNat * lay.size)
            srcPtr.offsetBytes.toNat)) = false := by
      cases hDisj with
      | inl hNe =>
        cases hEq : Nat.beq sAid dAid with
        | false => rfl
        | true => exact False.elim (hNe ((nat_beq_iff _ _).mp hEq))
      | inr hSp =>
        unfold specSliceRangesDisjoint at hSp
        change (Nat.beq sAid dAid && !_) = false
        rw [hSp]
        cases Nat.beq sAid dAid <;> rfl
    have hRd : readBytes m0 ⟨sAid, srcPtr.offsetBytes.toNat⟩
        (dstLen.toNat * lay.size) lay.alignLog2 = .ok slice := by
      unfold readBytes
      rw [hSFindM0]
      dsimp only
      have hNz : Nat.beq (dstLen.toNat * lay.size) 0 = false := by
        cases hb : Nat.beq (dstLen.toNat * lay.size) 0 with
        | false => rfl
        | true =>
          have hz := (nat_beq_iff _ _).mp hb
          rw [hz] at hTotPos; cases hTotPos
      have hInB : isInBounds srcAlloc srcPtr.offsetBytes.toNat
          (dstLen.toNat * lay.size) = true :=
        (nat_ble_iff _ _).mpr hSBound
      have hBad : (!srcAlloc.live ||
          !isInBounds srcAlloc srcPtr.offsetBytes.toNat
            (dstLen.toNat * lay.size) ||
          !isAligned srcAlloc srcPtr.offsetBytes.toNat lay.alignLog2) =
          false := by
        rw [hSLive, hInB, hSAl]; rfl
      rw [ite_bool_false hNz, ite_bool_false hBad]
    have hWrB : writeBytes m0 ⟨dAid, dstPtr.offsetBytes.toNat⟩ lay.alignLog2
        slice = .ok m1 := by
      have hSliceLen : slice.length = dstLen.toNat * lay.size := by
        have hSub : dstLen.toNat * lay.size ≤
            (srcAlloc.bytes.drop srcPtr.offsetBytes.toNat).length := by
          rw [sc_drop_len]
          exact Nat.le_sub_of_add_le
            (Nat.add_comm _ _ ▸ hSBound)
        exact sc_take_len_of_le _ _ hSub
      have hNz : Nat.beq slice.length 0 = false := by
        rw [hSliceLen]
        cases hb : Nat.beq (dstLen.toNat * lay.size) 0 with
        | false => rfl
        | true =>
          have hz := (nat_beq_iff _ _).mp hb
          rw [hz] at hTotPos; cases hTotPos
      have hInB : isInBounds dstAlloc dstPtr.offsetBytes.toNat slice.length =
          true := by
        rw [hSliceLen]; exact (nat_ble_iff _ _).mpr hDBound
      have hBad : (!dstAlloc.live ||
          !isInBounds dstAlloc dstPtr.offsetBytes.toNat slice.length ||
          !isAligned dstAlloc dstPtr.offsetBytes.toNat lay.alignLog2) =
          false := by
        rw [hDLive, hInB, hDAl]; rfl
      have hDstEq : (⟨dstAlloc.allocId, dstAlloc.alignLog2, .mut,
          dstAlloc.bytes.take dstPtr.offsetBytes.toNat ++ slice ++
            dstAlloc.bytes.drop (dstPtr.offsetBytes.toNat + slice.length),
          dstAlloc.live⟩ : Allocation) = dst' := by
        cases dstAlloc
        dsimp only at hDMut
        subst hDMut
        rfl
      unfold writeBytes
      rw [hDFindM0]
      dsimp only
      rw [ite_bool_false hNz, ite_bool_false hBad, hDMut]
      dsimp only
      rw [hEq0]
      exact congrArg (fun a => (Except.ok
        ({ nextAllocId := m0.nextAllocId,
           allocations := replaceAllocation a cm.allocations } : MemoryState) :
          Except FaultKind MemoryState)) hDstEq
    have hNzTot : Nat.beq (dstLen.toNat * lay.size) 0 = false := by
      cases hb : Nat.beq (dstLen.toNat * lay.size) 0 with
      | false => rfl
      | true =>
        have hz := (nat_beq_iff _ _).mp hb
        rw [hz] at hTotPos; cases hTotPos
    have hHead : (!Mutability.beq .mut .mut || !Mutability.beq .shared .shared ||
        !MirTy.beq elem elem || !MirTy.beq elem elem ||
        !MirTy.beq .unit .unit || (mkUint .isize dstLen.toNat).signed ||
        !(mkUint .isize dstLen.toNat).wf ||
        !IntWidth.beq (mkUint .isize dstLen.toNat).width .isize) = false := by
      change (!true || !true || !MirTy.beq elem elem || !MirTy.beq elem elem ||
        !true || false || !(mkUint .isize dstLen.toNat).wf || !true) = false
      rw [mirTy_beq_refl elem, hWfCnt]; rfl
    have hPtrGuard : (isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
        !IntWidth.beq srcPtr.width .isize ||
        !IntWidth.beq dstPtr.width .isize) = false := by
      rw [hUns, hPt, hSW, hDW]; rfl
    rw [hDisp]
    unfold execCoreContractOpInfallible
    dsimp only
    rw [ite_bool_false hHead]
    unfold execPtrCopyNonoverlapping
    rw [ite_bool_false hPtrGuard, hLay]
    dsimp only
    rw [hTotEq, ite_bool_false (by rw [(nat_blt_iff _ _).mpr hBoundTot]; rfl),
      ite_bool_false hNzTot, hSAid, hDAid]
    dsimp only
    rw [ite_bool_false hNoOv, hRd]
    dsimp only
    rw [ite_bool_false hNoProv, hWrB]
    rfl
  let locsRet : List LocalSlot :=
    [.immediate (some .unit),
     .immediate (some (.slicePtr dstPtr dstLen)),
     .immediate (some (.slicePtr srcPtr dstLen)),
     .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
     .immediate (some (.scalar (mkUint .isize dstLen.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.ptr dstPtr)),
     .immediate (some (.ptr srcPtr)),
     .immediate none]
  have hWr : writePlaceV2 b.locals locsOut m1 ⟨0, []⟩ .unit .unit =
      .ok (locsRet, m1) :=
    writePlaceV2_immediate_ok rfl rfl rfl
  apply runsV2_step (s' := scState cm m1 3 0 locsRet)
  · exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hArgOp hCall hWr rfl
  have hDstId : dst'.allocId = dAid :=
    @Anneal.MirWp.findAllocation_allocId_eq dAid cm.allocations dstAlloc hDFind
  apply runsV2_done (out := .returned ⟨.unit, ⟨replaceAllocation dst' cm.allocations⟩⟩)
  · exact sc_return_replaced_ok hCM hDstId
      ⟨dstAlloc, hDFind⟩ rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Negative soundness / UB witness for `rawSliceCopyBody elem`: equal slice
lengths whose ranges overlap in the same allocation `aid` fault with
`.fault .undefined` (`¬ WellFormedV2`). -/
theorem rawSliceCopy_overlap_ub (cm : CallerMemory) (elem : MirTy)
    (lay : LayoutData) (aid : AllocId) (dOff sOff len : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hLay : layoutOfTyV2 elem = some lay)
    (hBoundTot : len.toNat * lay.size < isizeMaxBytes)
    (hTotPos : 0 < len.toNat * lay.size)
    (hOverlap : specSliceRangesDisjoint sOff.toNat dOff.toNat
      (len.toNat * lay.size) = false) :
    let pD : PtrVal := ⟨some aid, dOff, .isize⟩
    let pS : PtrVal := ⟨some aid, sOff, .isize⟩
    ReachesResultV2 (stdlibProg (rawSliceCopyBody elem))
      { args := [.slicePtr pD len, .slicePtr pS len], callerMem := cm }
      (.fault .undefined) ∧
    ¬ WellFormedV2 (stdlibProg (rawSliceCopyBody elem))
      { args := [.slicePtr pD len, .slicePtr pS len], callerMem := cm } := by
  dsimp only
  let b := rawSliceCopyBody elem
  let pD : PtrVal := ⟨some aid, dOff, .isize⟩
  let pS : PtrVal := ⟨some aid, sOff, .isize⟩
  let m0 := scEntryMem cm b [.slicePtr pD len, .slicePtr pS len]
  have hInit := sc_init_rawSliceCopy (elem := elem) (ps := .unwind) (hlph := true)
    (dstPtr := pD) (srcPtr := pS) (dstLen := len) (srcLen := len)
    hCM hElem rfl rfl
  let ⟨hSt0, hSt1, hSt2, hSt3⟩ :=
    sc_rawSliceCopy_bb0_runs (elem := elem) (ps := .unwind) (hlph := true)
      (cm := cm) (m := m0) (dstPtr := pD) (srcPtr := pS)
      (dstLen := len) (srcLen := len) hElem
  rw [nat_beq_refl] at hSt2 hSt3
  rw [ite_bool_true rfl] at hSt3
  let ⟨hB10, hB11⟩ :=
    sc_rawSliceCopy_bb1_prefix (elem := elem) (ps := .unwind) (hlph := true)
      (cm := cm) (m := m0) (dstPtr := pD) (srcPtr := pS)
      (dstLen := len) (srcLen := len) hElem rfl rfl
  rw [nat_beq_refl] at hB10 hB11
  let locsOut : List LocalSlot :=
    [.immediate (some .unit),
     .immediate (some (.slicePtr pD len)),
     .immediate (some (.slicePtr pS len)),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.scalar (mkUint .isize len.toNat))),
     .immediate (some (.bool true)),
     .immediate (some (.ptr pD)),
     .immediate (some (.ptr pS)),
     .immediate none]
  have hUns := sc_isSizedNoRef_unsized_false hElem
  have hPt := sc_isSupportedV2PointeeTy_of_sizedNoRef hElem
  have hSuppPtD : isSupportedV2LocalTy (.rawPtr .mut elem) = true :=
    sc_isSupportedV2LocalTy_rawPtr hElem
  have hSuppPtS : isSupportedV2LocalTy (.rawPtr .shared elem) = true :=
    sc_isSupportedV2LocalTy_rawPtr hElem
  have hArgOp : evalArgOperandsV2 b.locals locsOut m0
      [.copy ⟨6, []⟩, .copy ⟨7, []⟩, .copy ⟨3, []⟩] =
      .ok ([(.rawPtr .mut elem, .ptr pD),
            (.rawPtr .shared elem, .ptr pS),
            (.int .isize false, .scalar (mkUint .isize len.toNat))],
           locsOut, m0) :=
    sc_evalArgOperands3_copy 6 7 3 rfl rfl rfl rfl rfl rfl hSuppPtD hSuppPtS rfl
  have hFault : execCoreCallOpWithMemOutcome m0
      (.ptrCopyFromNonoverlapping elem)
      [(.rawPtr .mut elem, .ptr pD),
       (.rawPtr .shared elem, .ptr pS),
       (.int .isize false, .scalar (mkUint .isize len.toNat))] .unit =
      .fault .undefined := by
    have hDisp : execCoreCallOpWithMemOutcome m0
        (.ptrCopyFromNonoverlapping elem)
        [(.rawPtr .mut elem, .ptr pD),
         (.rawPtr .shared elem, .ptr pS),
         (.int .isize false, .scalar (mkUint .isize len.toNat))] .unit =
        CoreCallOutcome.ofExcept (execCoreContractOpInfallible m0
          (.ptrCopyFromNonoverlapping elem)
          [(.rawPtr .mut elem, .ptr pD),
           (.rawPtr .shared elem, .ptr pS),
           (.int .isize false, .scalar (mkUint .isize len.toNat))] .unit) :=
      rfl
    have hWfCnt : (mkUint .isize len.toNat).wf = true := by
      unfold mkUint ScalarVal.wf
      dsimp only
      rw [truncateBits_idem]
      exact beq_self_eq_true _
    have hHead : (!Mutability.beq .mut .mut || !Mutability.beq .shared .shared ||
        !MirTy.beq elem elem || !MirTy.beq elem elem ||
        !MirTy.beq .unit .unit || (mkUint .isize len.toNat).signed ||
        !(mkUint .isize len.toNat).wf ||
        !IntWidth.beq (mkUint .isize len.toNat).width .isize) = false := by
      change (!true || !true || !MirTy.beq elem elem || !MirTy.beq elem elem ||
        !true || false || !(mkUint .isize len.toNat).wf || !true) = false
      rw [mirTy_beq_refl elem, hWfCnt]; rfl
    have hPtrGuard : (isUnsizedTy elem || !isSupportedV2PointeeTy elem ||
        !IntWidth.beq pS.width .isize ||
        !IntWidth.beq pD.width .isize) = false := by
      rw [hUns, hPt]; rfl
    have hTotEq : (truncateBits .isize (mkUint .isize len.toNat).bits).toNat *
        lay.size = len.toNat * lay.size := by
      have hModLt : len.toNat < uintMod .isize := u64_toNat_lt len
      unfold mkUint
      dsimp only
      rw [truncateBits_idem, truncateBits_ofNat_toNat, nat_mod_eq_of_lt hModLt]
    have hNzTot : Nat.beq (len.toNat * lay.size) 0 = false := by
      cases hb : Nat.beq (len.toNat * lay.size) 0 with
      | false => rfl
      | true =>
        have hz := (nat_beq_iff _ _).mp hb
        rw [hz] at hTotPos; cases hTotPos
    have hOvTrue : (Nat.beq aid aid &&
        !(Nat.ble (sOff.toNat + len.toNat * lay.size) dOff.toNat ||
          Nat.ble (dOff.toNat + len.toNat * lay.size) sOff.toNat)) = true := by
      unfold specSliceRangesDisjoint at hOverlap
      rw [nat_beq_refl, hOverlap]
      rfl
    rw [hDisp]
    unfold execCoreContractOpInfallible
    dsimp only
    rw [ite_bool_false hHead]
    unfold execPtrCopyNonoverlapping
    rw [ite_bool_false hPtrGuard, hLay]
    dsimp only
    rw [hTotEq, ite_bool_false (by rw [(nat_blt_iff _ _).mpr hBoundTot]; rfl),
      ite_bool_false hNzTot]
    rw [show pS.allocId = some aid from rfl,
      show pS.offsetBytes = sOff from rfl,
      show pD.offsetBytes = dOff from rfl]
    dsimp only
    rw [ite_bool_true hOvTrue]
    rfl
  have hStep : evalStepV2 (stdlibProg b) (scState cm m0 1 2 locsOut) =
      .fault .undefined := by
    unfold evalStepV2
    dsimp only [scState, stateV2, frameV2, activeFrameBody]
    have hBody : Trusted.MirSemantics.getElem? (stdlibProg b).bodies 0 = some b :=
      rfl
    rw [hBody]
    dsimp only
    change evalTerminatorV2 b
      { statements := [
          .assign ⟨6, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr .mut elem)),
          .assign ⟨7, []⟩ (.cast .ptrToPtr (.copy ⟨2, []⟩) (.rawPtr .shared elem))
        ]
        terminator := .coreCall (.ptrCopyFromNonoverlapping elem)
          [.copy ⟨6, []⟩, .copy ⟨7, []⟩, .copy ⟨3, []⟩]
          ⟨0, []⟩ (some 3) .continue_ }
      (frameV2 0 1 2 locsOut) m0 cm .unwind true false = .fault .undefined
    unfold evalTerminatorV2
    dsimp only
    rw [ite_bool_false (by rfl)]
    rw [hArgOp]
    dsimp only [locsOut, b, rawSliceCopyBody, Trusted.MirSemantics.getElem?]
    rw [hFault]
  have hReach : ReachesResultV2 (stdlibProg b)
      { args := [.slicePtr pD len, .slicePtr pS len], callerMem := cm }
      (.fault .undefined) := by
    unfold ReachesResultV2 stdlibProg
    rw [hInit]
    refine ⟨scState cm m0 1 2 locsOut, ?_, ⟨0, rfl, hStep⟩⟩
    exact ReachesV2.head ⟨0, rfl, hSt0⟩ (ReachesV2.head ⟨0, rfl, hSt1⟩
      (ReachesV2.head ⟨0, rfl, hSt2⟩ (ReachesV2.head ⟨0, rfl, hSt3⟩
        (ReachesV2.head ⟨0, rfl, hB10⟩ (ReachesV2.head ⟨0, rfl, hB11⟩
          (ReachesV2.refl _))))))
  exact ⟨hReach, fun hWf => hWf.2 .undefined hReach⟩

end Anneal.Stdlib.SliceCopy

end