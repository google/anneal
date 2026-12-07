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
public import Anneal.MirWp.LeBytesBridge

public section

namespace Anneal.Stdlib.Zeroed

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.LeBytesBridge Anneal.Stdlib Anneal.Stdlib.Mem

/-!
# Zero-TCB Verified `core::mem::zeroed` (`Anneal.Stdlib.Zeroed`)

Pure specifications, byte-decoding theorems, direct trusted `CoreCallOp`
bridges, and Profile v2 operational contracts for `core::mem::zeroed::<T>()`
(`CoreCallOp.memZeroed ty`), directly supporting `zerocopy::FromZeros`:

- **Positive (`FromZeros`) coverage:** integer scalars (`uN`/`iN`), `bool`
  (`false`), `()`, `char` (`'\x00'`), sized raw pointers `*const/*mut T` and
  slice raw pointers `*const/*mut [T]` (null provenance-free pointers),
  `Option<bool>` (`Some(false)`), `Option<()>` (`None`), `Option<iN/uN>`
  (`None`), and size-bounded fixed arrays `[T; N]` over supported data
  elements (`isSupportedV2DataTy`, including concrete `[u8; N]` / `[iN/uN; N]`
  buffers), proved via `decodeValV2`, `execCoreCallOp`, `specZeroed?_sound`,
  and operational `memZeroed_*_exec` contracts.
- **Fail-closed negative (`!FromZeros`) coverage:** references (`&T`/`&mut T`),
  non-zero wrappers (`NonZero<T>`), overflow-pair tuples `(iN/uN, bool)`, and
  owned heap handles (`Vec<T>`/`Box<T>`), proved both at `execCoreCallOp` and
  operationally (`ReachesResultV2 ... (.fault .unsupported) ∧ ¬ WellFormedV2`).

Zero TCB files are modified. First-customer note: operational wrappers use
the synthetic single-block `Body` `memZeroedBody` calling
`TerminatorKind.coreCall (.memZeroed ty)` rather than captured
`zerocopy::FromZeros` MIR directly; fixed-size byte/scalar arrays and null raw
pointers model the core `zerocopy` zeroing primitives.
-/

/-! ## Local List & Byte Helpers -/

private theorem list_replicate_snoc {α : Type} (x : α) :
    ∀ n : Nat, List.replicate n x ++ [x] = x :: List.replicate n x
  | 0 => rfl
  | n + 1 => by
    change x :: (List.replicate n x ++ [x]) = x :: (x :: List.replicate n x)
    rw [list_replicate_snoc x n]

private theorem list_reverse_replicate {α : Type} (x : α) :
    ∀ n : Nat, (List.replicate n x).reverse = List.replicate n x
  | 0 => rfl
  | n + 1 => by
    change (x :: List.replicate n x).reverse = x :: List.replicate n x
    rw [List.reverse_cons, list_reverse_replicate x n, list_replicate_snoc]

private theorem natOfLeBytes_replicate_zero :
    ∀ n : Nat, natOfLeBytes (List.replicate n (0 : UInt8)) = 0
  | 0 => rfl
  | n + 1 => by
    unfold List.replicate natOfLeBytes
    rw [natOfLeBytes_replicate_zero n]
    rfl

private theorem decodeUInt_replicate_zero (endian : TargetEndian) (n : Nat) :
    decodeUInt endian (List.replicate n (0 : UInt8)) = 0 := by
  unfold decodeUInt
  cases endian with
  | little => exact natOfLeBytes_replicate_zero n
  | big => rw [list_reverse_replicate]; exact natOfLeBytes_replicate_zero n

private theorem provMatch_none_replicate_zero :
    ∀ n : Nat,
      provMatch none (List.replicate n (AllocByte.init 0 none)) = some none
  | 0 => rfl
  | n + 1 => by
    unfold List.replicate provMatch
    exact provMatch_none_replicate_zero n

private theorem readPtrProv?_replicate_zero (n : Nat) :
    readPtrProv? (List.replicate (n + 1) (AllocByte.init 0 none)) = some none :=
  provMatch_none_replicate_zero n

private theorem take_replicate_zero {α : Type} (x : α) :
    ∀ (k n : Nat),
      (List.replicate (k + n) x).take k = List.replicate k x
  | 0, _ => rfl
  | k + 1, n => by
    rw [Nat.add_right_comm]
    unfold List.replicate List.take
    rw [take_replicate_zero x k n]

private theorem drop_replicate_zero {α : Type} (x : α) :
    ∀ (k n : Nat),
      (List.replicate (k + n) x).drop k = List.replicate n x
  | 0, n => by
    rw [Nat.zero_add]
    rfl
  | k + 1, n => by
    rw [Nat.add_right_comm]
    change List.drop (k + 1) (x :: List.replicate (k + n) x) =
      List.replicate n x
    exact drop_replicate_zero x k n

private theorem decodeFixedChunks_replicate_zero
    {f : List AllocByte → Except FaultKind (Option Val)} {sz : Nat} {v : Val}
    (hElem : f (List.replicate sz (AllocByte.init 0 none)) = .ok (some v)) :
    ∀ len : Nat,
      decodeFixedChunks sz f len
          (List.replicate (len * sz) (AllocByte.init 0 none)) =
        .ok (some (List.replicate len v))
  | 0 => by
    rw [Nat.zero_mul]
    rfl
  | len + 1 => by
    rw [Nat.succ_mul, Nat.add_comm (len * sz) sz]
    unfold decodeFixedChunks
    rw [take_replicate_zero _ sz (len * sz),
      drop_replicate_zero _ sz (len * sz),
      hElem, decodeFixedChunks_replicate_zero hElem len]
    rfl

private theorem isSupportedV2DataTy_int (w : IntWidth) (s : Bool) :
    isSupportedV2DataTy (.int w s) = true := by
  cases w <;> cases s <;> rfl

private theorem isSupportedV2LocalTy_of_int (w : IntWidth) (s : Bool) :
    isSupportedV2LocalTy (.int w s) = true := by
  cases w <;> cases s <;> rfl

private theorem isSupportedV2LocalTy_rawPtr_of_pointee (reqMut : Mutability)
    {pt : MirTy} (hSized : isUnsizedTy pt = false)
    (hPt : isSupportedV2PointeeTy pt = true) :
    isSupportedV2LocalTy (.rawPtr reqMut pt) = true := by
  cases pt with
  | slice _ => cases hSized
  | bool | int _ _ | nonZero _ _ | char | ordering | unit | enum _
  | array _ _ | struct_ _ _ | adtEnum _ _ | tuple _ | option _
  | vec _ | box _ | ref _ _ | rawPtr _ _ | rangeTo _ | rangeFrom _
  | range _ | recAdt _ _ | recSelf _ | never | str | unsupported =>
    exact hPt

private theorem isSupportedV2LocalTy_rawPtr_slice (reqMut : Mutability)
    {elem : MirTy} (hSized : isSizedNoRefV2Ty elem = true) :
    isSupportedV2LocalTy (.rawPtr reqMut (.slice elem)) = true :=
  hSized

private theorem isSupportedV2LocalTy_array_of_data {elem : MirTy}
    (len : Nat) (hData : isSupportedV2DataTy elem = true) :
    isSupportedV2LocalTy (.array elem len) = true := by
  unfold isSupportedV2LocalTy
  rw [hData]
  rfl

private theorem isUnsizedTy_false_of_data {ty : MirTy}
    (h : isSupportedV2DataTy ty = true) : isUnsizedTy ty = false := by
  cases ty with
  | slice _ | str => cases h
  | bool | int _ _ | nonZero _ _ | char | ordering | unit | enum _
  | array _ _ | struct_ _ _ | adtEnum _ _ | tuple _ | option _
  | vec _ | box _ | ref _ _ | rawPtr _ _ | rangeTo _ | rangeFrom _
  | range _ | recAdt _ _ | recSelf _ | never | unsupported => rfl

mutual
  private theorem tyHasHeapHandleV2_false_of_data :
      ∀ {ty : MirTy}, isSupportedV2DataTy ty = true →
        tyHasHeapHandleV2 ty = false
    | .bool, _ | .int _ _, _ | .nonZero _ _, _ | .char, _
    | .ordering, _ | .unit, _ | .never, _ | .enum _, _ => rfl
    | .array elem _, h => by
      unfold isSupportedV2DataTy at h
      unfold tyHasHeapHandleV2
      exact tyHasHeapHandleV2_false_of_data h
    | .struct_ _ fs, h => by
      unfold isSupportedV2DataTy at h
      unfold tyHasHeapHandleV2
      exact tyListHasHeapHandleV2_false_of_data fs h
    | .adtEnum _ vs, h => by
      unfold isSupportedV2DataTy at h
      unfold tyHasHeapHandleV2
      exact tyListHasHeapHandleV2_false_of_data vs h
    | .tuple fs, h => by
      have hFalse : isSupportedV2DataTy (.tuple fs) = false := by
        cases hB : isOverflowPairTy (.tuple fs) with
        | false =>
          unfold isSupportedV2DataTy isSupportedScalarOrUnitTy
          dsimp only
          rw [hB]
          rfl
        | true =>
          unfold isSupportedV2DataTy
          rw [hB]
          rfl
      rw [hFalse] at h
      cases h
    | .rangeTo _, h | .rangeFrom _, h | .range _, h
    | .rawPtr _ _, h | .ref _ _, h | .slice _, h | .str, h
    | .option _, h | .vec _, h | .box _, h
    | .recAdt _ _, h | .recSelf _, h | .unsupported, h => by
      unfold isSupportedV2DataTy isSupportedScalarOrUnitTy at h
      cases h

  private theorem tyListHasHeapHandleV2_false_of_data :
      ∀ fs : List MirTy, isSupportedV2DataTyList fs = true →
        tyListHasHeapHandleV2 fs = false
    | [], _ => rfl
    | f :: fs, h => by
      unfold isSupportedV2DataTyList at h
      have hf : isSupportedV2DataTy f = true := bool_and_left h
      have hfs : isSupportedV2DataTyList fs = true := bool_and_right h
      unfold tyListHasHeapHandleV2
      rw [tyHasHeapHandleV2_false_of_data hf,
        tyListHasHeapHandleV2_false_of_data fs hfs]
      rfl
end

/-! ## Pure `core::mem::zeroed` Specification & Algebraic Laws -/

/-- Pure under-approximation of `core::mem::zeroed::<T>()` over Profile v2
types (`specZeroed?_sound` proves
`specZeroed? ty = some v → execCoreCallOp m (.memZeroed ty) [] ty = .ok v`):
returns `some v` for `()`, `bool`, `char`, `uN`/`iN`, sized `*const/*mut T`,
slice `*const/*mut [T]`, `Option<bool>`, `Option<()>`, `Option<iN/uN>`, and
size-bounded `[T; N]` over supported data elements (`isSupportedV2DataTy`),
and `none` otherwise (references, `NonZero`, heap handles, overflow pairs, and
types outside this core fragment). -/
@[expose] noncomputable def specZeroed? : MirTy → Option Val
  | .unit => some .unit
  | .bool => some (.bool false)
  | .char => some (.char '\x00')
  | .int w s => some (.scalar ⟨w, s, BitVec.ofNat 128 0⟩)
  | .rawPtr _ (.slice elem) =>
    if isSizedNoRefV2Ty elem then
      some (.slicePtr ⟨none, 0, .isize⟩ 0)
    else
      none
  | .rawPtr _ pt =>
    if !isUnsizedTy pt && isSupportedV2PointeeTy pt then
      some (.ptr ⟨none, 0, .isize⟩)
    else
      none
  | .option .bool => some (.optionVal (some (.bool false)))
  | .option .unit => some (.optionVal none)
  | .option (.int _ _) => some (.optionVal none)
  | .array elem len =>
    if isSupportedV2DataTy elem then
      match layoutOfTyV2 elem, specZeroed? elem with
      | some elemLay, some z =>
        if Nat.blt (len * elemLay.size) isizeMaxBytes then
          some (.array (List.replicate len z))
        else
          none
      | _, _ => none
    else
      none
  | _ => none

theorem specZeroed?_unit : specZeroed? .unit = some .unit := rfl
theorem specZeroed?_bool : specZeroed? .bool = some (.bool false) := rfl
theorem specZeroed?_char : specZeroed? .char = some (.char '\x00') := rfl
theorem specZeroed?_int (w : IntWidth) (s : Bool) :
    specZeroed? (.int w s) =
      some (.scalar ⟨w, s, BitVec.ofNat 128 0⟩) := rfl

theorem specZeroed?_optionBool :
    specZeroed? (.option .bool) = some (.optionVal (some (.bool false))) := rfl

theorem specZeroed?_optionUnit :
    specZeroed? (.option .unit) = some (.optionVal none) := rfl

theorem specZeroed?_optionInt (w : IntWidth) (s : Bool) :
    specZeroed? (.option (.int w s)) = some (.optionVal none) := rfl

theorem specZeroed?_rawPtr_sized {reqMut : Mutability} {pt : MirTy}
    (hSized : isUnsizedTy pt = false)
    (hPt : isSupportedV2PointeeTy pt = true) :
    specZeroed? (.rawPtr reqMut pt) = some (.ptr ⟨none, 0, .isize⟩) := by
  cases pt with
  | slice _ => cases hSized
  | int _ _ | bool | char | ordering | unit | enum _ | nonZero _ _
  | rangeTo _ | rangeFrom _ | range _ | str | array _ _ | struct_ _ _
  | tuple _ | option _ | ref _ _ | rawPtr _ _ | vec _ | box _
  | adtEnum _ _ | recAdt _ _ | recSelf _ | never | unsupported =>
    unfold specZeroed?
    rw [hSized, hPt]
    rfl

theorem specZeroed?_rawPtr_slice {reqMut : Mutability} {elem : MirTy}
    (hSized : isSizedNoRefV2Ty elem = true) :
    specZeroed? (.rawPtr reqMut (.slice elem)) =
      some (.slicePtr ⟨none, 0, .isize⟩ 0) := by
  unfold specZeroed?
  rw [hSized]
  rfl

theorem specZeroed?_array {elem : MirTy} {elemLay : LayoutData} {z : Val}
    (len : Nat)
    (hData : isSupportedV2DataTy elem = true)
    (hLay : layoutOfTyV2 elem = some elemLay)
    (hBound : len * elemLay.size < isizeMaxBytes)
    (hElem : specZeroed? elem = some z) :
    specZeroed? (.array elem len) = some (.array (List.replicate len z)) := by
  unfold specZeroed?
  rw [ite_bool_true hData, hLay, hElem]
  dsimp only
  rw [ite_bool_true ((nat_blt_iff _ _).mpr hBound)]

theorem specZeroed?_none_of_ref (muta : Mutability) (pt : MirTy) :
    specZeroed? (.ref muta pt) = none := rfl

theorem specZeroed?_none_of_nonZero (w : IntWidth) (s : Bool) :
    specZeroed? (.nonZero w s) = none := rfl

theorem specZeroed?_none_of_never : specZeroed? .never = none := rfl

theorem specZeroed?_none_of_overflowPair (w : IntWidth) (s : Bool) :
    specZeroed? (.tuple [.int w s, .bool]) = none := rfl

theorem specZeroed?_none_of_vec (elem : MirTy) :
    specZeroed? (.vec elem) = none := rfl

theorem specZeroed?_none_of_box (pt : MirTy) :
    specZeroed? (.box pt) = none := rfl

theorem specZeroed?_none_of_slice (elem : MirTy) :
    specZeroed? (.slice elem) = none := rfl

theorem specZeroed?_none_of_str : specZeroed? .str = none := rfl

/-! ## Byte-Level Zero-Buffer Decoding Bridges -/

theorem decodeValV2_replicate_zero_int (w : IntWidth) (s : Bool) :
    decodeValV2 profileV2TargetEndian (.int w s)
        (List.replicate w.byteSize (AllocByte.init 0 none)) =
      .ok (some (.scalar ⟨w, s, BitVec.ofNat 128 0⟩)) := by
  have hLen :
      (List.replicate w.byteSize (AllocByte.init 0 none)).length = w.byteSize :=
    List.length_replicate
  have hInit := initBytes?_replicate_zero w.byteSize
  have hDec := (decodeVal_int_of_initBytes? profileV2TargetEndian w s hLen hInit).1
  rw [decodeUInt_replicate_zero] at hDec
  exact hDec

theorem decodeValV2_replicate_zero_unit :
    decodeValV2 profileV2TargetEndian .unit
        (List.replicate 0 (AllocByte.init 0 none)) =
      .ok (some .unit) := rfl

theorem decodeValV2_replicate_zero_bool :
    decodeValV2 profileV2TargetEndian .bool
        (List.replicate 1 (AllocByte.init 0 none)) =
      .ok (some (.bool false)) := by
  unfold decodeValV2 decodeVal
  rfl

theorem decodeValV2_replicate_zero_char :
    decodeValV2 profileV2TargetEndian .char
        (List.replicate 4 (AllocByte.init 0 none)) =
      .ok (some (.char '\x00')) := by
  unfold decodeValV2 decodeVal
  rfl

theorem decodeValV2_replicate_zero_optionBool :
    decodeValV2 profileV2TargetEndian (.option .bool)
        (List.replicate 1 (AllocByte.init 0 none)) =
      .ok (some (.optionVal (some (.bool false)))) := by
  unfold decodeValV2
  rfl

theorem decodeValV2_replicate_zero_optionUnit :
    decodeValV2 profileV2TargetEndian (.option .unit)
        (List.replicate 1 (AllocByte.init 0 none)) =
      .ok (some (.optionVal none)) := by
  unfold decodeValV2
  rfl

theorem decodeValV2_replicate_zero_rawPtr_sized {reqMut : Mutability}
    {pt : MirTy} (hSized : isUnsizedTy pt = false) :
    decodeValV2 profileV2TargetEndian (.rawPtr reqMut pt)
        (List.replicate 8 (AllocByte.init 0 none)) =
      .ok (some (.ptr ⟨none, 0, .isize⟩)) := by
  cases pt with
  | slice _ | str => cases hSized
  | int _ _ | bool | char | ordering | unit | enum _ | nonZero _ _
  | rangeTo _ | rangeFrom _ | range _ | array _ _ | struct_ _ _
  | tuple _ | option _ | ref _ _ | rawPtr _ _ | vec _ | box _
  | adtEnum _ _ | recAdt _ _ | recSelf _ | never | unsupported =>
    unfold decodeValV2 decodePtrLikeV2
    rw [hSized]
    dsimp only
    rw [ite_bool_false (by
        change (!Nat.beq (List.replicate 8 (AllocByte.init 0 none)).length 8) =
          false
        rfl),
      initBytes?_replicate_zero 8, readPtrProv?_replicate_zero 7]
    dsimp only
    rw [decodeUInt_replicate_zero]
    rfl

theorem decodeValV2_replicate_zero_rawPtr_slice (reqMut : Mutability)
    (elem : MirTy) :
    decodeValV2 profileV2TargetEndian (.rawPtr reqMut (.slice elem))
        (List.replicate 16 (AllocByte.init 0 none)) =
      .ok (some (.slicePtr ⟨none, 0, .isize⟩ 0)) := by
  unfold decodeValV2 decodePtrLikeV2
  dsimp only
  rw [ite_bool_true (show isUnsizedTy (.slice elem) = true from rfl)]
  rw [ite_bool_false (show
    (!Nat.beq (List.replicate 16 (AllocByte.init 0 none)).length 16) = false
    from rfl)]
  have hTake :
      (List.replicate 16 (AllocByte.init 0 none)).take 8 =
        List.replicate 8 (AllocByte.init 0 none) :=
    take_replicate_zero _ 8 8
  have hDrop :
      (List.replicate 16 (AllocByte.init 0 none)).drop 8 =
        List.replicate 8 (AllocByte.init 0 none) :=
    drop_replicate_zero _ 8 8
  rw [hTake, hDrop, initBytes?_replicate_zero 8, readPtrProv?_replicate_zero 7]
  dsimp only
  rw [decodeUInt_replicate_zero]
  rfl

theorem decodeValV2_replicate_zero_optionData {inner : MirTy}
    {lay : LayoutData}
    (hNoRef : isSizedNoRefV2Ty inner = true)
    (hOpt : isOptionPayloadSupportedV2 inner = true)
    (hNotBool : inner ≠ .bool) (hNotUnit : inner ≠ .unit)
    (hNotBox : ∀ pt, inner ≠ .box pt)
    (hNotVec : ∀ e, inner ≠ .vec e)
    (hLay : layoutOfTyV2 inner = some lay) :
    let tagBytes := Nat.pow 2 lay.alignLog2
    decodeValV2 profileV2TargetEndian (.option inner)
        (List.replicate (tagBytes + lay.size) (AllocByte.init 0 none)) =
      .ok (some (.optionVal none)) := by
  intro tagBytes
  cases inner with
  | bool => exact False.elim (hNotBool rfl)
  | unit => exact False.elim (hNotUnit rfl)
  | box pt => exact False.elim (hNotBox pt rfl)
  | vec e => exact False.elim (hNotVec e rfl)
  | int _ _ | char | ordering | enum _ | nonZero _ _ | rangeTo _ | rangeFrom _
  | range _ | array _ _ | struct_ _ _ | tuple _ | option _ | ref _ _
  | rawPtr _ _ | slice _ | str | adtEnum _ _ | recAdt _ _ | recSelf _
  | never | unsupported =>
    unfold decodeValV2
    rw [ite_bool_false (by rw [hNoRef, hOpt]; rfl), hLay]
    dsimp only
    have hLen :
        (!Nat.beq (List.replicate (tagBytes + lay.size)
          (AllocByte.init 0 none)).length (tagBytes + lay.size)) = false := by
      rw [List.length_replicate, nat_beq_refl]; rfl
    rw [ite_bool_false hLen, take_replicate_zero _ tagBytes lay.size,
      initBytes?_replicate_zero]
    dsimp only
    rw [decodeUInt_replicate_zero]
    rfl

theorem decodeValV2_replicate_zero_array {elem : MirTy} {elemLay : LayoutData}
    {z : Val} (len : Nat)
    (hLay : layoutOfTyV2 elem = some elemLay)
    (hDec : decodeValV2 profileV2TargetEndian elem
      (List.replicate elemLay.size (AllocByte.init 0 none)) = .ok (some z)) :
    decodeValV2 profileV2TargetEndian (.array elem len)
        (List.replicate (len * elemLay.size) (AllocByte.init 0 none)) =
      .ok (some (.array (List.replicate len z))) := by
  unfold decodeValV2
  rw [hLay]
  dsimp only
  have hLen :
      (!Nat.beq (List.replicate (len * elemLay.size)
        (AllocByte.init 0 none)).length (len * elemLay.size)) = false := by
    rw [List.length_replicate, nat_beq_refl]; rfl
  rw [ite_bool_false hLen]
  rw [decodeFixedChunks_replicate_zero hDec len]

theorem decodeValV2_replicate_zero_nonZero (w : IntWidth) (s : Bool) :
    decodeValV2 profileV2TargetEndian (.nonZero w s)
        (List.replicate w.byteSize (AllocByte.init 0 none)) =
      .error .undefined := by
  unfold decodeValV2
  have hLen :
      (!Nat.beq (List.replicate w.byteSize (AllocByte.init 0 none)).length
        w.byteSize) = false := by
    rw [List.length_replicate, nat_beq_refl]; rfl
  rw [ite_bool_false hLen]
  rw [initBytes?_replicate_zero w.byteSize]
  dsimp only
  rw [decodeUInt_replicate_zero]
  dsimp only [evalConstLitV2]
  have h0Lt : (0 : Nat) < uintMod w := uintMod_pos w
  rw [stdlib_truncateBits_ofNat_of_lt h0Lt, bv128_bne_self_eq_false]
  rfl

/-! ## Direct Trusted `CoreCallOp.memZeroed` Bridges -/

private theorem z_layoutOfTyV2_int (w : IntWidth) (s : Bool) :
    layoutOfTyV2 (.int w s) = some (intLayout w) := by
  cases w <;> rfl

theorem coreCall_memZeroed_int_ok (m : MemoryState) (w : IntWidth) (s : Bool) :
    execCoreCallOp m (.memZeroed (.int w s)) [] (.int w s) =
      .ok (.scalar ⟨w, s, BitVec.ofNat 128 0⟩) := by
  have hTyEq := mirTy_int_beq_refl w s
  have hSupp := isSupportedV2LocalTy_of_int w s
  have hLay : layoutOfTyV2 (.int w s) = some (intLayout w) :=
    z_layoutOfTyV2_int w s
  have hBound : (intLayout w).size < isizeMaxBytes := by
    cases w <;> exact (nat_blt_iff _ _).mp rfl
  have h0Lt : (0 : Nat) < uintMod w := uintMod_pos w
  have hChk0 : checkValV2 (.scalar ⟨w, s, BitVec.ofNat 128 0⟩)
      (.int w s) = true :=
    checkVal_int_iff.mpr
      ⟨BitVec.ofNat 128 0, rfl, stdlib_truncateBits_ofNat_of_lt h0Lt⟩
  unfold execCoreCallOp
  dsimp only
  have hCond : (!MirTy.beq (.int w s) (.int w s) || isUnsizedTy (.int w s) ||
      !isSupportedV2LocalTy (.int w s) || isOverflowPairTy (.int w s) ||
      tyHasHeapHandleV2 (.int w s)) = false := by
    rw [hTyEq, hSupp]; rfl
  rw [ite_bool_false hCond, hLay]
  dsimp only
  rw [ite_bool_false (by rw [(nat_blt_iff _ _).mpr hBound]; rfl)]
  rw [show (intLayout w).size = w.byteSize from by cases w <;> rfl,
    decodeValV2_replicate_zero_int w s]
  dsimp only
  rw [hChk0]
  rfl

theorem coreCall_memZeroed_unit_ok (m : MemoryState) :
    execCoreCallOp m (.memZeroed .unit) [] .unit = .ok .unit := rfl

theorem coreCall_memZeroed_bool_ok (m : MemoryState) :
    execCoreCallOp m (.memZeroed .bool) [] .bool = .ok (.bool false) := rfl

theorem coreCall_memZeroed_char_ok (m : MemoryState) :
    execCoreCallOp m (.memZeroed .char) [] .char = .ok (.char '\x00') := rfl

theorem coreCall_memZeroed_optionBool_ok (m : MemoryState) :
    execCoreCallOp m (.memZeroed (.option .bool)) [] (.option .bool) =
      .ok (.optionVal (some (.bool false))) := rfl

theorem coreCall_memZeroed_optionUnit_ok (m : MemoryState) :
    execCoreCallOp m (.memZeroed (.option .unit)) [] (.option .unit) =
      .ok (.optionVal none) := rfl

theorem coreCall_memZeroed_optionInt_ok (m : MemoryState) (w : IntWidth)
    (s : Bool) :
    execCoreCallOp m (.memZeroed (.option (.int w s))) []
        (.option (.int w s)) =
      .ok (.optionVal none) := by
  have hTyEq : MirTy.beq (.option (.int w s)) (.option (.int w s)) = true := by
    cases w <;> cases s <;> rfl
  have hSupp : isSupportedV2LocalTy (.option (.int w s)) = true := by
    cases w <;> cases s <;> rfl
  have hLay : layoutOfTyV2 (.option (.int w s)) =
      some ⟨Nat.pow 2 (intLayout w).alignLog2 + (intLayout w).size,
            (intLayout w).alignLog2⟩ := by
    cases w <;> rfl
  have hBound : Nat.pow 2 (intLayout w).alignLog2 + (intLayout w).size <
      isizeMaxBytes := by
    cases w <;> exact (nat_blt_iff _ _).mp rfl
  have hDec := decodeValV2_replicate_zero_optionData (inner := .int w s)
    rfl rfl (fun h => by cases h) (fun h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) (z_layoutOfTyV2_int w s)
  unfold execCoreCallOp
  dsimp only
  have hCond : (!MirTy.beq (.option (.int w s)) (.option (.int w s)) ||
      isUnsizedTy (.option (.int w s)) ||
      !isSupportedV2LocalTy (.option (.int w s)) ||
      isOverflowPairTy (.option (.int w s)) ||
      tyHasHeapHandleV2 (.option (.int w s))) = false := by
    rw [hTyEq, hSupp]; rfl
  rw [ite_bool_false hCond, hLay]
  dsimp only
  rw [ite_bool_false (by rw [(nat_blt_iff _ _).mpr hBound]; rfl)]
  rw [hDec]
  rfl

theorem coreCall_memZeroed_rawPtr_sized_ok (m : MemoryState)
    (reqMut : Mutability) {pt : MirTy}
    (hSized : isUnsizedTy pt = false)
    (hPt : isSupportedV2PointeeTy pt = true) :
    execCoreCallOp m (.memZeroed (.rawPtr reqMut pt)) [] (.rawPtr reqMut pt) =
      .ok (.ptr ⟨none, 0, .isize⟩) := by
  have hTyEq : MirTy.beq (.rawPtr reqMut pt) (.rawPtr reqMut pt) = true :=
    mirTy_beq_refl (.rawPtr reqMut pt)
  have hSupp := isSupportedV2LocalTy_rawPtr_of_pointee reqMut hSized hPt
  have hLay : layoutOfTyV2 (.rawPtr reqMut pt) = some ⟨8, 3⟩ := by
    unfold layoutOfTyV2 layoutOfTy layoutOfPtrOrRangeV2
    dsimp only
    rw [hSized]
    rfl
  have hChkPtr : checkValV2 (.ptr ⟨none, 0, .isize⟩) (.rawPtr reqMut pt) =
      true := by
    unfold checkValV2
    rw [hSized]
    rfl
  have hRefs : refsValidInMem m (.rawPtr reqMut pt) (.ptr ⟨none, 0, .isize⟩) =
      true := by
    cases pt <;> rfl
  unfold execCoreCallOp
  dsimp only
  have hCond : (!MirTy.beq (.rawPtr reqMut pt) (.rawPtr reqMut pt) ||
      isUnsizedTy (.rawPtr reqMut pt) ||
      !isSupportedV2LocalTy (.rawPtr reqMut pt) ||
      isOverflowPairTy (.rawPtr reqMut pt) ||
      tyHasHeapHandleV2 (.rawPtr reqMut pt)) = false := by
    rw [hTyEq, hSupp]; rfl
  rw [ite_bool_false hCond, hLay]
  dsimp only
  rw [ite_bool_false (show (!Nat.blt 8 isizeMaxBytes) = false from by decide),
    decodeValV2_replicate_zero_rawPtr_sized hSized]
  dsimp only
  rw [hChkPtr, hRefs]
  rfl

theorem coreCall_memZeroed_rawPtr_slice_ok (m : MemoryState)
    (reqMut : Mutability) {elem : MirTy}
    (hSized : isSizedNoRefV2Ty elem = true) :
    execCoreCallOp m (.memZeroed (.rawPtr reqMut (.slice elem))) []
        (.rawPtr reqMut (.slice elem)) =
      .ok (.slicePtr ⟨none, 0, .isize⟩ 0) := by
  have hTyEq := mirTy_beq_refl (.rawPtr reqMut (.slice elem))
  have hSupp := isSupportedV2LocalTy_rawPtr_slice reqMut hSized
  unfold execCoreCallOp
  dsimp only
  have hCond : (!MirTy.beq (.rawPtr reqMut (.slice elem))
        (.rawPtr reqMut (.slice elem)) ||
      isUnsizedTy (.rawPtr reqMut (.slice elem)) ||
      !isSupportedV2LocalTy (.rawPtr reqMut (.slice elem)) ||
      isOverflowPairTy (.rawPtr reqMut (.slice elem)) ||
      tyHasHeapHandleV2 (.rawPtr reqMut (.slice elem))) = false := by
    rw [hTyEq, hSupp]; rfl
  rw [ite_bool_false hCond]
  have hLay : layoutOfTyV2 (.rawPtr reqMut (.slice elem)) = some ⟨16, 3⟩ := rfl
  rw [hLay]
  dsimp only
  rw [ite_bool_false (show (!Nat.blt 16 isizeMaxBytes) = false from by decide),
    decodeValV2_replicate_zero_rawPtr_slice reqMut elem]
  rfl

private theorem z_checkValUniformV2_replicate {elem : MirTy} {z : Val}
    (hChk : checkValV2 z elem = true) :
    ∀ len : Nat, checkValUniformV2 (fun v => checkValV2 v elem)
      (List.replicate len z) = true
  | 0 => rfl
  | k + 1 => by
    unfold List.replicate checkValUniformV2
    rw [hChk, z_checkValUniformV2_replicate hChk k]
    rfl

private theorem z_refsValidInMemArray_replicate (m : MemoryState)
    {elem : MirTy} {z : Val} (hRefs : refsValidInMem m elem z = true) :
    ∀ len : Nat, refsValidInMemArray m elem (List.replicate len z) = true
  | 0 => rfl
  | k + 1 => by
    unfold List.replicate refsValidInMemArray
    rw [hRefs, z_refsValidInMemArray_replicate m hRefs k]
    rfl

private theorem z_refAccessSpansArray_replicate_int (w : IntWidth) (s : Bool) :
    ∀ len : Nat, refAccessSpansArray (.int w s)
      (List.replicate len (.scalar ⟨w, s, BitVec.ofNat 128 0⟩)) = []
  | 0 => rfl
  | k + 1 => by
    unfold List.replicate refAccessSpansArray
    rw [z_refAccessSpansArray_replicate_int w s k]
    rfl

private theorem z_refAllocIdsArray_replicate_int (w : IntWidth) (s : Bool) :
    ∀ len : Nat, refAllocIdsArray (.int w s)
      (List.replicate len (.scalar ⟨w, s, BitVec.ofNat 128 0⟩)) = []
  | 0 => rfl
  | k + 1 => by
    unfold List.replicate refAllocIdsArray
    rw [z_refAllocIdsArray_replicate_int w s k]
    rfl

private theorem z_ptrOrRefAllocIdsArray_replicate_int (w : IntWidth) (s : Bool) :
    ∀ len : Nat, ptrOrRefAllocIdsArray (.int w s)
      (List.replicate len (.scalar ⟨w, s, BitVec.ofNat 128 0⟩)) = []
  | 0 => rfl
  | k + 1 => by
    unfold List.replicate ptrOrRefAllocIdsArray
    rw [z_ptrOrRefAllocIdsArray_replicate_int w s k]
    rfl

private theorem z_layoutOfArrayV2_eq_of_data :
    ∀ {ty : MirTy}, isSupportedV2DataTy ty = true →
      layoutOfArrayV2 ty = layoutOfTyV2 ty
  | .unit, _ | .bool, _ | .char, _ | .int _ _, _
  | .nonZero _ _, _ | .ordering, _ | .never, _ | .enum _, _
  | .array _ _, _ | .struct_ _ _, _ | .adtEnum _ _, _ => by
    unfold layoutOfArrayV2 layoutOfTyV2 layoutOfTy
    rfl
  | .tuple fs, h => by
    unfold isSupportedV2DataTy isSupportedScalarOrUnitTy at h
    dsimp only at h
    cases hB : isOverflowPairTy (.tuple fs) <;> (rw [hB] at h; cases h)
  | .rangeTo _, h | .rangeFrom _, h | .range _, h | .rawPtr _ _, h
  | .ref _ _, h | .slice _, h | .str, h | .option _, h
  | .vec _, h | .box _, h | .recAdt _ _, h | .recSelf _, h
  | .unsupported, h => by
    unfold isSupportedV2DataTy isSupportedScalarOrUnitTy at h
    cases h

theorem coreCall_memZeroed_array_ok (m : MemoryState) {elem : MirTy}
    {elemLay : LayoutData} {z : Val} (len : Nat)
    (_hSized : isUnsizedTy elem = false)
    (hData : isSupportedV2DataTy elem = true)
    (hNoHeap : tyHasHeapHandleV2 elem = false)
    (hElemLay : layoutOfTyV2 elem = some elemLay)
    (hBound : len * elemLay.size < isizeMaxBytes)
    (hDec : decodeValV2 profileV2TargetEndian elem
      (List.replicate elemLay.size (AllocByte.init 0 none)) = .ok (some z))
    (hChkZ : checkValV2 z elem = true)
    (hRefsZ : refsValidInMem m elem z = true) :
    execCoreCallOp m (.memZeroed (.array elem len)) [] (.array elem len) =
      .ok (.array (List.replicate len z)) := by
  have hTyEq := mirTy_beq_refl (.array elem len)
  have hSupp := isSupportedV2LocalTy_array_of_data len hData
  have hArrLay : layoutOfTyV2 (.array elem len) =
      some ⟨len * elemLay.size, elemLay.alignLog2⟩ := by
    unfold layoutOfTyV2 layoutOfTy
    dsimp only
    rw [z_layoutOfArrayV2_eq_of_data hData, hElemLay]
  have hCheckArr : checkValV2 (.array (List.replicate len z))
      (.array elem len) = true := by
    unfold checkValV2
    rw [List.length_replicate, nat_beq_refl, z_checkValUniformV2_replicate hChkZ len]
    rfl
  have hRefsArr : refsValidInMem m (.array elem len)
      (.array (List.replicate len z)) = true := by
    unfold refsValidInMem
    rw [hNoHeap]
    exact z_refsValidInMemArray_replicate m hRefsZ len
  unfold execCoreCallOp
  dsimp only
  have hCond : (!MirTy.beq (.array elem len) (.array elem len) ||
      isUnsizedTy (.array elem len) ||
      !isSupportedV2LocalTy (.array elem len) ||
      isOverflowPairTy (.array elem len) ||
      tyHasHeapHandleV2 (.array elem len)) = false := by
    unfold tyHasHeapHandleV2
    rw [hTyEq, hSupp, hNoHeap]
    rfl
  rw [ite_bool_false hCond, hArrLay]
  dsimp only
  rw [ite_bool_false (by rw [(nat_blt_iff _ _).mpr hBound]; rfl)]
  rw [decodeValV2_replicate_zero_array len hElemLay hDec]
  dsimp only
  rw [hCheckArr, hRefsArr]
  rfl

private theorem specZeroed?_data_props (m : MemoryState) :
    ∀ {ty : MirTy} {lay : LayoutData} {z : Val},
      isSupportedV2DataTy ty = true →
      layoutOfTyV2 ty = some lay →
      specZeroed? ty = some z →
      decodeValV2 profileV2TargetEndian ty
          (List.replicate lay.size (AllocByte.init 0 none)) = .ok (some z) ∧
        checkValV2 z ty = true ∧
        refsValidInMem m ty z = true
  | .unit, lay, z, _, hLay, hSpec => by
    cases hLay; cases hSpec
    exact ⟨decodeValV2_replicate_zero_unit, rfl, rfl⟩
  | .bool, lay, z, _, hLay, hSpec => by
    cases hLay; cases hSpec
    exact ⟨decodeValV2_replicate_zero_bool, rfl, rfl⟩
  | .char, lay, z, _, hLay, hSpec => by
    cases hLay; cases hSpec
    exact ⟨decodeValV2_replicate_zero_char, rfl, rfl⟩
  | .int w s, lay, z, _, hLay, hSpec => by
    rw [z_layoutOfTyV2_int w s] at hLay
    cases hLay; cases hSpec
    have h0Lt : (0 : Nat) < uintMod w := uintMod_pos w
    have hChk0 : checkValV2 (.scalar ⟨w, s, BitVec.ofNat 128 0⟩)
        (.int w s) = true :=
      checkVal_int_iff.mpr
        ⟨BitVec.ofNat 128 0, rfl, stdlib_truncateBits_ofNat_of_lt h0Lt⟩
    have hDecInt := decodeValV2_replicate_zero_int w s
    rw [show w.byteSize = (intLayout w).size from by cases w <;> rfl] at hDecInt
    exact ⟨hDecInt, hChk0, rfl⟩
  | .array elem len, lay, z, hData, hLay, hSpec => by
    unfold isSupportedV2DataTy at hData
    have hSized := isUnsizedTy_false_of_data hData
    unfold specZeroed? at hSpec
    rw [ite_bool_true hData] at hSpec
    cases hELay : layoutOfTyV2 elem with
    | none => rw [hELay] at hSpec; cases hSpec
    | some elemLay =>
      rw [hELay] at hSpec
      cases hESpec : specZeroed? elem with
      | none => rw [hESpec] at hSpec; cases hSpec
      | some ze =>
        rw [hESpec] at hSpec
        dsimp only at hSpec
        cases hBd : Nat.blt (len * elemLay.size) isizeMaxBytes with
        | false => rw [ite_bool_false hBd] at hSpec; cases hSpec
        | true =>
          rw [ite_bool_true hBd] at hSpec
          injection hSpec with hZ
          subst hZ
          have hArrLay : layoutOfTyV2 (.array elem len) =
              some ⟨len * elemLay.size, elemLay.alignLog2⟩ := by
            unfold layoutOfTyV2 layoutOfTy
            dsimp only
            rw [z_layoutOfArrayV2_eq_of_data hData, hELay]
          rw [hArrLay] at hLay
          cases hLay
          let ⟨hDecE, hChkE, hRefsE⟩ :=
            specZeroed?_data_props m hData hELay hESpec
          refine ⟨decodeValV2_replicate_zero_array len hELay hDecE, ?_, ?_⟩
          · have hUnif : checkValUniformV2 (fun v => checkValV2 v elem)
                (List.replicate len ze) = true :=
              z_checkValUniformV2_replicate hChkE len
            unfold checkValV2
            rw [List.length_replicate, nat_beq_refl, hUnif]
            rfl
          · have hNoH := tyHasHeapHandleV2_false_of_data hData
            have hArr : refsValidInMemArray m elem (List.replicate len ze) =
                true :=
              z_refsValidInMemArray_replicate m hRefsE len
            unfold refsValidInMem
            rw [hNoH]
            exact hArr
  | .nonZero _ _, _, _, _, _, hSpec | .ordering, _, _, _, _, hSpec
  | .never, _, _, _, _, hSpec | .enum _, _, _, _, _, hSpec
  | .struct_ _ _, _, _, _, _, hSpec | .adtEnum _ _, _, _, _, _, hSpec => by
    cases hSpec
  | .tuple fs, _, _, hData, _, _ => by
    unfold isSupportedV2DataTy isSupportedScalarOrUnitTy at hData
    dsimp only at hData
    cases hB : isOverflowPairTy (.tuple fs) <;> (rw [hB] at hData; cases hData)
  | .rangeTo _, _, _, hData, _, _ | .rangeFrom _, _, _, hData, _, _
  | .range _, _, _, hData, _, _ | .rawPtr _ _, _, _, hData, _, _
  | .ref _ _, _, _, hData, _, _ | .slice _, _, _, hData, _, _
  | .str, _, _, hData, _, _ | .option _, _, _, hData, _, _
  | .vec _, _, _, hData, _, _ | .box _, _, _, hData, _, _
  | .recAdt _ _, _, _, hData, _, _ | .recSelf _, _, _, hData, _, _
  | .unsupported, _, _, hData, _, _ => by
    unfold isSupportedV2DataTy isSupportedScalarOrUnitTy at hData
    cases hData

/-- Soundness bridge: whenever `specZeroed? ty = some v`,
`Trusted.execCoreCallOp` succeeds on `.memZeroed ty` and produces `.ok v` for
every memory state `m`. -/
theorem specZeroed?_sound (m : MemoryState) :
    ∀ {ty : MirTy} {v : Val},
      specZeroed? ty = some v →
      execCoreCallOp m (.memZeroed ty) [] ty = .ok v
  | .unit, _, h => by cases h; exact coreCall_memZeroed_unit_ok m
  | .bool, _, h => by cases h; exact coreCall_memZeroed_bool_ok m
  | .char, _, h => by cases h; exact coreCall_memZeroed_char_ok m
  | .int w s, _, h => by cases h; exact coreCall_memZeroed_int_ok m w s
  | .rawPtr reqMut (.slice elem), _, h => by
    unfold specZeroed? at h
    cases hS : isSizedNoRefV2Ty elem with
    | false => rw [hS] at h; cases h
    | true =>
      rw [hS] at h
      cases h
      exact coreCall_memZeroed_rawPtr_slice_ok m reqMut hS
  | .rawPtr reqMut pt, _, h => by
    cases pt with
    | slice elem =>
      unfold specZeroed? at h
      cases hS : isSizedNoRefV2Ty elem with
      | false => rw [hS] at h; cases h
      | true =>
        rw [hS] at h
        cases h
        exact coreCall_memZeroed_rawPtr_slice_ok m reqMut hS
    | int _ _ | bool | char | ordering | unit | enum _ | nonZero _ _
    | rangeTo _ | rangeFrom _ | range _ | str | array _ _ | struct_ _ _
    | tuple _ | option _ | ref _ _ | rawPtr _ _ | vec _ | box _
    | adtEnum _ _ | recAdt _ _ | recSelf _ | never | unsupported =>
      unfold specZeroed? at h
      cases hUns : isUnsizedTy _ with
      | true => rw [hUns] at h; cases h
      | false =>
        cases hPt : isSupportedV2PointeeTy _ with
        | false => rw [hUns, hPt] at h; cases h
        | true =>
          rw [hUns, hPt] at h
          cases h
          exact coreCall_memZeroed_rawPtr_sized_ok m reqMut hUns hPt
  | .option .bool, _, h => by cases h; exact coreCall_memZeroed_optionBool_ok m
  | .option .unit, _, h => by cases h; exact coreCall_memZeroed_optionUnit_ok m
  | .option (.int w s), _, h => by
    cases h; exact coreCall_memZeroed_optionInt_ok m w s
  | .option .never, _, h | .option .char, _, h | .option .ordering, _, h
  | .option (.enum _), _, h | .option (.tuple _), _, h
  | .option (.ref _ _), _, h | .option (.rawPtr _ _), _, h
  | .option (.slice _), _, h | .option .str, _, h
  | .option (.array _ _), _, h | .option (.vec _), _, h
  | .option (.box _), _, h | .option (.rangeTo _), _, h
  | .option (.rangeFrom _), _, h | .option (.range _), _, h
  | .option (.option _), _, h | .option (.struct_ _ _), _, h
  | .option (.recAdt _ _), _, h | .option (.recSelf _), _, h
  | .option (.adtEnum _ _), _, h | .option (.nonZero _ _), _, h
  | .option .unsupported, _, h => by cases h
  | .array elem len, _, h => by
    unfold specZeroed? at h
    cases hData : isSupportedV2DataTy elem with
    | false => rw [ite_bool_false hData] at h; cases h
    | true =>
      rw [ite_bool_true hData] at h
      cases hLay : layoutOfTyV2 elem with
      | none => rw [hLay] at h; cases h
      | some elemLay =>
        rw [hLay] at h
        cases hSpec : specZeroed? elem with
        | none => rw [hSpec] at h; cases h
        | some ze =>
          rw [hSpec] at h
          dsimp only at h
          cases hBd : Nat.blt (len * elemLay.size) isizeMaxBytes with
          | false => rw [ite_bool_false hBd] at h; cases h
          | true =>
            rw [ite_bool_true hBd] at h
            injection h with hEq
            subst hEq
            have hSized := isUnsizedTy_false_of_data hData
            have hNoHeap := tyHasHeapHandleV2_false_of_data hData
            have hBound := (nat_blt_iff _ _).mp hBd
            let ⟨hDec, hChk, hRefs⟩ := specZeroed?_data_props m hData hLay hSpec
            exact coreCall_memZeroed_array_ok m len hSized hData hNoHeap hLay
              hBound hDec hChk hRefs
  | .never, _, h | .ordering, _, h | .enum _, _, h | .nonZero _ _, _, h
  | .rangeTo _, _, h | .rangeFrom _, _, h | .range _, _, h
  | .str, _, h | .slice _, _, h | .struct_ _ _, _, h | .tuple _, _, h
  | .ref _ _, _, h | .vec _, _, h | .box _, _, h | .adtEnum _ _, _, h
  | .recAdt _ _, _, h | .recSelf _, _, h | .unsupported, _, h => by cases h

theorem coreCall_memZeroed_ref_err (m : MemoryState) (muta : Mutability)
    {pt : MirTy} (hSized : isUnsizedTy pt = false) :
    execCoreCallOp m (.memZeroed (.ref muta pt)) [] (.ref muta pt) =
      .error .unsupported := by
  have hTyEq := mirTy_beq_refl (.ref muta pt)
  have hLay : layoutOfTyV2 (.ref muta pt) = some ⟨8, 3⟩ := by
    unfold layoutOfTyV2 layoutOfTy layoutOfPtrOrRangeV2
    dsimp only
    rw [hSized]
    rfl
  unfold execCoreCallOp
  dsimp only
  cases hSupp : isSupportedV2LocalTy (.ref muta pt) with
  | false =>
    rw [ite_bool_true (by rw [hTyEq]; rfl)]
  | true =>
    have hCond : (!MirTy.beq (.ref muta pt) (.ref muta pt) ||
        isUnsizedTy (.ref muta pt) || !true ||
        isOverflowPairTy (.ref muta pt) ||
        tyHasHeapHandleV2 (.ref muta pt)) = false := by
      rw [hTyEq]; rfl
    change (if (!MirTy.beq (.ref muta pt) (.ref muta pt) ||
        isUnsizedTy (.ref muta pt) || !true ||
        isOverflowPairTy (.ref muta pt) ||
        tyHasHeapHandleV2 (.ref muta pt)) = true then
      Except.error FaultKind.unsupported else _) = _
    rw [ite_bool_false hCond, hLay]
    dsimp only
    rw [ite_bool_false (show (!Nat.blt 8 isizeMaxBytes) = false from by decide)]
    have hDec : decodeValV2 profileV2TargetEndian (.ref muta pt)
        (List.replicate 8 (AllocByte.init 0 none)) =
        .ok (some (.ptr ⟨none, 0, .isize⟩)) := by
      cases muta <;> cases pt with
      | slice _ | str => cases hSized
      | int _ _ | bool | char | ordering | unit | enum _ | nonZero _ _
      | rangeTo _ | rangeFrom _ | range _ | array _ _ | struct_ _ _
      | tuple _ | option _ | ref _ _ | rawPtr _ _ | vec _ | box _
      | adtEnum _ _ | recAdt _ _ | recSelf _ | never | unsupported =>
        unfold decodeValV2 decodePtrLikeV2
        rw [hSized]
        dsimp only
        rw [show Nat.beq (List.replicate 8 (AllocByte.init 0 none)).length 8 =
          true from rfl]
        rw [initBytes?_replicate_zero 8, readPtrProv?_replicate_zero 7]
        dsimp only
        rw [decodeUInt_replicate_zero]
        rfl
    rw [hDec]
    dsimp only
    have hRefFail : refsValidInMem m (.ref muta pt)
        (.ptr ⟨none, 0, .isize⟩) = false := by
      have hErr : ∃ k, refValidInMem m muta pt (.ptr ⟨none, 0, .isize⟩) = .error k := by
        cases pt with
        | slice _ | str => cases hSized
        | ref innerMut innerPt =>
          cases muta with
          | shared =>
            cases innerMut <;> cases innerPt with
            | int _ _ | str => exact ⟨_, rfl⟩
            | slice elem =>
              unfold refValidInMem
              dsimp only
              cases hNP : (!isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem) with
              | true => exact ⟨_, by rw [ite_bool_true (by rfl)]⟩
              | false => exact ⟨_, by rw [ite_bool_false (by rfl)]⟩
            | bool | char | ordering | unit | enum _ | nonZero _ _
            | rangeTo _ | rangeFrom _ | range _ | array _ _ | struct_ _ _
            | tuple _ | option _ | ref _ _ | rawPtr _ _ | vec _ | box _
            | adtEnum _ _ | recAdt _ _ | recSelf _ | never | unsupported =>
              unfold refValidInMem
              dsimp only
              cases hNI : (!isNestedRefInnerPointeeV2 _) with
              | true => exact ⟨_, by rw [ite_bool_true (by rfl)]⟩
              | false => exact ⟨_, by rw [ite_bool_false (by rfl)]⟩
          | _ =>
            cases innerMut <;> cases innerPt <;> exact ⟨_, rfl⟩
        | int _ _ | bool | char | ordering | unit | enum _ | nonZero _ _
        | rangeTo _ | rangeFrom _ | range _ | array _ _ | struct_ _ _
        | tuple _ | option _ | rawPtr _ _ | vec _ | box _
        | adtEnum _ _ | recAdt _ _ | recSelf _ | never | unsupported =>
          unfold refValidInMem
          dsimp only
          cases hNP : (!isSupportedV2PointeeTy _ && !isOwnedDataTyV2 _) with
          | true => exact ⟨_, by rw [ite_bool_true (by rfl)]⟩
          | false =>
            rw [ite_bool_false (by rfl)]
            cases hL : layoutOfTyV2 _ with
            | none => exact ⟨_, rfl⟩
            | some lay => exact ⟨_, by dsimp only; rw [ite_bool_true (by rfl)]⟩
      let ⟨k, hK⟩ := hErr
      unfold refsValidInMem
      rw [hK]
    rw [hRefFail]
    rw [ite_bool_true (by change (_ || true) = true; exact Bool.or_true _)]

theorem coreCall_memZeroed_nonZero_err (m : MemoryState) (w : IntWidth)
    (s : Bool) :
    execCoreCallOp m (.memZeroed (.nonZero w s)) [] (.nonZero w s) =
      .error .unsupported := by
  have hTyEq : MirTy.beq (.nonZero w s) (.nonZero w s) = true :=
    mirTy_beq_refl (.nonZero w s)
  have hSupp : isSupportedV2LocalTy (.nonZero w s) = true := by
    cases w <;> cases s <;> rfl
  have hLay : layoutOfTyV2 (.nonZero w s) = some (intLayout w) := by
    unfold layoutOfTyV2; rfl
  have hBound : (intLayout w).size < isizeMaxBytes := by
    cases w <;> exact (nat_blt_iff _ _).mp rfl
  unfold execCoreCallOp
  dsimp only
  have hCond : (!MirTy.beq (.nonZero w s) (.nonZero w s) ||
      isUnsizedTy (.nonZero w s) || !isSupportedV2LocalTy (.nonZero w s) ||
      isOverflowPairTy (.nonZero w s) ||
      tyHasHeapHandleV2 (.nonZero w s)) = false := by
    rw [hTyEq, hSupp]; rfl
  change (if (!MirTy.beq (.nonZero w s) (.nonZero w s) ||
      isUnsizedTy (.nonZero w s) || !isSupportedV2LocalTy (.nonZero w s) ||
      isOverflowPairTy (.nonZero w s) ||
      tyHasHeapHandleV2 (.nonZero w s)) = true then
    Except.error FaultKind.unsupported else _) = _
  rw [ite_bool_false hCond, hLay]
  dsimp only
  rw [ite_bool_false (by rw [(nat_blt_iff _ _).mpr hBound]; rfl)]
  rw [show (intLayout w).size = w.byteSize from by cases w <;> rfl,
    decodeValV2_replicate_zero_nonZero w s]

theorem coreCall_memZeroed_overflowPair_err (m : MemoryState) (w : IntWidth)
    (s : Bool) :
    execCoreCallOp m (.memZeroed (.tuple [.int w s, .bool])) []
        (.tuple [.int w s, .bool]) =
      .error .unsupported := by
  have hTyEq := mirTy_beq_refl (.tuple [.int w s, .bool])
  have hOvf : isOverflowPairTy (.tuple [.int w s, .bool]) = true := by
    cases w <;> cases s <;> rfl
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_true (by rw [hTyEq, hOvf]; rfl)]

theorem coreCall_memZeroed_vec_err (m : MemoryState) (elem : MirTy) :
    execCoreCallOp m (.memZeroed (.vec elem)) [] (.vec elem) =
      .error .unsupported := by
  unfold execCoreCallOp tyHasHeapHandleV2
  dsimp only
  rw [ite_bool_true (by rw [mirTy_beq_refl (.vec elem)]; exact Bool.or_true _)]

theorem coreCall_memZeroed_box_err (m : MemoryState) (pt : MirTy) :
    execCoreCallOp m (.memZeroed (.box pt)) [] (.box pt) =
      .error .unsupported := by
  unfold execCoreCallOp tyHasHeapHandleV2
  dsimp only
  rw [ite_bool_true (by rw [mirTy_beq_refl (.box pt)]; exact Bool.or_true _)]

theorem coreCall_memZeroed_never_err (m : MemoryState) :
    execCoreCallOp m (.memZeroed .never) [] .never = .error .unsupported :=
  rfl

/-! ## Synthetic Profile v2 MIR Body & Operational Proofs -/

/-- Synthetic Profile v2 `Body` invoking `CoreCallOp.memZeroed ty` and
returning the zero-initialized value. Locals: `_0 : ty`. -/
@[expose] noncomputable def memZeroedBody (ty : MirTy) : Body :=
  { identity := "anneal::stdlib_model::zeroed::mem_zeroed"
    argumentCount := 0
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [ty]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.memZeroed ty) [] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

theorem memZeroedBody_admitted_int (w : IntWidth) (s : Bool) :
    BodyStaticAdmittedV2 (stdlibProg (memZeroedBody (.int w s)))
      (memZeroedBody (.int w s)) = true := by
  cases w <;> cases s <;> rfl

theorem memZeroedBody_admitted_bool :
    BodyStaticAdmittedV2 (stdlibProg (memZeroedBody .bool))
      (memZeroedBody .bool) = true := rfl

theorem memZeroedBody_admitted_unit :
    BodyStaticAdmittedV2 (stdlibProg (memZeroedBody .unit))
      (memZeroedBody .unit) = true := rfl

theorem memZeroedBody_admitted_char :
    BodyStaticAdmittedV2 (stdlibProg (memZeroedBody .char))
      (memZeroedBody .char) = true := rfl

theorem memZeroedBody_admitted_optionUnit :
    BodyStaticAdmittedV2 (stdlibProg (memZeroedBody (.option .unit)))
      (memZeroedBody (.option .unit)) = true := rfl

theorem memZeroedBody_admitted_optionBool :
    BodyStaticAdmittedV2 (stdlibProg (memZeroedBody (.option .bool)))
      (memZeroedBody (.option .bool)) = true := rfl

theorem memZeroedBody_admitted_byteArray4 :
    BodyStaticAdmittedV2
      (stdlibProg (memZeroedBody (.array (.int .i8 false) 4)))
      (memZeroedBody (.array (.int .i8 false) 4)) = true := rfl

private theorem z_liveUninitSlot_is_imm (ty : MirTy) :
    ∃ opt, liveUninitSlot ty = .immediate opt := by
  cases ty with
  | unit => exact ⟨some .unit, rfl⟩
  | enum ety =>
    unfold liveUninitSlot
    dsimp only
    cases hZ : isZstEnumTy ety with
    | true => rw [ite_bool_true rfl]; exact ⟨some (.enumVal ety 0), rfl⟩
    | false => rw [ite_bool_false rfl]; exact ⟨none, rfl⟩
  | bool | char | ordering | int _ _ | nonZero _ _ | never
  | rangeTo _ | rangeFrom _ | range _ | slice _ | str
  | array _ _ | struct_ _ _ | tuple _ | option _ | ref _ _
  | rawPtr _ _ | vec _ | box _ | adtEnum _ _ | recAdt _ _
  | recSelf _ | unsupported => exact ⟨none, rfl⟩

private theorem memZeroed_exec_core {cm : CallerMemory} {ty : MirTy} {v : Val}
    (hCM : validCallerMemory cm = true)
    (hSupp : isSupportedV2LocalTy ty = true)
    (hCall : execCoreCallOp (entryMemoryWithCaller cm) (.memZeroed ty) [] ty =
      .ok v)
    (hChk : checkValV2 v ty = true)
    (hStay : refsStayInCallerMem cm ty v = true)
    (hRefs : refsValidInMem (entryMemoryWithCaller cm) ty v = true)
    (hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) ty v) = true)
    (hNoRodata : hasEscapingRodataPtr cm (entryMemoryWithCaller cm) ty v =
      false) :
    PureStdlibResultV2 (memZeroedBody ty) { args := [], callerMem := cm } v := by
  have hLocs : (memZeroedBody ty).locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy ty && true = true
    rw [hSupp]; rfl
  have hInit : initStateV2 (stdlibProg (memZeroedBody ty))
      { args := [], callerMem := cm } =
      .ok (stdlibState cm 0 0 [liveUninitSlot ty]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hMemCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.memZeroed ty) [] ty = .ok v (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
      execCoreContractOpOutcome CoreCallOutcome.ofExcept
    dsimp only
    rw [hCall]
  have hWr : writePlaceV2 (memZeroedBody ty).locals [liveUninitSlot ty]
      (entryMemoryWithCaller cm) ⟨0, []⟩ ty v =
      .ok ([.immediate (some v)], entryMemoryWithCaller cm) := by
    let ⟨opt, hSlot⟩ := z_liveUninitSlot_is_imm ty
    rw [hSlot]
    unfold writePlaceV2 resolvePlaceDestV2 writePlaceDestV2
    dsimp only [Trusted.MirSemantics.getElem?]
    rw [ite_bool_false (by rw [hChk]; rfl)]
    rfl
  apply runsV2_step (s' := stdlibState cm 1 0 [.immediate (some v)])
  · exact evalStepV2_coreCall_ok (p := stdlibProg (memZeroedBody ty))
      (body := memZeroedBody ty) (callers := []) rfl rfl rfl rfl rfl rfl
      rfl rfl hMemCall hWr rfl
  apply runsV2_done (out := .returned ⟨v, cm⟩)
  · have hRet := evalStepV2_return_ok_of_noRodata
      (p := stdlibProg (memZeroedBody ty)) (body := memZeroedBody ty)
      (defId := 0) (b := 1) (i := 0) (l := [.immediate (some v)])
      (m := entryMemoryWithCaller cm)
      rfl rfl rfl rfl rfl rfl rfl rfl hNoRodata hStay hRefs hDisj
    rw [extractReturnMemoryV2_entryMemory,
      extractCallerMemory_entry cm hCM] at hRet
    exact hRet
  · rfl

/-- Executing `memZeroedBody (.int w s)` returns `0` for any width and
signedness. -/
theorem memZeroed_int_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (memZeroedBody (.int w s)) { args := [], callerMem := cm }
      (.scalar ⟨w, s, BitVec.ofNat 128 0⟩) := by
  have h0Lt : (0 : Nat) < uintMod w := uintMod_pos w
  have hChk : checkValV2 (.scalar ⟨w, s, BitVec.ofNat 128 0⟩)
      (.int w s) = true :=
    checkVal_int_iff.mpr
      ⟨BitVec.ofNat 128 0, rfl, stdlib_truncateBits_ofNat_of_lt h0Lt⟩
  exact memZeroed_exec_core hCM (isSupportedV2LocalTy_of_int w s)
    (coreCall_memZeroed_int_ok _ w s) hChk rfl rfl rfl rfl

theorem memZeroed_unit_exec (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (memZeroedBody .unit) { args := [], callerMem := cm }
      .unit :=
  memZeroed_exec_core hCM rfl (coreCall_memZeroed_unit_ok _) rfl rfl rfl rfl rfl

theorem memZeroed_bool_exec (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (memZeroedBody .bool) { args := [], callerMem := cm }
      (.bool false) :=
  memZeroed_exec_core hCM rfl (coreCall_memZeroed_bool_ok _) rfl rfl rfl rfl rfl

theorem memZeroed_char_exec (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (memZeroedBody .char) { args := [], callerMem := cm }
      (.char '\x00') :=
  memZeroed_exec_core hCM rfl (coreCall_memZeroed_char_ok _) rfl rfl rfl rfl rfl

theorem memZeroed_optionBool_exec (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (memZeroedBody (.option .bool))
      { args := [], callerMem := cm } (.optionVal (some (.bool false))) :=
  memZeroed_exec_core hCM rfl (coreCall_memZeroed_optionBool_ok _) rfl rfl rfl
    rfl rfl

theorem memZeroed_optionUnit_exec (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (memZeroedBody (.option .unit))
      { args := [], callerMem := cm } (.optionVal none) :=
  memZeroed_exec_core hCM rfl (coreCall_memZeroed_optionUnit_ok _) rfl rfl rfl
    rfl rfl

theorem memZeroed_optionInt_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (memZeroedBody (.option (.int w s)))
      { args := [], callerMem := cm } (.optionVal none) := by
  have hSupp : isSupportedV2LocalTy (.option (.int w s)) = true := by
    cases w <;> cases s <;> rfl
  exact memZeroed_exec_core hCM hSupp (coreCall_memZeroed_optionInt_ok _ w s)
    rfl rfl rfl rfl rfl

/-- Executing `memZeroedBody (.rawPtr reqMut pt)` for any sized pointee `pt`
returns a null provenance-free pointer `⟨none, 0, .isize⟩` with unchanged `cm`.
-/
theorem memZeroed_rawPtr_sized_exec (cm : CallerMemory) (reqMut : Mutability)
    {pt : MirTy}
    (hCM : validCallerMemory cm = true)
    (hSized : isUnsizedTy pt = false)
    (hPt : isSupportedV2PointeeTy pt = true) :
    PureStdlibResultV2 (memZeroedBody (.rawPtr reqMut pt))
      { args := [], callerMem := cm } (.ptr ⟨none, 0, .isize⟩) := by
  have hSupp := isSupportedV2LocalTy_rawPtr_of_pointee reqMut hSized hPt
  have hChk : checkValV2 (.ptr ⟨none, 0, .isize⟩) (.rawPtr reqMut pt) = true := by
    unfold checkValV2; rw [hSized]; rfl
  have hStay : refsStayInCallerMem cm (.rawPtr reqMut pt)
      (.ptr ⟨none, 0, .isize⟩) = true := by cases pt <;> rfl
  have hRefs : refsValidInMem (entryMemoryWithCaller cm) (.rawPtr reqMut pt)
      (.ptr ⟨none, 0, .isize⟩) = true := by cases pt <;> rfl
  have hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) (.rawPtr reqMut pt)
        (.ptr ⟨none, 0, .isize⟩)) = true := by
    cases pt <;> rfl
  have hNoRodata : hasEscapingRodataPtr cm (entryMemoryWithCaller cm)
      (.rawPtr reqMut pt) (.ptr ⟨none, 0, .isize⟩) = false := by
    unfold hasEscapingRodataPtr
    have hIds : ptrOrRefAllocIds (.rawPtr reqMut pt)
        (.ptr ⟨none, 0, .isize⟩) = [] := by
      cases pt <;> rfl
    rw [hIds]
    rfl
  exact memZeroed_exec_core hCM hSupp
    (coreCall_memZeroed_rawPtr_sized_ok _ reqMut hSized hPt) hChk hStay hRefs
    hDisj hNoRodata

/-- Executing `memZeroedBody (.rawPtr reqMut (.slice elem))` returns a
zero-length null wide pointer `.slicePtr ⟨none, 0, .isize⟩ 0`. -/
theorem memZeroed_rawPtr_slice_exec (cm : CallerMemory) (reqMut : Mutability)
    {elem : MirTy}
    (hCM : validCallerMemory cm = true)
    (hSized : isSizedNoRefV2Ty elem = true) :
    PureStdlibResultV2 (memZeroedBody (.rawPtr reqMut (.slice elem)))
      { args := [], callerMem := cm } (.slicePtr ⟨none, 0, .isize⟩ 0) :=
  memZeroed_exec_core hCM (isSupportedV2LocalTy_rawPtr_slice reqMut hSized)
    (coreCall_memZeroed_rawPtr_slice_ok _ reqMut hSized) rfl rfl rfl rfl rfl

/-- Executing `memZeroedBody (.array (.int w s) len)` (`zerocopy` fixed-byte
and integer buffer zeroing `[T; N]`) returns `len` zero scalars when
`len * w.byteSize < isizeMaxBytes`. -/
theorem memZeroed_intArray_exec (cm : CallerMemory) (w : IntWidth) (s : Bool)
    (len : Nat)
    (hCM : validCallerMemory cm = true)
    (hBound : len * (intLayout w).size < isizeMaxBytes) :
    PureStdlibResultV2 (memZeroedBody (.array (.int w s) len))
      { args := [], callerMem := cm }
      (.array (List.replicate len (.scalar ⟨w, s, BitVec.ofNat 128 0⟩))) := by
  have hSupp := isSupportedV2LocalTy_array_of_data len
    (isSupportedV2DataTy_int w s)
  have h0Lt : (0 : Nat) < uintMod w := uintMod_pos w
  have hChkZ : checkValV2 (.scalar ⟨w, s, BitVec.ofNat 128 0⟩)
      (.int w s) = true :=
    checkVal_int_iff.mpr
      ⟨BitVec.ofNat 128 0, rfl, stdlib_truncateBits_ofNat_of_lt h0Lt⟩
  have hCall := coreCall_memZeroed_array_ok (entryMemoryWithCaller cm) len rfl
    (isSupportedV2DataTy_int w s) rfl (z_layoutOfTyV2_int w s) hBound
    (by rw [show (intLayout w).size = w.byteSize from by cases w <;> rfl]
        exact decodeValV2_replicate_zero_int w s)
    hChkZ rfl
  let arrZ : Val :=
    .array (List.replicate len (.scalar ⟨w, s, BitVec.ofNat 128 0⟩))
  have hChkArr : checkValV2 arrZ (.array (.int w s) len) = true := by
    unfold checkValV2
    rw [List.length_replicate, nat_beq_refl,
      z_checkValUniformV2_replicate hChkZ len]
    rfl
  have hStayArr : refsStayInCallerMem cm (.array (.int w s) len) arrZ = true := by
    have hIds : refAllocIds (.array (.int w s) len) arrZ = [] := by
      unfold refAllocIds
      exact z_refAllocIdsArray_replicate_int w s len
    unfold refsStayInCallerMem
    rw [hIds]
    rfl
  have hRefsArr : refsValidInMem (entryMemoryWithCaller cm)
      (.array (.int w s) len) arrZ = true := by
    unfold refsValidInMem
    exact z_refsValidInMemArray_replicate (entryMemoryWithCaller cm) rfl len
  have hDisjArr : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) (.array (.int w s) len)
        arrZ) = true := by
    have hNoNested :
        tyHasNestedHeapHandleV2 (.array (.int w s) len) = false := by
      cases w <;> cases s <;> rfl
    have hEmpty := z_refAccessSpansArray_replicate_int w s len
    unfold valueAccessSpans
    rw [ite_bool_true (by rw [hNoNested]; rfl)]
    unfold refAccessSpans
    rw [hEmpty]
    rfl
  have hNoRodArr : hasEscapingRodataPtr cm (entryMemoryWithCaller cm)
      (.array (.int w s) len) arrZ = false := by
    have hIds : ptrOrRefAllocIds (.array (.int w s) len) arrZ = [] := by
      unfold ptrOrRefAllocIds
      exact z_ptrOrRefAllocIdsArray_replicate_int w s len
    unfold hasEscapingRodataPtr
    rw [hIds]
    rfl
  exact memZeroed_exec_core hCM hSupp hCall hChkArr hStayArr hRefsArr hDisjArr
    hNoRodArr

/-! ## Fail-Closed Negative (`!FromZeros`) Soundness Theorems -/

private theorem memZeroed_fault_core {cm : CallerMemory} {ty : MirTy}
    (hCM : validCallerMemory cm = true)
    (hSupp : isSupportedV2LocalTy ty = true)
    (hErr : execCoreCallOp (entryMemoryWithCaller cm) (.memZeroed ty) [] ty =
      .error .unsupported) :
    ReachesResultV2 (stdlibProg (memZeroedBody ty)) { args := [], callerMem := cm }
        (.fault .unsupported) ∧
      ¬ WellFormedV2 (stdlibProg (memZeroedBody ty))
        { args := [], callerMem := cm } := by
  have hLocs : (memZeroedBody ty).locals.all isSupportedV2LocalTy = true := by
    change isSupportedV2LocalTy ty && true = true
    rw [hSupp]; rfl
  have hInit : initStateV2 (stdlibProg (memZeroedBody ty))
      { args := [], callerMem := cm } =
      .ok (stdlibState cm 0 0 [liveUninitSlot ty]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs rfl rfl rfl rfl rfl rfl
  have hFault : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.memZeroed ty) [] ty = .fault .unsupported := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execAllocCoreCallInfallible
      execCoreContractOpOutcome CoreCallOutcome.ofExcept
    dsimp only
    rw [hErr]
  have hStep : evalStepV2 (stdlibProg (memZeroedBody ty))
      (stdlibState cm 0 0 [liveUninitSlot ty]) = .fault .unsupported := by
    let ⟨opt, hSlot⟩ := z_liveUninitSlot_is_imm ty
    rw [hSlot]
    unfold evalStepV2
    dsimp only [stdlibState]
    have hBody : activeFrameBody (stdlibProg (memZeroedBody ty))
        (frameV2 0 0 0 [.immediate opt]) = some (memZeroedBody ty) := rfl
    rw [hBody]
    dsimp only [memZeroedBody, stdlibProg, frameV2, Trusted.MirSemantics.getElem?]
    rw [ite_bool_true (by rfl)]
    unfold evalTerminatorV2
    dsimp only [Trusted.MirSemantics.getElem?, evalArgOperandsV2, attachCallers]
    rw [ite_bool_false (by rfl)]
    rw [hFault]
  have hReach : ReachesResultV2 (stdlibProg (memZeroedBody ty))
      { args := [], callerMem := cm } (.fault .unsupported) := by
    unfold ReachesResultV2
    rw [hInit]
    exact ⟨stdlibState cm 0 0 [liveUninitSlot ty], ReachesV2.refl _,
      ⟨0, rfl, hStep⟩⟩
  exact ⟨hReach, fun hWf => hWf.2 .unsupported hReach⟩

/-- Negative `!FromZeros` witness: `core::mem::zeroed::<&T>()` / `&mut T`
fails closed with `.fault .unsupported` (`¬ WellFormedV2`). -/
theorem memZeroed_ref_unsupported (cm : CallerMemory) (muta : Mutability)
    {pt : MirTy}
    (hCM : validCallerMemory cm = true)
    (hSized : isUnsizedTy pt = false)
    (hSupp : isSupportedV2LocalTy (.ref muta pt) = true) :
    ReachesResultV2 (stdlibProg (memZeroedBody (.ref muta pt)))
        { args := [], callerMem := cm } (.fault .unsupported) ∧
      ¬ WellFormedV2 (stdlibProg (memZeroedBody (.ref muta pt)))
        { args := [], callerMem := cm } :=
  memZeroed_fault_core hCM hSupp (coreCall_memZeroed_ref_err _ muta hSized)

/-- Negative `!FromZeros` witness: `core::mem::zeroed::<NonZero<T>>()` fails
closed with `.fault .unsupported` (`¬ WellFormedV2`). -/
theorem memZeroed_nonZero_unsupported (cm : CallerMemory) (w : IntWidth)
    (s : Bool) (hCM : validCallerMemory cm = true) :
    ReachesResultV2 (stdlibProg (memZeroedBody (.nonZero w s)))
        { args := [], callerMem := cm } (.fault .unsupported) ∧
      ¬ WellFormedV2 (stdlibProg (memZeroedBody (.nonZero w s)))
        { args := [], callerMem := cm } := by
  have hSupp : isSupportedV2LocalTy (.nonZero w s) = true := by
    cases w <;> cases s <;> rfl
  exact memZeroed_fault_core hCM hSupp (coreCall_memZeroed_nonZero_err _ w s)

/-- Negative `!FromZeros` soundness witness: `core::mem::zeroed` on `Vec<u8>`
fails closed (`¬ WellFormedV2`) because `tyHasHeapHandleV2` rejects handles. -/
theorem memZeroed_vec_u8_unsupported (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    ReachesResultV2 (stdlibProg (memZeroedBody (.vec (.int .i8 false))))
        { args := [], callerMem := cm } (.fault .unsupported) ∧
      ¬ WellFormedV2 (stdlibProg (memZeroedBody (.vec (.int .i8 false))))
        { args := [], callerMem := cm } :=
  memZeroed_fault_core hCM rfl (coreCall_memZeroed_vec_err _ (.int .i8 false))

/-- Negative `!FromZeros` soundness witness: `core::mem::zeroed` on `Box<u8>`
fails closed (`¬ WellFormedV2`) because `tyHasHeapHandleV2` rejects handles. -/
theorem memZeroed_box_u8_unsupported (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    ReachesResultV2 (stdlibProg (memZeroedBody (.box (.int .i8 false))))
        { args := [], callerMem := cm } (.fault .unsupported) ∧
      ¬ WellFormedV2 (stdlibProg (memZeroedBody (.box (.int .i8 false))))
        { args := [], callerMem := cm } :=
  memZeroed_fault_core hCM rfl (coreCall_memZeroed_box_err _ (.int .i8 false))

/-- Negative soundness witness: `core::mem::zeroed` on overflow-pair tuples
`(iN/uN, bool)` fails closed (`¬ WellFormedV2`). -/
theorem memZeroed_overflowPair_unsupported (cm : CallerMemory) (w : IntWidth)
    (s : Bool) (hCM : validCallerMemory cm = true) :
    ReachesResultV2 (stdlibProg (memZeroedBody (.tuple [.int w s, .bool])))
        { args := [], callerMem := cm } (.fault .unsupported) ∧
      ¬ WellFormedV2 (stdlibProg (memZeroedBody (.tuple [.int w s, .bool])))
        { args := [], callerMem := cm } := by
  have hSupp : isSupportedV2LocalTy (.tuple [.int w s, .bool]) = true := by
    cases w <;> cases s <;> rfl
  exact memZeroed_fault_core hCM hSupp
    (coreCall_memZeroed_overflowPair_err _ w s)

end Anneal.Stdlib.Zeroed

end
