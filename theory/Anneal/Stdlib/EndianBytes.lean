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
public import Anneal.Stdlib.NumBytes
public import Anneal.MirWp.LeBytesBridge

public section

namespace Anneal.Stdlib.EndianBytes

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.LeBytesBridge Anneal.Stdlib Anneal.Stdlib.Num

/-!
# Zero-TCB Verified Endian Byte Conversions & `usize::unchecked_sub`
  (`Anneal.Stdlib.EndianBytes`)

Pure endian specifications, algebraic duality/round-trip laws, direct trusted
`CoreCallOp` bridges, and Profile v2 operational models complementing
`Anneal.Stdlib.NumBytes`:

- **Explicit-endian `core::num` conversions:** `to_le_bytes` / `from_le_bytes`
  (`CoreCallOp.intToLeBytes`, `CoreCallOp.intFromLeBytes`) and `to_be_bytes` /
  `from_be_bytes` (`CoreCallOp.intToBeBytes`, `CoreCallOp.intFromBeBytes`) over
  all six `IntWidth`s (`u8`..`usize`, `i8`..`isize`), including byte-reversal
  dualities, full round-trip theorems, and fail-closed diagnostics for malformed
  lengths/types.
- **Pure-MIR big-endian serialization (`CoreCallOp`-free):** `u16ToBeBytesBody`,
  `u32ToBeBytesBody`, `u64ToBeBytesBody`, and `usizeToBeBytesBody`, executed
  directly under Profile v2 (`PureStdlibResultV2`) and matched against
  `specToBeBytes`.
- **Precondition-gated `usize::unchecked_sub`**
  (`CoreCallOp.usizeUncheckedSub`): clean `PureStdlibResultV2` subtraction
  when `r ≤ l`, and exact `.fault .undefined` (`¬ WellFormedV2`) UB witness
  when `l < r`.

Zero TCB files are modified. First-customer note: `CoreCallOp` wrappers use
synthetic `anneal::stdlib_model::endian::*` bodies rather than captured
`zerocopy::byteorder` or sysroot `core` MIR directly.
-/

/-! ## Local List, Scalar, and Byte-Array Helpers -/

private theorem eb_nat_div_div_eq_div_mul (a b c : Nat) :
    Nat.div (Nat.div a b) c = Nat.div a (b * c) :=
  Nat.div_div_eq_div_mul a b c

private theorem eb_nat_shiftRight_eq_div_pow (m n : Nat) :
    Nat.shiftRight m n = Nat.div m (Nat.pow 2 n) :=
  Nat.shiftRight_eq_div_pow m n

private theorem nat_ble_true_of_le {a b : Nat} (h : a ≤ b) :
    Nat.ble a b = true :=
  Nat.ble_eq.mpr h

private theorem nat_ble_false_of_lt {a b : Nat} (h : b < a) :
    Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true =>
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_ble_eq_true hb) h)

private theorem bv128_ofNat_toNat_of_lt {n : Nat} (h : n < Nat.pow 2 128) :
    (BitVec.ofNat 128 n).toNat = n := by
  change Nat.mod n (Nat.pow 2 128) = n
  exact nat_mod_eq_of_lt h

/-- Construct a canonical well-formed `ScalarVal` of width `w` and sign `s`
from `Nat` bits `n`. Matches `mkUint` when `s = false`. -/
@[expose] noncomputable def mkScalar (w : IntWidth) (s : Bool) (n : Nat) :
    ScalarVal :=
  ⟨w, s, truncateBits w (BitVec.ofNat 128 n)⟩

theorem mkScalar_false_eq_mkUint (w : IntWidth) (n : Nat) :
    mkScalar w false n = mkUint w n := rfl

/-- Raw two's-complement bitpattern integer in `[0, 2^w)` for any signed or
unsigned scalar `sv`. -/
@[expose] noncomputable def scalarBitsNat (sv : ScalarVal) : Nat :=
  (truncateBits sv.width sv.bits).toNat

theorem scalarBitsNat_eq_uintVal (sv : ScalarVal) :
    scalarBitsNat sv = uintVal sv := rfl

private theorem eb_checkVal_scalar_elim {sv : ScalarVal} {w : IntWidth} {s : Bool}
    (h : checkVal (.scalar sv) (.int w s) = true) :
    sv.width = w ∧ sv.signed = s ∧ sv.wf = true := by
  let ⟨bits, hEq, hTrunc⟩ := checkVal_int_iff.mp h
  injection hEq with hSv
  subst hSv
  refine ⟨rfl, rfl, ?_⟩
  unfold ScalarVal.wf
  dsimp only
  rw [hTrunc]
  exact beq_self_eq_true _

theorem checkValV2_mkScalar (w : IntWidth) (s : Bool) (n : Nat) :
    checkValV2 (.scalar (mkScalar w s n)) (.int w s) = true := by
  change checkVal (.scalar (mkScalar w s n)) (.int w s) = true
  exact checkVal_int_iff.mpr
    ⟨truncateBits w (BitVec.ofNat 128 n), rfl, truncateBits_idem w _⟩

private theorem checkValV2_byteVal (b : UInt8) :
    checkValV2 (byteVal b) (.int .i8 false) = true := by
  have hBLt256 : b.toNat < uintMod .i8 := b.toBitVec.isLt
  have hBLt128 : b.toNat < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hBLt256 (uintMod_le_pow128 .i8)
  change checkVal (byteVal b) (.int .i8 false) = true
  apply checkVal_int_iff.mpr
  refine ⟨BitVec.ofNat 128 b.toNat, rfl, ?_⟩
  exact stdlib_truncateBits_ofNat_of_lt hBLt256

private theorem checkValUniformV2_byteVal :
    ∀ bs : List UInt8,
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
        (bs.map byteVal) = true
  | [] => rfl
  | b :: rest => by
    unfold List.map checkValUniformV2
    rw [checkValV2_byteVal b, checkValUniformV2_byteVal rest]
    rfl

private theorem checkValV2_byteArrayVal {bs : List UInt8} {n : Nat}
    (hLen : bs.length = n) :
    checkValV2 (byteArrayVal bs) (.array (.int .i8 false) n) = true := by
  unfold checkValV2 byteArrayVal
  dsimp only
  rw [list_length_map byteVal bs, hLen, nat_beq_refl n,
    checkValUniformV2_byteVal bs]
  rfl

private theorem eb_byteArrayVals?_map_byteVal :
    ∀ bs : List UInt8, byteArrayVals? (bs.map byteVal) = some bs
  | [] => rfl
  | b :: rest => by
    have hBLt256 : b.toNat < uintMod .i8 := b.toBitVec.isLt
    have hBLt128 : b.toNat < Nat.pow 2 128 :=
      Nat.lt_of_lt_of_le hBLt256 (uintMod_le_pow128 .i8)
    have hTr : truncateBits .i8 (BitVec.ofNat 128 b.toNat) =
        BitVec.ofNat 128 b.toNat := stdlib_truncateBits_ofNat_of_lt hBLt256
    have hWf : (⟨.i8, false, BitVec.ofNat 128 b.toNat⟩ : ScalarVal).wf = true := by
      unfold ScalarVal.wf; dsimp only; rw [hTr, beq_self_eq_true]
    have hGuard : (IntWidth.beq .i8 .i8 && !false &&
        (⟨.i8, false, BitVec.ofNat 128 b.toNat⟩ : ScalarVal).wf) = true := by
      rw [hWf]; rfl
    change (if (IntWidth.beq .i8 .i8 && !false &&
        (⟨.i8, false, BitVec.ofNat 128 b.toNat⟩ : ScalarVal).wf) = true then
      match byteArrayVals? (rest.map byteVal) with
      | some bs => some (UInt8.ofNat (BitVec.ofNat 128 b.toNat).toNat :: bs)
      | none => none
    else none) = some (b :: rest)
    rw [hGuard, ite_true_of rfl, eb_byteArrayVals?_map_byteVal rest]
    dsimp only
    rw [bv128_ofNat_toNat_of_lt hBLt128]
    have hOfNat : UInt8.ofNat b.toNat = b := by
      cases b with
      | ofBitVec bv =>
        apply congrArg UInt8.ofBitVec
        apply bitVec_eq_of_toNat_eq
        exact nat_mod_eq_of_lt bv.isLt
    rw [hOfNat]

/-! ## Pure Endian Specifications & Algebraic Laws -/

/-- Pure specification of `to_le_bytes` for an integer of width `w` whose
two's-complement bitpattern is `bitsNat`. -/
@[expose] noncomputable def specToLeBytes (w : IntWidth) (bitsNat : Nat) :
    List UInt8 :=
  encodeUInt .little w.byteSize bitsNat

/-- Pure specification of `to_be_bytes` for an integer of width `w` whose
two's-complement bitpattern is `bitsNat`. -/
@[expose] noncomputable def specToBeBytes (w : IntWidth) (bitsNat : Nat) :
    List UInt8 :=
  encodeUInt .big w.byteSize bitsNat

/-- Pure specification of `from_le_bytes` decoding little-endian bytes to raw
`Nat` bitpattern. -/
@[expose] noncomputable def specFromLeBytes (bs : List UInt8) : Nat :=
  decodeUInt .little bs

/-- Pure specification of `from_be_bytes` decoding big-endian bytes to raw
`Nat` bitpattern. -/
@[expose] noncomputable def specFromBeBytes (bs : List UInt8) : Nat :=
  decodeUInt .big bs

/-- Pure specification of `usize::unchecked_sub(l, r)`: returns `some (l - r)`
when `r ≤ l` and `none` on UB underflow. -/
@[expose] def specUsizeUncheckedSub? (l r : Nat) : Option Nat :=
  if Nat.ble r l then some (l - r) else none

theorem specUsizeUncheckedSub?_some {l r : Nat} (h : r ≤ l) :
    specUsizeUncheckedSub? l r = some (l - r) := by
  unfold specUsizeUncheckedSub?
  rw [ite_bool_true (nat_ble_true_of_le h)]

theorem specUsizeUncheckedSub?_none {l r : Nat} (h : l < r) :
    specUsizeUncheckedSub? l r = none := by
  unfold specUsizeUncheckedSub?
  rw [ite_bool_false (nat_ble_false_of_lt h)]

theorem specToLeBytes_eq_specUintToNeBytes (w : IntWidth) (n : Nat) :
    specToLeBytes w n = specUintToNeBytes w n := rfl

theorem specFromLeBytes_eq_specUintFromNeBytes (bs : List UInt8) :
    specFromLeBytes bs = specUintFromNeBytes bs := rfl

/-- `specToLeBytes w n` always has length `w.byteSize`. -/
theorem specToLeBytes_length (w : IntWidth) (n : Nat) :
    (specToLeBytes w n).length = w.byteSize :=
  encodeUInt_length .little w.byteSize n

/-- `specToBeBytes w n` always has length `w.byteSize`. -/
theorem specToBeBytes_length (w : IntWidth) (n : Nat) :
    (specToBeBytes w n).length = w.byteSize :=
  encodeUInt_length .big w.byteSize n

/-- Byte-order duality: `(specToLeBytes w n).reverse = specToBeBytes w n`. -/
theorem specToLeBytes_reverse (w : IntWidth) (n : Nat) :
    (specToLeBytes w n).reverse = specToBeBytes w n :=
  encodeUInt_reverse .little w.byteSize n

/-- Byte-order duality: `(specToBeBytes w n).reverse = specToLeBytes w n`. -/
theorem specToBeBytes_reverse (w : IntWidth) (n : Nat) :
    (specToBeBytes w n).reverse = specToLeBytes w n :=
  encodeUInt_reverse .big w.byteSize n

/-- Decoding reversed little-endian bytes equals `specFromBeBytes`. -/
theorem specFromLeBytes_reverse (bs : List UInt8) :
    specFromLeBytes bs.reverse = specFromBeBytes bs :=
  decodeUInt_reverse .little bs

/-- Decoding reversed big-endian bytes equals `specFromLeBytes`. -/
theorem specFromBeBytes_reverse (bs : List UInt8) :
    specFromBeBytes bs.reverse = specFromLeBytes bs :=
  decodeUInt_reverse .big bs

/-- `specFromBeBytes bs < uintMod w` when `bs.length = w.byteSize`. -/
theorem specFromBeBytes_lt (w : IntWidth) {bs : List UInt8}
    (hLen : bs.length = w.byteSize) :
    specFromBeBytes bs < uintMod w := by
  have h := decodeUInt_lt .big bs
  rw [hLen, two_pow_eight_mul_byteSize w] at h
  exact h

/-- `specFromLeBytes bs < uintMod w` when `bs.length = w.byteSize`. -/
theorem specFromLeBytes_lt (w : IntWidth) {bs : List UInt8}
    (hLen : bs.length = w.byteSize) :
    specFromLeBytes bs < uintMod w :=
  specUintFromNeBytes_lt w hLen

/-- Round-trip `from_le_bytes (to_le_bytes n) = n mod 2^w`. -/
theorem specFromLeBytes_toLeBytes (w : IntWidth) (n : Nat) :
    specFromLeBytes (specToLeBytes w n) = Nat.mod n (uintMod w) := by
  unfold specFromLeBytes specToLeBytes
  rw [decodeUInt_encodeUInt .little w.byteSize n, two_pow_eight_mul_byteSize w]

/-- Round-trip `from_be_bytes (to_be_bytes n) = n mod 2^w`. -/
theorem specFromBeBytes_toBeBytes (w : IntWidth) (n : Nat) :
    specFromBeBytes (specToBeBytes w n) = Nat.mod n (uintMod w) := by
  unfold specFromBeBytes specToBeBytes
  rw [decodeUInt_encodeUInt .big w.byteSize n, two_pow_eight_mul_byteSize w]

/-- Exact round-trip `from_le_bytes (to_le_bytes x) = x` when `x < 2^w`. -/
theorem specFromLeBytes_toLeBytes_of_lt (w : IntWidth) {x : Nat}
    (hX : x < uintMod w) :
    specFromLeBytes (specToLeBytes w x) = x := by
  rw [specFromLeBytes_toLeBytes w x, nat_mod_eq_of_lt hX]

/-- Exact round-trip `from_be_bytes (to_be_bytes x) = x` when `x < 2^w`. -/
theorem specFromBeBytes_toBeBytes_of_lt (w : IntWidth) {x : Nat}
    (hX : x < uintMod w) :
    specFromBeBytes (specToBeBytes w x) = x := by
  rw [specFromBeBytes_toBeBytes w x, nat_mod_eq_of_lt hX]

/-- Inverse round-trip `to_le_bytes (from_le_bytes bs) = bs` when
`bs.length = w.byteSize`. -/
theorem specToLeBytes_fromLeBytes (w : IntWidth) {bs : List UInt8}
    (hLen : bs.length = w.byteSize) :
    specToLeBytes w (specFromLeBytes bs) = bs := by
  unfold specToLeBytes specFromLeBytes
  rw [← hLen]
  exact encodeUInt_decodeUInt .little bs

/-- Inverse round-trip `to_be_bytes (from_be_bytes bs) = bs` when
`bs.length = w.byteSize`. -/
theorem specToBeBytes_fromBeBytes (w : IntWidth) {bs : List UInt8}
    (hLen : bs.length = w.byteSize) :
    specToBeBytes w (specFromBeBytes bs) = bs := by
  unfold specToBeBytes specFromBeBytes
  rw [← hLen]
  exact encodeUInt_decodeUInt .big bs

/-- Injectivity of `specToBeBytes` on `[0, 2^w)`. -/
theorem specToBeBytes_injective (w : IntWidth) {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w)
    (hEq : specToBeBytes w a = specToBeBytes w b) : a = b := by
  have h1 := congrArg specFromBeBytes hEq
  rw [specFromBeBytes_toBeBytes_of_lt w ha,
    specFromBeBytes_toBeBytes_of_lt w hb] at h1
  exact h1

/-- Injectivity of `specFromBeBytes` on length-`w.byteSize` byte lists. -/
theorem specFromBeBytes_injective (w : IntWidth) {xs ys : List UInt8}
    (hX : xs.length = w.byteSize) (hY : ys.length = w.byteSize)
    (hEq : specFromBeBytes xs = specFromBeBytes ys) : xs = ys := by
  have h1 := congrArg (specToBeBytes w) hEq
  rw [specToBeBytes_fromBeBytes w hX, specToBeBytes_fromBeBytes w hY] at h1
  exact h1

/-- Singleton byte (`u8`/`i8`) endianness invariance: `to_le_bytes` and
`to_be_bytes` coincide. -/
theorem specToLeBytes_i8_eq_specToBeBytes (n : Nat) :
    specToLeBytes .i8 n = specToBeBytes .i8 n := by
  unfold specToLeBytes specToBeBytes
  dsimp only [IntWidth.byteSize]
  rw [encodeUInt_singleton .little n, encodeUInt_singleton .big n]

theorem specFromLeBytes_singleton_eq_fromBeBytes (b : UInt8) :
    specFromLeBytes [b] = specFromBeBytes [b] := by
  unfold specFromLeBytes specFromBeBytes
  rw [decodeUInt_singleton .little b, decodeUInt_singleton .big b]

/-! ## Direct Trusted `CoreCallOp` Bridges -/

private theorem eb_coreCall_intToBytes_eq (endian : TargetEndian)
    (m : MemoryState) {w : IntWidth} {s : Bool} {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w s) = true) :
    execIntToBytes endian w s [(.int w s, .scalar a)]
        (.array (.int .i8 false) w.byteSize) =
      .ok (byteArrayVal (encodeUInt endian w.byteSize (scalarBitsNat a))) := by
  let ⟨haW, haS, haWf⟩ := eb_checkVal_scalar_elim hA
  let _ := m
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS haWf
    subst wa; subst sa
    have hTr : truncateBits w ba = ba := eq_of_beq haWf
    have hNat : ba.toNat = scalarBitsNat ⟨w, s, ba⟩ := by
      unfold scalarBitsNat; rw [hTr]
    have hDstRefl : MirTy.beq (.array (.int .i8 false) w.byteSize)
        (.array (.int .i8 false) w.byteSize) = true := by
      unfold MirTy.beq
      rw [mirTy_int_beq_refl .i8 false, nat_beq_refl w.byteSize]
      rfl
    have hSBne : (s != s) = false := by cases s <;> rfl
    unfold execIntToBytes
    dsimp only
    rw [stdlib_intWidth_beq_refl w, hSBne, hDstRefl, haWf, hNat]
    rfl

private theorem eb_coreCall_intFromBytes_eq (endian : TargetEndian)
    {w : IntWidth} {s : Bool} {bs : List UInt8}
    (hLen : bs.length = w.byteSize) :
    execIntFromBytes endian w s
        [(.array (.int .i8 false) w.byteSize, byteArrayVal bs)] (.int w s) =
      .ok (.scalar (mkScalar w s (decodeUInt endian bs))) := by
  unfold execIntFromBytes byteArrayVal
  dsimp only
  rw [nat_beq_refl w.byteSize, list_length_map byteVal bs, hLen,
    nat_beq_refl w.byteSize, mirTy_int_beq_refl w s,
    eb_byteArrayVals?_map_byteVal bs]
  rfl

/-- Bridge connecting `CoreCallOp.intToLeBytes w s` to `specToLeBytes w` for
all six `IntWidth`s and both signed and unsigned integer scalars. -/
theorem coreCall_intToLeBytes_eq_spec (m : MemoryState) (w : IntWidth)
    (s : Bool) {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w s) = true) :
    execCoreCallOp m (.intToLeBytes w s) [(.int w s, .scalar a)]
        (.array (.int .i8 false) w.byteSize) =
      .ok (byteArrayVal (specToLeBytes w (scalarBitsNat a))) :=
  eb_coreCall_intToBytes_eq .little m hA

/-- Bridge connecting `CoreCallOp.intToBeBytes w s` to `specToBeBytes w` for
all six `IntWidth`s and both signed and unsigned integer scalars. -/
theorem coreCall_intToBeBytes_eq_spec (m : MemoryState) (w : IntWidth)
    (s : Bool) {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w s) = true) :
    execCoreCallOp m (.intToBeBytes w s) [(.int w s, .scalar a)]
        (.array (.int .i8 false) w.byteSize) =
      .ok (byteArrayVal (specToBeBytes w (scalarBitsNat a))) :=
  eb_coreCall_intToBytes_eq .big m hA

/-- Bridge connecting `CoreCallOp.intFromLeBytes w s` to `specFromLeBytes` for
all six `IntWidth`s and both signed and unsigned integer scalars. -/
theorem coreCall_intFromLeBytes_eq_spec (m : MemoryState) (w : IntWidth)
    (s : Bool) {bs : List UInt8} (hLen : bs.length = w.byteSize) :
    execCoreCallOp m (.intFromLeBytes w s)
        [(.array (.int .i8 false) w.byteSize, byteArrayVal bs)] (.int w s) =
      .ok (.scalar (mkScalar w s (specFromLeBytes bs))) :=
  eb_coreCall_intFromBytes_eq .little hLen

/-- Bridge connecting `CoreCallOp.intFromBeBytes w s` to `specFromBeBytes` for
all six `IntWidth`s and both signed and unsigned integer scalars. -/
theorem coreCall_intFromBeBytes_eq_spec (m : MemoryState) (w : IntWidth)
    (s : Bool) {bs : List UInt8} (hLen : bs.length = w.byteSize) :
    execCoreCallOp m (.intFromBeBytes w s)
        [(.array (.int .i8 false) w.byteSize, byteArrayVal bs)] (.int w s) =
      .ok (.scalar (mkScalar w s (specFromBeBytes bs))) :=
  eb_coreCall_intFromBytes_eq .big hLen

private theorem mkScalar_scalarBitsNat_eq {w : IntWidth} {s : Bool}
    {a : ScalarVal} (hA : checkVal (.scalar a) (.int w s) = true) :
    mkScalar w s (scalarBitsNat a) = a := by
  let ⟨haW, haS, haWf⟩ := eb_checkVal_scalar_elim hA
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS haWf
    subst wa; subst sa
    have hTr : truncateBits w ba = ba := eq_of_beq haWf
    unfold mkScalar scalarBitsNat
    dsimp only
    rw [hTr]
    have hNat : (BitVec.ofNat 128 ba.toNat) = ba := by
      apply bitVec_eq_of_toNat_eq
      exact nat_mod_eq_of_lt (bv_toNat_lt ba)
    rw [hNat, hTr]

/-- `CoreCallOp` round-trip: encoding `a` with `intToLeBytes w s` and decoding
with `intFromLeBytes w s` yields `.ok (.scalar a)` identically. -/
theorem coreCall_intFromLe_toLe_roundtrip (m : MemoryState) (w : IntWidth)
    (s : Bool) {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w s) = true) :
    execCoreCallOp m (.intToLeBytes w s) [(.int w s, .scalar a)]
        (.array (.int .i8 false) w.byteSize) =
      .ok (byteArrayVal (specToLeBytes w (scalarBitsNat a))) ∧
    execCoreCallOp m (.intFromLeBytes w s)
        [(.array (.int .i8 false) w.byteSize,
          byteArrayVal (specToLeBytes w (scalarBitsNat a)))]
        (.int w s) =
      .ok (.scalar a) := by
  refine ⟨coreCall_intToLeBytes_eq_spec m w s hA, ?_⟩
  rw [coreCall_intFromLeBytes_eq_spec m w s (specToLeBytes_length w _)]
  have hLt : scalarBitsNat a < uintMod w := by
    let ⟨haW, _, _⟩ := eb_checkVal_scalar_elim hA
    rw [scalarBitsNat_eq_uintVal, ← haW]
    exact uintVal_lt_uintMod a
  rw [specFromLeBytes_toLeBytes_of_lt w hLt, mkScalar_scalarBitsNat_eq hA]

/-- `CoreCallOp` round-trip: encoding `a` with `intToBeBytes w s` and decoding
with `intFromBeBytes w s` yields `.ok (.scalar a)` identically. -/
theorem coreCall_intFromBe_toBe_roundtrip (m : MemoryState) (w : IntWidth)
    (s : Bool) {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w s) = true) :
    execCoreCallOp m (.intToBeBytes w s) [(.int w s, .scalar a)]
        (.array (.int .i8 false) w.byteSize) =
      .ok (byteArrayVal (specToBeBytes w (scalarBitsNat a))) ∧
    execCoreCallOp m (.intFromBeBytes w s)
        [(.array (.int .i8 false) w.byteSize,
          byteArrayVal (specToBeBytes w (scalarBitsNat a)))]
        (.int w s) =
      .ok (.scalar a) := by
  refine ⟨coreCall_intToBeBytes_eq_spec m w s hA, ?_⟩
  rw [coreCall_intFromBeBytes_eq_spec m w s (specToBeBytes_length w _)]
  have hLt : scalarBitsNat a < uintMod w := by
    let ⟨haW, _, _⟩ := eb_checkVal_scalar_elim hA
    rw [scalarBitsNat_eq_uintVal, ← haW]
    exact uintVal_lt_uintMod a
  rw [specFromBeBytes_toBeBytes_of_lt w hLt, mkScalar_scalarBitsNat_eq hA]

/-- Negative witness: `execIntToBytes` rejects ill-formed scalar bitvectors
(`.wf = false`) with `.error .unsupported`. -/
theorem coreCall_intToBytes_badWf_unsupported (endian : TargetEndian)
    (w : IntWidth) (s : Bool) (bits : BitVec 128)
    (hBad : (⟨w, s, bits⟩ : ScalarVal).wf = false) :
    execIntToBytes endian w s [(.int w s, .scalar ⟨w, s, bits⟩)]
        (.array (.int .i8 false) w.byteSize) = .error .unsupported := by
  have hDstRefl : MirTy.beq (.array (.int .i8 false) w.byteSize)
      (.array (.int .i8 false) w.byteSize) = true := by
    unfold MirTy.beq
    rw [mirTy_int_beq_refl .i8 false, nat_beq_refl w.byteSize]
    rfl
  have hSBne : (s != s) = false := by cases s <;> rfl
  unfold execIntToBytes
  dsimp only
  rw [stdlib_intWidth_beq_refl w, hSBne, hDstRefl, hBad]
  rfl

/-- Negative witness: `execIntFromBytes` rejects mismatched array lengths
with `.error .unsupported`. -/
theorem coreCall_intFromBytes_badLen_unsupported (endian : TargetEndian)
    (w : IntWidth) (s : Bool) {bs : List UInt8}
    (hNe : bs.length ≠ w.byteSize) :
    execIntFromBytes endian w s
        [(.array (.int .i8 false) w.byteSize, byteArrayVal bs)] (.int w s) =
      .error .unsupported := by
  have hBeqFalse : Nat.beq bs.length w.byteSize = false := by
    cases hb : Nat.beq bs.length w.byteSize with
    | false => rfl
    | true => exact False.elim (hNe (nat_eq_of_beq hb))
  unfold execIntFromBytes byteArrayVal
  dsimp only
  rw [nat_beq_refl w.byteSize, list_length_map byteVal bs, hBeqFalse]
  rfl

/-- Bridge connecting `CoreCallOp.usizeUncheckedSub` on non-underflowing inputs
(`rSv.bits.toNat ≤ lSv.bits.toNat`) to `mkUint .isize`. -/
theorem coreCall_usizeUncheckedSub_ok (m : MemoryState) (lSv rSv : ScalarVal)
    (hLe : rSv.bits.toNat ≤ lSv.bits.toNat) :
    execCoreCallOp m .usizeUncheckedSub
        [(.int .isize false, .scalar lSv), (.int .isize false, .scalar rSv)]
        (.int .isize false) =
      .ok (.scalar (mkUint .isize (lSv.bits.toNat - rSv.bits.toNat))) := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (by rfl), ite_bool_false (by rw [nat_ble_true_of_le hLe]; rfl)]
  rfl

/-- Fail-closed UB witness: `CoreCallOp.usizeUncheckedSub` returns
`.error .undefined` whenever `lSv.bits.toNat < rSv.bits.toNat`. -/
theorem coreCall_usizeUncheckedSub_underflow_ub (m : MemoryState)
    (lSv rSv : ScalarVal) (hLt : lSv.bits.toNat < rSv.bits.toNat) :
    execCoreCallOp m .usizeUncheckedSub
        [(.int .isize false, .scalar lSv), (.int .isize false, .scalar rSv)]
        (.int .isize false) =
      .error .undefined := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_false (by rfl), ite_bool_true (by rw [nat_ble_false_of_lt hLt]; rfl)]

/-- Negative witness: `CoreCallOp.usizeUncheckedSub` rejects non-`usize` return
destinations with `.error .unsupported`. -/
theorem coreCall_usizeUncheckedSub_badDst_unsupported (m : MemoryState)
    (lSv rSv : ScalarVal) (dstTy : MirTy)
    (hNe : MirTy.beq dstTy (.int .isize false) = false) :
    execCoreCallOp m .usizeUncheckedSub
        [(.int .isize false, .scalar lSv), (.int .isize false, .scalar rSv)]
        dstTy =
      .error .unsupported := by
  unfold execCoreCallOp
  dsimp only
  rw [ite_bool_true (by rw [hNe]; rfl)]

/-! ## Operational CoreCall Wrappers (All Widths, Both Signs, & `unchecked_sub`) -/

/-- Synthetic Profile v2 `Body` invoking `CoreCallOp.intToLeBytes` or
`CoreCallOp.intToBeBytes` for any `w : IntWidth` and `s : Bool`.
Locals: `_0 : [u8; w.byteSize]`, `_1 : int w s`. -/
@[expose] noncomputable def intToBytesCoreBody (endian : TargetEndian)
    (w : IntWidth) (s : Bool) : Body :=
  { identity := match endian with
      | .little => "anneal::stdlib_model::endian::int_to_le_bytes"
      | .big => "anneal::stdlib_model::endian::int_to_be_bytes"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.array (.int .i8 false) w.byteSize, .int w s]
    basicBlocks := [
      { statements := []
        terminator := .coreCall
          (match endian with
           | .little => .intToLeBytes w s
           | .big => .intToBeBytes w s)
          [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 `Body` invoking `CoreCallOp.intFromLeBytes` or
`CoreCallOp.intFromBeBytes` for any `w : IntWidth` and `s : Bool`.
Locals: `_0 : int w s`, `_1 : [u8; w.byteSize]`. -/
@[expose] noncomputable def intFromBytesCoreBody (endian : TargetEndian)
    (w : IntWidth) (s : Bool) : Body :=
  { identity := match endian with
      | .little => "anneal::stdlib_model::endian::int_from_le_bytes"
      | .big => "anneal::stdlib_model::endian::int_from_be_bytes"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w s, .array (.int .i8 false) w.byteSize]
    basicBlocks := [
      { statements := []
        terminator := .coreCall
          (match endian with
           | .little => .intFromLeBytes w s
           | .big => .intFromBeBytes w s)
          [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Synthetic Profile v2 `Body` invoking `CoreCallOp.usizeUncheckedSub`.
Locals: `_0 : usize`, `_1 : usize`, `_2 : usize`. -/
@[expose] noncomputable def usizeUncheckedSubCoreBody : Body :=
  { identity := "anneal::stdlib_model::endian::usize_unchecked_sub"
    argumentCount := 2
    isUnsafe := true
    isExternal := false
    abi := .rust
    locals := [.int .isize false, .int .isize false, .int .isize false]
    basicBlocks := [
      { statements := []
        terminator := .coreCall .usizeUncheckedSub
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

private theorem eb_isSupportedV2LocalTy_int (w : IntWidth) (s : Bool) :
    isSupportedV2LocalTy (.int w s) = true := rfl

private theorem eb_isSupportedV2LocalTy_byteArray (n : Nat) :
    isSupportedV2LocalTy (.array (.int .i8 false) n) = true := rfl

private theorem eb_refsValidInMemArray_byteVal (m : MemoryState) :
    ∀ bs : List UInt8,
      refsValidInMemArray m (.int .i8 false) (bs.map byteVal) = true
  | [] => rfl
  | _ :: rest => by
    unfold List.map refsValidInMemArray
    exact eb_refsValidInMemArray_byteVal m rest

private theorem eb_refAllocIdsArray_byteVal :
    ∀ bs : List UInt8,
      refAllocIdsArray (.int .i8 false) (bs.map byteVal) = []
  | [] => rfl
  | _ :: rest => by
    unfold List.map refAllocIdsArray
    exact eb_refAllocIdsArray_byteVal rest

private theorem eb_refAccessSpansArray_byteVal :
    ∀ bs : List UInt8,
      refAccessSpansArray (.int .i8 false) (bs.map byteVal) = []
  | [] => rfl
  | _ :: rest => by
    unfold List.map refAccessSpansArray
    exact eb_refAccessSpansArray_byteVal rest

private theorem eb_evalOperandToSlotV2_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : Nat}
    {ty : MirTy} {v : Val}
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

private theorem eb_writePlaceV2_local_imm {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem : MemoryState} {lid : Nat}
    {dstTy : MirTy} {val : Val} {old : Option Val}
    (_hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some dstTy)
    (hChk : checkValV2 val dstTy = true)
    (hGet : Trusted.MirSemantics.getElem? locals lid = some (.immediate old))
    (hSet : setElem? locals lid (.immediate (some val)) = some locals1) :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ dstTy val =
      .ok (locals1, mem) := by
  unfold writePlaceV2 resolvePlaceDestV2
  exact stdlib_writePlaceDestV2_local_imm hChk hGet hSet

/-- Operational execution theorem for `intToBytesCoreBody endian w s` over any
valid signed or unsigned scalar `a` of width `w`: succeeds cleanly in
`PureStdlibResultV2`, preserves caller memory, and returns
`byteArrayVal (encodeUInt endian w.byteSize (scalarBitsNat a))`. -/
theorem intToBytes_core_exec (endian : TargetEndian) (w : IntWidth)
    (s : Bool) (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w s) = true) :
    PureStdlibResultV2 (intToBytesCoreBody endian w s)
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (encodeUInt endian w.byteSize (scalarBitsNat a))) := by
  let b := intToBytesCoreBody endian w s
  let resBs := encodeUInt endian w.byteSize (scalarBitsNat a)
  let resVal := byteArrayVal resBs
  have hLen : resBs.length = w.byteSize :=
    encodeUInt_length endian w.byteSize (scalarBitsNat a)
  have hResChk :
      checkValV2 resVal (.array (.int .i8 false) w.byteSize) = true :=
    checkValV2_byteArrayVal hLen
  have hInit : initStateV2 (stdlibProg b)
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none, .immediate (some (.scalar a))]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a] [.int w s] = true := by
      change (checkVal (.scalar a) (.int w s) && true) = true
      rw [hA]; rfl
    have hLocs : b.locals.all isSupportedV2LocalTy = true := rfl
    exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hChkArgs
      rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  let locs1 : List LocalSlot :=
    [.immediate (some resVal), .immediate (some (.scalar a))]
  have hEvalArgs :
      evalArgOperandsV2 b.locals
          [.immediate none, .immediate (some (.scalar a))]
          (entryMemoryWithCaller cm) [.copy ⟨1, []⟩] =
        .ok ([(.int w s, .scalar a)],
          [.immediate none, .immediate (some (.scalar a))],
          entryMemoryWithCaller cm) := by
    unfold evalArgOperandsV2
    rw [eb_evalOperandToSlotV2_copy_local rfl rfl
      (eb_isSupportedV2LocalTy_int w s)]
    rfl
  have hWr : writePlaceV2 b.locals
      [.immediate none, .immediate (some (.scalar a))]
      (entryMemoryWithCaller cm) ⟨0, []⟩ (.array (.int .i8 false) w.byteSize)
      resVal = .ok (locs1, entryMemoryWithCaller cm) :=
    eb_writePlaceV2_local_imm rfl hResChk rfl rfl
  have hStep0 : evalStepV2 (stdlibProg b)
      (stdlibState cm 0 0 [.immediate none, .immediate (some (.scalar a))]) =
      .step (stdlibState cm 1 0 locs1) := by
    cases endian with
    | little =>
      have hOut : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
          (.intToLeBytes w s) [(.int w s, .scalar a)]
          (.array (.int .i8 false) w.byteSize) = .ok resVal
            (entryMemoryWithCaller cm) := by
        unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
          execCoreCallWithMemOutcome
        dsimp only
        rw [coreCall_intToLeBytes_eq_spec _ w s hA]
        rfl
      exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b)
        (callers := []) rfl rfl rfl rfl rfl rfl rfl hEvalArgs hOut hWr rfl
    | big =>
      have hOut : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
          (.intToBeBytes w s) [(.int w s, .scalar a)]
          (.array (.int .i8 false) w.byteSize) = .ok resVal
            (entryMemoryWithCaller cm) := by
        unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
          execCoreCallWithMemOutcome
        dsimp only
        rw [coreCall_intToBeBytes_eq_spec _ w s hA]
        rfl
      exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b)
        (callers := []) rfl rfl rfl rfl rfl rfl rfl hEvalArgs hOut hWr rfl
  apply runsV2_step hStep0
  have hStay : refsStayInCallerMem cm (.array (.int .i8 false) w.byteSize)
      resVal = true := by
    unfold refsStayInCallerMem refAllocIds resVal byteArrayVal
    dsimp only
    rw [eb_refAllocIdsArray_byteVal resBs]
    rfl
  have hRefs : refsValidInMem (entryMemoryWithCaller cm)
      (.array (.int .i8 false) w.byteSize) resVal = true := by
    unfold refsValidInMem resVal byteArrayVal
    dsimp only
    exact eb_refsValidInMemArray_byteVal (entryMemoryWithCaller cm) resBs
  have hDisj : spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm)
      (.array (.int .i8 false) w.byteSize) resVal) = true := by
    change spansPairwiseDisjoint (refAccessSpans
      (.array (.int .i8 false) w.byteSize) resVal) = true
    unfold refAccessSpans resVal byteArrayVal
    dsimp only
    rw [eb_refAccessSpansArray_byteVal resBs]
    rfl
  apply runsV2_done (out := .returned ⟨resVal, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl hStay hRefs hDisj rfl
  · rfl

/-- Operational execution theorem for `intFromBytesCoreBody endian w s` over
any length-`w.byteSize` byte list `bs`: succeeds cleanly in
`PureStdlibResultV2`, preserves caller memory, and returns
`.scalar (mkScalar w s (decodeUInt endian bs))`. -/
theorem intFromBytes_core_exec (endian : TargetEndian) (w : IntWidth)
    (s : Bool) (cm : CallerMemory) (bs : List UInt8)
    (hCM : validCallerMemory cm = true) (hLen : bs.length = w.byteSize) :
    PureStdlibResultV2 (intFromBytesCoreBody endian w s)
      { args := [byteArrayVal bs], callerMem := cm }
      (.scalar (mkScalar w s (decodeUInt endian bs))) := by
  let b := intFromBytesCoreBody endian w s
  let resSv := mkScalar w s (decodeUInt endian bs)
  let resVal : Val := .scalar resSv
  have hResChk : checkValV2 resVal (.int w s) = true :=
    checkValV2_mkScalar w s (decodeUInt endian bs)
  have hArgsChk : checkValV2 (byteArrayVal bs)
      (.array (.int .i8 false) w.byteSize) = true :=
    checkValV2_byteArrayVal hLen
  have hRefsArg : refsValidInMem (entryMemoryWithCaller cm)
      (.array (.int .i8 false) w.byteSize) (byteArrayVal bs) = true := by
    unfold refsValidInMem byteArrayVal
    dsimp only
    exact eb_refsValidInMemArray_byteVal (entryMemoryWithCaller cm) bs
  have hDisjArg : spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm)
      (.array (.int .i8 false) w.byteSize) (byteArrayVal bs)) = true := by
    change spansPairwiseDisjoint (refAccessSpans
      (.array (.int .i8 false) w.byteSize) (byteArrayVal bs)) = true
    unfold refAccessSpans byteArrayVal
    dsimp only
    rw [eb_refAccessSpansArray_byteVal bs]
    rfl
  have hInit : initStateV2 (stdlibProg b)
      { args := [byteArrayVal bs], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (byteArrayVal bs))]) := by
    have hChkArgs : checkArgsMatchV2 [byteArrayVal bs]
        [.array (.int .i8 false) w.byteSize] = true := by
      change (checkValV2 (byteArrayVal bs)
        (.array (.int .i8 false) w.byteSize) && true) = true
      rw [hArgsChk]; rfl
    have hRefsArgs : refsValidInMemList (entryMemoryWithCaller cm)
        [.array (.int .i8 false) w.byteSize] [byteArrayVal bs] = true := by
      change (refsValidInMem (entryMemoryWithCaller cm)
        (.array (.int .i8 false) w.byteSize) (byteArrayVal bs) && true) = true
      rw [hRefsArg]; rfl
    have hDisjArgs : spansPairwiseDisjoint (valueAccessSpansList
        (entryMemoryWithCaller cm) [.array (.int .i8 false) w.byteSize]
        [byteArrayVal bs]) = true := by
      change spansPairwiseDisjoint (refAccessSpansList
        [.array (.int .i8 false) w.byteSize] [byteArrayVal bs]) = true
      unfold refAccessSpansList refAccessSpans byteArrayVal
      dsimp only
      rw [eb_refAccessSpansArray_byteVal bs]
      rfl
    have hLocs : b.locals.all isSupportedV2LocalTy = true := rfl
    exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hChkArgs
      hRefsArgs hDisjArgs rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  let locs1 : List LocalSlot :=
    [.immediate (some resVal), .immediate (some (byteArrayVal bs))]
  have hEvalArgs :
      evalArgOperandsV2 b.locals
          [.immediate none, .immediate (some (byteArrayVal bs))]
          (entryMemoryWithCaller cm) [.copy ⟨1, []⟩] =
        .ok ([(.array (.int .i8 false) w.byteSize, byteArrayVal bs)],
          [.immediate none, .immediate (some (byteArrayVal bs))],
          entryMemoryWithCaller cm) := by
    unfold evalArgOperandsV2
    rw [eb_evalOperandToSlotV2_copy_local rfl rfl
      (eb_isSupportedV2LocalTy_byteArray w.byteSize)]
    rfl
  have hWr : writePlaceV2 b.locals
      [.immediate none, .immediate (some (byteArrayVal bs))]
      (entryMemoryWithCaller cm) ⟨0, []⟩ (.int w s) resVal =
      .ok (locs1, entryMemoryWithCaller cm) :=
    eb_writePlaceV2_local_imm rfl hResChk rfl rfl
  have hStep0 : evalStepV2 (stdlibProg b)
      (stdlibState cm 0 0 [.immediate none, .immediate (some (byteArrayVal bs))]) =
      .step (stdlibState cm 1 0 locs1) := by
    cases endian with
    | little =>
      have hOut : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
          (.intFromLeBytes w s)
          [(.array (.int .i8 false) w.byteSize, byteArrayVal bs)] (.int w s) =
          .ok resVal (entryMemoryWithCaller cm) := by
        unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
          execCoreCallWithMemOutcome
        dsimp only
        rw [coreCall_intFromLeBytes_eq_spec _ w s hLen]
        rfl
      exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b)
        (callers := []) rfl rfl rfl rfl rfl rfl rfl hEvalArgs hOut hWr rfl
    | big =>
      have hOut : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
          (.intFromBeBytes w s)
          [(.array (.int .i8 false) w.byteSize, byteArrayVal bs)] (.int w s) =
          .ok resVal (entryMemoryWithCaller cm) := by
        unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
          execCoreCallWithMemOutcome
        dsimp only
        rw [coreCall_intFromBeBytes_eq_spec _ w s hLen]
        rfl
      exact evalStepV2_coreCall_ok (p := stdlibProg b) (body := b)
        (callers := []) rfl rfl rfl rfl rfl rfl rfl hEvalArgs hOut hWr rfl
  apply runsV2_step hStep0
  apply runsV2_done (out := .returned ⟨resVal, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Operational execution theorem for `usizeUncheckedSubCoreBody` when
`uintVal r ≤ uintVal l`: returns `mkUint .isize (uintVal l - uintVal r)` cleanly
and preserves caller memory. -/
theorem usizeUncheckedSub_exec (cm : CallerMemory) (l r : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hL : checkVal (.scalar l) (.int .isize false) = true)
    (hR : checkVal (.scalar r) (.int .isize false) = true)
    (hLe : uintVal r ≤ uintVal l) :
    PureStdlibResultV2 usizeUncheckedSubCoreBody
      { args := [.scalar l, .scalar r], callerMem := cm }
      (.scalar (mkUint .isize (uintVal l - uintVal r))) := by
  let ⟨hlW, _, hlWf⟩ := checkVal_uint_elim hL
  let ⟨hrW, _, hrWf⟩ := checkVal_uint_elim hR
  have hlTr : truncateBits l.width l.bits = l.bits := by
    unfold ScalarVal.wf at hlWf; exact eq_of_beq hlWf
  have hrTr : truncateBits r.width r.bits = r.bits := by
    unfold ScalarVal.wf at hrWf; exact eq_of_beq hrWf
  have hlNat : l.bits.toNat = uintVal l := by
    unfold uintVal; rw [hlTr]
  have hrNat : r.bits.toNat = uintVal r := by
    unfold uintVal; rw [hrTr]
  have hBitsLe : r.bits.toNat ≤ l.bits.toNat := by
    rw [hlNat, hrNat]; exact hLe
  let b := usizeUncheckedSubCoreBody
  let resVal : Val := .scalar (mkUint .isize (uintVal l - uintVal r))
  have hResChk : checkValV2 resVal (.int .isize false) = true :=
    checkValV2_mkUint .isize (uintVal l - uintVal r)
  have hInit : initStateV2 (stdlibProg b)
      { args := [.scalar l, .scalar r], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar l)),
         .immediate (some (.scalar r))]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar l, .scalar r]
        [.int .isize false, .int .isize false] = true := by
      change (checkVal (.scalar l) (.int .isize false) &&
        (checkVal (.scalar r) (.int .isize false) && true)) = true
      rw [hL, hR]; rfl
    exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs
      rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  let locs0 : List LocalSlot :=
    [.immediate none, .immediate (some (.scalar l)),
     .immediate (some (.scalar r))]
  let locs1 : List LocalSlot :=
    [.immediate (some resVal), .immediate (some (.scalar l)),
     .immediate (some (.scalar r))]
  have hEvalArgs :
      evalArgOperandsV2 b.locals locs0 (entryMemoryWithCaller cm)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] =
        .ok ([(.int .isize false, .scalar l), (.int .isize false, .scalar r)],
          locs0, entryMemoryWithCaller cm) := by
    unfold evalArgOperandsV2
    rw [eb_evalOperandToSlotV2_copy_local (lid := 1) rfl rfl rfl]
    dsimp only [evalArgOperandsV2]
    rw [eb_evalOperandToSlotV2_copy_local (lid := 2) rfl rfl rfl]
  have hCallOp := coreCall_usizeUncheckedSub_ok (entryMemoryWithCaller cm)
    l r hBitsLe
  rw [hlNat, hrNat] at hCallOp
  have hOut : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      .usizeUncheckedSub
      [(.int .isize false, .scalar l), (.int .isize false, .scalar r)]
      (.int .isize false) = .ok resVal (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome
    dsimp only
    rw [hCallOp]
    rfl
  have hWr : writePlaceV2 b.locals locs0 (entryMemoryWithCaller cm) ⟨0, []⟩
      (.int .isize false) resVal = .ok (locs1, entryMemoryWithCaller cm) :=
    eb_writePlaceV2_local_imm rfl hResChk rfl rfl
  have hStep0 : evalStepV2 (stdlibProg b) (stdlibState cm 0 0 locs0) =
      .step (stdlibState cm 1 0 locs1) :=
    evalStepV2_coreCall_ok (p := stdlibProg b) (body := b) (callers := [])
      rfl rfl rfl rfl rfl rfl rfl hEvalArgs hOut hWr rfl
  apply runsV2_step hStep0
  apply runsV2_done (out := .returned ⟨resVal, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Fail-closed UB witness for `usizeUncheckedSubCoreBody`: when
`uintVal l < uintVal r`, Profile v2 reaches `.fault .undefined` and refutes
`WellFormedV2`. -/
theorem usizeUncheckedSub_underflow_ub (cm : CallerMemory) (l r : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hL : checkVal (.scalar l) (.int .isize false) = true)
    (hR : checkVal (.scalar r) (.int .isize false) = true)
    (hLt : uintVal l < uintVal r) :
    ReachesResultV2 (stdlibProg usizeUncheckedSubCoreBody)
        { args := [.scalar l, .scalar r], callerMem := cm }
        (.fault .undefined) ∧
      ¬ WellFormedV2 (stdlibProg usizeUncheckedSubCoreBody)
        { args := [.scalar l, .scalar r], callerMem := cm } := by
  let ⟨_, _, hlWf⟩ := checkVal_uint_elim hL
  let ⟨_, _, hrWf⟩ := checkVal_uint_elim hR
  have hlTr : truncateBits l.width l.bits = l.bits := by
    unfold ScalarVal.wf at hlWf; exact eq_of_beq hlWf
  have hrTr : truncateBits r.width r.bits = r.bits := by
    unfold ScalarVal.wf at hrWf; exact eq_of_beq hrWf
  have hBitsLt : l.bits.toNat < r.bits.toNat := by
    unfold uintVal at hLt
    rw [hlTr, hrTr] at hLt
    exact hLt
  let b := usizeUncheckedSubCoreBody
  let locs0 : List LocalSlot :=
    [.immediate none, .immediate (some (.scalar l)),
     .immediate (some (.scalar r))]
  have hInit : initStateV2 (stdlibProg b)
      { args := [.scalar l, .scalar r], callerMem := cm } =
      .ok (stdlibState cm 0 0 locs0) := by
    have hChkArgs : checkArgsMatchV2 [.scalar l, .scalar r]
        [.int .isize false, .int .isize false] = true := by
      change (checkVal (.scalar l) (.int .isize false) &&
        (checkVal (.scalar r) (.int .isize false) && true)) = true
      rw [hL, hR]; rfl
    exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs
      rfl rfl rfl rfl rfl
  have hErr := coreCall_usizeUncheckedSub_underflow_ub
    (entryMemoryWithCaller cm) l r hBitsLt
  have hFault : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      .usizeUncheckedSub
      [(.int .isize false, .scalar l), (.int .isize false, .scalar r)]
      (.int .isize false) = .fault .undefined := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome
    dsimp only
    rw [hErr]
    rfl
  have hStep : evalStepV2 (stdlibProg b) (stdlibState cm 0 0 locs0) =
      .fault .undefined := by
    unfold evalStepV2
    dsimp only [stdlibState]
    have hBody : activeFrameBody (stdlibProg b) (frameV2 0 0 0 locs0) =
        some b := rfl
    rw [hBody]
    dsimp only [b, usizeUncheckedSubCoreBody, stdlibProg, frameV2,
      Trusted.MirSemantics.getElem?]
    rw [ite_bool_true (by rfl)]
    unfold evalTerminatorV2
    dsimp only [Trusted.MirSemantics.getElem?, attachCallers]
    have hEvalArgs :
        evalArgOperandsV2
            [.int .isize false, .int .isize false, .int .isize false] locs0
            (entryMemoryWithCaller cm) [.copy ⟨1, []⟩, .copy ⟨2, []⟩] =
          .ok ([(.int .isize false, .scalar l), (.int .isize false, .scalar r)],
            locs0, entryMemoryWithCaller cm) := by
      unfold evalArgOperandsV2
      rw [eb_evalOperandToSlotV2_copy_local (lid := 1) rfl rfl rfl]
      dsimp only [evalArgOperandsV2]
      rw [eb_evalOperandToSlotV2_copy_local (lid := 2) rfl rfl rfl]
    rw [ite_bool_false (by rfl)]
    dsimp only [locs0, Trusted.MirSemantics.getElem?]
    rw [hEvalArgs]
    dsimp only [locs0, Trusted.MirSemantics.getElem?]
    rw [hFault]
  have hReach : ReachesResultV2 (stdlibProg b)
      { args := [.scalar l, .scalar r], callerMem := cm }
      (.fault .undefined) := by
    unfold ReachesResultV2
    rw [hInit]
    exact ⟨stdlibState cm 0 0 locs0, ReachesV2.refl _, ⟨0, rfl, hStep⟩⟩
  exact ⟨hReach, fun hWf => hWf.2 .undefined hReach⟩

/-- Complete operational soundness for `usizeUncheckedSubCoreBody` relative to
`specUsizeUncheckedSub?`: either `specUsizeUncheckedSub?` returns `some res` and
Profile v2 terminates cleanly with `mkUint .isize res`, or it returns `none`
and Profile v2 reaches `.fault .undefined` (`¬ WellFormedV2`). -/
theorem usizeUncheckedSub_matches_spec (cm : CallerMemory) (l r : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hL : checkVal (.scalar l) (.int .isize false) = true)
    (hR : checkVal (.scalar r) (.int .isize false) = true) :
    (∃ res, specUsizeUncheckedSub? (uintVal l) (uintVal r) = some res ∧
      PureStdlibResultV2 usizeUncheckedSubCoreBody
        { args := [.scalar l, .scalar r], callerMem := cm }
        (.scalar (mkUint .isize res))) ∨
    (specUsizeUncheckedSub? (uintVal l) (uintVal r) = none ∧
      ReachesResultV2 (stdlibProg usizeUncheckedSubCoreBody)
        { args := [.scalar l, .scalar r], callerMem := cm }
        (.fault .undefined) ∧
      ¬ WellFormedV2 (stdlibProg usizeUncheckedSubCoreBody)
        { args := [.scalar l, .scalar r], callerMem := cm }) := by
  cases hb : Nat.ble (uintVal r) (uintVal l) with
  | true =>
    refine Or.inl ⟨uintVal l - uintVal r, ?_,
      usizeUncheckedSub_exec cm l r hCM hL hR (Nat.le_of_ble_eq_true hb)⟩
    unfold specUsizeUncheckedSub?
    rw [hb]
    rfl
  | false =>
    refine Or.inr ⟨?_, usizeUncheckedSub_underflow_ub cm l r hCM hL hR
      ((nat_ble_false_iff _ _).mp hb)⟩
    unfold specUsizeUncheckedSub?
    rw [hb]
    rfl

/-! ## Pure-MIR Big-Endian Models (`CoreCallOp`-Free `to_be_bytes`) -/

/-- Pure-MIR `Body` for `u16::to_be_bytes(self) -> [u8; 2]` (big-endian).
Locals: `_0 : [u8; 2]`, `_1 : u16`, `_2 : u16`, `_3 : u8`, `_4 : u8`. -/
@[expose] noncomputable def u16ToBeBytesBody : Body :=
  { identity := "anneal::stdlib_model::endian::u16_to_be_bytes"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.array (.int .i8 false) 2, .int .i16 false, .int .i16 false,
      .int .i8 false, .int .i8 false]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int .i8 false)),
          .assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨0, []⟩ (.aggregateArray (.int .i8 false)
            [.copy ⟨4, []⟩, .copy ⟨3, []⟩])
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `u32::to_be_bytes(self) -> [u8; 4]` (big-endian).
Locals: `_0 : [u8; 4]`, `_1 : u32`, `_2 : u32`, `_3.._6 : u8`. -/
@[expose] noncomputable def u32ToBeBytesBody : Body :=
  { identity := "anneal::stdlib_model::endian::u32_to_be_bytes"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.array (.int .i8 false) 4, .int .i32 false, .int .i32 false,
      .int .i8 false, .int .i8 false, .int .i8 false, .int .i8 false]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int .i8 false)),
          .assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 16)⟩)),
          .assign ⟨5, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 24)⟩)),
          .assign ⟨6, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨0, []⟩ (.aggregateArray (.int .i8 false)
            [.copy ⟨6, []⟩, .copy ⟨5, []⟩, .copy ⟨4, []⟩, .copy ⟨3, []⟩])
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for 8-byte unsigned `to_be_bytes(self) -> [u8; 8]`
(`u64` and 64-bit `usize`, big-endian).
Locals: `_0 : [u8; 8]`, `_1 : uN`, `_2 : uN`, `_3.._10 : u8`. -/
@[expose] noncomputable def uint8ByteToBeBytesBody (w : IntWidth) : Body :=
  { identity := match w with
      | .isize => "anneal::stdlib_model::endian::usize_to_be_bytes"
      | _ => "anneal::stdlib_model::endian::u64_to_be_bytes"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.array (.int .i8 false) 8, .int w false, .int w false,
      .int .i8 false, .int .i8 false, .int .i8 false, .int .i8 false,
      .int .i8 false, .int .i8 false, .int .i8 false, .int .i8 false]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩ (.cast .intToInt (.copy ⟨1, []⟩) (.int .i8 false)),
          .assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 16)⟩)),
          .assign ⟨5, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 24)⟩)),
          .assign ⟨6, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 32)⟩)),
          .assign ⟨7, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 40)⟩)),
          .assign ⟨8, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 48)⟩)),
          .assign ⟨9, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 56)⟩)),
          .assign ⟨10, []⟩ (.cast .intToInt (.copy ⟨2, []⟩) (.int .i8 false)),
          .assign ⟨0, []⟩ (.aggregateArray (.int .i8 false)
            [.copy ⟨10, []⟩, .copy ⟨9, []⟩, .copy ⟨8, []⟩, .copy ⟨7, []⟩,
             .copy ⟨6, []⟩, .copy ⟨5, []⟩, .copy ⟨4, []⟩, .copy ⟨3, []⟩])
        ]
        terminator := .return_ }
    ] }

@[expose] noncomputable def u64ToBeBytesBody : Body :=
  uint8ByteToBeBytesBody .i64

@[expose] noncomputable def usizeToBeBytesBody : Body :=
  uint8ByteToBeBytesBody .isize

/-- Width-dispatched pure-MIR `to_be_bytes` body for `u16`, `u32`, `u64`,
`usize`. Unsupported widths default to `u16ToBeBytesBody` and are excluded by
`isStdlibBytesWidth w = true` in `uintToBeBytes_exec`. -/
@[expose] noncomputable def uintToBeBytesBody : IntWidth → Body
  | .i16 => u16ToBeBytesBody
  | .i32 => u32ToBeBytesBody
  | .i64 => u64ToBeBytesBody
  | .isize => usizeToBeBytesBody
  | _ => u16ToBeBytesBody

private theorem eb_uint8_ofNat_mod_toNat (n : Nat) :
    (UInt8.ofNat (Nat.mod n 256)).toNat = Nat.mod n 256 := by
  change Nat.mod (Nat.mod n 256) 256 = Nat.mod n 256
  exact nat_mod_eq_of_lt (nat_mod_lt n (by decide))

private theorem eb_evalCast_uint_to_u8 {w : IntWidth} {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true) :
    evalIntToIntCast (.scalar a) (.int .i8 false) =
      .ok (byteVal (UInt8.ofNat (Nat.mod (uintVal a) 256))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS haWf
    subst wa; subst sa
    have hTr : truncateBits w ba = ba := eq_of_beq haWf
    have hNat : ba.toNat = uintVal ⟨w, false, ba⟩ := by
      unfold uintVal; rw [hTr]
    have hLt : ba.toNat < uintMod w := by
      rw [hNat]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
    rw [evalIntToIntCast_unsigned w .i8 false ba,
      nat_mod_eq_of_lt hLt, hNat]
    unfold byteVal
    rw [eb_uint8_ofNat_mod_toNat]
    rfl

private theorem eb_evalBinOp_shr_uint_const {w : IntWidth} {a : ScalarVal}
    {k : Nat} (hA : checkVal (.scalar a) (.int w false) = true)
    (hkW : k < w.bitWidth) (hk32 : k < uintMod .i32) :
    evalBinOp .shr (.scalar a) (.scalar (mkUint .i32 k)) =
      .ok (.scalar (mkUint w (Nat.div (uintVal a) (Nat.pow 2 k)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS haWf
    subst wa; subst sa
    have hTr : truncateBits w ba = ba := eq_of_beq haWf
    have hNat : ba.toNat = uintVal ⟨w, false, ba⟩ := by
      unfold uintVal; rw [hTr]
    have hLt : ba.toNat < uintMod w := by
      rw [hNat]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
    have hKNat : (mkUint .i32 k).bits.toNat = k := by
      rw [mkUint]; dsimp only; rw [truncateBits_ofNat_toNat, nat_mod_eq_of_lt hk32]
    have hKLt : (mkUint .i32 k).bits.toNat < uintMod .i32 := by
      rw [hKNat]; exact hk32
    have hMkK : mkUint .i32 k = ⟨.i32, false, BitVec.ofNat 128 k⟩ := by
      unfold mkUint; rw [stdlib_truncateBits_ofNat_of_lt hk32]
    rw [hMkK] at hKNat hKLt
    rw [hMkK, evalBinOp_shr_unsigned_eq w .i32 hLt hKLt, hNat, hKNat,
      nat_mod_eq_of_lt hkW, eb_nat_shiftRight_eq_div_pow]
    have hDivLt : Nat.div (uintVal ⟨w, false, ba⟩) (Nat.pow 2 k) < uintMod w :=
      Nat.lt_of_le_of_lt (nat_div_le_self _ _) (uintVal_lt_uintMod ⟨w, false, ba⟩)
    have hDivMk : mkUint w (Nat.div (uintVal ⟨w, false, ba⟩) (Nat.pow 2 k)) =
        ⟨w, false, BitVec.ofNat 128
          (Nat.div (uintVal ⟨w, false, ba⟩) (Nat.pow 2 k))⟩ := by
      unfold mkUint; rw [stdlib_truncateBits_ofNat_of_lt hDivLt]
    rw [hDivMk]

private theorem eb_nat_div_pow_shift (v k : Nat) :
    Nat.div (Nat.div v (Nat.pow 2 k)) 256 = Nat.div v (Nat.pow 2 (k + 8)) := by
  rw [eb_nat_div_div_eq_div_mul]
  have hPow : Nat.pow 2 (k + 8) = Nat.pow 2 k * 256 := by
    change Nat.pow 2 (k + 8) = Nat.pow 2 k * Nat.pow 2 8
    exact nat_pow_add 2 k 8
  rw [hPow]

private theorem eb_beBytes_2_eq (v : Nat) :
    specToBeBytes .i16 v =
      [UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 8)) 256),
       UInt8.ofNat (Nat.mod v 256)] := rfl

private theorem eb_beBytes_4_eq (v : Nat) :
    specToBeBytes .i32 v =
      [UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 24)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 16)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 8)) 256),
       UInt8.ofNat (Nat.mod v 256)] := by
  have hRaw : specToBeBytes .i32 v =
      [UInt8.ofNat (Nat.mod (Nat.div (Nat.div (Nat.div v 256) 256) 256) 256),
       UInt8.ofNat (Nat.mod (Nat.div (Nat.div v 256) 256) 256),
       UInt8.ofNat (Nat.mod (Nat.div v 256) 256),
       UInt8.ofNat (Nat.mod v 256)] := rfl
  rw [hRaw, show Nat.div v 256 = Nat.div v (Nat.pow 2 8) from rfl,
    eb_nat_div_pow_shift v 8, eb_nat_div_pow_shift v 16]

private theorem eb_beBytes_8_eq (v : Nat) :
    encodeUInt .big 8 v =
      [UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 56)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 48)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 40)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 32)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 24)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 16)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 8)) 256),
       UInt8.ofNat (Nat.mod v 256)] := by
  have hRaw : encodeUInt .big 8 v =
      [UInt8.ofNat (Nat.mod (Nat.div (Nat.div (Nat.div (Nat.div (Nat.div
        (Nat.div (Nat.div v 256) 256) 256) 256) 256) 256) 256) 256),
       UInt8.ofNat (Nat.mod (Nat.div (Nat.div (Nat.div (Nat.div (Nat.div
        (Nat.div v 256) 256) 256) 256) 256) 256) 256),
       UInt8.ofNat (Nat.mod (Nat.div (Nat.div (Nat.div (Nat.div (Nat.div v 256)
        256) 256) 256) 256) 256),
       UInt8.ofNat (Nat.mod (Nat.div (Nat.div (Nat.div (Nat.div v 256) 256)
        256) 256) 256),
       UInt8.ofNat (Nat.mod (Nat.div (Nat.div (Nat.div v 256) 256) 256) 256),
       UInt8.ofNat (Nat.mod (Nat.div (Nat.div v 256) 256) 256),
       UInt8.ofNat (Nat.mod (Nat.div v 256) 256),
       UInt8.ofNat (Nat.mod v 256)] := rfl
  rw [hRaw, show Nat.div v 256 = Nat.div v (Nat.pow 2 8) from rfl,
    eb_nat_div_pow_shift v 8, eb_nat_div_pow_shift v 16,
    eb_nat_div_pow_shift v 24, eb_nat_div_pow_shift v 32,
    eb_nat_div_pow_shift v 40, eb_nat_div_pow_shift v 48]

private theorem eb_evalRvalueV2_cast_intToInt_ok {bodyLocals : List MirTy}
    {locals locals1 : List LocalSlot} {mem mem1 : MemoryState}
    {dstTy srcTy castTy : MirTy} {opnd : Operand} {castV res : Val}
    (hOp : evalOperandToSlotV2 bodyLocals locals mem opnd =
      .ok (srcTy, some castV, locals1, mem1))
    (hInt : isIntLikeTy srcTy = true) (hTy : MirTy.beq dstTy castTy = true)
    (hCast : evalIntToIntCast castV castTy = .ok res) :
    evalRvalueV2 bodyLocals locals mem dstTy (.cast .intToInt opnd castTy) =
      .ok (res, locals1, mem1) := by
  unfold evalRvalueV2
  dsimp only
  rw [hOp]
  dsimp only
  have hNotBad : (!isIntLikeTy srcTy || !MirTy.beq dstTy castTy) = false := by
    rw [hInt, hTy]; rfl
  rw [hNotBad, ite_false_of (fun hc => by cases hc)]
  rw [hCast]

private theorem eb_evalPrimitiveOperandV2_const_uint
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {w : IntWidth} {k : Nat} (hLt : k < uintMod w) :
    evalPrimitiveOperandV2 bodyLocals locals mem
        (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 k)⟩) =
      .ok (.scalar (mkUint w k), locals, mem) := by
  have hTr : truncateBits w (BitVec.ofNat 128 k) = BitVec.ofNat 128 k :=
    stdlib_truncateBits_ofNat_of_lt hLt
  have hMk : mkUint w k = ⟨w, false, BitVec.ofNat 128 k⟩ := by
    unfold mkUint; rw [hTr]
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit
  dsimp only
  rw [hTr, bv128_bne_self_eq_false, ite_false_of (fun hc => by cases hc)]
  dsimp only
  rw [← hMk]
  rfl

private theorem toBeBytes_extract_step {body : Body} {bb : BasicBlock}
    {w : IntWidth} {cm : CallerMemory} {i dst k : Nat}
    {locs locs1 locs2 : List LocalSlot} {a : ScalarVal}
    {old2 oldDst : Option Val} {post : TerminalOut → Prop}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks 0 = some bb)
    (hS0 : Trusted.MirSemantics.getElem? bb.statements i =
      some (.assign ⟨2, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩)
        (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 k)⟩))))
    (hS1 : Trusted.MirSemantics.getElem? bb.statements (i + 1) =
      some (.assign ⟨dst, []⟩ (.cast .intToInt (.copy ⟨2, []⟩)
        (.int .i8 false))))
    (hTy1 : Trusted.MirSemantics.getElem? body.locals 1 = some (.int w false))
    (hTy2 : Trusted.MirSemantics.getElem? body.locals 2 = some (.int w false))
    (hTyDst : Trusted.MirSemantics.getElem? body.locals dst =
      some (.int .i8 false))
    (hL1 : Trusted.MirSemantics.getElem? locs 1 = some (.immediate (some (.scalar a))))
    (hL2 : Trusted.MirSemantics.getElem? locs 2 = some (.immediate old2))
    (hSet1 : setElem? locs 2
      (.immediate (some (.scalar (mkUint w (Nat.div (uintVal a) (Nat.pow 2 k)))))) =
      some locs1)
    (hL1_2 : Trusted.MirSemantics.getElem? locs1 2 =
      some (.immediate (some (.scalar (mkUint w (Nat.div (uintVal a) (Nat.pow 2 k)))))))
    (hL1_dst : Trusted.MirSemantics.getElem? locs1 dst = some (.immediate oldDst))
    (hSet2 : setElem? locs1 dst
      (.immediate (some (byteVal (UInt8.ofNat
        (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 k)) 256))))) = some locs2)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hkW : k < w.bitWidth) (hk32 : k < uintMod .i32)
    (hRest : RunsV2 (stdlibProg body) post (stdlibState cm 0 (i + 2) locs2)) :
    RunsV2 (stdlibProg body) post (stdlibState cm 0 i locs) := by
  let ⟨haW, _, _⟩ := checkVal_uint_elim hA
  let q := Nat.div (uintVal a) (Nat.pow 2 k)
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hQLt : q < uintMod w :=
    Nat.lt_of_le_of_lt (nat_div_le_self _ _) hALt
  let qSv := mkUint w q
  have hQChk : checkValV2 (.scalar qSv) (.int w false) = true :=
    checkValV2_mkUint w q
  have hQVal : uintVal qSv = q := by
    unfold qSv; rw [uintVal_mkUint, nat_mod_eq_of_lt hQLt]
  have hCast : evalIntToIntCast (.scalar qSv) (.int .i8 false) =
      .ok (byteVal (UInt8.ofNat (Nat.mod q 256))) := by
    have hc := eb_evalCast_uint_to_u8 (w := w) (a := qSv) hQChk
    rw [hQVal] at hc
    exact hc
  apply runsV2_step (s' := stdlibState cm 0 (i + 1) locs1)
  · exact stdlib_assign_local_ok hBB hS0 (by unfold placeStaticTyV2; rw [hTy2])
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local hTy1 hL1
          (by cases w <;> rfl) (by cases w <;> rfl))
        (eb_evalPrimitiveOperandV2_const_uint hk32)
        (eb_evalBinOp_shr_uint_const hA hkW hk32))
      (stdlib_writePlaceDestV2_local_imm hQChk hL2 hSet1) rfl
  apply runsV2_step (s' := stdlibState cm 0 (i + 2) locs2)
  · exact stdlib_assign_local_ok hBB hS1
      (by unfold placeStaticTyV2; rw [hTyDst])
      (eb_evalRvalueV2_cast_intToInt_ok
        (eb_evalOperandToSlotV2_copy_local hTy2 hL1_2 (by cases w <;> rfl))
        (by cases w <;> rfl) rfl hCast)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_byteVal _) hL1_dst hSet2)
      rfl
  exact hRest

private theorem eb_aggregateArray_u8_ok
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {n : Nat} {elems : List Operand} {typedVals : List (MirTy × Val)}
    {bs : List UInt8}
    (hLen : Nat.beq elems.length n = true)
    (hEval : evalArgOperandsV2 bodyLocals locals mem elems =
      .ok (typedVals, locals, mem))
    (hVals : argValues typedVals = bs.map byteVal) :
    evalRvalueV2 bodyLocals locals mem (.array (.int .i8 false) n)
        (.aggregateArray (.int .i8 false) elems) =
      .ok (.array (bs.map byteVal), locals, mem) := by
  unfold evalRvalueV2
  dsimp only
  have hGuard : (!MirTy.beq (.int .i8 false) (.int .i8 false) ||
      !Nat.beq elems.length n) = false := by
    rw [hLen]; rfl
  rw [hGuard, ite_false_of (fun hc => by cases hc), hEval]
  dsimp only
  rw [hVals]
  have hUnif : (!checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
      (bs.map byteVal)) = false := by
    rw [checkValUniformV2_byteVal bs]; rfl
  rw [hUnif, ite_false_of (fun hc => by cases hc)]

/-- `u16::to_be_bytes` executes cleanly in Profile v2, preserves caller memory,
and returns `byteArrayVal (specToBeBytes .i16 (uintVal a))`. -/
theorem u16_toBeBytes_exec (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i16 false) = true) :
    PureStdlibResultV2 u16ToBeBytesBody
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specToBeBytes .i16 (uintVal a))) := by
  have hInit : initStateV2 (stdlibProg u16ToBeBytesBody)
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)), .immediate none,
         .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a] [.int .i16 false] = true := by
      change (checkVal (.scalar a) (.int .i16 false) && true) = true
      rw [hA]; rfl
    exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs
      rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  let b0 := UInt8.ofNat (Nat.mod (uintVal a) 256)
  let b1 := UInt8.ofNat (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 8)) 256)
  let q1 := mkUint .i16 (Nat.div (uintVal a) (Nat.pow 2 8))
  have hSpecEq : byteArrayVal (specToBeBytes .i16 (uintVal a)) =
      .array [byteVal b1, byteVal b0] := by
    unfold byteArrayVal
    rw [eb_beBytes_2_eq (uintVal a)]
    rfl
  rw [hSpecEq]
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)), .immediate none,
     .immediate (some (byteVal b0)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (eb_evalRvalueV2_cast_intToInt_ok
        (eb_evalOperandToSlotV2_copy_local (lid := 1) rfl rfl rfl)
        rfl rfl (eb_evalCast_uint_to_u8 hA))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_byteVal b0) rfl rfl) rfl
  refine toBeBytes_extract_step (w := .i16) (i := 1) (dst := 4) (k := 8)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by decide) (by decide) ?_
  have hArrChk : checkValV2 (.array [byteVal b1, byteVal b0])
      (.array (.int .i8 false) 2) = true :=
    checkValV2_byteArrayVal (bs := [b1, b0]) rfl
  have hAgg := eb_aggregateArray_u8_ok
    (bodyLocals := u16ToBeBytesBody.locals)
    (locals := [.immediate none, .immediate (some (.scalar a)),
      .immediate (some (.scalar q1)), .immediate (some (byteVal b0)),
      .immediate (some (byteVal b1))])
    (mem := entryMemoryWithCaller cm) (n := 2)
    (elems := [.copy ⟨4, []⟩, .copy ⟨3, []⟩]) (bs := [b1, b0])
    rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 0 4
    [.immediate (some (.array [byteVal b1, byteVal b0])),
     .immediate (some (.scalar a)), .immediate (some (.scalar q1)),
     .immediate (some (byteVal b0)), .immediate (some (byteVal b1))])
  · exact stdlib_assign_local_ok rfl rfl rfl hAgg
      (stdlib_writePlaceDestV2_local_imm hArrChk rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨.array [byteVal b1, byteVal b0], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `u32::to_be_bytes` executes cleanly in Profile v2, preserves caller memory,
and returns `byteArrayVal (specToBeBytes .i32 (uintVal a))`. -/
theorem u32_toBeBytes_exec (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true) :
    PureStdlibResultV2 u32ToBeBytesBody
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specToBeBytes .i32 (uintVal a))) := by
  have hInit : initStateV2 (stdlibProg u32ToBeBytesBody)
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)), .immediate none,
         .immediate none, .immediate none, .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a] [.int .i32 false] = true := by
      change (checkVal (.scalar a) (.int .i32 false) && true) = true
      rw [hA]; rfl
    exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs
      rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  let b0 := UInt8.ofNat (Nat.mod (uintVal a) 256)
  let b1 := UInt8.ofNat (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 8)) 256)
  let b2 := UInt8.ofNat (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 16)) 256)
  let b3 := UInt8.ofNat (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 24)) 256)
  let q3 := mkUint .i32 (Nat.div (uintVal a) (Nat.pow 2 24))
  have hSpecEq : byteArrayVal (specToBeBytes .i32 (uintVal a)) =
      .array [byteVal b3, byteVal b2, byteVal b1, byteVal b0] := by
    unfold byteArrayVal
    rw [eb_beBytes_4_eq (uintVal a)]
    rfl
  rw [hSpecEq]
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)), .immediate none,
     .immediate (some (byteVal b0)), .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (eb_evalRvalueV2_cast_intToInt_ok
        (eb_evalOperandToSlotV2_copy_local (lid := 1) rfl rfl rfl)
        rfl rfl (eb_evalCast_uint_to_u8 hA))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_byteVal b0) rfl rfl) rfl
  refine toBeBytes_extract_step (w := .i32) (i := 1) (dst := 4) (k := 8)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by decide) (by decide) ?_
  refine toBeBytes_extract_step (w := .i32) (i := 3) (dst := 5) (k := 16)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by decide) (by decide) ?_
  refine toBeBytes_extract_step (w := .i32) (i := 5) (dst := 6) (k := 24)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by decide) (by decide) ?_
  have hArrChk : checkValV2
      (.array [byteVal b3, byteVal b2, byteVal b1, byteVal b0])
      (.array (.int .i8 false) 4) = true :=
    checkValV2_byteArrayVal (bs := [b3, b2, b1, b0]) rfl
  have hAgg := eb_aggregateArray_u8_ok
    (bodyLocals := u32ToBeBytesBody.locals)
    (locals := [.immediate none, .immediate (some (.scalar a)),
      .immediate (some (.scalar q3)), .immediate (some (byteVal b0)),
      .immediate (some (byteVal b1)), .immediate (some (byteVal b2)),
      .immediate (some (byteVal b3))])
    (mem := entryMemoryWithCaller cm) (n := 4)
    (elems := [.copy ⟨6, []⟩, .copy ⟨5, []⟩, .copy ⟨4, []⟩, .copy ⟨3, []⟩])
    (bs := [b3, b2, b1, b0]) rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 0 8
    [.immediate (some (.array [byteVal b3, byteVal b2, byteVal b1, byteVal b0])),
     .immediate (some (.scalar a)), .immediate (some (.scalar q3)),
     .immediate (some (byteVal b0)), .immediate (some (byteVal b1)),
     .immediate (some (byteVal b2)), .immediate (some (byteVal b3))])
  · exact stdlib_assign_local_ok rfl rfl rfl hAgg
      (stdlib_writePlaceDestV2_local_imm hArrChk rfl rfl) rfl
  apply runsV2_done
    (out := .returned ⟨.array [byteVal b3, byteVal b2, byteVal b1, byteVal b0], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

private theorem uint8Byte_toBeBytes_exec (w : IntWidth)
    (hw8 : w = .i64 ∨ w = .isize) (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    PureStdlibResultV2 (uint8ByteToBeBytesBody w)
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specToBeBytes w (uintVal a))) := by
  have hLocs : (uint8ByteToBeBytesBody w).locals.all
      isSupportedV2LocalTy = true := by
    cases hw8 with
    | inl h => subst h; rfl
    | inr h => subst h; rfl
  have hNoRaw : tyListHasRawPtrV2
      (((uint8ByteToBeBytesBody w).locals.drop 1).take
        (uint8ByteToBeBytesBody w).argumentCount) = false := by
    cases hw8 with
    | inl h => subst h; rfl
    | inr h => subst h; rfl
  have hByte8 : w.byteSize = 8 := by
    cases hw8 with | inl h => subst h; rfl | inr h => subst h; rfl
  have hBW : w.bitWidth = 64 := by
    cases hw8 with | inl h => subst h; rfl | inr h => subst h; rfl
  have hInit : initStateV2 (stdlibProg (uint8ByteToBeBytesBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)), .immediate none,
         .immediate none, .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none, .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a] [.int w false] = true := by
      change (checkVal (.scalar a) (.int w false) && true) = true
      rw [hA]; rfl
    have hArgTys : ((uint8ByteToBeBytesBody w).locals.drop 1).take
        (uint8ByteToBeBytesBody w).argumentCount = [.int w false] := rfl
    have hChk' : checkArgsMatchV2 [.scalar a]
        (((uint8ByteToBeBytesBody w).locals.drop 1).take
          (uint8ByteToBeBytesBody w).argumentCount) = true := by
      rw [hArgTys]; exact hChkArgs
    have hRefsArgs : refsValidInMemList (entryMemoryWithCaller cm)
        (((uint8ByteToBeBytesBody w).locals.drop 1).take
          (uint8ByteToBeBytesBody w).argumentCount) [.scalar a] = true := by
      rw [hArgTys]; rfl
    have hDisjArgs : spansPairwiseDisjoint (valueAccessSpansList
        (entryMemoryWithCaller cm)
        (((uint8ByteToBeBytesBody w).locals.drop 1).take
          (uint8ByteToBeBytesBody w).argumentCount) [.scalar a]) = true := by
      rw [hArgTys]; unfold valueAccessSpansList
      rw [ite_bool_true (by cases w <;> rfl)]
      rfl
    exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs hChk'
      hRefsArgs hDisjArgs hNoRaw rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  let b0 := UInt8.ofNat (Nat.mod (uintVal a) 256)
  let b1 := UInt8.ofNat (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 8)) 256)
  let b2 := UInt8.ofNat (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 16)) 256)
  let b3 := UInt8.ofNat (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 24)) 256)
  let b4 := UInt8.ofNat (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 32)) 256)
  let b5 := UInt8.ofNat (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 40)) 256)
  let b6 := UInt8.ofNat (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 48)) 256)
  let b7 := UInt8.ofNat (Nat.mod (Nat.div (uintVal a) (Nat.pow 2 56)) 256)
  let q7 := mkUint w (Nat.div (uintVal a) (Nat.pow 2 56))
  have hSpecEq : byteArrayVal (specToBeBytes w (uintVal a)) =
      .array [byteVal b7, byteVal b6, byteVal b5, byteVal b4,
              byteVal b3, byteVal b2, byteVal b1, byteVal b0] := by
    unfold byteArrayVal specToBeBytes
    rw [hByte8, eb_beBytes_8_eq (uintVal a)]
    rfl
  rw [hSpecEq]
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)), .immediate none,
     .immediate (some (byteVal b0)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (eb_evalRvalueV2_cast_intToInt_ok
        (eb_evalOperandToSlotV2_copy_local (lid := 1) rfl rfl (by cases w <;> rfl))
        (by cases w <;> rfl) rfl (eb_evalCast_uint_to_u8 hA))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_byteVal b0) rfl rfl) rfl
  refine toBeBytes_extract_step (w := w) (i := 1) (dst := 4) (k := 8)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBW]; decide) (by decide) ?_
  refine toBeBytes_extract_step (w := w) (i := 3) (dst := 5) (k := 16)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBW]; decide) (by decide) ?_
  refine toBeBytes_extract_step (w := w) (i := 5) (dst := 6) (k := 24)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBW]; decide) (by decide) ?_
  refine toBeBytes_extract_step (w := w) (i := 7) (dst := 7) (k := 32)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBW]; decide) (by decide) ?_
  refine toBeBytes_extract_step (w := w) (i := 9) (dst := 8) (k := 40)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBW]; decide) (by decide) ?_
  refine toBeBytes_extract_step (w := w) (i := 11) (dst := 9) (k := 48)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBW]; decide) (by decide) ?_
  refine toBeBytes_extract_step (w := w) (i := 13) (dst := 10) (k := 56)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBW]; decide) (by decide) ?_
  let outArr : Val :=
    .array [byteVal b7, byteVal b6, byteVal b5, byteVal b4,
            byteVal b3, byteVal b2, byteVal b1, byteVal b0]
  have hArrChk : checkValV2 outArr (.array (.int .i8 false) 8) = true :=
    checkValV2_byteArrayVal (bs := [b7, b6, b5, b4, b3, b2, b1, b0]) rfl
  have hAgg := eb_aggregateArray_u8_ok
    (bodyLocals := (uint8ByteToBeBytesBody w).locals)
    (locals := [.immediate none, .immediate (some (.scalar a)),
      .immediate (some (.scalar q7)), .immediate (some (byteVal b0)),
      .immediate (some (byteVal b1)), .immediate (some (byteVal b2)),
      .immediate (some (byteVal b3)), .immediate (some (byteVal b4)),
      .immediate (some (byteVal b5)), .immediate (some (byteVal b6)),
      .immediate (some (byteVal b7))])
    (mem := entryMemoryWithCaller cm) (n := 8)
    (elems := [.copy ⟨10, []⟩, .copy ⟨9, []⟩, .copy ⟨8, []⟩, .copy ⟨7, []⟩,
      .copy ⟨6, []⟩, .copy ⟨5, []⟩, .copy ⟨4, []⟩, .copy ⟨3, []⟩])
    (bs := [b7, b6, b5, b4, b3, b2, b1, b0]) rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 0 16
    [.immediate (some outArr),
     .immediate (some (.scalar a)), .immediate (some (.scalar q7)),
     .immediate (some (byteVal b0)), .immediate (some (byteVal b1)),
     .immediate (some (byteVal b2)), .immediate (some (byteVal b3)),
     .immediate (some (byteVal b4)), .immediate (some (byteVal b5)),
     .immediate (some (byteVal b6)), .immediate (some (byteVal b7))])
  · exact stdlib_assign_local_ok rfl rfl rfl hAgg
      (stdlib_writePlaceDestV2_local_imm hArrChk rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨outArr, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

theorem u64_toBeBytes_exec (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true) :
    PureStdlibResultV2 u64ToBeBytesBody
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specToBeBytes .i64 (uintVal a))) :=
  uint8Byte_toBeBytes_exec .i64 (Or.inl rfl) cm a hCM hA

theorem usize_toBeBytes_exec (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true) :
    PureStdlibResultV2 usizeToBeBytesBody
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specToBeBytes .isize (uintVal a))) :=
  uint8Byte_toBeBytes_exec .isize (Or.inr rfl) cm a hCM hA

/-- Unified width-parametric operational execution theorem for pure-MIR
`u16`/`u32`/`u64`/`usize::to_be_bytes`. -/
theorem uintToBeBytes_exec (w : IntWidth) (hw : isStdlibBytesWidth w = true)
    (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    PureStdlibResultV2 (uintToBeBytesBody w)
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specToBeBytes w (uintVal a))) := by
  cases w with
  | i16 => exact u16_toBeBytes_exec cm a hCM hA
  | i32 => exact u32_toBeBytes_exec cm a hCM hA
  | i64 => exact u64_toBeBytes_exec cm a hCM hA
  | isize => exact usize_toBeBytes_exec cm a hCM hA
  | i8 | i128 => cases hw

end Anneal.Stdlib.EndianBytes

end
