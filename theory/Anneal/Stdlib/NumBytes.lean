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
public import Anneal.MirWp.LeBytesBridge

public section

namespace Anneal.Stdlib.Num

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.LeBytesBridge Anneal.Stdlib

/-!
# Zero-TCB Verified `core::num` Wrapping-Sub, Byte-Order & Leading-Zeros Models

Module `Anneal.Stdlib.NumBytes` (re-exported by `Anneal.Stdlib.Num`).

Hand-written Profile v2 MIR models and kernel-checked operational contracts
using zero trusted `CoreCallOp` axioms:
- `wrapping_sub` (`u32`, `u64`, `usize`, and width-parametric over `IntWidth`)
- `to_ne_bytes` / `from_ne_bytes` (`u16`, `u32`, `u64`, `usize`, little-endian
  `profileV2TargetEndian`, with full round-trip, length, range, and injectivity
  laws)
- `leading_zeros` (`u32`, `u64`, `usize`, and width-parametric over `IntWidth`,
  with loop-based pure-MIR execution, bounds `<= bitWidth`, zero/MSB laws, and
  equivalence against `CoreCallOp.numLeadingZeros`)

Every MIR body executes directly under Anneal's Profile v2 interpreter using
only primitive MIR arithmetic, shifts, bitwise operations, integer casts,
array aggregation, constant array indexing, `SwitchInt`, `Goto`, and `Return`.

Gap: these bodies use non-core `anneal::stdlib_model::num::*` identities rather
than captured sysroot `core` MIR; bridging them to captured `core` bodies is
not yet implemented.
-/

/-! ## Internal `Nat` Shift / Division Bridges -/

private theorem nat_div_div_eq_div_mul (a b c : Nat) :
    Nat.div (Nat.div a b) c = Nat.div a (b * c) :=
  Nat.div_div_eq_div_mul a b c

private theorem nat_shiftRight_eq_div_pow (m n : Nat) :
    Nat.shiftRight m n = Nat.div m (Nat.pow 2 n) :=
  Nat.shiftRight_eq_div_pow m n

private theorem nat_shiftLeft_eq (m n : Nat) :
    Nat.shiftLeft m n = m * Nat.pow 2 n :=
  Nat.shiftLeft_eq m n

/-! ## Supported Byte-Conversion Widths & Value Constructors -/

/-- Unsigned integer widths with dedicated multi-byte `to_ne_bytes` /
`from_ne_bytes` MIR models (`u16`, `u32`, `u64`, `usize`). -/
@[expose] def isStdlibBytesWidth : IntWidth → Bool
  | .i8 => false
  | .i16 => true
  | .i32 => true
  | .i64 => true
  | .i128 => false
  | .isize => true

/-- Canonical Profile v2 `u8` scalar value for byte `b : UInt8`. Matches the
element representation produced by `execIntToBytes`. -/
@[expose] noncomputable def byteVal (b : UInt8) : Val :=
  .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩

/-- Canonical Profile v2 `[u8; N]` array value for byte list `bs`. -/
@[expose] noncomputable def byteArrayVal (bs : List UInt8) : Val :=
  .array (bs.map byteVal)

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `uN::wrapping_sub(a, b)` over `Nat`:
`(a mod 2^w + (2^w - b mod 2^w)) mod 2^w`. -/
@[expose] noncomputable def specUintWrappingSub (w : IntWidth)
    (a b : Nat) : Nat :=
  Nat.mod (Nat.mod a (uintMod w) + (uintMod w - Nat.mod b (uintMod w)))
    (uintMod w)

/-- Pure specification of `uN::to_ne_bytes` under Profile v2's little-endian
target byte order (`profileV2TargetEndian = .little`). -/
@[expose] noncomputable def specUintToNeBytes (w : IntWidth) (n : Nat) :
    List UInt8 :=
  leBytesOfNat w.byteSize n

/-- Pure specification of `uN::from_ne_bytes` under Profile v2's little-endian
target byte order (`profileV2TargetEndian = .little`). -/
@[expose] noncomputable def specUintFromNeBytes (bs : List UInt8) : Nat :=
  natOfLeBytes bs

/-- Pure specification of `uN::leading_zeros(x)` over `Nat`, matching
`Trusted.MirSemantics.leadingZerosFrom`. -/
@[expose] noncomputable def specUintLeadingZeros (w : IntWidth)
    (n : Nat) : Nat :=
  leadingZerosFrom (Nat.mod n (uintMod w)) w.bitWidth

/-! ### `wrapping_sub` Algebraic Laws -/

/-- `wrapping_sub` always lies strictly below `uintMod w`. -/
theorem specUintWrappingSub_lt_mod (w : IntWidth) (a b : Nat) :
    specUintWrappingSub w a b < uintMod w :=
  nat_mod_lt _ (uintMod_pos w)

/-- When `a < uintMod w` and `b ≤ a`, `wrapping_sub` equals `a - b`. -/
theorem specUintWrappingSub_of_le (w : IntWidth) {a b : Nat}
    (ha : a < uintMod w) (hle : b ≤ a) :
    specUintWrappingSub w a b = a - b := by
  have hb : b < uintMod w := Nat.lt_of_le_of_lt hle ha
  unfold specUintWrappingSub
  rw [nat_mod_eq_of_lt ha, nat_mod_eq_of_lt hb]
  have hSplit : a + (uintMod w - b) = (a - b) + uintMod w := by
    have h1 := congrArg (fun k => k + (uintMod w - b)) (Nat.sub_add_cancel hle)
    rw [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_lt hb)] at h1
    exact h1.symm
  rw [hSplit, nat_add_mod_self_right]
  exact nat_mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le a b) ha)

/-- When `a < b < uintMod w`, `wrapping_sub` wraps around to
`uintMod w - (b - a)`. -/
theorem specUintWrappingSub_of_lt (w : IntWidth) {a b : Nat}
    (hb : b < uintMod w) (hlt : a < b) :
    specUintWrappingSub w a b = uintMod w - (b - a) := by
  have ha : a < uintMod w := Nat.lt_trans hlt hb
  unfold specUintWrappingSub
  rw [nat_mod_eq_of_lt ha, nat_mod_eq_of_lt hb]
  have hDiffPos : 0 < b - a := Nat.sub_pos_of_lt hlt
  have hDiffLeB : b - a ≤ b := Nat.sub_le b a
  have hDiffLtM : b - a < uintMod w := Nat.lt_of_le_of_lt hDiffLeB hb
  have hEq : a + (uintMod w - b) = uintMod w - (b - a) := by
    have hSum : (b - a) + (a + (uintMod w - b)) = uintMod w := by
      rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hlt),
        Nat.add_sub_of_le (Nat.le_of_lt hb)]
    have hSub := congrArg (fun k => k - (b - a)) hSum
    rw [Nat.add_comm (b - a), Nat.add_sub_cancel] at hSub
    exact hSub
  rw [hEq]
  have hResLt : uintMod w - (b - a) < uintMod w :=
    Nat.sub_lt (uintMod_pos w) hDiffPos
  exact nat_mod_eq_of_lt hResLt

/-- `wrapping_sub(a, a) = 0` for every `a : Nat`. -/
theorem specUintWrappingSub_self (w : IntWidth) (a : Nat) :
    specUintWrappingSub w a a = 0 := by
  unfold specUintWrappingSub
  have hLe : Nat.mod a (uintMod w) ≤ uintMod w :=
    Nat.le_of_lt (nat_mod_lt a (uintMod_pos w))
  rw [Nat.add_sub_of_le hLe, nat_mod_self]

/-- `wrapping_sub(a, 0) = a` whenever `a < uintMod w`. -/
theorem specUintWrappingSub_zero (w : IntWidth) {a : Nat}
    (ha : a < uintMod w) :
    specUintWrappingSub w a 0 = a :=
  specUintWrappingSub_of_le w ha (Nat.zero_le a)

/-- `wrapping_sub(0, b) = uintMod w - b` whenever `0 < b < uintMod w`. -/
theorem specUintWrappingSub_zero_left (w : IntWidth) {b : Nat}
    (hPos : 0 < b) (hb : b < uintMod w) :
    specUintWrappingSub w 0 b = uintMod w - b := by
  rw [specUintWrappingSub_of_lt w hb hPos, Nat.sub_zero]

/-! ### `to_ne_bytes` / `from_ne_bytes` Algebraic Laws -/

/-- `to_ne_bytes` always produces exactly `w.byteSize` bytes. -/
theorem specUintToNeBytes_length (w : IntWidth) (n : Nat) :
    (specUintToNeBytes w n).length = w.byteSize :=
  leBytesOfNat_length w.byteSize n

/-- Any `w.byteSize`-byte list decodes strictly below `uintMod w`. -/
theorem specUintFromNeBytes_lt (w : IntWidth) {bs : List UInt8}
    (hLen : bs.length = w.byteSize) :
    specUintFromNeBytes bs < uintMod w := by
  unfold specUintFromNeBytes
  have h := LeBytesBridge.natOfLeBytes_lt bs
  rw [hLen, two_pow_eight_mul_byteSize w] at h
  exact h

/-- Left inverse: `from_ne_bytes (to_ne_bytes x) = x` for every `x < uintMod w`.
-/
theorem specUintFromNeBytes_toNeBytes (w : IntWidth) {x : Nat}
    (hLt : x < uintMod w) :
    specUintFromNeBytes (specUintToNeBytes w x) = x := by
  unfold specUintFromNeBytes specUintToNeBytes
  rw [natOfLeBytes_leBytesOfNat, two_pow_eight_mul_byteSize w]
  exact nat_mod_eq_of_lt hLt

/-- Right inverse: `to_ne_bytes (from_ne_bytes bs) = bs` for every byte list of
length `w.byteSize`. -/
theorem specUintToNeBytes_fromNeBytes (w : IntWidth) {bs : List UInt8}
    (hLen : bs.length = w.byteSize) :
    specUintToNeBytes w (specUintFromNeBytes bs) = bs := by
  unfold specUintToNeBytes specUintFromNeBytes
  rw [← hLen]
  exact leBytesOfNat_natOfLeBytes bs

/-- `to_ne_bytes` is injective on values strictly below `uintMod w`. -/
theorem specUintToNeBytes_injective (w : IntWidth) {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w)
    (h : specUintToNeBytes w a = specUintToNeBytes w b) : a = b := by
  have hDec := congrArg specUintFromNeBytes h
  rw [specUintFromNeBytes_toNeBytes w ha,
    specUintFromNeBytes_toNeBytes w hb] at hDec
  exact hDec

/-- `from_ne_bytes` is injective among `w.byteSize`-byte lists. -/
theorem specUintFromNeBytes_injective (w : IntWidth) {xs ys : List UInt8}
    (hX : xs.length = w.byteSize) (hY : ys.length = w.byteSize)
    (h : specUintFromNeBytes xs = specUintFromNeBytes ys) : xs = ys := by
  have hEnc := congrArg (specUintToNeBytes w) h
  rw [specUintToNeBytes_fromNeBytes w hX,
    specUintToNeBytes_fromNeBytes w hY] at hEnc
  exact hEnc

private theorem leBytesOfNat_zero :
    ∀ n : Nat, leBytesOfNat n 0 = List.replicate n 0
  | 0 => rfl
  | n + 1 => by
    unfold leBytesOfNat List.replicate
    exact congrArg (List.cons 0) (leBytesOfNat_zero n)

/-- `to_ne_bytes 0` is the all-zero byte array of length `w.byteSize`. -/
theorem specUintToNeBytes_zero (w : IntWidth) :
    specUintToNeBytes w 0 = List.replicate w.byteSize 0 :=
  leBytesOfNat_zero w.byteSize

/-- `from_ne_bytes` of `n` zero bytes is `0`. -/
theorem specUintFromNeBytes_replicate_zero :
    ∀ n : Nat, specUintFromNeBytes (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by
    unfold specUintFromNeBytes List.replicate natOfLeBytes
    have ih : natOfLeBytes (List.replicate n 0) = 0 :=
      specUintFromNeBytes_replicate_zero n
    rw [ih]
    rfl

/-! ### `leading_zeros` Algebraic Laws -/

private theorem nat_land_one_eq_one_iff_ge_pow {x k : Nat}
    (hLt : x < Nat.pow 2 (k + 1)) :
    Nat.land (Nat.shiftRight x k) 1 = 1 ↔ Nat.pow 2 k ≤ x := by
  have hSr : Nat.shiftRight x k = Nat.div x (Nat.pow 2 k) :=
    nat_shiftRight_eq_div_pow x k
  rw [hSr]
  have hPowPos : 0 < Nat.pow 2 k := Nat.two_pow_pos k
  have hPowSucc : Nat.pow 2 (k + 1) = Nat.pow 2 k * 2 := Nat.pow_succ 2 k
  have hDivLt2 : Nat.div x (Nat.pow 2 k) < 2 := by
    cases Nat.lt_or_ge (Nat.div x (Nat.pow 2 k)) 2 with
    | inl h => exact h
    | inr hGe =>
      have hMul : Nat.pow 2 k * 2 ≤ Nat.pow 2 k * Nat.div x (Nat.pow 2 k) :=
        Nat.mul_le_mul_left (Nat.pow 2 k) hGe
      have hLe : Nat.pow 2 k * Nat.div x (Nat.pow 2 k) ≤ x := by
        have h0 := Nat.le_add_right (Nat.pow 2 k * Nat.div x (Nat.pow 2 k))
          (Nat.mod x (Nat.pow 2 k))
        rw [nat_div_add_mod] at h0
        exact h0
      rw [hPowSucc] at hLt
      exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hMul hLe) hLt)
  cases hQ : Nat.div x (Nat.pow 2 k) with
  | zero =>
    constructor
    · intro hEq; cases hEq
    · intro hGe
      have hEqMod : x = Nat.mod x (Nat.pow 2 k) := by
        have h0 := (nat_div_add_mod x (Nat.pow 2 k)).symm
        rw [hQ, Nat.mul_zero, Nat.zero_add] at h0
        exact h0
      have hLtPow : x < Nat.pow 2 k := by
        rw [hEqMod]; exact nat_mod_lt x hPowPos
      exact False.elim (Nat.not_lt_of_ge hGe hLtPow)
  | succ q' =>
    cases q' with
    | zero =>
      constructor
      · intro _
        have h0 : Nat.pow 2 k * 1 ≤
            Nat.pow 2 k * Nat.div x (Nat.pow 2 k) + Nat.mod x (Nat.pow 2 k) := by
          rw [hQ]
          exact Nat.le_add_right _ _
        rw [Nat.mul_one, nat_div_add_mod] at h0
        exact h0
      · intro _; rfl
    | succ q'' =>
      rw [hQ] at hDivLt2
      exact False.elim (Nat.not_lt_zero q''
        (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hDivLt2)))

private theorem nat_lt_pow_of_land_one_ne_one {x k : Nat}
    (hLt : x < Nat.pow 2 (k + 1))
    (hBit : Nat.beq (Nat.land (Nat.shiftRight x k) 1) 1 = false) :
    x < Nat.pow 2 k := by
  cases Nat.lt_or_ge x (Nat.pow 2 k) with
  | inl h => exact h
  | inr hGe =>
    have hOne := (nat_land_one_eq_one_iff_ge_pow hLt).mpr hGe
    rw [hOne] at hBit
    cases hBit

/-- `leadingZerosFrom bits n ≤ n` for all `bits, n : Nat`. -/
theorem leadingZerosFrom_le (bits : Nat) :
    ∀ n : Nat, leadingZerosFrom bits n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    unfold leadingZerosFrom
    cases Nat.beq (Nat.land (Nat.shiftRight bits n) 1) 1 with
    | true => exact Nat.zero_le (n + 1)
    | false =>
      rw [Nat.add_comm 1]
      exact Nat.succ_le_succ (leadingZerosFrom_le bits n)

/-- `leading_zeros` is always bounded above by `w.bitWidth`. -/
theorem specUintLeadingZeros_le_bitWidth (w : IntWidth) (x : Nat) :
    specUintLeadingZeros w x ≤ w.bitWidth :=
  leadingZerosFrom_le _ w.bitWidth

/-- `leadingZerosFrom 0 n = n` for all `n : Nat`. -/
theorem leadingZerosFrom_zero : ∀ n : Nat, leadingZerosFrom 0 n = n
  | 0 => rfl
  | n + 1 => by
    unfold leadingZerosFrom
    have hSr0 : Nat.shiftRight 0 n = 0 := by
      rw [nat_shiftRight_eq_div_pow, nat_zero_div]
    rw [hSr0]
    have hLand0 : Nat.land 0 1 = 0 := rfl
    rw [hLand0]
    change 1 + leadingZerosFrom 0 n = n + 1
    rw [leadingZerosFrom_zero n, Nat.add_comm]

/-- `leading_zeros(0) = w.bitWidth`. -/
theorem specUintLeadingZeros_zero (w : IntWidth) :
    specUintLeadingZeros w 0 = w.bitWidth := by
  unfold specUintLeadingZeros
  rw [nat_zero_mod]
  exact leadingZerosFrom_zero w.bitWidth

/-- For any `bits < 2^n`, `leadingZerosFrom bits n = n` iff `bits = 0`. -/
theorem leadingZerosFrom_eq_width_iff :
    ∀ (n bits : Nat), bits < Nat.pow 2 n →
      (leadingZerosFrom bits n = n ↔ bits = 0)
  | 0, bits, hLt => by
    have h0 : bits = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hLt)
    exact ⟨fun _ => h0, fun _ => rfl⟩
  | n + 1, bits, hLt => by
    unfold leadingZerosFrom
    cases hBit : Nat.beq (Nat.land (Nat.shiftRight bits n) 1) 1 with
    | true =>
      constructor
      · intro hEq; cases hEq
      · intro h0
        subst h0
        have hSr0 : Nat.shiftRight 0 n = 0 := by
          rw [nat_shiftRight_eq_div_pow, nat_zero_div]
        rw [hSr0] at hBit
        cases hBit
    | false =>
      have hSub : bits < Nat.pow 2 n :=
        nat_lt_pow_of_land_one_ne_one hLt hBit
      have ih := leadingZerosFrom_eq_width_iff n bits hSub
      constructor
      · intro hEq
        change 1 + leadingZerosFrom bits n = n + 1 at hEq
        rw [Nat.add_comm 1] at hEq
        exact ih.mp (Nat.succ.inj hEq)
      · intro h0
        change 1 + leadingZerosFrom bits n = n + 1
        rw [ih.mpr h0, Nat.add_comm]

private theorem uintMod_eq_pow_bitWidth (w : IntWidth) :
    uintMod w = Nat.pow 2 w.bitWidth := by
  cases w <;> rfl

/-- For `x < uintMod w`, `leading_zeros(x) = w.bitWidth` iff `x = 0`. -/
theorem specUintLeadingZeros_eq_bitWidth_iff (w : IntWidth) {x : Nat}
    (hLt : x < uintMod w) :
    specUintLeadingZeros w x = w.bitWidth ↔ x = 0 := by
  unfold specUintLeadingZeros
  rw [nat_mod_eq_of_lt hLt]
  have hPow : x < Nat.pow 2 w.bitWidth := by
    rw [← uintMod_eq_pow_bitWidth w]; exact hLt
  exact leadingZerosFrom_eq_width_iff w.bitWidth x hPow

private theorem bitWidth_eq_succ_pred (w : IntWidth) :
    w.bitWidth = (w.bitWidth - 1) + 1 := by
  cases w <;> rfl

/-- `leading_zeros(x) = 0` iff the MSB bit `w.bitWidth - 1` of `x` is set. -/
theorem specUintLeadingZeros_eq_zero_iff_msb_bit (w : IntWidth) {x : Nat}
    (hLt : x < uintMod w) :
    specUintLeadingZeros w x = 0 ↔
      Nat.land (Nat.shiftRight x (w.bitWidth - 1)) 1 = 1 := by
  have hSpec : specUintLeadingZeros w x =
      leadingZerosFrom x ((w.bitWidth - 1) + 1) := by
    unfold specUintLeadingZeros
    rw [nat_mod_eq_of_lt hLt, ← bitWidth_eq_succ_pred w]
  rw [hSpec]
  unfold leadingZerosFrom
  cases hBit : Nat.beq (Nat.land (Nat.shiftRight x (w.bitWidth - 1)) 1) 1 with
  | true =>
    exact ⟨fun _ => nat_eq_of_beq hBit, fun _ => rfl⟩
  | false =>
    constructor
    · intro hEq
      change 1 + leadingZerosFrom x (w.bitWidth - 1) = 0 at hEq
      rw [Nat.add_comm 1] at hEq
      cases hEq
    · intro hOne
      rw [hOne] at hBit
      cases hBit

/-- `leading_zeros(x) = 0` iff `2^(w.bitWidth - 1) ≤ x` (MSB set). -/
theorem specUintLeadingZeros_eq_zero_iff_msb (w : IntWidth) {x : Nat}
    (hLt : x < uintMod w) :
    specUintLeadingZeros w x = 0 ↔ Nat.pow 2 (w.bitWidth - 1) ≤ x := by
  rw [specUintLeadingZeros_eq_zero_iff_msb_bit w hLt]
  have hPow : x < Nat.pow 2 ((w.bitWidth - 1) + 1) := by
    rw [← bitWidth_eq_succ_pred w, ← uintMod_eq_pow_bitWidth w]; exact hLt
  exact nat_land_one_eq_one_iff_ge_pow hPow

/-- Every non-zero `x < uintMod w` has `leading_zeros(x) < w.bitWidth`. -/
theorem specUintLeadingZeros_lt_bitWidth_of_pos (w : IntWidth) {x : Nat}
    (hPos : 0 < x) (hLt : x < uintMod w) :
    specUintLeadingZeros w x < w.bitWidth := by
  have hLe := specUintLeadingZeros_le_bitWidth w x
  cases Nat.eq_or_lt_of_le hLe with
  | inl hEq =>
    have h0 := (specUintLeadingZeros_eq_bitWidth_iff w hLt).mp hEq
    subst h0
    cases hPos
  | inr hStrict => exact hStrict

private theorem leadingZerosFrom_one :
    ∀ n : Nat, leadingZerosFrom 1 (n + 1) = n
  | 0 => rfl
  | n + 1 => by
    unfold leadingZerosFrom
    have hPowGe2 : 2 ≤ Nat.pow 2 (n + 1) := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.succ_le_succ (Nat.zero_le n))
      exact h
    have hSr0 : Nat.shiftRight 1 (n + 1) = 0 := by
      rw [nat_shiftRight_eq_div_pow]
      exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hPowGe2)
    rw [hSr0]
    change 1 + leadingZerosFrom 1 (n + 1) = n + 1
    rw [leadingZerosFrom_one n, Nat.add_comm]

/-- `leading_zeros(1) = w.bitWidth - 1` for every `IntWidth`. -/
theorem specUintLeadingZeros_one (w : IntWidth) :
    specUintLeadingZeros w 1 = w.bitWidth - 1 := by
  have h1Lt : 1 < uintMod w := by cases w <;> decide
  have hSpec : specUintLeadingZeros w 1 =
      leadingZerosFrom 1 ((w.bitWidth - 1) + 1) := by
    unfold specUintLeadingZeros
    rw [nat_mod_eq_of_lt h1Lt, ← bitWidth_eq_succ_pred w]
  rw [hSpec]
  exact leadingZerosFrom_one (w.bitWidth - 1)

/-- `leading_zeros(uintMax w) = 0` for every `IntWidth`. -/
theorem specUintLeadingZeros_max (w : IntWidth) :
    specUintLeadingZeros w (uintMax w) = 0 := by
  have hMaxLt : uintMax w < uintMod w := by
    unfold uintMax; exact Nat.sub_lt (uintMod_pos w) Nat.zero_lt_one
  apply (specUintLeadingZeros_eq_zero_iff_msb w hMaxLt).mpr
  unfold uintMax
  have hMod : uintMod w =
      Nat.pow 2 (w.bitWidth - 1) + Nat.pow 2 (w.bitWidth - 1) := by
    have h0 : uintMod w = Nat.pow 2 ((w.bitWidth - 1) + 1) := by
      rw [uintMod_eq_pow_bitWidth w, ← bitWidth_eq_succ_pred w]
    rw [h0, nat_pow_succ, Nat.mul_two]
  have hPos : 1 ≤ Nat.pow 2 (w.bitWidth - 1) := Nat.two_pow_pos (w.bitWidth - 1)
  rw [hMod, Nat.add_sub_assoc hPos]
  exact Nat.le_add_right _ _

/-! ## Pure-MIR Bodies (Zero `CoreCallOp`) -/

/-- Pure-MIR `Body` for `uN::wrapping_sub(self, rhs) -> uN`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : uN`. -/
@[expose] noncomputable def uintWrappingSubBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num::wrapping_sub"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false]
    basicBlocks := [
      -- bb0: _0 = Sub(_1, _2); return
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp .sub (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `u16::to_ne_bytes(self) -> [u8; 2]` (little-endian).
Locals: `_0 : [u8; 2]`, `_1 : u16`, `_2 : u16`, `_3 : u8`, `_4 : u8`. -/
@[expose] noncomputable def u16ToNeBytesBody : Body :=
  { identity := "anneal::stdlib_model::num::u16_to_ne_bytes"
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
            [.copy ⟨3, []⟩, .copy ⟨4, []⟩])
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `u32::to_ne_bytes(self) -> [u8; 4]` (little-endian).
Locals: `_0 : [u8; 4]`, `_1 : u32`, `_2 : u32`, `_3.._6 : u8`. -/
@[expose] noncomputable def u32ToNeBytesBody : Body :=
  { identity := "anneal::stdlib_model::num::u32_to_ne_bytes"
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
            [.copy ⟨3, []⟩, .copy ⟨4, []⟩, .copy ⟨5, []⟩, .copy ⟨6, []⟩])
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for 8-byte unsigned `to_ne_bytes(self) -> [u8; 8]`
(`u64` and 64-bit `usize`, little-endian).
Locals: `_0 : [u8; 8]`, `_1 : uN`, `_2 : uN`, `_3.._10 : u8`. -/
@[expose] noncomputable def uint8ByteToNeBytesBody (w : IntWidth) : Body :=
  { identity := match w with
      | .isize => "anneal::stdlib_model::num::usize_to_ne_bytes"
      | _ => "anneal::stdlib_model::num::u64_to_ne_bytes"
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
            [.copy ⟨3, []⟩, .copy ⟨4, []⟩, .copy ⟨5, []⟩, .copy ⟨6, []⟩,
             .copy ⟨7, []⟩, .copy ⟨8, []⟩, .copy ⟨9, []⟩, .copy ⟨10, []⟩])
        ]
        terminator := .return_ }
    ] }

@[expose] noncomputable def u64ToNeBytesBody : Body :=
  uint8ByteToNeBytesBody .i64

@[expose] noncomputable def usizeToNeBytesBody : Body :=
  uint8ByteToNeBytesBody .isize

/-- Width-dispatched `to_ne_bytes` MIR body for `u16`, `u32`, `u64`, `usize`.
Unsupported widths (`.i8`, `.i128`) default to `u16ToNeBytesBody` for totality
and are excluded by `isStdlibBytesWidth w = true` in `uintToNeBytes_exec`. -/
@[expose] noncomputable def uintToNeBytesBody : IntWidth → Body
  | .i16 => u16ToNeBytesBody
  | .i32 => u32ToNeBytesBody
  | .i64 => u64ToNeBytesBody
  | .isize => usizeToNeBytesBody
  | _ => u16ToNeBytesBody

/-- Pure-MIR `Body` for `u16::from_ne_bytes(bytes: [u8; 2]) -> u16`.
Uses Horner's rule (`(b1 << 8) + b0`).
Locals: `_0 : u16`, `_1 : [u8; 2]`, `_2 : u16`, `_3 : u16`, `_4 : u16`. -/
@[expose] noncomputable def u16FromNeBytesBody : Body :=
  { identity := "anneal::stdlib_model::num::u16_from_ne_bytes"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .i16 false, .array (.int .i8 false) 2,
      .int .i16 false, .int .i16 false, .int .i16 false]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 1 2 false]⟩) (.int .i16 false)),
          .assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 0 2 false]⟩) (.int .i16 false)),
          .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `u32::from_ne_bytes(bytes: [u8; 4]) -> u32`.
Locals: `_0 : u32`, `_1 : [u8; 4]`, `_2 : u32`, `_3 : u32`, `_4 : u32`. -/
@[expose] noncomputable def u32FromNeBytesBody : Body :=
  { identity := "anneal::stdlib_model::num::u32_from_ne_bytes"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .i32 false, .array (.int .i8 false) 4,
      .int .i32 false, .int .i32 false, .int .i32 false]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 3 4 false]⟩) (.int .i32 false)),
          .assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 2 4 false]⟩) (.int .i32 false)),
          .assign ⟨2, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩)),
          .assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 1 4 false]⟩) (.int .i32 false)),
          .assign ⟨2, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩)),
          .assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 0 4 false]⟩) (.int .i32 false)),
          .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for 8-byte unsigned `from_ne_bytes(bytes: [u8; 8]) -> uN`
(`u64` and 64-bit `usize`, little-endian Horner's rule).
Locals: `_0 : uN`, `_1 : [u8; 8]`, `_2 : uN`, `_3 : uN`, `_4 : uN`. -/
@[expose] noncomputable def uint8ByteFromNeBytesBody (w : IntWidth) : Body :=
  { identity := match w with
      | .isize => "anneal::stdlib_model::num::usize_from_ne_bytes"
      | _ => "anneal::stdlib_model::num::u64_from_ne_bytes"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .array (.int .i8 false) 8,
      .int w false, .int w false, .int w false]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 7 8 false]⟩) (.int w false)),
          .assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 6 8 false]⟩) (.int w false)),
          .assign ⟨2, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩)),
          .assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 5 8 false]⟩) (.int w false)),
          .assign ⟨2, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩)),
          .assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 4 8 false]⟩) (.int w false)),
          .assign ⟨2, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩)),
          .assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 3 8 false]⟩) (.int w false)),
          .assign ⟨2, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩)),
          .assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 2 8 false]⟩) (.int w false)),
          .assign ⟨2, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩)),
          .assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 1 8 false]⟩) (.int w false)),
          .assign ⟨2, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩)),
          .assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩)),
          .assign ⟨4, []⟩ (.cast .intToInt
            (.copy ⟨1, [.constantIndex 0 8 false]⟩) (.int w false)),
          .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩))
        ]
        terminator := .return_ }
    ] }

@[expose] noncomputable def u64FromNeBytesBody : Body :=
  uint8ByteFromNeBytesBody .i64

@[expose] noncomputable def usizeFromNeBytesBody : Body :=
  uint8ByteFromNeBytesBody .isize

/-- Width-dispatched `from_ne_bytes` MIR body for `u16`, `u32`, `u64`, `usize`.
Unsupported widths (`.i8`, `.i128`) default to `u16FromNeBytesBody` for totality
and are excluded by `isStdlibBytesWidth w = true` in `uintFromNeBytes_exec`. -/
@[expose] noncomputable def uintFromNeBytesBody : IntWidth → Body
  | .i16 => u16FromNeBytesBody
  | .i32 => u32FromNeBytesBody
  | .i64 => u64FromNeBytesBody
  | .isize => usizeFromNeBytesBody
  | _ => u16FromNeBytesBody

/-- Pure-MIR `Body` for `uN::leading_zeros(self) -> u32`, scanning bits from
MSB (`w.bitWidth - 1`) down to `0` in a 5-block loop without `CoreCallOp`.
Locals: `_0 : u32` (count), `_1 : uN` (input), `_2 : u32` (remaining bits),
`_3 : bool` (`rem == 0`), `_4 : u32` (`idx = rem - 1`), `_5 : uN` (`x >> idx`),
`_6 : uN` (`(x >> idx) & 1`), `_7 : bool` (`masked == 1`),
`_8 : u32` (`count + 1`). -/
@[expose] noncomputable def uintLeadingZerosBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num::leading_zeros"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .i32 false, .int w false, .int .i32 false, .bool,
      .int .i32 false, .int w false, .int w false, .bool, .int .i32 false]
    basicBlocks := [
      -- bb0: _0 = 0u32; _2 = w.bitWidth; goto bb1
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0)⟩)),
          .assign ⟨2, []⟩
            (.use (.constant ⟨.int .i32 false,
              .scalar (BitVec.ofNat 128 w.bitWidth)⟩))
        ]
        terminator := .goto 1 },
      -- bb1: _3 = (_2 == 0u32); switchInt(_3) [0: bb2, _: bb4]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .eq (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 0)⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(0, 2)], otherwise := 4 } },
      -- bb2: _4 = _2 - 1; _5 = _1 >> _4; _6 = _5 & 1; _7 = (_6 == 1);
      --      switchInt(_7) [0: bb3, _: bb4]
      { statements := [
          .assign ⟨4, []⟩ (.binaryOp .sub (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 1)⟩)),
          .assign ⟨5, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩) (.copy ⟨4, []⟩)),
          .assign ⟨6, []⟩ (.binaryOp .bitAnd (.copy ⟨5, []⟩)
            (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 1)⟩)),
          .assign ⟨7, []⟩ (.binaryOp .eq (.copy ⟨6, []⟩)
            (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 1)⟩))
        ]
        terminator := .switchInt (.copy ⟨7, []⟩)
          { branches := [(0, 3)], otherwise := 4 } },
      -- bb3: _8 = _0 + 1; _0 = _8; _2 = _4; goto bb1
      { statements := [
          .assign ⟨8, []⟩ (.binaryOp .add (.copy ⟨0, []⟩)
            (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 1)⟩)),
          .assign ⟨0, []⟩ (.use (.copy ⟨8, []⟩)),
          .assign ⟨2, []⟩ (.use (.copy ⟨4, []⟩))
        ]
        terminator := .goto 1 },
      -- bb4: return
      { statements := []
        terminator := .return_ }
    ] }

/-! ## Shared Operational Helpers -/

private theorem bv128_ofNat_toNat_of_lt {n : Nat} (h : n < Nat.pow 2 128) :
    (BitVec.ofNat 128 n).toNat = n :=
  nat_mod_eq_of_lt h

private theorem mkUint_eq_ofNat_of_lt {w : IntWidth} {n : Nat}
    (h : n < uintMod w) :
    mkUint w n = ⟨w, false, BitVec.ofNat 128 n⟩ := by
  unfold mkUint
  rw [stdlib_truncateBits_ofNat_of_lt h]

private theorem mkUint_toNat_eq {w : IntWidth} {n : Nat}
    (h : n < uintMod w) :
    (mkUint w n).bits.toNat = n := by
  rw [mkUint_eq_ofNat_of_lt h]
  exact bv128_ofNat_toNat_of_lt (Nat.lt_of_lt_of_le h (uintMod_le_pow128 w))

private theorem byteVal_eq_mkUint (b : UInt8) :
    byteVal b = .scalar (mkUint .i8 b.toNat) := by
  have hLt : b.toNat < uintMod .i8 := b.toBitVec.isLt
  unfold byteVal
  rw [mkUint_eq_ofNat_of_lt hLt]

private theorem checkValV2_byteVal (b : UInt8) :
    checkValV2 (byteVal b) (.int .i8 false) = true := by
  rw [byteVal_eq_mkUint]
  exact checkValV2_mkUint .i8 b.toNat

private theorem checkValUniformV2_byteVal :
    ∀ bs : List UInt8,
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
        (bs.map byteVal) = true
  | [] => rfl
  | b :: rest => by
    change checkValV2 (byteVal b) (.int .i8 false) &&
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
        (rest.map byteVal) = true
    rw [checkValV2_byteVal b, checkValUniformV2_byteVal rest]
    rfl

private theorem checkValV2_byteArrayVal {bs : List UInt8} {n : Nat}
    (hLen : bs.length = n) :
    checkValV2 (byteArrayVal bs) (.array (.int .i8 false) n) = true := by
  change (Nat.beq (bs.map byteVal).length n &&
    checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
      (bs.map byteVal)) = true
  rw [list_length_map byteVal bs, hLen, nat_beq_refl n,
    checkValUniformV2_byteVal bs]
  rfl

private theorem stdlib_goto_ok {body : Body} {bb : BasicBlock}
    {b i : Nat} {l : List LocalSlot} {cm : CallerMemory}
    {target : BasicBlockId}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .goto target) :
    evalStepV2 (stdlibProg body) (stdlibState cm b i l) =
      .step (stdlibState cm target 0 l) :=
  evalStepV2_goto (p := stdlibProg body) (body := body) rfl hBB hStmt hEnd hTerm

private theorem stdlib_evalOperandToSlotV2_const_uint {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {w : IntWidth} {k : Nat}
    (hLt : k < uintMod w) :
    evalOperandToSlotV2 bodyLocals locals mem
        (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 k)⟩) =
      .ok (.int w false, some (.scalar (mkUint w k)), locals, mem) := by
  have hTr : truncateBits w (BitVec.ofNat 128 k) = BitVec.ofNat 128 k :=
    stdlib_truncateBits_ofNat_of_lt hLt
  unfold evalOperandToSlotV2 evalConstLit
  dsimp only
  rw [hTr, bv128_bne_self_eq_false, ite_false_of (fun hc => by cases hc),
    mkUint_eq_ofNat_of_lt hLt]

private theorem stdlib_evalPrimitiveOperandV2_const_uint
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {w : IntWidth} {k : Nat} (hLt : k < uintMod w) :
    evalPrimitiveOperandV2 bodyLocals locals mem
        (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 k)⟩) =
      .ok (.scalar (mkUint w k), locals, mem) := by
  unfold evalPrimitiveOperandV2
  rw [stdlib_evalOperandToSlotV2_const_uint hLt]
  dsimp only
  have hPrim : (!isPrimitiveReadableTy (.int w false)) = false := rfl
  rw [hPrim]
  rfl

private theorem stdlib_evalOperandToSlotV2_copy_local_pub
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {lid : Nat} {ty : MirTy} {v : Val}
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
  have hNotSupp : (!isSupportedV2LocalTy ty) = false := by rw [hSupp]; rfl
  rw [hNotSupp]
  rfl

private theorem stdlib_evalOperandToSlotV2_copy_constIdx
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {lid off len : Nat} {elemTy : MirTy} {vs : List Val} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid =
      some (.array elemTy len))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.array vs))))
    (hLen : Nat.beq vs.length len = true)
    (hOff : Nat.blt off len = true)
    (hGet : Trusted.MirSemantics.getElem? vs off = some v) :
    evalOperandToSlotV2 bodyLocals locals mem
        (.copy ⟨lid, [.constantIndex off len false]⟩) =
      .ok (elemTy, some v, locals, mem) := by
  have hNotLen : (!Nat.beq vs.length len) = false := by rw [hLen]; rfl
  have hNotBle : (!Nat.ble len len) = false := by
    rw [(nat_ble_iff len len).mpr (Nat.le_refl len)]; rfl
  have hNotOff : (!Nat.blt off len) = false := by rw [hOff]; rfl
  have hConstOff : constantIndexOffset len off len false = .ok off := by
    unfold constantIndexOffset
    rw [hNotBle, ite_false_of (fun hc => by cases hc),
      ite_false_of (fun hc => by cases hc),
      hNotOff, ite_false_of (fun hc => by cases hc)]
  have hProj : projectValFieldV2 (.array elemTy len) (.array vs)
      [.constantIndex off len false] = .ok (elemTy, v) := by
    unfold projectValFieldV2 projectOneElemV2
    dsimp only
    rw [hNotLen, ite_false_of (fun hc => by cases hc), hConstOff]
    dsimp only
    rw [hGet]
    rfl
  unfold evalOperandToSlotV2 readPlaceV2
  dsimp only
  rw [hTy, hSlot]
  dsimp only [resolveIndexProjsV2, consResolvedProjV2]
  rw [hProj]
  rfl

private theorem stdlib_evalRvalueV2_cast_intToInt_ok
    {bodyLocals : List MirTy} {locals locals1 : List LocalSlot}
    {mem mem1 : MemoryState} {srcTy dstTy : MirTy}
    {opnd : Operand} {srcV resV : Val}
    (hOp : evalOperandToSlotV2 bodyLocals locals mem opnd =
      .ok (srcTy, some srcV, locals1, mem1))
    (hIntLike : isIntLikeTy srcTy = true)
    (hDst : MirTy.beq dstTy dstTy = true)
    (hCast : evalIntToIntCast srcV dstTy = .ok resV) :
    evalRvalueV2 bodyLocals locals mem dstTy (.cast .intToInt opnd dstTy) =
      .ok (resV, locals1, mem1) := by
  unfold evalRvalueV2
  dsimp only
  rw [hOp]
  dsimp only
  have hBad : (!isIntLikeTy srcTy || !MirTy.beq dstTy dstTy) = false := by
    rw [hIntLike, hDst]; rfl
  rw [hBad, ite_false_of (fun hc => by cases hc), hCast]

private theorem evalBinOp_eq_uint {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hbW : b.width = w) (hbS : b.signed = false) :
    evalBinOp .eq (.scalar a) (.scalar b) =
      .ok (.bool (Nat.beq (uintVal a) (uintVal b))) := by
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      unfold evalBinOp BinOp.isShift
      dsimp only
      rw [stdlib_intWidth_beq_refl w,
        ite_false_of (fun hc => by cases hc),
        ite_false_of (fun hc => by cases hc)]
      change Except.ok (Val.bool
        (Int.ofNat (uintVal ⟨w, false, ba⟩) ==
          Int.ofNat (uintVal ⟨w, false, bb⟩))) = _
      cases hEq : Nat.beq (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩) with
      | true =>
        rw [nat_eq_of_beq hEq, beq_self_eq_true]
      | false =>
        have hNe : (Int.ofNat (uintVal ⟨w, false, ba⟩) ==
            Int.ofNat (uintVal ⟨w, false, bb⟩)) = false := by
          cases hI : (Int.ofNat (uintVal ⟨w, false, ba⟩) ==
              Int.ofNat (uintVal ⟨w, false, bb⟩)) with
          | false => rfl
          | true =>
            have hNat : uintVal ⟨w, false, ba⟩ = uintVal ⟨w, false, bb⟩ :=
              Int.ofNat.inj (eq_of_beq hI)
            rw [hNat, nat_beq_refl] at hEq
            cases hEq
        rw [hNe]

/-! ## Operational Proof 1: `wrapping_sub` (`u32`, `u64`, `usize`) -/

private theorem evalBinOp_sub_uint {w : IntWidth} {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    evalBinOp .sub (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (specUintWrappingSub w (uintVal a)
        (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haWf hbW hbS hbWf
      subst wa; subst wb; subst sa; subst sb
      have hTrA : truncateBits w ba = ba := eq_of_beq haWf
      have hTrB : truncateBits w bb = bb := eq_of_beq hbWf
      have hNatA : ba.toNat = uintVal ⟨w, false, ba⟩ := by
        unfold uintVal; rw [hTrA]
      have hNatB : bb.toNat = uintVal ⟨w, false, bb⟩ := by
        unfold uintVal; rw [hTrB]
      have hLtA : ba.toNat < uintMod w := by
        rw [hNatA]; exact uintVal_lt_uintMod ⟨w, false, ba⟩
      have hLtB : bb.toNat < uintMod w := by
        rw [hNatB]; exact uintVal_lt_uintMod ⟨w, false, bb⟩
      rw [evalBinOp_sub_unsigned_eq w hLtA hLtB]
      have hSpec : specUintWrappingSub w (uintVal ⟨w, false, ba⟩)
          (uintVal ⟨w, false, bb⟩) =
          Nat.mod (ba.toNat + (uintMod w - bb.toNat)) (uintMod w) := by
        unfold specUintWrappingSub
        rw [← hNatA, ← hNatB, nat_mod_eq_of_lt hLtA, nat_mod_eq_of_lt hLtB]
      rw [hSpec, mkUint_eq_ofNat_of_lt (nat_mod_lt _ (uintMod_pos w))]

/-- `uN::wrapping_sub` executes cleanly in Profile v2 for any `IntWidth`,
preserves caller memory, and returns
`mkUint w (specUintWrappingSub w (uintVal a) (uintVal b))`. -/
theorem uintWrappingSub_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintWrappingSubBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintWrappingSub w (uintVal a) (uintVal b)))) := by
  have hInit : initStateV2 (stdlibProg (uintWrappingSubBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
        [.int w false, .int w false] = true := by
      change (checkVal (.scalar a) (.int w false) &&
        (checkVal (.scalar b) (.int w false) && true)) = true
      rw [hA, hB]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let resSv := mkUint w (specUintWrappingSub w (uintVal a) (uintVal b))
  have hResChk : checkValV2 (.scalar resSv) (.int w false) = true :=
    checkValV2_mkUint w _
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
     .immediate (some (.scalar b))])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none,
                .immediate (some (.scalar a)), .immediate (some (.scalar b))])
        (v := .scalar resSv)
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (evalBinOp_sub_uint hA hB))
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
  apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

theorem u32_wrappingSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintWrappingSubBody .i32)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .i32
        (specUintWrappingSub .i32 (uintVal a) (uintVal b)))) :=
  uintWrappingSub_exec .i32 cm a b hCM hA hB

theorem u64_wrappingSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintWrappingSubBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .i64
        (specUintWrappingSub .i64 (uintVal a) (uintVal b)))) :=
  uintWrappingSub_exec .i64 cm a b hCM hA hB

theorem usize_wrappingSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true) :
    PureStdlibResultV2 (uintWrappingSubBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .isize
        (specUintWrappingSub .isize (uintVal a) (uintVal b)))) :=
  uintWrappingSub_exec .isize cm a b hCM hA hB

/-! ## Operational Proof 2: `to_ne_bytes` & `from_ne_bytes` -/

private theorem uint8_ofNat_mod_toNat (n : Nat) :
    (UInt8.ofNat (Nat.mod n 256)).toNat = Nat.mod n 256 := by
  change Nat.mod (Nat.mod n 256) 256 = Nat.mod n 256
  exact nat_mod_eq_of_lt (nat_mod_lt n (by decide))

private theorem evalCast_uint_to_u8 {w : IntWidth} {a : ScalarVal}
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
    rw [uint8_ofNat_mod_toNat]
    rfl

private theorem evalBinOp_shr_uint_const {w : IntWidth} {a : ScalarVal}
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
    have hKNat : (mkUint .i32 k).bits.toNat = k := mkUint_toNat_eq hk32
    have hKLt : (mkUint .i32 k).bits.toNat < uintMod .i32 := by
      rw [hKNat]; exact hk32
    rw [mkUint_eq_ofNat_of_lt hk32] at hKNat hKLt
    rw [mkUint_eq_ofNat_of_lt hk32]
    rw [evalBinOp_shr_unsigned_eq w .i32 hLt hKLt, hNat, hKNat,
      nat_mod_eq_of_lt hkW, nat_shiftRight_eq_div_pow]
    have hDivLt : Nat.div (uintVal ⟨w, false, ba⟩) (Nat.pow 2 k) < uintMod w :=
      Nat.lt_of_le_of_lt (nat_div_le_self _ _) (uintVal_lt_uintMod ⟨w, false, ba⟩)
    rw [mkUint_eq_ofNat_of_lt hDivLt]

private theorem nat_div_pow_shift (v k : Nat) :
    Nat.div (Nat.div v (Nat.pow 2 k)) 256 = Nat.div v (Nat.pow 2 (k + 8)) := by
  rw [nat_div_div_eq_div_mul]
  have hPow : Nat.pow 2 (k + 8) = Nat.pow 2 k * 256 := by
    change Nat.pow 2 (k + 8) = Nat.pow 2 k * Nat.pow 2 8
    exact nat_pow_add 2 k 8
  rw [hPow]

private theorem leBytesOfNat_2_eq (v : Nat) :
    leBytesOfNat 2 v =
      [UInt8.ofNat (Nat.mod v 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 8)) 256)] := rfl

private theorem leBytesOfNat_4_eq (v : Nat) :
    leBytesOfNat 4 v =
      [UInt8.ofNat (Nat.mod v 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 8)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 16)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 24)) 256)] := by
  dsimp only [leBytesOfNat]
  rw [show Nat.div v 256 = Nat.div v (Nat.pow 2 8) from rfl,
    nat_div_pow_shift v 8, nat_div_pow_shift v 16]

private theorem leBytesOfNat_8_eq (v : Nat) :
    leBytesOfNat 8 v =
      [UInt8.ofNat (Nat.mod v 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 8)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 16)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 24)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 32)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 40)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 48)) 256),
       UInt8.ofNat (Nat.mod (Nat.div v (Nat.pow 2 56)) 256)] := by
  dsimp only [leBytesOfNat]
  rw [show Nat.div v 256 = Nat.div v (Nat.pow 2 8) from rfl,
    nat_div_pow_shift v 8, nat_div_pow_shift v 16, nat_div_pow_shift v 24,
    nat_div_pow_shift v 32, nat_div_pow_shift v 40, nat_div_pow_shift v 48]

/-- Two-statement byte-extraction step (`_2 = _1 >> k; _dst = _2 as u8`) for
`to_ne_bytes` bodies. -/
private theorem toNeBytes_extract_step {body : Body} {bb : BasicBlock}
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
    (hRest : RunsV2 (stdlibProg body) post (stdlibState cm 0 (i + 2) locs2))
    (hVt : body.vtables = [] := by rfl) :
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
    have hc := evalCast_uint_to_u8 (w := w) (a := qSv) hQChk
    rw [hQVal] at hc
    exact hc
  apply runsV2_step (s' := stdlibState cm 0 (i + 1) locs1)
  · exact stdlib_assign_local_ok hBB hS0 (by unfold placeStaticTyV2; rw [hTy2])
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local hTy1 hL1
          (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_const_uint hk32)
        (evalBinOp_shr_uint_const hA hkW hk32))
      (stdlib_writePlaceDestV2_local_imm hQChk hL2 hSet1) rfl hVt
  apply runsV2_step (s' := stdlibState cm 0 (i + 2) locs2)
  · exact stdlib_assign_local_ok hBB hS1
      (by unfold placeStaticTyV2; rw [hTyDst])
      (stdlib_evalRvalueV2_cast_intToInt_ok
        (stdlib_evalOperandToSlotV2_copy_local_pub hTy2 hL1_2
          (by cases w <;> rfl))
        (by cases w <;> rfl) rfl hCast)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_byteVal _) hL1_dst hSet2)
      rfl hVt
  exact hRest

private theorem stdlib_evalRvalueV2_aggregateArray_u8_ok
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

/-- `u16::to_ne_bytes` executes cleanly in Profile v2, preserves caller memory,
and returns `byteArrayVal (specUintToNeBytes .i16 (uintVal a))`. -/
theorem u16_toNeBytes_exec (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i16 false) = true) :
    PureStdlibResultV2 u16ToNeBytesBody
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specUintToNeBytes .i16 (uintVal a))) := by
  have hInit : initStateV2 (stdlibProg u16ToNeBytesBody)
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
  have hSpecEq : byteArrayVal (specUintToNeBytes .i16 (uintVal a)) =
      .array [byteVal b0, byteVal b1] := by
    unfold byteArrayVal specUintToNeBytes
    dsimp only [IntWidth.byteSize]
    rw [leBytesOfNat_2_eq]
    rfl
  rw [hSpecEq]
  -- stmt 0: _3 = _1 as u8
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)), .immediate none,
     .immediate (some (byteVal b0)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_cast_intToInt_ok
        (stdlib_evalOperandToSlotV2_copy_local_pub rfl rfl rfl)
        rfl rfl (evalCast_uint_to_u8 hA))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_byteVal b0) rfl rfl) rfl
  -- stmts 1-2: _2 = _1 >> 8; _4 = _2 as u8
  refine toNeBytes_extract_step (w := .i16) (i := 1) (dst := 4) (k := 8)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by decide) (by decide) ?_
  -- stmt 3: _0 = [_3, _4]
  have hArrChk : checkValV2 (.array [byteVal b0, byteVal b1])
      (.array (.int .i8 false) 2) = true :=
    checkValV2_byteArrayVal (bs := [b0, b1]) rfl
  have hAgg := stdlib_evalRvalueV2_aggregateArray_u8_ok
    (bodyLocals := u16ToNeBytesBody.locals)
    (locals := [.immediate none, .immediate (some (.scalar a)),
      .immediate (some (.scalar q1)), .immediate (some (byteVal b0)),
      .immediate (some (byteVal b1))])
    (mem := entryMemoryWithCaller cm) (n := 2)
    (elems := [.copy ⟨3, []⟩, .copy ⟨4, []⟩]) (bs := [b0, b1])
    rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 0 4
    [.immediate (some (.array [byteVal b0, byteVal b1])),
     .immediate (some (.scalar a)), .immediate (some (.scalar q1)),
     .immediate (some (byteVal b0)), .immediate (some (byteVal b1))])
  · exact stdlib_assign_local_ok rfl rfl rfl hAgg
      (stdlib_writePlaceDestV2_local_imm hArrChk rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨.array [byteVal b0, byteVal b1], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- `u32::to_ne_bytes` executes cleanly in Profile v2, preserves caller memory,
and returns `byteArrayVal (specUintToNeBytes .i32 (uintVal a))`. -/
theorem u32_toNeBytes_exec (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true) :
    PureStdlibResultV2 u32ToNeBytesBody
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specUintToNeBytes .i32 (uintVal a))) := by
  have hInit : initStateV2 (stdlibProg u32ToNeBytesBody)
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
  have hSpecEq : byteArrayVal (specUintToNeBytes .i32 (uintVal a)) =
      .array [byteVal b0, byteVal b1, byteVal b2, byteVal b3] := by
    unfold byteArrayVal specUintToNeBytes
    dsimp only [IntWidth.byteSize]
    rw [leBytesOfNat_4_eq]
    rfl
  rw [hSpecEq]
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)), .immediate none,
     .immediate (some (byteVal b0)), .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_cast_intToInt_ok
        (stdlib_evalOperandToSlotV2_copy_local_pub rfl rfl rfl)
        rfl rfl (evalCast_uint_to_u8 hA))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_byteVal b0) rfl rfl) rfl
  refine toNeBytes_extract_step (w := .i32) (i := 1) (dst := 4) (k := 8)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by decide) (by decide) ?_
  refine toNeBytes_extract_step (w := .i32) (i := 3) (dst := 5) (k := 16)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by decide) (by decide) ?_
  refine toNeBytes_extract_step (w := .i32) (i := 5) (dst := 6) (k := 24)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by decide) (by decide) ?_
  have hArrChk : checkValV2 (.array [byteVal b0, byteVal b1, byteVal b2, byteVal b3])
      (.array (.int .i8 false) 4) = true :=
    checkValV2_byteArrayVal (bs := [b0, b1, b2, b3]) rfl
  have hAgg := stdlib_evalRvalueV2_aggregateArray_u8_ok
    (bodyLocals := u32ToNeBytesBody.locals)
    (locals := [.immediate none, .immediate (some (.scalar a)),
      .immediate (some (.scalar q3)), .immediate (some (byteVal b0)),
      .immediate (some (byteVal b1)), .immediate (some (byteVal b2)),
      .immediate (some (byteVal b3))])
    (mem := entryMemoryWithCaller cm) (n := 4)
    (elems := [.copy ⟨3, []⟩, .copy ⟨4, []⟩, .copy ⟨5, []⟩, .copy ⟨6, []⟩])
    (bs := [b0, b1, b2, b3])
    rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 0 8
    [.immediate (some (.array [byteVal b0, byteVal b1, byteVal b2, byteVal b3])),
     .immediate (some (.scalar a)), .immediate (some (.scalar q3)),
     .immediate (some (byteVal b0)), .immediate (some (byteVal b1)),
     .immediate (some (byteVal b2)), .immediate (some (byteVal b3))])
  · exact stdlib_assign_local_ok rfl rfl rfl hAgg
      (stdlib_writePlaceDestV2_local_imm hArrChk rfl rfl) rfl
  apply runsV2_done
      (out := .returned ⟨.array [byteVal b0, byteVal b1, byteVal b2, byteVal b3], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

private theorem uint8Byte_toNeBytes_exec {w : IntWidth}
    (hw : w = .i64 ∨ w = .isize) (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    PureStdlibResultV2 (uint8ByteToNeBytesBody w)
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specUintToNeBytes w (uintVal a))) := by
  have hByteSize : w.byteSize = 8 := by cases hw with | inl h => subst h; rfl | inr h => subst h; rfl
  have hBitW : w.bitWidth = 64 := by cases hw with | inl h => subst h; rfl | inr h => subst h; rfl
  have hInit : initStateV2 (stdlibProg (uint8ByteToNeBytesBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)), .immediate none,
         .immediate none, .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none, .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a] [.int w false] = true := by
      change (checkVal (.scalar a) (.int w false) && true) = true
      rw [hA]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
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
  let outArr := Val.array [byteVal b0, byteVal b1, byteVal b2, byteVal b3,
    byteVal b4, byteVal b5, byteVal b6, byteVal b7]
  have hSpecEq : byteArrayVal (specUintToNeBytes w (uintVal a)) = outArr := by
    unfold byteArrayVal specUintToNeBytes
    rw [hByteSize, leBytesOfNat_8_eq]
    rfl
  rw [hSpecEq]
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)), .immediate none,
     .immediate (some (byteVal b0)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_cast_intToInt_ok
        (stdlib_evalOperandToSlotV2_copy_local_pub rfl rfl (by cases w <;> rfl))
        (by cases w <;> rfl) rfl (evalCast_uint_to_u8 hA))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_byteVal b0) rfl rfl) rfl
  refine toNeBytes_extract_step (w := w) (i := 1) (dst := 4) (k := 8)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBitW]; decide) (by decide) ?_
  refine toNeBytes_extract_step (w := w) (i := 3) (dst := 5) (k := 16)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBitW]; decide) (by decide) ?_
  refine toNeBytes_extract_step (w := w) (i := 5) (dst := 6) (k := 24)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBitW]; decide) (by decide) ?_
  refine toNeBytes_extract_step (w := w) (i := 7) (dst := 7) (k := 32)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBitW]; decide) (by decide) ?_
  refine toNeBytes_extract_step (w := w) (i := 9) (dst := 8) (k := 40)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBitW]; decide) (by decide) ?_
  refine toNeBytes_extract_step (w := w) (i := 11) (dst := 9) (k := 48)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBitW]; decide) (by decide) ?_
  refine toNeBytes_extract_step (w := w) (i := 13) (dst := 10) (k := 56)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hA
    (by rw [hBitW]; decide) (by decide) ?_
  have hArrChk : checkValV2 outArr (.array (.int .i8 false) 8) = true :=
    checkValV2_byteArrayVal (bs := [b0, b1, b2, b3, b4, b5, b6, b7]) rfl
  have hAgg := stdlib_evalRvalueV2_aggregateArray_u8_ok
    (bodyLocals := (uint8ByteToNeBytesBody w).locals)
    (locals := [.immediate none, .immediate (some (.scalar a)),
      .immediate (some (.scalar q7)), .immediate (some (byteVal b0)),
      .immediate (some (byteVal b1)), .immediate (some (byteVal b2)),
      .immediate (some (byteVal b3)), .immediate (some (byteVal b4)),
      .immediate (some (byteVal b5)), .immediate (some (byteVal b6)),
      .immediate (some (byteVal b7))])
    (mem := entryMemoryWithCaller cm) (n := 8)
    (elems := [.copy ⟨3, []⟩, .copy ⟨4, []⟩, .copy ⟨5, []⟩, .copy ⟨6, []⟩,
      .copy ⟨7, []⟩, .copy ⟨8, []⟩, .copy ⟨9, []⟩, .copy ⟨10, []⟩])
    (bs := [b0, b1, b2, b3, b4, b5, b6, b7])
    rfl rfl rfl
  apply runsV2_step (s' := stdlibState cm 0 16
    [.immediate (some outArr), .immediate (some (.scalar a)),
     .immediate (some (.scalar q7)), .immediate (some (byteVal b0)),
     .immediate (some (byteVal b1)), .immediate (some (byteVal b2)),
     .immediate (some (byteVal b3)), .immediate (some (byteVal b4)),
     .immediate (some (byteVal b5)), .immediate (some (byteVal b6)),
     .immediate (some (byteVal b7))])
  · exact stdlib_assign_local_ok rfl rfl rfl hAgg
      (stdlib_writePlaceDestV2_local_imm hArrChk rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨outArr, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

theorem u64_toNeBytes_exec (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true) :
    PureStdlibResultV2 u64ToNeBytesBody
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specUintToNeBytes .i64 (uintVal a))) :=
  uint8Byte_toNeBytes_exec (Or.inl rfl) cm a hCM hA

theorem usize_toNeBytes_exec (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true) :
    PureStdlibResultV2 usizeToNeBytesBody
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specUintToNeBytes .isize (uintVal a))) :=
  uint8Byte_toNeBytes_exec (Or.inr rfl) cm a hCM hA

/-- Width-parametric `to_ne_bytes` operational contract for
`u16`, `u32`, `u64`, and `usize`. -/
theorem uintToNeBytes_exec (w : IntWidth) (hw : isStdlibBytesWidth w = true)
    (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    PureStdlibResultV2 (uintToNeBytesBody w)
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specUintToNeBytes w (uintVal a))) := by
  cases w with
  | i16 => exact u16_toNeBytes_exec cm a hCM hA
  | i32 => exact u32_toNeBytes_exec cm a hCM hA
  | i64 => exact u64_toNeBytes_exec cm a hCM hA
  | isize => exact usize_toNeBytes_exec cm a hCM hA
  | i8 | i128 => cases hw

/-! ### `from_ne_bytes` Operational Proofs (Horner Steps) -/

private theorem evalCast_u8_to_uint {w : IntWidth}
    (hw : 256 ≤ uintMod w) (b : UInt8) :
    evalIntToIntCast (byteVal b) (.int w false) =
      .ok (.scalar (mkUint w b.toNat)) := by
  unfold byteVal
  have hBLt256 : b.toNat < 256 := b.toBitVec.isLt
  have hBLtW : b.toNat < uintMod w := Nat.lt_of_lt_of_le hBLt256 hw
  have hBLt128 : b.toNat < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hBLtW (uintMod_le_pow128 w)
  rw [evalIntToIntCast_unsigned .i8 w false (BitVec.ofNat 128 b.toNat),
    bv128_ofNat_toNat_of_lt hBLt128,
    nat_mod_eq_of_lt (b := intWidthModulus .i8) hBLt256,
    nat_mod_eq_of_lt hBLtW, mkUint_eq_ofNat_of_lt hBLtW]

private theorem evalBinOp_shl8_uint {w : IntWidth}
    (hw : 8 < w.bitWidth) {acc : Nat}
    (hAcc : acc < uintMod w) (hProd : 256 * acc < uintMod w) :
    evalBinOp .shl (.scalar (mkUint w acc)) (.scalar (mkUint .i32 8)) =
      .ok (.scalar (mkUint w (256 * acc))) := by
  have h8Lt32 : (8 : Nat) < uintMod .i32 := by decide
  have hAccNat : (mkUint w acc).bits.toNat = acc := mkUint_toNat_eq hAcc
  have h8Nat : (mkUint .i32 8).bits.toNat = 8 := mkUint_toNat_eq h8Lt32
  have hAccLt : (mkUint w acc).bits.toNat < uintMod w := by
    rw [hAccNat]; exact hAcc
  have h8Lt : (mkUint .i32 8).bits.toNat < uintMod .i32 := by
    rw [h8Nat]; exact h8Lt32
  rw [mkUint_eq_ofNat_of_lt hAcc] at hAccNat hAccLt
  rw [mkUint_eq_ofNat_of_lt hAcc]
  rw [mkUint_eq_ofNat_of_lt h8Lt32] at h8Nat h8Lt
  rw [mkUint_eq_ofNat_of_lt h8Lt32]
  rw [evalBinOp_shl_unsigned_eq w .i32 hAccLt h8Lt, hAccNat, h8Nat,
    nat_mod_eq_of_lt hw, nat_shiftLeft_eq acc 8]
  have hMul : acc * Nat.pow 2 8 = 256 * acc := by
    change acc * 256 = 256 * acc; exact Nat.mul_comm acc 256
  rw [hMul, nat_mod_eq_of_lt hProd, mkUint_eq_ofNat_of_lt hProd]

private theorem evalBinOp_add_uint_no_ovf {w : IntWidth} {x y : Nat}
    (hx : x < uintMod w) (hy : y < uintMod w) (hSum : x + y < uintMod w) :
    evalBinOp .add (.scalar (mkUint w x)) (.scalar (mkUint w y)) =
      .ok (.scalar (mkUint w (y + x))) := by
  have hXNat : (mkUint w x).bits.toNat = x := mkUint_toNat_eq hx
  have hYNat : (mkUint w y).bits.toNat = y := mkUint_toNat_eq hy
  have hXLt : (mkUint w x).bits.toNat < uintMod w := by rw [hXNat]; exact hx
  have hYLt : (mkUint w y).bits.toNat < uintMod w := by rw [hYNat]; exact hy
  rw [mkUint_eq_ofNat_of_lt hx] at hXNat hXLt
  rw [mkUint_eq_ofNat_of_lt hx]
  rw [mkUint_eq_ofNat_of_lt hy] at hYNat hYLt
  rw [mkUint_eq_ofNat_of_lt hy]
  rw [evalBinOp_add_unsigned_eq w hXLt hYLt, hXNat, hYNat,
    nat_mod_eq_of_lt hSum, Nat.add_comm x y]
  have hSum' : y + x < uintMod w := by rw [Nat.add_comm]; exact hSum
  rw [mkUint_eq_ofNat_of_lt hSum']

/-- Three-statement Horner step
(`_3 = _2 << 8; _4 = _1[idx] as w; _dst = _3 + _4`)
updating `acc` to `b.toNat + 256 * acc`. -/
private theorem horner_step_runs {body : Body} {bb : BasicBlock}
    {w : IntWidth} {cm : CallerMemory} {stIdx idx len dst : Nat}
    {vs : List Val} {b : UInt8} {acc : Nat}
    {o0 o3 o4 : Option Val} {post : TerminalOut → Prop}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks 0 = some bb)
    (hS0 : Trusted.MirSemantics.getElem? bb.statements stIdx =
      some (.assign ⟨3, []⟩ (.binaryOp .shl (.copy ⟨2, []⟩)
        (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 8)⟩))))
    (hS1 : Trusted.MirSemantics.getElem? bb.statements (stIdx + 1) =
      some (.assign ⟨4, []⟩ (.cast .intToInt
        (.copy ⟨1, [.constantIndex idx len false]⟩) (.int w false))))
    (hS2 : Trusted.MirSemantics.getElem? bb.statements (stIdx + 2) =
      some (.assign ⟨dst, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨4, []⟩))))
    (hLocs : body.locals = [.int w false, .array (.int .i8 false) len,
      .int w false, .int w false, .int w false])
    (hLen : Nat.beq vs.length len = true)
    (hIdx : Nat.blt idx len = true)
    (hGet : Trusted.MirSemantics.getElem? vs idx = some (byteVal b))
    (hW8 : 8 < w.bitWidth) (hW256 : 256 ≤ uintMod w)
    (hAcc : acc < uintMod w)
    (hStepLt : b.toNat + 256 * acc < uintMod w)
    (hDst : (dst = 2 ∧
      RunsV2 (stdlibProg body) post (stdlibState cm 0 (stIdx + 3)
        [.immediate o0, .immediate (some (.array vs)),
         .immediate (some (.scalar (mkUint w (b.toNat + 256 * acc)))),
         .immediate (some (.scalar (mkUint w (256 * acc)))),
         .immediate (some (.scalar (mkUint w b.toNat)))])) ∨
     (dst = 0 ∧
      RunsV2 (stdlibProg body) post (stdlibState cm 0 (stIdx + 3)
        [.immediate (some (.scalar (mkUint w (b.toNat + 256 * acc)))),
         .immediate (some (.array vs)),
         .immediate (some (.scalar (mkUint w acc))),
         .immediate (some (.scalar (mkUint w (256 * acc)))),
         .immediate (some (.scalar (mkUint w b.toNat)))])))
    (hVt : body.vtables = [] := by rfl) :
    RunsV2 (stdlibProg body) post (stdlibState cm 0 stIdx
      [.immediate o0, .immediate (some (.array vs)),
       .immediate (some (.scalar (mkUint w acc))),
       .immediate o3, .immediate o4]) := by
  have hProdLt : 256 * acc < uintMod w :=
    Nat.lt_of_le_of_lt (Nat.le_add_left (256 * acc) b.toNat) hStepLt
  have hBLt : b.toNat < uintMod w := Nat.lt_of_lt_of_le b.toBitVec.isLt hW256
  have hSumLt : 256 * acc + b.toNat < uintMod w := by
    rw [Nat.add_comm]; exact hStepLt
  have h8Lt32 : (8 : Nat) < uintMod .i32 := by decide
  apply runsV2_step (s' := stdlibState cm 0 (stIdx + 1)
    [.immediate o0, .immediate (some (.array vs)),
     .immediate (some (.scalar (mkUint w acc))),
     .immediate (some (.scalar (mkUint w (256 * acc)))), .immediate o4])
  · exact stdlib_assign_local_ok hBB hS0
      (by unfold placeStaticTyV2; rw [hLocs]; rfl)
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          (by rw [hLocs]; rfl) rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_const_uint h8Lt32)
        (evalBinOp_shl8_uint hW8 hAcc hProdLt))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl hVt
  apply runsV2_step (s' := stdlibState cm 0 (stIdx + 2)
    [.immediate o0, .immediate (some (.array vs)),
     .immediate (some (.scalar (mkUint w acc))),
     .immediate (some (.scalar (mkUint w (256 * acc)))),
     .immediate (some (.scalar (mkUint w b.toNat)))])
  · exact stdlib_assign_local_ok hBB hS1
      (by unfold placeStaticTyV2; rw [hLocs]; rfl)
      (stdlib_evalRvalueV2_cast_intToInt_ok
        (stdlib_evalOperandToSlotV2_copy_constIdx
          (by rw [hLocs]; rfl) rfl hLen hIdx hGet)
        rfl (mirTy_int_beq_refl w false) (evalCast_u8_to_uint hW256 b))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl hVt
  cases hDst with
  | inl h2 =>
    let ⟨hEq, hRest⟩ := h2
    subst hEq
    apply runsV2_step (s' := stdlibState cm 0 (stIdx + 3)
      [.immediate o0, .immediate (some (.array vs)),
       .immediate (some (.scalar (mkUint w (b.toNat + 256 * acc)))),
       .immediate (some (.scalar (mkUint w (256 * acc)))),
       .immediate (some (.scalar (mkUint w b.toNat)))])
    · exact stdlib_assign_local_ok hBB hS2
        (by unfold placeStaticTyV2; rw [hLocs]; rfl)
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            (by rw [hLocs]; rfl) rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            (by rw [hLocs]; rfl) rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (evalBinOp_add_uint_no_ovf hProdLt hBLt hSumLt))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl hVt
    exact hRest
  | inr h0 =>
    let ⟨hEq, hRest⟩ := h0
    subst hEq
    apply runsV2_step (s' := stdlibState cm 0 (stIdx + 3)
      [.immediate (some (.scalar (mkUint w (b.toNat + 256 * acc)))),
       .immediate (some (.array vs)),
       .immediate (some (.scalar (mkUint w acc))),
       .immediate (some (.scalar (mkUint w (256 * acc)))),
       .immediate (some (.scalar (mkUint w b.toNat)))])
    · exact stdlib_assign_local_ok hBB hS2
        (by unfold placeStaticTyV2; rw [hLocs]; rfl)
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            (by rw [hLocs]; rfl) rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            (by rw [hLocs]; rfl) rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (evalBinOp_add_uint_no_ovf hProdLt hBLt hSumLt))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl hVt
    exact hRest

private theorem natOfLeBytes_tail_lt (bs : List UInt8) (w : IntWidth)
    (hLen : bs.length ≤ w.byteSize) :
    natOfLeBytes bs < uintMod w := by
  have h1 := LeBytesBridge.natOfLeBytes_lt bs
  have h2 : Nat.pow 2 (8 * bs.length) ≤ Nat.pow 2 (8 * w.byteSize) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 hLen)
  rw [two_pow_eight_mul_byteSize w] at h2
  exact Nat.lt_of_lt_of_le h1 h2

private theorem natOfLeBytes_cons_eq (b : UInt8) (rest : List UInt8) :
    natOfLeBytes (b :: rest) = b.toNat + 256 * natOfLeBytes rest := rfl

private theorem natOfLeBytes_singleton_eq (b : UInt8) :
    natOfLeBytes [b] = b.toNat := by
  dsimp only [natOfLeBytes]
  rw [Nat.mul_zero, Nat.add_zero]

/-- `u16::from_ne_bytes` executes cleanly in Profile v2, preserves caller
memory, and returns `mkUint .i16 (specUintFromNeBytes bs)`. -/
theorem u16_fromNeBytes_exec (cm : CallerMemory) (bs : List UInt8)
    (hCM : validCallerMemory cm = true) (hLen : bs.length = 2) :
    PureStdlibResultV2 u16FromNeBytesBody
      { args := [byteArrayVal bs], callerMem := cm }
      (.scalar (mkUint .i16 (specUintFromNeBytes bs))) := by
  cases bs with
  | nil => cases hLen
  | cons b0 bs1 =>
    cases bs1 with
    | nil => cases hLen
    | cons b1 bs2 =>
      cases bs2 with
      | cons _ _ => cases hLen
      | nil =>
        let vs := [byteVal b0, byteVal b1]
        have hInit : initStateV2 (stdlibProg u16FromNeBytesBody)
            { args := [.array vs], callerMem := cm } =
            .ok (stdlibState cm 0 0
              [.immediate none, .immediate (some (.array vs)),
               .immediate none, .immediate none, .immediate none]) := by
          have hChkArgs : checkArgsMatchV2 [.array vs]
              [.array (.int .i8 false) 2] = true := by
            change (checkValV2 (byteArrayVal [b0, b1])
              (.array (.int .i8 false) 2) && true) = true
            rw [checkValV2_byteArrayVal (bs := [b0, b1]) (n := 2) rfl]; rfl
          exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs
            rfl rfl rfl rfl rfl
        apply pureStdlibResultV2_of_runs hInit
        have hSpec : specUintFromNeBytes [b0, b1] =
            b0.toNat + 256 * b1.toNat := by
          unfold specUintFromNeBytes
          rw [natOfLeBytes_cons_eq, natOfLeBytes_singleton_eq]
        rw [hSpec]
        have hW256 : 256 ≤ uintMod .i16 := by decide
        apply runsV2_step (s' := stdlibState cm 0 1
          [.immediate none, .immediate (some (.array vs)),
           .immediate (some (.scalar (mkUint .i16 b1.toNat))),
           .immediate none, .immediate none])
        · exact stdlib_assign_local_ok rfl rfl rfl
            (stdlib_evalRvalueV2_cast_intToInt_ok
              (stdlib_evalOperandToSlotV2_copy_constIdx rfl rfl rfl rfl rfl)
              rfl rfl (evalCast_u8_to_uint hW256 b1))
            (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i16 _)
              rfl rfl) rfl
        have h1Lt : b1.toNat < uintMod .i16 :=
          Nat.lt_of_lt_of_le b1.toBitVec.isLt hW256
        have h01Lt : b0.toNat + 256 * b1.toNat < uintMod .i16 := by
          rw [← natOfLeBytes_singleton_eq b1, ← natOfLeBytes_cons_eq]
          exact natOfLeBytes_tail_lt [b0, b1] .i16 (Nat.le_of_ble_eq_true rfl)
        refine horner_step_runs (w := .i16) (stIdx := 1) (idx := 0) (len := 2)
          (dst := 0) (b := b0) (acc := b1.toNat)
          rfl rfl rfl rfl rfl rfl rfl rfl (by decide) hW256 h1Lt h01Lt
          (Or.inr ⟨rfl, ?_⟩)
        apply runsV2_done
            (out := .returned ⟨.scalar (mkUint .i16 (b0.toNat + 256 * b1.toNat)), cm⟩)
        · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · rfl

/-- `u32::from_ne_bytes` executes cleanly in Profile v2, preserves caller
memory, and returns `mkUint .i32 (specUintFromNeBytes bs)`. -/
theorem u32_fromNeBytes_exec (cm : CallerMemory) (bs : List UInt8)
    (hCM : validCallerMemory cm = true) (hLen : bs.length = 4) :
    PureStdlibResultV2 u32FromNeBytesBody
      { args := [byteArrayVal bs], callerMem := cm }
      (.scalar (mkUint .i32 (specUintFromNeBytes bs))) := by
  cases bs with | nil => cases hLen | cons b0 bs1 =>
  cases bs1 with | nil => cases hLen | cons b1 bs2 =>
  cases bs2 with | nil => cases hLen | cons b2 bs3 =>
  cases bs3 with | nil => cases hLen | cons b3 bs4 =>
  cases bs4 with | cons _ _ => cases hLen | nil =>
  let vs := [byteVal b0, byteVal b1, byteVal b2, byteVal b3]
  have hInit : initStateV2 (stdlibProg u32FromNeBytesBody)
      { args := [.array vs], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.array vs)),
         .immediate none, .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.array vs]
        [.array (.int .i8 false) 4] = true := by
      change (checkValV2 (byteArrayVal [b0, b1, b2, b3])
        (.array (.int .i8 false) 4) && true) = true
      rw [checkValV2_byteArrayVal (bs := [b0, b1, b2, b3]) (n := 4) rfl]; rfl
    exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs
      rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hW256 : 256 ≤ uintMod .i32 := by decide
  let a3 := natOfLeBytes [b3]
  let a2 := natOfLeBytes [b2, b3]
  let a1 := natOfLeBytes [b1, b2, b3]
  let a0 := natOfLeBytes [b0, b1, b2, b3]
  have h3Lt : a3 < uintMod .i32 := natOfLeBytes_tail_lt [b3] .i32 (Nat.le_of_ble_eq_true rfl)
  have h2Lt : a2 < uintMod .i32 := natOfLeBytes_tail_lt [b2, b3] .i32 (Nat.le_of_ble_eq_true rfl)
  have h1Lt : a1 < uintMod .i32 := natOfLeBytes_tail_lt [b1, b2, b3] .i32 (Nat.le_of_ble_eq_true rfl)
  have h0Lt : a0 < uintMod .i32 := natOfLeBytes_tail_lt [b0, b1, b2, b3] .i32 (Nat.le_of_ble_eq_true rfl)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.array vs)),
     .immediate (some (.scalar (mkUint .i32 a3))),
     .immediate none, .immediate none])
  · have hCast := evalCast_u8_to_uint hW256 b3
    rw [← natOfLeBytes_singleton_eq b3] at hCast
    exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_cast_intToInt_ok
        (stdlib_evalOperandToSlotV2_copy_constIdx rfl rfl rfl rfl rfl)
        rfl rfl hCast)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 _) rfl rfl) rfl
  refine horner_step_runs (w := .i32) (stIdx := 1) (idx := 2) (len := 4)
    (dst := 2) (b := b2) (acc := a3) rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) hW256 h3Lt h2Lt (Or.inl ⟨rfl, ?_⟩)
  refine horner_step_runs (w := .i32) (stIdx := 4) (idx := 1) (len := 4)
    (dst := 2) (b := b1) (acc := a2) rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) hW256 h2Lt h1Lt (Or.inl ⟨rfl, ?_⟩)
  refine horner_step_runs (w := .i32) (stIdx := 7) (idx := 0) (len := 4)
    (dst := 0) (b := b0) (acc := a1) rfl rfl rfl rfl rfl rfl rfl rfl
    (by decide) hW256 h1Lt h0Lt (Or.inr ⟨rfl, ?_⟩)
  apply runsV2_done (out := .returned ⟨.scalar (mkUint .i32 a0), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

private theorem uint8Byte_fromNeBytes_exec {w : IntWidth}
    (hw : w = .i64 ∨ w = .isize) (cm : CallerMemory) (bs : List UInt8)
    (hCM : validCallerMemory cm = true) (hLen : bs.length = 8) :
    PureStdlibResultV2 (uint8ByteFromNeBytesBody w)
      { args := [byteArrayVal bs], callerMem := cm }
      (.scalar (mkUint w (specUintFromNeBytes bs))) := by
  have hByteSize : w.byteSize = 8 := by cases hw with | inl h => subst h; rfl | inr h => subst h; rfl
  have hW8 : 8 < w.bitWidth := by cases hw with | inl h => subst h; decide | inr h => subst h; decide
  have hW256 : 256 ≤ uintMod w := by cases hw with | inl h => subst h; decide | inr h => subst h; decide
  cases bs with | nil => cases hLen | cons b0 bs1 =>
  cases bs1 with | nil => cases hLen | cons b1 bs2 =>
  cases bs2 with | nil => cases hLen | cons b2 bs3 =>
  cases bs3 with | nil => cases hLen | cons b3 bs4 =>
  cases bs4 with | nil => cases hLen | cons b4 bs5 =>
  cases bs5 with | nil => cases hLen | cons b5 bs6 =>
  cases bs6 with | nil => cases hLen | cons b6 bs7 =>
  cases bs7 with | nil => cases hLen | cons b7 bs8 =>
  cases bs8 with | cons _ _ => cases hLen | nil =>
  let vs := [byteVal b0, byteVal b1, byteVal b2, byteVal b3,
    byteVal b4, byteVal b5, byteVal b6, byteVal b7]
  have hInit : initStateV2 (stdlibProg (uint8ByteFromNeBytesBody w))
      { args := [.array vs], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.array vs)),
         .immediate none, .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.array vs]
        [.array (.int .i8 false) 8] = true := by
      change (checkValV2 (byteArrayVal [b0, b1, b2, b3, b4, b5, b6, b7])
        (.array (.int .i8 false) 8) && true) = true
      rw [checkValV2_byteArrayVal (bs := [b0, b1, b2, b3, b4, b5, b6, b7])
        (n := 8) rfl]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let a7 := natOfLeBytes [b7]
  let a6 := natOfLeBytes [b6, b7]
  let a5 := natOfLeBytes [b5, b6, b7]
  let a4 := natOfLeBytes [b4, b5, b6, b7]
  let a3 := natOfLeBytes [b3, b4, b5, b6, b7]
  let a2 := natOfLeBytes [b2, b3, b4, b5, b6, b7]
  let a1 := natOfLeBytes [b1, b2, b3, b4, b5, b6, b7]
  let a0 := natOfLeBytes [b0, b1, b2, b3, b4, b5, b6, b7]
  have h7Lt : a7 < uintMod w := natOfLeBytes_tail_lt _ w (by rw [hByteSize]; exact Nat.le_of_ble_eq_true rfl)
  have h6Lt : a6 < uintMod w := natOfLeBytes_tail_lt _ w (by rw [hByteSize]; exact Nat.le_of_ble_eq_true rfl)
  have h5Lt : a5 < uintMod w := natOfLeBytes_tail_lt _ w (by rw [hByteSize]; exact Nat.le_of_ble_eq_true rfl)
  have h4Lt : a4 < uintMod w := natOfLeBytes_tail_lt _ w (by rw [hByteSize]; exact Nat.le_of_ble_eq_true rfl)
  have h3Lt : a3 < uintMod w := natOfLeBytes_tail_lt _ w (by rw [hByteSize]; exact Nat.le_of_ble_eq_true rfl)
  have h2Lt : a2 < uintMod w := natOfLeBytes_tail_lt _ w (by rw [hByteSize]; exact Nat.le_of_ble_eq_true rfl)
  have h1Lt : a1 < uintMod w := natOfLeBytes_tail_lt _ w (by rw [hByteSize]; exact Nat.le_of_ble_eq_true rfl)
  have h0Lt : a0 < uintMod w := natOfLeBytes_tail_lt _ w (by rw [hByteSize]; exact Nat.le_of_ble_eq_true rfl)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.array vs)),
     .immediate (some (.scalar (mkUint w a7))),
     .immediate none, .immediate none])
  · have hCast := evalCast_u8_to_uint hW256 b7
    rw [← natOfLeBytes_singleton_eq b7] at hCast
    exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_cast_intToInt_ok
        (stdlib_evalOperandToSlotV2_copy_constIdx rfl rfl rfl rfl rfl)
        rfl (mirTy_int_beq_refl w false) hCast)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
  refine horner_step_runs (w := w) (stIdx := 1) (idx := 6) (len := 8)
    (dst := 2) (b := b6) (acc := a7) rfl rfl rfl rfl rfl rfl rfl rfl
    hW8 hW256 h7Lt h6Lt (Or.inl ⟨rfl, ?_⟩)
  refine horner_step_runs (w := w) (stIdx := 4) (idx := 5) (len := 8)
    (dst := 2) (b := b5) (acc := a6) rfl rfl rfl rfl rfl rfl rfl rfl
    hW8 hW256 h6Lt h5Lt (Or.inl ⟨rfl, ?_⟩)
  refine horner_step_runs (w := w) (stIdx := 7) (idx := 4) (len := 8)
    (dst := 2) (b := b4) (acc := a5) rfl rfl rfl rfl rfl rfl rfl rfl
    hW8 hW256 h5Lt h4Lt (Or.inl ⟨rfl, ?_⟩)
  refine horner_step_runs (w := w) (stIdx := 10) (idx := 3) (len := 8)
    (dst := 2) (b := b3) (acc := a4) rfl rfl rfl rfl rfl rfl rfl rfl
    hW8 hW256 h4Lt h3Lt (Or.inl ⟨rfl, ?_⟩)
  refine horner_step_runs (w := w) (stIdx := 13) (idx := 2) (len := 8)
    (dst := 2) (b := b2) (acc := a3) rfl rfl rfl rfl rfl rfl rfl rfl
    hW8 hW256 h3Lt h2Lt (Or.inl ⟨rfl, ?_⟩)
  refine horner_step_runs (w := w) (stIdx := 16) (idx := 1) (len := 8)
    (dst := 2) (b := b1) (acc := a2) rfl rfl rfl rfl rfl rfl rfl rfl
    hW8 hW256 h2Lt h1Lt (Or.inl ⟨rfl, ?_⟩)
  refine horner_step_runs (w := w) (stIdx := 19) (idx := 0) (len := 8)
    (dst := 0) (b := b0) (acc := a1) rfl rfl rfl rfl rfl rfl rfl rfl
    hW8 hW256 h1Lt h0Lt (Or.inr ⟨rfl, ?_⟩)
  apply runsV2_done (out := .returned ⟨.scalar (mkUint w a0), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

theorem u64_fromNeBytes_exec (cm : CallerMemory) (bs : List UInt8)
    (hCM : validCallerMemory cm = true) (hLen : bs.length = 8) :
    PureStdlibResultV2 u64FromNeBytesBody
      { args := [byteArrayVal bs], callerMem := cm }
      (.scalar (mkUint .i64 (specUintFromNeBytes bs))) :=
  uint8Byte_fromNeBytes_exec (Or.inl rfl) cm bs hCM hLen

theorem usize_fromNeBytes_exec (cm : CallerMemory) (bs : List UInt8)
    (hCM : validCallerMemory cm = true) (hLen : bs.length = 8) :
    PureStdlibResultV2 usizeFromNeBytesBody
      { args := [byteArrayVal bs], callerMem := cm }
      (.scalar (mkUint .isize (specUintFromNeBytes bs))) :=
  uint8Byte_fromNeBytes_exec (Or.inr rfl) cm bs hCM hLen

/-- Width-parametric `from_ne_bytes` operational contract for
`u16`, `u32`, `u64`, and `usize`. -/
theorem uintFromNeBytes_exec (w : IntWidth) (hw : isStdlibBytesWidth w = true)
    (cm : CallerMemory) (bs : List UInt8)
    (hCM : validCallerMemory cm = true) (hLen : bs.length = w.byteSize) :
    PureStdlibResultV2 (uintFromNeBytesBody w)
      { args := [byteArrayVal bs], callerMem := cm }
      (.scalar (mkUint w (specUintFromNeBytes bs))) := by
  cases w with
  | i16 => exact u16_fromNeBytes_exec cm bs hCM hLen
  | i32 => exact u32_fromNeBytes_exec cm bs hCM hLen
  | i64 => exact u64_fromNeBytes_exec cm bs hCM hLen
  | isize => exact usize_fromNeBytes_exec cm bs hCM hLen
  | i8 | i128 => cases hw

/-- Operational round-trip witness: feeding the exact byte array returned by
`to_ne_bytes` into `from_ne_bytes` recovers the original scalar `a`. -/
theorem uint_fromNeBytes_toNeBytes_exec (w : IntWidth)
    (hw : isStdlibBytesWidth w = true) (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    PureStdlibResultV2 (uintToNeBytesBody w)
      { args := [.scalar a], callerMem := cm }
      (byteArrayVal (specUintToNeBytes w (uintVal a))) ∧
    PureStdlibResultV2 (uintFromNeBytesBody w)
      { args := [byteArrayVal (specUintToNeBytes w (uintVal a))],
        callerMem := cm }
      (.scalar a) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  have hLt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hFrom := uintFromNeBytes_exec w hw cm (specUintToNeBytes w (uintVal a))
    hCM (specUintToNeBytes_length w (uintVal a))
  rw [specUintFromNeBytes_toNeBytes w hLt, mkUint_uintVal_eq haW haS haWf] at hFrom
  exact ⟨uintToNeBytes_exec w hw cm a hCM hA, hFrom⟩

/-! ## Operational Proof 3: `leading_zeros` (`u32`, `u64`, `usize`) -/

private theorem bitWidth_le_128 (w : IntWidth) : w.bitWidth ≤ 128 := by
  cases w <;> decide

private theorem bitWidth_lt_u32Mod (w : IntWidth) : w.bitWidth < uintMod .i32 :=
  Nat.lt_of_le_of_lt (bitWidth_le_128 w) (by decide)

private theorem one_lt_uintMod (w : IntWidth) : 1 < uintMod w := by
  cases w <;> decide

private theorem evalBinOp_shr_uint_idx {w : IntWidth} {a : ScalarVal} {k : Nat}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hkW : k < w.bitWidth) :
    evalBinOp .shr (.scalar a) (.scalar (mkUint .i32 k)) =
      .ok (.scalar (mkUint w (Nat.shiftRight (uintVal a) k))) := by
  have hk32 : k < uintMod .i32 := Nat.lt_trans hkW (bitWidth_lt_u32Mod w)
  have h := evalBinOp_shr_uint_const hA hkW hk32
  rw [← nat_shiftRight_eq_div_pow] at h
  exact h

private theorem evalBinOp_bitAnd_one_uint {w : IntWidth} {x : Nat}
    (hX : x < uintMod w) :
    evalBinOp .bitAnd (.scalar (mkUint w x)) (.scalar (mkUint w 1)) =
      .ok (.scalar (mkUint w (Nat.land x 1))) := by
  have h1Lt : (1 : Nat) < uintMod w := one_lt_uintMod w
  have hXNat : (mkUint w x).bits.toNat = x := mkUint_toNat_eq hX
  have h1Nat : (mkUint w 1).bits.toNat = 1 := mkUint_toNat_eq h1Lt
  have hXLt : (mkUint w x).bits.toNat < uintMod w := by rw [hXNat]; exact hX
  have h1Lt' : (mkUint w 1).bits.toNat < uintMod w := by rw [h1Nat]; exact h1Lt
  rw [mkUint_eq_ofNat_of_lt hX] at hXNat hXLt
  rw [mkUint_eq_ofNat_of_lt hX]
  rw [mkUint_eq_ofNat_of_lt h1Lt] at h1Nat h1Lt'
  rw [mkUint_eq_ofNat_of_lt h1Lt]
  rw [evalBinOp_bitAnd_eq w false _ _ hXLt h1Lt', hXNat, h1Nat]
  rfl

private theorem leadingZeros_loop_runs (w : IntWidth) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) (a : ScalarVal)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    ∀ (rem acc : Nat) (o3 o4 o5 o6 o7 o8 : Option Val),
      acc + rem ≤ w.bitWidth →
      RunsV2 (stdlibProg (uintLeadingZerosBody w))
        (fun o => o = .returned
          ⟨.scalar (mkUint .i32
            (acc + leadingZerosFrom (uintVal a) rem)), cm⟩)
        (stdlibState cm 1 0
          [.immediate (some (.scalar (mkUint .i32 acc))),
           .immediate (some (.scalar a)),
           .immediate (some (.scalar (mkUint .i32 rem))),
           .immediate o3, .immediate o4, .immediate o5,
           .immediate o6, .immediate o7, .immediate o8]) := by
  let ⟨haW, _, _⟩ := checkVal_uint_elim hA
  have h0Lt32 : (0 : Nat) < uintMod .i32 := uintMod_pos .i32
  have h1Lt32 : (1 : Nat) < uintMod .i32 := one_lt_uintMod .i32
  have h1LtW : (1 : Nat) < uintMod w := one_lt_uintMod w
  intro rem
  induction rem with
  | zero =>
    intro acc o3 o4 o5 o6 o7 o8 _
    have hEq0 : evalBinOp .eq (.scalar (mkUint .i32 0))
        (.scalar (mkUint .i32 0)) = .ok (.bool true) := by
      rw [evalBinOp_eq_uint (w := .i32) rfl rfl rfl rfl, nat_beq_refl]
    -- bb1 stmt 0: _3 = (0 == 0) = true
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 0))),
       .immediate (some (.bool true)), .immediate o4, .immediate o5,
       .immediate o6, .immediate o7, .immediate o8])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (stdlib_evalPrimitiveOperandV2_const_uint h0Lt32) hEq0)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    -- bb1 term: switchInt(true) -> bb4
    apply runsV2_step (s' := stdlibState cm 4 0
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 0))),
       .immediate (some (.bool true)), .immediate o4, .immediate o5,
       .immediate o6, .immediate o7, .immediate o8])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    -- bb4: return
    unfold leadingZerosFrom
    rw [Nat.add_zero]
    apply runsV2_done (out := .returned ⟨.scalar (mkUint .i32 acc), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | succ k ih =>
    intro acc o3 o4 o5 o6 o7 o8 hBound
    have hK1LtW : k + 1 ≤ w.bitWidth :=
      Nat.le_trans (Nat.le_add_left (k + 1) acc) hBound
    have hKLtW : k < w.bitWidth := Nat.lt_of_succ_le hK1LtW
    have hK1Lt32 : k + 1 < uintMod .i32 :=
      Nat.lt_of_le_of_lt hK1LtW (bitWidth_lt_u32Mod w)
    have hKLt32 : k < uintMod .i32 := Nat.lt_trans hKLtW (bitWidth_lt_u32Mod w)
    have hAccLt32 : acc < uintMod .i32 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right acc (k + 1)) hBound)
        (bitWidth_lt_u32Mod w)
    have hAcc1Lt32 : acc + 1 < uintMod .i32 := by
      have hLe : acc + 1 ≤ acc + (k + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) acc
      exact Nat.lt_of_le_of_lt (Nat.le_trans hLe hBound) (bitWidth_lt_u32Mod w)
    have hUValK1 : uintVal (mkUint .i32 (k + 1)) = k + 1 := by
      rw [uintVal_mkUint, nat_mod_eq_of_lt hK1Lt32]
    have hUVal0 : uintVal (mkUint .i32 0) = 0 := by
      rw [uintVal_mkUint, nat_mod_eq_of_lt h0Lt32]
    have hUVal1_32 : uintVal (mkUint .i32 1) = 1 := by
      rw [uintVal_mkUint, nat_mod_eq_of_lt h1Lt32]
    have hUVal1_W : uintVal (mkUint w 1) = 1 := by
      rw [uintVal_mkUint, nat_mod_eq_of_lt h1LtW]
    -- bb1 stmt 0: _3 = (k + 1 == 0) = false
    have hEqFalse : evalBinOp .eq (.scalar (mkUint .i32 (k + 1)))
        (.scalar (mkUint .i32 0)) = .ok (.bool false) := by
      rw [evalBinOp_eq_uint (w := .i32) rfl rfl rfl rfl, hUValK1, hUVal0]
      rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.bool false)), .immediate o4, .immediate o5,
       .immediate o6, .immediate o7, .immediate o8])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (stdlib_evalPrimitiveOperandV2_const_uint h0Lt32) hEqFalse)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    -- bb1 term: switchInt(false) -> bb2
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.bool false)), .immediate o4, .immediate o5,
       .immediate o6, .immediate o7, .immediate o8])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
    -- bb2 stmt 0: _4 = _2 - 1 = k
    have hSubK : evalBinOp .sub (.scalar (mkUint .i32 (k + 1)))
        (.scalar (mkUint .i32 1)) = .ok (.scalar (mkUint .i32 k)) := by
      rw [evalBinOp_sub_uint (checkValV2_mkUint .i32 (k + 1))
        (checkValV2_mkUint .i32 1), hUValK1, hUVal1_32,
        specUintWrappingSub_of_le .i32 hK1Lt32 (Nat.succ_le_succ (Nat.zero_le k)),
        Nat.add_sub_cancel]
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate o5, .immediate o6, .immediate o7, .immediate o8])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (stdlib_evalPrimitiveOperandV2_const_uint h1Lt32) hSubK)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 k) rfl rfl) rfl
    -- bb2 stmt 1: _5 = _1 >> _4
    let sh := Nat.shiftRight (uintVal a) k
    have hShLt : sh < uintMod w := by
      have hALt : uintVal a < uintMod w := by
        rw [← haW]; exact uintVal_lt_uintMod a
      exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hALt
    apply runsV2_step (s' := stdlibState cm 2 2
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w sh))),
       .immediate o6, .immediate o7, .immediate o8])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
            (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (evalBinOp_shr_uint_idx hA hKLtW))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w sh) rfl rfl) rfl
    -- bb2 stmt 2: _6 = _5 & 1
    let bit := Nat.land sh 1
    have hBitLt : bit < uintMod w :=
      Nat.lt_of_le_of_lt (Anneal.NatBitwise.land_le_right sh 1) h1LtW
    apply runsV2_step (s' := stdlibState cm 2 3
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w sh))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate o7, .immediate o8])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
            (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_const_uint h1LtW)
          (evalBinOp_bitAnd_one_uint hShLt))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w bit) rfl rfl) rfl
    -- bb2 stmt 3: _7 = (_6 == 1)
    have hUValBit : uintVal (mkUint w bit) = bit := by
      rw [uintVal_mkUint, nat_mod_eq_of_lt hBitLt]
    have hBitEq : evalBinOp .eq (.scalar (mkUint w bit)) (.scalar (mkUint w 1)) =
        .ok (.bool (Nat.beq bit 1)) := by
      rw [evalBinOp_eq_uint (w := w) rfl rfl rfl rfl, hUValBit, hUVal1_W]
    apply runsV2_step (s' := stdlibState cm 2 4
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w sh))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.bool (Nat.beq bit 1))), .immediate o8])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
            (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_const_uint h1LtW) hBitEq)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    unfold leadingZerosFrom
    cases hIsOne : Nat.beq bit 1 with
    | true =>
      -- bit is 1 -> jump to bb4, return acc
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate (some (.scalar (mkUint .i32 acc))),
         .immediate (some (.scalar a)),
         .immediate (some (.scalar (mkUint .i32 (k + 1)))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 k))),
         .immediate (some (.scalar (mkUint w sh))),
         .immediate (some (.scalar (mkUint w bit))),
         .immediate (some (.bool true)), .immediate o8])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
      rw [Nat.add_zero]
      apply runsV2_done (out := .returned ⟨.scalar (mkUint .i32 acc), cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
    | false =>
      -- bit is 0 -> jump to bb3, increment _0, set _2 := _4, goto bb1
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate (some (.scalar (mkUint .i32 acc))),
         .immediate (some (.scalar a)),
         .immediate (some (.scalar (mkUint .i32 (k + 1)))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 k))),
         .immediate (some (.scalar (mkUint w sh))),
         .immediate (some (.scalar (mkUint w bit))),
         .immediate (some (.bool false)), .immediate o8])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) rfl
      -- bb3 stmt 0: _8 = _0 + 1
      have hAdd1 : evalBinOp .add (.scalar (mkUint .i32 acc))
          (.scalar (mkUint .i32 1)) = .ok (.scalar (mkUint .i32 (acc + 1))) := by
        have h := evalBinOp_add_uint_no_ovf hAccLt32 h1Lt32 hAcc1Lt32
        rw [Nat.add_comm 1 acc] at h
        exact h
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate (some (.scalar (mkUint .i32 acc))),
         .immediate (some (.scalar a)),
         .immediate (some (.scalar (mkUint .i32 (k + 1)))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 k))),
         .immediate (some (.scalar (mkUint w sh))),
         .immediate (some (.scalar (mkUint w bit))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 (acc + 1))))])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
            (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
            (stdlib_evalPrimitiveOperandV2_const_uint h1Lt32) hAdd1)
          (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 _) rfl rfl) rfl
      -- bb3 stmt 1: _0 = _8
      apply runsV2_step (s' := stdlibState cm 3 2
        [.immediate (some (.scalar (mkUint .i32 (acc + 1)))),
         .immediate (some (.scalar a)),
         .immediate (some (.scalar (mkUint .i32 (k + 1)))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 k))),
         .immediate (some (.scalar (mkUint w sh))),
         .immediate (some (.scalar (mkUint w bit))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 (acc + 1))))])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok
            (stdlib_evalOperandToSlotV2_copy_local_pub rfl rfl rfl) rfl)
          (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 _) rfl rfl) rfl
      -- bb3 stmt 2: _2 = _4
      apply runsV2_step (s' := stdlibState cm 3 3
        [.immediate (some (.scalar (mkUint .i32 (acc + 1)))),
         .immediate (some (.scalar a)),
         .immediate (some (.scalar (mkUint .i32 k))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 k))),
         .immediate (some (.scalar (mkUint w sh))),
         .immediate (some (.scalar (mkUint w bit))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 (acc + 1))))])
      · exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok
            (stdlib_evalOperandToSlotV2_copy_local_pub rfl rfl rfl) rfl)
          (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 k) rfl rfl) rfl
      -- bb3 term: goto bb1
      apply runsV2_step (s' := stdlibState cm 1 0
        [.immediate (some (.scalar (mkUint .i32 (acc + 1)))),
         .immediate (some (.scalar a)),
         .immediate (some (.scalar (mkUint .i32 k))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 k))),
         .immediate (some (.scalar (mkUint w sh))),
         .immediate (some (.scalar (mkUint w bit))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 (acc + 1))))])
      · exact stdlib_goto_ok rfl rfl rfl rfl
      have hNextBound : (acc + 1) + k ≤ w.bitWidth := by
        rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hBound
      have hRec := ih (acc + 1)
        (some (.bool false))
        (some (.scalar (mkUint .i32 k)))
        (some (.scalar (mkUint w sh)))
        (some (.scalar (mkUint w bit)))
        (some (.bool false))
        (some (.scalar (mkUint .i32 (acc + 1))))
        hNextBound
      rw [Nat.add_assoc acc 1 (leadingZerosFrom (uintVal a) k)] at hRec
      exact hRec

/-- `uN::leading_zeros` executes cleanly in Profile v2 for any `IntWidth`,
preserves caller memory, and returns
`mkUint .i32 (specUintLeadingZeros w (uintVal a))`. -/
theorem uintLeadingZeros_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    PureStdlibResultV2 (uintLeadingZerosBody w)
      { args := [.scalar a], callerMem := cm }
      (.scalar (mkUint .i32 (specUintLeadingZeros w (uintVal a)))) := by
  let ⟨haW, _, _⟩ := checkVal_uint_elim hA
  have hInit : initStateV2 (stdlibProg (uintLeadingZerosBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)), .immediate none,
         .immediate none, .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a] [.int w false] = true := by
      change (checkVal (.scalar a) (.int w false) && true) = true
      rw [hA]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  have h0Lt32 : (0 : Nat) < uintMod .i32 := uintMod_pos .i32
  have hWLt32 : w.bitWidth < uintMod .i32 := bitWidth_lt_u32Mod w
  -- bb0 stmt 0: _0 = 0u32
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar (mkUint .i32 0))),
     .immediate (some (.scalar a)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (stdlib_evalOperandToSlotV2_const_uint h0Lt32) rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 0) rfl rfl) rfl
  -- bb0 stmt 1: _2 = w.bitWidth
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate (some (.scalar (mkUint .i32 0))),
     .immediate (some (.scalar a)),
     .immediate (some (.scalar (mkUint .i32 w.bitWidth))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (stdlib_evalOperandToSlotV2_const_uint hWLt32) rfl)
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_mkUint .i32 w.bitWidth) rfl rfl) rfl
  -- bb0 term: goto bb1
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.scalar (mkUint .i32 0))),
     .immediate (some (.scalar a)),
     .immediate (some (.scalar (mkUint .i32 w.bitWidth))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none])
  · exact stdlib_goto_ok rfl rfl rfl rfl
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hSpecEq : specUintLeadingZeros w (uintVal a) =
      0 + leadingZerosFrom (uintVal a) w.bitWidth := by
    unfold specUintLeadingZeros
    rw [nat_mod_eq_of_lt hALt, Nat.zero_add]
  rw [hSpecEq]
  exact leadingZeros_loop_runs w cm hCM a hA w.bitWidth 0
    none none none none none none (by rw [Nat.zero_add]; exact Nat.le_refl _)

theorem u32_leadingZeros_exec (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintLeadingZerosBody .i32)
      { args := [.scalar a], callerMem := cm }
      (.scalar (mkUint .i32 (specUintLeadingZeros .i32 (uintVal a)))) :=
  uintLeadingZeros_exec .i32 cm a hCM hA

theorem u64_leadingZeros_exec (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintLeadingZerosBody .i64)
      { args := [.scalar a], callerMem := cm }
      (.scalar (mkUint .i32 (specUintLeadingZeros .i64 (uintVal a)))) :=
  uintLeadingZeros_exec .i64 cm a hCM hA

theorem usize_leadingZeros_exec (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true) :
    PureStdlibResultV2 (uintLeadingZerosBody .isize)
      { args := [.scalar a], callerMem := cm }
      (.scalar (mkUint .i32 (specUintLeadingZeros .isize (uintVal a)))) :=
  uintLeadingZeros_exec .isize cm a hCM hA

/-! ## Equivalence with Trusted `CoreCallOp` Contracts -/

private theorem byteArrayVals?_map_byteVal :
    ∀ bs : List UInt8, byteArrayVals? (bs.map byteVal) = some bs
  | [] => rfl
  | b :: rest => by
    have hBLt256 : b.toNat < uintMod .i8 := b.toBitVec.isLt
    have hBLt128 : b.toNat < Nat.pow 2 128 :=
      Nat.lt_of_lt_of_le hBLt256 (uintMod_le_pow128 .i8)
    have hTr : truncateBits .i8 (BitVec.ofNat 128 b.toNat) =
        BitVec.ofNat 128 b.toNat := stdlib_truncateBits_ofNat_of_lt hBLt256
    have hWf : (⟨.i8, false, BitVec.ofNat 128 b.toNat⟩ : ScalarVal).wf = true := by
      unfold ScalarVal.wf
      dsimp only
      rw [hTr, beq_self_eq_true]
    have hGuard : (IntWidth.beq .i8 .i8 && !false &&
        (⟨.i8, false, BitVec.ofNat 128 b.toNat⟩ : ScalarVal).wf) = true := by
      rw [hWf]; rfl
    change (if (IntWidth.beq .i8 .i8 && !false &&
        (⟨.i8, false, BitVec.ofNat 128 b.toNat⟩ : ScalarVal).wf) = true then
      match byteArrayVals? (rest.map byteVal) with
      | some bs => some (UInt8.ofNat (BitVec.ofNat 128 b.toNat).toNat :: bs)
      | none => none
    else none) = some (b :: rest)
    rw [hGuard, ite_true_of rfl, byteArrayVals?_map_byteVal rest]
    dsimp only
    rw [bv128_ofNat_toNat_of_lt hBLt128]
    have hOfNat : UInt8.ofNat b.toNat = b := by
      cases b with
      | ofBitVec bv =>
        apply congrArg UInt8.ofBitVec
        apply bitVec_eq_of_toNat_eq
        exact nat_mod_eq_of_lt bv.isLt
    rw [hOfNat]

/-- Equivalence with `CoreCallOp.intToNeBytes` for every `IntWidth`. -/
theorem coreCall_intToNeBytes_eq_spec {m : MemoryState} {w : IntWidth}
    {a : ScalarVal} (hA : checkVal (.scalar a) (.int w false) = true) :
    execCoreCallOp m (.intToNeBytes w false)
      [(.int w false, .scalar a)] (.array (.int .i8 false) w.byteSize) =
      .ok (byteArrayVal (specUintToNeBytes w (uintVal a))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS haWf
    subst wa; subst sa
    have hTr : truncateBits w ba = ba := eq_of_beq haWf
    have hNat : ba.toNat = uintVal ⟨w, false, ba⟩ := by
      unfold uintVal; rw [hTr]
    have hDstRefl : MirTy.beq (.array (.int .i8 false) w.byteSize)
        (.array (.int .i8 false) w.byteSize) = true := by
      unfold MirTy.beq
      rw [mirTy_int_beq_refl .i8 false, nat_beq_refl w.byteSize]
      rfl
    unfold execCoreCallOp execIntToBytes
    dsimp only
    rw [stdlib_intWidth_beq_refl w, hDstRefl, haWf]
    rw [hNat]
    rfl

/-- Equivalence with `CoreCallOp.intFromNeBytes` for every `IntWidth`. -/
theorem coreCall_intFromNeBytes_eq_spec {m : MemoryState} {w : IntWidth}
    {bs : List UInt8} (hLen : bs.length = w.byteSize) :
    execCoreCallOp m (.intFromNeBytes w false)
      [(.array (.int .i8 false) w.byteSize, byteArrayVal bs)] (.int w false) =
      .ok (.scalar (mkUint w (specUintFromNeBytes bs))) := by
  unfold execCoreCallOp execIntFromBytes byteArrayVal
  dsimp only
  rw [nat_beq_refl w.byteSize, list_length_map byteVal bs, hLen,
    nat_beq_refl w.byteSize, mirTy_int_beq_refl w false,
    byteArrayVals?_map_byteVal bs]
  rfl

/-- Equivalence with `CoreCallOp.numLeadingZeros` for every `IntWidth`. -/
theorem coreCall_numLeadingZeros_eq_spec {m : MemoryState} {w : IntWidth}
    {a : ScalarVal} (hA : checkVal (.scalar a) (.int w false) = true) :
    execCoreContractOpInfallible m (.numLeadingZeros w false)
      [(.int w false, .scalar a)] (.int .i32 false) =
      .ok (.scalar (mkUint .i32 (specUintLeadingZeros w (uintVal a))), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS hALt
    subst wa; subst sa
    unfold execCoreContractOpInfallible
    dsimp only
    rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl .i32 false]
    unfold uintVal at hALt
    unfold specUintLeadingZeros uintVal mkUint
    dsimp only at hALt
    dsimp only
    rw [nat_mod_eq_of_lt hALt]
    rfl

end Anneal.Stdlib.Num

end
