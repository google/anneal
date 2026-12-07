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
public import Anneal.Stdlib.Num
public import Anneal.Stdlib.NumBytes

public section

namespace Anneal.Stdlib.NumBits

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.LeBytesBridge Anneal.Stdlib Anneal.Stdlib.Num

/-!
# Zero-TCB Verified `core::num` Bitwise, Shift & Mul Contracts
(`Anneal.Stdlib.NumBits`)

Pure mathematical specifications, algebraic laws, direct
`Trusted.MirSemantics.CoreContracts` equivalence theorems, and zero-`CoreCallOp`
Profile v2 MIR models covering the unsigned `core::num` bit-manipulation,
shift, and checked-multiplication operations:

- `checked_mul` (`CoreCallOp.numCheckedMul`, `u32` / `u64` / `usize`)
- `checked_shl` (`CoreCallOp.numCheckedShl`, all six `IntWidth`s)
- `wrapping_shl` (`CoreCallOp.numWrappingShl`, all six `IntWidth`s)
- `wrapping_shr` (`CoreCallOp.numWrappingShr`, all six `IntWidth`s)
- `count_ones` (`CoreCallOp.numCountOnes`, all six `IntWidth`s)
- `trailing_zeros` (`CoreCallOp.numTrailingZeros`, all six `IntWidth`s)
- `is_power_of_two` (`CoreCallOp.numIsPowerOfTwo`, all six `IntWidth`s)
- `next_power_of_two` (`CoreCallOp.numNextPowerOfTwo`, `CoreContracts` ok and
  overflow trap laws across all six `IntWidth`s)

Every MIR model in this module executes directly under Anneal's Profile v2
interpreter using only primitive MIR arithmetic, shifts, bitmasks, integer
casts, `Option` aggregates, `SwitchInt`, `Goto`, and `Return`, with zero
trusted `CoreCallOp` axioms.

Gap: operational MIR bodies use synthetic `anneal::stdlib_model::num_bits::*`
identities and by-value signatures rather than captured sysroot `core::num` MIR;
automated bridging to captured sysroot `core` bodies is not yet implemented.
-/

/-! ## Local `Nat` & Width Helpers -/

private theorem nb_int_ofNat_mul (a b : Nat) :
    Int.ofNat a * Int.ofNat b = Int.ofNat (a * b) := rfl

private theorem nat_lt_two_pow_sub_one (w : IntWidth) :
    Nat.pow 2 (w.bitWidth - 1) < uintMod w := by
  cases w <;> decide

private theorem bitWidth_pos (w : IntWidth) : 0 < w.bitWidth := by
  cases w <;> decide

private theorem bitWidth_le_128 (w : IntWidth) : w.bitWidth ≤ 128 := by
  cases w <;> decide

private theorem bitWidth_lt_u32Mod (w : IntWidth) : w.bitWidth < uintMod .i32 :=
  Nat.lt_of_le_of_lt (bitWidth_le_128 w) (by decide)

private theorem one_lt_uintMod (w : IntWidth) : 1 < uintMod w := by
  cases w <;> decide

private theorem one_lt_bitWidth (w : IntWidth) : 1 < w.bitWidth := by
  cases w <;> decide

private theorem two_lt_u32Mod : (2 : Nat) < uintMod .i32 := by decide

private theorem uintMod_mul_le_pow128 {w : IntWidth}
    (hw : isStdlibUintWidth w = true) :
    uintMod w * uintMod w ≤ Nat.pow 2 128 := by
  cases w with
  | i32 => decide
  | i64 => decide
  | isize => decide
  | i8 | i16 | i128 => cases hw

private theorem uintMod_mul_lt_pow128 {w : IntWidth}
    (hw : isStdlibUintWidth w = true) {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w) :
    a * b < Nat.pow 2 128 := by
  have h1 : a * b < uintMod w * uintMod w := by
    cases a with
    | zero =>
      rw [Nat.zero_mul]
      exact Nat.mul_pos (uintMod_pos w) (uintMod_pos w)
    | succ a' =>
      have hB : (a' + 1) * b < (a' + 1) * uintMod w :=
        Nat.mul_lt_mul_of_pos_left hb (Nat.zero_lt_succ a')
      exact Nat.lt_of_lt_of_le hB
        (Nat.mul_le_mul_right (uintMod w) (Nat.le_of_lt ha))
  exact Nat.lt_of_lt_of_le h1 (uintMod_mul_le_pow128 hw)

private theorem nat_shiftRight_succ_eq (a k : Nat) :
    Nat.shiftRight a (k + 1) = Nat.shiftRight (Nat.shiftRight a k) 1 := by
  change HShiftRight.hShiftRight a (k + 1) =
    HShiftRight.hShiftRight (HShiftRight.hShiftRight a k) 1
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ 2 k]

private theorem intEmod_ofNat_pow128 (n : Nat) :
    (intEmod (Int.ofNat n) (Int.ofNat (Nat.pow 2 128))).toNat =
      Nat.mod n (Nat.pow 2 128) := rfl

private theorem bvOfInt_ofNat_eq (n : Nat) :
    bvOfInt 128 (Int.ofNat n) = BitVec.ofNat 128 n := by
  apply bitVec_eq_of_toNat_eq
  unfold bvOfInt
  rw [intEmod_ofNat_pow128]
  exact nat_mod_mod n (Nat.pow 2 128)

private theorem mkUint_eq_ofNat_of_lt {w : IntWidth} {x : Nat}
    (hX : x < uintMod w) :
    mkUint w x = ⟨w, false, BitVec.ofNat 128 x⟩ := by
  unfold mkUint
  rw [stdlib_truncateBits_ofNat_of_lt hX]

private theorem mkUint_toNat_eq {w : IntWidth} {x : Nat}
    (hX : x < uintMod w) :
    (mkUint w x).bits.toNat = x := by
  have h128 : x < Nat.pow 2 128 := Nat.lt_of_lt_of_le hX (uintMod_le_pow128 w)
  rw [mkUint_eq_ofNat_of_lt hX]
  exact nat_mod_eq_of_lt h128

private theorem intHostOverflow_ofNat_false {v : Nat}
    (hLt : v < Nat.pow 2 128) :
    intHostOverflow false (Int.ofNat v) = false := by
  unfold intHostOverflow
  have h1 : decide (Int.ofNat v < 0) = false :=
    decide_eq_false (fun h => int_not_lt_of_ge (int_ofNat_zero_le v) h)
  have h2 : decide (HPow.hPow (2 : Int) 128 ≤ Int.ofNat v) = false := by
    apply decide_eq_false
    intro hle
    have hPowEq : (HPow.hPow (2 : Int) 128 : Int) = Int.ofNat (Nat.pow 2 128) :=
      rfl
    rw [hPowEq] at hle
    exact Nat.not_lt_of_ge ((int_ofNat_le_iff _ _).mp hle) hLt
  rw [h1, h2]
  rfl

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `uN::checked_mul(a, b)` over `Nat`. -/
@[expose] noncomputable def specUintCheckedMul (w : IntWidth) (a b : Nat) :
    Option Nat :=
  if Nat.blt (a * b) (uintMod w) then some (a * b) else none

/-- Pure specification of `uN::checked_shl(a, sh)` over `Nat`. -/
@[expose] noncomputable def specUintCheckedShl (w : IntWidth) (a sh : Nat) :
    Option Nat :=
  if Nat.blt sh w.bitWidth then
    some (Nat.mod (Nat.shiftLeft a sh) (uintMod w))
  else
    none

/-- Pure specification of `uN::wrapping_shl(a, sh)` over `Nat`. -/
@[expose] noncomputable def specUintWrappingShl (w : IntWidth) (a sh : Nat) :
    Nat :=
  Nat.mod (Nat.shiftLeft a (Nat.mod sh w.bitWidth)) (uintMod w)

/-- Pure specification of `uN::wrapping_shr(a, sh)` over `Nat`. -/
@[expose] noncomputable def specUintWrappingShr (w : IntWidth) (a sh : Nat) :
    Nat :=
  Nat.shiftRight (Nat.mod a (uintMod w)) (Nat.mod sh w.bitWidth)

/-- Pure specification of `uN::count_ones(x)` over `Nat`, matching
`Trusted.MirSemantics.countOnesFrom`. -/
@[expose] noncomputable def specUintCountOnes (w : IntWidth) (n : Nat) : Nat :=
  countOnesFrom (Nat.mod n (uintMod w)) w.bitWidth

/-- Pure specification of `uN::trailing_zeros(x)` over `Nat`, matching
`Trusted.MirSemantics.trailingZerosFrom`. -/
@[expose] noncomputable def specUintTrailingZeros (w : IntWidth)
    (n : Nat) : Nat :=
  trailingZerosFrom (Nat.mod n (uintMod w)) w.bitWidth

/-- Pure specification of `uN::is_power_of_two(x)` matching
`CoreCallOp.numIsPowerOfTwo`. -/
@[expose] noncomputable def specUintIsPowerOfTwo (w : IntWidth) (n : Nat) :
    Bool :=
  Nat.beq (specUintCountOnes w n) 1

/-- Pure specification of `uN::next_power_of_two(x)`, returning `none` when
`n mod 2^w > 2^(w - 1)` (matching `CoreContracts.execNextPowerOfTwo`'s panic
overflow guard). -/
@[expose] noncomputable def specUintNextPowerOfTwo? (w : IntWidth)
    (n : Nat) : Option Nat :=
  let m := Nat.mod n (uintMod w)
  if Nat.blt (Nat.pow 2 (w.bitWidth - 1)) m then
    none
  else if Nat.ble m 1 then
    some 1
  else
    let z := leadingZerosFrom (m - 1) w.bitWidth
    some (Nat.shiftRight (uintMod w - 1) z + 1)

/-! ### `checked_mul` Laws -/

/-- `checked_mul` returns `some (a * b)` iff `a * b < uintMod w`. -/
theorem specUintCheckedMul_some_iff (w : IntWidth) (a b : Nat) :
    specUintCheckedMul w a b = some (a * b) ↔ a * b < uintMod w := by
  unfold specUintCheckedMul
  cases h : Nat.blt (a * b) (uintMod w) with
  | true => exact ⟨fun _ => (nat_blt_iff _ _).mp h, fun _ => rfl⟩
  | false =>
    constructor
    · intro hEq; cases hEq
    · intro hLt
      rw [(nat_blt_iff _ _).mpr hLt] at h
      cases h

/-- `checked_mul` returns `none` iff `uintMod w ≤ a * b`. -/
theorem specUintCheckedMul_none_iff (w : IntWidth) (a b : Nat) :
    specUintCheckedMul w a b = none ↔ uintMod w ≤ a * b := by
  unfold specUintCheckedMul
  cases h : Nat.blt (a * b) (uintMod w) with
  | true =>
    constructor
    · intro hEq; cases hEq
    · intro hGe
      have hF : Nat.blt (a * b) (uintMod w) = false :=
        (nat_blt_false_iff _ _).mpr hGe
      rw [hF] at h; cases h
  | false => exact ⟨fun _ => (nat_blt_false_iff _ _).mp h, fun _ => rfl⟩

/-- Any `some v` produced by `checked_mul` satisfies `v < uintMod w`. -/
theorem specUintCheckedMul_some_lt {w : IntWidth} {a b v : Nat}
    (h : specUintCheckedMul w a b = some v) : v < uintMod w := by
  unfold specUintCheckedMul at h
  cases hLt : Nat.blt (a * b) (uintMod w) with
  | false => rw [hLt] at h; cases h
  | true =>
    rw [hLt] at h
    injection h with hEq
    rw [← hEq]
    exact (nat_blt_iff _ _).mp hLt

theorem specUintCheckedMul_comm (w : IntWidth) (a b : Nat) :
    specUintCheckedMul w a b = specUintCheckedMul w b a := by
  unfold specUintCheckedMul
  rw [Nat.mul_comm a b]

theorem specUintCheckedMul_zero_left (w : IntWidth) (b : Nat) :
    specUintCheckedMul w 0 b = some 0 := by
  unfold specUintCheckedMul
  rw [Nat.zero_mul, (nat_blt_iff 0 (uintMod w)).mpr (uintMod_pos w)]
  rfl

theorem specUintCheckedMul_zero_right (w : IntWidth) (a : Nat) :
    specUintCheckedMul w a 0 = some 0 := by
  rw [specUintCheckedMul_comm, specUintCheckedMul_zero_left]

theorem specUintCheckedMul_one_right (w : IntWidth) {a : Nat}
    (ha : a < uintMod w) : specUintCheckedMul w a 1 = some a := by
  unfold specUintCheckedMul
  rw [Nat.mul_one, (nat_blt_iff a (uintMod w)).mpr ha]
  rfl

theorem specUintCheckedMul_one_left (w : IntWidth) {b : Nat}
    (hb : b < uintMod w) : specUintCheckedMul w 1 b = some b := by
  rw [specUintCheckedMul_comm]
  exact specUintCheckedMul_one_right w hb

/-! ### `checked_shl`, `wrapping_shl`, `wrapping_shr` Laws -/

/-- `checked_shl` returns `some` iff `sh < w.bitWidth`. -/
theorem specUintCheckedShl_some_iff (w : IntWidth) (a sh : Nat) :
    specUintCheckedShl w a sh =
      some (Nat.mod (Nat.shiftLeft a sh) (uintMod w)) ↔ sh < w.bitWidth := by
  unfold specUintCheckedShl
  cases h : Nat.blt sh w.bitWidth with
  | true => exact ⟨fun _ => (nat_blt_iff _ _).mp h, fun _ => rfl⟩
  | false =>
    constructor
    · intro hEq; cases hEq
    · intro hLt
      rw [(nat_blt_iff _ _).mpr hLt] at h
      cases h

/-- `checked_shl` returns `none` iff `w.bitWidth ≤ sh`. -/
theorem specUintCheckedShl_none_iff (w : IntWidth) (a sh : Nat) :
    specUintCheckedShl w a sh = none ↔ w.bitWidth ≤ sh := by
  unfold specUintCheckedShl
  cases h : Nat.blt sh w.bitWidth with
  | true =>
    constructor
    · intro hEq; cases hEq
    · intro hGe
      have hF : Nat.blt sh w.bitWidth = false :=
        (nat_blt_false_iff _ _).mpr hGe
      rw [hF] at h; cases h
  | false => exact ⟨fun _ => (nat_blt_false_iff _ _).mp h, fun _ => rfl⟩

/-- `wrapping_shl` strictly lies below `uintMod w`. -/
theorem specUintWrappingShl_lt (w : IntWidth) (a sh : Nat) :
    specUintWrappingShl w a sh < uintMod w :=
  nat_mod_lt _ (uintMod_pos w)

/-- When `sh < w.bitWidth`, `checked_shl` agrees with `wrapping_shl`. -/
theorem specUintCheckedShl_eq_some_wrappingShl (w : IntWidth) (a : Nat)
    {sh : Nat} (hSh : sh < w.bitWidth) :
    specUintCheckedShl w a sh = some (specUintWrappingShl w a sh) := by
  unfold specUintCheckedShl specUintWrappingShl
  rw [(nat_blt_iff sh w.bitWidth).mpr hSh, nat_mod_eq_of_lt hSh]
  rfl

/-- `wrapping_shl` reduces the shift amount modulo `w.bitWidth`. -/
theorem specUintWrappingShl_mod_width (w : IntWidth) (a sh : Nat) :
    specUintWrappingShl w a sh = specUintWrappingShl w a (Nat.mod sh w.bitWidth) := by
  unfold specUintWrappingShl
  rw [nat_mod_mod]

/-- `wrapping_shr` reduces the shift amount modulo `w.bitWidth`. -/
theorem specUintWrappingShr_mod_width (w : IntWidth) (a sh : Nat) :
    specUintWrappingShr w a sh = specUintWrappingShr w a (Nat.mod sh w.bitWidth) := by
  unfold specUintWrappingShr
  rw [nat_mod_mod]

/-- `wrapping_shr` strictly lies below `uintMod w`. -/
theorem specUintWrappingShr_lt (w : IntWidth) (a sh : Nat) :
    specUintWrappingShr w a sh < uintMod w := by
  unfold specUintWrappingShr
  exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (nat_mod_lt _ (uintMod_pos w))

/-- `wrapping_shr(a, 0)` equals `a mod uintMod w`. -/
theorem specUintWrappingShr_zero (w : IntWidth) (a : Nat) :
    specUintWrappingShr w a 0 = Nat.mod a (uintMod w) := by
  unfold specUintWrappingShr
  rw [nat_zero_mod]
  change HShiftRight.hShiftRight (Nat.mod a (uintMod w)) 0 = Nat.mod a (uintMod w)
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]

/-- `wrapping_shl(a, 0)` equals `a mod uintMod w`. -/
theorem specUintWrappingShl_zero (w : IntWidth) (a : Nat) :
    specUintWrappingShl w a 0 = Nat.mod a (uintMod w) := by
  unfold specUintWrappingShl
  rw [nat_zero_mod]
  change Nat.mod (HShiftLeft.hShiftLeft a 0) (uintMod w) = Nat.mod a (uintMod w)
  rw [Nat.shiftLeft_eq, Nat.pow_zero, Nat.mul_one]

/-! ### `count_ones`, `trailing_zeros`, `is_power_of_two`, `next_power_of_two` Laws -/

/-- `countOnesFrom bits k ≤ k` for every `bits, k : Nat`. -/
theorem countOnesFrom_le (bits : Nat) :
    ∀ k : Nat, countOnesFrom bits k ≤ k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold countOnesFrom
    have hBit : Nat.land bits 1 ≤ 1 := Anneal.NatBitwise.land_le_right bits 1
    have ih := countOnesFrom_le (Nat.shiftRight bits 1) k
    have hSum := Nat.add_le_add hBit ih
    rw [Nat.add_comm 1 k] at hSum
    exact hSum

/-- `specUintCountOnes w n ≤ w.bitWidth` for every `w` and `n`. -/
theorem specUintCountOnes_le_bitWidth (w : IntWidth) (n : Nat) :
    specUintCountOnes w n ≤ w.bitWidth :=
  countOnesFrom_le _ _

/-- `countOnesFrom 0 k = 0` for every `k : Nat`. -/
private theorem numBits_countOnesFrom_zero : ∀ k : Nat, countOnesFrom 0 k = 0
  | 0 => rfl
  | k + 1 => by
    unfold countOnesFrom
    have hZ : Nat.land 0 1 = 0 := by decide
    have hSh : Nat.shiftRight 0 1 = 0 := by decide
    rw [hZ, hSh, numBits_countOnesFrom_zero k]

/-- `specUintCountOnes w 0 = 0`. -/
theorem specUintCountOnes_zero (w : IntWidth) : specUintCountOnes w 0 = 0 := by
  unfold specUintCountOnes
  rw [nat_zero_mod, numBits_countOnesFrom_zero]

/-- `specUintCountOnes w 1 = 1` for every `w : IntWidth`. -/
theorem specUintCountOnes_one (w : IntWidth) : specUintCountOnes w 1 = 1 := by
  have hMod : Nat.mod 1 (uintMod w) = 1 := nat_mod_eq_of_lt (one_lt_uintMod w)
  unfold specUintCountOnes
  rw [hMod]
  have h1 : ∀ k : Nat, 0 < k → countOnesFrom 1 k = 1 := by
    intro k hk
    cases k with
    | zero => cases hk
    | succ k' =>
      unfold countOnesFrom
      have hB1 : Nat.land 1 1 = 1 := by decide
      have hSh1 : Nat.shiftRight 1 1 = 0 := by decide
      rw [hB1, hSh1, numBits_countOnesFrom_zero k']
  exact h1 w.bitWidth (bitWidth_pos w)

/-- `trailingZerosFrom bits k ≤ k` for every `bits, k : Nat`. -/
theorem trailingZerosFrom_le :
    ∀ (bits k : Nat), trailingZerosFrom bits k ≤ k
  | _, 0 => Nat.le_refl 0
  | bits, k + 1 => by
    unfold trailingZerosFrom
    cases Nat.beq (Nat.land bits 1) 1 with
    | true => exact Nat.zero_le (k + 1)
    | false =>
      rw [ite_false_of (fun hc => by cases hc), Nat.add_comm 1]
      exact Nat.succ_le_succ (trailingZerosFrom_le (Nat.shiftRight bits 1) k)

/-- `specUintTrailingZeros w n ≤ w.bitWidth` for every `w` and `n`. -/
theorem specUintTrailingZeros_le_bitWidth (w : IntWidth) (n : Nat) :
    specUintTrailingZeros w n ≤ w.bitWidth :=
  trailingZerosFrom_le _ _

/-- `trailingZerosFrom 0 k = k` for every `k : Nat`. -/
theorem trailingZerosFrom_zero : ∀ k : Nat, trailingZerosFrom 0 k = k
  | 0 => rfl
  | k + 1 => by
    unfold trailingZerosFrom
    have hZ : Nat.land 0 1 = 0 := by decide
    have hSh : Nat.shiftRight 0 1 = 0 := by decide
    rw [hZ, hSh, ite_false_of (fun hc => by cases hc),
      trailingZerosFrom_zero k, Nat.add_comm 1 k]

/-- `specUintTrailingZeros w 0 = w.bitWidth`. -/
theorem specUintTrailingZeros_zero (w : IntWidth) :
    specUintTrailingZeros w 0 = w.bitWidth := by
  unfold specUintTrailingZeros
  rw [nat_zero_mod, trailingZerosFrom_zero]

/-- `trailingZerosFrom bits k = 0` when `0 < k` and `Nat.land bits 1 = 1`. -/
theorem trailingZerosFrom_odd (bits k : Nat) (hk : 0 < k)
    (hOdd : Nat.land bits 1 = 1) :
    trailingZerosFrom bits k = 0 := by
  cases k with
  | zero => cases hk
  | succ k' =>
    unfold trailingZerosFrom
    rw [hOdd]
    rfl

/-- `specUintIsPowerOfTwo w 0 = false`. -/
theorem specUintIsPowerOfTwo_zero (w : IntWidth) :
    specUintIsPowerOfTwo w 0 = false := by
  unfold specUintIsPowerOfTwo
  rw [specUintCountOnes_zero w]
  rfl

/-- `specUintIsPowerOfTwo w 1 = true`. -/
theorem specUintIsPowerOfTwo_one (w : IntWidth) :
    specUintIsPowerOfTwo w 1 = true := by
  unfold specUintIsPowerOfTwo
  rw [specUintCountOnes_one w]
  rfl

/-- `specUintNextPowerOfTwo? w 0 = some 1` for every `w : IntWidth`. -/
theorem specUintNextPowerOfTwo_zero (w : IntWidth) :
    specUintNextPowerOfTwo? w 0 = some 1 := by
  unfold specUintNextPowerOfTwo?
  dsimp only
  rw [nat_zero_mod,
    (nat_blt_false_iff _ _).mpr (Nat.zero_le _)]
  rfl

/-- `specUintNextPowerOfTwo? w 1 = some 1` for every `w : IntWidth`. -/
theorem specUintNextPowerOfTwo_one (w : IntWidth) :
    specUintNextPowerOfTwo? w 1 = some 1 := by
  unfold specUintNextPowerOfTwo?
  dsimp only
  rw [nat_mod_eq_of_lt (one_lt_uintMod w),
    (nat_blt_false_iff _ _).mpr (nat_two_pow_pos _)]
  rfl

/-- `specUintNextPowerOfTwo?` returns `none` iff
`2^(w.bitWidth - 1) < n mod uintMod w`. -/
theorem specUintNextPowerOfTwo_none_iff (w : IntWidth) (n : Nat) :
    specUintNextPowerOfTwo? w n = none ↔
      Nat.pow 2 (w.bitWidth - 1) < Nat.mod n (uintMod w) := by
  unfold specUintNextPowerOfTwo?
  dsimp only
  cases hGt : Nat.blt (Nat.pow 2 (w.bitWidth - 1)) (Nat.mod n (uintMod w)) with
  | true => exact ⟨fun _ => (nat_blt_iff _ _).mp hGt, fun _ => rfl⟩
  | false =>
    constructor
    · intro hEq
      cases hLe1 : Nat.ble (Nat.mod n (uintMod w)) 1 with
      | true =>
        simp only [hLe1] at hEq
        cases hEq
      | false =>
        simp only [hLe1] at hEq
        cases hEq
    · intro hLt
      rw [(nat_blt_iff _ _).mpr hLt] at hGt
      cases hGt

/-! ## Direct `Trusted.MirSemantics.CoreContracts` Equivalence Bridges -/

/-- Equivalence with `CoreCallOp.numCheckedMul` for `u32`, `u64`, and `usize`.
-/
theorem coreCall_numCheckedMul_eq_spec {m : MemoryState} {w : IntWidth}
    (hw : isStdlibUintWidth w = true) {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpInfallible m (.numCheckedMul w false)
        [(.int w false, .scalar a), (.int w false, .scalar b)]
        (.option (.int w false)) =
      .ok (optUintVal w (specUintCheckedMul w (uintVal a) (uintVal b)), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      have haLt : uintVal ⟨w, false, ba⟩ < uintMod w :=
        uintVal_lt_uintMod _
      have hbLt : uintVal ⟨w, false, bb⟩ < uintMod w :=
        uintVal_lt_uintMod _
      have hProd128 : uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩ <
          Nat.pow 2 128 :=
        uintMod_mul_lt_pow128 hw haLt hbLt
      have hDecA : decodeScalar ⟨w, false, ba⟩ =
          Int.ofNat (uintVal ⟨w, false, ba⟩) := rfl
      have hDecB : decodeScalar ⟨w, false, bb⟩ =
          Int.ofNat (uintVal ⟨w, false, bb⟩) := rfl
      have hHost : intHostOverflow false
          (Int.ofNat (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)) =
          false :=
        intHostOverflow_ofNat_false hProd128
      unfold execCoreContractOpInfallible execCheckedArith
        truncateScalarWithHostOverflow
      dsimp only
      rw [stdlib_intWidth_beq_refl w]
      have hOptRefl : MirTy.beq (.option (.int w false))
          (.option (.int w false)) = true := by cases w <;> rfl
      rw [hOptRefl, hDecA, hDecB]
      unfold specUintCheckedMul
      cases hLt : Nat.blt (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)
          (uintMod w) with
      | true =>
        have hLtP : uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩ <
            uintMod w :=
          (nat_blt_iff _ _).mp hLt
        have hTrEq : truncateBits w (BitVec.ofNat 128
            (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)) =
            BitVec.ofNat 128
              (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩) :=
          stdlib_truncateBits_ofNat_of_lt hLtP
        rw [show truncateScalar w false
            (Int.ofNat (uintVal ⟨w, false, ba⟩) *
              Int.ofNat (uintVal ⟨w, false, bb⟩)) =
            .ok (mkUint w (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩),
              false) from by
          unfold truncateScalar mkUint
          dsimp only
          rw [nb_int_ofNat_mul, bvOfInt_ofNat_eq, hTrEq]
          have hBne : (BitVec.ofNat 128
              (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩) !=
              BitVec.ofNat 128
                (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)) =
              false := by
            unfold bne; rw [beq_self_eq_true]; rfl
          rw [hBne]
          rfl]
        rw [nb_int_ofNat_mul, hHost]
        rfl
      | false =>
        have hGe : uintMod w ≤ uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩ :=
          (nat_blt_false_iff _ _).mp hLt
        have hRawNat : (BitVec.ofNat 128
            (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)).toNat =
            uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩ :=
          nat_mod_eq_of_lt hProd128
        have hNe : truncateBits w (BitVec.ofNat 128
            (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)) ≠
            BitVec.ofNat 128
              (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩) := by
          intro hEq
          have hTN := congrArg BitVec.toNat hEq
          rw [truncateBits_ofNat_toNat, hRawNat] at hTN
          have hModLt := nat_mod_lt (uintVal ⟨w, false, ba⟩ *
            uintVal ⟨w, false, bb⟩) (uintMod_pos w)
          rw [hTN] at hModLt
          exact Nat.not_lt_of_ge hGe hModLt
        have hBeqF : (truncateBits w (BitVec.ofNat 128
            (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)) ==
            BitVec.ofNat 128
              (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)) =
            false := by
          cases hq : (truncateBits w (BitVec.ofNat 128
              (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)) ==
              BitVec.ofNat 128
                (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)) with
          | false => rfl
          | true => exact False.elim (hNe (eq_of_beq hq))
        have hBne : (truncateBits w (BitVec.ofNat 128
            (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)) !=
            BitVec.ofNat 128
              (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)) = true := by
          unfold bne; rw [hBeqF]; rfl
        rw [show truncateScalar w false
            (Int.ofNat (uintVal ⟨w, false, ba⟩) *
              Int.ofNat (uintVal ⟨w, false, bb⟩)) =
            .ok (mkUint w (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩),
              true) from by
          unfold truncateScalar mkUint
          dsimp only
          rw [nb_int_ofNat_mul, bvOfInt_ofNat_eq, hBne]
          rfl]
        rw [nb_int_ofNat_mul, hHost]
        rfl

private theorem evalShiftOp_shl_uint_eq {w : IntWidth} {a : ScalarVal}
    {amt : Nat} (haW : a.width = w) (haS : a.signed = false)
    (hAmt : amt < w.bitWidth) :
    evalShiftOp .shl w false (decodeScalar a) (Int.ofNat amt) =
      .ok (.scalar (mkUint w (Nat.mod (Nat.shiftLeft (uintVal a) amt)
        (uintMod w)))) := by
  have hAmt32 : amt < uintMod .i32 :=
    Nat.lt_trans hAmt (bitWidth_lt_u32Mod w)
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS
    subst wa; subst sa
    have haLt : uintVal ⟨w, false, ba⟩ < uintMod w := uintVal_lt_uintMod _
    have haNat : (truncateBits w ba).toNat = uintVal ⟨w, false, ba⟩ := rfl
    have haTrLt : (truncateBits w ba).toNat < uintMod w := haLt
    have hAmtBv : (BitVec.ofNat 128 amt).toNat < uintMod .i32 := by
      rw [bv_toNat_ofNat_of_lt (Nat.lt_of_lt_of_le hAmt32 (uintMod_le_pow128 .i32))]
      exact hAmt32
    have hBin := evalBinOp_shl_unsigned_eq w .i32 haTrLt hAmtBv
    have hModAmt : Nat.mod (BitVec.ofNat 128 amt).toNat w.bitWidth = amt := by
      have h128 : amt < Nat.pow 2 128 :=
        Nat.lt_of_lt_of_le hAmt32 (uintMod_le_pow128 .i32)
      rw [bv_toNat_ofNat_of_lt h128, nat_mod_eq_of_lt hAmt]
    have hDecTr : decodeScalar ⟨w, false, truncateBits w ba⟩ =
        decodeScalar ⟨w, false, ba⟩ := by
      unfold decodeScalar
      rw [truncateBits_idem]
    have hDecAmt : decodeScalar ⟨.i32, false, BitVec.ofNat 128 amt⟩ =
        Int.ofNat amt := by
      rw [stdlib_decodeScalar_eq_uintVal rfl]
      unfold uintVal
      rw [truncateBits_ofNat_toNat, nat_mod_eq_of_lt hAmt32]
    unfold evalBinOp BinOp.isShift at hBin
    dsimp only at hBin
    rw [ite_true_of rfl, hDecTr, hDecAmt] at hBin
    rw [hBin, hModAmt]
    have hModLt : Nat.mod (Nat.shiftLeft (uintVal ⟨w, false, ba⟩) amt)
        (uintMod w) < uintMod w := nat_mod_lt _ (uintMod_pos w)
    rw [haNat, mkUint_eq_ofNat_of_lt hModLt]

private theorem evalShiftOp_shr_uint_eq {w : IntWidth} {a : ScalarVal}
    {amt : Nat} (haW : a.width = w) (haS : a.signed = false)
    (hAmt : amt < w.bitWidth) :
    evalShiftOp .shr w false (decodeScalar a) (Int.ofNat amt) =
      .ok (.scalar (mkUint w (Nat.shiftRight (uintVal a) amt))) := by
  have hAmt32 : amt < uintMod .i32 :=
    Nat.lt_trans hAmt (bitWidth_lt_u32Mod w)
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS
    subst wa; subst sa
    have haLt : uintVal ⟨w, false, ba⟩ < uintMod w := uintVal_lt_uintMod _
    have haNat : (truncateBits w ba).toNat = uintVal ⟨w, false, ba⟩ := rfl
    have haTrLt : (truncateBits w ba).toNat < uintMod w := haLt
    have hAmtBv : (BitVec.ofNat 128 amt).toNat < uintMod .i32 := by
      rw [bv_toNat_ofNat_of_lt (Nat.lt_of_lt_of_le hAmt32 (uintMod_le_pow128 .i32))]
      exact hAmt32
    have hBin := evalBinOp_shr_unsigned_eq w .i32 haTrLt hAmtBv
    have hModAmt : Nat.mod (BitVec.ofNat 128 amt).toNat w.bitWidth = amt := by
      have h128 : amt < Nat.pow 2 128 :=
        Nat.lt_of_lt_of_le hAmt32 (uintMod_le_pow128 .i32)
      rw [bv_toNat_ofNat_of_lt h128, nat_mod_eq_of_lt hAmt]
    have hDecTr : decodeScalar ⟨w, false, truncateBits w ba⟩ =
        decodeScalar ⟨w, false, ba⟩ := by
      unfold decodeScalar
      rw [truncateBits_idem]
    have hDecAmt : decodeScalar ⟨.i32, false, BitVec.ofNat 128 amt⟩ =
        Int.ofNat amt := by
      rw [stdlib_decodeScalar_eq_uintVal rfl]
      unfold uintVal
      rw [truncateBits_ofNat_toNat, nat_mod_eq_of_lt hAmt32]
    unfold evalBinOp BinOp.isShift at hBin
    dsimp only at hBin
    rw [ite_true_of rfl, hDecTr, hDecAmt] at hBin
    rw [hBin, hModAmt]
    have hShLt : Nat.shiftRight (uintVal ⟨w, false, ba⟩) amt < uintMod w :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) haLt
    rw [haNat, mkUint_eq_ofNat_of_lt hShLt]

/-- Equivalence with `CoreCallOp.numCheckedShl` for every `IntWidth`. -/
theorem coreCall_numCheckedShl_eq_spec {m : MemoryState} {w : IntWidth}
    {a sh : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hSh : checkVal (.scalar sh) (.int .i32 false) = true) :
    execCoreContractOpInfallible m (.numCheckedShl w false)
        [(.int w false, .scalar a), (.int .i32 false, .scalar sh)]
        (.option (.int w false)) =
      .ok (optUintVal w (specUintCheckedShl w (uintVal a) (uintVal sh)), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hsW, hsS, _⟩ := checkVal_uint_elim hSh
  have hShNat : (truncateBits .i32 sh.bits).toNat = uintVal sh := by
    unfold uintVal; rw [hsW]
  have hOptRefl : MirTy.beq (.option (.int w false))
      (.option (.int w false)) = true := by cases w <;> rfl
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, hOptRefl]
  change (if !Nat.blt (truncateBits .i32 sh.bits).toNat w.bitWidth then
      Except.ok (Val.optionVal none, m)
    else
      match evalShiftOp .shl w false (decodeScalar a)
          (Int.ofNat (truncateBits .i32 sh.bits).toNat) with
      | Except.error k => Except.error k
      | Except.ok res => Except.ok (Val.optionVal (some res), m)) = _
  rw [hShNat]
  unfold specUintCheckedShl
  cases hLt : Nat.blt (uintVal sh) w.bitWidth with
  | false => rfl
  | true =>
    have hLtP : uintVal sh < w.bitWidth := (nat_blt_iff _ _).mp hLt
    rw [evalShiftOp_shl_uint_eq haW haS hLtP]
    rfl

/-- Equivalence with `CoreCallOp.numWrappingShl` for every `IntWidth`. -/
theorem coreCall_numWrappingShl_eq_spec {m : MemoryState} {w : IntWidth}
    {a sh : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hSh : checkVal (.scalar sh) (.int .i32 false) = true) :
    execCoreContractOpInfallible m (.numWrappingShl w false)
        [(.int w false, .scalar a), (.int .i32 false, .scalar sh)]
        (.int w false) =
      .ok (.scalar (mkUint w (specUintWrappingShl w (uintVal a) (uintVal sh))),
        m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hsW, hsS, _⟩ := checkVal_uint_elim hSh
  have hShNat : (truncateBits .i32 sh.bits).toNat = uintVal sh := by
    unfold uintVal; rw [hsW]
  have hAmtLt : Nat.mod (uintVal sh) w.bitWidth < w.bitWidth :=
    nat_mod_lt _ (bitWidth_pos w)
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false]
  rw [hShNat, evalShiftOp_shl_uint_eq haW haS hAmtLt]
  rfl

/-- Equivalence with `CoreCallOp.numWrappingShr` for every `IntWidth`. -/
theorem coreCall_numWrappingShr_eq_spec {m : MemoryState} {w : IntWidth}
    {a sh : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hSh : checkVal (.scalar sh) (.int .i32 false) = true) :
    execCoreContractOpInfallible m (.numWrappingShr w false)
        [(.int w false, .scalar a), (.int .i32 false, .scalar sh)]
        (.int w false) =
      .ok (.scalar (mkUint w (specUintWrappingShr w (uintVal a) (uintVal sh))),
        m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hsW, hsS, _⟩ := checkVal_uint_elim hSh
  have hShNat : (truncateBits .i32 sh.bits).toNat = uintVal sh := by
    unfold uintVal; rw [hsW]
  have hAmtLt : Nat.mod (uintVal sh) w.bitWidth < w.bitWidth :=
    nat_mod_lt _ (bitWidth_pos w)
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false]
  rw [hShNat, evalShiftOp_shr_uint_eq haW haS hAmtLt]
  unfold specUintWrappingShr
  have hModA : Nat.mod (uintVal a) (uintMod w) = uintVal a := by
    have haLt : uintVal a < uintMod w := by
      rw [← haW]; exact uintVal_lt_uintMod a
    exact nat_mod_eq_of_lt haLt
  rw [hModA]
  rfl

/-- Equivalence with `CoreCallOp.numCountOnes` for every `IntWidth`. -/
theorem coreCall_numCountOnes_eq_spec {m : MemoryState} {w : IntWidth}
    {a : ScalarVal} (hA : checkVal (.scalar a) (.int w false) = true) :
    execCoreContractOpInfallible m (.numCountOnes w false)
        [(.int w false, .scalar a)] (.int .i32 false) =
      .ok (.scalar (mkUint .i32 (specUintCountOnes w (uintVal a))), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS hALt
    subst wa; subst sa
    unfold execCoreContractOpInfallible
    dsimp only
    rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl .i32 false]
    unfold specUintCountOnes
    rw [nat_mod_eq_of_lt hALt]
    rfl

/-- Equivalence with `CoreCallOp.numTrailingZeros` for every `IntWidth`. -/
theorem coreCall_numTrailingZeros_eq_spec {m : MemoryState} {w : IntWidth}
    {a : ScalarVal} (hA : checkVal (.scalar a) (.int w false) = true) :
    execCoreContractOpInfallible m (.numTrailingZeros w false)
        [(.int w false, .scalar a)] (.int .i32 false) =
      .ok (.scalar (mkUint .i32 (specUintTrailingZeros w (uintVal a))), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS hALt
    subst wa; subst sa
    unfold execCoreContractOpInfallible
    dsimp only
    rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl .i32 false]
    unfold specUintTrailingZeros
    rw [nat_mod_eq_of_lt hALt]
    rfl

/-- Equivalence with `CoreCallOp.numIsPowerOfTwo` for every `IntWidth`. -/
theorem coreCall_uintIsPowerOfTwo_eq_spec {m : MemoryState} {w : IntWidth}
    {a : ScalarVal} (hA : checkVal (.scalar a) (.int w false) = true) :
    execCoreContractOpInfallible m (.numIsPowerOfTwo w)
        [(.int w false, .scalar a)] .bool =
      .ok (.bool (specUintIsPowerOfTwo w (uintVal a)), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS hALt
    subst wa; subst sa
    unfold execCoreContractOpInfallible
    dsimp only
    rw [stdlib_intWidth_beq_refl w]
    unfold specUintIsPowerOfTwo specUintCountOnes
    rw [nat_mod_eq_of_lt hALt]
    rfl

/-- `CoreCallOp.numNextPowerOfTwo` succeeds cleanly whenever
`uintVal a ≤ 2^(w - 1)` and returns `specUintNextPowerOfTwo?`. -/
theorem coreCall_numNextPowerOfTwo_ok_eq_spec {m : MemoryState} {w : IntWidth}
    {a : ScalarVal} {out : Nat}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hSpec : specUintNextPowerOfTwo? w (uintVal a) = some out) :
    execCoreContractOpInfallible m (.numNextPowerOfTwo w false)
        [(.int w false, .scalar a)] (.int w false) =
      .ok (.scalar (mkUint w out), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS hALt
    subst wa; subst sa
    unfold execCoreContractOpInfallible execNextPowerOfTwo
    dsimp only
    rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false]
    unfold specUintNextPowerOfTwo? at hSpec
    have hModA : Nat.mod (uintVal ⟨w, false, ba⟩) (uintMod w) =
        uintVal ⟨w, false, ba⟩ := nat_mod_eq_of_lt hALt
    unfold uintVal at hModA hSpec
    dsimp only at hModA hSpec
    rw [hModA] at hSpec
    cases hGt : Nat.blt (Nat.pow 2 (w.bitWidth - 1)) (truncateBits w ba).toNat with
    | true => rw [hGt] at hSpec; cases hSpec
    | false =>
      rw [hGt] at hSpec
      cases hLe1 : Nat.ble (truncateBits w ba).toNat 1 with
      | true =>
        rw [hLe1] at hSpec
        injection hSpec with hOut
        rw [← hOut, ite_bool_false rfl]
        dsimp only
        rw [ite_bool_false
            (show (false || false || !true || !true) = false from rfl),
          ite_bool_true rfl]
        rfl
      | false =>
        rw [hLe1] at hSpec
        injection hSpec with hOut
        rw [← hOut, ite_bool_false rfl]
        dsimp only
        rw [ite_bool_false
          (show (false || false || !true || !true) = false from rfl)]
        cases w <;> rfl

/-- `CoreCallOp.numNextPowerOfTwo` traps (`corePanicTrap = .unsupported`)
whenever `2^(w.bitWidth - 1) < uintVal a`. -/
theorem coreCall_numNextPowerOfTwo_overflow_err {m : MemoryState} {w : IntWidth}
    {a : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hGt : Nat.pow 2 (w.bitWidth - 1) < uintVal a) :
    execCoreContractOpInfallible m (.numNextPowerOfTwo w false)
        [(.int w false, .scalar a)] (.int w false) =
      .error corePanicTrap := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS
    subst wa; subst sa
    unfold execCoreContractOpInfallible execNextPowerOfTwo
    dsimp only
    rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false]
    change (match (if Nat.blt (Nat.pow 2 (w.bitWidth - 1))
        (truncateBits w ba).toNat then
      Except.error corePanicTrap
    else _) with
      | Except.error k => Except.error k
      | Except.ok sv => Except.ok (Val.scalar sv, m)) = Except.error corePanicTrap
    have hBlt : Nat.blt (Nat.pow 2 (w.bitWidth - 1))
        (truncateBits w ba).toNat = true := (nat_blt_iff _ _).mpr hGt
    rw [hBlt]
    rfl

/-! ## Pure-MIR Operational Bodies (Zero `CoreCallOp`) -/

/-- Pure-MIR `Body` for `uN::checked_mul(self, rhs) -> Option<uN>`.
Locals: `_0 : Option<uN>`, `_1 : uN`, `_2 : uN`, `_3 : (uN, bool)`. -/
@[expose] noncomputable def uintCheckedMulBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_bits::checked_mul"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w false), .int w false, .int w false,
      .tuple [.int w false, .bool]]
    basicBlocks := [
      -- bb0: _3 = MulWithOverflow(_1, _2); switchInt(_3.1) [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .mulWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, [.field 1 .bool]⟩)
          { branches := [(0, 1)], otherwise := 2 } },
      -- bb1 (no overflow): _0 = Some(_3.0); return
      { statements := [
          .assign ⟨0, []⟩
            (.aggregateOption 1 (.int w false)
              (some (.copy ⟨3, [.field 0 (.int w false)]⟩)))
        ]
        terminator := .return_ },
      -- bb2 (overflow): _0 = None; return
      { statements := [
          .assign ⟨0, []⟩ (.aggregateOption 0 (.int w false) none)
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::checked_shl(self, rhs: u32) -> Option<uN>`.
Locals: `_0 : Option<uN>`, `_1 : uN`, `_2 : u32`, `_3 : bool`, `_4 : uN`. -/
@[expose] noncomputable def uintCheckedShlBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_bits::checked_shl"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w false), .int w false, .int .i32 false,
      .bool, .int w false]
    basicBlocks := [
      -- bb0: _3 = (_2 < w.bitWidth : u32); switchInt(_3) [1: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .lt (.copy ⟨2, []⟩)
              (.constant ⟨.int .i32 false, .scalar (BitVec.ofNat 128 w.bitWidth)⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1 (in range): _4 = _1 << _2; _0 = Some(_4); return
      { statements := [
          .assign ⟨4, []⟩ (.binaryOp .shl (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
          .assign ⟨0, []⟩ (.aggregateOption 1 (.int w false) (some (.copy ⟨4, []⟩)))
        ]
        terminator := .return_ },
      -- bb2 (out of range): _0 = None; return
      { statements := [
          .assign ⟨0, []⟩ (.aggregateOption 0 (.int w false) none)
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::wrapping_shl(self, rhs: u32) -> uN`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : u32`. -/
@[expose] noncomputable def uintWrappingShlBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_bits::wrapping_shl"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int .i32 false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp .shl (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::wrapping_shr(self, rhs: u32) -> uN`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : u32`. -/
@[expose] noncomputable def uintWrappingShrBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_bits::wrapping_shr"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int .i32 false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::count_ones(self) -> u32`.
Locals:
`_0 : u32` (acc), `_1 : uN` (input), `_2 : u32` (remaining bits),
`_3 : uN` (shifted cursor), `_4 : bool` (`_2 == 0`), `_5 : u32` (`_2 - 1`),
`_6 : uN` (`_3 & 1`), `_7 : u32` (`_6 as u32`), `_8 : u32` (`_0 + _7`),
`_9 : uN` (`_3 >> 1`). -/
@[expose] noncomputable def uintCountOnesBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_bits::count_ones"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .i32 false, .int w false, .int .i32 false,
      .int w false, .bool, .int .i32 false, .int w false,
      .int .i32 false, .int .i32 false, .int w false]
    basicBlocks := [
      -- bb0: _0 = 0; _2 = w.bitWidth; _3 = _1; goto bb1
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.int .i32 false, .scalar 0⟩)),
          .assign ⟨2, []⟩ (.use (.constant ⟨.int .i32 false,
            .scalar (BitVec.ofNat 128 w.bitWidth)⟩)),
          .assign ⟨3, []⟩ (.use (.copy ⟨1, []⟩))
        ]
        terminator := .goto 1 },
      -- bb1: _4 = (_2 == 0); switchInt(_4) [1: bb3, _: bb2]
      { statements := [
          .assign ⟨4, []⟩ (.binaryOp .eq (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar 0⟩))
        ]
        terminator := .switchInt (.copy ⟨4, []⟩)
          { branches := [(1, 3)], otherwise := 2 } },
      -- bb2: loop step -> goto bb1
      { statements := [
          .assign ⟨5, []⟩ (.binaryOp .sub (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar 1⟩)),
          .assign ⟨6, []⟩ (.binaryOp .bitAnd (.copy ⟨3, []⟩)
            (.constant ⟨.int w false, .scalar 1⟩)),
          .assign ⟨7, []⟩ (.cast .intToInt (.copy ⟨6, []⟩) (.int .i32 false)),
          .assign ⟨8, []⟩ (.binaryOp .add (.copy ⟨0, []⟩) (.copy ⟨7, []⟩)),
          .assign ⟨0, []⟩ (.use (.copy ⟨8, []⟩)),
          .assign ⟨9, []⟩ (.binaryOp .shr (.copy ⟨3, []⟩)
            (.constant ⟨.int .i32 false, .scalar 1⟩)),
          .assign ⟨3, []⟩ (.use (.copy ⟨9, []⟩)),
          .assign ⟨2, []⟩ (.use (.copy ⟨5, []⟩))
        ]
        terminator := .goto 1 },
      -- bb3: return _0
      { statements := []
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::trailing_zeros(self) -> u32`.
Locals:
`_0 : u32` (acc / bit index), `_1 : uN` (input), `_2 : u32` (remaining),
`_3 : bool` (`_2 == 0`), `_4 : u32` (`_2 - 1`), `_5 : uN` (`_1 >> _0`),
`_6 : uN` (`_5 & 1`), `_7 : bool` (`_6 == 1`), `_8 : u32` (`_0 + 1`). -/
@[expose] noncomputable def uintTrailingZerosBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_bits::trailing_zeros"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .i32 false, .int w false, .int .i32 false, .bool,
      .int .i32 false, .int w false, .int w false, .bool, .int .i32 false]
    basicBlocks := [
      -- bb0: _0 = 0; _2 = w.bitWidth; goto bb1
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.int .i32 false, .scalar 0⟩)),
          .assign ⟨2, []⟩ (.use (.constant ⟨.int .i32 false,
            .scalar (BitVec.ofNat 128 w.bitWidth)⟩))
        ]
        terminator := .goto 1 },
      -- bb1: _3 = (_2 == 0); switchInt(_3) [1: bb4, _: bb2]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .eq (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar 0⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 4)], otherwise := 2 } },
      -- bb2: check (_1 >> _0) & 1 == 1; switchInt [1: bb4, _: bb3]
      { statements := [
          .assign ⟨4, []⟩ (.binaryOp .sub (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar 1⟩)),
          .assign ⟨5, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩) (.copy ⟨0, []⟩)),
          .assign ⟨6, []⟩ (.binaryOp .bitAnd (.copy ⟨5, []⟩)
            (.constant ⟨.int w false, .scalar 1⟩)),
          .assign ⟨7, []⟩ (.binaryOp .eq (.copy ⟨6, []⟩)
            (.constant ⟨.int w false, .scalar 1⟩))
        ]
        terminator := .switchInt (.copy ⟨7, []⟩)
          { branches := [(1, 4)], otherwise := 3 } },
      -- bb3: _8 = _0 + 1; _0 = _8; _2 = _4; goto bb1
      { statements := [
          .assign ⟨8, []⟩ (.binaryOp .add (.copy ⟨0, []⟩)
            (.constant ⟨.int .i32 false, .scalar 1⟩)),
          .assign ⟨0, []⟩ (.use (.copy ⟨8, []⟩)),
          .assign ⟨2, []⟩ (.use (.copy ⟨4, []⟩))
        ]
        terminator := .goto 1 },
      -- bb4: return
      { statements := []
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::is_power_of_two(self) -> bool`.
Locals: `_0 : bool` (return), `_1 : uN` (input), `_2 : u32` (remaining),
`_3 : uN` (cursor), `_4 : bool` (`_2 == 0`), `_5 : u32` (`_2 - 1`),
`_6 : uN` (`_3 & 1`), `_7 : u32` (`_6 as u32`), `_8 : u32` (`_9 + _7`),
`_9 : u32` (popcount acc), `_10 : uN` (`_3 >> 1`). -/
@[expose] noncomputable def uintIsPowerOfTwoBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num_bits::is_power_of_two"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .int w false, .int .i32 false, .int w false, .bool,
      .int .i32 false, .int w false, .int .i32 false, .int .i32 false,
      .int .i32 false, .int w false]
    basicBlocks := [
      -- bb0: _9 = 0; _2 = w.bitWidth; _3 = _1; goto bb1
      { statements := [
          .assign ⟨9, []⟩ (.use (.constant ⟨.int .i32 false, .scalar 0⟩)),
          .assign ⟨2, []⟩ (.use (.constant ⟨.int .i32 false,
            .scalar (BitVec.ofNat 128 w.bitWidth)⟩)),
          .assign ⟨3, []⟩ (.use (.copy ⟨1, []⟩))
        ]
        terminator := .goto 1 },
      -- bb1: _4 = (_2 == 0); switchInt(_4) [1: bb3, _: bb2]
      { statements := [
          .assign ⟨4, []⟩ (.binaryOp .eq (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar 0⟩))
        ]
        terminator := .switchInt (.copy ⟨4, []⟩)
          { branches := [(1, 3)], otherwise := 2 } },
      -- bb2: accumulate bit & shift cursor -> goto bb1
      { statements := [
          .assign ⟨5, []⟩ (.binaryOp .sub (.copy ⟨2, []⟩)
            (.constant ⟨.int .i32 false, .scalar 1⟩)),
          .assign ⟨6, []⟩ (.binaryOp .bitAnd (.copy ⟨3, []⟩)
            (.constant ⟨.int w false, .scalar 1⟩)),
          .assign ⟨7, []⟩ (.cast .intToInt (.copy ⟨6, []⟩) (.int .i32 false)),
          .assign ⟨8, []⟩ (.binaryOp .add (.copy ⟨9, []⟩) (.copy ⟨7, []⟩)),
          .assign ⟨9, []⟩ (.use (.copy ⟨8, []⟩)),
          .assign ⟨10, []⟩ (.binaryOp .shr (.copy ⟨3, []⟩)
            (.constant ⟨.int .i32 false, .scalar 1⟩)),
          .assign ⟨3, []⟩ (.use (.copy ⟨10, []⟩)),
          .assign ⟨2, []⟩ (.use (.copy ⟨5, []⟩))
        ]
        terminator := .goto 1 },
      -- bb3: _0 = (_9 == 1); return
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp .eq (.copy ⟨9, []⟩)
            (.constant ⟨.int .i32 false, .scalar 1⟩))
        ]
        terminator := .return_ }
    ] }

/-! ## Static Admission (`BodyStaticAdmittedV2`) -/

theorem uintCheckedMulBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintCheckedMulBody w))
      (uintCheckedMulBody w) = true := by
  cases w <;> rfl

theorem uintCheckedShlBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintCheckedShlBody w))
      (uintCheckedShlBody w) = true := by
  cases w <;> rfl

theorem uintWrappingShlBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintWrappingShlBody w))
      (uintWrappingShlBody w) = true := by
  cases w <;> rfl

theorem uintWrappingShrBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintWrappingShrBody w))
      (uintWrappingShrBody w) = true := by
  cases w <;> rfl

theorem uintCountOnesBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintCountOnesBody w))
      (uintCountOnesBody w) = true := by
  cases w <;> rfl

theorem uintTrailingZerosBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintTrailingZerosBody w))
      (uintTrailingZerosBody w) = true := by
  cases w <;> rfl

theorem uintIsPowerOfTwoBody_admitted (w : IntWidth) :
    BodyStaticAdmittedV2 (stdlibProg (uintIsPowerOfTwoBody w))
      (uintIsPowerOfTwoBody w) = true := by
  cases w <;> rfl

/-! ## Shared Operational Helpers -/

private theorem evalBinOp_mulWithOverflow_uint {w : IntWidth}
    (_hw : isStdlibUintWidth w = true) {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hbW : b.width = w) (hbS : b.signed = false) :
    evalBinOp .mulWithOverflow (.scalar a) (.scalar b) =
      .ok (.tuple [.scalar (mkUint w (uintVal a * uintVal b)),
                   .bool (!Nat.blt (uintVal a * uintVal b) (uintMod w))]) := by
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      have haLt : uintVal ⟨w, false, ba⟩ < uintMod w := uintVal_lt_uintMod _
      have hbLt : uintVal ⟨w, false, bb⟩ < uintMod w := uintVal_lt_uintMod _
      have haTrLt : (truncateBits w ba).toNat < uintMod w := haLt
      have hbTrLt : (truncateBits w bb).toNat < uintMod w := hbLt
      have hDecTrA : decodeScalar ⟨w, false, truncateBits w ba⟩ =
          decodeScalar ⟨w, false, ba⟩ := by
        unfold decodeScalar; rw [truncateBits_idem]
      have hDecTrB : decodeScalar ⟨w, false, truncateBits w bb⟩ =
          decodeScalar ⟨w, false, bb⟩ := by
        unfold decodeScalar; rw [truncateBits_idem]
      have hBin := evalBinOp_mulWithOverflow_unsigned_eq w haTrLt hbTrLt
      have hEqOp : evalBinOp .mulWithOverflow (.scalar ⟨w, false, ba⟩)
          (.scalar ⟨w, false, bb⟩) =
          evalBinOp .mulWithOverflow (.scalar ⟨w, false, truncateBits w ba⟩)
            (.scalar ⟨w, false, truncateBits w bb⟩) := by
        unfold evalBinOp BinOp.isShift
        dsimp only
        rw [stdlib_intWidth_beq_refl w, hDecTrA, hDecTrB]
      rw [hEqOp, hBin]
      change Except.ok (Val.tuple [Val.scalar ⟨w, false,
          BitVec.ofNat 128 (Nat.mod (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)
            (uintMod w))⟩,
        Val.bool (decide (uintMod w ≤ uintVal ⟨w, false, ba⟩ *
          uintVal ⟨w, false, bb⟩))]) = _
      have hModLt : Nat.mod (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)
          (uintMod w) < uintMod w := nat_mod_lt _ (uintMod_pos w)
      have hMkEq : (⟨w, false, BitVec.ofNat 128
          (Nat.mod (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)
            (uintMod w))⟩ : ScalarVal) =
          mkUint w (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩) := by
        unfold mkUint
        apply congrArg (ScalarVal.mk w false)
        apply bitVec_eq_of_toNat_eq
        rw [truncateBits_ofNat_toNat]
        have h128 : Nat.mod (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)
            (uintMod w) < Nat.pow 2 128 :=
          Nat.lt_of_lt_of_le hModLt (uintMod_le_pow128 w)
        rw [bv_toNat_ofNat_of_lt h128]
      rw [hMkEq]
      cases hLt : Nat.blt (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)
          (uintMod w) with
      | true =>
        have hLtP := (nat_blt_iff _ _).mp hLt
        rw [decide_eq_false (Nat.not_le_of_gt hLtP)]
        rfl
      | false =>
        have hGe := (nat_blt_false_iff _ _).mp hLt
        rw [decide_eq_true hGe]
        rfl

private theorem evalBinOp_lt_u32 {a b : ScalarVal}
    (haW : a.width = .i32) (haS : a.signed = false)
    (hbW : b.width = .i32) (hbS : b.signed = false) :
    evalBinOp .lt (.scalar a) (.scalar b) =
      .ok (.bool (Nat.blt (uintVal a) (uintVal b))) := by
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      unfold evalBinOp BinOp.isShift decodeScalar uintVal
      dsimp only
      rw [stdlib_intWidth_beq_refl .i32]
      change Except.ok (Val.bool (decide (Int.ofNat (truncateBits .i32 ba).toNat <
          Int.ofNat (truncateBits .i32 bb).toNat))) = _
      cases h : Nat.blt (truncateBits .i32 ba).toNat
          (truncateBits .i32 bb).toNat with
      | true =>
        rw [decide_eq_true ((int_ofNat_lt_iff _ _).mpr ((nat_blt_iff _ _).mp h))]
      | false =>
        have hGe := (nat_blt_false_iff _ _).mp h
        rw [decide_eq_false (fun hi =>
          Nat.not_le_of_gt ((int_ofNat_lt_iff _ _).mp hi) hGe)]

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

private theorem evalBinOp_sub_u32_one {k : Nat} (hK1 : k + 1 < uintMod .i32) :
    evalBinOp .sub (.scalar (mkUint .i32 (k + 1))) (.scalar (mkUint .i32 1)) =
      .ok (.scalar (mkUint .i32 k)) := by
  have h1Lt : (1 : Nat) < uintMod .i32 := one_lt_uintMod .i32
  have hK1_128 : k + 1 < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hK1 (uintMod_le_pow128 .i32)
  have h1_128 : (1 : Nat) < Nat.pow 2 128 := by decide
  rw [mkUint_eq_ofNat_of_lt hK1, mkUint_eq_ofNat_of_lt h1Lt]
  rw [evalBinOp_sub_unsigned_eq .i32
    (by rw [bv_toNat_ofNat_of_lt hK1_128]; exact hK1)
    (by rw [bv_toNat_ofNat_of_lt h1_128]; exact h1Lt)]
  rw [bv_toNat_ofNat_of_lt hK1_128, bv_toNat_ofNat_of_lt h1_128]
  have hEqMod : Nat.mod ((k + 1) + (uintMod .i32 - 1)) (uintMod .i32) = k := by
    have hSplit : (k + 1) + (uintMod .i32 - 1) = k + uintMod .i32 := by
      rw [Nat.add_assoc, Nat.add_comm 1 (uintMod .i32 - 1),
        Nat.sub_add_cancel (Nat.le_of_lt h1Lt)]
    rw [hSplit, nat_add_mod_self_right]
    exact nat_mod_eq_of_lt (Nat.lt_trans (Nat.lt_succ_self k) hK1)
  rw [hEqMod, ← mkUint_eq_ofNat_of_lt (Nat.lt_trans (Nat.lt_succ_self k) hK1)]

private theorem evalBinOp_add_u32_no_ovf {x y : Nat}
    (hX : x < uintMod .i32) (hY : y < uintMod .i32)
    (hSum : x + y < uintMod .i32) :
    evalBinOp .add (.scalar (mkUint .i32 x)) (.scalar (mkUint .i32 y)) =
      .ok (.scalar (mkUint .i32 (x + y))) := by
  have hX128 : x < Nat.pow 2 128 := Nat.lt_of_lt_of_le hX (uintMod_le_pow128 .i32)
  have hY128 : y < Nat.pow 2 128 := Nat.lt_of_lt_of_le hY (uintMod_le_pow128 .i32)
  rw [mkUint_eq_ofNat_of_lt hX, mkUint_eq_ofNat_of_lt hY]
  rw [evalBinOp_add_unsigned_eq .i32
    (by rw [bv_toNat_ofNat_of_lt hX128]; exact hX)
    (by rw [bv_toNat_ofNat_of_lt hY128]; exact hY)]
  rw [bv_toNat_ofNat_of_lt hX128, bv_toNat_ofNat_of_lt hY128,
    nat_mod_eq_of_lt hSum, ← mkUint_eq_ofNat_of_lt hSum]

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

private theorem evalBinOp_shl_uint {w : IntWidth} {a sh : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hsW : sh.width = .i32) (hsS : sh.signed = false) :
    evalBinOp .shl (.scalar a) (.scalar sh) =
      .ok (.scalar (mkUint w (specUintWrappingShl w (uintVal a) (uintVal sh)))) := by
  have hAmtLt : Nat.mod (uintVal sh) w.bitWidth < w.bitWidth :=
    nat_mod_lt _ (bitWidth_pos w)
  have hAmt128 : (Nat.mod (uintVal sh) w.bitWidth) < uintMod .i32 :=
    Nat.lt_trans hAmtLt (bitWidth_lt_u32Mod w)
  cases a with
  | mk wa sa ba =>
    cases sh with
    | mk wsh ssh bsh =>
      dsimp only at haW haS hsW hsS
      subst wa; subst sa; subst wsh; subst ssh
      have haLt : (truncateBits w ba).toNat < uintMod w :=
        uintVal_lt_uintMod ⟨w, false, ba⟩
      have hsLt : (truncateBits .i32 bsh).toNat < uintMod .i32 :=
        uintVal_lt_uintMod ⟨.i32, false, bsh⟩
      have hDecTrA : decodeScalar ⟨w, false, truncateBits w ba⟩ =
          decodeScalar ⟨w, false, ba⟩ := by
        unfold decodeScalar; rw [truncateBits_idem]
      have hDecTrS : decodeScalar ⟨.i32, false, truncateBits .i32 bsh⟩ =
          decodeScalar ⟨.i32, false, bsh⟩ := by
        unfold decodeScalar; rw [truncateBits_idem]
      have hEqOp : evalBinOp .shl (.scalar ⟨w, false, ba⟩)
          (.scalar ⟨.i32, false, bsh⟩) =
          evalBinOp .shl (.scalar ⟨w, false, truncateBits w ba⟩)
            (.scalar ⟨.i32, false, truncateBits .i32 bsh⟩) := by
        unfold evalBinOp BinOp.isShift
        dsimp only
        rw [hDecTrA, hDecTrS]
      rw [hEqOp, evalBinOp_shl_unsigned_eq w .i32 haLt hsLt]
      have hModLt : Nat.mod (Nat.shiftLeft (truncateBits w ba).toNat
          (Nat.mod (truncateBits .i32 bsh).toNat w.bitWidth)) (uintMod w) <
          uintMod w := nat_mod_lt _ (uintMod_pos w)
      unfold specUintWrappingShl uintVal
      dsimp only
      rw [← mkUint_eq_ofNat_of_lt hModLt]

private theorem evalBinOp_shr_uint {w : IntWidth} {a sh : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hsW : sh.width = .i32) (hsS : sh.signed = false) :
    evalBinOp .shr (.scalar a) (.scalar sh) =
      .ok (.scalar (mkUint w (specUintWrappingShr w (uintVal a) (uintVal sh)))) := by
  have haLt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  cases a with
  | mk wa sa ba =>
    cases sh with
    | mk wsh ssh bsh =>
      dsimp only at haW haS hsW hsS haLt
      subst wa; subst sa; subst wsh; subst ssh
      have hsLt : (truncateBits .i32 bsh).toNat < uintMod .i32 :=
        uintVal_lt_uintMod ⟨.i32, false, bsh⟩
      have hDecTrA : decodeScalar ⟨w, false, truncateBits w ba⟩ =
          decodeScalar ⟨w, false, ba⟩ := by
        unfold decodeScalar; rw [truncateBits_idem]
      have hDecTrS : decodeScalar ⟨.i32, false, truncateBits .i32 bsh⟩ =
          decodeScalar ⟨.i32, false, bsh⟩ := by
        unfold decodeScalar; rw [truncateBits_idem]
      have hEqOp : evalBinOp .shr (.scalar ⟨w, false, ba⟩)
          (.scalar ⟨.i32, false, bsh⟩) =
          evalBinOp .shr (.scalar ⟨w, false, truncateBits w ba⟩)
            (.scalar ⟨.i32, false, truncateBits .i32 bsh⟩) := by
        unfold evalBinOp BinOp.isShift
        dsimp only
        rw [hDecTrA, hDecTrS]
      rw [hEqOp, evalBinOp_shr_unsigned_eq w .i32 haLt hsLt]
      have hShLt : Nat.shiftRight (truncateBits w ba).toNat
          (Nat.mod (truncateBits .i32 bsh).toNat w.bitWidth) < uintMod w :=
        Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) haLt
      unfold specUintWrappingShr
      rw [nat_mod_eq_of_lt haLt]
      unfold uintVal
      dsimp only
      rw [← mkUint_eq_ofNat_of_lt hShLt]

private theorem evalBinOp_shr1_mkUint {w : IntWidth} {x : Nat}
    (hX : x < uintMod w) :
    evalBinOp .shr (.scalar (mkUint w x)) (.scalar (mkUint .i32 1)) =
      .ok (.scalar (mkUint w (Nat.shiftRight x 1))) := by
  have h := evalBinOp_shr_uint (w := w) (a := mkUint w x) (sh := mkUint .i32 1)
    rfl rfl rfl rfl
  rw [uintVal_mkUint, uintVal_mkUint, nat_mod_eq_of_lt hX,
    nat_mod_eq_of_lt (one_lt_uintMod .i32)] at h
  unfold specUintWrappingShr at h
  rw [nat_mod_eq_of_lt hX, nat_mod_eq_of_lt (one_lt_bitWidth w)] at h
  exact h

private theorem evalBinOp_shr_idx_uint {w : IntWidth} {a : ScalarVal} {k : Nat}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hkW : k < w.bitWidth) :
    evalBinOp .shr (.scalar a) (.scalar (mkUint .i32 k)) =
      .ok (.scalar (mkUint w (Nat.shiftRight (uintVal a) k))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hk32 : k < uintMod .i32 := Nat.lt_trans hkW (bitWidth_lt_u32Mod w)
  have h := evalBinOp_shr_uint haW haS rfl rfl (sh := mkUint .i32 k)
  rw [uintVal_mkUint, nat_mod_eq_of_lt hk32] at h
  unfold specUintWrappingShr at h
  rw [nat_mod_eq_of_lt hALt, nat_mod_eq_of_lt hkW] at h
  exact h

private theorem nb_goto_ok {body : Body} {bb : BasicBlock}
    {b i : Nat} {l : List LocalSlot} {cm : CallerMemory}
    {target : BasicBlockId}
    (hBB : Trusted.MirSemantics.getElem? body.basicBlocks b = some bb)
    (hStmt : Trusted.MirSemantics.getElem? bb.statements i = none)
    (hEnd : Nat.beq i bb.statements.length = true)
    (hTerm : bb.terminator = .goto target) :
    evalStepV2 (stdlibProg body) (stdlibState cm b i l) =
      .step (stdlibState cm target 0 l) :=
  evalStepV2_goto (p := stdlibProg body) (body := body) rfl hBB hStmt hEnd hTerm

private theorem nb_evalOperandToSlotV2_const_uint {bodyLocals : List MirTy}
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

private theorem nb_evalPrimitiveOperandV2_const_uint
    {bodyLocals : List MirTy} {locals : List LocalSlot} {mem : MemoryState}
    {w : IntWidth} {k : Nat} (hLt : k < uintMod w) :
    evalPrimitiveOperandV2 bodyLocals locals mem
        (.constant ⟨.int w false, .scalar (BitVec.ofNat 128 k)⟩) =
      .ok (.scalar (mkUint w k), locals, mem) := by
  unfold evalPrimitiveOperandV2
  rw [nb_evalOperandToSlotV2_const_uint hLt]
  dsimp only
  have hPrim : (!isPrimitiveReadableTy (.int w false)) = false := rfl
  rw [hPrim]
  rfl

private theorem nb_evalOperandToSlotV2_copy_local {bodyLocals : List MirTy}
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
  have hNotSupp : (!isSupportedV2LocalTy ty) = false := by rw [hSupp]; rfl
  rw [hNotSupp]
  rfl

private theorem evalRvalue_cast_uint_to_u32 {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {w : IntWidth}
    {v : Nat} {lid : Nat}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.int w false))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some (.scalar (mkUint w v)))))
    (hV : v < uintMod w) (hV32 : v < uintMod .i32) :
    evalRvalueV2 bodyLocals locals mem (.int .i32 false)
        (.cast .intToInt (.copy ⟨lid, []⟩) (.int .i32 false)) =
      .ok (.scalar (mkUint .i32 v), locals, mem) := by
  have hSuppW : isSupportedV2LocalTy (.int w false) = true := by
    cases w <;> rfl
  have hOp : evalOperandToSlotV2 bodyLocals locals mem (.copy ⟨lid, []⟩) =
      .ok (.int w false, some (.scalar (mkUint w v)), locals, mem) :=
    nb_evalOperandToSlotV2_copy_local hTy hSlot hSuppW
  have hIntLike : isIntLikeTy (.int w false) = true := by cases w <;> rfl
  have hCast : evalIntToIntCast (.scalar (mkUint w v)) (.int .i32 false) =
      .ok (.scalar (mkUint .i32 v)) := by
    rw [mkUint_eq_ofNat_of_lt hV, evalIntToIntCast_unsigned w .i32 false]
    have hV128 : v < Nat.pow 2 128 := Nat.lt_of_lt_of_le hV (uintMod_le_pow128 w)
    rw [bv_toNat_ofNat_of_lt hV128, nat_mod_eq_of_lt hV, nat_mod_eq_of_lt hV32,
      ← mkUint_eq_ofNat_of_lt hV32]
  unfold evalRvalueV2
  dsimp only
  rw [hOp]
  dsimp only
  rw [hIntLike, ite_false_of (fun hc => by cases hc), hCast]

/-! ## Operational Execution Proofs (Profile v2) -/

/-- `uN::checked_mul` executes cleanly in Profile v2 for `u32`, `u64`, `usize`,
preserves caller memory, and returns
`optUintVal w (specUintCheckedMul w (uintVal a) (uintVal b))`. -/
theorem uintCheckedMul_exec (w : IntWidth) (hw : isStdlibUintWidth w = true)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintCheckedMulBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal w (specUintCheckedMul w (uintVal a) (uintVal b))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  have hInit : initStateV2 (stdlibProg (uintCheckedMulBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none]) := by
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
  have hBin := evalBinOp_mulWithOverflow_uint hw haW haS hbW hbS
  let prodSv := mkUint w (uintVal a * uintVal b)
  have hProdChk : checkValV2 (.scalar prodSv) (.int w false) = true :=
    checkValV2_mkUint w (uintVal a * uintVal b)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.tuple [.scalar prodSv,
       .bool (!Nat.blt (uintVal a * uintVal b) (uintMod w))]))])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate none])
        (v := .tuple [.scalar prodSv,
          .bool (!Nat.blt (uintVal a * uintVal b) (uintMod w))])
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hBin)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_tuple2 hProdChk rfl) rfl rfl)
        rfl
  have hOptRefl : MirTy.beq (.option (.int w false))
      (.option (.int w false)) = true := by cases w <;> rfl
  unfold specUintCheckedMul
  cases hLt : Nat.blt (uintVal a * uintVal b) (uintMod w) with
  | true =>
    dsimp only [optUintVal]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar prodSv, .bool false]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.optionVal (some (.scalar prodSv)))),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar prodSv, .bool false]))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar prodSv, .bool false]))])
        (v := .optionVal (some (.scalar prodSv)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_some_ok hOptRefl
          (stdlib_evalOperandToSlotV2_copy_field rfl rfl
            (stdlib_projectValFieldV2_tuple2_fst (mirTy_int_beq_refl w false)))
          (mirTy_int_beq_refl w false) hProdChk)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hProdChk)
          rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done
        (out := .returned ⟨.optionVal (some (.scalar prodSv)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    dsimp only [optUintVal]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar prodSv, .bool true]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar prodSv, .bool true]))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar prodSv, .bool true]))])
        (v := .optionVal none)
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok hOptRefl)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

theorem u32_checkedMul_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintCheckedMulBody .i32)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal .i32 (specUintCheckedMul .i32 (uintVal a) (uintVal b))) :=
  uintCheckedMul_exec .i32 rfl cm a b hCM hA hB

theorem u64_checkedMul_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintCheckedMulBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal .i64 (specUintCheckedMul .i64 (uintVal a) (uintVal b))) :=
  uintCheckedMul_exec .i64 rfl cm a b hCM hA hB

theorem usize_checkedMul_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true) :
    PureStdlibResultV2 (uintCheckedMulBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal .isize
        (specUintCheckedMul .isize (uintVal a) (uintVal b))) :=
  uintCheckedMul_exec .isize rfl cm a b hCM hA hB

/-- `uN::checked_shl` executes cleanly in Profile v2 for any `IntWidth`,
preserves caller memory, and returns
`optUintVal w (specUintCheckedShl w (uintVal a) (uintVal sh))`. -/
theorem uintCheckedShl_exec (w : IntWidth) (cm : CallerMemory)
    (a sh : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hSh : checkVal (.scalar sh) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintCheckedShlBody w)
      { args := [.scalar a, .scalar sh], callerMem := cm }
      (optUintVal w (specUintCheckedShl w (uintVal a) (uintVal sh))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hsW, hsS, _⟩ := checkVal_uint_elim hSh
  have hInit : initStateV2 (stdlibProg (uintCheckedShlBody w))
      { args := [.scalar a, .scalar sh], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar sh)), .immediate none, .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar sh]
        [.int w false, .int .i32 false] = true := by
      change (checkVal (.scalar a) (.int w false) &&
        (checkVal (.scalar sh) (.int .i32 false) && true)) = true
      rw [hA, hSh]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  have hWLt32 : w.bitWidth < uintMod .i32 := bitWidth_lt_u32Mod w
  have hUValW : uintVal (mkUint .i32 w.bitWidth) = w.bitWidth := by
    rw [uintVal_mkUint, nat_mod_eq_of_lt hWLt32]
  have hCmp : evalBinOp .lt (.scalar sh) (.scalar (mkUint .i32 w.bitWidth)) =
      .ok (.bool (Nat.blt (uintVal sh) w.bitWidth)) := by
    rw [evalBinOp_lt_u32 hsW hsS rfl rfl, hUValW]
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar sh)),
     .immediate (some (.bool (Nat.blt (uintVal sh) w.bitWidth))),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (nb_evalPrimitiveOperandV2_const_uint hWLt32) hCmp)
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
  have hOptRefl : MirTy.beq (.option (.int w false))
      (.option (.int w false)) = true := by cases w <;> rfl
  unfold specUintCheckedShl
  cases hLt : Nat.blt (uintVal sh) w.bitWidth with
  | true =>
    have hLtP := (nat_blt_iff _ _).mp hLt
    dsimp only [optUintVal]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar sh)), .immediate (some (.bool true)),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    have hShOp := evalBinOp_shl_uint haW haS hsW hsS
    have hModW : specUintWrappingShl w (uintVal a) (uintVal sh) =
        Nat.mod (Nat.shiftLeft (uintVal a) (uintVal sh)) (uintMod w) := by
      unfold specUintWrappingShl
      rw [nat_mod_eq_of_lt hLtP]
    rw [hModW] at hShOp
    let resSv := mkUint w (Nat.mod (Nat.shiftLeft (uintVal a) (uintVal sh))
      (uintMod w))
    have hResChk : checkValV2 (.scalar resSv) (.int w false) = true :=
      checkValV2_mkUint w _
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar sh)), .immediate (some (.bool true)),
       .immediate (some (.scalar resSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
            (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl) hShOp)
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate (some (.optionVal (some (.scalar resSv)))),
       .immediate (some (.scalar a)), .immediate (some (.scalar sh)),
       .immediate (some (.bool true)), .immediate (some (.scalar resSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_some_ok hOptRefl
          (nb_evalOperandToSlotV2_copy_local rfl rfl
            (by cases w <;> rfl))
          (mirTy_int_beq_refl w false) hResChk)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hResChk)
          rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done
        (out := .returned ⟨.optionVal (some (.scalar resSv)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    dsimp only [optUintVal]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar sh)), .immediate (some (.bool false)),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)),
       .immediate (some (.scalar a)), .immediate (some (.scalar sh)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok hOptRefl)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `uN::wrapping_shl` executes cleanly in Profile v2 for any `IntWidth`,
preserves caller memory, and returns
`mkUint w (specUintWrappingShl w (uintVal a) (uintVal sh))`. -/
theorem uintWrappingShl_exec (w : IntWidth) (cm : CallerMemory)
    (a sh : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hSh : checkVal (.scalar sh) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintWrappingShlBody w)
      { args := [.scalar a, .scalar sh], callerMem := cm }
      (.scalar (mkUint w (specUintWrappingShl w (uintVal a) (uintVal sh)))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hsW, hsS, _⟩ := checkVal_uint_elim hSh
  have hInit : initStateV2 (stdlibProg (uintWrappingShlBody w))
      { args := [.scalar a, .scalar sh], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar sh))]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar sh]
        [.int w false, .int .i32 false] = true := by
      change (checkVal (.scalar a) (.int w false) &&
        (checkVal (.scalar sh) (.int .i32 false) && true)) = true
      rw [hA, hSh]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let resSv := mkUint w (specUintWrappingShl w (uintVal a) (uintVal sh))
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
     .immediate (some (.scalar sh))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (evalBinOp_shl_uint haW haS hsW hsS))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

/-- `uN::wrapping_shr` executes cleanly in Profile v2 for any `IntWidth`,
preserves caller memory, and returns
`mkUint w (specUintWrappingShr w (uintVal a) (uintVal sh))`. -/
theorem uintWrappingShr_exec (w : IntWidth) (cm : CallerMemory)
    (a sh : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hSh : checkVal (.scalar sh) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintWrappingShrBody w)
      { args := [.scalar a, .scalar sh], callerMem := cm }
      (.scalar (mkUint w (specUintWrappingShr w (uintVal a) (uintVal sh)))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hsW, hsS, _⟩ := checkVal_uint_elim hSh
  have hInit : initStateV2 (stdlibProg (uintWrappingShrBody w))
      { args := [.scalar a, .scalar sh], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar sh))]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar sh]
        [.int w false, .int .i32 false] = true := by
      change (checkVal (.scalar a) (.int w false) &&
        (checkVal (.scalar sh) (.int .i32 false) && true)) = true
      rw [hA, hSh]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let resSv := mkUint w (specUintWrappingShr w (uintVal a) (uintVal sh))
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
     .immediate (some (.scalar sh))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
          (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (evalBinOp_shr_uint haW haS hsW hsS))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w _) rfl rfl) rfl
  apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

private theorem countOnes_loop_runs (w : IntWidth) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) (a : ScalarVal)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    ∀ (rem acc cur : Nat) (o4 o5 o6 o7 o8 o9 : Option Val),
      cur < uintMod w → acc + rem ≤ w.bitWidth →
      RunsV2 (stdlibProg (uintCountOnesBody w))
        (fun o => o = .returned
          ⟨.scalar (mkUint .i32 (acc + countOnesFrom cur rem)), cm⟩)
        (stdlibState cm 1 0
          [.immediate (some (.scalar (mkUint .i32 acc))),
           .immediate (some (.scalar a)),
           .immediate (some (.scalar (mkUint .i32 rem))),
           .immediate (some (.scalar (mkUint w cur))),
           .immediate o4, .immediate o5, .immediate o6,
           .immediate o7, .immediate o8, .immediate o9]) := by
  have h0Lt32 : (0 : Nat) < uintMod .i32 := uintMod_pos .i32
  have h1Lt32 : (1 : Nat) < uintMod .i32 := one_lt_uintMod .i32
  have h1LtW : (1 : Nat) < uintMod w := one_lt_uintMod w
  intro rem
  induction rem with
  | zero =>
    intro acc cur o4 o5 o6 o7 o8 o9 _ _
    have hEq0 : evalBinOp .eq (.scalar (mkUint .i32 0))
        (.scalar (mkUint .i32 0)) = .ok (.bool true) := by
      rw [evalBinOp_eq_uint (w := .i32) rfl rfl rfl rfl, nat_beq_refl]
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 0))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool true)),
       .immediate o5, .immediate o6, .immediate o7, .immediate o8,
       .immediate o9])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (nb_evalPrimitiveOperandV2_const_uint h0Lt32) hEq0)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 3 0
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 0))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool true)),
       .immediate o5, .immediate o6, .immediate o7, .immediate o8,
       .immediate o9])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    unfold countOnesFrom
    rw [Nat.add_zero]
    apply runsV2_done (out := .returned ⟨.scalar (mkUint .i32 acc), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | succ k ih =>
    intro acc cur o4 o5 o6 o7 o8 o9 hCurLt hBound
    have hK1LtW : k + 1 ≤ w.bitWidth :=
      Nat.le_trans (Nat.le_add_left (k + 1) acc) hBound
    have hK1Lt32 : k + 1 < uintMod .i32 :=
      Nat.lt_of_le_of_lt hK1LtW (bitWidth_lt_u32Mod w)
    have hKLt32 : k < uintMod .i32 :=
      Nat.lt_trans (Nat.lt_succ_self k) hK1Lt32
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
    have hEqF : evalBinOp .eq (.scalar (mkUint .i32 (k + 1)))
        (.scalar (mkUint .i32 0)) = .ok (.bool false) := by
      rw [evalBinOp_eq_uint (w := .i32) rfl rfl rfl rfl, hUValK1, hUVal0]
      rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate o5, .immediate o6, .immediate o7, .immediate o8,
       .immediate o9])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (nb_evalPrimitiveOperandV2_const_uint h0Lt32) hEqF)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate o5, .immediate o6, .immediate o7, .immediate o8,
       .immediate o9])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    -- bb2 stmt 0: _5 = _2 - 1 = k
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate o6, .immediate o7, .immediate o8, .immediate o9])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (nb_evalPrimitiveOperandV2_const_uint h1Lt32)
          (evalBinOp_sub_u32_one hK1Lt32))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 k) rfl rfl)
        rfl
    -- bb2 stmt 1: _6 = _3 & 1
    let bit := Nat.land cur 1
    have hBitLe : bit ≤ 1 := Anneal.NatBitwise.land_le_right cur 1
    have hBitLtW : bit < uintMod w := Nat.lt_of_le_of_lt hBitLe h1LtW
    have hBitLt32 : bit < uintMod .i32 := Nat.lt_of_le_of_lt hBitLe h1Lt32
    apply runsV2_step (s' := stdlibState cm 2 2
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate o7, .immediate o8, .immediate o9])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
            (by cases w <;> rfl) (by cases w <;> rfl))
          (nb_evalPrimitiveOperandV2_const_uint h1LtW)
          (evalBinOp_bitAnd_one_uint hCurLt))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w bit) rfl rfl)
        rfl
    -- bb2 stmt 2: _7 = _6 as u32
    apply runsV2_step (s' := stdlibState cm 2 3
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate o8, .immediate o9])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalue_cast_uint_to_u32 (by cases w <;> rfl) rfl hBitLtW hBitLt32)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 bit) rfl rfl)
        rfl
    -- bb2 stmt 3: _8 = _0 + _7 = acc + bit
    have hAccBitLt32 : acc + bit < uintMod .i32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hBitLe acc) hAcc1Lt32
    apply runsV2_step (s' := stdlibState cm 2 4
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate o9])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (evalBinOp_add_u32_no_ovf hAccLt32 hBitLt32 hAccBitLt32))
        (stdlib_writePlaceDestV2_local_imm
          (checkValV2_mkUint .i32 (acc + bit)) rfl rfl)
        rfl
    -- bb2 stmt 4: _0 = _8
    apply runsV2_step (s' := stdlibState cm 2 5
      [.immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate o9])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (nb_evalOperandToSlotV2_copy_local rfl rfl rfl) rfl)
        (stdlib_writePlaceDestV2_local_imm
          (checkValV2_mkUint .i32 (acc + bit)) rfl rfl)
        rfl
    -- bb2 stmt 5: _9 = _3 >> 1
    let nextCur := Nat.shiftRight cur 1
    have hNextCurLt : nextCur < uintMod w :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hCurLt
    apply runsV2_step (s' := stdlibState cm 2 6
      [.immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint w nextCur)))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
            (by cases w <;> rfl) (by cases w <;> rfl))
          (nb_evalPrimitiveOperandV2_const_uint h1Lt32)
          (evalBinOp_shr1_mkUint hCurLt))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w nextCur) rfl rfl)
        rfl
    -- bb2 stmt 6: _3 = _9
    apply runsV2_step (s' := stdlibState cm 2 7
      [.immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w nextCur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint w nextCur)))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (nb_evalOperandToSlotV2_copy_local rfl rfl
            (by cases w <;> rfl))
          (mirTy_int_beq_refl w false))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w nextCur) rfl rfl)
        rfl
    -- bb2 stmt 7: _2 = _5
    apply runsV2_step (s' := stdlibState cm 2 8
      [.immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w nextCur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint w nextCur)))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (nb_evalOperandToSlotV2_copy_local rfl rfl rfl) rfl)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 k) rfl rfl)
        rfl
    -- bb2 term: goto bb1
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w nextCur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint w nextCur)))])
    · exact nb_goto_ok rfl rfl rfl rfl
    have hNextBound : (acc + bit) + k ≤ w.bitWidth :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hBitLe acc) k)
        (by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hBound)
    have hRec := ih (acc + bit) nextCur
      (some (.bool false))
      (some (.scalar (mkUint .i32 k)))
      (some (.scalar (mkUint w bit)))
      (some (.scalar (mkUint .i32 bit)))
      (some (.scalar (mkUint .i32 (acc + bit))))
      (some (.scalar (mkUint w nextCur)))
      hNextCurLt hNextBound
    unfold countOnesFrom
    rw [← Nat.add_assoc]
    exact hRec

/-- `uN::count_ones` executes cleanly in Profile v2 for any `IntWidth`,
preserves caller memory, and returns
`mkUint .i32 (specUintCountOnes w (uintVal a))`. -/
theorem uintCountOnes_exec (w : IntWidth) (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    PureStdlibResultV2 (uintCountOnesBody w)
      { args := [.scalar a], callerMem := cm }
      (.scalar (mkUint .i32 (specUintCountOnes w (uintVal a)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  have hInit : initStateV2 (stdlibProg (uintCountOnesBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)), .immediate none,
         .immediate none, .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none, .immediate none]) := by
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
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hMkA : mkUint w (uintVal a) = a := mkUint_uintVal_eq haW haS haWf
  -- bb0 stmt 0: _0 = 0
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar (mkUint .i32 0))),
     .immediate (some (.scalar a)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (nb_evalOperandToSlotV2_const_uint h0Lt32) rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 0) rfl rfl) rfl
  -- bb0 stmt 1: _2 = w.bitWidth
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate (some (.scalar (mkUint .i32 0))),
     .immediate (some (.scalar a)),
     .immediate (some (.scalar (mkUint .i32 w.bitWidth))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (nb_evalOperandToSlotV2_const_uint hWLt32) rfl)
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_mkUint .i32 w.bitWidth) rfl rfl) rfl
  -- bb0 stmt 2: _3 = _1
  apply runsV2_step (s' := stdlibState cm 0 3
    [.immediate (some (.scalar (mkUint .i32 0))),
     .immediate (some (.scalar a)),
     .immediate (some (.scalar (mkUint .i32 w.bitWidth))),
     .immediate (some (.scalar (mkUint w (uintVal a)))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none])
  · rw [hMkA]
    exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (nb_evalOperandToSlotV2_copy_local rfl rfl
          (by cases w <;> rfl))
        (mirTy_int_beq_refl w false))
      (stdlib_writePlaceDestV2_local_imm (by rw [← hMkA]; exact checkValV2_mkUint w _)
        rfl rfl)
      rfl
  -- bb0 term: goto bb1
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.scalar (mkUint .i32 0))),
     .immediate (some (.scalar a)),
     .immediate (some (.scalar (mkUint .i32 w.bitWidth))),
     .immediate (some (.scalar (mkUint w (uintVal a)))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none])
  · exact nb_goto_ok rfl rfl rfl rfl
  have hSpecEq : specUintCountOnes w (uintVal a) =
      0 + countOnesFrom (uintVal a) w.bitWidth := by
    unfold specUintCountOnes
    rw [nat_mod_eq_of_lt hALt, Nat.zero_add]
  rw [hSpecEq]
  exact countOnes_loop_runs w cm hCM a hA w.bitWidth 0 (uintVal a)
    none none none none none none hALt (by rw [Nat.zero_add]; exact Nat.le_refl _)

private theorem trailingZeros_loop_runs (w : IntWidth) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) (a : ScalarVal)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    ∀ (rem acc : Nat) (o3 o4 o5 o6 o7 o8 : Option Val),
      acc + rem ≤ w.bitWidth →
      RunsV2 (stdlibProg (uintTrailingZerosBody w))
        (fun o => o = .returned
          ⟨.scalar (mkUint .i32
            (acc + trailingZerosFrom (Nat.shiftRight (uintVal a) acc) rem)), cm⟩)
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
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 0))),
       .immediate (some (.bool true)), .immediate o4, .immediate o5,
       .immediate o6, .immediate o7, .immediate o8])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (nb_evalPrimitiveOperandV2_const_uint h0Lt32) hEq0)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 4 0
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 0))),
       .immediate (some (.bool true)), .immediate o4, .immediate o5,
       .immediate o6, .immediate o7, .immediate o8])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    unfold trailingZerosFrom
    rw [Nat.add_zero]
    apply runsV2_done (out := .returned ⟨.scalar (mkUint .i32 acc), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | succ k ih =>
    intro acc o3 o4 o5 o6 o7 o8 hBound
    have hK1LtW : k + 1 ≤ w.bitWidth :=
      Nat.le_trans (Nat.le_add_left (k + 1) acc) hBound
    have hK1Lt32 : k + 1 < uintMod .i32 :=
      Nat.lt_of_le_of_lt hK1LtW (bitWidth_lt_u32Mod w)
    have hAccLtW : acc < w.bitWidth :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) hBound
    have hAccLt32 : acc < uintMod .i32 :=
      Nat.lt_trans hAccLtW (bitWidth_lt_u32Mod w)
    have hAcc1Lt32 : acc + 1 < uintMod .i32 := by
      have hLe : acc + 1 ≤ acc + (k + 1) :=
        Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) acc
      exact Nat.lt_of_le_of_lt (Nat.le_trans hLe hBound) (bitWidth_lt_u32Mod w)
    have hUValK1 : uintVal (mkUint .i32 (k + 1)) = k + 1 := by
      rw [uintVal_mkUint, nat_mod_eq_of_lt hK1Lt32]
    have hUVal0 : uintVal (mkUint .i32 0) = 0 := by
      rw [uintVal_mkUint, nat_mod_eq_of_lt h0Lt32]
    have hUVal1W : uintVal (mkUint w 1) = 1 := by
      rw [uintVal_mkUint, nat_mod_eq_of_lt h1LtW]
    have hEqF : evalBinOp .eq (.scalar (mkUint .i32 (k + 1)))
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
          (nb_evalPrimitiveOperandV2_const_uint h0Lt32) hEqF)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate (some (.scalar (mkUint .i32 acc))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.bool false)), .immediate o4, .immediate o5,
       .immediate o6, .immediate o7, .immediate o8])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    -- bb2 stmt 0: _4 = _2 - 1 = k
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
          (nb_evalPrimitiveOperandV2_const_uint h1Lt32)
          (evalBinOp_sub_u32_one hK1Lt32))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 k) rfl rfl)
        rfl
    -- bb2 stmt 1: _5 = _1 >> _0
    let sh := Nat.shiftRight (uintVal a) acc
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
          (evalBinOp_shr_idx_uint hA hAccLtW))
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
          (nb_evalPrimitiveOperandV2_const_uint h1LtW)
          (evalBinOp_bitAnd_one_uint hShLt))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w bit) rfl rfl) rfl
    -- bb2 stmt 3: _7 = (_6 == 1)
    have hUValBit : uintVal (mkUint w bit) = bit := by
      rw [uintVal_mkUint, nat_mod_eq_of_lt hBitLt]
    have hBitEq : evalBinOp .eq (.scalar (mkUint w bit)) (.scalar (mkUint w 1)) =
        .ok (.bool (Nat.beq bit 1)) := by
      rw [evalBinOp_eq_uint (w := w) rfl rfl rfl rfl, hUValBit, hUVal1W]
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
          (nb_evalPrimitiveOperandV2_const_uint h1LtW) hBitEq)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    unfold trailingZerosFrom
    cases hIsOne : Nat.beq bit 1 with
    | true =>
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate (some (.scalar (mkUint .i32 acc))),
         .immediate (some (.scalar a)),
         .immediate (some (.scalar (mkUint .i32 (k + 1)))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 k))),
         .immediate (some (.scalar (mkUint w sh))),
         .immediate (some (.scalar (mkUint w bit))),
         .immediate (some (.bool true)), .immediate o8])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      rw [Nat.add_zero]
      apply runsV2_done (out := .returned ⟨.scalar (mkUint .i32 acc), cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · rfl
    | false =>
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate (some (.scalar (mkUint .i32 acc))),
         .immediate (some (.scalar a)),
         .immediate (some (.scalar (mkUint .i32 (k + 1)))),
         .immediate (some (.bool false)),
         .immediate (some (.scalar (mkUint .i32 k))),
         .immediate (some (.scalar (mkUint w sh))),
         .immediate (some (.scalar (mkUint w bit))),
         .immediate (some (.bool false)), .immediate o8])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      -- bb3 stmt 0: _8 = _0 + 1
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
            (nb_evalPrimitiveOperandV2_const_uint h1Lt32)
            (evalBinOp_add_u32_no_ovf hAccLt32 h1Lt32 hAcc1Lt32))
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
            (nb_evalOperandToSlotV2_copy_local rfl rfl rfl) rfl)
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
            (nb_evalOperandToSlotV2_copy_local rfl rfl rfl) rfl)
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
      · exact nb_goto_ok rfl rfl rfl rfl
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
      rw [nat_shiftRight_succ_eq (uintVal a) acc] at hRec
      rw [Nat.add_assoc acc 1 (trailingZerosFrom (Nat.shiftRight sh 1) k)] at hRec
      exact hRec

/-- `uN::trailing_zeros` executes cleanly in Profile v2 for any `IntWidth`,
preserves caller memory, and returns
`mkUint .i32 (specUintTrailingZeros w (uintVal a))`. -/
theorem uintTrailingZeros_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    PureStdlibResultV2 (uintTrailingZerosBody w)
      { args := [.scalar a], callerMem := cm }
      (.scalar (mkUint .i32 (specUintTrailingZeros w (uintVal a)))) := by
  let ⟨haW, _, _⟩ := checkVal_uint_elim hA
  have hInit : initStateV2 (stdlibProg (uintTrailingZerosBody w))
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
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar (mkUint .i32 0))),
     .immediate (some (.scalar a)), .immediate none, .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (nb_evalOperandToSlotV2_const_uint h0Lt32) rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 0) rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate (some (.scalar (mkUint .i32 0))),
     .immediate (some (.scalar a)),
     .immediate (some (.scalar (mkUint .i32 w.bitWidth))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (nb_evalOperandToSlotV2_const_uint hWLt32) rfl)
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_mkUint .i32 w.bitWidth) rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.scalar (mkUint .i32 0))),
     .immediate (some (.scalar a)),
     .immediate (some (.scalar (mkUint .i32 w.bitWidth))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none])
  · exact nb_goto_ok rfl rfl rfl rfl
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hSh0 : Nat.shiftRight (uintVal a) 0 = uintVal a := rfl
  have hSpecEq : specUintTrailingZeros w (uintVal a) =
      0 + trailingZerosFrom (Nat.shiftRight (uintVal a) 0) w.bitWidth := by
    unfold specUintTrailingZeros
    rw [nat_mod_eq_of_lt hALt, hSh0, Nat.zero_add]
  rw [hSpecEq]
  exact trailingZeros_loop_runs w cm hCM a hA w.bitWidth 0
    none none none none none none (by rw [Nat.zero_add]; exact Nat.le_refl _)

private theorem isPowerOfTwo_loop_runs (w : IntWidth) (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) (a : ScalarVal)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    ∀ (rem acc cur : Nat) (o0 o4 o5 o6 o7 o8 o10 : Option Val),
      cur < uintMod w → acc + rem ≤ w.bitWidth →
      RunsV2 (stdlibProg (uintIsPowerOfTwoBody w))
        (fun o => o = .returned
          ⟨.bool (Nat.beq (acc + countOnesFrom cur rem) 1), cm⟩)
        (stdlibState cm 1 0
          [.immediate o0,
           .immediate (some (.scalar a)),
           .immediate (some (.scalar (mkUint .i32 rem))),
           .immediate (some (.scalar (mkUint w cur))),
           .immediate o4, .immediate o5, .immediate o6, .immediate o7,
           .immediate o8, .immediate (some (.scalar (mkUint .i32 acc))),
           .immediate o10]) := by
  have h0Lt32 : (0 : Nat) < uintMod .i32 := uintMod_pos .i32
  have h1Lt32 : (1 : Nat) < uintMod .i32 := one_lt_uintMod .i32
  have h1LtW : (1 : Nat) < uintMod w := one_lt_uintMod w
  intro rem
  induction rem with
  | zero =>
    intro acc cur o0 o4 o5 o6 o7 o8 o10 _ hBound
    have hAccLt32 : acc < uintMod .i32 :=
      Nat.lt_of_le_of_lt (by rw [Nat.add_zero] at hBound; exact hBound)
        (bitWidth_lt_u32Mod w)
    have hEq0 : evalBinOp .eq (.scalar (mkUint .i32 0))
        (.scalar (mkUint .i32 0)) = .ok (.bool true) := by
      rw [evalBinOp_eq_uint (w := .i32) rfl rfl rfl rfl, nat_beq_refl]
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 0))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool true)), .immediate o5, .immediate o6,
       .immediate o7, .immediate o8,
       .immediate (some (.scalar (mkUint .i32 acc))), .immediate o10])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (nb_evalPrimitiveOperandV2_const_uint h0Lt32) hEq0)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 3 0
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 0))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool true)), .immediate o5, .immediate o6,
       .immediate o7, .immediate o8,
       .immediate (some (.scalar (mkUint .i32 acc))), .immediate o10])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    have hUValAcc : uintVal (mkUint .i32 acc) = acc := by
      rw [uintVal_mkUint, nat_mod_eq_of_lt hAccLt32]
    have hUVal1 : uintVal (mkUint .i32 1) = 1 := by
      rw [uintVal_mkUint, nat_mod_eq_of_lt h1Lt32]
    have hEq1 : evalBinOp .eq (.scalar (mkUint .i32 acc))
        (.scalar (mkUint .i32 1)) = .ok (.bool (Nat.beq acc 1)) := by
      rw [evalBinOp_eq_uint (w := .i32) rfl rfl rfl rfl, hUValAcc, hUVal1]
    unfold countOnesFrom
    rw [Nat.add_zero]
    apply runsV2_step (s' := stdlibState cm 3 1
      [.immediate (some (.bool (Nat.beq acc 1))),
       .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 0))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool true)), .immediate o5, .immediate o6,
       .immediate o7, .immediate o8,
       .immediate (some (.scalar (mkUint .i32 acc))), .immediate o10])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (nb_evalPrimitiveOperandV2_const_uint h1Lt32) hEq1)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    apply runsV2_done (out := .returned ⟨.bool (Nat.beq acc 1), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | succ k ih =>
    intro acc cur o0 o4 o5 o6 o7 o8 o10 hCurLt hBound
    have hK1LtW : k + 1 ≤ w.bitWidth :=
      Nat.le_trans (Nat.le_add_left (k + 1) acc) hBound
    have hK1Lt32 : k + 1 < uintMod .i32 :=
      Nat.lt_of_le_of_lt hK1LtW (bitWidth_lt_u32Mod w)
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
    have hEqF : evalBinOp .eq (.scalar (mkUint .i32 (k + 1)))
        (.scalar (mkUint .i32 0)) = .ok (.bool false) := by
      rw [evalBinOp_eq_uint (w := .i32) rfl rfl rfl rfl, hUValK1, hUVal0]
      rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)), .immediate o5, .immediate o6,
       .immediate o7, .immediate o8,
       .immediate (some (.scalar (mkUint .i32 acc))), .immediate o10])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (nb_evalPrimitiveOperandV2_const_uint h0Lt32) hEqF)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)), .immediate o5, .immediate o6,
       .immediate o7, .immediate o8,
       .immediate (some (.scalar (mkUint .i32 acc))), .immediate o10])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate o6, .immediate o7, .immediate o8,
       .immediate (some (.scalar (mkUint .i32 acc))), .immediate o10])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (nb_evalPrimitiveOperandV2_const_uint h1Lt32)
          (evalBinOp_sub_u32_one hK1Lt32))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 k) rfl rfl) rfl
    let bit := Nat.land cur 1
    have hBitLe : bit ≤ 1 := Anneal.NatBitwise.land_le_right cur 1
    have hBitLtW : bit < uintMod w := Nat.lt_of_le_of_lt hBitLe h1LtW
    have hBitLt32 : bit < uintMod .i32 := Nat.lt_of_le_of_lt hBitLe h1Lt32
    apply runsV2_step (s' := stdlibState cm 2 2
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate o7, .immediate o8,
       .immediate (some (.scalar (mkUint .i32 acc))), .immediate o10])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
            (by cases w <;> rfl) (by cases w <;> rfl))
          (nb_evalPrimitiveOperandV2_const_uint h1LtW)
          (evalBinOp_bitAnd_one_uint hCurLt))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w bit) rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 3
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate o8,
       .immediate (some (.scalar (mkUint .i32 acc))), .immediate o10])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (evalRvalue_cast_uint_to_u32 (by cases w <;> rfl) rfl hBitLtW hBitLt32)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 bit) rfl rfl) rfl
    have hAccBitLt32 : acc + bit < uintMod .i32 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hBitLe acc) hAcc1Lt32
    apply runsV2_step (s' := stdlibState cm 2 4
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint .i32 acc))), .immediate o10])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (evalBinOp_add_u32_no_ovf hAccLt32 hBitLt32 hAccBitLt32))
        (stdlib_writePlaceDestV2_local_imm
          (checkValV2_mkUint .i32 (acc + bit)) rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 5
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))), .immediate o10])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (nb_evalOperandToSlotV2_copy_local rfl rfl rfl) rfl)
        (stdlib_writePlaceDestV2_local_imm
          (checkValV2_mkUint .i32 (acc + bit)) rfl rfl) rfl
    let nextCur := Nat.shiftRight cur 1
    have hNextCurLt : nextCur < uintMod w :=
      Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hCurLt
    apply runsV2_step (s' := stdlibState cm 2 6
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w cur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint w nextCur)))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl
            (by cases w <;> rfl) (by cases w <;> rfl))
          (nb_evalPrimitiveOperandV2_const_uint h1Lt32)
          (evalBinOp_shr1_mkUint hCurLt))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w nextCur) rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 7
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 (k + 1)))),
       .immediate (some (.scalar (mkUint w nextCur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint w nextCur)))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (nb_evalOperandToSlotV2_copy_local rfl rfl
            (by cases w <;> rfl)) (mirTy_int_beq_refl w false))
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint w nextCur) rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 8
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w nextCur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint w nextCur)))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (nb_evalOperandToSlotV2_copy_local rfl rfl rfl) rfl)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 k) rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate o0, .immediate (some (.scalar a)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w nextCur))),
       .immediate (some (.bool false)),
       .immediate (some (.scalar (mkUint .i32 k))),
       .immediate (some (.scalar (mkUint w bit))),
       .immediate (some (.scalar (mkUint .i32 bit))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint .i32 (acc + bit)))),
       .immediate (some (.scalar (mkUint w nextCur)))])
    · exact nb_goto_ok rfl rfl rfl rfl
    have hNextBound : (acc + bit) + k ≤ w.bitWidth :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hBitLe acc) k)
        (by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact hBound)
    have hRec := ih (acc + bit) nextCur o0
      (some (.bool false))
      (some (.scalar (mkUint .i32 k)))
      (some (.scalar (mkUint w bit)))
      (some (.scalar (mkUint .i32 bit)))
      (some (.scalar (mkUint .i32 (acc + bit))))
      (some (.scalar (mkUint w nextCur)))
      hNextCurLt hNextBound
    unfold countOnesFrom
    rw [← Nat.add_assoc]
    exact hRec

/-- `uN::is_power_of_two` executes cleanly in Profile v2 for any `IntWidth`,
preserves caller memory, and returns
`.bool (specUintIsPowerOfTwo w (uintVal a))`. -/
theorem uintIsPowerOfTwo_exec (w : IntWidth) (cm : CallerMemory) (a : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    PureStdlibResultV2 (uintIsPowerOfTwoBody w)
      { args := [.scalar a], callerMem := cm }
      (.bool (specUintIsPowerOfTwo w (uintVal a))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  have hInit : initStateV2 (stdlibProg (uintIsPowerOfTwoBody w))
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
  have h0Lt32 : (0 : Nat) < uintMod .i32 := uintMod_pos .i32
  have hWLt32 : w.bitWidth < uintMod .i32 := bitWidth_lt_u32Mod w
  have hALt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hMkA : mkUint w (uintVal a) = a := mkUint_uintVal_eq haW haS haWf
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)), .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none,
     .immediate (some (.scalar (mkUint .i32 0))), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (nb_evalOperandToSlotV2_const_uint h0Lt32) rfl)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i32 0) rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar (mkUint .i32 w.bitWidth))), .immediate none,
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none,
     .immediate (some (.scalar (mkUint .i32 0))), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (nb_evalOperandToSlotV2_const_uint hWLt32) rfl)
      (stdlib_writePlaceDestV2_local_imm
        (checkValV2_mkUint .i32 w.bitWidth) rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 0 3
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar (mkUint .i32 w.bitWidth))),
     .immediate (some (.scalar (mkUint w (uintVal a)))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none,
     .immediate (some (.scalar (mkUint .i32 0))), .immediate none])
  · rw [hMkA]
    exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok
        (nb_evalOperandToSlotV2_copy_local rfl rfl
          (by cases w <;> rfl))
        (mirTy_int_beq_refl w false))
      (stdlib_writePlaceDestV2_local_imm (by rw [← hMkA]; exact checkValV2_mkUint w _)
        rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar (mkUint .i32 w.bitWidth))),
     .immediate (some (.scalar (mkUint w (uintVal a)))),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none,
     .immediate (some (.scalar (mkUint .i32 0))), .immediate none])
  · exact nb_goto_ok rfl rfl rfl rfl
  have hSpecEq : specUintIsPowerOfTwo w (uintVal a) =
      Nat.beq (0 + countOnesFrom (uintVal a) w.bitWidth) 1 := by
    unfold specUintIsPowerOfTwo specUintCountOnes
    rw [nat_mod_eq_of_lt hALt, Nat.zero_add]
  rw [hSpecEq]
  exact isPowerOfTwo_loop_runs w cm hCM a hA w.bitWidth 0 (uintVal a)
    none none none none none none none hALt
    (by rw [Nat.zero_add]; exact Nat.le_refl _)

end Anneal.Stdlib.NumBits

end
