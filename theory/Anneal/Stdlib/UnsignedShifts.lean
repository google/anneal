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
public import Anneal.NatBitwise

public section

namespace Anneal.Stdlib.UnsignedShifts

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.NatBitwise Anneal.Stdlib

/-!
# Verified Unsigned Shift & Rotate Operations (`Anneal.Stdlib.UnsignedShifts`)

Pure mathematical specifications, bit-level algebraic laws, and
zero-`CoreCallOp`
Profile v2 MIR models covering unsigned integer shift and bit-rotation methods
across all six integer widths (`u8`, `u16`, `u32`, `u64`, `u128`, `usize`):
- `uN::wrapping_shl` / `uN::wrapping_shr`
- `uN::checked_shl` / `uN::checked_shr`
- `uN::unbounded_shl` / `uN::unbounded_shr`
- `uN::rotate_left` / `uN::rotate_right`

Every MIR model uses only primitive binary operators (`BinOp.shl`, `BinOp.shr`,
`BinOp.rem`, `BinOp.sub`, `BinOp.lt`, `BinOp.bitOr`), `SwitchInt`, and
`Rvalue.aggregateOption`, with zero trusted `CoreCallOp` axioms.

Gap & Standalone Scope: all operational MIR bodies in this module use synthetic
`anneal::stdlib_model::unsigned_shifts::*` identities and by-value signatures
rather than captured sysroot `core::num` MIR; automated bridging to captured
sysroot `core` bodies remains separate from this library. Intentionally
excluded from `Anneal.Stdlib` and `Anneal.Stdlib.Canaries` (concrete `u8` and
`u64` boundary witnesses live locally below) so parallel `Anneal.Stdlib.*` PRs
merge without shared-file conflicts prior to consolidated umbrella wiring.
-/

/-! ## 1. Pure Mathematical Specifications & Bit-Algebraic Laws -/

/-- Pure specification of `uN::wrapping_shl(x, rhs)` at width `w`. -/
@[expose] noncomputable def specUintWrappingShl (w : IntWidth)
    (x rhs : Nat) : Nat :=
  Nat.mod (Nat.shiftLeft x (Nat.mod rhs w.bitWidth)) (uintMod w)

/-- Pure specification of `uN::wrapping_shr(x, rhs)` at width `w`. -/
@[expose] noncomputable def specUintWrappingShr (w : IntWidth)
    (x rhs : Nat) : Nat :=
  Nat.mod (Nat.shiftRight x (Nat.mod rhs w.bitWidth)) (uintMod w)

/-- Pure specification of `uN::checked_shl(x, rhs)` returning `none` iff
`rhs ≥ w.bitWidth`. -/
@[expose] noncomputable def specUintCheckedShl (w : IntWidth)
    (x rhs : Nat) : Option Nat :=
  if Nat.blt rhs w.bitWidth then
    some (Nat.mod (Nat.shiftLeft x rhs) (uintMod w))
  else none

/-- Pure specification of `uN::checked_shr(x, rhs)` returning `none` iff
`rhs ≥ w.bitWidth`. -/
@[expose] noncomputable def specUintCheckedShr (w : IntWidth)
    (x rhs : Nat) : Option Nat :=
  if Nat.blt rhs w.bitWidth then
    some (Nat.mod (Nat.shiftRight x rhs) (uintMod w))
  else none

/-- Pure specification of `uN::unbounded_shl(x, rhs)` returning `0` iff
`rhs ≥ w.bitWidth`. -/
@[expose] noncomputable def specUintUnboundedShl (w : IntWidth)
    (x rhs : Nat) : Nat :=
  if Nat.blt rhs w.bitWidth then Nat.mod (Nat.shiftLeft x rhs) (uintMod w)
  else 0

/-- Pure specification of `uN::unbounded_shr(x, rhs)` returning `0` iff
`rhs ≥ w.bitWidth`. -/
@[expose] noncomputable def specUintUnboundedShr (w : IntWidth)
    (x rhs : Nat) : Nat :=
  if Nat.blt rhs w.bitWidth then Nat.mod (Nat.shiftRight x rhs) (uintMod w)
  else 0

/-- Pure specification of `uN::rotate_left(x, rhs)` at width `w`. -/
@[expose] noncomputable def specUintRotateLeft (w : IntWidth)
    (x rhs : Nat) : Nat :=
  let s := Nat.mod rhs w.bitWidth
  let inv := Nat.mod (w.bitWidth - s) w.bitWidth
  Nat.mod (Nat.lor (specUintWrappingShl w x s) (specUintWrappingShr w x inv))
    (uintMod w)

/-- Pure specification of `uN::rotate_right(x, rhs)` at width `w`. -/
@[expose] noncomputable def specUintRotateRight (w : IntWidth)
    (x rhs : Nat) : Nat :=
  let s := Nat.mod rhs w.bitWidth
  let inv := Nat.mod (w.bitWidth - s) w.bitWidth
  Nat.mod (Nat.lor (specUintWrappingShr w x s) (specUintWrappingShl w x inv))
    (uintMod w)

/-- Encode an optional `Nat` payload as Profile v2 `Option<uN>`. -/
@[expose] noncomputable def ushOptUintVal (w : IntWidth) : Option Nat → Val
  | none => .optionVal none
  | some n => .optionVal (some (.scalar (mkUint w n)))

private theorem ush_bitWidth_pos (w : IntWidth) : 0 < w.bitWidth := by
  cases w <;> decide

private theorem ush_bitWidth_lt_u32 (w : IntWidth) :
    w.bitWidth < uintMod .i32 := by
  cases w <;> change _ < Nat.pow 2 32 <;> decide

private theorem ush_bitWidth_le_128 (w : IntWidth) : w.bitWidth ≤ 128 := by
  cases w <;> decide

private theorem ush_uintMod_eq_pow (w : IntWidth) :
    uintMod w = Nat.pow 2 w.bitWidth := by
  cases w <;> rfl

private theorem ush_shiftLeft_zero (n : Nat) : Nat.shiftLeft n 0 = n := by
  have hSl : Nat.shiftLeft n 0 = n * Nat.pow 2 0 := Nat.shiftLeft_eq n 0
  rw [hSl, nat_pow_zero, Nat.mul_one]

private theorem ush_shiftRight_zero (n : Nat) : Nat.shiftRight n 0 = n :=
  Nat.shiftRight_zero

private theorem ush_evalOperandToSlotV2_copy_local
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

private theorem ush_testBit_mod_pow2 (n k i : Nat) :
    Nat.testBit (Nat.mod n (Nat.pow 2 k)) i =
      if Nat.blt i k then Nat.testBit n i else false := by
  rw [← Anneal.NatBitwise.land_two_pow_sub_one_eq_mod n k, testBit_land]
  cases hLt : Nat.blt i k with
  | true =>
    have hi : i < k := (nat_blt_iff i k).1 hLt
    have hMask : Nat.testBit (Nat.pow 2 k - 1) i = true := by
      have hTwo : Nat.pow 2 k = Nat.shiftLeft 1 k := by
        have hSl : Nat.shiftLeft 1 k = 1 * Nat.pow 2 k := Nat.shiftLeft_eq 1 k
        rw [hSl, Nat.one_mul]
      rw [Anneal.NatBitwise.testBit_two_pow_sub_one]
      exact decide_eq_true hi
    rw [hMask, Bool.and_true]
    rfl
  | false =>
    have hGe : k ≤ i := Nat.not_lt.mp (fun hc => by
      have hT : Nat.blt i k = true := Nat.blt_eq.mpr hc
      rw [hT] at hLt
      cases hLt)
    have hMask : Nat.testBit (Nat.pow 2 k - 1) i = false := by
      rw [Anneal.NatBitwise.testBit_two_pow_sub_one]
      exact decide_eq_false (Nat.not_lt_of_ge hGe)
    rw [hMask, Bool.and_false]
    rfl

private theorem ush_testBit_of_lt_pow2 {x k i : Nat}
    (hx : x < Nat.pow 2 k) (hi : k ≤ i) : Nat.testBit x i = false :=
  testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hx (nat_two_pow_le_of_le hi))

/-- When `rhs < w.bitWidth`, `checked_shl` returns `some (wrapping_shl)`. -/
theorem specUintCheckedShl_some_eq_wrapping {w : IntWidth} {x rhs : Nat}
    (hLt : rhs < w.bitWidth) :
    specUintCheckedShl w x rhs = some (specUintWrappingShl w x rhs) := by
  unfold specUintCheckedShl specUintWrappingShl
  rw [Nat.blt_eq.mpr hLt, nat_mod_eq_of_lt hLt]
  rfl

/-- When `rhs < w.bitWidth`, `checked_shr` returns `some (wrapping_shr)`. -/
theorem specUintCheckedShr_some_eq_wrapping {w : IntWidth} {x rhs : Nat}
    (hLt : rhs < w.bitWidth) :
    specUintCheckedShr w x rhs = some (specUintWrappingShr w x rhs) := by
  unfold specUintCheckedShr specUintWrappingShr
  rw [Nat.blt_eq.mpr hLt, nat_mod_eq_of_lt hLt]
  rfl

/-- `unbounded_shl` and `unbounded_shr` return `0` whenever
`rhs ≥ w.bitWidth`. -/
theorem specUintUnbounded_ge_zero {w : IntWidth} {x rhs : Nat}
    (hGe : w.bitWidth ≤ rhs) :
    specUintUnboundedShl w x rhs = 0 ∧ specUintUnboundedShr w x rhs = 0 := by
  have hFalse : Nat.blt rhs w.bitWidth = false := by
    cases hB : Nat.blt rhs w.bitWidth with
    | false => rfl
    | true =>
      exact False.elim
        (Nat.not_lt_of_ge hGe ((nat_blt_iff rhs w.bitWidth).1 hB))
  unfold specUintUnboundedShl specUintUnboundedShr
  rw [hFalse]
  exact ⟨rfl, rfl⟩

private theorem ush_rotL_testBit {w : IntWidth} {x rhs i : Nat}
    (hx : x < uintMod w) (hi : i < w.bitWidth) :
    Nat.testBit (specUintRotateLeft w x rhs) i =
      if Nat.blt i (Nat.mod rhs w.bitWidth) then
        Nat.testBit x (i + (w.bitWidth - Nat.mod rhs w.bitWidth))
      else
        Nat.testBit x (i - Nat.mod rhs w.bitWidth) := by
  let B := w.bitWidth
  let s := Nat.mod rhs B
  have hS : s < B := nat_mod_lt rhs (ush_bitWidth_pos w)
  unfold specUintRotateLeft specUintWrappingShl specUintWrappingShr
  rw [ush_uintMod_eq_pow]
  change Nat.testBit
    (Nat.mod (Nat.lor (Nat.mod (Nat.shiftLeft x (Nat.mod s B)) (Nat.pow 2 B))
      (Nat.mod (Nat.shiftRight x (Nat.mod (Nat.mod (B - s) B) B))
        (Nat.pow 2 B))) (Nat.pow 2 B)) i = _
  rw [ush_testBit_mod_pow2, ite_bool_true (Nat.blt_eq.mpr hi), testBit_lor,
      ush_testBit_mod_pow2, ite_bool_true (Nat.blt_eq.mpr hi),
      ush_testBit_mod_pow2, ite_bool_true (Nat.blt_eq.mpr hi),
      nat_mod_eq_of_lt hS, nat_mod_mod]
  cases Nat.eq_zero_or_pos s with
  | inl hs0 =>
    have hSelf : Nat.mod B B = 0 := Nat.mod_self B
    have hInv : Nat.mod (B - s) B = 0 := by rw [hs0, Nat.sub_zero, hSelf]
    rw [hInv, hs0]
    dsimp only [B, s] at hs0
    have hBlt0 : Nat.blt i 0 = false := by cases i <;> rfl
    rw [hs0, ite_bool_false hBlt0, ush_shiftLeft_zero, ush_shiftRight_zero,
        Nat.sub_zero, Bool.or_self]
  | inr hsPos =>
    have hInvLt : B - s < B := Nat.sub_lt (ush_bitWidth_pos w) hsPos
    have hInv : Nat.mod (B - s) B = B - s := nat_mod_eq_of_lt hInvLt
    rw [hInv]
    cases hIS : Nat.blt i s with
    | true =>
      have hiLt : i < s := (nat_blt_iff i s).1 hIS
      rw [ite_bool_true rfl, testBit_shiftLeft,
          decide_eq_false (Nat.not_le_of_gt hiLt),
          Bool.false_and, Bool.false_or, testBit_shiftRight]
    | false =>
      have hiGe : s ≤ i := Nat.not_lt.mp (fun hc => by
        rw [Nat.blt_eq.mpr hc] at hIS; cases hIS)
      rw [ite_bool_false rfl, testBit_shiftLeft, decide_eq_true hiGe,
          Bool.true_and, testBit_shiftRight]
      have hTooBig : B ≤ i + (B - s) := by
        have hSum : B = s + (B - s) :=
          Eq.symm (Nat.add_sub_of_le (Nat.le_of_lt hS))
        exact Nat.le_trans (Nat.le_of_eq hSum)
          (Nat.add_le_add_right hiGe (B - s))
      have hxPow : x < Nat.pow 2 B := by rw [← ush_uintMod_eq_pow]; exact hx
      rw [ush_testBit_of_lt_pow2 hxPow hTooBig, Bool.or_false]

private theorem ush_rotR_testBit {w : IntWidth} {x rhs i : Nat}
    (hx : x < uintMod w) (hi : i < w.bitWidth) :
    Nat.testBit (specUintRotateRight w x rhs) i =
      if Nat.blt i (w.bitWidth - Nat.mod rhs w.bitWidth) then
        Nat.testBit x (i + Nat.mod rhs w.bitWidth)
      else
        Nat.testBit x (i - (w.bitWidth - Nat.mod rhs w.bitWidth)) := by
  let B := w.bitWidth
  let s := Nat.mod rhs B
  have hS : s < B := nat_mod_lt rhs (ush_bitWidth_pos w)
  unfold specUintRotateRight specUintWrappingShr specUintWrappingShl
  rw [ush_uintMod_eq_pow]
  change Nat.testBit
    (Nat.mod (Nat.lor (Nat.mod (Nat.shiftRight x (Nat.mod s B)) (Nat.pow 2 B))
      (Nat.mod (Nat.shiftLeft x (Nat.mod (Nat.mod (B - s) B) B))
        (Nat.pow 2 B))) (Nat.pow 2 B)) i = _
  rw [ush_testBit_mod_pow2, ite_bool_true (Nat.blt_eq.mpr hi), testBit_lor,
      ush_testBit_mod_pow2, ite_bool_true (Nat.blt_eq.mpr hi),
      ush_testBit_mod_pow2, ite_bool_true (Nat.blt_eq.mpr hi),
      nat_mod_eq_of_lt hS, nat_mod_mod]
  cases Nat.eq_zero_or_pos s with
  | inl hs0 =>
    have hSelf : Nat.mod B B = 0 := Nat.mod_self B
    have hInv : Nat.mod (B - s) B = 0 := by rw [hs0, Nat.sub_zero, hSelf]
    rw [hInv, hs0]
    dsimp only [B, s] at hs0
    rw [hs0, Nat.sub_zero, ite_bool_true (Nat.blt_eq.mpr hi),
        ush_shiftLeft_zero, ush_shiftRight_zero, Nat.add_zero, Bool.or_self]
  | inr hsPos =>
    have hInvLt : B - s < B := Nat.sub_lt (ush_bitWidth_pos w) hsPos
    have hInv : Nat.mod (B - s) B = B - s := nat_mod_eq_of_lt hInvLt
    rw [hInv]
    cases hIBs : Nat.blt i (B - s) with
    | true =>
      have hiLt : i < B - s := (nat_blt_iff i (B - s)).1 hIBs
      rw [ite_bool_true rfl, testBit_shiftLeft,
          decide_eq_false (Nat.not_le_of_gt hiLt),
          Bool.false_and, Bool.or_false, testBit_shiftRight]
    | false =>
      have hiGe : B - s ≤ i := Nat.not_lt.mp (fun hc => by
        rw [Nat.blt_eq.mpr hc] at hIBs; cases hIBs)
      rw [ite_bool_false rfl, testBit_shiftLeft, decide_eq_true hiGe,
          Bool.true_and, testBit_shiftRight]
      have hTooBig : B ≤ i + s := by
        have hSum : B = (B - s) + s :=
          Eq.symm (Nat.sub_add_cancel (Nat.le_of_lt hS))
        exact Nat.le_trans (Nat.le_of_eq hSum) (Nat.add_le_add_right hiGe s)
      have hxPow : x < Nat.pow 2 B := by rw [← ush_uintMod_eq_pow]; exact hx
      rw [ush_testBit_of_lt_pow2 hxPow hTooBig, Bool.false_or]

/-- Rotating zero bits returns `x` unchanged whenever `x < uintMod w`. -/
theorem specUintRotate_zero {w : IntWidth} {x : Nat} (hx : x < uintMod w) :
    specUintRotateLeft w x 0 = x ∧ specUintRotateRight w x 0 = x := by
  have hMod : ∀ y, y < uintMod w →
      ∀ i, w.bitWidth ≤ i → Nat.testBit y i = false := by
    intro y hy i hi
    have hyPow : y < Nat.pow 2 w.bitWidth := by
      rw [← ush_uintMod_eq_pow]; exact hy
    exact ush_testBit_of_lt_pow2 hyPow hi
  have hL : specUintRotateLeft w x 0 = x := by
    apply eq_of_testBit_eq
    intro i
    cases Nat.lt_or_ge i w.bitWidth with
    | inl hi =>
      rw [ush_rotL_testBit hx hi]
      have hZ : Nat.mod 0 w.bitWidth = 0 := Nat.zero_mod _
      rw [hZ]
      have hF : Nat.blt i 0 = false := by cases i <;> rfl
      rw [hF]
      rfl
    | inr hi =>
      have hyLt : specUintRotateLeft w x 0 < uintMod w := by
        unfold specUintRotateLeft
        exact nat_mod_lt _ (uintMod_pos w)
      rw [hMod _ hyLt i hi, hMod x hx i hi]
  have hR : specUintRotateRight w x 0 = x := by
    apply eq_of_testBit_eq
    intro i
    cases Nat.lt_or_ge i w.bitWidth with
    | inl hi =>
      rw [ush_rotR_testBit hx hi]
      have hZ : Nat.mod 0 w.bitWidth = 0 := Nat.zero_mod _
      rw [hZ, Nat.sub_zero, Nat.blt_eq.mpr hi]
      rfl
    | inr hi =>
      have hyLt : specUintRotateRight w x 0 < uintMod w := by
        unfold specUintRotateRight
        exact nat_mod_lt _ (uintMod_pos w)
      rw [hMod _ hyLt i hi, hMod x hx i hi]
  exact ⟨hL, hR⟩

/-- `rotate_right` is the exact left inverse of `rotate_left` across all 6
widths. -/
theorem specUintRotateLeft_right_inverse {w : IntWidth} {x rhs : Nat}
    (hx : x < uintMod w) :
    specUintRotateRight w (specUintRotateLeft w x rhs) rhs = x := by
  let B := w.bitWidth
  let s := Nat.mod rhs B
  have hS : s < B := nat_mod_lt rhs (ush_bitWidth_pos w)
  have hRLt : specUintRotateLeft w x rhs < uintMod w := by
    unfold specUintRotateLeft
    exact nat_mod_lt _ (uintMod_pos w)
  have hRRLt :
      specUintRotateRight w (specUintRotateLeft w x rhs) rhs < uintMod w := by
    unfold specUintRotateRight
    exact nat_mod_lt _ (uintMod_pos w)
  apply eq_of_testBit_eq
  intro i
  cases Nat.lt_or_ge i B with
  | inr hi =>
    have hRRPow :
        specUintRotateRight w (specUintRotateLeft w x rhs) rhs <
          Nat.pow 2 B := by
      rw [← ush_uintMod_eq_pow]; exact hRRLt
    have hxPow : x < Nat.pow 2 B := by rw [← ush_uintMod_eq_pow]; exact hx
    rw [ush_testBit_of_lt_pow2 hRRPow hi, ush_testBit_of_lt_pow2 hxPow hi]
  | inl hi =>
    rw [ush_rotR_testBit hRLt hi]
    cases hIBs : Nat.blt i (B - s) with
    | true =>
      have hiLt : i < B - s := (nat_blt_iff i (B - s)).1 hIBs
      have hiAddS : i + s < B := by
        have hSum : B - s + s = B := Nat.sub_add_cancel (Nat.le_of_lt hS)
        rw [← hSum]
        exact Nat.add_lt_add_right hiLt s
      rw [ush_rotL_testBit hx hiAddS]
      have hGe : Nat.blt (i + s) s = false := by
        cases hB : Nat.blt (i + s) s with
        | false => rfl
        | true =>
          exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left s i)
            ((nat_blt_iff (i + s) s).1 hB))
      rw [ite_bool_false hGe, Nat.add_sub_cancel, ite_bool_true rfl]
    | false =>
      have hiGe : B - s ≤ i := Nat.not_lt.mp (fun hc => by
        rw [Nat.blt_eq.mpr hc] at hIBs; cases hIBs)
      have hiSubLt : i - (B - s) < B :=
        Nat.lt_of_le_of_lt (Nat.sub_le i (B - s)) hi
      rw [ush_rotL_testBit hx hiSubLt]
      have hiSubS : i - (B - s) < s := by
        have hSum : i < (B - s) + s := by
          rw [Nat.sub_add_cancel (Nat.le_of_lt hS)]
          exact hi
        exact Nat.sub_lt_left_of_lt_add hiGe hSum
      have hEq : i - (B - s) + (B - s) = i := Nat.sub_add_cancel hiGe
      rw [ite_bool_true (Nat.blt_eq.mpr hiSubS), hEq, ite_bool_false rfl]

/-! ## 2. Zero-`CoreCallOp` Profile v2 MIR Models -/

@[expose] noncomputable def ushU32Const (n : Nat) : Operand :=
  .constant { ty := .int .i32 false, lit := .scalar (BitVec.ofNat 128 n) }

@[expose] noncomputable def ushZeroConst (w : IntWidth) : Operand :=
  .constant { ty := .int w false, lit := .scalar (BitVec.ofNat 128 0) }

@[expose] noncomputable def ushWrappingShiftBody (id : String) (op : BinOp)
    (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int .i32 false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

@[expose] noncomputable def uintWrappingShlBody (w : IntWidth) : Body :=
  ushWrappingShiftBody "anneal::stdlib_model::unsigned_shifts::wrapping_shl"
    .shl w

@[expose] noncomputable def uintWrappingShrBody (w : IntWidth) : Body :=
  ushWrappingShiftBody "anneal::stdlib_model::unsigned_shifts::wrapping_shr"
    .shr w

/-- Shared zero-`CoreCallOp` MIR constructor for `uN::checked_shl` and
`uN::checked_shr`.
Locals: `_0 : Option<uN>`, `_1 : uN`, `_2 : u32`, `_3 : bool`, `_4 : uN`. -/
@[expose] noncomputable def ushCheckedShiftBody (id : String) (op : BinOp)
    (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w false), .int w false, .int .i32 false,
      .bool, .int w false]
    basicBlocks := [
      -- bb0: _3 = (_2 < B); switchInt(_3) -> [1: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .lt (.copy ⟨2, []⟩) (ushU32Const w.bitWidth))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } }
      -- bb1: _4 = op(_1, _2); _0 = Some(_4); return
      , { statements := [
            .assign ⟨4, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
            .assign ⟨0, []⟩ (.aggregateOption 1 (.int w false)
              (some (.copy ⟨4, []⟩)))
          ]
          terminator := .return_ }
      -- bb2: _0 = None; return
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 0 (.int w false) none)
          ]
          terminator := .return_ }
    ] }

@[expose] noncomputable def uintCheckedShlBody (w : IntWidth) : Body :=
  ushCheckedShiftBody "anneal::stdlib_model::unsigned_shifts::checked_shl"
    .shl w

@[expose] noncomputable def uintCheckedShrBody (w : IntWidth) : Body :=
  ushCheckedShiftBody "anneal::stdlib_model::unsigned_shifts::checked_shr"
    .shr w

/-- Shared zero-`CoreCallOp` MIR constructor for `uN::unbounded_shl` and
`uN::unbounded_shr`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : u32`, `_3 : bool`. -/
@[expose] noncomputable def ushUnboundedShiftBody (id : String) (op : BinOp)
    (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int .i32 false, .bool]
    basicBlocks := [
      -- bb0: _3 = (_2 < B); switchInt(_3) -> [1: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .lt (.copy ⟨2, []⟩) (ushU32Const w.bitWidth))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } }
      -- bb1: _0 = op(_1, _2); return
      , { statements := [
            .assign ⟨0, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
          ]
          terminator := .return_ }
      -- bb2: _0 = 0; return
      , { statements := [
            .assign ⟨0, []⟩ (.use (ushZeroConst w))
          ]
          terminator := .return_ }
    ] }

@[expose] noncomputable def uintUnboundedShlBody (w : IntWidth) : Body :=
  ushUnboundedShiftBody "anneal::stdlib_model::unsigned_shifts::unbounded_shl"
    .shl w

@[expose] noncomputable def uintUnboundedShrBody (w : IntWidth) : Body :=
  ushUnboundedShiftBody "anneal::stdlib_model::unsigned_shifts::unbounded_shr"
    .shr w

/-- Shared straight-line zero-`CoreCallOp` MIR constructor for
`uN::rotate_left` and `uN::rotate_right`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : u32`, `_3 : u32`, `_4 : uN`,
`_5 : u32`, `_6 : uN`. -/
@[expose] noncomputable def ushRotateBody (id : String) (opA opB : BinOp)
    (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int .i32 false,
      .int .i32 false, .int w false, .int .i32 false, .int w false]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .rem (.copy ⟨2, []⟩) (ushU32Const w.bitWidth)),
          .assign ⟨4, []⟩ (.binaryOp opA (.copy ⟨1, []⟩) (.copy ⟨3, []⟩)),
          .assign ⟨5, []⟩
            (.binaryOp .sub (ushU32Const w.bitWidth) (.copy ⟨3, []⟩)),
          .assign ⟨6, []⟩ (.binaryOp opB (.copy ⟨1, []⟩) (.copy ⟨5, []⟩)),
          .assign ⟨0, []⟩ (.binaryOp .bitOr (.copy ⟨4, []⟩) (.copy ⟨6, []⟩))
        ]
        terminator := .return_ }
    ] }

@[expose] noncomputable def uintRotateLeftBody (w : IntWidth) : Body :=
  ushRotateBody "anneal::stdlib_model::unsigned_shifts::rotate_left"
    .shl .shr w

@[expose] noncomputable def uintRotateRightBody (w : IntWidth) : Body :=
  ushRotateBody "anneal::stdlib_model::unsigned_shifts::rotate_right"
    .shr .shl w

/-! ## 3. Width-Parametric Evaluation Bridges Across All Six `IntWidth`s -/

private theorem ush_bv_toNat_eq_uintVal {w : IntWidth} {sv : ScalarVal}
    (hW : sv.width = w) (hWf : sv.wf = true) :
    sv.bits.toNat = uintVal sv ∧ sv.bits.toNat < uintMod w := by
  have hTrunc : truncateBits w sv.bits = sv.bits := by
    rw [← hW]
    exact eq_of_beq hWf
  have hVal : sv.bits.toNat = uintVal sv := by
    unfold uintVal
    rw [hW, hTrunc]
  rw [hVal]
  exact ⟨rfl, by rw [← hW]; exact uintVal_lt_uintMod sv⟩

private theorem ush_bvOfInt_ofNat (n : Nat) :
    bvOfInt 128 (Int.ofNat n) = BitVec.ofNat 128 n := by
  apply bitVec_eq_of_toNat_eq
  dsimp only [bvOfInt]
  change Nat.mod _ (Nat.pow 2 128) = Nat.mod _ (Nat.pow 2 128)
  have hEmod :
      (intEmod (Int.ofNat n) (Int.ofNat (Nat.pow 2 128))).toNat =
        Nat.mod n (Nat.pow 2 128) :=
    rfl
  rw [hEmod]
  exact nat_mod_mod n (Nat.pow 2 128)

private theorem ush_mkUint_mod (w : IntWidth) (n : Nat) :
    mkUint w (Nat.mod n (uintMod w)) = mkUint w n := by
  dsimp only [mkUint]
  apply congrArg (ScalarVal.mk w false)
  apply bitVec_eq_of_toNat_eq
  rw [truncateBits_ofNat_toNat, truncateBits_ofNat_toNat, nat_mod_mod]

private noncomputable def ushWrapSpec (op : BinOp) (w : IntWidth)
    (a b : Nat) : Nat :=
  match op with
  | .shl => specUintWrappingShl w a b
  | _ => specUintWrappingShr w a b

private noncomputable def ushCheckedSpec (op : BinOp) (w : IntWidth)
    (a b : Nat) : Option Nat :=
  match op with
  | .shl => specUintCheckedShl w a b
  | _ => specUintCheckedShr w a b

private noncomputable def ushUnboundedSpec (op : BinOp) (w : IntWidth)
    (a b : Nat) : Nat :=
  match op with
  | .shl => specUintUnboundedShl w a b
  | _ => specUintUnboundedShr w a b

private theorem ush_evalBinOp_shift {w : IntWidth} {op : BinOp}
    (hOp : op = .shl ∨ op = .shr) {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true)
    (hbW : b.width = .i32) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp op (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (ushWrapSpec op w (uintVal a) (uintVal b)))) := by
  let ⟨haN, haLt⟩ := ush_bv_toNat_eq_uintVal haW haWf
  let ⟨hbN, hbLt⟩ := ush_bv_toNat_eq_uintVal hbW hbWf
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haN haLt hbW hbS hbN hbLt
      subst wa; subst wb; subst sa; subst sb
      have hSh :
          (intEmod (Int.ofNat (uintVal ⟨.i32, false, bb⟩))
            (Int.ofNat w.bitWidth)).toNat =
            Nat.mod (uintVal ⟨.i32, false, bb⟩) w.bitWidth := by
        cases w <;> rfl
      cases hOp with
      | inl hL =>
        subst hL
        dsimp only [evalBinOp]
        rw [ite_bool_true (b := BinOp.shl.isShift) rfl,
            decodeScalar_unsigned_of_lt haLt,
            decodeScalar_unsigned_of_lt hbLt, haN, hbN]
        unfold evalShiftOp BinOp.isUnchecked
        dsimp only [intShiftLeft]
        rw [hSh, truncateScalar_unsigned_eq]
        dsimp only
        rw [bool_and_false_right, ite_false_of (fun hc => by cases hc)]
        dsimp only [ushWrapSpec, specUintWrappingShl]
        rw [ush_bvOfInt_ofNat]
        change Except.ok (Val.scalar (mkUint w _)) = _
        rw [ush_mkUint_mod]
      | inr hR =>
        subst hR
        dsimp only [evalBinOp]
        rw [ite_bool_true (b := BinOp.shr.isShift) rfl,
            decodeScalar_unsigned_of_lt haLt,
            decodeScalar_unsigned_of_lt hbLt, haN, hbN]
        unfold evalShiftOp BinOp.isUnchecked
        dsimp only [intShiftRight]
        rw [hSh, truncateScalar_unsigned_eq]
        dsimp only
        rw [bool_and_false_right, ite_false_of (fun hc => by cases hc)]
        dsimp only [ushWrapSpec, specUintWrappingShr]
        rw [ush_bvOfInt_ofNat]
        change Except.ok (Val.scalar (mkUint w _)) = _
        rw [ush_mkUint_mod]

private theorem ush_evalBinOp_bitOr {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true)
    (hbW : b.width = w) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp .bitOr (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (Nat.lor (uintVal a) (uintVal b)))) := by
  let ⟨haN, _⟩ := ush_bv_toNat_eq_uintVal haW haWf
  let ⟨hbN, _⟩ := ush_bv_toNat_eq_uintVal hbW hbWf
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haN hbW hbS hbN
      subst wa; subst wb; subst sa; subst sb
      have hSame : (!(IntWidth.beq w w && (false == false))) = false := by
        rw [stdlib_intWidth_beq_refl w]; rfl
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.bitOr.isShift) rfl,
          ite_bool_false hSame]
      dsimp only [bvOr, mkUint]
      have hTa : (truncateBits w ba).toNat = uintVal ⟨w, false, ba⟩ := by
        rw [eq_of_beq haWf, haN]
      have hTb : (truncateBits w bb).toNat = uintVal ⟨w, false, bb⟩ := by
        rw [eq_of_beq hbWf, hbN]
      rw [hTa, hTb]

private theorem ush_evalBinOp_lt_bitWidth {w : IntWidth} {b : ScalarVal}
    (hbW : b.width = .i32) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp .lt (.scalar b)
        (.scalar ⟨.i32, false, BitVec.ofNat 128 w.bitWidth⟩) =
      .ok (.bool (Nat.blt (uintVal b) w.bitWidth)) := by
  let ⟨hbN, hbLt⟩ := ush_bv_toNat_eq_uintVal hbW hbWf
  have hcLt : (BitVec.ofNat 128 w.bitWidth).toNat < uintMod .i32 := by
    have h128 : w.bitWidth < Nat.pow 2 128 :=
      Nat.lt_of_le_of_lt (ush_bitWidth_le_128 w) (by decide)
    change Nat.mod w.bitWidth (Nat.pow 2 128) < uintMod .i32
    rw [nat_mod_eq_of_lt h128]
    exact ush_bitWidth_lt_u32 w
  cases b with
  | mk wb sb bb =>
    dsimp only at hbW hbS hbN hbLt
    subst wb; subst sb
    dsimp only [evalBinOp]
    rw [ite_bool_false (b := BinOp.lt.isShift) rfl,
        ite_bool_false (b := !(IntWidth.beq .i32 .i32 && (false == false))) rfl,
        decodeScalar_unsigned_of_lt hbLt, decodeScalar_unsigned_of_lt hcLt]
    have h128 : w.bitWidth < Nat.pow 2 128 :=
      Nat.lt_of_le_of_lt (ush_bitWidth_le_128 w) (by decide)
    have hToNat : (BitVec.ofNat 128 w.bitWidth).toNat = w.bitWidth :=
      nat_mod_eq_of_lt h128
    rw [hToNat, hbN]
    cases hBlt : Nat.blt (uintVal ⟨.i32, false, bb⟩) w.bitWidth with
    | true =>
      have hLt : uintVal ⟨.i32, false, bb⟩ < w.bitWidth :=
        (nat_blt_iff _ _).1 hBlt
      have hIntLt :
          Int.ofNat (uintVal ⟨.i32, false, bb⟩) < Int.ofNat w.bitWidth :=
        (int_ofNat_lt_iff _ _).mpr hLt
      exact congrArg (fun b => Except.ok (Val.bool b)) (decide_eq_true hIntLt)
    | false =>
      have hNotLt : ¬ (uintVal ⟨.i32, false, bb⟩ < w.bitWidth) := fun hc => by
        rw [(nat_blt_iff _ _).2 hc] at hBlt; cases hBlt
      have hIntNot :
          ¬ (Int.ofNat (uintVal ⟨.i32, false, bb⟩) < Int.ofNat w.bitWidth) :=
        fun hc => hNotLt ((int_ofNat_lt_iff _ _).mp hc)
      exact congrArg (fun b => Except.ok (Val.bool b)) (decide_eq_false hIntNot)

private theorem ush_evalBinOp_rem_bitWidth {w : IntWidth} {b : ScalarVal}
    (hbW : b.width = .i32) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp .rem (.scalar b)
        (.scalar ⟨.i32, false, BitVec.ofNat 128 w.bitWidth⟩) =
      .ok (.scalar (mkUint .i32 (Nat.mod (uintVal b) w.bitWidth))) := by
  let ⟨hbN, hbLt⟩ := ush_bv_toNat_eq_uintVal hbW hbWf
  have hcLt : (BitVec.ofNat 128 w.bitWidth).toNat < uintMod .i32 := by
    have h128 : w.bitWidth < Nat.pow 2 128 :=
      Nat.lt_of_le_of_lt (ush_bitWidth_le_128 w) (by decide)
    change Nat.mod w.bitWidth (Nat.pow 2 128) < uintMod .i32
    rw [nat_mod_eq_of_lt h128]
    exact ush_bitWidth_lt_u32 w
  cases b with
  | mk wb sb bb =>
    dsimp only at hbW hbS hbN hbLt
    subst wb; subst sb
    have h128 : w.bitWidth < Nat.pow 2 128 :=
      Nat.lt_of_le_of_lt (ush_bitWidth_le_128 w) (by decide)
    have hToNat : (BitVec.ofNat 128 w.bitWidth).toNat = w.bitWidth :=
      nat_mod_eq_of_lt h128
    have hCNe : Int.ofNat w.bitWidth ≠ (0 : Int) :=
      fun hc => Nat.ne_of_gt (ush_bitWidth_pos w) (Int.ofNat.inj hc)
    dsimp only [evalBinOp]
    rw [ite_bool_false (b := BinOp.rem.isShift) rfl,
        ite_bool_false (b := !(IntWidth.beq .i32 .i32 && (false == false))) rfl,
        decodeScalar_unsigned_of_lt hbLt, decodeScalar_unsigned_of_lt hcLt,
        hToNat, hbN]
    dsimp only [evalArithOp]
    have hGuard0 : (true && (Int.ofNat w.bitWidth == 0)) = false := by
      change (true && decide (Int.ofNat w.bitWidth = 0)) = false
      rw [decide_eq_false hCNe]; rfl
    rw [ite_bool_false hGuard0, ite_bool_false (b := (false && true && _)) rfl]
    have hTmod :
        intTmod (Int.ofNat (uintVal ⟨.i32, false, bb⟩)) (Int.ofNat w.bitWidth) =
          Int.ofNat (Nat.mod (uintVal ⟨.i32, false, bb⟩) w.bitWidth) :=
      rfl
    rw [hTmod, truncateScalar_unsigned_eq]
    unfold BinOp.isUnchecked BinOp.isOverflowing
    dsimp only
    rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
        ite_false_of (fun hc => by cases hc)]
    dsimp only [mkUint]
    rw [ush_bvOfInt_ofNat]

private theorem ush_mkUint_u32_toNat {n : Nat} (hn : n < uintMod .i32) :
    (mkUint .i32 n).bits.toNat = n := by
  dsimp only [mkUint]
  rw [stdlib_truncateBits_ofNat_of_lt hn]
  exact nat_mod_eq_of_lt (Nat.lt_of_lt_of_le hn (uintMod_le_pow128 .i32))

private theorem ush_evalBinOp_sub_bitWidth {w : IntWidth} {s : Nat}
    (hs : s < w.bitWidth) :
    evalBinOp .sub
        (.scalar ⟨.i32, false, BitVec.ofNat 128 w.bitWidth⟩)
        (.scalar (mkUint .i32 s)) =
      .ok (.scalar (mkUint .i32 (w.bitWidth - s))) := by
  have h128 : w.bitWidth < Nat.pow 2 128 :=
    Nat.lt_of_le_of_lt (ush_bitWidth_le_128 w) (by decide)
  have hBToNat : (BitVec.ofNat 128 w.bitWidth).toNat = w.bitWidth :=
    nat_mod_eq_of_lt h128
  have hBLt : (BitVec.ofNat 128 w.bitWidth).toNat < uintMod .i32 := by
    rw [hBToNat]; exact ush_bitWidth_lt_u32 w
  have hsLt32 : s < uintMod .i32 := Nat.lt_trans hs (ush_bitWidth_lt_u32 w)
  have hSToNat : (mkUint .i32 s).bits.toNat = s :=
    ush_mkUint_u32_toNat hsLt32
  have hSLt : (mkUint .i32 s).bits.toNat < uintMod .i32 := by
    rw [hSToNat]; exact hsLt32
  dsimp only [mkUint] at hSToNat hSLt
  dsimp only [evalBinOp, mkUint]
  rw [ite_bool_false (b := BinOp.sub.isShift) rfl,
      ite_bool_false (b := !(IntWidth.beq .i32 .i32 && (false == false))) rfl,
      decodeScalar_unsigned_of_lt hBLt, decodeScalar_unsigned_of_lt hSLt,
      hBToNat, hSToNat]
  dsimp only [evalArithOp]
  rw [ite_bool_false (b := (false && _)) rfl,
      ite_bool_false (b := (false && false && _)) rfl]
  have hSubInt : Int.ofNat w.bitWidth - Int.ofNat s =
      Int.ofNat (w.bitWidth - s) :=
    int_ofNat_sub_of_le (Nat.le_of_lt hs)
  rw [hSubInt, truncateScalar_unsigned_eq]
  unfold BinOp.isUnchecked BinOp.isOverflowing
  dsimp only
  rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
      ite_false_of (fun hc => by cases hc)]
  rw [ush_bvOfInt_ofNat]

private theorem ush_u32Const_ok (locals : List LocalSlot) (cm : CallerMemory)
    (w : IntWidth) (locs : List MirTy) :
    evalPrimitiveOperandV2 locs locals (entryMemoryWithCaller cm)
        (ushU32Const w.bitWidth) =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 w.bitWidth⟩,
        locals, entryMemoryWithCaller cm) := by
  have h128 : w.bitWidth < Nat.pow 2 128 :=
    Nat.lt_of_le_of_lt (ush_bitWidth_le_128 w) (by decide)
  have hB32 : w.bitWidth < uintMod .i32 := ush_bitWidth_lt_u32 w
  have hTr : truncateBits .i32 (BitVec.ofNat 128 w.bitWidth) =
      BitVec.ofNat 128 w.bitWidth :=
    stdlib_truncateBits_ofNat_of_lt hB32
  have hBne : (truncateBits .i32 (BitVec.ofNat 128 w.bitWidth) !=
      BitVec.ofNat 128 w.bitWidth) = false := by
    rw [hTr, bne_self_eq_false]
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit ushU32Const
  dsimp only
  rw [hBne, ite_bool_false rfl, hTr]
  rfl

private theorem ush_zeroConst_ok (locals : List LocalSlot) (cm : CallerMemory)
    (w : IntWidth) (locs : List MirTy) :
    evalOperandToSlotV2 locs locals (entryMemoryWithCaller cm)
        (ushZeroConst w) =
      .ok (.int w false, some (.scalar (mkUint w 0)),
        locals, entryMemoryWithCaller cm) := by
  have h0Lt : (0 : Nat) < uintMod w := uintMod_pos w
  have hTr : truncateBits w (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 :=
    stdlib_truncateBits_ofNat_of_lt h0Lt
  have hBne : (truncateBits w (BitVec.ofNat 128 0) != BitVec.ofNat 128 0) =
      false := by
    rw [hTr, bne_self_eq_false]
  unfold evalOperandToSlotV2 evalConstLit ushZeroConst mkUint
  dsimp only
  rw [hBne, ite_bool_false rfl, hTr]

/-! ## 4. Operational Profile v2 Execution Proofs (All 6 Widths) -/

private theorem ush_wrapping_exec (id : String) (op : BinOp)
    (hOp : op = .shl ∨ op = .shr) (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (ushWrappingShiftBody id op w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (ushWrapSpec op w (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int .i32 false] = true := by
    change (checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int .i32 false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (ushWrappingShiftBody id op w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let resSv := mkUint w (ushWrapSpec op w (uintVal a) (uintVal b))
  have hResChk : checkValV2 (.scalar resSv) (.int w false) = true :=
    checkValV2_mkUint w _
  have hNotOff : op ≠ .offset := by
    cases hOp with
    | inl h => rw [h]; intro c; cases c
    | inr h => rw [h]; intro c; cases c
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
     .immediate (some (.scalar b))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok hNotOff
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (ush_evalBinOp_shift hOp haW haS haWf hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

/-- `uN::wrapping_shl` executes cleanly across all 6 integer widths. -/
theorem uintWrappingShl_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintWrappingShlBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintWrappingShl w (uintVal a) (uintVal b)))) :=
  ush_wrapping_exec "anneal::stdlib_model::unsigned_shifts::wrapping_shl"
    .shl (Or.inl rfl) w cm a b hCM hA hB

/-- `uN::wrapping_shr` executes cleanly across all 6 integer widths. -/
theorem uintWrappingShr_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintWrappingShrBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintWrappingShr w (uintVal a) (uintVal b)))) :=
  ush_wrapping_exec "anneal::stdlib_model::unsigned_shifts::wrapping_shr"
    .shr (Or.inr rfl) w cm a b hCM hA hB

private theorem ush_checked_exec (id : String) (op : BinOp)
    (hOp : op = .shl ∨ op = .shr) (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (ushCheckedShiftBody id op w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (ushOptUintVal w (ushCheckedSpec op w (uintVal a) (uintVal b))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int .i32 false] = true := by
    change (checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int .i32 false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (ushCheckedShiftBody id op w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let ltFlag := Nat.blt (uintVal b) w.bitWidth
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.bool ltFlag)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (ush_u32Const_ok _ _ w _)
        (ush_evalBinOp_lt_bitWidth hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  have hOptRefl : MirTy.beq (.option (.int w false))
      (.option (.int w false)) = true := by cases w <;> rfl
  have hNotOff : op ≠ .offset := by
    cases hOp with
    | inl h => rw [h]; intro c; cases c
    | inr h => rw [h]; intro c; cases c
  cases hLt : Nat.blt (uintVal b) w.bitWidth with
  | true =>
    have hBLt : uintVal b < w.bitWidth := (nat_blt_iff _ _).1 hLt
    have hSpecEq :
        ushCheckedSpec op w (uintVal a) (uintVal b) =
          some (ushWrapSpec op w (uintVal a) (uintVal b)) := by
      cases hOp with
      | inl h =>
        subst h; dsimp only [ushCheckedSpec, ushWrapSpec]
        exact specUintCheckedShl_some_eq_wrapping hBLt
      | inr h =>
        subst h; dsimp only [ushCheckedSpec, ushWrapSpec]
        exact specUintCheckedShr_some_eq_wrapping hBLt
    rw [hSpecEq]
    dsimp only [ushOptUintVal]
    let resSv := mkUint w (ushWrapSpec op w (uintVal a) (uintVal b))
    have hResChk : checkValV2 (.scalar resSv) (.int w false) = true :=
      checkValV2_mkUint w _
    dsimp only [ltFlag]
    rw [hLt]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.bool true)), .immediate (some (.scalar resSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok hNotOff
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (ush_evalBinOp_shift hOp haW haS haWf hbW hbS hbWf))
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate (some (.optionVal (some (.scalar resSv)))),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.bool true)), .immediate (some (.scalar resSv))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.bool true)),
                .immediate (some (.scalar resSv))])
        (v := .optionVal (some (.scalar resSv)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_some_ok hOptRefl
          (ush_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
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
    have hSpecNone :
        ushCheckedSpec op w (uintVal a) (uintVal b) = none := by
      cases hOp with
      | inl h =>
        subst h; unfold ushCheckedSpec specUintCheckedShl
        rw [ite_bool_false hLt]
      | inr h =>
        subst h; unfold ushCheckedSpec specUintCheckedShr
        rw [ite_bool_false hLt]
    rw [hSpecNone]
    dsimp only [ushOptUintVal]
    dsimp only [ltFlag]
    rw [hLt]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.bool false)), .immediate none])
        (v := .optionVal none)
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok hOptRefl)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `uN::checked_shl` executes cleanly across all 6 integer widths. -/
theorem uintCheckedShl_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintCheckedShlBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (ushOptUintVal w (specUintCheckedShl w (uintVal a) (uintVal b))) :=
  ush_checked_exec "anneal::stdlib_model::unsigned_shifts::checked_shl"
    .shl (Or.inl rfl) w cm a b hCM hA hB

/-- `uN::checked_shr` executes cleanly across all 6 integer widths. -/
theorem uintCheckedShr_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintCheckedShrBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (ushOptUintVal w (specUintCheckedShr w (uintVal a) (uintVal b))) :=
  ush_checked_exec "anneal::stdlib_model::unsigned_shifts::checked_shr"
    .shr (Or.inr rfl) w cm a b hCM hA hB

private theorem ush_unbounded_exec (id : String) (op : BinOp)
    (hOp : op = .shl ∨ op = .shr) (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (ushUnboundedShiftBody id op w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (ushUnboundedSpec op w (uintVal a)
        (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int .i32 false] = true := by
    change (checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int .i32 false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (ushUnboundedShiftBody id op w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let ltFlag := Nat.blt (uintVal b) w.bitWidth
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.bool ltFlag))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (ush_u32Const_ok _ _ w _)
        (ush_evalBinOp_lt_bitWidth hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  have hNotOff : op ≠ .offset := by
    cases hOp with
    | inl h => rw [h]; intro c; cases c
    | inr h => rw [h]; intro c; cases c
  cases hLt : Nat.blt (uintVal b) w.bitWidth with
  | true =>
    have hBLt : uintVal b < w.bitWidth := (nat_blt_iff _ _).1 hLt
    have hSpecEq :
        ushUnboundedSpec op w (uintVal a) (uintVal b) =
          ushWrapSpec op w (uintVal a) (uintVal b) := by
      cases hOp with
      | inl h =>
        subst h
        unfold ushUnboundedSpec ushWrapSpec specUintUnboundedShl
          specUintWrappingShl
        rw [ite_bool_true hLt, nat_mod_eq_of_lt hBLt]
      | inr h =>
        subst h
        unfold ushUnboundedSpec ushWrapSpec specUintUnboundedShr
          specUintWrappingShr
        rw [ite_bool_true hLt, nat_mod_eq_of_lt hBLt]
    rw [hSpecEq]
    let resSv := mkUint w (ushWrapSpec op w (uintVal a) (uintVal b))
    have hResChk : checkValV2 (.scalar resSv) (.int w false) = true :=
      checkValV2_mkUint w _
    dsimp only [ltFlag]
    rw [hLt]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar resSv)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.bool true))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok hNotOff
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (ush_evalBinOp_shift hOp haW haS haWf hbW hbS hbWf))
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    have hSpec0 :
        ushUnboundedSpec op w (uintVal a) (uintVal b) = 0 := by
      cases hOp with
      | inl h =>
        subst h; unfold ushUnboundedSpec specUintUnboundedShl
        rw [ite_bool_false hLt]
      | inr h =>
        subst h; unfold ushUnboundedSpec specUintUnboundedShr
        rw [ite_bool_false hLt]
    rw [hSpec0]
    let zSv := mkUint w 0
    have hZChk : checkValV2 (.scalar zSv) (.int w false) = true :=
      checkValV2_mkUint w 0
    dsimp only [ltFlag]
    rw [hLt]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar zSv)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate (some (.bool false))])
        (v := .scalar zSv)
        rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok (ush_zeroConst_ok _ _ w _)
          (mirTy_int_beq_refl w false))
        (stdlib_writePlaceDestV2_local_imm hZChk rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar zSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `uN::unbounded_shl` executes cleanly across all 6 integer widths. -/
theorem uintUnboundedShl_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintUnboundedShlBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintUnboundedShl w (uintVal a)
        (uintVal b)))) :=
  ush_unbounded_exec "anneal::stdlib_model::unsigned_shifts::unbounded_shl"
    .shl (Or.inl rfl) w cm a b hCM hA hB

/-- `uN::unbounded_shr` executes cleanly across all 6 integer widths. -/
theorem uintUnboundedShr_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintUnboundedShrBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintUnboundedShr w (uintVal a)
        (uintVal b)))) :=
  ush_unbounded_exec "anneal::stdlib_model::unsigned_shifts::unbounded_shr"
    .shr (Or.inr rfl) w cm a b hCM hA hB

private theorem ush_rotate_exec (id : String) (opA opB : BinOp)
    (hAOp : opA = .shl ∨ opA = .shr) (hBOp : opB = .shl ∨ opB = .shr)
    (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (ushRotateBody id opA opB w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (Nat.lor
        (ushWrapSpec opA w (uintVal a) (Nat.mod (uintVal b) w.bitWidth))
        (ushWrapSpec opB w (uintVal a)
          (w.bitWidth - Nat.mod (uintVal b) w.bitWidth))))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int .i32 false] = true := by
    change (checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int .i32 false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (ushRotateBody id opA opB w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none,
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let s := Nat.mod (uintVal b) w.bitWidth
  have hsLt : s < w.bitWidth := nat_mod_lt (uintVal b) (ush_bitWidth_pos w)
  let sSv := mkUint .i32 s
  have hsChk : checkValV2 (.scalar sSv) (.int .i32 false) = true :=
    checkValV2_mkUint .i32 s
  have hsVal : uintVal sSv = s := by
    rw [uintVal_mkUint]
    exact nat_mod_eq_of_lt (Nat.lt_trans hsLt (ush_bitWidth_lt_u32 w))
  let partANat := ushWrapSpec opA w (uintVal a) s
  let partASv := mkUint w partANat
  have hAChk : checkValV2 (.scalar partASv) (.int w false) = true :=
    checkValV2_mkUint w partANat
  have hAVal : uintVal partASv = partANat := by
    rw [uintVal_mkUint]
    dsimp only [partANat]
    cases hAOp with
    | inl h =>
      rw [h]; dsimp only [ushWrapSpec, specUintWrappingShl]
      exact nat_mod_eq_of_lt (nat_mod_lt _ (uintMod_pos w))
    | inr h =>
      rw [h]; dsimp only [ushWrapSpec, specUintWrappingShr]
      exact nat_mod_eq_of_lt (nat_mod_lt _ (uintMod_pos w))
  let inv := w.bitWidth - s
  let invSv := mkUint .i32 inv
  have hInvChk : checkValV2 (.scalar invSv) (.int .i32 false) = true :=
    checkValV2_mkUint .i32 inv
  have hInvVal : uintVal invSv = inv := by
    rw [uintVal_mkUint]
    exact nat_mod_eq_of_lt
      (Nat.lt_of_le_of_lt (Nat.sub_le w.bitWidth s) (ush_bitWidth_lt_u32 w))
  let partBNat := ushWrapSpec opB w (uintVal a) inv
  let partBSv := mkUint w partBNat
  have hBChk : checkValV2 (.scalar partBSv) (.int w false) = true :=
    checkValV2_mkUint w partBNat
  have hBVal : uintVal partBSv = partBNat := by
    rw [uintVal_mkUint]
    dsimp only [partBNat]
    cases hBOp with
    | inl h =>
      rw [h]; dsimp only [ushWrapSpec, specUintWrappingShl]
      exact nat_mod_eq_of_lt (nat_mod_lt _ (uintMod_pos w))
    | inr h =>
      rw [h]; dsimp only [ushWrapSpec, specUintWrappingShr]
      exact nat_mod_eq_of_lt (nat_mod_lt _ (uintMod_pos w))
  let retSv := mkUint w (Nat.lor partANat partBNat)
  have hRetChk : checkValV2 (.scalar retSv) (.int w false) = true :=
    checkValV2_mkUint w (Nat.lor partANat partBNat)
  have hANotOff : opA ≠ .offset := by
    cases hAOp with
    | inl h => rw [h]; intro c; cases c
    | inr h => rw [h]; intro c; cases c
  have hBNotOff : opB ≠ .offset := by
    cases hBOp with
    | inl h => rw [h]; intro c; cases c
    | inr h => rw [h]; intro c; cases c
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar sSv)),
     .immediate none, .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (ush_u32Const_ok _ _ w _)
        (ush_evalBinOp_rem_bitWidth hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm hsChk rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar sSv)),
     .immediate (some (.scalar partASv)), .immediate none, .immediate none])
  · have hOpShA := ush_evalBinOp_shift hAOp haW haS haWf rfl rfl
      (checkVal_uint_elim hsChk).2.2
    rw [hsVal] at hOpShA
    exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok hANotOff
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        hOpShA)
      (stdlib_writePlaceDestV2_local_imm hAChk rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 3
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar sSv)),
     .immediate (some (.scalar partASv)), .immediate (some (.scalar invSv)),
     .immediate none])
  · have hSub := ush_evalBinOp_sub_bitWidth (w := w) hsLt
    change evalBinOp .sub (.scalar ⟨.i32, false, BitVec.ofNat 128 w.bitWidth⟩)
        (.scalar sSv) = .ok (.scalar invSv) at hSub
    exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (ush_u32Const_ok _ _ w _)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        hSub)
      (stdlib_writePlaceDestV2_local_imm hInvChk rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 4
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar sSv)),
     .immediate (some (.scalar partASv)), .immediate (some (.scalar invSv)),
     .immediate (some (.scalar partBSv))])
  · have hOpShB := ush_evalBinOp_shift hBOp haW haS haWf rfl rfl
      (checkVal_uint_elim hInvChk).2.2
    rw [hInvVal] at hOpShB
    exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok hBNotOff
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        hOpShB)
      (stdlib_writePlaceDestV2_local_imm hBChk rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 5
    [.immediate (some (.scalar retSv)), .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar sSv)),
     .immediate (some (.scalar partASv)), .immediate (some (.scalar invSv)),
     .immediate (some (.scalar partBSv))])
  · have hOr := ush_evalBinOp_bitOr (a := partASv) (b := partBSv) rfl rfl
      (checkVal_uint_elim hAChk).2.2 rfl rfl (checkVal_uint_elim hBChk).2.2
    rw [hAVal, hBVal] at hOr
    exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        hOr)
      (stdlib_writePlaceDestV2_local_imm hRetChk rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.scalar retSv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

/-- `uN::rotate_left` executes cleanly across all 6 integer widths. -/
theorem uintRotateLeft_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintRotateLeftBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintRotateLeft w (uintVal a) (uintVal b)))) := by
  have h := ush_rotate_exec "anneal::stdlib_model::unsigned_shifts::rotate_left"
    .shl .shr (Or.inl rfl) (Or.inr rfl) w cm a b hCM hA hB
  dsimp only [specUintRotateLeft]
  rw [ush_mkUint_mod w (Nat.lor _ _)]
  have hInvMod :
      specUintWrappingShr w (uintVal a)
        (Nat.mod (w.bitWidth - Nat.mod (uintVal b) w.bitWidth) w.bitWidth) =
      specUintWrappingShr w (uintVal a)
        (w.bitWidth - Nat.mod (uintVal b) w.bitWidth) := by
    unfold specUintWrappingShr
    rw [nat_mod_mod]
  rw [hInvMod]
  exact h

/-- `uN::rotate_right` executes cleanly across all 6 integer widths. -/
theorem uintRotateRight_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintRotateRightBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintRotateRight w (uintVal a)
        (uintVal b)))) := by
  have h := ush_rotate_exec
    "anneal::stdlib_model::unsigned_shifts::rotate_right"
    .shr .shl (Or.inr rfl) (Or.inl rfl) w cm a b hCM hA hB
  dsimp only [specUintRotateRight]
  rw [ush_mkUint_mod w (Nat.lor _ _)]
  have hInvMod :
      specUintWrappingShl w (uintVal a)
        (Nat.mod (w.bitWidth - Nat.mod (uintVal b) w.bitWidth) w.bitWidth) =
      specUintWrappingShl w (uintVal a)
        (w.bitWidth - Nat.mod (uintVal b) w.bitWidth) := by
    unfold specUintWrappingShl
    rw [nat_mod_mod]
  rw [hInvMod]
  exact h

/-! ## 5. Concrete Non-Vacuity & Boundary Canaries (`u8`, `u64`) -/

private theorem ush_u8_val (n : Nat) (h : n < 256) :
    uintVal (mkUint .i8 n) = n := by
  rw [uintVal_mkUint]
  exact nat_mod_eq_of_lt h

private theorem ush_u32_val (n : Nat) (h : n < 1000) :
    uintVal (mkUint .i32 n) = n := by
  rw [uintVal_mkUint]
  exact nat_mod_eq_of_lt (Nat.lt_trans h (by decide))

private theorem ush_u64_val (n : Nat) (h : n < 1000) :
    uintVal (mkUint .i64 n) = n := by
  rw [uintVal_mkUint]
  exact nat_mod_eq_of_lt (Nat.lt_trans h (by decide))

theorem ush_u8_u64_canaries (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (uintRotateLeftBody .i8)
      { args := [.scalar (mkUint .i8 0x12), .scalar (mkUint .i32 4)],
        callerMem := cm }
      (.scalar (mkUint .i8 0x21)) ∧
    PureStdlibResultV2 (uintRotateRightBody .i8)
      { args := [.scalar (mkUint .i8 0x21), .scalar (mkUint .i32 4)],
        callerMem := cm }
      (.scalar (mkUint .i8 0x12)) ∧
    PureStdlibResultV2 (uintCheckedShlBody .i8)
      { args := [.scalar (mkUint .i8 1), .scalar (mkUint .i32 8)],
        callerMem := cm }
      (.optionVal none) ∧
    PureStdlibResultV2 (uintCheckedShrBody .i64)
      { args := [.scalar (mkUint .i64 256), .scalar (mkUint .i32 4)],
        callerMem := cm }
      (.optionVal (some (.scalar (mkUint .i64 16)))) ∧
    PureStdlibResultV2 (uintUnboundedShlBody .i64)
      { args := [.scalar (mkUint .i64 9), .scalar (mkUint .i32 64)],
        callerMem := cm }
      (.scalar (mkUint .i64 0)) := by
  have hRL := uintRotateLeft_exec .i8 cm (mkUint .i8 0x12) (mkUint .i32 4)
    hCM (checkValV2_mkUint .i8 0x12) (checkValV2_mkUint .i32 4)
  have hRR := uintRotateRight_exec .i8 cm (mkUint .i8 0x21) (mkUint .i32 4)
    hCM (checkValV2_mkUint .i8 0x21) (checkValV2_mkUint .i32 4)
  have hC8 := uintCheckedShl_exec .i8 cm (mkUint .i8 1) (mkUint .i32 8)
    hCM (checkValV2_mkUint .i8 1) (checkValV2_mkUint .i32 8)
  have hR4 := uintCheckedShr_exec .i64 cm (mkUint .i64 256) (mkUint .i32 4)
    hCM (checkValV2_mkUint .i64 256) (checkValV2_mkUint .i32 4)
  have hU64 := uintUnboundedShl_exec .i64 cm (mkUint .i64 9) (mkUint .i32 64)
    hCM (checkValV2_mkUint .i64 9) (checkValV2_mkUint .i32 64)
  rw [ush_u8_val 0x12 (by decide), ush_u32_val 4 (by decide)] at hRL
  rw [ush_u8_val 0x21 (by decide), ush_u32_val 4 (by decide)] at hRR
  rw [ush_u8_val 1 (by decide), ush_u32_val 8 (by decide)] at hC8
  rw [ush_u64_val 256 (by decide), ush_u32_val 4 (by decide)] at hR4
  rw [ush_u64_val 9 (by decide), ush_u32_val 64 (by decide)] at hU64
  have hRLV : specUintRotateLeft .i8 0x12 4 = 0x21 := by
    unfold specUintRotateLeft specUintWrappingShl specUintWrappingShr uintMod
    decide
  have hRRV : specUintRotateRight .i8 0x21 4 = 0x12 := by
    unfold specUintRotateRight specUintWrappingShr specUintWrappingShl uintMod
    decide
  have hC8V : ushOptUintVal .i8 (specUintCheckedShl .i8 1 8) =
      .optionVal none := by
    unfold specUintCheckedShl ushOptUintVal
    have hF : Nat.blt 8 IntWidth.i8.bitWidth = false := by decide
    rw [ite_bool_false hF]
  have hR4V : ushOptUintVal .i64 (specUintCheckedShr .i64 256 4) =
      .optionVal (some (.scalar (mkUint .i64 16))) := by
    unfold specUintCheckedShr ushOptUintVal uintMod
    have hT : Nat.blt 4 IntWidth.i64.bitWidth = true := by decide
    have hM : Nat.mod (Nat.shiftRight 256 4) (intWidthModulus .i64) = 16 := by
      decide
    rw [ite_bool_true hT, hM]
  have hU64V : specUintUnboundedShl .i64 9 64 = 0 := by
    unfold specUintUnboundedShl
    have hF : Nat.blt 64 IntWidth.i64.bitWidth = false := by decide
    rw [ite_bool_false hF]
  rw [hRLV] at hRL
  rw [hRRV] at hRR
  rw [hC8V] at hC8
  rw [hR4V] at hR4
  rw [hU64V] at hU64
  exact ⟨hRL, hRR, hC8, hR4, hU64⟩

end Anneal.Stdlib.UnsignedShifts

end
