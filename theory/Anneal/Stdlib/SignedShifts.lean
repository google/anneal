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
public import Anneal.Stdlib.SysrootNum

public section

namespace Anneal.Stdlib.SignedShifts

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.SysrootNum

/-!
# Verified Signed Shift Operations (`Anneal.Stdlib.SignedShifts`)

Pure mathematical specifications, arithmetic-shift sign-preservation laws, and
zero-`CoreCallOp` Profile v2 MIR models covering signed integer shift methods
across all six signed integer widths (`i8`, `i16`, `i32`, `i64`, `i128`,
`isize`):
- `iN::wrapping_shl` / `iN::wrapping_shr`
- `iN::checked_shl` / `iN::checked_shr`
- `iN::unbounded_shl` / `iN::unbounded_shr`

Every MIR model uses only primitive binary operators (`BinOp.shl`, `BinOp.shr`,
`BinOp.lt`), `SwitchInt`, and `Rvalue.aggregateOption`, with zero trusted
`CoreCallOp` axioms. In particular, `iN::unbounded_shr` implements Rust's exact
sign-extending fallback when `rhs ≥ Self::BITS` (returning `-1` for negative
inputs and `0` for non-negative inputs).

Gap & Standalone Scope: all operational MIR bodies in this module use synthetic
`anneal::stdlib_model::signed_shifts::*` identities and by-value signatures
rather than captured sysroot `core::num` MIR; automated bridging to captured
sysroot `core` bodies remains separate from this library. Intentionally
excluded from `Anneal.Stdlib` and `Anneal.Stdlib.Canaries` (concrete `i8` and
`i64` boundary witnesses live locally below) so parallel `Anneal.Stdlib.*` PRs
merge without shared-file conflicts prior to consolidated umbrella wiring.
-/

/-! ## 1. Pure Mathematical Specifications & Sign-Preservation Laws -/

/-- Pure specification of `iN::wrapping_shl(x, rhs)` at width `w`. -/
@[expose] noncomputable def specSintWrappingShl (w : IntWidth)
    (x : Int) (rhs : Nat) : Int :=
  specWrapInt w true (intShiftLeft x (Nat.mod rhs w.bitWidth))

/-- Pure specification of `iN::wrapping_shr(x, rhs)` at width `w`. -/
@[expose] noncomputable def specSintWrappingShr (w : IntWidth)
    (x : Int) (rhs : Nat) : Int :=
  specWrapInt w true (intShiftRight x (Nat.mod rhs w.bitWidth))

/-- Pure specification of `iN::checked_shl(x, rhs)` returning `none` iff
`rhs ≥ w.bitWidth`. -/
@[expose] noncomputable def specSintCheckedShl (w : IntWidth)
    (x : Int) (rhs : Nat) : Option Int :=
  if Nat.blt rhs w.bitWidth then
    some (specWrapInt w true (intShiftLeft x rhs))
  else none

/-- Pure specification of `iN::checked_shr(x, rhs)` returning `none` iff
`rhs ≥ w.bitWidth`. -/
@[expose] noncomputable def specSintCheckedShr (w : IntWidth)
    (x : Int) (rhs : Nat) : Option Int :=
  if Nat.blt rhs w.bitWidth then
    some (specWrapInt w true (intShiftRight x rhs))
  else none

/-- Pure specification of `iN::unbounded_shl(x, rhs)` returning `0` iff
`rhs ≥ w.bitWidth`. -/
@[expose] noncomputable def specSintUnboundedShl (w : IntWidth)
    (x : Int) (rhs : Nat) : Int :=
  if Nat.blt rhs w.bitWidth then specWrapInt w true (intShiftLeft x rhs)
  else Int.ofNat 0

/-- Pure specification of `iN::unbounded_shr(x, rhs)` with Rust's exact
sign-extending fallback when `rhs ≥ w.bitWidth` (`-1` if `x < 0`, else `0`). -/
@[expose] noncomputable def specSintUnboundedShr (w : IntWidth)
    (x : Int) (rhs : Nat) : Int :=
  if Nat.blt rhs w.bitWidth then specWrapInt w true (intShiftRight x rhs)
  else if decide (x < Int.ofNat 0) then Int.negSucc 0 else Int.ofNat 0

/-- Encode an optional signed `Int` payload as Profile v2 `Option<iN>`. -/
@[expose] noncomputable def sshOptSintVal (w : IntWidth) : Option Int → Val
  | none => .optionVal none
  | some x => .optionVal (some (.scalar (encodeScalar w true x)))

private theorem ssh_bitWidth_pos (w : IntWidth) : 0 < w.bitWidth := by
  cases w <;> decide

private theorem ssh_bitWidth_lt_u32 (w : IntWidth) :
    w.bitWidth < uintMod .i32 := by
  cases w <;> change _ < Nat.pow 2 32 <;> decide

private theorem ssh_bitWidth_le_128 (w : IntWidth) : w.bitWidth ≤ 128 := by
  cases w <;> decide

private theorem ssh_shiftRight_zero (n : Nat) : Nat.shiftRight n 0 = n :=
  Nat.shiftRight_zero

private theorem ssh_shiftLeft_zero (n : Nat) : Nat.shiftLeft n 0 = n := by
  have hSl : Nat.shiftLeft n 0 = n * Nat.pow 2 0 := Nat.shiftLeft_eq n 0
  rw [hSl, nat_pow_zero, Nat.mul_one]

theorem intShiftLeft_zero (x : Int) : intShiftLeft x 0 = x := by
  cases x with
  | ofNat n =>
    dsimp only [intShiftLeft]
    rw [ssh_shiftLeft_zero]
  | negSucc n =>
    dsimp only [intShiftLeft]
    rw [ssh_shiftLeft_zero, Nat.add_sub_cancel]

theorem intShiftRight_zero (x : Int) : intShiftRight x 0 = x := by
  cases x with
  | ofNat n =>
    dsimp only [intShiftRight]
    rw [ssh_shiftRight_zero]
  | negSucc n =>
    dsimp only [intShiftRight]
    rw [ssh_shiftRight_zero]

private theorem ssh_shiftRight_le (n s : Nat) : Nat.shiftRight n s ≤ n := by
  have hSr : Nat.shiftRight n s = Nat.div n (Nat.pow 2 s) :=
    Nat.shiftRight_eq_div_pow n s
  rw [hSr]
  exact Nat.div_le_self n _

theorem intShiftRight_nonneg {x : Int} (hx : Int.ofNat 0 ≤ x) (s : Nat) :
    Int.ofNat 0 ≤ intShiftRight x s := by
  cases x with
  | ofNat n => exact (int_ofNat_le_iff 0 _).mpr (Nat.zero_le _)
  | negSucc n =>
    exact False.elim (int_not_lt_of_ge hx (int_negSucc_lt_ofNat n 0))

theorem intShiftRight_neg {x : Int} (hx : x < Int.ofNat 0) (s : Nat) :
    intShiftRight x s < Int.ofNat 0 := by
  cases x with
  | ofNat n =>
    exact False.elim (Nat.not_lt_zero n ((int_ofNat_lt_iff n 0).mp hx))
  | negSucc n => exact int_negSucc_lt_ofNat _ 0

/-- Arithmetic right shift never overflows: if `x` lies in `[-2^(bits-1),
2^(bits-1))`, then `intShiftRight x s` also lies in `[-2^(bits-1),
2^(bits-1))` for every shift count `s : Nat`. -/
theorem intShiftRight_inBounds {w : IntWidth} {x : Int}
    (hIn : scalarInBounds w true x) (s : Nat) :
    scalarInBounds w true (intShiftRight x s) := by
  unfold scalarInBounds scalarMinInt scalarUpperBoundInt at hIn
  unfold scalarInBounds scalarMinInt scalarUpperBoundInt
  have hHalfPos : 0 < intWidthHalfModulus w := intWidthHalfModulus_pos w
  have hNegHalf :
      Neg.neg (Int.ofNat (intWidthHalfModulus w)) =
        Int.negSucc (intWidthHalfModulus w - 1) := by
    cases hH : intWidthHalfModulus w with
    | zero => rw [hH] at hHalfPos; exact False.elim (Nat.lt_irrefl 0 hHalfPos)
    | succ k => rfl
  cases x with
  | ofNat n =>
    dsimp only [intShiftRight]
    rw [hNegHalf]
    refine ⟨int_negSucc_le_ofNat _ _, ?_⟩
    have hLt : n < intWidthHalfModulus w := (int_ofNat_lt_iff _ _).mp hIn.2
    exact (int_ofNat_lt_iff _ _).mpr
      (Nat.lt_of_le_of_lt (ssh_shiftRight_le n s) hLt)
  | negSucc n =>
    dsimp only [intShiftRight]
    rw [hNegHalf] at hIn
    rw [hNegHalf]
    have hLeN : n ≤ intWidthHalfModulus w - 1 :=
      (int_negSucc_le_negSucc_iff _ _).mp hIn.1
    exact ⟨(int_negSucc_le_negSucc_iff _ _).mpr
      (Nat.le_trans (ssh_shiftRight_le n s) hLeN),
      int_negSucc_lt_ofNat _ _⟩

theorem specSintWrappingShl_mod_bits (w : IntWidth) (x : Int) (rhs : Nat) :
    specSintWrappingShl w x (Nat.mod rhs w.bitWidth) =
      specSintWrappingShl w x rhs := by
  dsimp only [specSintWrappingShl]
  rw [nat_mod_mod]

theorem specSintWrappingShr_mod_bits (w : IntWidth) (x : Int) (rhs : Nat) :
    specSintWrappingShr w x (Nat.mod rhs w.bitWidth) =
      specSintWrappingShr w x rhs := by
  dsimp only [specSintWrappingShr]
  rw [nat_mod_mod]

theorem specSintWrappingShl_zero (w : IntWidth) {x : Int}
    (hIn : scalarInBounds w true x) :
    specSintWrappingShl w x 0 = x := by
  dsimp only [specSintWrappingShl]
  have hMod0 : Nat.mod 0 w.bitWidth = 0 := Nat.zero_mod w.bitWidth
  rw [hMod0, intShiftLeft_zero]
  exact specWrapInt_eq_self_of_inBounds hIn

theorem specSintWrappingShr_zero (w : IntWidth) {x : Int}
    (hIn : scalarInBounds w true x) :
    specSintWrappingShr w x 0 = x := by
  dsimp only [specSintWrappingShr]
  have hMod0 : Nat.mod 0 w.bitWidth = 0 := Nat.zero_mod w.bitWidth
  rw [hMod0, intShiftRight_zero]
  exact specWrapInt_eq_self_of_inBounds hIn

theorem specSintWrappingShr_eq_math (w : IntWidth) {x : Int}
    (hIn : scalarInBounds w true x) (rhs : Nat) :
    specSintWrappingShr w x rhs =
      intShiftRight x (Nat.mod rhs w.bitWidth) := by
  dsimp only [specSintWrappingShr]
  exact specWrapInt_eq_self_of_inBounds (intShiftRight_inBounds hIn _)

theorem specSintCheckedShl_isSome_iff (w : IntWidth) (x : Int) (rhs : Nat) :
    (specSintCheckedShl w x rhs).isSome = true ↔ rhs < w.bitWidth := by
  dsimp only [specSintCheckedShl]
  cases hLt : Nat.blt rhs w.bitWidth with
  | true =>
    rw [ite_bool_true rfl]
    exact ⟨fun _ => (nat_blt_iff _ _).mp hLt, fun _ => rfl⟩
  | false =>
    rw [ite_bool_false rfl]
    exact ⟨(fun h => by cases h),
      fun h => False.elim (Nat.not_lt_of_ge ((nat_blt_false_iff _ _).mp hLt) h)⟩

theorem specSintCheckedShr_isSome_iff (w : IntWidth) (x : Int) (rhs : Nat) :
    (specSintCheckedShr w x rhs).isSome = true ↔ rhs < w.bitWidth := by
  dsimp only [specSintCheckedShr]
  cases hLt : Nat.blt rhs w.bitWidth with
  | true =>
    rw [ite_bool_true rfl]
    exact ⟨fun _ => (nat_blt_iff _ _).mp hLt, fun _ => rfl⟩
  | false =>
    rw [ite_bool_false rfl]
    exact ⟨(fun h => by cases h),
      fun h => False.elim (Nat.not_lt_of_ge ((nat_blt_false_iff _ _).mp hLt) h)⟩

theorem specSintUnboundedShr_ge_bits (w : IntWidth) (x : Int) {rhs : Nat}
    (hGe : w.bitWidth ≤ rhs) :
    specSintUnboundedShr w x rhs =
      if decide (x < Int.ofNat 0) then Int.negSucc 0 else Int.ofNat 0 := by
  dsimp only [specSintUnboundedShr]
  rw [ite_bool_false (nat_blt_false hGe)]

/-! ## 2. Zero-`CoreCallOp` Profile v2 MIR Constructors -/

@[expose] noncomputable def sshU32Const (n : Nat) : Operand :=
  .constant { ty := .int .i32 false, lit := .scalar (BitVec.ofNat 128 n) }

@[expose] noncomputable def sshSintZeroConst (w : IntWidth) : Operand :=
  .constant { ty := .int w true, lit := .scalar (BitVec.ofNat 128 0) }

@[expose] noncomputable def sshSintNegOneConst (w : IntWidth) : Operand :=
  .constant { ty := .int w true, lit := .scalar (BitVec.ofNat 128 (uintMax w)) }

/-- Straight-line MIR model for `iN::wrapping_shl` / `iN::wrapping_shr`. -/
@[expose] noncomputable def sintWrappingShiftBody (id : String) (op : BinOp)
    (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .int .i32 false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

@[expose] noncomputable def sintWrappingShlBody (w : IntWidth) : Body :=
  sintWrappingShiftBody "anneal::stdlib_model::signed_shifts::wrapping_shl"
    .shl w

@[expose] noncomputable def sintWrappingShrBody (w : IntWidth) : Body :=
  sintWrappingShiftBody "anneal::stdlib_model::signed_shifts::wrapping_shr"
    .shr w

/-- Branching MIR model for `iN::checked_shl` / `iN::checked_shr`:
- `bb0`: `_3 := _2 < bits`; `switchInt(_3) -> [1: bb1, _: bb2]`
- `bb1`: `_4 := _1 op _2`; `_0 := Some(_4)`; `return`
- `bb2`: `_0 := None`; `return` -/
@[expose] noncomputable def sintCheckedShiftBody (id : String) (op : BinOp)
    (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w true), .int w true, .int .i32 false,
      .bool, .int w true]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .lt (.copy ⟨2, []⟩) (sshU32Const w.bitWidth))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } }
      , { statements := [
            .assign ⟨4, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
            .assign ⟨0, []⟩ (.aggregateOption 1 (.int w true)
              (some (.copy ⟨4, []⟩)))
          ]
          terminator := .return_ }
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 0 (.int w true) none)
          ]
          terminator := .return_ }
    ] }

@[expose] noncomputable def sintCheckedShlBody (w : IntWidth) : Body :=
  sintCheckedShiftBody "anneal::stdlib_model::signed_shifts::checked_shl"
    .shl w

@[expose] noncomputable def sintCheckedShrBody (w : IntWidth) : Body :=
  sintCheckedShiftBody "anneal::stdlib_model::signed_shifts::checked_shr"
    .shr w

/-- Branching MIR model for `iN::unbounded_shl`:
- `bb0`: `_3 := _2 < bits`; `switchInt(_3) -> [1: bb1, _: bb2]`
- `bb1`: `_0 := _1 << _2`; `return`
- `bb2`: `_0 := 0`; `return` -/
@[expose] noncomputable def sintUnboundedShlBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_shifts::unbounded_shl"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .int .i32 false, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .lt (.copy ⟨2, []⟩) (sshU32Const w.bitWidth))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } }
      , { statements := [
            .assign ⟨0, []⟩ (.binaryOp .shl (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
          ]
          terminator := .return_ }
      , { statements := [
            .assign ⟨0, []⟩ (.use (sshSintZeroConst w))
          ]
          terminator := .return_ }
    ] }

/-- Sign-extending MIR model for `iN::unbounded_shr`:
- `bb0`: `_3 := _2 < bits`; `switchInt(_3) -> [1: bb1, _: bb2]`
- `bb1`: `_0 := _1 >> _2`; `return`
- `bb2`: `_4 := _1 < 0`; `switchInt(_4) -> [1: bb3, _: bb4]`
- `bb3`: `_0 := -1`; `return`
- `bb4`: `_0 := 0`; `return` -/
@[expose] noncomputable def sintUnboundedShrBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::signed_shifts::unbounded_shr"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w true, .int w true, .int .i32 false, .bool, .bool]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .lt (.copy ⟨2, []⟩) (sshU32Const w.bitWidth))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } }
      , { statements := [
            .assign ⟨0, []⟩ (.binaryOp .shr (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
          ]
          terminator := .return_ }
      , { statements := [
            .assign ⟨4, []⟩
              (.binaryOp .lt (.copy ⟨1, []⟩) (sshSintZeroConst w))
          ]
          terminator := .switchInt (.copy ⟨4, []⟩)
            { branches := [(1, 3)], otherwise := 4 } }
      , { statements := [
            .assign ⟨0, []⟩ (.use (sshSintNegOneConst w))
          ]
          terminator := .return_ }
      , { statements := [
            .assign ⟨0, []⟩ (.use (sshSintZeroConst w))
          ]
          terminator := .return_ }
    ] }

/-! ## 3. Operational Helpers & Evaluation Bridges (All 6 Widths) -/

private theorem ssh_evalOperandToSlotV2_copy_local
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

private theorem ssh_encodeScalar_specWrapInt (w : IntWidth) (x : Int) :
    encodeScalar w true (specWrapInt w true x) = encodeScalar w true x := by
  rw [← decodeScalar_encodeScalar w true x]
  exact encodeScalar_decodeScalar (checkValV2_encodeScalar w true x)

private theorem ssh_encodeScalar_zero (w : IntWidth) :
    encodeScalar w true (Int.ofNat 0) =
      ⟨w, true, BitVec.ofNat 128 0⟩ := by
  dsimp only [encodeScalar]
  apply congrArg (ScalarVal.mk w true)
  apply bitVec_eq_of_toNat_eq
  have hEnc : (encodeScalar w true (Int.ofNat 0)).bits.toNat =
      specWrapBits w (Int.ofNat 0) := encodeScalar_toNat w true (Int.ofNat 0)
  dsimp only [encodeScalar] at hEnc
  rw [hEnc, specWrapBits_ofNat]
  have hZ : Nat.mod 0 (uintMod w) = 0 := Nat.zero_mod (uintMod w)
  rw [hZ]
  rfl

private theorem ssh_encodeScalar_negOne (w : IntWidth) :
    encodeScalar w true (Int.negSucc 0) =
      ⟨w, true, BitVec.ofNat 128 (uintMax w)⟩ := by
  dsimp only [encodeScalar]
  apply congrArg (ScalarVal.mk w true)
  apply bitVec_eq_of_toNat_eq
  have hEnc : (encodeScalar w true (Int.negSucc 0)).bits.toNat =
      specWrapBits w (Int.negSucc 0) :=
    encodeScalar_toNat w true (Int.negSucc 0)
  dsimp only [encodeScalar] at hEnc
  rw [hEnc, specWrapBits_negSucc]
  have hMaxLt : uintMax w < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (uintMod_pos w) (by decide))
      (uintMod_le_pow128 w)
  have hRhs : (BitVec.ofNat 128 (uintMax w)).toNat = uintMax w :=
    nat_mod_eq_of_lt hMaxLt
  have hZ : Nat.mod 0 (uintMod w) = 0 := Nat.zero_mod (uintMod w)
  rw [hRhs, hZ]
  rfl

private theorem ssh_checkVal_sint_elim {sv : ScalarVal} {w : IntWidth}
    (h : checkVal (.scalar sv) (.int w true) = true) :
    sv.width = w ∧ sv.signed = true ∧ sv.wf = true := by
  have hI := checkVal_int_iff.mp h
  cases hI with
  | intro bits hRest =>
    cases hRest with
    | intro hEq hTr =>
      injection hEq with hSv
      rw [hSv]
      refine ⟨rfl, rfl, ?_⟩
      change (truncateBits w bits == bits) = true
      rw [hTr]
      exact beq_self_eq_true bits

private theorem ssh_bv_toNat_eq_uintVal {a : ScalarVal} {w : IntWidth}
    (haW : a.width = w) (haWf : a.wf = true) :
    a.bits.toNat = uintVal a ∧ a.bits.toNat < uintMod w := by
  have hTr : truncateBits a.width a.bits = a.bits := eq_of_beq haWf
  have hN : a.bits.toNat = uintVal a := by
    unfold uintVal; rw [hTr]
  have hLt : a.bits.toNat < uintMod w := by
    rw [hN, ← haW]; exact uintVal_lt_uintMod a
  exact ⟨hN, hLt⟩

private theorem ssh_u32Const_ok (locals : List LocalSlot) (cm : CallerMemory)
    (w : IntWidth) (locs : List MirTy) :
    evalPrimitiveOperandV2 locs locals (entryMemoryWithCaller cm)
        (sshU32Const w.bitWidth) =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 w.bitWidth⟩,
        locals, entryMemoryWithCaller cm) := by
  have hB32 : w.bitWidth < uintMod .i32 := ssh_bitWidth_lt_u32 w
  have hTr : truncateBits .i32 (BitVec.ofNat 128 w.bitWidth) =
      BitVec.ofNat 128 w.bitWidth :=
    stdlib_truncateBits_ofNat_of_lt hB32
  have hBne : (truncateBits .i32 (BitVec.ofNat 128 w.bitWidth) !=
      BitVec.ofNat 128 w.bitWidth) = false := by
    rw [hTr, bne_self_eq_false]
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit sshU32Const
  dsimp only
  rw [hBne, ite_bool_false rfl, hTr]
  rfl

private theorem ssh_sintZeroConst_slot_ok (locals : List LocalSlot)
    (cm : CallerMemory) (w : IntWidth) (locs : List MirTy) :
    evalOperandToSlotV2 locs locals (entryMemoryWithCaller cm)
        (sshSintZeroConst w) =
      .ok (.int w true, some (.scalar (encodeScalar w true (Int.ofNat 0))),
        locals, entryMemoryWithCaller cm) := by
  rw [ssh_encodeScalar_zero]
  have h0Lt : (0 : Nat) < uintMod w := uintMod_pos w
  have hTr : truncateBits w (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 :=
    stdlib_truncateBits_ofNat_of_lt h0Lt
  have hBne : (truncateBits w (BitVec.ofNat 128 0) != BitVec.ofNat 128 0) =
      false := by
    rw [hTr, bne_self_eq_false]
  unfold evalOperandToSlotV2 evalConstLit sshSintZeroConst
  dsimp only
  rw [hBne, ite_bool_false rfl, hTr]

private theorem ssh_sintZeroConst_prim_ok (locals : List LocalSlot)
    (cm : CallerMemory) (w : IntWidth) (locs : List MirTy) :
    evalPrimitiveOperandV2 locs locals (entryMemoryWithCaller cm)
        (sshSintZeroConst w) =
      .ok (.scalar (encodeScalar w true (Int.ofNat 0)),
        locals, entryMemoryWithCaller cm) := by
  unfold evalPrimitiveOperandV2
  rw [ssh_sintZeroConst_slot_ok locals cm w locs]
  rfl

private theorem ssh_sintNegOneConst_slot_ok (locals : List LocalSlot)
    (cm : CallerMemory) (w : IntWidth) (locs : List MirTy) :
    evalOperandToSlotV2 locs locals (entryMemoryWithCaller cm)
        (sshSintNegOneConst w) =
      .ok (.int w true, some (.scalar (encodeScalar w true (Int.negSucc 0))),
        locals, entryMemoryWithCaller cm) := by
  rw [ssh_encodeScalar_negOne]
  have hMaxLt : uintMax w < uintMod w :=
    Nat.sub_lt (uintMod_pos w) (by decide)
  have hTr : truncateBits w (BitVec.ofNat 128 (uintMax w)) =
      BitVec.ofNat 128 (uintMax w) :=
    stdlib_truncateBits_ofNat_of_lt hMaxLt
  have hBne : (truncateBits w (BitVec.ofNat 128 (uintMax w)) !=
      BitVec.ofNat 128 (uintMax w)) = false := by
    rw [hTr, bne_self_eq_false]
  unfold evalOperandToSlotV2 evalConstLit sshSintNegOneConst
  dsimp only
  rw [hBne, ite_bool_false rfl, hTr]

private theorem ssh_evalBinOp_lt_bitWidth {w : IntWidth} {b : ScalarVal}
    (hbW : b.width = .i32) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp .lt (.scalar b)
        (.scalar ⟨.i32, false, BitVec.ofNat 128 w.bitWidth⟩) =
      .ok (.bool (Nat.blt (uintVal b) w.bitWidth)) := by
  let ⟨hbN, hbLt⟩ := ssh_bv_toNat_eq_uintVal hbW hbWf
  have h128 : w.bitWidth < Nat.pow 2 128 :=
    Nat.lt_of_le_of_lt (ssh_bitWidth_le_128 w) (by decide)
  have hToNat : (BitVec.ofNat 128 w.bitWidth).toNat = w.bitWidth :=
    nat_mod_eq_of_lt h128
  have hcLt : (BitVec.ofNat 128 w.bitWidth).toNat < uintMod .i32 := by
    rw [hToNat]; exact ssh_bitWidth_lt_u32 w
  cases b with
  | mk wb sb bb =>
    dsimp only at hbW hbS hbN hbLt
    subst wb; subst sb
    dsimp only [evalBinOp]
    rw [ite_bool_false (b := BinOp.lt.isShift) rfl,
        ite_bool_false (b := !(IntWidth.beq .i32 .i32 && (false == false))) rfl,
        decodeScalar_unsigned_of_lt hbLt, decodeScalar_unsigned_of_lt hcLt,
        hToNat, hbN]
    cases hBlt : Nat.blt (uintVal ⟨.i32, false, bb⟩) w.bitWidth with
    | true =>
      have hIntLt :
          Int.ofNat (uintVal ⟨.i32, false, bb⟩) < Int.ofNat w.bitWidth :=
        (int_ofNat_lt_iff _ _).mpr ((nat_blt_iff _ _).1 hBlt)
      exact congrArg (fun x => Except.ok (Val.bool x)) (decide_eq_true hIntLt)
    | false =>
      have hNotLt : ¬ (uintVal ⟨.i32, false, bb⟩ < w.bitWidth) := fun hc => by
        rw [(nat_blt_iff _ _).2 hc] at hBlt; cases hBlt
      have hIntNot :
          ¬ (Int.ofNat (uintVal ⟨.i32, false, bb⟩) < Int.ofNat w.bitWidth) :=
        fun hc => hNotLt ((int_ofNat_lt_iff _ _).mp hc)
      exact congrArg (fun x => Except.ok (Val.bool x)) (decide_eq_false hIntNot)

private theorem ssh_evalBinOp_lt_sint_zero {w : IntWidth} {a : ScalarVal}
    (haW : a.width = w) (haS : a.signed = true) :
    evalBinOp .lt (.scalar a) (.scalar (encodeScalar w true (Int.ofNat 0))) =
      .ok (.bool (decide (decodeScalar a < Int.ofNat 0))) := by
  have hDec0 :
      decodeScalar (encodeScalar w true (Int.ofNat 0)) = Int.ofNat 0 := by
    rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (scalarInBounds_zero w true)
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS
    subst wa; subst sa
    have hW0 : (encodeScalar w true (Int.ofNat 0)).width = w := rfl
    have hS0 : (encodeScalar w true (Int.ofNat 0)).signed = true := rfl
    have hGuard : (!(IntWidth.beq w w && (true == true))) = false := by
      rw [stdlib_intWidth_beq_refl w]; rfl
    dsimp only [evalBinOp]
    rw [ite_bool_false (b := BinOp.lt.isShift) rfl, hW0, hS0,
        ite_bool_false hGuard, hDec0]

private noncomputable def sshWrapSpec (op : BinOp) (w : IntWidth)
    (x : Int) (rhs : Nat) : Int :=
  match op with
  | .shl => specSintWrappingShl w x rhs
  | _ => specSintWrappingShr w x rhs

private noncomputable def sshCheckedSpec (op : BinOp) (w : IntWidth)
    (x : Int) (rhs : Nat) : Option Int :=
  match op with
  | .shl => specSintCheckedShl w x rhs
  | _ => specSintCheckedShr w x rhs

private theorem ssh_evalBinOp_shift {w : IntWidth} {op : BinOp}
    (hOp : op = .shl ∨ op = .shr) {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = true)
    (hbW : b.width = .i32) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp op (.scalar a) (.scalar b) =
      .ok (.scalar (encodeScalar w true
        (sshWrapSpec op w (decodeScalar a) (uintVal b)))) := by
  let ⟨hbN, hbLt⟩ := ssh_bv_toNat_eq_uintVal hbW hbWf
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS hbN hbLt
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
            decodeScalar_unsigned_of_lt hbLt, hbN]
        unfold evalShiftOp BinOp.isUnchecked
        dsimp only
        rw [hSh, truncateScalar_signed_eq]
        dsimp only
        rw [bool_and_false_right, ite_false_of (fun hc => by cases hc)]
        dsimp only [sshWrapSpec, specSintWrappingShl]
        rw [ssh_encodeScalar_specWrapInt]
        rfl
      | inr hR =>
        subst hR
        dsimp only [evalBinOp]
        rw [ite_bool_true (b := BinOp.shr.isShift) rfl,
            decodeScalar_unsigned_of_lt hbLt, hbN]
        unfold evalShiftOp BinOp.isUnchecked
        dsimp only
        rw [hSh, truncateScalar_signed_eq]
        dsimp only
        rw [bool_and_false_right, ite_false_of (fun hc => by cases hc)]
        dsimp only [sshWrapSpec, specSintWrappingShr]
        rw [ssh_encodeScalar_specWrapInt]
        rfl

/-! ## 4. Operational Profile v2 Execution Proofs (All 6 Widths) -/

private theorem ssh_wrappingShift_exec (id : String) (op : BinOp)
    (hOp : op = .shl ∨ op = .shr) (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (sintWrappingShiftBody id op w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (sshWrapSpec op w (decodeScalar a) (uintVal b)))) := by
  let ⟨haW, haS, _⟩ := ssh_checkVal_sint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w true, .int .i32 false] = true := by
    change (checkVal (.scalar a) (.int w true) &&
      (checkVal (.scalar b) (.int .i32 false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (sintWrappingShiftBody id op w))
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
  let resSv := encodeScalar w true
    (sshWrapSpec op w (decodeScalar a) (uintVal b))
  have hResChk := checkValV2_encodeScalar w true
    (sshWrapSpec op w (decodeScalar a) (uintVal b))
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
        (ssh_evalBinOp_shift hOp haW haS hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

/-- `iN::wrapping_shl` executes cleanly across all 6 signed integer widths. -/
theorem sintWrappingShl_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (sintWrappingShlBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSintWrappingShl w (decodeScalar a) (uintVal b)))) :=
  ssh_wrappingShift_exec _ .shl (Or.inl rfl) w cm a b hCM hA hB

/-- `iN::wrapping_shr` executes cleanly across all 6 signed integer widths. -/
theorem sintWrappingShr_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (sintWrappingShrBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSintWrappingShr w (decodeScalar a) (uintVal b)))) :=
  ssh_wrappingShift_exec _ .shr (Or.inr rfl) w cm a b hCM hA hB

private theorem ssh_checkedShift_exec (id : String) (op : BinOp)
    (hOp : op = .shl ∨ op = .shr) (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (sintCheckedShiftBody id op w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (sshOptSintVal w
        (sshCheckedSpec op w (decodeScalar a) (uintVal b))) := by
  let ⟨haW, haS, _⟩ := ssh_checkVal_sint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w true, .int .i32 false] = true := by
    change (checkVal (.scalar a) (.int w true) &&
      (checkVal (.scalar b) (.int .i32 false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (sintCheckedShiftBody id op w))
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
     .immediate (some (.scalar b)), .immediate (some (.bool ltFlag)),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (ssh_u32Const_ok _ _ w _)
        (ssh_evalBinOp_lt_bitWidth hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  have hOptRefl :
      MirTy.beq (.option (.int w true)) (.option (.int w true)) = true := by
    cases w <;> rfl
  have hNotOff : op ≠ .offset := by
    cases hOp with
    | inl h => rw [h]; intro c; cases c
    | inr h => rw [h]; intro c; cases c
  cases hLt : Nat.blt (uintVal b) w.bitWidth with
  | true =>
    have hBLt : uintVal b < w.bitWidth := (nat_blt_iff _ _).mp hLt
    have hBMod : Nat.mod (uintVal b) w.bitWidth = uintVal b :=
      nat_mod_eq_of_lt hBLt
    have hSpecEq :
        sshOptSintVal w (sshCheckedSpec op w (decodeScalar a) (uintVal b)) =
          .optionVal (some (.scalar (encodeScalar w true
            (sshWrapSpec op w (decodeScalar a) (uintVal b))))) := by
      cases hOp with
      | inl h =>
        subst h
        dsimp only [sshCheckedSpec, specSintCheckedShl, sshWrapSpec,
          specSintWrappingShl]
        rw [ite_bool_true hLt, hBMod]; rfl
      | inr h =>
        subst h
        dsimp only [sshCheckedSpec, specSintCheckedShr, sshWrapSpec,
          specSintWrappingShr]
        rw [ite_bool_true hLt, hBMod]; rfl
    rw [hSpecEq]
    dsimp only [ltFlag]; rw [hLt]
    let resSv := encodeScalar w true
      (sshWrapSpec op w (decodeScalar a) (uintVal b))
    have hResChk := checkValV2_encodeScalar w true
      (sshWrapSpec op w (decodeScalar a) (uintVal b))
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate (some (.scalar resSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok hNotOff
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          (ssh_evalBinOp_shift hOp haW haS hbW hbS hbWf))
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate (some (.optionVal (some (.scalar resSv)))),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.bool true)), .immediate (some (.scalar resSv))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate (some (.bool true)),
                .immediate (some (.scalar resSv))])
        (v := .optionVal (some (.scalar resSv))) rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_some_ok hOptRefl
          (ssh_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (mirTy_int_beq_refl w true) hResChk)
        (stdlib_writePlaceDestV2_local_imm
          (checkValV2_option_some hResChk) rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.optionVal (some (.scalar resSv)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    have hSpecEq :
        sshOptSintVal w (sshCheckedSpec op w (decodeScalar a) (uintVal b)) =
          .optionVal none := by
      cases hOp with
      | inl h =>
        subst h
        dsimp only [sshCheckedSpec, specSintCheckedShl]
        rw [ite_bool_false hLt]; rfl
      | inr h =>
        subst h
        dsimp only [sshCheckedSpec, specSintCheckedShr]
        rw [ite_bool_false hLt]; rfl
    rw [hSpecEq]
    dsimp only [ltFlag]; rw [hLt]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate (some (.bool false)),
                .immediate none])
        (v := .optionVal none) rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok hOptRefl)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `iN::checked_shl` executes cleanly across all 6 signed integer widths. -/
theorem sintCheckedShl_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (sintCheckedShlBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (sshOptSintVal w
        (specSintCheckedShl w (decodeScalar a) (uintVal b))) :=
  ssh_checkedShift_exec _ .shl (Or.inl rfl) w cm a b hCM hA hB

/-- `iN::checked_shr` executes cleanly across all 6 signed integer widths. -/
theorem sintCheckedShr_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (sintCheckedShrBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (sshOptSintVal w
        (specSintCheckedShr w (decodeScalar a) (uintVal b))) :=
  ssh_checkedShift_exec _ .shr (Or.inr rfl) w cm a b hCM hA hB

/-- `iN::unbounded_shl` executes cleanly across all 6 signed integer widths. -/
theorem sintUnboundedShl_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (sintUnboundedShlBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSintUnboundedShl w (decodeScalar a) (uintVal b)))) := by
  let ⟨haW, haS, _⟩ := ssh_checkVal_sint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w true, .int .i32 false] = true := by
    change (checkVal (.scalar a) (.int w true) &&
      (checkVal (.scalar b) (.int .i32 false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (sintUnboundedShlBody w))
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
        (ssh_u32Const_ok _ _ w _)
        (ssh_evalBinOp_lt_bitWidth hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  cases hLt : Nat.blt (uintVal b) w.bitWidth with
  | true =>
    have hBMod : Nat.mod (uintVal b) w.bitWidth = uintVal b :=
      nat_mod_eq_of_lt ((nat_blt_iff _ _).mp hLt)
    dsimp only [specSintUnboundedShl]
    rw [ite_bool_true hLt]
    dsimp only [ltFlag]; rw [hLt]
    let resSv := encodeScalar w true
      (specWrapInt w true (intShiftLeft (decodeScalar a) (uintVal b)))
    have hResChk := checkValV2_encodeScalar w true
      (specWrapInt w true (intShiftLeft (decodeScalar a) (uintVal b)))
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · have hSh := ssh_evalBinOp_shift (Or.inl rfl) haW haS hbW hbS hbWf
      dsimp only [sshWrapSpec, specSintWrappingShl] at hSh
      rw [hBMod] at hSh
      exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          hSh)
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    dsimp only [specSintUnboundedShl]
    rw [ite_bool_false hLt]
    dsimp only [ltFlag]; rw [hLt]
    let zSv := encodeScalar w true (Int.ofNat 0)
    have hZChk := checkValV2_encodeScalar w true (Int.ofNat 0)
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar zSv)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate (some (.bool false))])
        (v := .scalar zSv) rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok (ssh_sintZeroConst_slot_ok _ _ w _)
          (mirTy_int_beq_refl w true))
        (stdlib_writePlaceDestV2_local_imm hZChk rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar zSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `iN::unbounded_shr` executes cleanly across all 6 signed integer widths,
returning `-1` for negative inputs and `0` for non-negative inputs when
`rhs ≥ Self::BITS`. -/
theorem sintUnboundedShr_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w true) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (sintUnboundedShrBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (encodeScalar w true
        (specSintUnboundedShr w (decodeScalar a) (uintVal b)))) := by
  let ⟨haW, haS, _⟩ := ssh_checkVal_sint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w true, .int .i32 false] = true := by
    change (checkVal (.scalar a) (.int w true) &&
      (checkVal (.scalar b) (.int .i32 false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (sintUnboundedShrBody w))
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
     .immediate (some (.scalar b)), .immediate (some (.bool ltFlag)),
     .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        (ssh_u32Const_ok _ _ w _)
        (ssh_evalBinOp_lt_bitWidth hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  cases hLt : Nat.blt (uintVal b) w.bitWidth with
  | true =>
    have hBMod : Nat.mod (uintVal b) w.bitWidth = uintVal b :=
      nat_mod_eq_of_lt ((nat_blt_iff _ _).mp hLt)
    dsimp only [specSintUnboundedShr]
    rw [ite_bool_true hLt]
    dsimp only [ltFlag]; rw [hLt]
    let resSv := encodeScalar w true
      (specWrapInt w true (intShiftRight (decodeScalar a) (uintVal b)))
    have hResChk := checkValV2_encodeScalar w true
      (specWrapInt w true (intShiftRight (decodeScalar a) (uintVal b)))
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate none])
    · have hSh := ssh_evalBinOp_shift (Or.inr rfl) haW haS hbW hbS hbWf
      dsimp only [sshWrapSpec, specSintWrappingShr] at hSh
      rw [hBMod] at hSh
      exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          hSh)
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    dsimp only [specSintUnboundedShr]
    rw [ite_bool_false hLt]
    dsimp only [ltFlag]; rw [hLt]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    let negFlag := decide (decodeScalar a < Int.ofNat 0)
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate (some (.bool negFlag))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (ssh_sintZeroConst_prim_ok _ _ w _)
          (ssh_evalBinOp_lt_sint_zero haW haS))
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    cases hNeg : decide (decodeScalar a < Int.ofNat 0) with
    | true =>
      rw [ite_bool_true rfl]
      dsimp only [negFlag]; rw [hNeg]
      let m1Sv := encodeScalar w true (Int.negSucc 0)
      have hM1Chk := checkValV2_encodeScalar w true (Int.negSucc 0)
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.bool true))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          rfl
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate (some (.scalar m1Sv)), .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.bool true))])
      · exact stdlib_assign_local_ok
          (l1 := [.immediate none, .immediate (some (.scalar a)),
                  .immediate (some (.scalar b)),
                  .immediate (some (.bool false)),
                  .immediate (some (.bool true))])
          (v := .scalar m1Sv) rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok (ssh_sintNegOneConst_slot_ok _ _ w _)
            (mirTy_int_beq_refl w true))
          (stdlib_writePlaceDestV2_local_imm hM1Chk rfl rfl)
          (by cases w <;> rfl)
      apply runsV2_done (out := .returned ⟨.scalar m1Sv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl
    | false =>
      rw [ite_bool_false rfl]
      dsimp only [negFlag]; rw [hNeg]
      let zSv := encodeScalar w true (Int.ofNat 0)
      have hZChk := checkValV2_encodeScalar w true (Int.ofNat 0)
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.bool false))])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          rfl
      apply runsV2_step (s' := stdlibState cm 4 1
        [.immediate (some (.scalar zSv)), .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.bool false))])
      · exact stdlib_assign_local_ok
          (l1 := [.immediate none, .immediate (some (.scalar a)),
                  .immediate (some (.scalar b)),
                  .immediate (some (.bool false)),
                  .immediate (some (.bool false))])
          (v := .scalar zSv) rfl rfl rfl
          (stdlib_evalRvalueV2_use_ok (ssh_sintZeroConst_slot_ok _ _ w _)
            (mirTy_int_beq_refl w true))
          (stdlib_writePlaceDestV2_local_imm hZChk rfl rfl)
          (by cases w <;> rfl)
      apply runsV2_done (out := .returned ⟨.scalar zSv, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl

/-! ## 5. Concrete `i8` & `i64` Boundary Canaries -/

/-- Concrete `i8` and `i64` operational canaries witnessing arithmetic right
shift, sign-extending `unbounded_shr` (`-8 >> 8 = -1`, `7 >> 8 = 0`),
out-of-range `checked_shl = None`, and `i64` `checked_shr (-16) 2 =
Some (-4)`. -/
theorem ssh_i8_i64_canaries (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    let m8 := encodeScalar .i8 true (Int.negSucc 7)
    let p7 := encodeScalar .i8 true (Int.ofNat 7)
    let m16 := encodeScalar .i64 true (Int.negSucc 15)
    PureStdlibResultV2 (sintWrappingShrBody .i8)
      { args := [.scalar m8, .scalar (mkUint .i32 1)], callerMem := cm }
      (.scalar (encodeScalar .i8 true (Int.negSucc 3))) ∧
    PureStdlibResultV2 (sintUnboundedShrBody .i8)
      { args := [.scalar m8, .scalar (mkUint .i32 8)], callerMem := cm }
      (.scalar (encodeScalar .i8 true (Int.negSucc 0))) ∧
    PureStdlibResultV2 (sintUnboundedShrBody .i8)
      { args := [.scalar p7, .scalar (mkUint .i32 8)], callerMem := cm }
      (.scalar (encodeScalar .i8 true (Int.ofNat 0))) ∧
    PureStdlibResultV2 (sintCheckedShlBody .i8)
      { args := [.scalar p7, .scalar (mkUint .i32 8)], callerMem := cm }
      (.optionVal none) ∧
    PureStdlibResultV2 (sintCheckedShrBody .i64)
      { args := [.scalar m16, .scalar (mkUint .i32 2)], callerMem := cm }
      (.optionVal (some (.scalar (encodeScalar .i64 true (Int.negSucc 3))))) :=
  by
  intro m8 p7 m16
  have hm8 : checkVal (.scalar m8) (.int .i8 true) = true :=
    checkValV2_encodeScalar .i8 true (Int.negSucc 7)
  have hp7 : checkVal (.scalar p7) (.int .i8 true) = true :=
    checkValV2_encodeScalar .i8 true (Int.ofNat 7)
  have hm16 : checkVal (.scalar m16) (.int .i64 true) = true :=
    checkValV2_encodeScalar .i64 true (Int.negSucc 15)
  have hu1 : checkVal (.scalar (mkUint .i32 1)) (.int .i32 false) = true :=
    checkValV2_mkUint .i32 1
  have hu2 : checkVal (.scalar (mkUint .i32 2)) (.int .i32 false) = true :=
    checkValV2_mkUint .i32 2
  have hu8 : checkVal (.scalar (mkUint .i32 8)) (.int .i32 false) = true :=
    checkValV2_mkUint .i32 8
  have h1 := sintWrappingShr_exec .i8 cm m8 (mkUint .i32 1) hCM hm8 hu1
  have h2 := sintUnboundedShr_exec .i8 cm m8 (mkUint .i32 8) hCM hm8 hu8
  have h3 := sintUnboundedShr_exec .i8 cm p7 (mkUint .i32 8) hCM hp7 hu8
  have h4 := sintCheckedShl_exec .i8 cm p7 (mkUint .i32 8) hCM hp7 hu8
  have h5 := sintCheckedShr_exec .i64 cm m16 (mkUint .i32 2) hCM hm16 hu2
  have hdm8 : decodeScalar m8 = Int.negSucc 7 := by
    dsimp only [m8]; rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (by
      unfold scalarInBounds scalarMinInt scalarUpperBoundInt
      exact ⟨by decide, by decide⟩)
  have hdp7 : decodeScalar p7 = Int.ofNat 7 := by
    dsimp only [p7]; rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (by
      unfold scalarInBounds scalarMinInt scalarUpperBoundInt
      exact ⟨by decide, by decide⟩)
  have hdm16 : decodeScalar m16 = Int.negSucc 15 := by
    dsimp only [m16]; rw [decodeScalar_encodeScalar]
    exact specWrapInt_eq_self_of_inBounds (by
      unfold scalarInBounds scalarMinInt scalarUpperBoundInt
      exact ⟨by decide, by decide⟩)
  have hv1 : uintVal (mkUint .i32 1) = 1 := by
    rw [uintVal_mkUint]; decide
  have hv2 : uintVal (mkUint .i32 2) = 2 := by
    rw [uintVal_mkUint]; decide
  have hv8 : uintVal (mkUint .i32 8) = 8 := by
    rw [uintVal_mkUint]; decide
  rw [hdm8, hv1] at h1
  rw [hdm8, hv8] at h2
  rw [hdp7, hv8] at h3
  rw [hdp7, hv8] at h4
  rw [hdm16, hv2] at h5
  have hs1 : specSintWrappingShr .i8 (Int.negSucc 7) 1 = Int.negSucc 3 := by
    dsimp only [specSintWrappingShr]
    have hMod : Nat.mod 1 IntWidth.i8.bitWidth = 1 := by decide
    have hSh : intShiftRight (Int.negSucc 7) 1 = Int.negSucc 3 := by
      dsimp only [intShiftRight]
      have hSr : Nat.shiftRight 7 1 = 3 := by decide
      rw [hSr]
    rw [hMod, hSh]
    exact specWrapInt_eq_self_of_inBounds (by
      unfold scalarInBounds scalarMinInt scalarUpperBoundInt
      exact ⟨by decide, by decide⟩)
  have hs2 : specSintUnboundedShr .i8 (Int.negSucc 7) 8 = Int.negSucc 0 := by
    rw [specSintUnboundedShr_ge_bits .i8 _ (by decide)]
    have hNeg : decide (Int.negSucc 7 < Int.ofNat 0) = true := by decide
    rw [ite_bool_true hNeg]
  have hs3 : specSintUnboundedShr .i8 (Int.ofNat 7) 8 = Int.ofNat 0 := by
    rw [specSintUnboundedShr_ge_bits .i8 _ (by decide)]
    have hNeg : decide (Int.ofNat 7 < Int.ofNat 0) = false := by decide
    rw [ite_bool_false hNeg]
  have hs4 : sshOptSintVal .i8 (specSintCheckedShl .i8 (Int.ofNat 7) 8) =
      .optionVal none := by
    dsimp only [specSintCheckedShl]
    have hB : Nat.blt 8 IntWidth.i8.bitWidth = false := by decide
    rw [ite_bool_false hB]; rfl
  have hs5 : sshOptSintVal .i64 (specSintCheckedShr .i64 (Int.negSucc 15) 2) =
      .optionVal (some (.scalar (encodeScalar .i64 true (Int.negSucc 3)))) := by
    dsimp only [specSintCheckedShr]
    have hB : Nat.blt 2 IntWidth.i64.bitWidth = true := by decide
    have hSh : intShiftRight (Int.negSucc 15) 2 = Int.negSucc 3 := by
      dsimp only [intShiftRight]
      have hSr : Nat.shiftRight 15 2 = 3 := by decide
      rw [hSr]
    rw [ite_bool_true hB, hSh]
    have hIn : specWrapInt .i64 true (Int.negSucc 3) = Int.negSucc 3 :=
      specWrapInt_eq_self_of_inBounds (by
        unfold scalarInBounds scalarMinInt scalarUpperBoundInt
        exact ⟨by decide, by decide⟩)
    rw [hIn]; rfl
  rw [hs1] at h1
  rw [hs2] at h2
  rw [hs3] at h3
  rw [hs4] at h4
  rw [hs5] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

end Anneal.Stdlib.SignedShifts

end
