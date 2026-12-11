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

public section

namespace Anneal.Stdlib.UnsignedMulDiv

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::num` Unsigned Multiplication, Division & Remainder
# (`Anneal.Stdlib.UnsignedMulDiv`)

Hand-written Profile v2 MIR models and kernel-checked operational contracts for
unsigned integer multiplication, division, and remainder across all six Rust
integer widths (`w ∈ {.i8, .i16, .i32, .i64, .i128, .isize}`):

- `uN::checked_mul(self, rhs) -> Option<uN>`
- `uN::saturating_mul(self, rhs) -> uN`
- `uN::wrapping_mul(self, rhs) -> uN`
- `uN::checked_div(self, rhs) -> Option<uN>`
- `uN::checked_rem(self, rhs) -> Option<uN>`

Every model lowers purely to primitive MIR operations (`BinOp.mulWithOverflow`,
`BinOp.mul`, `BinOp.eq`, `BinOp.div`, `BinOp.rem`, `SwitchInt`,
`Rvalue.aggregateOption`) without trusted `CoreCallOp` axioms. Both
`checked_div` and `checked_rem` branch explicitly on `rhs == 0`, proving
totality (`WellFormedV2 ∧ BehaviorV2 ∧ ¬ DivergesV2`) without division-by-zero
UB.

Gap: these bodies use non-core `anneal::stdlib_model::unsigned_mul_div::*`
identities rather than captured sysroot `core` MIR; bridging them automatically
to captured `core` bodies is out of scope here.
-/

/-! ## 1. Pure Specifications & Algebraic Laws -/

/-- Pure specification of `uN::checked_mul(a, b)` over `Nat`. -/
@[expose] noncomputable def specUintCheckedMul (w : IntWidth) (a b : Nat) :
    Option Nat :=
  if Nat.blt (a * b) (uintMod w) then some (a * b) else none

/-- Pure specification of `uN::saturating_mul(a, b)` over `Nat`. -/
@[expose] noncomputable def specUintSaturatingMul (w : IntWidth)
    (a b : Nat) : Nat :=
  if Nat.blt (a * b) (uintMod w) then a * b else uintMax w

/-- Pure specification of `uN::wrapping_mul(a, b)` over `Nat`. -/
@[expose] noncomputable def specUintWrappingMul (w : IntWidth)
    (a b : Nat) : Nat :=
  Nat.mod (a * b) (uintMod w)

/-- Pure specification of `uN::checked_div(a, b)` over `Nat`. -/
@[expose] def specUintCheckedDiv (a b : Nat) : Option Nat :=
  if Nat.beq b 0 then none else some (Nat.div a b)

/-- Pure specification of `uN::checked_rem(a, b)` over `Nat`. -/
@[expose] def specUintCheckedRem (a b : Nat) : Option Nat :=
  if Nat.beq b 0 then none else some (Nat.mod a b)

/-- `checked_mul` returns `some (a * b)` iff `a * b < uintMod w`. -/
theorem specUintCheckedMul_some_iff (w : IntWidth) (a b : Nat) :
    specUintCheckedMul w a b = some (a * b) ↔ a * b < uintMod w := by
  unfold specUintCheckedMul
  cases h : Nat.blt (a * b) (uintMod w) with
  | true => exact ⟨fun _ => (nat_blt_iff _ _).mp h, fun _ => rfl⟩
  | false =>
    constructor
    · intro heq; cases heq
    · intro hlt
      have ht := (nat_blt_iff _ _).mpr hlt
      rw [h] at ht; cases ht

theorem specUintCheckedMul_comm (w : IntWidth) (a b : Nat) :
    specUintCheckedMul w a b = specUintCheckedMul w b a := by
  unfold specUintCheckedMul
  rw [Nat.mul_comm a b]

/-- `saturating_mul` is always bounded above by `uintMax w`. -/
theorem specUintSaturatingMul_le_max (w : IntWidth) (a b : Nat) :
    specUintSaturatingMul w a b ≤ uintMax w := by
  unfold specUintSaturatingMul uintMax
  cases h : Nat.blt (a * b) (uintMod w) with
  | true => exact Nat.le_sub_one_of_lt ((nat_blt_iff _ _).mp h)
  | false => exact Nat.le_refl _

theorem specUintSaturatingMul_comm (w : IntWidth) (a b : Nat) :
    specUintSaturatingMul w a b = specUintSaturatingMul w b a := by
  unfold specUintSaturatingMul
  rw [Nat.mul_comm a b]

theorem specUintWrappingMul_comm (w : IntWidth) (a b : Nat) :
    specUintWrappingMul w a b = specUintWrappingMul w b a := by
  unfold specUintWrappingMul
  rw [Nat.mul_comm a b]

theorem specUintWrappingMul_lt_mod (w : IntWidth) (a b : Nat) :
    specUintWrappingMul w a b < uintMod w :=
  nat_mod_lt (a * b) (uintMod_pos w)

/-- `checked_div` returns `none` iff `b = 0`. -/
theorem specUintCheckedDiv_none_iff (a b : Nat) :
    specUintCheckedDiv a b = none ↔ b = 0 := by
  unfold specUintCheckedDiv
  cases h : Nat.beq b 0 with
  | true => exact ⟨fun _ => nat_eq_of_beq h, fun _ => rfl⟩
  | false =>
    constructor
    · intro heq; cases heq
    · intro hb
      rw [hb] at h
      nomatch h

/-- `checked_rem` returns `none` iff `b = 0`. -/
theorem specUintCheckedRem_none_iff (a b : Nat) :
    specUintCheckedRem a b = none ↔ b = 0 := by
  unfold specUintCheckedRem
  cases h : Nat.beq b 0 with
  | true => exact ⟨fun _ => nat_eq_of_beq h, fun _ => rfl⟩
  | false =>
    constructor
    · intro heq; cases heq
    · intro hb
      rw [hb] at h
      nomatch h

/-- When `b > 0`, `checked_rem` returns `some r` with `r < b`. -/
theorem specUintCheckedRem_lt {a b r : Nat} (hb : 0 < b)
    (h : specUintCheckedRem a b = some r) : r < b := by
  have hNe : Nat.beq b 0 = false := by
    cases hZ : Nat.beq b 0 with
    | false => rfl
    | true =>
      rw [nat_eq_of_beq hZ] at hb
      exact False.elim (Nat.lt_irrefl 0 hb)
  unfold specUintCheckedRem at h
  rw [hNe] at h
  injection h with hr
  rw [← hr]
  exact nat_mod_lt a hb

/-- Euclidean identity linking `checked_div` and `checked_rem`. -/
theorem specUintCheckedDiv_mul_add_rem {a b q r : Nat}
    (hq : specUintCheckedDiv a b = some q)
    (hr : specUintCheckedRem a b = some r) :
    b * q + r = a := by
  unfold specUintCheckedDiv at hq
  unfold specUintCheckedRem at hr
  cases hZ : Nat.beq b 0 with
  | true => rw [hZ] at hq; nomatch hq
  | false =>
    rw [hZ] at hq hr
    injection hq with hQEq
    injection hr with hREq
    rw [← hQEq, ← hREq]
    exact nat_div_add_mod a b

/-! ## 2. Zero-`CoreCallOp` Profile v2 MIR Models -/

@[expose] noncomputable def umdZeroConst (w : IntWidth) : Operand :=
  .constant ⟨.int w false, .scalar (BitVec.ofNat 128 0)⟩

@[expose] noncomputable def umdMaxConst (w : IntWidth) : Operand :=
  .constant
    ⟨.int w false, .scalar (truncateBits w (BitVec.ofNat 128 (uintMax w)))⟩

/-- Pure-MIR `Body` for `uN::checked_mul(self, rhs) -> Option<uN>`.
Locals: `_0 : Option<uN>`, `_1 : uN`, `_2 : uN`, `_3 : (uN, bool)`. -/
@[expose] noncomputable def uintCheckedMulBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::unsigned_mul_div::checked_mul"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w false), .int w false, .int w false,
      .tuple [.int w false, .bool]]
    basicBlocks := [
      -- bb0: _3 = MulWithOverflow(_1, _2); switchInt(_3.1) -> [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .mulWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, [.field 1 .bool]⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      -- bb1: _0 = Some(_3.0); return
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 1 (.int w false)
              (some (.copy ⟨3, [.field 0 (.int w false)]⟩)))
          ]
          terminator := .return_ }
      -- bb2: _0 = None; return
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 0 (.int w false) none)
          ]
          terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::saturating_mul(self, rhs) -> uN`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : uN`, `_3 : (uN, bool)`. -/
@[expose] noncomputable def uintSaturatingMulBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::unsigned_mul_div::saturating_mul"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false,
      .tuple [.int w false, .bool]]
    basicBlocks := [
      -- bb0: _3 = MulWithOverflow(_1, _2); switchInt(_3.1) -> [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .mulWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, [.field 1 .bool]⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      -- bb1: _0 = _3.0; return
      , { statements := [
            .assign ⟨0, []⟩ (.use (.copy ⟨3, [.field 0 (.int w false)]⟩))
          ]
          terminator := .return_ }
      -- bb2: _0 = uN::MAX; return
      , { statements := [
            .assign ⟨0, []⟩ (.use (umdMaxConst w))
          ]
          terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::wrapping_mul(self, rhs) -> uN`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : uN`. -/
@[expose] noncomputable def uintWrappingMulBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::unsigned_mul_div::wrapping_mul"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp .mul (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Shared zero-`CoreCallOp` MIR constructor for `uN::checked_div` and
`uN::checked_rem`.
Locals: `_0 : Option<uN>`, `_1 : uN`, `_2 : uN`, `_3 : bool`, `_4 : uN`. -/
@[expose] noncomputable def uintCheckedDivRemBody (id : String) (op : BinOp)
    (w : IntWidth) : Body :=
  { identity := id
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w false), .int w false, .int w false,
      .bool, .int w false]
    basicBlocks := [
      -- bb0: _3 = (_2 == 0); switchInt(_3) -> [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .eq (.copy ⟨2, []⟩) (umdZeroConst w))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(0, 1)], otherwise := 2 } }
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

@[expose] noncomputable def uintCheckedDivBody (w : IntWidth) : Body :=
  uintCheckedDivRemBody "anneal::stdlib_model::unsigned_mul_div::checked_div"
    .div w

@[expose] noncomputable def uintCheckedRemBody (w : IntWidth) : Body :=
  uintCheckedDivRemBody "anneal::stdlib_model::unsigned_mul_div::checked_rem"
    .rem w

/-! ## 3. Width-Parametric Evaluation Bridges Across All Six `IntWidth`s -/

private theorem umd_bv_ofNat_truncateBits_mod {w : IntWidth} (n : Nat) :
    truncateBits w (BitVec.ofNat 128 (Nat.mod n (uintMod w))) =
      BitVec.ofNat 128 (Nat.mod n (uintMod w)) :=
  stdlib_truncateBits_ofNat_of_lt (nat_mod_lt n (uintMod_pos w))

private theorem umd_same_uint_guard_false (w : IntWidth) :
    (!(IntWidth.beq w w && (false == false))) = false := by
  rw [stdlib_intWidth_beq_refl w]
  rfl

private theorem umd_bv_toNat_eq_uintVal {w : IntWidth} {sv : ScalarVal}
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

private theorem umd_evalBinOp_mulWithOverflow {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true)
    (hbW : b.width = w) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp .mulWithOverflow (.scalar a) (.scalar b) =
      .ok (.tuple [.scalar (mkUint w (uintVal a * uintVal b)),
        .bool (!Nat.blt (uintVal a * uintVal b) (uintMod w))]) := by
  let ⟨haN, haLt⟩ := umd_bv_toNat_eq_uintVal haW haWf
  let ⟨hbN, hbLt⟩ := umd_bv_toNat_eq_uintVal hbW hbWf
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haN haLt hbW hbS hbN hbLt
      subst wa; subst wb; subst sa; subst sb
      rw [evalBinOp_mulWithOverflow_unsigned_eq w haLt hbLt, haN, hbN]
      have hBool :
          decide (uintMod w ≤ uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩) =
            (!Nat.blt (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)
              (uintMod w)) := by
        cases hLt :
            Nat.blt (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)
              (uintMod w) with
        | true =>
          exact decide_eq_false (Nat.not_le_of_gt ((nat_blt_iff _ _).mp hLt))
        | false =>
          exact decide_eq_true ((nat_blt_false_iff _ _).mp hLt)
      have hMk :
          BitVec.ofNat 128
              (Nat.mod (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)
                (uintMod w)) =
            truncateBits w
              (BitVec.ofNat 128
                (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)) := by
        apply bitVec_eq_of_toNat_eq
        rw [truncateBits_ofNat_toNat]
        have hLt128 :
            Nat.mod (uintVal ⟨w, false, ba⟩ * uintVal ⟨w, false, bb⟩)
              (uintMod w) < Nat.pow 2 128 :=
          Nat.lt_of_lt_of_le (nat_mod_lt _ (uintMod_pos w))
            (uintMod_le_pow128 w)
        exact nat_mod_eq_of_lt hLt128
      rw [hBool]
      dsimp only [mkUint]
      rw [hMk]

private theorem umd_evalBinOp_mul {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true)
    (hbW : b.width = w) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp .mul (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (uintVal a * uintVal b))) := by
  let ⟨haN, haLt⟩ := umd_bv_toNat_eq_uintVal haW haWf
  let ⟨hbN, hbLt⟩ := umd_bv_toNat_eq_uintVal hbW hbWf
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haN haLt hbW hbS hbN hbLt
      subst wa; subst wb; subst sa; subst sb
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.mul.isShift) rfl,
          ite_bool_false (umd_same_uint_guard_false w),
          decodeScalar_unsigned_of_lt haLt, decodeScalar_unsigned_of_lt hbLt]
      dsimp only [evalArithOp]
      rw [ite_bool_false (b := (false && _)) rfl,
          ite_bool_false (b := (false && false && _)) rfl]
      have hMulInt : Int.ofNat ba.toNat * Int.ofNat bb.toNat =
          Int.ofNat (ba.toNat * bb.toNat) := rfl
      rw [hMulInt, truncateScalar_unsigned_eq]
      unfold BinOp.isUnchecked BinOp.isOverflowing
      dsimp only
      rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc)]
      have hProd :
          truncateBits w (bvOfInt 128 (Int.ofNat (ba.toNat * bb.toNat))) =
            truncateBits w (BitVec.ofNat 128 (ba.toNat * bb.toNat)) := by
        apply congrArg (truncateBits w)
        apply bitVec_eq_of_toNat_eq
        dsimp only [bvOfInt]
        change Nat.mod _ (Nat.pow 2 128) = Nat.mod _ (Nat.pow 2 128)
        have hEmod :
            (intEmod (Int.ofNat (ba.toNat * bb.toNat))
              (Int.ofNat (Nat.pow 2 128))).toNat =
              Nat.mod (ba.toNat * bb.toNat) (Nat.pow 2 128) :=
          rfl
        rw [hEmod]
        exact nat_mod_mod (ba.toNat * bb.toNat) (Nat.pow 2 128)
      rw [hProd, haN, hbN]
      rfl

private theorem umd_evalBinOp_eq_zero {w : IntWidth} {b : ScalarVal}
    (hbW : b.width = w) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp .eq (.scalar b) (.scalar ⟨w, false, BitVec.ofNat 128 0⟩) =
      .ok (.bool (Nat.beq (uintVal b) 0)) := by
  let ⟨hbN, hbLt⟩ := umd_bv_toNat_eq_uintVal hbW hbWf
  have h0Lt : (BitVec.ofNat 128 0).toNat < uintMod w := by
    change 0 < uintMod w
    exact uintMod_pos w
  cases b with
  | mk wb sb bb =>
    dsimp only at hbW hbS hbN hbLt
    subst wb; subst sb
    dsimp only [evalBinOp]
    rw [ite_bool_false (b := BinOp.eq.isShift) rfl,
        ite_bool_false (umd_same_uint_guard_false w),
        decodeScalar_unsigned_of_lt hbLt, decodeScalar_unsigned_of_lt h0Lt]
    have h0ToNat : (BitVec.ofNat 128 0).toNat = 0 := by decide
    rw [h0ToNat, hbN]
    cases hZ : Nat.beq (uintVal ⟨w, false, bb⟩) 0 with
    | true =>
      rw [nat_eq_of_beq hZ]
      rfl
    | false =>
      have hNe : uintVal ⟨w, false, bb⟩ ≠ 0 := fun hc => by
        rw [hc] at hZ; nomatch hZ
      have hIntNe : Int.ofNat (uintVal ⟨w, false, bb⟩) ≠ (0 : Int) :=
        fun hc => hNe (Int.ofNat.inj hc)
      exact congrArg (fun b => Except.ok (Val.bool b)) (decide_eq_false hIntNe)

private def umdDivRemNat (op : BinOp) (x y : Nat) : Nat :=
  match op with
  | .rem => Nat.mod x y
  | _ => Nat.div x y

private theorem umd_evalBinOp_divRem_nonzero {w : IntWidth} {op : BinOp}
    (hOp : op = .div ∨ op = .rem) {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true)
    (hbW : b.width = w) (hbS : b.signed = false) (hbWf : b.wf = true)
    (hNe0 : Nat.beq (uintVal b) 0 = false) :
    evalBinOp op (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (umdDivRemNat op (uintVal a) (uintVal b)))) := by
  let ⟨haN, haLt⟩ := umd_bv_toNat_eq_uintVal haW haWf
  let ⟨hbN, hbLt⟩ := umd_bv_toNat_eq_uintVal hbW hbWf
  have hBNe : uintVal b ≠ 0 := fun hc => by rw [hc] at hNe0; nomatch hNe0
  have hBPos : 0 < uintVal b := Nat.pos_of_ne_zero hBNe
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haN haLt hbW hbS hbN hbLt hBPos
      subst wa; subst wb; subst sa; subst sb
      have hResLt : ∀ q : Nat, q < uintMod w →
          truncateBits w (bvOfInt 128 (Int.ofNat q)) =
            truncateBits w (BitVec.ofNat 128 q) ∧
          (decide (Int.ofNat q < 0) ||
            decide (Int.ofNat q ≥ HPow.hPow (2 : Int) 128) ||
            (truncateBits w (bvOfInt 128 (Int.ofNat q)) !=
              bvOfInt 128 (Int.ofNat q))) = false := by
        intro q hq
        have hq128 : q < Nat.pow 2 128 :=
          Nat.lt_of_lt_of_le hq (uintMod_le_pow128 w)
        have hEmod :
            (intEmod (Int.ofNat q) (Int.ofNat (Nat.pow 2 128))).toNat = q := by
          change Nat.mod q (Nat.pow 2 128) = q
          exact nat_mod_eq_of_lt hq128
        have hBv : bvOfInt 128 (Int.ofNat q) = BitVec.ofNat 128 q := by
          apply bitVec_eq_of_toNat_eq
          dsimp only [bvOfInt]
          rw [hEmod]
        have hTr : truncateBits w (BitVec.ofNat 128 q) = BitVec.ofNat 128 q :=
          stdlib_truncateBits_ofNat_of_lt hq
        rw [hBv, hTr]
        refine ⟨rfl, ?_⟩
        have hNotGe : ¬ (Int.ofNat q ≥ HPow.hPow (2 : Int) 128) := by
          intro hGe
          have hLe : Nat.pow 2 128 ≤ q := (int_ofNat_le_iff _ _).mp hGe
          exact Nat.not_lt_of_ge hLe hq128
        rw [decide_eq_false (fun hc => by cases hc), decide_eq_false hNotGe]
        rw [bne_self_eq_false]
        rfl
      cases hOp with
      | inl hEq =>
        subst hEq
        have hDivLt : Nat.div ba.toNat bb.toNat < uintMod w :=
          Nat.lt_of_le_of_lt (Nat.div_le_self ba.toNat bb.toNat) haLt
        let ⟨hTr, _⟩ := hResLt _ hDivLt
        dsimp only [evalBinOp]
        rw [ite_bool_false (b := BinOp.div.isShift) rfl,
            ite_bool_false (umd_same_uint_guard_false w),
            decodeScalar_unsigned_of_lt haLt,
            decodeScalar_unsigned_of_lt hbLt]
        dsimp only [evalArithOp]
        have hRZero : (true && (Int.ofNat bb.toNat == 0)) = false := by
          rw [hbN]
          cases hD : (Int.ofNat (uintVal ⟨w, false, bb⟩) == 0) with
          | false => rfl
          | true =>
            have hc : uintVal ⟨w, false, bb⟩ = 0 :=
              Int.ofNat.inj (beq_iff_eq.mp hD)
            rw [hc] at hBPos
            exact False.elim (Nat.lt_irrefl 0 hBPos)
        rw [ite_bool_false hRZero,
            ite_bool_false (b := (false && true && _)) rfl]
        have hTdiv : intTdiv (Int.ofNat ba.toNat) (Int.ofNat bb.toNat) =
            Int.ofNat (Nat.div ba.toNat bb.toNat) := rfl
        rw [hTdiv, truncateScalar_unsigned_eq]
        unfold BinOp.isUnchecked BinOp.isOverflowing
        dsimp only
        rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
            ite_false_of (fun hc => by cases hc), hTr, haN, hbN]
        rfl
      | inr hEq =>
        subst hEq
        have hModLt : Nat.mod ba.toNat bb.toNat < uintMod w :=
          Nat.lt_trans (nat_mod_lt ba.toNat (by rw [hbN]; exact hBPos)) hbLt
        let ⟨hTr, _⟩ := hResLt _ hModLt
        dsimp only [evalBinOp]
        rw [ite_bool_false (b := BinOp.rem.isShift) rfl,
            ite_bool_false (umd_same_uint_guard_false w),
            decodeScalar_unsigned_of_lt haLt,
            decodeScalar_unsigned_of_lt hbLt]
        dsimp only [evalArithOp]
        have hRZero : (true && (Int.ofNat bb.toNat == 0)) = false := by
          rw [hbN]
          cases hD : (Int.ofNat (uintVal ⟨w, false, bb⟩) == 0) with
          | false => rfl
          | true =>
            have hc : uintVal ⟨w, false, bb⟩ = 0 :=
              Int.ofNat.inj (beq_iff_eq.mp hD)
            rw [hc] at hBPos
            exact False.elim (Nat.lt_irrefl 0 hBPos)
        rw [ite_bool_false hRZero,
            ite_bool_false (b := (false && true && _)) rfl]
        have hTmod : intTmod (Int.ofNat ba.toNat) (Int.ofNat bb.toNat) =
            Int.ofNat (Nat.mod ba.toNat bb.toNat) := rfl
        rw [hTmod, truncateScalar_unsigned_eq]
        unfold BinOp.isUnchecked BinOp.isOverflowing
        dsimp only
        rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
            ite_false_of (fun hc => by cases hc), hTr, haN, hbN]
        rfl

private theorem umd_evalOperand_zero (w : IntWidth)
    (bodyLocals : List MirTy) (locals : List LocalSlot)
    (cm : CallerMemory) :
    evalPrimitiveOperandV2 bodyLocals locals (entryMemoryWithCaller cm)
      (umdZeroConst w) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 0⟩, locals,
        entryMemoryWithCaller cm) := by
  have hIdem : truncateBits w (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 :=
    stdlib_truncateBits_ofNat_of_lt (uintMod_pos w)
  have hBne : (truncateBits w (BitVec.ofNat 128 0) !=
      BitVec.ofNat 128 0) = false := by
    rw [hIdem, bne_self_eq_false]
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit umdZeroConst
  dsimp only
  rw [hBne, ite_bool_false rfl, hIdem]
  dsimp only
  have hNotPrim : (!isPrimitiveReadableTy (.int w false)) = false := by
    cases w <;> rfl
  rw [ite_bool_false hNotPrim]

/-! ## 4. Profile v2 Execution Theorems (`anneal::stdlib_model::*`) -/

/-- Canonical `Option<uN>` value mapper for `UnsignedMulDiv` contracts. -/
@[expose] noncomputable def umdOptUintVal (w : IntWidth) : Option Nat → Val
  | none => .optionVal none
  | some n => .optionVal (some (.scalar (mkUint w n)))

/-- `uN::checked_mul` executes cleanly across all 6 integer widths,
returning `umdOptUintVal w (specUintCheckedMul w (uintVal a) (uintVal b))`.
-/
theorem uintCheckedMul_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintCheckedMulBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (umdOptUintVal w (specUintCheckedMul w (uintVal a) (uintVal b))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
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
  let prodSv := mkUint w (uintVal a * uintVal b)
  have hProdChk : checkValV2 (.scalar prodSv) (.int w false) = true :=
    checkValV2_mkUint w (uintVal a * uintVal b)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.tuple [.scalar prodSv,
       .bool (!Nat.blt (uintVal a * uintVal b) (uintMod w))]))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (umd_evalBinOp_mulWithOverflow haW haS haWf hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_tuple2 hProdChk rfl)
        rfl rfl)
      rfl
  have hOptRefl : MirTy.beq (.option (.int w false))
      (.option (.int w false)) = true := by cases w <;> rfl
  unfold specUintCheckedMul
  cases hLt : Nat.blt (uintVal a * uintVal b) (uintMod w) with
  | true =>
    dsimp only [umdOptUintVal]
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
    dsimp only [umdOptUintVal]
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
        rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `uN::saturating_mul` executes cleanly across all 6 integer widths,
returning `mkUint w (specUintSaturatingMul w (uintVal a) (uintVal b))`. -/
theorem uintSaturatingMul_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintSaturatingMulBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintSaturatingMul w (uintVal a)
        (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hInit : initStateV2 (stdlibProg (uintSaturatingMulBody w))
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
  let prodSv := mkUint w (uintVal a * uintVal b)
  have hProdChk : checkValV2 (.scalar prodSv) (.int w false) = true :=
    checkValV2_mkUint w (uintVal a * uintVal b)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.tuple [.scalar prodSv,
       .bool (!Nat.blt (uintVal a * uintVal b) (uintMod w))]))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (umd_evalBinOp_mulWithOverflow haW haS haWf hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm (checkValV2_tuple2 hProdChk rfl)
        rfl rfl)
      rfl
  unfold specUintSaturatingMul
  cases hLt : Nat.blt (uintVal a * uintVal b) (uintMod w) with
  | true =>
    dsimp only
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar prodSv, .bool false]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar prodSv)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar prodSv, .bool false]))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar prodSv, .bool false]))])
        (v := .scalar prodSv)
        rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (stdlib_evalOperandToSlotV2_copy_field rfl rfl
            (stdlib_projectValFieldV2_tuple2_fst (mirTy_int_beq_refl w false)))
          (mirTy_int_beq_refl w false))
        (stdlib_writePlaceDestV2_local_imm hProdChk rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar prodSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    dsimp only
    let maxSv := mkUint w (uintMax w)
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar prodSv, .bool true]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar maxSv)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar prodSv, .bool true]))])
    · have hMaxIdem : truncateBits w
          (truncateBits w (BitVec.ofNat 128 (uintMax w))) =
          truncateBits w (BitVec.ofNat 128 (uintMax w)) :=
        truncateBits_idem w _
      have hMaxBne : (truncateBits w
          (truncateBits w (BitVec.ofNat 128 (uintMax w))) !=
          truncateBits w (BitVec.ofNat 128 (uintMax w))) = false := by
        rw [hMaxIdem, bne_self_eq_false]
      have hMaxChk : checkValV2 (.scalar maxSv) (.int w false) = true :=
        checkValV2_mkUint w (uintMax w)
      have hMaxOp : evalOperandToSlotV2 (uintSaturatingMulBody w).locals
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b)),
           .immediate (some (.tuple [.scalar prodSv, .bool true]))]
          (entryMemoryWithCaller cm) (umdMaxConst w) =
          .ok (.int w false, some (.scalar maxSv),
            [.immediate none, .immediate (some (.scalar a)),
             .immediate (some (.scalar b)),
             .immediate (some (.tuple [.scalar prodSv, .bool true]))],
            entryMemoryWithCaller cm) := by
        unfold evalOperandToSlotV2 evalConstLit umdMaxConst maxSv mkUint
        dsimp only
        rw [hMaxBne, ite_bool_false rfl, hMaxIdem]
      exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar prodSv, .bool true]))])
        (v := .scalar maxSv)
        rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok hMaxOp (mirTy_int_beq_refl w false))
        (stdlib_writePlaceDestV2_local_imm hMaxChk rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar maxSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `uN::wrapping_mul` executes cleanly across all 6 integer widths,
returning `mkUint w (specUintWrappingMul w (uintVal a) (uintVal b))`. -/
theorem uintWrappingMul_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintWrappingMulBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintWrappingMul w (uintVal a)
        (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int w false] = true := by
    change (checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int w false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (uintWrappingMulBody w))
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
  let prodSv := mkUint w (uintVal a * uintVal b)
  have hWrapEq : mkUint w (specUintWrappingMul w (uintVal a) (uintVal b)) =
      prodSv := by
    unfold specUintWrappingMul prodSv mkUint
    have hM := umd_bv_ofNat_truncateBits_mod (w := w) (uintVal a * uintVal b)
    rw [hM]
    apply congrArg (fun bv => ScalarVal.mk w false bv)
    have hD : truncateBits w (BitVec.ofNat 128 (uintVal a * uintVal b)) =
        BitVec.ofNat 128 (Nat.mod (uintVal a * uintVal b) (uintMod w)) := by
      apply bitVec_eq_of_toNat_eq
      rw [truncateBits_ofNat_toNat]
      have hLt128 :
          Nat.mod (uintVal a * uintVal b) (uintMod w) < Nat.pow 2 128 :=
        Nat.lt_of_lt_of_le (nat_mod_lt _ (uintMod_pos w)) (uintMod_le_pow128 w)
      exact (nat_mod_eq_of_lt hLt128).symm
    exact hD.symm
  rw [hWrapEq]
  have hProdChk : checkValV2 (.scalar prodSv) (.int w false) = true :=
    checkValV2_mkUint w (uintVal a * uintVal b)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.scalar prodSv)),
     .immediate (some (.scalar a)), .immediate (some (.scalar b))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (umd_evalBinOp_mul haW haS haWf hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm hProdChk rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.scalar prodSv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

private theorem umd_evalOperandToSlotV2_copy_local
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

private theorem umd_checkedDivRem_exec (id : String) {op : BinOp}
    (hOp : op = .div ∨ op = .rem) (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintCheckedDivRemBody id op w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (umdOptUintVal w
        (if Nat.beq (uintVal b) 0 then none
         else some (umdDivRemNat op (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hNotOff : op ≠ .offset := by
    cases hOp with
    | inl h => rw [h]; exact (fun hc => by cases hc)
    | inr h => rw [h]; exact (fun hc => by cases hc)
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int w false] = true := by
    change (checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int w false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (uintCheckedDivRemBody id op w))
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
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.bool (Nat.beq (uintVal b) 0))), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (umd_evalOperand_zero w _ _ cm)
        (umd_evalBinOp_eq_zero hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  have hOptRefl : MirTy.beq (.option (.int w false))
      (.option (.int w false)) = true := by cases w <;> rfl
  cases hZ : Nat.beq (uintVal b) 0 with
  | true =>
    dsimp only [umdOptUintVal]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.bool true)), .immediate none])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.bool true)), .immediate none])
        (v := .optionVal none) rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok hOptRefl)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    rw [ite_false_of (fun hc => by cases hc)]
    dsimp only [umdOptUintVal]
    let resNat := umdDivRemNat op (uintVal a) (uintVal b)
    let resSv := mkUint w resNat
    have hResChk : checkValV2 (.scalar resSv) (.int w false) = true :=
      checkValV2_mkUint w resNat
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.bool false)), .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.bool false)), .immediate (some (.scalar resSv))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok hNotOff
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (umd_evalBinOp_divRem_nonzero hOp haW haS haWf hbW hbS hbWf hZ))
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate (some (.optionVal (some (.scalar resSv)))),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.bool false)), .immediate (some (.scalar resSv))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.bool false)),
                .immediate (some (.scalar resSv))])
        (v := .optionVal (some (.scalar resSv)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_some_ok hOptRefl
          (umd_evalOperandToSlotV2_copy_local rfl rfl (by cases w <;> rfl))
          (mirTy_int_beq_refl w false) hResChk)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hResChk)
          rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done
        (out := .returned ⟨.optionVal (some (.scalar resSv)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `uN::checked_div` executes cleanly across all 6 integer widths,
returning `None` on `b == 0` without division-by-zero UB. -/
theorem uintCheckedDiv_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintCheckedDivBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (umdOptUintVal w (specUintCheckedDiv (uintVal a) (uintVal b))) := by
  exact umd_checkedDivRem_exec
    "anneal::stdlib_model::unsigned_mul_div::checked_div"
    (Or.inl rfl) w cm a b hCM hA hB

/-- `uN::checked_rem` executes cleanly across all 6 integer widths,
returning `None` on `b == 0` without remainder-by-zero UB. -/
theorem uintCheckedRem_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintCheckedRemBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (umdOptUintVal w (specUintCheckedRem (uintVal a) (uintVal b))) := by
  exact umd_checkedDivRem_exec
    "anneal::stdlib_model::unsigned_mul_div::checked_rem"
    (Or.inr rfl) w cm a b hCM hA hB

/-! ## 5. Concrete Non-Vacuity & Boundary Canaries (`u8`, `u64`) -/

private theorem umd_u8_val (n : Nat) (h : n < 256) :
    uintVal (mkUint .i8 n) = n := by
  rw [uintVal_mkUint]
  exact nat_mod_eq_of_lt h

private theorem umd_u64_val (n : Nat) (h : n < 1000) :
    uintVal (mkUint .i64 n) = n := by
  rw [uintVal_mkUint]
  exact nat_mod_eq_of_lt (Nat.lt_trans h (by decide))

theorem umd_u8_u64_canaries (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (uintCheckedMulBody .i8)
      { args := [.scalar (mkUint .i8 20), .scalar (mkUint .i8 20)],
        callerMem := cm }
      (.optionVal none) ∧
    PureStdlibResultV2 (uintSaturatingMulBody .i8)
      { args := [.scalar (mkUint .i8 20), .scalar (mkUint .i8 20)],
        callerMem := cm }
      (.scalar (mkUint .i8 255)) ∧
    PureStdlibResultV2 (uintWrappingMulBody .i8)
      { args := [.scalar (mkUint .i8 20), .scalar (mkUint .i8 20)],
        callerMem := cm }
      (.scalar (mkUint .i8 144)) ∧
    PureStdlibResultV2 (uintCheckedDivBody .i64)
      { args := [.scalar (mkUint .i64 100), .scalar (mkUint .i64 0)],
        callerMem := cm }
      (.optionVal none) ∧
    PureStdlibResultV2 (uintCheckedDivBody .i64)
      { args := [.scalar (mkUint .i64 100), .scalar (mkUint .i64 7)],
        callerMem := cm }
      (.optionVal (some (.scalar (mkUint .i64 14)))) ∧
    PureStdlibResultV2 (uintCheckedRemBody .i64)
      { args := [.scalar (mkUint .i64 100), .scalar (mkUint .i64 7)],
        callerMem := cm }
      (.optionVal (some (.scalar (mkUint .i64 2)))) := by
  have hc1 := uintCheckedMul_exec .i8 cm (mkUint .i8 20) (mkUint .i8 20)
    hCM (checkValV2_mkUint .i8 20) (checkValV2_mkUint .i8 20)
  have hs1 := uintSaturatingMul_exec .i8 cm (mkUint .i8 20) (mkUint .i8 20)
    hCM (checkValV2_mkUint .i8 20) (checkValV2_mkUint .i8 20)
  have hw1 := uintWrappingMul_exec .i8 cm (mkUint .i8 20) (mkUint .i8 20)
    hCM (checkValV2_mkUint .i8 20) (checkValV2_mkUint .i8 20)
  have hd0 := uintCheckedDiv_exec .i64 cm (mkUint .i64 100) (mkUint .i64 0)
    hCM (checkValV2_mkUint .i64 100) (checkValV2_mkUint .i64 0)
  have hd7 := uintCheckedDiv_exec .i64 cm (mkUint .i64 100) (mkUint .i64 7)
    hCM (checkValV2_mkUint .i64 100) (checkValV2_mkUint .i64 7)
  have hr7 := uintCheckedRem_exec .i64 cm (mkUint .i64 100) (mkUint .i64 7)
    hCM (checkValV2_mkUint .i64 100) (checkValV2_mkUint .i64 7)
  rw [umd_u8_val 20 (by decide)] at hc1 hs1 hw1
  rw [umd_u64_val 100 (by decide), umd_u64_val 0 (by decide)] at hd0
  rw [umd_u64_val 100 (by decide), umd_u64_val 7 (by decide)] at hd7 hr7
  have hC : umdOptUintVal .i8 (specUintCheckedMul .i8 20 20) =
      .optionVal none := by
    unfold specUintCheckedMul umdOptUintVal
    have hF : Nat.blt (20 * 20) (uintMod .i8) = false := by decide
    rw [hF]
    rfl
  have hS : mkUint .i8 (specUintSaturatingMul .i8 20 20) = mkUint .i8 255 := by
    unfold specUintSaturatingMul uintMax
    have hF : Nat.blt (20 * 20) (uintMod .i8) = false := by decide
    rw [hF]
    rfl
  have hW : mkUint .i8 (specUintWrappingMul .i8 20 20) = mkUint .i8 144 := by
    unfold specUintWrappingMul
    have hM : Nat.mod (20 * 20) (uintMod .i8) = 144 := by decide
    rw [hM]
  have hD0 : umdOptUintVal .i64 (specUintCheckedDiv 100 0) =
      .optionVal none := rfl
  have hD7 : umdOptUintVal .i64 (specUintCheckedDiv 100 7) =
      .optionVal (some (.scalar (mkUint .i64 14))) := rfl
  have hR7 : umdOptUintVal .i64 (specUintCheckedRem 100 7) =
      .optionVal (some (.scalar (mkUint .i64 2))) := rfl
  rw [hC] at hc1
  rw [hS] at hs1
  rw [hW] at hw1
  rw [hD0] at hd0
  rw [hD7] at hd7
  rw [hR7] at hr7
  exact ⟨hc1, hs1, hw1, hd0, hd7, hr7⟩

end Anneal.Stdlib.UnsignedMulDiv

end
