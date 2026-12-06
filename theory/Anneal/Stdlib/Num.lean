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

public section

namespace Anneal.Stdlib.Num

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::num` Unsigned Arithmetic Models (`Anneal.Stdlib.Num`)

Hand-written Profile v2 MIR models and kernel-checked operational contracts for
`u32`, `u64`, and `usize` (`w ∈ {.i32, .i64, .isize}`):
- `checked_add`
- `checked_sub`
- `saturating_add`
- `saturating_sub`
- `wrapping_add`
- `wrapping_sub`, `to_ne_bytes` / `from_ne_bytes` (`u16`, `u32`, `u64`,
  `usize`), and `leading_zeros` (re-exported from `Anneal.Stdlib.NumBytes`)

Every body lowers to primitive MIR operations (`BinOp.addWithOverflow`,
`BinOp.subWithOverflow`, `BinOp.add`, `BinOp.sub`, `BinOp.shr`, `BinOp.shl`,
`BinOp.bitAnd`, `CastKind.intToInt`, `SwitchInt`, `Rvalue.aggregateOption`,
`Rvalue.aggregateArray`) with zero trusted `CoreCallOp` axioms, and includes
equivalence theorems against existing `CoreContracts` where applicable
(`checked_add`, `checked_sub`, `saturating_add`, `intToNeBytes`,
`intFromNeBytes`, `numLeadingZeros`).

Gap: these bodies use non-core `anneal::stdlib_model::num::*` identities rather
than captured sysroot `core` MIR; bridging them to captured `core` bodies is
not yet implemented.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `uN::checked_add(a, b)` over `Nat`. -/
@[expose] noncomputable def specUintCheckedAdd (w : IntWidth) (a b : Nat) :
    Option Nat :=
  if Nat.blt (a + b) (uintMod w) then some (a + b) else none

/-- Pure specification of `uN::checked_sub(a, b)` over `Nat`. -/
@[expose] def specUintCheckedSub (a b : Nat) : Option Nat :=
  if Nat.ble b a then some (a - b) else none

/-- Pure specification of `uN::saturating_add(a, b)` over `Nat`. -/
@[expose] noncomputable def specUintSaturatingAdd (w : IntWidth)
    (a b : Nat) : Nat :=
  if Nat.blt (a + b) (uintMod w) then a + b else uintMax w

/-- Pure specification of `uN::saturating_sub(a, b)` over `Nat`. -/
@[expose] def specUintSaturatingSub (a b : Nat) : Nat :=
  a - b

/-- Pure specification of `uN::wrapping_add(a, b)` over `Nat`. -/
@[expose] noncomputable def specUintWrappingAdd (w : IntWidth)
    (a b : Nat) : Nat :=
  Nat.mod (a + b) (uintMod w)

/-- `checked_add` returns `some (a + b)` iff `a + b < uintMod w`. -/
theorem specUintCheckedAdd_some_iff (w : IntWidth) (a b : Nat) :
    specUintCheckedAdd w a b = some (a + b) ↔ a + b < uintMod w := by
  unfold specUintCheckedAdd
  cases h : Nat.blt (a + b) (uintMod w) with
  | true =>
    exact ⟨fun _ => (nat_blt_iff _ _).mp h, fun _ => rfl⟩
  | false =>
    constructor
    · intro heq; cases heq
    · intro hlt
      have ht := (nat_blt_iff _ _).mpr hlt
      rw [h] at ht; cases ht

/-- `checked_sub` returns `some (a - b)` iff `b ≤ a`. -/
theorem specUintCheckedSub_some_iff (a b : Nat) :
    specUintCheckedSub a b = some (a - b) ↔ b ≤ a := by
  unfold specUintCheckedSub
  cases h : Nat.ble b a with
  | true => exact ⟨fun _ => (nat_ble_iff _ _).mp h, fun _ => rfl⟩
  | false =>
    constructor
    · intro heq; cases heq
    · intro hle
      have ht := (nat_ble_iff _ _).mpr hle
      rw [h] at ht; cases ht

/-- `saturating_add` is always bounded above by `uintMax w`. -/
theorem specUintSaturatingAdd_le_max (w : IntWidth) (a b : Nat) :
    specUintSaturatingAdd w a b ≤ uintMax w := by
  unfold specUintSaturatingAdd uintMax
  cases h : Nat.blt (a + b) (uintMod w) with
  | true =>
    exact Nat.le_sub_one_of_lt ((nat_blt_iff _ _).mp h)
  | false =>
    exact Nat.le_refl _

/-- `saturating_add` is strictly commutative. -/
theorem specUintSaturatingAdd_comm (w : IntWidth) (a b : Nat) :
    specUintSaturatingAdd w a b = specUintSaturatingAdd w b a := by
  unfold specUintSaturatingAdd
  rw [Nat.add_comm a b]

/-- `saturating_sub` equals `0` whenever `a ≤ b`. -/
theorem specUintSaturatingSub_eq_zero_of_le {a b : Nat} (h : a ≤ b) :
    specUintSaturatingSub a b = 0 :=
  Nat.sub_eq_zero_of_le h

/-- `saturating_sub` is bounded above by `a`. -/
theorem specUintSaturatingSub_le_left (a b : Nat) :
    specUintSaturatingSub a b ≤ a :=
  Nat.sub_le a b

/-- `wrapping_add` is commutative and strictly below `uintMod w`. -/
theorem specUintWrappingAdd_comm (w : IntWidth) (a b : Nat) :
    specUintWrappingAdd w a b = specUintWrappingAdd w b a := by
  unfold specUintWrappingAdd
  rw [Nat.add_comm a b]

theorem specUintWrappingAdd_lt_mod (w : IntWidth) (a b : Nat) :
    specUintWrappingAdd w a b < uintMod w :=
  nat_mod_lt (a + b) (uintMod_pos w)

/-- `wrapping_sub(wrapping_add(a, b), b) = a` whenever `a < uintMod w`. -/
theorem specUintWrappingSub_wrappingAdd_cancel (w : IntWidth) {a : Nat}
    (b : Nat) (ha : a < uintMod w) :
    specUintWrappingSub w (specUintWrappingAdd w a b) b = a := by
  unfold specUintWrappingSub specUintWrappingAdd
  have hModLt : Nat.mod (a + b) (uintMod w) < uintMod w :=
    nat_mod_lt _ (uintMod_pos w)
  have hBModLe : Nat.mod b (uintMod w) ≤ uintMod w :=
    Nat.le_of_lt (nat_mod_lt b (uintMod_pos w))
  rw [nat_mod_eq_of_lt hModLt, nat_mod_add_mod,
    Nat.add_assoc a b (uintMod w - Nat.mod b (uintMod w))]
  have hCancel : b + (uintMod w - Nat.mod b (uintMod w)) =
      uintMod w * (Nat.div b (uintMod w) + 1) := by
    have h1 := congrArg (fun k => k + (uintMod w - Nat.mod b (uintMod w)))
      (nat_div_add_mod b (uintMod w))
    rw [Nat.add_assoc, Nat.add_sub_of_le hBModLe, ← Nat.mul_succ] at h1
    exact h1.symm
  rw [hCancel, nat_add_mul_mod_self_left, nat_mod_eq_of_lt ha]

/-- `wrapping_add(wrapping_sub(a, b), b) = a` whenever `a < uintMod w`. -/
theorem specUintWrappingAdd_wrappingSub_cancel (w : IntWidth) {a : Nat}
    (b : Nat) (ha : a < uintMod w) :
    specUintWrappingAdd w (specUintWrappingSub w a b) b = a := by
  unfold specUintWrappingAdd specUintWrappingSub
  have hBModLe : Nat.mod b (uintMod w) ≤ uintMod w :=
    Nat.le_of_lt (nat_mod_lt b (uintMod_pos w))
  rw [nat_mod_eq_of_lt ha, nat_mod_add_mod,
    Nat.add_assoc a (uintMod w - Nat.mod b (uintMod w)) b,
    Nat.add_comm (uintMod w - Nat.mod b (uintMod w)) b]
  have hCancel : b + (uintMod w - Nat.mod b (uintMod w)) =
      uintMod w * (Nat.div b (uintMod w) + 1) := by
    have h1 := congrArg (fun k => k + (uintMod w - Nat.mod b (uintMod w)))
      (nat_div_add_mod b (uintMod w))
    rw [Nat.add_assoc, Nat.add_sub_of_le hBModLe, ← Nat.mul_succ] at h1
    exact h1.symm
  rw [hCancel, nat_add_mul_mod_self_left, nat_mod_eq_of_lt ha]

/-- Map `Option Nat` to `Val.optionVal` of `mkUint w`. -/
@[expose] noncomputable def optUintVal (w : IntWidth) : Option Nat → Val
  | none => .optionVal none
  | some n => .optionVal (some (.scalar (mkUint w n)))

/-! ## Pure-MIR Bodies (Zero `CoreCallOp`) -/

/-- Pure-MIR `Body` for `uN::checked_add(self, rhs) -> Option<uN>`.
Locals: `_0 : Option<uN>`, `_1 : uN`, `_2 : uN`, `_3 : (uN, bool)`. -/
@[expose] noncomputable def uintCheckedAddBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num::checked_add"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w false), .int w false, .int w false,
      .tuple [.int w false, .bool]]
    basicBlocks := [
      -- bb0: _3 = AddWithOverflow(_1, _2); switchInt(_3.1) [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .addWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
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

/-- Pure-MIR `Body` for `uN::checked_sub(self, rhs) -> Option<uN>`.
Locals: `_0 : Option<uN>`, `_1 : uN`, `_2 : uN`, `_3 : (uN, bool)`. -/
@[expose] noncomputable def uintCheckedSubBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num::checked_sub"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w false), .int w false, .int w false,
      .tuple [.int w false, .bool]]
    basicBlocks := [
      -- bb0: _3 = SubWithOverflow(_1, _2); switchInt(_3.1) [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .subWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, [.field 1 .bool]⟩)
          { branches := [(0, 1)], otherwise := 2 } },
      -- bb1 (no underflow): _0 = Some(_3.0); return
      { statements := [
          .assign ⟨0, []⟩
            (.aggregateOption 1 (.int w false)
              (some (.copy ⟨3, [.field 0 (.int w false)]⟩)))
        ]
        terminator := .return_ },
      -- bb2 (underflow): _0 = None; return
      { statements := [
          .assign ⟨0, []⟩ (.aggregateOption 0 (.int w false) none)
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::saturating_add(self, rhs) -> uN`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : uN`, `_3 : (uN, bool)`. -/
@[expose] noncomputable def uintSaturatingAddBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num::saturating_add"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false,
      .tuple [.int w false, .bool]]
    basicBlocks := [
      -- bb0: _3 = AddWithOverflow(_1, _2); switchInt(_3.1) [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .addWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, [.field 1 .bool]⟩)
          { branches := [(0, 1)], otherwise := 2 } },
      -- bb1 (no overflow): _0 = _3.0; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.copy ⟨3, [.field 0 (.int w false)]⟩))
        ]
        terminator := .return_ },
      -- bb2 (overflow): _0 = const uN::MAX; return
      { statements := [
          .assign ⟨0, []⟩
            (.use (.constant ⟨.int w false,
              .scalar (truncateBits w (BitVec.ofNat 128 (uintMax w)))⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::saturating_sub(self, rhs) -> uN`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : uN`, `_3 : (uN, bool)`. -/
@[expose] noncomputable def uintSaturatingSubBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num::saturating_sub"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false,
      .tuple [.int w false, .bool]]
    basicBlocks := [
      -- bb0: _3 = SubWithOverflow(_1, _2); switchInt(_3.1) [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .subWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, [.field 1 .bool]⟩)
          { branches := [(0, 1)], otherwise := 2 } },
      -- bb1 (no underflow): _0 = _3.0; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.copy ⟨3, [.field 0 (.int w false)]⟩))
        ]
        terminator := .return_ },
      -- bb2 (underflow): _0 = const 0uN; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.int w false, .scalar 0⟩))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` for `uN::wrapping_add(self, rhs) -> uN`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : uN`. -/
@[expose] noncomputable def uintWrappingAddBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::num::wrapping_add"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false]
    basicBlocks := [
      -- bb0: _0 = Add(_1, _2); return
      { statements := [
          .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .return_ }
    ] }

/-! ## Arithmetic Evaluation Bridges (`u32`, `u64`, `usize`) -/

private theorem intEmod_ofNat_pow128 (n : Nat) :
    (intEmod (Int.ofNat n) (Int.ofNat (Nat.pow 2 128))).toNat =
      Nat.mod n (Nat.pow 2 128) := rfl

private theorem bvOfInt_ofNat_eq (n : Nat) :
    bvOfInt 128 (Int.ofNat n) = BitVec.ofNat 128 n := by
  apply bitVec_eq_of_toNat_eq
  unfold bvOfInt
  rw [intEmod_ofNat_pow128]
  exact nat_mod_mod n (Nat.pow 2 128)

private theorem uintMod_add_lt_pow128 {w : IntWidth}
    (hw : isStdlibUintWidth w = true) {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w) :
    a + b < Nat.pow 2 128 := by
  have h1 : a + b < uintMod w + uintMod w := Nat.add_lt_add ha hb
  have h2 : uintMod w + uintMod w ≤ Nat.pow 2 128 := by
    cases w with
    | i32 => decide
    | i64 => decide
    | isize => decide
    | i8 | i16 | i128 => cases hw
  exact Nat.lt_of_lt_of_le h1 h2

private theorem truncateScalar_add_uint {w : IntWidth}
    (hw : isStdlibUintWidth w = true) {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w) :
    truncateScalar w false (Int.ofNat a + Int.ofNat b) =
      .ok (mkUint w (a + b), !Nat.blt (a + b) (uintMod w)) := by
  have hSum128 : a + b < Nat.pow 2 128 := uintMod_add_lt_pow128 hw ha hb
  unfold truncateScalar mkUint
  dsimp only
  rw [int_ofNat_add, bvOfInt_ofNat_eq]
  have hRawNat : (BitVec.ofNat 128 (a + b)).toNat = a + b :=
    nat_mod_eq_of_lt hSum128
  cases hLt : Nat.blt (a + b) (uintMod w) with
  | true =>
    have hLtP : a + b < uintMod w := (nat_blt_iff _ _).mp hLt
    have hEq : truncateBits w (BitVec.ofNat 128 (a + b)) =
        BitVec.ofNat 128 (a + b) := stdlib_truncateBits_ofNat_of_lt hLtP
    have hBne : (truncateBits w (BitVec.ofNat 128 (a + b)) !=
        BitVec.ofNat 128 (a + b)) = false := by
      rw [hEq]
      unfold bne
      rw [beq_self_eq_true]
      rfl
    rw [hBne]
    rfl
  | false =>
    have hGe : uintMod w ≤ a + b := (nat_blt_false_iff _ _).mp hLt
    have hNe : truncateBits w (BitVec.ofNat 128 (a + b)) ≠
        BitVec.ofNat 128 (a + b) := by
      intro hEq
      have hToNat : (truncateBits w (BitVec.ofNat 128 (a + b))).toNat =
          (BitVec.ofNat 128 (a + b)).toNat := congrArg BitVec.toNat hEq
      rw [truncateBits_ofNat_toNat, hRawNat] at hToNat
      have hModLt : Nat.mod (a + b) (uintMod w) < uintMod w :=
        nat_mod_lt _ (uintMod_pos w)
      rw [hToNat] at hModLt
      exact Nat.not_lt_of_ge hGe hModLt
    have hBeqF : (truncateBits w (BitVec.ofNat 128 (a + b)) ==
        BitVec.ofNat 128 (a + b)) = false := by
      cases hq : (truncateBits w (BitVec.ofNat 128 (a + b)) ==
          BitVec.ofNat 128 (a + b)) with
      | false => rfl
      | true => exact False.elim (hNe (eq_of_beq hq))
    have hBne : (truncateBits w (BitVec.ofNat 128 (a + b)) !=
        BitVec.ofNat 128 (a + b)) = true := by
      unfold bne; rw [hBeqF]; rfl
    rw [hBne]
    rfl

private theorem intHostOverflow_add_false {w : IntWidth}
    (hw : isStdlibUintWidth w = true) {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w) :
    intHostOverflow false (Int.ofNat a + Int.ofNat b) = false := by
  have h128 : a + b < Nat.pow 2 128 := uintMod_add_lt_pow128 hw ha hb
  unfold intHostOverflow
  rw [int_ofNat_add]
  have h1 : decide (Int.ofNat (a + b) < 0) = false :=
    decide_eq_false (fun h => int_not_lt_of_ge (int_ofNat_zero_le (a + b)) h)
  have h2 : decide (HPow.hPow (2 : Int) 128 ≤ Int.ofNat (a + b)) = false := by
    apply decide_eq_false
    intro hle
    have hPowEq : (HPow.hPow (2 : Int) 128 : Int) = Int.ofNat (Nat.pow 2 128) :=
      rfl
    rw [hPowEq] at hle
    exact Nat.not_lt_of_ge ((int_ofNat_le_iff _ _).mp hle) h128
  rw [h1, h2]
  rfl

private theorem evalBinOp_addWithOverflow_uint {w : IntWidth}
    (hw : isStdlibUintWidth w = true) {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hbW : b.width = w) (hbS : b.signed = false) :
    evalBinOp .addWithOverflow (.scalar a) (.scalar b) =
      .ok (.tuple [.scalar (mkUint w (uintVal a + uintVal b)),
                   .bool (!Nat.blt (uintVal a + uintVal b) (uintMod w))]) := by
  have haLt : uintVal a < uintMod w := by
    rw [← haW]; exact uintVal_lt_uintMod a
  have hbLt : uintVal b < uintMod w := by
    rw [← hbW]; exact uintVal_lt_uintMod b
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      have hDecA : decodeScalar ⟨w, false, ba⟩ =
          Int.ofNat (uintVal ⟨w, false, ba⟩) := rfl
      have hDecB : decodeScalar ⟨w, false, bb⟩ =
          Int.ofNat (uintVal ⟨w, false, bb⟩) := rfl
      have hTr := truncateScalar_add_uint hw haLt hbLt
      have hHost : (decide (Int.ofNat (uintVal ⟨w, false, ba⟩) +
          Int.ofNat (uintVal ⟨w, false, bb⟩) < 0) ||
          decide (HPow.hPow (2 : Int) 128 ≤ Int.ofNat (uintVal ⟨w, false, ba⟩) +
            Int.ofNat (uintVal ⟨w, false, bb⟩))) = false :=
        intHostOverflow_add_false hw haLt hbLt
      unfold evalBinOp evalArithOp BinOp.isShift BinOp.isUnchecked
        BinOp.isOverflowing
      dsimp only
      rw [stdlib_intWidth_beq_refl w, ite_false_of (fun hc => by cases hc),
        ite_false_of (fun hc => by cases hc),
        ite_false_of (fun hc => by cases hc),
        ite_false_of (fun hc => by cases hc),
        hDecA, hDecB, hTr]
      dsimp only
      rw [Bool.and_false, ite_false_of (fun hc => by cases hc),
        ite_true_of rfl, hHost]
      rfl

private theorem evalBinOp_add_uint {w : IntWidth}
    (hw : isStdlibUintWidth w = true) {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hbW : b.width = w) (hbS : b.signed = false) :
    evalBinOp .add (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (specUintWrappingAdd w (uintVal a) (uintVal b)))) := by
  have haLt : uintVal a < uintMod w := by
    rw [← haW]; exact uintVal_lt_uintMod a
  have hbLt : uintVal b < uintMod w := by
    rw [← hbW]; exact uintVal_lt_uintMod b
  have hModEq : mkUint w (specUintWrappingAdd w (uintVal a) (uintVal b)) =
      mkUint w (uintVal a + uintVal b) := by
    unfold mkUint specUintWrappingAdd
    apply congrArg (ScalarVal.mk w false)
    apply bitVec_eq_of_toNat_eq
    rw [truncateBits_ofNat_toNat, truncateBits_ofNat_toNat, nat_mod_mod]
  rw [hModEq]
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      unfold evalBinOp evalArithOp BinOp.isShift BinOp.isUnchecked
        BinOp.isOverflowing
      dsimp only
      have hDecA : decodeScalar ⟨w, false, ba⟩ =
          Int.ofNat (uintVal ⟨w, false, ba⟩) := rfl
      have hDecB : decodeScalar ⟨w, false, bb⟩ =
          Int.ofNat (uintVal ⟨w, false, bb⟩) := rfl
      have hTr := truncateScalar_add_uint hw haLt hbLt
      rw [stdlib_intWidth_beq_refl w, ite_false_of (fun hc => by cases hc),
        ite_false_of (fun hc => by cases hc),
        ite_false_of (fun hc => by cases hc),
        ite_false_of (fun hc => by cases hc),
        hDecA, hDecB, hTr]
      dsimp only
      rw [Bool.and_false, ite_false_of (fun hc => by cases hc),
        ite_false_of (fun hc => by cases hc)]

private theorem evalBinOp_subWithOverflow_uint {w : IntWidth}
    (_hw : isStdlibUintWidth w = true) {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hbW : b.width = w) (hbS : b.signed = false) :
    ∃ wrapSv : ScalarVal,
      evalBinOp .subWithOverflow (.scalar a) (.scalar b) =
        .ok (.tuple [.scalar wrapSv, .bool (!Nat.ble (uintVal b) (uintVal a))]) ∧
      checkVal (.scalar wrapSv) (.int w false) = true ∧
      (Nat.ble (uintVal b) (uintVal a) = true →
        wrapSv = mkUint w (uintVal a - uintVal b)) := by
  have haLt : uintVal a < uintMod w := by
    rw [← haW]; exact uintVal_lt_uintMod a
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst wa; subst wb; subst sa; subst sb
      have hDecA : decodeScalar ⟨w, false, ba⟩ =
          Int.ofNat (uintVal ⟨w, false, ba⟩) := rfl
      have hDecB : decodeScalar ⟨w, false, bb⟩ =
          Int.ofNat (uintVal ⟨w, false, bb⟩) := rfl
      cases hLe : Nat.ble (uintVal ⟨w, false, bb⟩)
          (uintVal ⟨w, false, ba⟩) with
      | true =>
        have hLeP : uintVal ⟨w, false, bb⟩ ≤ uintVal ⟨w, false, ba⟩ :=
          (nat_ble_iff _ _).mp hLe
        have hDiffLt : uintVal ⟨w, false, ba⟩ - uintVal ⟨w, false, bb⟩ <
            uintMod w :=
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) haLt
        have hDiff128 : uintVal ⟨w, false, ba⟩ - uintVal ⟨w, false, bb⟩ <
            Nat.pow 2 128 :=
          Nat.lt_of_lt_of_le hDiffLt (uintMod_le_pow128 w)
        have hSubInt : Int.ofNat (uintVal ⟨w, false, ba⟩) -
            Int.ofNat (uintVal ⟨w, false, bb⟩) =
            Int.ofNat (uintVal ⟨w, false, ba⟩ - uintVal ⟨w, false, bb⟩) :=
          int_ofNat_sub_of_le hLeP
        have hTr : truncateScalar w false
            (Int.ofNat (uintVal ⟨w, false, ba⟩) -
             Int.ofNat (uintVal ⟨w, false, bb⟩)) =
            .ok (mkUint w (uintVal ⟨w, false, ba⟩ - uintVal ⟨w, false, bb⟩),
                 false) := by
          rw [hSubInt]
          unfold truncateScalar mkUint
          dsimp only
          rw [bvOfInt_ofNat_eq, stdlib_truncateBits_ofNat_of_lt hDiffLt]
          have hBne : (BitVec.ofNat 128
              (uintVal ⟨w, false, ba⟩ - uintVal ⟨w, false, bb⟩) !=
              BitVec.ofNat 128
              (uintVal ⟨w, false, ba⟩ - uintVal ⟨w, false, bb⟩)) = false := by
            unfold bne; rw [beq_self_eq_true]; rfl
          rw [hBne]
          rfl
        have hHost : (decide (Int.ofNat (uintVal ⟨w, false, ba⟩) -
            Int.ofNat (uintVal ⟨w, false, bb⟩) < 0) ||
            decide (HPow.hPow (2 : Int) 128 ≤
              Int.ofNat (uintVal ⟨w, false, ba⟩) -
              Int.ofNat (uintVal ⟨w, false, bb⟩))) = false := by
          rw [hSubInt]
          have h1 : decide (Int.ofNat
              (uintVal ⟨w, false, ba⟩ - uintVal ⟨w, false, bb⟩) < 0) = false :=
            decide_eq_false (fun h =>
              int_not_lt_of_ge (int_ofNat_zero_le _) h)
          have h2 : decide (HPow.hPow (2 : Int) 128 ≤ Int.ofNat
              (uintVal ⟨w, false, ba⟩ - uintVal ⟨w, false, bb⟩)) = false := by
            apply decide_eq_false
            intro hle
            have hPowEq : (HPow.hPow (2 : Int) 128 : Int) =
                Int.ofNat (Nat.pow 2 128) := rfl
            rw [hPowEq] at hle
            exact Nat.not_lt_of_ge ((int_ofNat_le_iff _ _).mp hle) hDiff128
          rw [h1, h2]; rfl
        refine ⟨mkUint w (uintVal ⟨w, false, ba⟩ - uintVal ⟨w, false, bb⟩),
          ?_, checkValV2_mkUint w _, fun _ => rfl⟩
        unfold evalBinOp evalArithOp BinOp.isShift BinOp.isUnchecked
          BinOp.isOverflowing
        dsimp only
        rw [stdlib_intWidth_beq_refl w, ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc),
          hDecA, hDecB, hTr]
        dsimp only
        rw [Bool.and_false, ite_false_of (fun hc => by cases hc),
          ite_true_of rfl, hHost]
        rfl
      | false =>
        have hLtP : uintVal ⟨w, false, ba⟩ < uintVal ⟨w, false, bb⟩ :=
          (nat_ble_false_iff _ _).mp hLe
        have hNeg : Int.ofNat (uintVal ⟨w, false, ba⟩) -
            Int.ofNat (uintVal ⟨w, false, bb⟩) < 0 := by
          rw [int_ofNat_sub_of_lt hLtP]
          exact int_negSucc_lt_ofNat _ 0
        have hDecTrue : decide (Int.ofNat (uintVal ⟨w, false, ba⟩) -
            Int.ofNat (uintVal ⟨w, false, bb⟩) < 0) = true :=
          decide_eq_true hNeg
        let raw := bvOfInt 128 (Int.ofNat (uintVal ⟨w, false, ba⟩) -
          Int.ofNat (uintVal ⟨w, false, bb⟩))
        let trunc := truncateBits w raw
        have hTruncChk : checkVal (.scalar ⟨w, false, trunc⟩)
            (.int w false) = true :=
          checkVal_int_iff.mpr ⟨trunc, rfl, truncateBits_idem w raw⟩
        refine ⟨⟨w, false, trunc⟩, ?_, hTruncChk, fun hc => by cases hc⟩
        unfold evalBinOp evalArithOp BinOp.isShift BinOp.isUnchecked
          BinOp.isOverflowing
        dsimp only
        rw [stdlib_intWidth_beq_refl w, ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc),
          hDecA, hDecB]
        unfold truncateScalar
        dsimp only
        rw [ite_false_of (fun hc => by cases hc)]
        dsimp only
        rw [Bool.and_false, ite_false_of (fun hc => by cases hc),
          ite_true_of rfl, hDecTrue]
        rfl

/-! ## Operational Execution Proofs (Profile v2, `u32` / `u64` / `usize`) -/

/-- `uN::checked_add` executes cleanly in Profile v2 for `u32`, `u64`, `usize`,
preserves caller memory, and returns `optUintVal w (specUintCheckedAdd w
(uintVal a) (uintVal b))`. -/
theorem uintCheckedAdd_exec (w : IntWidth) (hw : isStdlibUintWidth w = true)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintCheckedAddBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal w (specUintCheckedAdd w (uintVal a) (uintVal b))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  have hInit : initStateV2 (stdlibProg (uintCheckedAddBody w))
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
  have hBin := evalBinOp_addWithOverflow_uint hw haW haS hbW hbS
  let sumSv := mkUint w (uintVal a + uintVal b)
  have hSumChk : checkValV2 (.scalar sumSv) (.int w false) = true :=
    checkValV2_mkUint w (uintVal a + uintVal b)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.tuple [.scalar sumSv,
       .bool (!Nat.blt (uintVal a + uintVal b) (uintMod w))]))])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate none])
        (v := .tuple [.scalar sumSv,
          .bool (!Nat.blt (uintVal a + uintVal b) (uintMod w))])
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hBin)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_tuple2 hSumChk rfl) rfl rfl)
        rfl
  have hOptRefl : MirTy.beq (.option (.int w false))
      (.option (.int w false)) = true := by cases w <;> rfl
  unfold specUintCheckedAdd
  cases hLt : Nat.blt (uintVal a + uintVal b) (uintMod w) with
  | true =>
    dsimp only [optUintVal]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar sumSv, .bool false]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.optionVal (some (.scalar sumSv)))),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar sumSv, .bool false]))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar sumSv, .bool false]))])
        (v := .optionVal (some (.scalar sumSv)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_some_ok hOptRefl
          (stdlib_evalOperandToSlotV2_copy_field rfl rfl
            (stdlib_projectValFieldV2_tuple2_fst (mirTy_int_beq_refl w false)))
          (mirTy_int_beq_refl w false) hSumChk)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hSumChk)
          rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done
        (out := .returned ⟨.optionVal (some (.scalar sumSv)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    dsimp only [optUintVal]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar sumSv, .bool true]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar sumSv, .bool true]))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar sumSv, .bool true]))])
        (v := .optionVal none)
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok hOptRefl)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `uN::checked_sub` executes cleanly in Profile v2 for `u32`, `u64`, `usize`,
preserves caller memory, and returns `optUintVal w (specUintCheckedSub
(uintVal a) (uintVal b))`. -/
theorem uintCheckedSub_exec (w : IntWidth) (hw : isStdlibUintWidth w = true)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintCheckedSubBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal w (specUintCheckedSub (uintVal a) (uintVal b))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  have hInit : initStateV2 (stdlibProg (uintCheckedSubBody w))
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
  let ⟨wrapSv, hBin, hWrapChk, hWrapEq⟩ :=
    evalBinOp_subWithOverflow_uint hw haW haS hbW hbS
  have hWrapChkV2 : checkValV2 (.scalar wrapSv) (.int w false) = true := hWrapChk
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.tuple [.scalar wrapSv,
       .bool (!Nat.ble (uintVal b) (uintVal a))]))])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate none])
        (v := .tuple [.scalar wrapSv, .bool (!Nat.ble (uintVal b) (uintVal a))])
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hBin)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_tuple2 hWrapChkV2 rfl)
          rfl rfl)
        rfl
  have hOptRefl : MirTy.beq (.option (.int w false))
      (.option (.int w false)) = true := by cases w <;> rfl
  unfold specUintCheckedSub
  cases hLe : Nat.ble (uintVal b) (uintVal a) with
  | true =>
    rw [ite_true_of rfl]
    dsimp only [optUintVal]
    rw [← hWrapEq hLe]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool false]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.optionVal (some (.scalar wrapSv)))),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool false]))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar wrapSv, .bool false]))])
        (v := .optionVal (some (.scalar wrapSv)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_some_ok hOptRefl
          (stdlib_evalOperandToSlotV2_copy_field rfl rfl
            (stdlib_projectValFieldV2_tuple2_fst (mirTy_int_beq_refl w false)))
          (mirTy_int_beq_refl w false) hWrapChkV2)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hWrapChkV2)
          rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done
        (out := .returned ⟨.optionVal (some (.scalar wrapSv)), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    dsimp only [optUintVal]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool true]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool true]))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar wrapSv, .bool true]))])
        (v := .optionVal none)
        rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok hOptRefl)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `uN::saturating_add` executes cleanly in Profile v2 for `u32`, `u64`,
`usize`, preserves caller memory, and returns `mkUint w (specUintSaturatingAdd
w (uintVal a) (uintVal b))`. -/
theorem uintSaturatingAdd_exec (w : IntWidth) (hw : isStdlibUintWidth w = true)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintSaturatingAddBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintSaturatingAdd w (uintVal a)
        (uintVal b)))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  have hInit : initStateV2 (stdlibProg (uintSaturatingAddBody w))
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
  have hBin := evalBinOp_addWithOverflow_uint hw haW haS hbW hbS
  let sumSv := mkUint w (uintVal a + uintVal b)
  have hSumChk : checkValV2 (.scalar sumSv) (.int w false) = true :=
    checkValV2_mkUint w (uintVal a + uintVal b)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.tuple [.scalar sumSv,
       .bool (!Nat.blt (uintVal a + uintVal b) (uintMod w))]))])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate none])
        (v := .tuple [.scalar sumSv,
          .bool (!Nat.blt (uintVal a + uintVal b) (uintMod w))])
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hBin)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_tuple2 hSumChk rfl)
          rfl rfl)
        rfl
  unfold specUintSaturatingAdd
  cases hLt : Nat.blt (uintVal a + uintVal b) (uintMod w) with
  | true =>
    dsimp only
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar sumSv, .bool false]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar sumSv)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar sumSv, .bool false]))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar sumSv, .bool false]))])
        (v := .scalar sumSv)
        rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (stdlib_evalOperandToSlotV2_copy_field rfl rfl
            (stdlib_projectValFieldV2_tuple2_fst (mirTy_int_beq_refl w false)))
          (mirTy_int_beq_refl w false))
        (stdlib_writePlaceDestV2_local_imm hSumChk rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar sumSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    dsimp only
    let maxSv := mkUint w (uintMax w)
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar sumSv, .bool true]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar maxSv)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar sumSv, .bool true]))])
    · have hMaxIdem : truncateBits w
          (truncateBits w (BitVec.ofNat 128 (uintMax w))) =
          truncateBits w (BitVec.ofNat 128 (uintMax w)) :=
        truncateBits_idem w _
      have hMaxBne : (truncateBits w
          (truncateBits w (BitVec.ofNat 128 (uintMax w))) !=
          truncateBits w (BitVec.ofNat 128 (uintMax w))) = false := by
        rw [hMaxIdem]; unfold bne; rw [beq_self_eq_true]; rfl
      have hMaxChk : checkValV2 (.scalar maxSv) (.int w false) = true :=
        checkValV2_mkUint w (uintMax w)
      have hMaxOp : evalOperandToSlotV2 (uintSaturatingAddBody w).locals
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b)),
           .immediate (some (.tuple [.scalar sumSv, .bool true]))]
          (entryMemoryWithCaller cm)
          (.constant ⟨.int w false,
            .scalar (truncateBits w (BitVec.ofNat 128 (uintMax w)))⟩) =
          .ok (.int w false, some (.scalar maxSv),
            [.immediate none, .immediate (some (.scalar a)),
             .immediate (some (.scalar b)),
             .immediate (some (.tuple [.scalar sumSv, .bool true]))],
            entryMemoryWithCaller cm) := by
        unfold evalOperandToSlotV2 evalConstLit maxSv mkUint
        dsimp only
        rw [hMaxBne, hMaxIdem]
        rfl
      exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar sumSv, .bool true]))])
        (v := .scalar maxSv)
        rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok hMaxOp (mirTy_int_beq_refl w false))
        (stdlib_writePlaceDestV2_local_imm hMaxChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar maxSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `uN::saturating_sub` executes cleanly in Profile v2 for `u32`, `u64`,
`usize`, preserves caller memory, and returns `mkUint w (specUintSaturatingSub
(uintVal a) (uintVal b))`. -/
theorem uintSaturatingSub_exec (w : IntWidth) (hw : isStdlibUintWidth w = true)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintSaturatingSubBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintSaturatingSub (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  have hInit : initStateV2 (stdlibProg (uintSaturatingSubBody w))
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
  let ⟨wrapSv, hBin, hWrapChk, hWrapEq⟩ :=
    evalBinOp_subWithOverflow_uint hw haW haS hbW hbS
  have hWrapChkV2 : checkValV2 (.scalar wrapSv) (.int w false) = true := hWrapChk
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.tuple [.scalar wrapSv,
       .bool (!Nat.ble (uintVal b) (uintVal a))]))])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate none])
        (v := .tuple [.scalar wrapSv, .bool (!Nat.ble (uintVal b) (uintVal a))])
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hBin)
        (stdlib_writePlaceDestV2_local_imm (checkValV2_tuple2 hWrapChkV2 rfl)
          rfl rfl)
        rfl
  unfold specUintSaturatingSub
  cases hLe : Nat.ble (uintVal b) (uintVal a) with
  | true =>
    rw [← hWrapEq hLe]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool false]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar wrapSv)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool false]))])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar wrapSv, .bool false]))])
        (v := .scalar wrapSv)
        rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok
          (stdlib_evalOperandToSlotV2_copy_field rfl rfl
            (stdlib_projectValFieldV2_tuple2_fst (mirTy_int_beq_refl w false)))
          (mirTy_int_beq_refl w false))
        (stdlib_writePlaceDestV2_local_imm hWrapChkV2 rfl rfl)
        (by cases w <;> rfl)
    apply runsV2_done (out := .returned ⟨.scalar wrapSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    have hSubZero : uintVal a - uintVal b = 0 :=
      Nat.sub_eq_zero_of_le (Nat.le_of_lt ((nat_ble_false_iff _ _).mp hLe))
    rw [hSubZero]
    let zeroSv := mkUint w 0
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool true]))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl (by cases w <;> rfl) rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar zeroSv)),
       .immediate (some (.scalar a)), .immediate (some (.scalar b)),
       .immediate (some (.tuple [.scalar wrapSv, .bool true]))])
    · have hZeroTrOfNat : truncateBits w (BitVec.ofNat 128 0) =
          (0 : BitVec 128) :=
        stdlib_truncateBits_ofNat_of_lt (uintMod_pos w)
      have hZeroTr0 : truncateBits w (0 : BitVec 128) = (0 : BitVec 128) :=
        hZeroTrOfNat
      have hZeroEq : (⟨w, false, (0 : BitVec 128)⟩ : ScalarVal) = zeroSv := by
        unfold zeroSv mkUint
        rw [hZeroTrOfNat]
      have hZeroChk : checkValV2 (.scalar zeroSv) (.int w false) = true :=
        checkValV2_mkUint w 0
      have hZeroOp : evalOperandToSlotV2 (uintSaturatingSubBody w).locals
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b)),
           .immediate (some (.tuple [.scalar wrapSv, .bool true]))]
          (entryMemoryWithCaller cm)
          (.constant ⟨.int w false, .scalar 0⟩) =
          .ok (.int w false, some (.scalar zeroSv),
            [.immediate none, .immediate (some (.scalar a)),
             .immediate (some (.scalar b)),
             .immediate (some (.tuple [.scalar wrapSv, .bool true]))],
            entryMemoryWithCaller cm) := by
        unfold evalOperandToSlotV2 evalConstLit
        dsimp only
        rw [hZeroTr0, hZeroEq]
        rfl
      exact stdlib_assign_local_ok
        (l1 := [.immediate none,
                .immediate (some (.scalar a)), .immediate (some (.scalar b)),
                .immediate (some (.tuple [.scalar wrapSv, .bool true]))])
        (v := .scalar zeroSv)
        rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok hZeroOp (mirTy_int_beq_refl w false))
        (stdlib_writePlaceDestV2_local_imm hZeroChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar zeroSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `uN::wrapping_add` executes cleanly in Profile v2 for `u32`, `u64`,
`usize`, preserves caller memory, and returns `mkUint w (specUintWrappingAdd w
(uintVal a) (uintVal b))`. -/
theorem uintWrappingAdd_exec (w : IntWidth) (hw : isStdlibUintWidth w = true)
    (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintWrappingAddBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintWrappingAdd w (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  have hInit : initStateV2 (stdlibProg (uintWrappingAddBody w))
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
  have hBin := evalBinOp_add_uint hw haW haS hbW hbS
  let resSv := mkUint w (specUintWrappingAdd w (uintVal a) (uintVal b))
  have hResChk : checkValV2 (.scalar resSv) (.int w false) = true :=
    checkValV2_mkUint w (specUintWrappingAdd w (uintVal a) (uintVal b))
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
          hBin)
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
  apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

/-! ## Explicit `u32`, `u64`, and `usize` Specializations -/

theorem u32_checkedAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintCheckedAddBody .i32)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal .i32 (specUintCheckedAdd .i32 (uintVal a) (uintVal b))) :=
  uintCheckedAdd_exec .i32 rfl cm a b hCM hA hB

theorem u64_checkedAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintCheckedAddBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal .i64 (specUintCheckedAdd .i64 (uintVal a) (uintVal b))) :=
  uintCheckedAdd_exec .i64 rfl cm a b hCM hA hB

theorem usize_checkedAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true) :
    PureStdlibResultV2 (uintCheckedAddBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal .isize
        (specUintCheckedAdd .isize (uintVal a) (uintVal b))) :=
  uintCheckedAdd_exec .isize rfl cm a b hCM hA hB

theorem u32_checkedSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintCheckedSubBody .i32)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal .i32 (specUintCheckedSub (uintVal a) (uintVal b))) :=
  uintCheckedSub_exec .i32 rfl cm a b hCM hA hB

theorem u64_checkedSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintCheckedSubBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal .i64 (specUintCheckedSub (uintVal a) (uintVal b))) :=
  uintCheckedSub_exec .i64 rfl cm a b hCM hA hB

theorem usize_checkedSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true) :
    PureStdlibResultV2 (uintCheckedSubBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (optUintVal .isize (specUintCheckedSub (uintVal a) (uintVal b))) :=
  uintCheckedSub_exec .isize rfl cm a b hCM hA hB

theorem u32_saturatingAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintSaturatingAddBody .i32)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .i32
        (specUintSaturatingAdd .i32 (uintVal a) (uintVal b)))) :=
  uintSaturatingAdd_exec .i32 rfl cm a b hCM hA hB

theorem u64_saturatingAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintSaturatingAddBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .i64
        (specUintSaturatingAdd .i64 (uintVal a) (uintVal b)))) :=
  uintSaturatingAdd_exec .i64 rfl cm a b hCM hA hB

theorem usize_saturatingAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true) :
    PureStdlibResultV2 (uintSaturatingAddBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .isize
        (specUintSaturatingAdd .isize (uintVal a) (uintVal b)))) :=
  uintSaturatingAdd_exec .isize rfl cm a b hCM hA hB

theorem u32_saturatingSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintSaturatingSubBody .i32)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .i32
        (specUintSaturatingSub (uintVal a) (uintVal b)))) :=
  uintSaturatingSub_exec .i32 rfl cm a b hCM hA hB

theorem u64_saturatingSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintSaturatingSubBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .i64
        (specUintSaturatingSub (uintVal a) (uintVal b)))) :=
  uintSaturatingSub_exec .i64 rfl cm a b hCM hA hB

theorem usize_saturatingSub_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true) :
    PureStdlibResultV2 (uintSaturatingSubBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .isize
        (specUintSaturatingSub (uintVal a) (uintVal b)))) :=
  uintSaturatingSub_exec .isize rfl cm a b hCM hA hB

theorem u32_wrappingAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i32 false) = true)
    (hB : checkVal (.scalar b) (.int .i32 false) = true) :
    PureStdlibResultV2 (uintWrappingAddBody .i32)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .i32
        (specUintWrappingAdd .i32 (uintVal a) (uintVal b)))) :=
  uintWrappingAdd_exec .i32 rfl cm a b hCM hA hB

theorem u64_wrappingAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i64 false) = true)
    (hB : checkVal (.scalar b) (.int .i64 false) = true) :
    PureStdlibResultV2 (uintWrappingAddBody .i64)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .i64
        (specUintWrappingAdd .i64 (uintVal a) (uintVal b)))) :=
  uintWrappingAdd_exec .i64 rfl cm a b hCM hA hB

theorem usize_wrappingAdd_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .isize false) = true)
    (hB : checkVal (.scalar b) (.int .isize false) = true) :
    PureStdlibResultV2 (uintWrappingAddBody .isize)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint .isize
        (specUintWrappingAdd .isize (uintVal a) (uintVal b)))) :=
  uintWrappingAdd_exec .isize rfl cm a b hCM hA hB

/-! ## Equivalence with Trusted `CoreContracts` -/

/-- Equivalence with `CoreCallOp.numCheckedAdd` for `u32`/`u64`/`usize`. -/
theorem coreCall_numCheckedAdd_eq_spec {m : MemoryState} {w : IntWidth}
    (hw : isStdlibUintWidth w = true) {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpInfallible m (.numCheckedAdd w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.option (.int w false)) =
      .ok (optUintVal w (specUintCheckedAdd w (uintVal a) (uintVal b)), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  have haLt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hbLt : uintVal b < uintMod w := by rw [← hbW]; exact uintVal_lt_uintMod b
  have hOptRefl : MirTy.beq (.option (.int w false))
      (.option (.int w false)) = true := by cases w <;> rfl
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, hOptRefl, ite_false_of (fun hc => by cases hc)]
  unfold execCheckedArith truncateScalarWithHostOverflow
  dsimp only
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS]
  rw [truncateScalar_add_uint hw haLt hbLt, intHostOverflow_add_false hw haLt hbLt]
  unfold specUintCheckedAdd
  cases Nat.blt (uintVal a + uintVal b) (uintMod w) <;> rfl

/-- Equivalence with `CoreCallOp.numCheckedSub` for `u32`/`u64`/`usize`. -/
theorem coreCall_numCheckedSub_eq_spec {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpInfallible m (.numCheckedSub w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.option (.int w false)) =
      .ok (optUintVal w (specUintCheckedSub (uintVal a) (uintVal b)), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨_, hbS, _⟩ := checkVal_uint_elim hB
  have haLt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hOptRefl : MirTy.beq (.option (.int w false))
      (.option (.int w false)) = true := by cases w <;> rfl
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, hOptRefl, ite_false_of (fun hc => by cases hc)]
  unfold execCheckedArith truncateScalarWithHostOverflow
  dsimp only
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS]
  unfold specUintCheckedSub
  cases hLe : Nat.ble (uintVal b) (uintVal a) with
  | true =>
    have hLeP : uintVal b ≤ uintVal a := (nat_ble_iff _ _).mp hLe
    have hDiffLt : uintVal a - uintVal b < uintMod w :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) haLt
    have hDiff128 : uintVal a - uintVal b < Nat.pow 2 128 :=
      Nat.lt_of_lt_of_le hDiffLt (uintMod_le_pow128 w)
    have hSubInt : Int.ofNat (uintVal a) - Int.ofNat (uintVal b) =
        Int.ofNat (uintVal a - uintVal b) := int_ofNat_sub_of_le hLeP
    rw [hSubInt]
    have hTr : truncateScalar w false (Int.ofNat (uintVal a - uintVal b)) =
        .ok (mkUint w (uintVal a - uintVal b), false) := by
      unfold truncateScalar mkUint
      dsimp only
      rw [bvOfInt_ofNat_eq, stdlib_truncateBits_ofNat_of_lt hDiffLt]
      have hBne : (BitVec.ofNat 128 (uintVal a - uintVal b) !=
          BitVec.ofNat 128 (uintVal a - uintVal b)) = false := by
        unfold bne; rw [beq_self_eq_true]; rfl
      rw [hBne]
      rfl
    have hHost : intHostOverflow false (Int.ofNat (uintVal a - uintVal b)) =
        false := by
      unfold intHostOverflow
      have h1 : decide (Int.ofNat (uintVal a - uintVal b) < 0) = false :=
        decide_eq_false (fun h => int_not_lt_of_ge (int_ofNat_zero_le _) h)
      have h2 : decide (HPow.hPow (2 : Int) 128 ≤
          Int.ofNat (uintVal a - uintVal b)) = false := by
        apply decide_eq_false
        intro hle
        have hPowEq : (HPow.hPow (2 : Int) 128 : Int) =
            Int.ofNat (Nat.pow 2 128) := rfl
        rw [hPowEq] at hle
        exact Nat.not_lt_of_ge ((int_ofNat_le_iff _ _).mp hle) hDiff128
      rw [h1, h2]
      rfl
    rw [hTr, hHost]
    rfl
  | false =>
    have hLtP : uintVal a < uintVal b := (nat_ble_false_iff _ _).mp hLe
    have hNeg : Int.ofNat (uintVal a) - Int.ofNat (uintVal b) < 0 := by
      rw [int_ofNat_sub_of_lt hLtP]
      exact int_negSucc_lt_ofNat _ 0
    have hHost : intHostOverflow false
        (Int.ofNat (uintVal a) - Int.ofNat (uintVal b)) = true := by
      unfold intHostOverflow
      rw [decide_eq_true hNeg]
      rfl
    unfold truncateScalar
    dsimp only
    rw [ite_false_of (fun hc => by cases hc), hHost]
    rfl

private theorem unsignedMaxInt_eq_ofNat (w : IntWidth) :
    unsignedMaxInt w = Int.ofNat (uintMax w) := by
  cases w <;> rfl

/-- Equivalence with `CoreCallOp.numSaturatingAdd` for `u32`/`u64`/`usize`. -/
theorem coreCall_numSaturatingAdd_eq_spec {m : MemoryState} {w : IntWidth}
    (hw : isStdlibUintWidth w = true) {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpInfallible m (.numSaturatingAdd w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.int w false) =
      .ok (.scalar (mkUint w (specUintSaturatingAdd w (uintVal a)
        (uintVal b))), m) := by
  let ⟨haW, haS, _⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, _⟩ := checkVal_uint_elim hB
  have haLt : uintVal a < uintMod w := by rw [← haW]; exact uintVal_lt_uintMod a
  have hbLt : uintVal b < uintMod w := by rw [← hbW]; exact uintVal_lt_uintMod b
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false,
    ite_false_of (fun hc => by cases hc)]
  unfold saturateScalar truncateScalarWithHostOverflow
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS]
  rw [truncateScalar_add_uint hw haLt hbLt, intHostOverflow_add_false hw haLt hbLt]
  dsimp only
  unfold specUintSaturatingAdd
  cases hLt : Nat.blt (uintVal a + uintVal b) (uintMod w) with
  | true =>
    rfl
  | false =>
    have hNotNeg : decide (Int.ofNat (uintVal a) + Int.ofNat (uintVal b) < 0) =
        false := by
      rw [int_ofNat_add]
      exact decide_eq_false (fun h => int_not_lt_of_ge (int_ofNat_zero_le _) h)
    rw [hNotNeg, unsignedMaxInt_eq_ofNat w, bvOfInt_ofNat_eq]
    rfl

end Anneal.Stdlib.Num

end
