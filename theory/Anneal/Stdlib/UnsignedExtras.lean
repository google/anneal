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

namespace Anneal.Stdlib.UnsignedExtras

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.NatBitwise Anneal.Stdlib

/-!
# Verified Unsigned Numeric Utilities (`Anneal.Stdlib.UnsignedExtras`)

Pure mathematical specifications, algebraic/bit-level theorems, and
zero-`CoreCallOp` Profile v2 MIR models covering additional unsigned integer
methods across all six integer widths (`u8`, `u16`, `u32`, `u64`, `u128`,
`usize`):
- `uN::abs_diff`: exact unsigned distance `|a - b|` without overflow.
- `uN::midpoint`: `(a & b) + ((a ^ b) >> 1) = (a + b) / 2` without overflow.
- `uN::is_power_of_two`: `(x != 0) && ((x & (x - 1)) == 0)` equivalence to
  `∃ k, x = 2 ^ k`.
- `uN::checked_next_multiple_of`: overflow-free ceiling alignment multiple
  matching `Option<uN>` with divisibility and minimality guarantees.

Every MIR model uses only primitive operators (`BinOp.sub`, `BinOp.add`,
`BinOp.rem`, `BinOp.lt`, `BinOp.ne`, `BinOp.eq`, `BinOp.bitAnd`,
`BinOp.bitXor`, `BinOp.shr`), `SwitchInt`, and `Rvalue.aggregateOption`, with
zero trusted `CoreCallOp` axioms.

Gap & Standalone Scope: all operational MIR bodies in this module use synthetic
`anneal::stdlib_model::unsigned_extras::*` identities and by-value signatures
rather than captured sysroot `core::num` MIR; automated bridging to captured
sysroot `core` bodies remains separate from this library. Intentionally
excluded from `Anneal.Stdlib` and `Anneal.Stdlib.Canaries` (concrete `u8` and
`u64` boundary witnesses live locally below) so parallel `Anneal.Stdlib.*` PRs
merge without shared-file conflicts prior to consolidated umbrella wiring.
-/

/-! ## 1. Pure Mathematical Specifications & Algebraic Theorems -/

/-- Pure specification of `uN::abs_diff(a, b)`. -/
@[expose] def specUintAbsDiff (a b : Nat) : Nat :=
  if Nat.blt a b then b - a else a - b

/-- Pure specification of `uN::midpoint(a, b)` via `(a & b) + ((a ^ b) >> 1)`.
-/
@[expose] def specUintMidpoint (a b : Nat) : Nat :=
  Nat.land a b + Nat.shiftRight (Nat.xor a b) 1

/-- Pure specification of `uN::is_power_of_two(x)`. -/
@[expose] def specUintIsPowerOfTwo (x : Nat) : Bool :=
  (!Nat.beq x 0) && Nat.beq (Nat.land x (x - 1)) 0

/-- Pure specification of `uN::checked_next_multiple_of(lhs, rhs)`. -/
@[expose] noncomputable def specUintCheckedNextMultipleOf (w : IntWidth)
    (lhs rhs : Nat) : Option Nat :=
  if Nat.beq rhs 0 then none
  else
    let r := Nat.mod lhs rhs
    let pad := if Nat.beq r 0 then 0 else rhs - r
    if Nat.blt (lhs + pad) (uintMod w) then some (lhs + pad) else none

/-- Encode an optional `Nat` payload as Profile v2 `Option<uN>`. -/
@[expose] noncomputable def uexOptUintVal (w : IntWidth) : Option Nat → Val
  | none => .optionVal none
  | some n => .optionVal (some (.scalar (mkUint w n)))

theorem specUintAbsDiff_symm (a b : Nat) :
    specUintAbsDiff a b = specUintAbsDiff b a := by
  unfold specUintAbsDiff
  cases Nat.lt_trichotomy a b with
  | inl hLt =>
    have hF : Nat.blt b a = false := by
      cases hB : Nat.blt b a with
      | false => rfl
      | true => exact False.elim (Nat.lt_asymm hLt ((nat_blt_iff b a).1 hB))
    rw [ite_bool_true (Nat.blt_eq.mpr hLt), ite_bool_false hF]
  | inr hGe =>
    cases hGe with
    | inl hEq => rw [hEq]
    | inr hGt =>
      have hF : Nat.blt a b = false := by
        cases hB : Nat.blt a b with
        | false => rfl
        | true => exact False.elim (Nat.lt_asymm hGt ((nat_blt_iff a b).1 hB))
      rw [ite_bool_false hF, ite_bool_true (Nat.blt_eq.mpr hGt)]

theorem specUintAbsDiff_lt_mod {w : IntWidth} {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w) :
    specUintAbsDiff a b < uintMod w := by
  unfold specUintAbsDiff
  cases Nat.blt a b with
  | true => exact Nat.lt_of_le_of_lt (Nat.sub_le b a) hb
  | false => exact Nat.lt_of_le_of_lt (Nat.sub_le a b) ha

private theorem uex_xor_add_land (a b : Nat) :
    Nat.xor a b + Nat.land a b = Nat.lor a b := by
  have hDisj : Nat.land (Nat.xor a b) (Nat.land a b) = 0 := by
    apply eq_of_testBit_eq
    intro i
    rw [zero_testBit, testBit_land, testBit_xor, testBit_land]
    cases Nat.testBit a i <;> cases Nat.testBit b i <;> rfl
  have hAddDisj : ∀ x y : Nat, Nat.land x y = 0 → x + y = Nat.lor x y := by
    intro x y hD
    have hL := lor_add_land x y
    rw [hD, Nat.add_zero] at hL
    exact hL.symm
  rw [hAddDisj _ _ hDisj]
  apply eq_of_testBit_eq
  intro i
  rw [testBit_lor, testBit_xor, testBit_land, testBit_lor]
  cases Nat.testBit a i <;> cases Nat.testBit b i <;> rfl

private theorem uex_evalOperandToSlotV2_copy_local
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

/-- Exact overflow-free midpoint theorem:
`(a & b) + ((a ^ b) >> 1) = (a + b) / 2`. -/
theorem specUintMidpoint_eq_avg (a b : Nat) :
    specUintMidpoint a b = Nat.div (a + b) 2 := by
  unfold specUintMidpoint
  have hEq : 2 * Nat.land a b + Nat.xor a b = a + b := by
    rw [Nat.two_mul, Nat.add_comm (Nat.land a b + Nat.land a b) (Nat.xor a b)]
    rw [← Nat.add_assoc (Nat.xor a b) (Nat.land a b) (Nat.land a b)]
    rw [uex_xor_add_land a b]
    exact lor_add_land a b
  have hSr : Nat.shiftRight (Nat.xor a b) 1 =
      Nat.div (Nat.xor a b) (Nat.pow 2 1) :=
    Nat.shiftRight_eq_div_pow (Nat.xor a b) 1
  have hDiv :
      Nat.div (Nat.xor a b + 2 * Nat.land a b) 2 =
        Nat.div (Nat.xor a b) 2 + Nat.land a b :=
    Nat.add_mul_div_left (Nat.xor a b) (Nat.land a b) (by decide : 0 < 2)
  have hPow1 : Nat.pow 2 1 = 2 := rfl
  rw [← hEq, Nat.add_comm (2 * Nat.land a b) (Nat.xor a b), hDiv,
      hSr, hPow1, Nat.add_comm]

theorem specUintMidpoint_lt_mod {w : IntWidth} {a b : Nat}
    (ha : a < uintMod w) (hb : b < uintMod w) :
    specUintMidpoint a b < uintMod w := by
  rw [specUintMidpoint_eq_avg]
  have hSum : a + b < uintMod w + uintMod w := Nat.add_lt_add ha hb
  have hTwo : uintMod w + uintMod w = 2 * uintMod w := (Nat.two_mul _).symm
  rw [hTwo] at hSum
  exact nat_div_lt_of_lt_mul hSum

private theorem uex_pow2_land_pred_zero (k : Nat) :
    Nat.land (Nat.pow 2 k) (Nat.pow 2 k - 1) = 0 := by
  apply eq_of_testBit_eq
  intro i
  rw [zero_testBit, testBit_land]
  cases Nat.lt_or_ge i k with
  | inl hi =>
    have hP : Nat.testBit (Nat.pow 2 k) i = false := by
      have hTwo : Nat.pow 2 k = Nat.shiftLeft 1 k := by
        have hSl : Nat.shiftLeft 1 k = 1 * Nat.pow 2 k := Nat.shiftLeft_eq 1 k
        rw [hSl, Nat.one_mul]
      rw [hTwo, testBit_shiftLeft, decide_eq_false (Nat.not_le_of_gt hi),
          Bool.false_and]
    rw [hP, Bool.false_and]
  | inr hi =>
    have hM : Nat.testBit (Nat.pow 2 k - 1) i = false :=
      testBit_eq_false_of_lt (Nat.lt_of_lt_of_le
        (Nat.sub_lt (Nat.two_pow_pos k) (by decide))
        (nat_two_pow_le_of_le hi))
    rw [hM, Bool.and_false]

private theorem uex_isPow2_imp_exists_aux : ∀ fuel m : Nat,
    m ≤ fuel → 0 < m → Nat.land m (m - 1) = 0 → ∃ k : Nat, m = Nat.pow 2 k
  | 0, _, hLe, hPos, _ => False.elim (Nat.not_lt_of_ge hLe hPos)
  | fuel + 1, m, hLe, hmPos, hLand => by
    cases hMod : Nat.mod m 2 with
    | zero =>
      have hDivAdd := nat_div_add_mod m 2
      rw [hMod, Nat.add_zero] at hDivAdd
      let q := Nat.div m 2
      have hqPos : 0 < q := by
        cases hq : q with
        | zero =>
          dsimp only [q] at hq
          rw [hq, Nat.mul_zero] at hDivAdd
          rw [← hDivAdd] at hmPos
          cases hmPos
        | succ _ => exact Nat.zero_lt_succ _
      have hDec : m - 1 = 2 * (q - 1) + 1 := by
        have hS := Nat.sub_add_cancel hqPos
        have hM : m = 2 * ((q - 1) + 1) := by
          rw [hS]; exact hDivAdd.symm
        rw [hM, Nat.mul_add, Nat.mul_one]
        exact Nat.add_sub_assoc (by decide : 1 ≤ 2) (2 * (q - 1))
      have hDivLand : Nat.land q (q - 1) = 0 := by
        apply eq_of_testBit_eq
        intro i
        rw [zero_testBit, testBit_land]
        have hB : Nat.testBit (Nat.land m (m - 1)) (i + 1) = false := by
          rw [hLand, zero_testBit]
        rw [testBit_land] at hB
        have hmBit : Nat.testBit m (i + 1) = Nat.testBit q i := by
          have hShift : m = Nat.shiftLeft q 1 := by
            have hSl : Nat.shiftLeft q 1 = q * Nat.pow 2 1 :=
              Nat.shiftLeft_eq q 1
            have hP1 : Nat.pow 2 1 = 2 := rfl
            rw [hSl, hP1, Nat.mul_comm]
            exact hDivAdd.symm
          rw [hShift, testBit_shiftLeft]
          have hGe : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
          rw [decide_eq_true hGe, Bool.true_and, Nat.add_sub_cancel]
        have hm1Bit : Nat.testBit (m - 1) (i + 1) = Nat.testBit (q - 1) i := by
          have hDiv1 := Anneal.NatBitwise.testBit_succ (m - 1) i
          have hDivEq : Nat.div (m - 1) 2 = q - 1 := by
            have h12 : Nat.div 1 2 = 0 := by decide
            rw [hDec, Nat.add_comm (2 * (q - 1)) 1,
                nat_add_mul_div_left 1 (q - 1) (by decide : 0 < 2),
                h12, Nat.zero_add]
          rw [hDiv1, hDivEq]
        rw [hmBit, hm1Bit] at hB
        exact hB
      have hSubLt : q < m := by
        have hLe' : m = 2 * q := hDivAdd.symm
        rw [hLe', Nat.two_mul]
        exact Nat.lt_add_of_pos_left hqPos
      have hqLe : q ≤ fuel :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hSubLt hLe)
      cases uex_isPow2_imp_exists_aux fuel q hqLe hqPos hDivLand with
      | intro k hk =>
        exact ⟨k + 1, by
          change m = Nat.pow 2 k * 2
          rw [Nat.mul_comm, ← hk]
          exact hDivAdd.symm⟩
    | succ r =>
      have hModLt := nat_mod_lt m (by decide : 0 < 2)
      rw [hMod] at hModLt
      have hr0 : r = 0 := by
        cases r with
        | zero => rfl
        | succ r' =>
          have hGe : 2 ≤ Nat.succ (Nat.succ r') :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r'))
          exact False.elim (Nat.not_lt_of_ge hGe hModLt)
      subst hr0
      have hDivAdd := nat_div_add_mod m 2
      rw [hMod] at hDivAdd
      let q := Nat.div m 2
      have hm1 : m - 1 = 2 * q := by
        rw [← hDivAdd]
        exact Nat.add_sub_cancel (2 * q) 1
      have hqZero : q = 0 := by
        apply eq_of_testBit_eq
        intro i
        rw [zero_testBit]
        have hB : Nat.testBit (Nat.land m (m - 1)) (i + 1) = false := by
          rw [hLand, zero_testBit]
        rw [testBit_land] at hB
        have hmBit : Nat.testBit m (i + 1) = Nat.testBit q i := by
          have hD := Anneal.NatBitwise.testBit_succ m i
          rw [hD]
        have hm1Bit : Nat.testBit (m - 1) (i + 1) = Nat.testBit q i := by
          have hShift : m - 1 = Nat.shiftLeft q 1 := by
            have hSl : Nat.shiftLeft q 1 = q * Nat.pow 2 1 :=
              Nat.shiftLeft_eq q 1
            have hP1 : Nat.pow 2 1 = 2 := rfl
            rw [hSl, hP1, Nat.mul_comm]
            exact hm1
          rw [hShift, testBit_shiftLeft]
          have hGe : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
          rw [decide_eq_true hGe, Bool.true_and, Nat.add_sub_cancel]
        rw [hmBit, hm1Bit, Bool.and_self] at hB
        exact hB
      have hmEq1 : m = 1 := by
        dsimp only [q] at hqZero
        rw [← hDivAdd, hqZero, Nat.mul_zero, Nat.zero_add]
      exact ⟨0, hmEq1⟩

private theorem uex_isPow2_imp_exists (n : Nat) (hPos : 0 < n)
    (hLand : Nat.land n (n - 1) = 0) : ∃ k : Nat, n = Nat.pow 2 k :=
  uex_isPow2_imp_exists_aux n n (Nat.le_refl n) hPos hLand

/-- Exact bit-trick equivalence for `uN::is_power_of_two`:
`x ≠ 0 ∧ (x & (x - 1)) = 0 ↔ ∃ k, x = 2^k`. -/
theorem specUintIsPowerOfTwo_iff_pow2 (x : Nat) :
    specUintIsPowerOfTwo x = true ↔ ∃ k : Nat, x = Nat.pow 2 k := by
  unfold specUintIsPowerOfTwo
  constructor
  · intro h
    have hPos : 0 < x := by
      cases Nat.eq_zero_or_pos x with
      | inl hx0 => rw [hx0] at h; cases h
      | inr hxPos => exact hxPos
    have hLand : Nat.land x (x - 1) = 0 := by
      have hB : Nat.beq (Nat.land x (x - 1)) 0 = true := by
        cases h0 : Nat.beq x 0 with
        | true => rw [h0] at h; cases h
        | false => rw [h0] at h; exact h
      exact nat_eq_of_beq hB
    exact uex_isPow2_imp_exists x hPos hLand
  · intro hEx
    cases hEx with
    | intro k hk =>
      rw [hk]
      have hPos : 0 < Nat.pow 2 k := Nat.two_pow_pos k
      have hNe : Nat.beq (Nat.pow 2 k) 0 = false := by
        cases hB : Nat.beq (Nat.pow 2 k) 0 with
        | false => rfl
        | true => exact False.elim (Nat.ne_of_gt hPos (nat_eq_of_beq hB))
      rw [hNe, uex_pow2_land_pred_zero k]
      rfl

/-- Soundness of `uN::checked_next_multiple_of`: when returning `some res`,
`0 < rhs`, `rhs ∣ res`, `lhs ≤ res < lhs + rhs`, and `res < uintMod w`. -/
theorem specUintCheckedNextMultipleOf_bounds {w : IntWidth}
    {lhs rhs res : Nat}
    (h : specUintCheckedNextMultipleOf w lhs rhs = some res) :
    0 < rhs ∧ Nat.mod res rhs = 0 ∧ lhs ≤ res ∧ res < lhs + rhs ∧
      res < uintMod w := by
  unfold specUintCheckedNextMultipleOf at h
  cases hZero : Nat.beq rhs 0 with
  | true => rw [ite_bool_true hZero] at h; cases h
  | false =>
    rw [ite_bool_false hZero] at h
    dsimp only at h
    have hrPos : 0 < rhs :=
      Nat.pos_of_ne_zero (fun hc => by rw [hc] at hZero; cases hZero)
    cases hMod0 : Nat.beq (Nat.mod lhs rhs) 0 with
    | true =>
      rw [ite_bool_true hMod0] at h
      have hModEq : Nat.mod lhs rhs = 0 := nat_eq_of_beq hMod0
      cases hLt : Nat.blt (lhs + 0) (uintMod w) with
      | true =>
        rw [ite_bool_true hLt] at h
        injection h with hEq
        rw [← hEq, Nat.add_zero]
        exact ⟨hrPos, hModEq, Nat.le_refl lhs,
          Nat.lt_add_of_pos_right hrPos, (nat_blt_iff _ _).1 hLt⟩
      | false => rw [ite_bool_false hLt] at h; cases h
    | false =>
      rw [ite_bool_false hMod0] at h
      have hModNe : Nat.mod lhs rhs ≠ 0 :=
        fun hc => by rw [hc] at hMod0; cases hMod0
      have hModLt := nat_mod_lt lhs hrPos
      cases hLt : Nat.blt (lhs + (rhs - Nat.mod lhs rhs)) (uintMod w) with
      | true =>
        rw [ite_bool_true hLt] at h
        injection h with hEq
        have hResLt : lhs + (rhs - Nat.mod lhs rhs) < uintMod w :=
          (nat_blt_iff _ _).1 hLt
        have hModRes :
            Nat.mod (lhs + (rhs - Nat.mod lhs rhs)) rhs = 0 := by
          have hDiv := nat_div_add_mod lhs rhs
          have hSub : rhs - Nat.mod lhs rhs + Nat.mod lhs rhs = rhs :=
            Nat.sub_add_cancel (Nat.le_of_lt hModLt)
          have hSum :
              lhs + (rhs - Nat.mod lhs rhs) =
                rhs * Nat.div lhs rhs + rhs := by
            have hStep :
                (rhs * Nat.div lhs rhs + Nat.mod lhs rhs) +
                    (rhs - Nat.mod lhs rhs) =
                  rhs * Nat.div lhs rhs + rhs := by
              rw [Nat.add_assoc, Nat.add_comm (Nat.mod lhs rhs) _, hSub]
            rw [hDiv] at hStep
            exact hStep
          rw [hSum]
          have hMul : rhs * Nat.div lhs rhs + rhs =
              rhs * (Nat.div lhs rhs + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          rw [hMul, Nat.mul_comm, nat_mul_mod_left]
        have hPadLt : rhs - Nat.mod lhs rhs < rhs :=
          Nat.sub_lt hrPos (Nat.pos_of_ne_zero hModNe)
        rw [← hEq]
        exact ⟨hrPos, hModRes, Nat.le_add_right lhs _,
          Nat.add_lt_add_left hPadLt lhs, hResLt⟩
      | false => rw [ite_bool_false hLt] at h; cases h

/-! ## 2. Zero-`CoreCallOp` Profile v2 MIR Constructors -/

@[expose] noncomputable def uexConst (w : IntWidth) (n : Nat) : Operand :=
  .constant { ty := .int w false, lit := .scalar (BitVec.ofNat 128 n) }

@[expose] noncomputable def uexU32Const (n : Nat) : Operand :=
  .constant { ty := .int .i32 false, lit := .scalar (BitVec.ofNat 128 n) }

/-- Profile v2 MIR constructor for `uN::abs_diff`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : uN`, `_3 : bool`. -/
@[expose] noncomputable def uintAbsDiffBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::unsigned_extras::abs_diff"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false, .bool]
    basicBlocks := [
      -- bb0: _3 = (_1 < _2); switchInt(_3) -> [1: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .lt (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } }
      -- bb1: _0 = _2 - _1; return
      , { statements := [
            .assign ⟨0, []⟩ (.binaryOp .sub (.copy ⟨2, []⟩) (.copy ⟨1, []⟩))
          ]
          terminator := .return_ }
      -- bb2: _0 = _1 - _2; return
      , { statements := [
            .assign ⟨0, []⟩ (.binaryOp .sub (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
          ]
          terminator := .return_ }
    ] }

/-- Straight-line Profile v2 MIR constructor for `uN::midpoint`.
Locals: `_0 : uN`, `_1 : uN`, `_2 : uN`, `_3 : uN`, `_4 : uN`, `_5 : uN`. -/
@[expose] noncomputable def uintMidpointBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::unsigned_extras::midpoint"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false,
      .int w false, .int w false, .int w false]
    basicBlocks := [
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
          .assign ⟨4, []⟩ (.binaryOp .bitXor (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
          .assign ⟨5, []⟩ (.binaryOp .shr (.copy ⟨4, []⟩) (uexU32Const 1)),
          .assign ⟨0, []⟩ (.binaryOp .add (.copy ⟨3, []⟩) (.copy ⟨5, []⟩))
        ]
        terminator := .return_ }
    ] }

/-- Profile v2 MIR constructor for `uN::is_power_of_two`.
Locals: `_0 : bool`, `_1 : uN`, `_2 : bool`, `_3 : uN`, `_4 : uN`. -/
@[expose] noncomputable def uintIsPowerOfTwoBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::unsigned_extras::is_power_of_two"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .int w false, .bool, .int w false, .int w false]
    basicBlocks := [
      -- bb0: _2 = (_1 != 0); switchInt(_2) -> [1: bb1, _: bb2]
      { statements := [
          .assign ⟨2, []⟩ (.binaryOp .ne (.copy ⟨1, []⟩) (uexConst w 0))
        ]
        terminator := .switchInt (.copy ⟨2, []⟩)
          { branches := [(1, 1)], otherwise := 2 } }
      -- bb1: _3 = _1 - 1; _4 = _1 & _3; _0 = (_4 == 0); return
      , { statements := [
            .assign ⟨3, []⟩ (.binaryOp .sub (.copy ⟨1, []⟩) (uexConst w 1)),
            .assign ⟨4, []⟩ (.binaryOp .bitAnd (.copy ⟨1, []⟩) (.copy ⟨3, []⟩)),
            .assign ⟨0, []⟩ (.binaryOp .eq (.copy ⟨4, []⟩) (uexConst w 0))
          ]
          terminator := .return_ }
      -- bb2: _0 = false; return
      , { statements := [
            .assign ⟨0, []⟩
              (.use (.constant
                { ty := .bool, lit := .scalar (BitVec.ofNat 128 0) }))
          ]
          terminator := .return_ }
    ] }

/-- Profile v2 MIR constructor for `uN::checked_next_multiple_of`.
Locals: `_0 : Option<uN>`, `_1 : uN` (lhs), `_2 : uN` (rhs),
`_3 : bool` (rhs == 0), `_4 : uN` (r = lhs % rhs), `_5 : bool` (r == 0),
`_6 : uN` (pad = rhs - r), `_7 : uN` (room = MAX - lhs),
`_8 : bool` (room < pad), `_9 : uN` (lhs + pad). -/
@[expose] noncomputable def uintCheckedNextMultipleOfBody
    (w : IntWidth) : Body :=
  { identity :=
      "anneal::stdlib_model::unsigned_extras::checked_next_multiple_of"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.option (.int w false), .int w false, .int w false, .bool,
      .int w false, .bool, .int w false, .int w false, .bool, .int w false]
    basicBlocks := [
      -- bb0: _3 = (_2 == 0); switchInt(_3) -> [0: bb1, _: bb2]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .eq (.copy ⟨2, []⟩) (uexConst w 0))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(0, 1)], otherwise := 2 } }
      -- bb1: _4 = _1 % _2; _5 = (_4 == 0); switchInt(_5) -> [1: bb3, _: bb4]
      , { statements := [
            .assign ⟨4, []⟩ (.binaryOp .rem (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
            .assign ⟨5, []⟩ (.binaryOp .eq (.copy ⟨4, []⟩) (uexConst w 0))
          ]
          terminator := .switchInt (.copy ⟨5, []⟩)
            { branches := [(1, 3)], otherwise := 4 } }
      -- bb2: _0 = None; return
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 0 (.int w false) none)
          ]
          terminator := .return_ }
      -- bb3: _0 = Some(_1); return
      , { statements := [
            .assign ⟨0, []⟩ (.aggregateOption 1 (.int w false)
              (some (.copy ⟨1, []⟩)))
          ]
          terminator := .return_ }
      -- bb4: _6 = _2 - _4; _7 = MAX - _1; _8 = _7 < _6;
      -- switchInt(_8) -> [0: bb5, _: bb2]
      , { statements := [
            .assign ⟨6, []⟩ (.binaryOp .sub (.copy ⟨2, []⟩) (.copy ⟨4, []⟩)),
            .assign ⟨7, []⟩
              (.binaryOp .sub (uexConst w (uintMax w)) (.copy ⟨1, []⟩)),
            .assign ⟨8, []⟩ (.binaryOp .lt (.copy ⟨7, []⟩) (.copy ⟨6, []⟩))
          ]
          terminator := .switchInt (.copy ⟨8, []⟩)
            { branches := [(0, 5)], otherwise := 2 } }
      -- bb5: _9 = _1 + _6; _0 = Some(_9); return
      , { statements := [
            .assign ⟨9, []⟩ (.binaryOp .add (.copy ⟨1, []⟩) (.copy ⟨6, []⟩)),
            .assign ⟨0, []⟩ (.aggregateOption 1 (.int w false)
              (some (.copy ⟨9, []⟩)))
          ]
          terminator := .return_ }
    ] }

/-! ## 3. Width-Parametric Evaluation Bridges (All 6 `IntWidth`s) -/

private theorem uex_bv_toNat_eq_uintVal {w : IntWidth} {sv : ScalarVal}
    (hW : sv.width = w) (hWf : sv.wf = true) :
    sv.bits.toNat = uintVal sv ∧ sv.bits.toNat < uintMod w := by
  have hTrunc : truncateBits w sv.bits = sv.bits := by
    rw [← hW]; exact eq_of_beq hWf
  have hVal : sv.bits.toNat = uintVal sv := by
    unfold uintVal; rw [hW, hTrunc]
  rw [hVal]
  exact ⟨rfl, by rw [← hW]; exact uintVal_lt_uintMod sv⟩

private theorem uex_bvOfInt_ofNat (n : Nat) :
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

private theorem uex_same_uint_guard_false (w : IntWidth) :
    (!(IntWidth.beq w w && (false == false))) = false := by
  rw [stdlib_intWidth_beq_refl w]; rfl

private theorem uex_evalBinOp_lt {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true)
    (hbW : b.width = w) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp .lt (.scalar a) (.scalar b) =
      .ok (.bool (Nat.blt (uintVal a) (uintVal b))) := by
  let ⟨haN, haLt⟩ := uex_bv_toNat_eq_uintVal haW haWf
  let ⟨hbN, hbLt⟩ := uex_bv_toNat_eq_uintVal hbW hbWf
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haN haLt hbW hbS hbN hbLt
      subst wa; subst wb; subst sa; subst sb
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.lt.isShift) rfl,
          ite_bool_false (uex_same_uint_guard_false w),
          decodeScalar_unsigned_of_lt haLt, decodeScalar_unsigned_of_lt hbLt,
          haN, hbN]
      cases hBlt :
          Nat.blt (uintVal ⟨w, false, ba⟩) (uintVal ⟨w, false, bb⟩) with
      | true =>
        have hLt := (nat_blt_iff _ _).1 hBlt
        exact congrArg (fun x => Except.ok (Val.bool x))
          (decide_eq_true ((int_ofNat_lt_iff _ _).2 hLt))
      | false =>
        have hNot : ¬ (uintVal ⟨w, false, ba⟩ < uintVal ⟨w, false, bb⟩) :=
          fun hc => by rw [Nat.blt_eq.mpr hc] at hBlt; cases hBlt
        exact congrArg (fun x => Except.ok (Val.bool x))
          (decide_eq_false (fun hc => hNot ((int_ofNat_lt_iff _ _).1 hc)))

private theorem uex_evalBinOp_eq_ne_const {w : IntWidth} {op : BinOp}
    (hOp : op = .eq ∨ op = .ne) {a : ScalarVal} (c : Nat) (hc : c < uintMod w)
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true) :
    evalBinOp op (.scalar a)
        (.scalar ⟨w, false, BitVec.ofNat 128 c⟩) =
      .ok (.bool (match op with
        | .eq => Nat.beq (uintVal a) c
        | _ => !Nat.beq (uintVal a) c)) := by
  let ⟨haN, haLt⟩ := uex_bv_toNat_eq_uintVal haW haWf
  have hc128 : c < Nat.pow 2 128 := Nat.lt_of_lt_of_le hc (uintMod_le_pow128 w)
  have hcToNat : (BitVec.ofNat 128 c).toNat = c := nat_mod_eq_of_lt hc128
  have hcLt : (BitVec.ofNat 128 c).toNat < uintMod w := by
    rw [hcToNat]; exact hc
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS haN haLt
    subst wa; subst sa
    cases hOp with
    | inl hE =>
      subst hE
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.eq.isShift) rfl,
          ite_bool_false (uex_same_uint_guard_false w),
          decodeScalar_unsigned_of_lt haLt, decodeScalar_unsigned_of_lt hcLt,
          hcToNat, haN]
      cases hB : Nat.beq (uintVal ⟨w, false, ba⟩) c with
      | true =>
        rw [nat_eq_of_beq hB]
        exact congrArg (fun x => Except.ok (Val.bool x)) (decide_eq_true rfl)
      | false =>
        have hNe : Int.ofNat (uintVal ⟨w, false, ba⟩) ≠ Int.ofNat c :=
          fun hI => by rw [Int.ofNat.inj hI, nat_beq_refl] at hB; cases hB
        exact congrArg (fun x => Except.ok (Val.bool x)) (decide_eq_false hNe)
    | inr hN =>
      subst hN
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.ne.isShift) rfl,
          ite_bool_false (uex_same_uint_guard_false w),
          decodeScalar_unsigned_of_lt haLt, decodeScalar_unsigned_of_lt hcLt,
          hcToNat, haN]
      cases hB : Nat.beq (uintVal ⟨w, false, ba⟩) c with
      | true =>
        rw [nat_eq_of_beq hB]
        exact congrArg (fun x => Except.ok (Val.bool (!x))) (decide_eq_true rfl)
      | false =>
        have hNe : Int.ofNat (uintVal ⟨w, false, ba⟩) ≠ Int.ofNat c :=
          fun hI => by rw [Int.ofNat.inj hI, nat_beq_refl] at hB; cases hB
        exact congrArg (fun x => Except.ok (Val.bool x)) (decide_eq_true hNe)

private theorem uex_evalBinOp_add {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true)
    (hbW : b.width = w) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp .add (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (uintVal a + uintVal b))) := by
  let ⟨haN, haLt⟩ := uex_bv_toNat_eq_uintVal haW haWf
  let ⟨hbN, hbLt⟩ := uex_bv_toNat_eq_uintVal hbW hbWf
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haN haLt hbW hbS hbN hbLt
      subst wa; subst wb; subst sa; subst sb
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.add.isShift) rfl,
          ite_bool_false (uex_same_uint_guard_false w),
          decodeScalar_unsigned_of_lt haLt, decodeScalar_unsigned_of_lt hbLt]
      dsimp only [evalArithOp]
      rw [ite_bool_false (b := (false && _)) rfl,
          ite_bool_false (b := (false && false && _)) rfl]
      have hAddInt : Int.ofNat ba.toNat + Int.ofNat bb.toNat =
          Int.ofNat (ba.toNat + bb.toNat) := rfl
      rw [hAddInt, truncateScalar_unsigned_eq]
      unfold BinOp.isUnchecked BinOp.isOverflowing
      dsimp only
      rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc)]
      dsimp only [mkUint]
      rw [uex_bvOfInt_ofNat, haN, hbN]

private theorem uex_evalBinOp_sub_of_le {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true)
    (hbW : b.width = w) (hbS : b.signed = false) (hbWf : b.wf = true)
    (hLe : uintVal b ≤ uintVal a) :
    evalBinOp .sub (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (uintVal a - uintVal b))) := by
  let ⟨haN, haLt⟩ := uex_bv_toNat_eq_uintVal haW haWf
  let ⟨hbN, hbLt⟩ := uex_bv_toNat_eq_uintVal hbW hbWf
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haN haLt hbW hbS hbN hbLt hLe
      subst wa; subst wb; subst sa; subst sb
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.sub.isShift) rfl,
          ite_bool_false (uex_same_uint_guard_false w),
          decodeScalar_unsigned_of_lt haLt, decodeScalar_unsigned_of_lt hbLt]
      dsimp only [evalArithOp]
      rw [ite_bool_false (b := (false && _)) rfl,
          ite_bool_false (b := (false && false && _)) rfl, haN, hbN]
      have hSubInt :
          Int.ofNat (uintVal ⟨w, false, ba⟩) -
              Int.ofNat (uintVal ⟨w, false, bb⟩) =
            Int.ofNat (uintVal ⟨w, false, ba⟩ - uintVal ⟨w, false, bb⟩) :=
        int_ofNat_sub_of_le hLe
      rw [hSubInt, truncateScalar_unsigned_eq]
      unfold BinOp.isUnchecked BinOp.isOverflowing
      dsimp only
      rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc)]
      dsimp only [mkUint]
      rw [uex_bvOfInt_ofNat]

private theorem uex_evalBinOp_bitAnd_bitXor {w : IntWidth} {op : BinOp}
    (hOp : op = .bitAnd ∨ op = .bitXor) {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true)
    (hbW : b.width = w) (hbS : b.signed = false) (hbWf : b.wf = true) :
    evalBinOp op (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (match op with
        | .bitAnd => Nat.land (uintVal a) (uintVal b)
        | _ => Nat.xor (uintVal a) (uintVal b)))) := by
  let ⟨haN, _⟩ := uex_bv_toNat_eq_uintVal haW haWf
  let ⟨hbN, _⟩ := uex_bv_toNat_eq_uintVal hbW hbWf
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haN hbW hbS hbN
      subst wa; subst wb; subst sa; subst sb
      have hTa : (truncateBits w ba).toNat = uintVal ⟨w, false, ba⟩ := by
        rw [eq_of_beq haWf, haN]
      have hTb : (truncateBits w bb).toNat = uintVal ⟨w, false, bb⟩ := by
        rw [eq_of_beq hbWf, hbN]
      cases hOp with
      | inl hAnd =>
        subst hAnd; dsimp only [evalBinOp]
        rw [ite_bool_false (b := BinOp.bitAnd.isShift) rfl,
            ite_bool_false (uex_same_uint_guard_false w)]
        dsimp only [bvAnd, mkUint]
        rw [hTa, hTb]
      | inr hXor =>
        subst hXor; dsimp only [evalBinOp]
        rw [ite_bool_false (b := BinOp.bitXor.isShift) rfl,
            ite_bool_false (uex_same_uint_guard_false w)]
        dsimp only [bvXor, mkUint]
        rw [hTa, hTb]

private theorem uex_evalBinOp_shr1 {w : IntWidth} {a : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true) :
    evalBinOp .shr (.scalar a) (.scalar ⟨.i32, false, BitVec.ofNat 128 1⟩) =
      .ok (.scalar (mkUint w (Nat.shiftRight (uintVal a) 1))) := by
  let ⟨haN, haLt⟩ := uex_bv_toNat_eq_uintVal haW haWf
  have h1Lt : (BitVec.ofNat 128 1).toNat < uintMod .i32 := by
    change Nat.mod 1 (Nat.pow 2 128) < Nat.pow 2 32; decide
  cases a with
  | mk wa sa ba =>
    dsimp only at haW haS haN haLt
    subst wa; subst sa
    dsimp only [evalBinOp]
    rw [ite_bool_true (b := BinOp.shr.isShift) rfl,
        decodeScalar_unsigned_of_lt haLt, decodeScalar_unsigned_of_lt h1Lt, haN]
    have h1Nat : (BitVec.ofNat 128 1).toNat = 1 := by decide
    rw [h1Nat]
    unfold evalShiftOp BinOp.isUnchecked
    dsimp only [intShiftRight]
    have hSh1 : (intEmod (Int.ofNat 1) (Int.ofNat w.bitWidth)).toNat = 1 := by
      cases w <;> rfl
    rw [hSh1, truncateScalar_unsigned_eq]
    dsimp only
    rw [bool_and_false_right, ite_false_of (fun hc => by cases hc)]
    dsimp only [mkUint]
    rw [uex_bvOfInt_ofNat]

private theorem uex_evalBinOp_rem_nonzero {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false) (haWf : a.wf = true)
    (hbW : b.width = w) (hbS : b.signed = false) (hbWf : b.wf = true)
    (hNe0 : Nat.beq (uintVal b) 0 = false) :
    evalBinOp .rem (.scalar a) (.scalar b) =
      .ok (.scalar (mkUint w (Nat.mod (uintVal a) (uintVal b)))) := by
  let ⟨haN, haLt⟩ := uex_bv_toNat_eq_uintVal haW haWf
  let ⟨hbN, hbLt⟩ := uex_bv_toNat_eq_uintVal hbW hbWf
  have hBNe : Int.ofNat (uintVal b) ≠ (0 : Int) :=
    fun hc => by rw [Int.ofNat.inj hc] at hNe0; cases hNe0
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS haN haLt hbW hbS hbN hbLt
      subst wa; subst wb; subst sa; subst sb
      dsimp only [evalBinOp]
      rw [ite_bool_false (b := BinOp.rem.isShift) rfl,
          ite_bool_false (uex_same_uint_guard_false w),
          decodeScalar_unsigned_of_lt haLt, decodeScalar_unsigned_of_lt hbLt,
          haN, hbN]
      dsimp only [evalArithOp]
      have hG0 : (true && (Int.ofNat (uintVal ⟨w, false, bb⟩) == 0)) =
          false := by
        change (true && decide (Int.ofNat (uintVal ⟨w, false, bb⟩) = 0)) =
          false
        rw [decide_eq_false hBNe]; rfl
      rw [ite_bool_false hG0, ite_bool_false (b := (false && true && _)) rfl]
      have hTmod :
          intTmod (Int.ofNat (uintVal ⟨w, false, ba⟩))
            (Int.ofNat (uintVal ⟨w, false, bb⟩)) =
            Int.ofNat (Nat.mod (uintVal ⟨w, false, ba⟩)
              (uintVal ⟨w, false, bb⟩)) :=
        rfl
      rw [hTmod, truncateScalar_unsigned_eq]
      unfold BinOp.isUnchecked BinOp.isOverflowing
      dsimp only
      rw [bool_and_false_right, ite_false_of (fun hc => by cases hc),
          ite_false_of (fun hc => by cases hc)]
      dsimp only [mkUint]
      rw [uex_bvOfInt_ofNat]

private theorem uex_const_ok (locals : List LocalSlot) (cm : CallerMemory)
    (w : IntWidth) (c : Nat) (hc : c < uintMod w) (locs : List MirTy) :
    evalPrimitiveOperandV2 locs locals (entryMemoryWithCaller cm)
        (uexConst w c) =
      .ok (.scalar ⟨w, false, BitVec.ofNat 128 c⟩,
        locals, entryMemoryWithCaller cm) := by
  have hTr : truncateBits w (BitVec.ofNat 128 c) = BitVec.ofNat 128 c :=
    stdlib_truncateBits_ofNat_of_lt hc
  have hBne : (truncateBits w (BitVec.ofNat 128 c) != BitVec.ofNat 128 c) =
      false := by
    rw [hTr, bne_self_eq_false]
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit uexConst
  dsimp only
  rw [hBne, ite_bool_false rfl, hTr]
  rfl

private theorem uex_u32_one_ok (locals : List LocalSlot) (cm : CallerMemory)
    (locs : List MirTy) :
    evalPrimitiveOperandV2 locs locals (entryMemoryWithCaller cm)
        (uexU32Const 1) =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 1⟩,
        locals, entryMemoryWithCaller cm) := by
  have h1Lt : (1 : Nat) < uintMod .i32 := by
    change 1 < Nat.pow 2 32; decide
  have hTr := stdlib_truncateBits_ofNat_of_lt h1Lt
  have hBne : (truncateBits .i32 (BitVec.ofNat 128 1) !=
      BitVec.ofNat 128 1) = false := by
    rw [hTr, bne_self_eq_false]
  unfold evalPrimitiveOperandV2 evalOperandToSlotV2 evalConstLit uexU32Const
  dsimp only
  rw [hBne, ite_bool_false rfl, hTr]
  rfl

/-! ## 4. Operational Profile v2 Execution Theorems (All 6 Widths) -/

/-- `uN::abs_diff` executes cleanly across all 6 integer widths, returning
`specUintAbsDiff (uintVal a) (uintVal b)` without overflow. -/
theorem uintAbsDiff_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintAbsDiffBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintAbsDiff (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int w false] = true := by
    change (checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int w false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (uintAbsDiffBody w))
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
  let ltFlag := Nat.blt (uintVal a) (uintVal b)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.bool ltFlag))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (uex_evalBinOp_lt haW haS haWf hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  unfold specUintAbsDiff
  cases hLt : Nat.blt (uintVal a) (uintVal b) with
  | true =>
    have hALeB : uintVal a ≤ uintVal b :=
      Nat.le_of_lt ((nat_blt_iff _ _).1 hLt)
    let resSv := mkUint w (uintVal b - uintVal a)
    have hResChk := checkValV2_mkUint w (uintVal b - uintVal a)
    dsimp only [ltFlag]
    rw [hLt]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (uex_evalBinOp_sub_of_le hbW hbS hbWf haW haS haWf hALeB))
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    have hBLeA : uintVal b ≤ uintVal a :=
      Nat.not_lt.mp (fun hc => by rw [Nat.blt_eq.mpr hc] at hLt; cases hLt)
    let resSv := mkUint w (uintVal a - uintVal b)
    have hResChk := checkValV2_mkUint w (uintVal a - uintVal b)
    dsimp only [ltFlag]
    rw [hLt]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl
        (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (uex_evalBinOp_sub_of_le haW haS haWf hbW hbS hbWf hBLeA))
        (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `uN::midpoint` executes cleanly across all 6 integer widths, returning
`mkUint w (specUintMidpoint (uintVal a) (uintVal b))` without overflow. -/
theorem uintMidpoint_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintMidpointBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specUintMidpoint (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int w false] = true := by
    change (checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int w false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (uintMidpointBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none,
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let andNat := Nat.land (uintVal a) (uintVal b)
  let andSv := mkUint w andNat
  have hAndChk := checkValV2_mkUint w andNat
  have hAndLt : andNat < uintMod w := by
    dsimp only [andNat]
    exact Nat.lt_of_le_of_lt (land_le_left _ _)
      (by rw [← haW]; exact uintVal_lt_uintMod a)
  have hAndVal : uintVal andSv = andNat := by
    rw [uintVal_mkUint]; exact nat_mod_eq_of_lt hAndLt
  let xorNat := Nat.xor (uintVal a) (uintVal b)
  let xorSv := mkUint w xorNat
  have hXorChk := checkValV2_mkUint w xorNat
  have hXorLt : xorNat < uintMod w := by
    have hModPow : uintMod w = Nat.pow 2 w.bitWidth := by cases w <;> rfl
    have haM : uintVal a < Nat.pow 2 w.bitWidth := by
      rw [← hModPow, ← haW]; exact uintVal_lt_uintMod a
    have hbM : uintVal b < Nat.pow 2 w.bitWidth := by
      rw [← hModPow, ← hbW]; exact uintVal_lt_uintMod b
    rw [hModPow]
    exact xor_lt_two_pow haM hbM
  have hXorVal : uintVal xorSv = xorNat := by
    rw [uintVal_mkUint]; exact nat_mod_eq_of_lt hXorLt
  let shrNat := Nat.shiftRight xorNat 1
  let shrSv := mkUint w shrNat
  have hShrChk := checkValV2_mkUint w shrNat
  have hShrLt : shrNat < uintMod w := by
    dsimp only [shrNat]
    have hSr : Nat.shiftRight xorNat 1 = Nat.div xorNat (Nat.pow 2 1) :=
      Nat.shiftRight_eq_div_pow xorNat 1
    have hP1 : Nat.pow 2 1 = 2 := rfl
    rw [hSr, hP1]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self xorNat 2) hXorLt
  have hShrVal : uintVal shrSv = shrNat := by
    rw [uintVal_mkUint]; exact nat_mod_eq_of_lt hShrLt
  let resSv := mkUint w (andNat + shrNat)
  have hResChk := checkValV2_mkUint w (andNat + shrNat)
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar andSv)),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (uex_evalBinOp_bitAnd_bitXor (Or.inl rfl)
          haW haS haWf hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm hAndChk rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar andSv)),
     .immediate (some (.scalar xorSv)), .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (uex_evalBinOp_bitAnd_bitXor (Or.inr rfl)
          haW haS haWf hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm hXorChk rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 3
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar andSv)),
     .immediate (some (.scalar xorSv)), .immediate (some (.scalar shrSv))])
  · have hShr := uex_evalBinOp_shr1 (w := w) (a := xorSv) rfl rfl
      (checkVal_uint_elim hXorChk).2.2
    rw [hXorVal] at hShr
    exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (uex_u32_one_ok _ _ _)
        hShr)
      (stdlib_writePlaceDestV2_local_imm hShrChk rfl rfl)
      rfl
  apply runsV2_step (s' := stdlibState cm 0 4
    [.immediate (some (.scalar resSv)), .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.scalar andSv)),
     .immediate (some (.scalar xorSv)), .immediate (some (.scalar shrSv))])
  · have hAdd := uex_evalBinOp_add (w := w) (a := andSv) (b := shrSv) rfl rfl
      (checkVal_uint_elim hAndChk).2.2 rfl rfl (checkVal_uint_elim hShrChk).2.2
    rw [hAndVal, hShrVal] at hAdd
    exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        hAdd)
      (stdlib_writePlaceDestV2_local_imm hResChk rfl rfl)
      rfl
  apply runsV2_done (out := .returned ⟨.scalar resSv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by cases w <;> rfl)
  · rfl

/-- `uN::is_power_of_two` executes cleanly across all 6 integer widths. -/
theorem uintIsPowerOfTwo_exec (w : IntWidth) (cm : CallerMemory)
    (a : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true) :
    PureStdlibResultV2 (uintIsPowerOfTwoBody w)
      { args := [.scalar a], callerMem := cm }
      (.bool (specUintIsPowerOfTwo (uintVal a))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  have hChkArgs : checkArgsMatchV2 [.scalar a] [.int w false] = true := by
    change (checkVal (.scalar a) (.int w false) && true) = true
    rw [hA]; rfl
  have hInit : initStateV2 (stdlibProg (uintIsPowerOfTwoBody w))
      { args := [.scalar a], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate none, .immediate none, .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  let neZero := !Nat.beq (uintVal a) 0
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.bool neZero)), .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (uex_const_ok _ _ w 0 (uintMod_pos w) _)
        (uex_evalBinOp_eq_ne_const (Or.inr rfl) 0 (uintMod_pos w)
          haW haS haWf))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  unfold specUintIsPowerOfTwo
  cases hZ : Nat.beq (uintVal a) 0 with
  | true =>
    dsimp only [neZero]
    rw [hZ, Bool.not_true, Bool.false_and]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.bool false)), .immediate (some (.scalar a)),
       .immediate (some (.bool false)), .immediate none, .immediate none])
    · have hBoolF :
          evalOperandToSlotV2 (uintIsPowerOfTwoBody w).locals
            [.immediate none, .immediate (some (.scalar a)),
             .immediate (some (.bool false)), .immediate none,
             .immediate none]
            (entryMemoryWithCaller cm)
            (.constant { ty := .bool, lit := .scalar (BitVec.ofNat 128 0) }) =
          .ok (.bool, some (.bool false),
            [.immediate none, .immediate (some (.scalar a)),
             .immediate (some (.bool false)), .immediate none,
             .immediate none],
            entryMemoryWithCaller cm) := by
        have hTr : truncateBits .i8 (BitVec.ofNat 128 0) =
            BitVec.ofNat 128 0 := by decide
        have hNe : (truncateBits .i8 (BitVec.ofNat 128 0) !=
            BitVec.ofNat 128 0) = false := by decide
        unfold evalOperandToSlotV2 evalConstLit
        dsimp only
        rw [hNe, ite_bool_false rfl, hTr]
        rfl
      exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.bool false)), .immediate none,
                .immediate none])
        (v := .bool false)
        rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok hBoolF rfl)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl) rfl
    apply runsV2_done (out := .returned ⟨.bool false, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | false =>
    have h1Le : 1 ≤ uintVal a :=
      Nat.pos_of_ne_zero (fun hc => by rw [hc] at hZ; cases hZ)
    have h1Lt : (1 : Nat) < uintMod w := by
      cases w <;> change 1 < Nat.pow 2 _ <;> decide
    let predNat := uintVal a - 1
    let predSv := mkUint w predNat
    have hPredChk := checkValV2_mkUint w predNat
    have hPredLt : predNat < uintMod w :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ 1)
        (by rw [← haW]; exact uintVal_lt_uintMod a)
    have hPredVal : uintVal predSv = predNat := by
      rw [uintVal_mkUint]; exact nat_mod_eq_of_lt hPredLt
    let landNat := Nat.land (uintVal a) predNat
    let landSv := mkUint w landNat
    have hLandChk := checkValV2_mkUint w landNat
    have hLandLt : landNat < uintMod w :=
      Nat.lt_of_le_of_lt (land_le_left _ _)
        (by rw [← haW]; exact uintVal_lt_uintMod a)
    have hLandVal : uintVal landSv = landNat := by
      rw [uintVal_mkUint]; exact nat_mod_eq_of_lt hLandLt
    dsimp only [neZero]
    rw [hZ, Bool.not_false, Bool.true_and]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate (some (.scalar predSv)),
       .immediate none])
    · have h1Wf : (mkUint w 1).wf = true :=
        (checkVal_uint_elim (checkValV2_mkUint w 1)).2.2
      have hSub := uex_evalBinOp_sub_of_le haW haS haWf rfl rfl h1Wf
        (by rw [uintVal_mkUint, nat_mod_eq_of_lt h1Lt]; exact h1Le)
      rw [uintVal_mkUint, nat_mod_eq_of_lt h1Lt] at hSub
      have hSub' : evalBinOp .sub (.scalar a)
          (.scalar ⟨w, false, BitVec.ofNat 128 1⟩) = .ok (.scalar predSv) := by
        have hTr := stdlib_truncateBits_ofNat_of_lt h1Lt
        dsimp only [mkUint] at hSub
        rw [hTr] at hSub
        exact hSub
      exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (uex_const_ok _ _ w 1 h1Lt _)
          hSub')
        (stdlib_writePlaceDestV2_local_imm hPredChk rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.bool true)), .immediate (some (.scalar predSv)),
       .immediate (some (.scalar landSv))])
    · have hAnd := uex_evalBinOp_bitAnd_bitXor (Or.inl rfl) (b := predSv)
        haW haS haWf rfl rfl (checkVal_uint_elim hPredChk).2.2
      rw [hPredVal] at hAnd
      exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hAnd)
        (stdlib_writePlaceDestV2_local_imm hLandChk rfl rfl)
        rfl
    apply runsV2_step (s' := stdlibState cm 1 3
      [.immediate (some (.bool (Nat.beq landNat 0))),
       .immediate (some (.scalar a)), .immediate (some (.bool true)),
       .immediate (some (.scalar predSv)), .immediate (some (.scalar landSv))])
    · have hEq := uex_evalBinOp_eq_ne_const (Or.inl rfl) (a := landSv) 0
        (uintMod_pos w) rfl rfl (checkVal_uint_elim hLandChk).2.2
      rw [hLandVal] at hEq
      exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (uex_const_ok _ _ w 0 (uintMod_pos w) _)
          hEq)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.bool (Nat.beq landNat 0), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

/-- `uN::checked_next_multiple_of` executes cleanly across all 6 integer
widths without arithmetic overflow or div-by-zero UB. -/
theorem uintCheckedNextMultipleOf_exec (w : IntWidth) (cm : CallerMemory)
    (a b : ScalarVal) (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (uintCheckedNextMultipleOfBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (uexOptUintVal w
        (specUintCheckedNextMultipleOf w (uintVal a) (uintVal b))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hChkArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int w false, .int w false] = true := by
    change (checkVal (.scalar a) (.int w false) &&
      (checkVal (.scalar b) (.int w false) && true)) = true
    rw [hA, hB]; rfl
  have hInit : initStateV2 (stdlibProg (uintCheckedNextMultipleOfBody w))
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate none, .immediate none,
         .immediate none, .immediate none, .immediate none, .immediate none,
         .immediate none]) :=
    stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibResultV2_of_runs hInit
  have hOptRefl : MirTy.beq (.option (.int w false))
      (.option (.int w false)) = true := by cases w <;> rfl
  let isZ := Nat.beq (uintVal b) 0
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)), .immediate (some (.bool isZ)),
     .immediate none, .immediate none, .immediate none, .immediate none,
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
        (stdlib_evalPrimitiveOperandV2_copy_local
          rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
        (uex_const_ok _ _ w 0 (uintMod_pos w) _)
        (uex_evalBinOp_eq_ne_const (Or.inl rfl) 0 (uintMod_pos w)
          hbW hbS hbWf))
      (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
      rfl
  unfold specUintCheckedNextMultipleOf
  cases hZ : Nat.beq (uintVal b) 0 with
  | true =>
    rw [ite_bool_true rfl]
    dsimp only [isZ]; rw [hZ]
    dsimp only [uexOptUintVal]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate none, .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.optionVal none)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true)),
       .immediate none, .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none])
    · exact stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate (some (.bool true)),
                .immediate none, .immediate none, .immediate none,
                .immediate none, .immediate none, .immediate none])
        (v := .optionVal none) rfl rfl rfl
        (stdlib_evalRvalueV2_aggregateOption_none_ok hOptRefl)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    apply runsV2_done (out := .returned ⟨.optionVal none, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    rw [ite_bool_false rfl]
    dsimp only [isZ]; rw [hZ]
    have hBPos : 0 < uintVal b :=
      Nat.pos_of_ne_zero (fun hc => by rw [hc] at hZ; cases hZ)
    let rNat := Nat.mod (uintVal a) (uintVal b)
    let rSv := mkUint w rNat
    have hRChk := checkValV2_mkUint w rNat
    have hRLtB : rNat < uintVal b := Nat.mod_lt (uintVal a) hBPos
    have hRLtW : rNat < uintMod w :=
      Nat.lt_trans hRLtB (by rw [← hbW]; exact uintVal_lt_uintMod b)
    have hRVal : uintVal rSv = rNat := by
      rw [uintVal_mkUint]; exact nat_mod_eq_of_lt hRLtW
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate none, .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate (some (.scalar rSv)), .immediate none, .immediate none,
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (uex_evalBinOp_rem_nonzero haW haS haWf hbW hbS hbWf hZ))
        (stdlib_writePlaceDestV2_local_imm hRChk rfl rfl)
        rfl
    let rIs0 := Nat.beq rNat 0
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false)),
       .immediate (some (.scalar rSv)), .immediate (some (.bool rIs0)),
       .immediate none, .immediate none, .immediate none, .immediate none])
    · have hEq0 := uex_evalBinOp_eq_ne_const (Or.inl rfl) (a := rSv) 0
        (uintMod_pos w) rfl rfl (checkVal_uint_elim hRChk).2.2
      rw [hRVal] at hEq0
      exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (uex_const_ok _ _ w 0 (uintMod_pos w) _)
          hEq0)
        (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
        rfl
    cases hMod0 : Nat.beq rNat 0 with
    | true =>
      dsimp only [rIs0]; rw [hMod0]
      have haLtW : uintVal a < uintMod w := by
        rw [← haW]; exact uintVal_lt_uintMod a
      have haBlt : Nat.blt (uintVal a + 0) (uintMod w) = true :=
        Nat.blt_eq.mpr (by rw [Nat.add_zero]; exact haLtW)
      rw [ite_bool_true rfl]
      rw [ite_bool_true haBlt]
      dsimp only [uexOptUintVal]
      have haMk : mkUint w (uintVal a + 0) = a := by
        dsimp only [mkUint]
        rw [Nat.add_zero]
        cases a with
        | mk wa sa ba =>
          dsimp only at haW haS
          subst wa; subst sa
          have hTr : truncateBits w ba = ba := eq_of_beq haWf
          have hBits :
              truncateBits w (BitVec.ofNat 128 (uintVal ⟨w, false, ba⟩)) =
                ba := by
            have haN : ba.toNat = uintVal ⟨w, false, ba⟩ := by
              unfold uintVal; rw [hTr]
            have hEqBv : BitVec.ofNat 128 (uintVal ⟨w, false, ba⟩) = ba := by
              apply bitVec_eq_of_toNat_eq
              rw [← haN]
              have h128 : uintVal ⟨w, false, ba⟩ < Nat.pow 2 128 :=
                Nat.lt_of_lt_of_le haLtW (uintMod_le_pow128 w)
              rw [haN]
              exact nat_mod_eq_of_lt h128
            rw [hEqBv, hTr]
          rw [hBits]
      rw [haMk]
      apply runsV2_step (s' := stdlibState cm 3 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.scalar rSv)), .immediate (some (.bool true)),
         .immediate none, .immediate none, .immediate none, .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 3 1
        [.immediate (some (.optionVal (some (.scalar a)))),
         .immediate (some (.scalar a)), .immediate (some (.scalar b)),
         .immediate (some (.bool false)), .immediate (some (.scalar rSv)),
         .immediate (some (.bool true)), .immediate none, .immediate none,
         .immediate none, .immediate none])
      · exact stdlib_assign_local_ok
          (l1 := [.immediate none, .immediate (some (.scalar a)),
                  .immediate (some (.scalar b)),
                  .immediate (some (.bool false)),
                  .immediate (some (.scalar rSv)),
                  .immediate (some (.bool true)),
                  .immediate none, .immediate none, .immediate none,
                  .immediate none])
          (v := .optionVal (some (.scalar a))) rfl rfl rfl
          (stdlib_evalRvalueV2_aggregateOption_some_ok hOptRefl
            (uex_evalOperandToSlotV2_copy_local rfl rfl
              (by cases w <;> rfl))
            (mirTy_int_beq_refl w false) hA)
          (stdlib_writePlaceDestV2_local_imm
            (checkValV2_option_some hA) rfl rfl)
          (by cases w <;> rfl)
      apply runsV2_done (out := .returned ⟨.optionVal (some (.scalar a)), cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl
    | false =>
      dsimp only [rIs0]; rw [hMod0, ite_bool_false rfl]
      let padNat := uintVal b - rNat
      let padSv := mkUint w padNat
      have hPadChk := checkValV2_mkUint w padNat
      have hPadLt : padNat < uintMod w :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (by rw [← hbW]; exact uintVal_lt_uintMod b)
      have hPadVal : uintVal padSv = padNat := by
        rw [uintVal_mkUint]; exact nat_mod_eq_of_lt hPadLt
      have hMaxLt : uintMax w < uintMod w :=
        Nat.sub_lt (uintMod_pos w) (by decide)
      let maxSv : ScalarVal := ⟨w, false, BitVec.ofNat 128 (uintMax w)⟩
      have hMaxChk : checkValV2 (.scalar maxSv) (.int w false) = true := by
        change checkVal (.scalar maxSv) (.int w false) = true
        exact checkVal_int_iff.mpr
          ⟨_, rfl, stdlib_truncateBits_ofNat_of_lt hMaxLt⟩
      have hMaxVal : uintVal maxSv = uintMax w := by
        unfold uintVal
        rw [stdlib_truncateBits_ofNat_of_lt hMaxLt]
        exact nat_mod_eq_of_lt (Nat.lt_of_lt_of_le hMaxLt (uintMod_le_pow128 w))
      have haLtW : uintVal a < uintMod w := by
        rw [← haW]; exact uintVal_lt_uintMod a
      have haLeMax : uintVal a ≤ uintMax w := by
        unfold uintMax; exact Nat.le_sub_one_of_lt haLtW
      let roomNat := uintMax w - uintVal a
      let roomSv := mkUint w roomNat
      have hRoomChk := checkValV2_mkUint w roomNat
      have hRoomLt : roomNat < uintMod w :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) hMaxLt
      have hRoomVal : uintVal roomSv = roomNat := by
        rw [uintVal_mkUint]; exact nat_mod_eq_of_lt hRoomLt
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.scalar rSv)), .immediate (some (.bool false)),
         .immediate none, .immediate none, .immediate none, .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 4 1
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.scalar rSv)), .immediate (some (.bool false)),
         .immediate (some (.scalar padSv)), .immediate none, .immediate none,
         .immediate none])
      · have hSub := uex_evalBinOp_sub_of_le (b := rSv) hbW hbS hbWf rfl rfl
          (checkVal_uint_elim hRChk).2.2
          (by rw [hRVal]; exact Nat.le_of_lt hRLtB)
        rw [hRVal] at hSub
        exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            hSub)
          (stdlib_writePlaceDestV2_local_imm hPadChk rfl rfl)
          rfl
      apply runsV2_step (s' := stdlibState cm 4 2
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.scalar rSv)), .immediate (some (.bool false)),
         .immediate (some (.scalar padSv)), .immediate (some (.scalar roomSv)),
         .immediate none, .immediate none])
      · have hSub := uex_evalBinOp_sub_of_le (a := maxSv) rfl rfl
          (checkVal_uint_elim hMaxChk).2.2 haW haS haWf
          (by rw [hMaxVal]; exact haLeMax)
        rw [hMaxVal] at hSub
        exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
            (uex_const_ok _ _ w (uintMax w) hMaxLt _)
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            hSub)
          (stdlib_writePlaceDestV2_local_imm hRoomChk rfl rfl)
          rfl
      let ovfFlag := Nat.blt roomNat padNat
      apply runsV2_step (s' := stdlibState cm 4 3
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b)), .immediate (some (.bool false)),
         .immediate (some (.scalar rSv)), .immediate (some (.bool false)),
         .immediate (some (.scalar padSv)), .immediate (some (.scalar roomSv)),
         .immediate (some (.bool ovfFlag)), .immediate none])
      · have hLtO := uex_evalBinOp_lt (a := roomSv) (b := padSv) rfl rfl
          (checkVal_uint_elim hRoomChk).2.2 rfl rfl
          (checkVal_uint_elim hPadChk).2.2
        rw [hRoomVal, hPadVal] at hLtO
        exact stdlib_assign_local_ok rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            hLtO)
          (stdlib_writePlaceDestV2_local_imm rfl rfl rfl)
          rfl
      have hEquiv : Nat.blt (uintVal a + padNat) (uintMod w) = !ovfFlag := by
        dsimp only [ovfFlag, roomNat]
        cases hO : Nat.blt (uintMax w - uintVal a) padNat with
        | true =>
          have hGt : uintMax w - uintVal a < padNat := (nat_blt_iff _ _).1 hO
          have hSumGt : uintMax w < uintVal a + padNat := by
            have hAdd := Nat.add_lt_add_left hGt (uintVal a)
            rw [Nat.add_sub_of_le haLeMax] at hAdd
            exact hAdd
          have hGeMod : uintMod w ≤ uintVal a + padNat := by
            have hSucc : uintMax w + 1 ≤ uintVal a + padNat := hSumGt
            have hEq : uintMax w + 1 = uintMod w :=
              Nat.sub_add_cancel (uintMod_pos w)
            rw [hEq] at hSucc
            exact hSucc
          cases hB : Nat.blt (uintVal a + padNat) (uintMod w) with
          | false => rfl
          | true =>
            exact False.elim
              (Nat.not_lt_of_ge hGeMod ((nat_blt_iff _ _).1 hB))
        | false =>
          have hLe : padNat ≤ uintMax w - uintVal a :=
            Nat.not_lt.mp (fun hc => by rw [Nat.blt_eq.mpr hc] at hO; cases hO)
          have hSumLe : uintVal a + padNat ≤ uintMax w := by
            have hAdd := Nat.add_le_add_left hLe (uintVal a)
            rw [Nat.add_sub_of_le haLeMax] at hAdd
            exact hAdd
          have hLtMod : uintVal a + padNat < uintMod w :=
            Nat.lt_of_le_of_lt hSumLe hMaxLt
          exact (nat_blt_iff _ _).2 hLtMod
      cases hO : Nat.blt roomNat padNat with
      | true =>
        have hFitF : Nat.blt (uintVal a + padNat) (uintMod w) = false := by
          rw [hEquiv]; dsimp only [ovfFlag]; rw [hO]; rfl
        rw [ite_bool_false hFitF]
        dsimp only [ovfFlag, uexOptUintVal]; rw [hO]
        apply runsV2_step (s' := stdlibState cm 2 0
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b)), .immediate (some (.bool false)),
           .immediate (some (.scalar rSv)), .immediate (some (.bool false)),
           .immediate (some (.scalar padSv)),
           .immediate (some (.scalar roomSv)),
           .immediate (some (.bool true)), .immediate none])
        · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
        apply runsV2_step (s' := stdlibState cm 2 1
          [.immediate (some (.optionVal none)), .immediate (some (.scalar a)),
           .immediate (some (.scalar b)), .immediate (some (.bool false)),
           .immediate (some (.scalar rSv)), .immediate (some (.bool false)),
           .immediate (some (.scalar padSv)),
           .immediate (some (.scalar roomSv)),
           .immediate (some (.bool true)), .immediate none])
        · exact stdlib_assign_local_ok
            (l1 := [.immediate none, .immediate (some (.scalar a)),
                    .immediate (some (.scalar b)),
                    .immediate (some (.bool false)),
                    .immediate (some (.scalar rSv)),
                    .immediate (some (.bool false)),
                    .immediate (some (.scalar padSv)),
                    .immediate (some (.scalar roomSv)),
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
        have hFitT : Nat.blt (uintVal a + padNat) (uintMod w) = true := by
          rw [hEquiv]; dsimp only [ovfFlag]; rw [hO]; rfl
        rw [ite_bool_true hFitT]
        dsimp only [ovfFlag, uexOptUintVal]; rw [hO]
        let sumSv := mkUint w (uintVal a + padNat)
        have hSumChk := checkValV2_mkUint w (uintVal a + padNat)
        apply runsV2_step (s' := stdlibState cm 5 0
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b)), .immediate (some (.bool false)),
           .immediate (some (.scalar rSv)), .immediate (some (.bool false)),
           .immediate (some (.scalar padSv)),
           .immediate (some (.scalar roomSv)),
           .immediate (some (.bool false)), .immediate none])
        · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
        apply runsV2_step (s' := stdlibState cm 5 1
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b)), .immediate (some (.bool false)),
           .immediate (some (.scalar rSv)), .immediate (some (.bool false)),
           .immediate (some (.scalar padSv)),
           .immediate (some (.scalar roomSv)),
           .immediate (some (.bool false)), .immediate (some (.scalar sumSv))])
        · have hAdd := uex_evalBinOp_add (b := padSv) haW haS haWf rfl rfl
            (checkVal_uint_elim hPadChk).2.2
          rw [hPadVal] at hAdd
          exact stdlib_assign_local_ok rfl rfl rfl
            (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
              (stdlib_evalPrimitiveOperandV2_copy_local
                rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
              (stdlib_evalPrimitiveOperandV2_copy_local
                rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
              hAdd)
            (stdlib_writePlaceDestV2_local_imm hSumChk rfl rfl)
            rfl
        apply runsV2_step (s' := stdlibState cm 5 2
          [.immediate (some (.optionVal (some (.scalar sumSv)))),
           .immediate (some (.scalar a)), .immediate (some (.scalar b)),
           .immediate (some (.bool false)), .immediate (some (.scalar rSv)),
           .immediate (some (.bool false)), .immediate (some (.scalar padSv)),
           .immediate (some (.scalar roomSv)),
           .immediate (some (.bool false)), .immediate (some (.scalar sumSv))])
        · exact stdlib_assign_local_ok
            (l1 := [.immediate none, .immediate (some (.scalar a)),
                    .immediate (some (.scalar b)),
                    .immediate (some (.bool false)),
                    .immediate (some (.scalar rSv)),
                    .immediate (some (.bool false)),
                    .immediate (some (.scalar padSv)),
                    .immediate (some (.scalar roomSv)),
                    .immediate (some (.bool false)),
                    .immediate (some (.scalar sumSv))])
            (v := .optionVal (some (.scalar sumSv))) rfl rfl rfl
            (stdlib_evalRvalueV2_aggregateOption_some_ok hOptRefl
              (uex_evalOperandToSlotV2_copy_local rfl rfl
                (by cases w <;> rfl))
              (mirTy_int_beq_refl w false) hSumChk)
            (stdlib_writePlaceDestV2_local_imm (checkValV2_option_some hSumChk)
              rfl rfl)
            (by cases w <;> rfl)
        apply runsV2_done
          (out := .returned ⟨.optionVal (some (.scalar sumSv)), cm⟩)
        · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by cases w <;> rfl)
        · rfl

/-! ## 5. Concrete Non-Vacuity & Boundary Canaries (`u8`, `u64`) -/

private theorem uex_u8_val (n : Nat) (h : n < 256) :
    uintVal (mkUint .i8 n) = n := by
  rw [uintVal_mkUint]; exact nat_mod_eq_of_lt h

private theorem uex_u64_val (n : Nat) (h : n < 1000) :
    uintVal (mkUint .i64 n) = n := by
  rw [uintVal_mkUint]
  exact nat_mod_eq_of_lt (Nat.lt_trans h (by decide))

theorem uex_u8_u64_canaries (cm : CallerMemory)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (uintMidpointBody .i8)
      { args := [.scalar (mkUint .i8 200), .scalar (mkUint .i8 250)],
        callerMem := cm }
      (.scalar (mkUint .i8 225)) ∧
    PureStdlibResultV2 (uintAbsDiffBody .i64)
      { args := [.scalar (mkUint .i64 12), .scalar (mkUint .i64 30)],
        callerMem := cm }
      (.scalar (mkUint .i64 18)) ∧
    PureStdlibResultV2 (uintIsPowerOfTwoBody .i64)
      { args := [.scalar (mkUint .i64 64)], callerMem := cm }
      (.bool true) ∧
    PureStdlibResultV2 (uintIsPowerOfTwoBody .i64)
      { args := [.scalar (mkUint .i64 6)], callerMem := cm }
      (.bool false) ∧
    PureStdlibResultV2 (uintCheckedNextMultipleOfBody .i8)
      { args := [.scalar (mkUint .i8 250), .scalar (mkUint .i8 8)],
        callerMem := cm }
      (.optionVal none) ∧
    PureStdlibResultV2 (uintCheckedNextMultipleOfBody .i64)
      { args := [.scalar (mkUint .i64 10), .scalar (mkUint .i64 8)],
        callerMem := cm }
      (.optionVal (some (.scalar (mkUint .i64 16)))) := by
  have hM := uintMidpoint_exec .i8 cm (mkUint .i8 200) (mkUint .i8 250)
    hCM (checkValV2_mkUint .i8 200) (checkValV2_mkUint .i8 250)
  have hD := uintAbsDiff_exec .i64 cm (mkUint .i64 12) (mkUint .i64 30)
    hCM (checkValV2_mkUint .i64 12) (checkValV2_mkUint .i64 30)
  have hP1 := uintIsPowerOfTwo_exec .i64 cm (mkUint .i64 64)
    hCM (checkValV2_mkUint .i64 64)
  have hP0 := uintIsPowerOfTwo_exec .i64 cm (mkUint .i64 6)
    hCM (checkValV2_mkUint .i64 6)
  have hN0 := uintCheckedNextMultipleOf_exec .i8 cm (mkUint .i8 250)
    (mkUint .i8 8) hCM (checkValV2_mkUint .i8 250) (checkValV2_mkUint .i8 8)
  have hN1 := uintCheckedNextMultipleOf_exec .i64 cm (mkUint .i64 10)
    (mkUint .i64 8) hCM (checkValV2_mkUint .i64 10) (checkValV2_mkUint .i64 8)
  rw [uex_u8_val 200 (by decide), uex_u8_val 250 (by decide)] at hM
  rw [uex_u64_val 12 (by decide), uex_u64_val 30 (by decide)] at hD
  rw [uex_u64_val 64 (by decide)] at hP1
  rw [uex_u64_val 6 (by decide)] at hP0
  rw [uex_u8_val 250 (by decide), uex_u8_val 8 (by decide)] at hN0
  rw [uex_u64_val 10 (by decide), uex_u64_val 8 (by decide)] at hN1
  have hMV : specUintMidpoint 200 250 = 225 := by decide
  have hDV : specUintAbsDiff 12 30 = 18 := by decide
  have hP1V : specUintIsPowerOfTwo 64 = true := by decide
  have hP0V : specUintIsPowerOfTwo 6 = false := by decide
  have hN0V : uexOptUintVal .i8 (specUintCheckedNextMultipleOf .i8 250 8) =
      .optionVal none := by
    unfold specUintCheckedNextMultipleOf uexOptUintVal uintMod
    have hZ : Nat.beq 8 0 = false := by decide
    have hM0 : Nat.beq (Nat.mod 250 8) 0 = false := by decide
    have hLt :
        Nat.blt (250 + (8 - Nat.mod 250 8)) (intWidthModulus .i8) = false := by
      decide
    rw [ite_bool_false hZ]; dsimp only
    rw [ite_bool_false hM0]
    rw [ite_bool_false hLt]
  have hN1V : uexOptUintVal .i64 (specUintCheckedNextMultipleOf .i64 10 8) =
      .optionVal (some (.scalar (mkUint .i64 16))) := by
    unfold specUintCheckedNextMultipleOf uexOptUintVal uintMod
    have hZ : Nat.beq 8 0 = false := by decide
    have hM0 : Nat.beq (Nat.mod 10 8) 0 = false := by decide
    have hLt :
        Nat.blt (10 + (8 - Nat.mod 10 8)) (intWidthModulus .i64) = true := by
      decide
    have hSum : 10 + (8 - Nat.mod 10 8) = 16 := by decide
    rw [ite_bool_false hZ]; dsimp only
    rw [ite_bool_false hM0]
    rw [ite_bool_true hLt, hSum]
  rw [hMV] at hM
  rw [hDV] at hD
  rw [hP1V] at hP1
  rw [hP0V] at hP0
  rw [hN0V] at hN0
  rw [hN1V] at hN1
  exact ⟨hM, hD, hP1, hP0, hN0, hN1⟩

end Anneal.Stdlib.UnsignedExtras

end
