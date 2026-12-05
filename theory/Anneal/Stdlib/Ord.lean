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

namespace Anneal.Stdlib.Ord

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::cmp::Ord` MIR Models (`Anneal.Stdlib.Ord`)

Hand-written Profile v2 MIR models and kernel-checked operational contracts for:
- `Ord::min`
- `Ord::max`
- `Ord::clamp` (returning the clamped value under `min ≤ max` and aborting
  cleanly under `--panic abort` when `min > max`)

Covers all unsigned integer widths (`u32`, `u64`, `usize`, and general `w`).
`Ord::min` and `Ord::max` use strictly core MIR comparison and branching
primitives (zero `CoreCallOp`s), plus equivalence with `CoreCallOp.cmpMin` /
`cmpMax`; `Ord::clamp`'s `min > max` assertion guard (`bb6`) uses
`CoreCallOp.panicAbort` with the valid UTF-8 `&'static str` message
`"assertion failed: min <= max"`.

Gap: these bodies use non-core `anneal::stdlib_model::ord::*` identities rather
than captured sysroot `core` MIR; bridging them to captured `core` bodies is
not yet implemented.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of `Ord::min` on natural numbers. -/
@[expose] def specOrdMin (a b : Nat) : Nat :=
  if Nat.ble a b then a else b

/-- Pure specification of `Ord::max` on natural numbers. -/
@[expose] def specOrdMax (a b : Nat) : Nat :=
  if Nat.blt b a then a else b

/-- Pure specification of `Ord::clamp(x, lo, hi)` on natural numbers. -/
@[expose] def specOrdClamp (x lo hi : Nat) : Nat :=
  if Nat.blt x lo then lo
  else if Nat.blt hi x then hi
  else x

/-- `specOrdMin a b ≤ a`. -/
theorem specOrdMin_le_left (a b : Nat) : specOrdMin a b ≤ a := by
  unfold specOrdMin
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false =>
    have hGt : b < a := Nat.lt_of_not_le (fun hle => by
      have ht : Nat.ble a b = true := Nat.ble_eq_true_of_le hle
      rw [h] at ht; cases ht)
    exact Nat.le_of_lt hGt

/-- `specOrdMin a b ≤ b`. -/
theorem specOrdMin_le_right (a b : Nat) : specOrdMin a b ≤ b := by
  unfold specOrdMin
  cases h : Nat.ble a b with
  | true => exact Nat.le_of_ble_eq_true h
  | false => exact Nat.le_refl b

/-- `specOrdMin` is commutative. -/
theorem specOrdMin_comm (a b : Nat) : specOrdMin a b = specOrdMin b a := by
  unfold specOrdMin
  cases hab : Nat.ble a b with
  | true =>
    have hle : a ≤ b := Nat.le_of_ble_eq_true hab
    cases hba : Nat.ble b a with
    | true => exact Nat.le_antisymm hle (Nat.le_of_ble_eq_true hba)
    | false => rfl
  | false =>
    have hba : Nat.ble b a = true := Nat.ble_eq_true_of_le (Nat.le_of_lt
      (Nat.lt_of_not_le (fun hle => by
        have ht := Nat.ble_eq_true_of_le hle; rw [hab] at ht; cases ht)))
    rw [hba, ite_true_of rfl, ite_false_of (fun hc => by cases hc)]

/-- `specOrdMin` is idempotent. -/
theorem specOrdMin_idem (a : Nat) : specOrdMin a a = a := by
  unfold specOrdMin
  rw [Nat.ble_eq_true_of_le (Nat.le_refl a), ite_true_of rfl]

/-- `a ≤ specOrdMax a b`. -/
theorem specOrdMax_ge_left (a b : Nat) : a ≤ specOrdMax a b := by
  unfold specOrdMax
  cases h : Nat.blt b a with
  | true => exact Nat.le_refl a
  | false =>
    exact Nat.le_of_not_lt (fun hlt => by
      have ht : Nat.blt b a = true := Nat.ble_eq_true_of_le hlt
      rw [h] at ht; cases ht)

/-- `b ≤ specOrdMax a b`. -/
theorem specOrdMax_ge_right (a b : Nat) : b ≤ specOrdMax a b := by
  unfold specOrdMax
  cases h : Nat.blt b a with
  | true => exact Nat.le_of_lt (Nat.le_of_ble_eq_true h)
  | false => exact Nat.le_refl b

/-- `specOrdMax` is commutative. -/
theorem specOrdMax_comm (a b : Nat) : specOrdMax a b = specOrdMax b a := by
  unfold specOrdMax
  cases hba : Nat.blt b a with
  | true =>
    have hlt : b < a := Nat.le_of_ble_eq_true hba
    have hab : Nat.blt a b = false := by
      cases h : Nat.blt a b with
      | false => rfl
      | true =>
        have h2 : a < b := Nat.le_of_ble_eq_true h
        exact False.elim (Nat.lt_irrefl a (Nat.lt_trans h2 hlt))
    rw [hab, ite_true_of rfl, ite_false_of (fun hc => by cases hc)]
  | false =>
    have hle : a ≤ b := Nat.le_of_not_lt (fun hlt => by
      have ht : Nat.blt b a = true := Nat.ble_eq_true_of_le hlt
      rw [hba] at ht; cases ht)
    cases hab : Nat.blt a b with
    | true => rfl
    | false =>
      have hle2 : b ≤ a := Nat.le_of_not_lt (fun hlt => by
        have ht : Nat.blt a b = true := Nat.ble_eq_true_of_le hlt
        rw [hab] at ht; cases ht)
      exact Nat.le_antisymm hle2 hle

/-- `specOrdMax` is idempotent. -/
theorem specOrdMax_idem (a : Nat) : specOrdMax a a = a := by
  unfold specOrdMax
  have h : Nat.blt a a = false := by
    cases h1 : Nat.blt a a with
    | false => rfl
    | true => exact False.elim (Nat.lt_irrefl a (Nat.le_of_ble_eq_true h1))
  rw [h, ite_false_of (fun hc => by cases hc)]

/-- Under `lo ≤ hi`, `specOrdClamp x lo hi` always lies in `[lo, hi]`. -/
theorem specOrdClamp_bounds {x lo hi : Nat} (hLoHi : lo ≤ hi) :
    lo ≤ specOrdClamp x lo hi ∧ specOrdClamp x lo hi ≤ hi := by
  unfold specOrdClamp
  cases h1 : Nat.blt x lo with
  | true => exact ⟨Nat.le_refl lo, hLoHi⟩
  | false =>
    have hGeLo : lo ≤ x := Nat.le_of_not_lt (fun hlt => by
      have ht : Nat.blt x lo = true := Nat.ble_eq_true_of_le hlt
      rw [h1] at ht; cases ht)
    cases h2 : Nat.blt hi x with
    | true => exact ⟨hLoHi, Nat.le_refl hi⟩
    | false =>
      have hLeHi : x ≤ hi := Nat.le_of_not_lt (fun hlt => by
        have ht : Nat.blt hi x = true := Nat.ble_eq_true_of_le hlt
        rw [h2] at ht; cases ht)
      exact ⟨hGeLo, hLeHi⟩

/-- When `lo ≤ x ≤ hi`, `specOrdClamp x lo hi = x`. -/
theorem specOrdClamp_in_range {x lo hi : Nat} (hLo : lo ≤ x) (hHi : x ≤ hi) :
    specOrdClamp x lo hi = x := by
  unfold specOrdClamp
  have h1 : Nat.blt x lo = false := by
    cases h : Nat.blt x lo with
    | false => rfl
    | true =>
      exact False.elim (Nat.not_le_of_gt (Nat.le_of_ble_eq_true h) hLo)
  have h2 : Nat.blt hi x = false := by
    cases h : Nat.blt hi x with
    | false => rfl
    | true =>
      exact False.elim (Nat.not_le_of_gt (Nat.le_of_ble_eq_true h) hHi)
  rw [h1, h2, ite_false_of (fun hc => by cases hc),
    ite_false_of (fun hc => by cases hc)]

/-- Under `lo ≤ hi`, `clamp(x, lo, hi) = max(lo, min(x, hi))`. -/
theorem specOrdClamp_eq_max_min {x lo hi : Nat} (hLoHi : lo ≤ hi) :
    specOrdClamp x lo hi = specOrdMax lo (specOrdMin x hi) := by
  cases h1 : Nat.blt x lo with
  | true =>
    have hxlt : x < lo := Nat.le_of_ble_eq_true h1
    have hxle : x ≤ hi := Nat.le_trans (Nat.le_of_lt hxlt) hLoHi
    have hL : specOrdClamp x lo hi = lo := by
      unfold specOrdClamp; rw [h1, ite_true_of rfl]
    have hMin : specOrdMin x hi = x := by
      unfold specOrdMin; rw [Nat.ble_eq_true_of_le hxle, ite_true_of rfl]
    have hR : specOrdMax lo (specOrdMin x hi) = lo := by
      rw [hMin]; unfold specOrdMax; rw [h1, ite_true_of rfl]
    rw [hL, hR]
  | false =>
    have hloLeX : lo ≤ x := Nat.le_of_not_lt (fun hlt => by
      have ht : Nat.blt x lo = true := Nat.ble_eq_true_of_le hlt
      rw [h1] at ht; cases ht)
    cases h2 : Nat.blt hi x with
    | true =>
      have hhiLtX : hi < x := Nat.le_of_ble_eq_true h2
      have hXleHi : Nat.ble x hi = false := by
        cases h : Nat.ble x hi with
        | false => rfl
        | true =>
          exact False.elim (Nat.not_le_of_gt hhiLtX (Nat.le_of_ble_eq_true h))
      have hHiLtLo : Nat.blt hi lo = false := by
        cases h : Nat.blt hi lo with
        | false => rfl
        | true =>
          exact False.elim (Nat.not_le_of_gt (Nat.le_of_ble_eq_true h) hLoHi)
      have hL : specOrdClamp x lo hi = hi := by
        unfold specOrdClamp
        rw [h1, ite_false_of (fun hc => by cases hc), h2, ite_true_of rfl]
      have hMin : specOrdMin x hi = hi := by
        unfold specOrdMin; rw [hXleHi, ite_false_of (fun hc => by cases hc)]
      have hR : specOrdMax lo (specOrdMin x hi) = hi := by
        rw [hMin]; unfold specOrdMax
        rw [hHiLtLo, ite_false_of (fun hc => by cases hc)]
      rw [hL, hR]
    | false =>
      have hxLeHi : x ≤ hi := Nat.le_of_not_lt (fun hlt => by
        have ht : Nat.blt hi x = true := Nat.ble_eq_true_of_le hlt
        rw [h2] at ht; cases ht)
      have hL : specOrdClamp x lo hi = x := specOrdClamp_in_range hloLeX hxLeHi
      have hMin : specOrdMin x hi = x := by
        unfold specOrdMin; rw [Nat.ble_eq_true_of_le hxLeHi, ite_true_of rfl]
      have hR : specOrdMax lo (specOrdMin x hi) = x := by
        rw [hMin]; unfold specOrdMax; rw [h1, ite_false_of (fun hc => by cases hc)]
      rw [hL, hR]

/-! ## MIR Bodies -/

/-- Hand-written MIR model `Body` for `Ord::min` on unsigned `uN`.
Locals: `_0 : uN`, `_1 : uN` (`self`), `_2 : uN` (`other`), `_3 : bool`. -/
@[expose] noncomputable def ordMinBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::ord::min"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false, .bool]
    basicBlocks := [
      -- bb0: _3 = le(_1, _2); switchInt(_3) [1: bb1, otherwise: bb2]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .le (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1: _0 = copy _1; return
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .return_ },
      -- bb2: _0 = copy _2; return
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
        terminator := .return_ }
    ] }

/-- Hand-written MIR model `Body` for `Ord::max` on unsigned `uN`.
Locals: `_0 : uN`, `_1 : uN` (`self`), `_2 : uN` (`other`), `_3 : bool`. -/
@[expose] noncomputable def ordMaxBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::ord::max"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int w false, .int w false, .int w false, .bool]
    basicBlocks := [
      -- bb0: _3 = lt(_2, _1); switchInt(_3) [1: bb1, otherwise: bb2]
      { statements := [
          .assign ⟨3, []⟩ (.binaryOp .lt (.copy ⟨2, []⟩) (.copy ⟨1, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1: _0 = copy _1; return
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .return_ },
      -- bb2: _0 = copy _2; return
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
        terminator := .return_ }
    ] }

/-- UTF-8 bytes for `"assertion failed: min <= max"` (length 28, matching
`assert!(min <= max)` in `core::cmp::Ord::clamp`). -/
@[expose] noncomputable def ordClampPanicMsgBytes : List RodataByte :=
  [.init 97, .init 115, .init 115, .init 101, .init 114, .init 116, .init 105,
   .init 111, .init 110, .init 32, .init 102, .init 97, .init 105, .init 108,
   .init 101, .init 100, .init 58, .init 32, .init 109, .init 105, .init 110,
   .init 32, .init 60, .init 61, .init 32, .init 109, .init 97, .init 120]

/-- `&'static str` constant operand `"assertion failed: min <= max"` for
`ordClampBody`'s `bb6` `CoreCallOp.panicAbort` terminator. -/
@[expose] noncomputable def ordClampPanicMsgConst : ConstOperand :=
  ⟨.ref .shared .str, .rodataRef ordClampPanicMsgBytes 0 0 (some 28)⟩

/-- Hand-written MIR model `Body` for `Ord::clamp` on unsigned `uN`, including
the `min <= max` assertion guard (`bb6` panics via `CoreCallOp.panicAbort` with
`"assertion failed: min <= max"` when `min > max`).
Locals: `_0 : uN`, `_1 : uN` (`self`), `_2 : uN` (`min`), `_3 : uN` (`max`),
`_4 : bool` (`min <= max`), `_5 : bool` (`self < min`),
`_6 : bool` (`max < self`), `_7 : never` (diverging panic destination). -/
@[expose] noncomputable def ordClampBody (w : IntWidth) : Body :=
  { identity := "anneal::stdlib_model::ord::clamp"
    argumentCount := 3
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals :=
      [.int w false, .int w false, .int w false, .int w false,
       .bool, .bool, .bool, .never]
    basicBlocks := [
      -- bb0: _4 = le(_2, _3); switchInt(_4) [1: bb1, otherwise: bb6]
      { statements := [
          .assign ⟨4, []⟩ (.binaryOp .le (.copy ⟨2, []⟩) (.copy ⟨3, []⟩))
        ]
        terminator := .switchInt (.copy ⟨4, []⟩)
          { branches := [(1, 1)], otherwise := 6 } },
      -- bb1 (min <= max): _5 = lt(_1, _2); switchInt(_5) [1: bb2, _: bb3]
      { statements := [
          .assign ⟨5, []⟩ (.binaryOp .lt (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨5, []⟩)
          { branches := [(1, 2)], otherwise := 3 } },
      -- bb2 (self < min): _0 = copy _2; return
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
        terminator := .return_ },
      -- bb3: _6 = lt(_3, _1); switchInt(_6) [1: bb4, otherwise: bb5]
      { statements := [
          .assign ⟨6, []⟩ (.binaryOp .lt (.copy ⟨3, []⟩) (.copy ⟨1, []⟩))
        ]
        terminator := .switchInt (.copy ⟨6, []⟩)
          { branches := [(1, 4)], otherwise := 5 } },
      -- bb4 (max < self): _0 = copy _3; return
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨3, []⟩))]
        terminator := .return_ },
      -- bb5 (min <= self <= max): _0 = copy _1; return
      { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .return_ },
      -- bb6 (min > max): panic (matches `assert!(min <= max)`)
      { statements := []
        terminator := .coreCall .panicAbort
          [.constant ordClampPanicMsgConst] ⟨7, []⟩ none .unreachable }
    ] }

/-! ## Operational Execution Proofs (Profile v2) -/

private theorem evalBinOp_le_uint {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hbW : b.width = w) (hbS : b.signed = false) :
    evalBinOp .le (.scalar a) (.scalar b) =
      .ok (.bool (Nat.ble (uintVal a) (uintVal b))) := by
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst haW; subst haS; subst hbW; subst hbS
      unfold evalBinOp decodeScalar uintVal
      dsimp only
      rw [stdlib_intWidth_beq_refl _]
      change Except.ok (Val.bool (decide (Int.ofNat (truncateBits _ ba).toNat ≤
        Int.ofNat (truncateBits _ bb).toNat))) =
        Except.ok (Val.bool (Nat.ble (truncateBits _ ba).toNat
          (truncateBits _ bb).toNat))
      cases h : Nat.ble (truncateBits _ ba).toNat
          (truncateBits _ bb).toNat with
      | true =>
        have hle : (truncateBits _ ba).toNat ≤ (truncateBits _ bb).toNat :=
          Nat.le_of_ble_eq_true h
        have hInt : Int.ofNat (truncateBits _ ba).toNat ≤
            Int.ofNat (truncateBits _ bb).toNat :=
          (int_ofNat_le_iff _ _).mpr hle
        rw [decide_eq_true hInt]
      | false =>
        have hNle : ¬ ((truncateBits _ ba).toNat ≤
            (truncateBits _ bb).toNat) := fun hle => by
          have ht := Nat.ble_eq_true_of_le hle; rw [h] at ht; cases ht
        have hNInt : ¬ (Int.ofNat (truncateBits _ ba).toNat ≤
            Int.ofNat (truncateBits _ bb).toNat) := fun hi =>
          hNle ((int_ofNat_le_iff _ _).mp hi)
        rw [decide_eq_false hNInt]

private theorem evalBinOp_lt_uint {w : IntWidth} {a b : ScalarVal}
    (haW : a.width = w) (haS : a.signed = false)
    (hbW : b.width = w) (hbS : b.signed = false) :
    evalBinOp .lt (.scalar a) (.scalar b) =
      .ok (.bool (Nat.blt (uintVal a) (uintVal b))) := by
  cases a with
  | mk wa sa ba =>
    cases b with
    | mk wb sb bb =>
      dsimp only at haW haS hbW hbS
      subst haW; subst haS; subst hbW; subst hbS
      unfold evalBinOp decodeScalar uintVal
      dsimp only
      rw [stdlib_intWidth_beq_refl _]
      change Except.ok (Val.bool (decide (Int.ofNat (truncateBits _ ba).toNat <
        Int.ofNat (truncateBits _ bb).toNat))) =
        Except.ok (Val.bool (Nat.blt (truncateBits _ ba).toNat
          (truncateBits _ bb).toNat))
      cases h : Nat.blt (truncateBits _ ba).toNat
          (truncateBits _ bb).toNat with
      | true =>
        have hlt : (truncateBits _ ba).toNat < (truncateBits _ bb).toNat :=
          Nat.le_of_ble_eq_true h
        have hInt : Int.ofNat (truncateBits _ ba).toNat <
            Int.ofNat (truncateBits _ bb).toNat :=
          (int_ofNat_lt_iff _ _).mpr hlt
        rw [decide_eq_true hInt]
      | false =>
        have hNlt : ¬ ((truncateBits _ ba).toNat <
            (truncateBits _ bb).toNat) := fun hlt => by
          have ht : Nat.blt _ _ = true := Nat.ble_eq_true_of_le hlt
          rw [h] at ht; cases ht
        have hNInt : ¬ (Int.ofNat (truncateBits _ ba).toNat <
            Int.ofNat (truncateBits _ bb).toNat) := fun hi =>
          hNlt ((int_ofNat_lt_iff _ _).mp hi)
        rw [decide_eq_false hNInt]

/-- `Ord::min` executes cleanly in Profile v2 on all unsigned integer widths,
preserves caller memory, and returns `mkUint w (specOrdMin (uintVal a)
(uintVal b))`. -/
theorem ordMin_exec (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (ordMinBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specOrdMin (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hInit : initStateV2 (stdlibProg (ordMinBody w))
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
  have hLe := evalBinOp_le_uint haW haS hbW hbS
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.bool (Nat.ble (uintVal a) (uintVal b))))])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate none])
        (v := .bool (Nat.ble (uintVal a) (uintVal b)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hLe)
        rfl rfl
  unfold specOrdMin
  cases hCmp : Nat.ble (uintVal a) (uintVal b) with
  | true =>
    rw [ite_true_of rfl, mkUint_uintVal_eq haW haS haWf]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar a)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
      unfold writePlaceDestV2
      dsimp only
      change (if !checkVal (.scalar a) (.int w false) = true then _ else _) = _
      rw [hA]
      rfl
    apply runsV2_done (out := .returned ⟨.scalar a, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    rw [ite_false_of (fun hc => by cases hc), mkUint_uintVal_eq hbW hbS hbWf]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar b)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
      unfold writePlaceDestV2
      dsimp only
      change (if !checkVal (.scalar b) (.int w false) = true then _ else _) = _
      rw [hB]
      rfl
    apply runsV2_done (out := .returned ⟨.scalar b, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- `Ord::max` executes cleanly in Profile v2 on all unsigned integer widths,
preserves caller memory, and returns `mkUint w (specOrdMax (uintVal a)
(uintVal b))`. -/
theorem ordMax_exec (w : IntWidth) (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    PureStdlibResultV2 (ordMaxBody w)
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.scalar (mkUint w (specOrdMax (uintVal a) (uintVal b)))) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  have hInit : initStateV2 (stdlibProg (ordMaxBody w))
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
  have hLt := evalBinOp_lt_uint hbW hbS haW haS
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar a)),
     .immediate (some (.scalar b)),
     .immediate (some (.bool (Nat.blt (uintVal b) (uintVal a))))])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar a)),
                .immediate (some (.scalar b)), .immediate none])
        (v := .bool (Nat.blt (uintVal b) (uintVal a)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hLt)
        rfl rfl
  unfold specOrdMax
  cases hCmp : Nat.blt (uintVal b) (uintVal a) with
  | true =>
    rw [ite_true_of rfl, mkUint_uintVal_eq haW haS haWf]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.scalar a)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool true))])
    · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
      unfold writePlaceDestV2
      dsimp only
      change (if !checkVal (.scalar a) (.int w false) = true then _ else _) = _
      rw [hA]
      rfl
    apply runsV2_done (out := .returned ⟨.scalar a, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    rw [ite_false_of (fun hc => by cases hc), mkUint_uintVal_eq hbW hbS hbWf]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar b)), .immediate (some (.scalar a)),
       .immediate (some (.scalar b)), .immediate (some (.bool false))])
    · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
      unfold writePlaceDestV2
      dsimp only
      change (if !checkVal (.scalar b) (.int w false) = true then _ else _) = _
      rw [hB]
      rfl
    apply runsV2_done (out := .returned ⟨.scalar b, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl

/-- Parameterized Profile v2 execution proof for `Ord::clamp` under any panic
configuration `(ps, hlph)` whenever `uintVal lo ≤ uintVal hi`. -/
private theorem ordClamp_exec_with (ps : PanicStrategy) (hlph : Bool)
    (w : IntWidth) (cm : CallerMemory) (x lo hi : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hX : checkVal (.scalar x) (.int w false) = true)
    (hLo : checkVal (.scalar lo) (.int w false) = true)
    (hHi : checkVal (.scalar hi) (.int w false) = true)
    (hLoHi : uintVal lo ≤ uintVal hi) :
    StdlibResultWithV2 (ordClampBody w) ps hlph
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm }
      (.scalar (mkUint w (specOrdClamp (uintVal x) (uintVal lo)
        (uintVal hi)))) := by
  let ⟨hxW, hxS, hxWf⟩ := checkVal_uint_elim hX
  let ⟨hloW, hloS, hloWf⟩ := checkVal_uint_elim hLo
  let ⟨hhiW, hhiS, hhiWf⟩ := checkVal_uint_elim hHi
  have hInit : initStateV2 (stdlibProgWith (ordClampBody w) ps hlph)
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate none, .immediate none, .immediate none,
         .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar x, .scalar lo, .scalar hi]
        [.int w false, .int w false, .int w false] = true := by
      change (checkVal (.scalar x) (.int w false) &&
        (checkVal (.scalar lo) (.int w false) &&
         (checkVal (.scalar hi) (.int w false) && true))) = true
      rw [hX, hLo, hHi]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply stdlibResultWithV2_of_runs hInit
  have hLeLoHi : evalBinOp .le (.scalar lo) (.scalar hi) =
      .ok (.bool true) := by
    rw [evalBinOp_le_uint hloW hloS hhiW hhiS, Nat.ble_eq_true_of_le hLoHi]
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar x)),
     .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar x)),
                .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
                .immediate none, .immediate none, .immediate none,
                .immediate none])
        (v := .bool true)
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hLeLoHi)
        rfl rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate none, .immediate (some (.scalar x)),
     .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
     .immediate (some (.bool true)), .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
  have hLt1 := evalBinOp_lt_uint hxW hxS hloW hloS
  apply runsV2_step (s' := stdlibState cm 1 1
    [.immediate none, .immediate (some (.scalar x)),
     .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
     .immediate (some (.bool true)),
     .immediate (some (.bool (Nat.blt (uintVal x) (uintVal lo)))),
     .immediate none, .immediate none])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar x)),
                .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
                .immediate (some (.bool true)), .immediate none,
                .immediate none, .immediate none])
        (v := .bool (Nat.blt (uintVal x) (uintVal lo)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hLt1)
        rfl rfl
  unfold specOrdClamp
  cases hC1 : Nat.blt (uintVal x) (uintVal lo) with
  | true =>
    rw [ite_true_of rfl, mkUint_uintVal_eq hloW hloS hloWf]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.scalar x)),
       .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
       .immediate (some (.bool true)), .immediate (some (.bool true)),
       .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.scalar lo)), .immediate (some (.scalar x)),
       .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
       .immediate (some (.bool true)), .immediate (some (.bool true)),
       .immediate none, .immediate none])
    · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
      unfold writePlaceDestV2
      dsimp only
      change (if !checkVal (.scalar lo) (.int w false) = true then _ else _) = _
      rw [hLo]
      rfl
    apply runsV2_done (out := .returned ⟨.scalar lo, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (by cases w <;> rfl)
    · rfl
  | false =>
    rw [ite_false_of (fun hc => by cases hc)]
    apply runsV2_step (s' := stdlibState cm 3 0
      [.immediate none, .immediate (some (.scalar x)),
       .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
       .immediate (some (.bool true)), .immediate (some (.bool false)),
       .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    have hLt2 := evalBinOp_lt_uint hhiW hhiS hxW hxS
    apply runsV2_step (s' := stdlibState cm 3 1
      [.immediate none, .immediate (some (.scalar x)),
       .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
       .immediate (some (.bool true)), .immediate (some (.bool false)),
       .immediate (some (.bool (Nat.blt (uintVal hi) (uintVal x)))),
       .immediate none])
    · refine stdlib_assign_local_ok
          (l1 := [.immediate none, .immediate (some (.scalar x)),
                  .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
                  .immediate (some (.bool true)),
                  .immediate (some (.bool false)), .immediate none,
                  .immediate none])
          (v := .bool (Nat.blt (uintVal hi) (uintVal x)))
          rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            (stdlib_evalPrimitiveOperandV2_copy_local
              rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
            hLt2)
          rfl rfl
    cases hC2 : Nat.blt (uintVal hi) (uintVal x) with
    | true =>
      rw [ite_true_of rfl, mkUint_uintVal_eq hhiW hhiS hhiWf]
      apply runsV2_step (s' := stdlibState cm 4 0
        [.immediate none, .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate (some (.bool true)), .immediate (some (.bool false)),
         .immediate (some (.bool true)), .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 4 1
        [.immediate (some (.scalar hi)), .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate (some (.bool true)), .immediate (some (.bool false)),
         .immediate (some (.bool true)), .immediate none])
      · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
        unfold writePlaceDestV2
        dsimp only
        change (if !checkVal (.scalar hi) (.int w false) = true then _ else _) = _
        rw [hHi]
        rfl
      apply runsV2_done (out := .returned ⟨.scalar hi, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl
    | false =>
      rw [ite_false_of (fun hc => by cases hc), mkUint_uintVal_eq hxW hxS hxWf]
      apply runsV2_step (s' := stdlibState cm 5 0
        [.immediate none, .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate (some (.bool true)), .immediate (some (.bool false)),
         .immediate (some (.bool false)), .immediate none])
      · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
      apply runsV2_step (s' := stdlibState cm 5 1
        [.immediate (some (.scalar x)), .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate (some (.bool true)), .immediate (some (.bool false)),
         .immediate (some (.bool false)), .immediate none])
      · refine stdlib_assign_local_ok rfl rfl rfl (by cases w <;> rfl) ?_ rfl
        unfold writePlaceDestV2
        dsimp only
        change (if !checkVal (.scalar x) (.int w false) = true then _ else _) = _
        rw [hX]
        rfl
      apply runsV2_done (out := .returned ⟨.scalar x, cm⟩)
      · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (by cases w <;> rfl)
      · rfl

/-- `Ord::clamp` executes cleanly in Profile v2 on all unsigned integer widths
whenever `uintVal lo ≤ uintVal hi`, preserves caller memory, and returns
`mkUint w (specOrdClamp (uintVal x) (uintVal lo) (uintVal hi))`. -/
theorem ordClamp_exec (w : IntWidth) (cm : CallerMemory)
    (x lo hi : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hX : checkVal (.scalar x) (.int w false) = true)
    (hLo : checkVal (.scalar lo) (.int w false) = true)
    (hHi : checkVal (.scalar hi) (.int w false) = true)
    (hLoHi : uintVal lo ≤ uintVal hi) :
    PureStdlibResultV2 (ordClampBody w)
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm }
      (.scalar (mkUint w (specOrdClamp (uintVal x) (uintVal lo)
        (uintVal hi)))) :=
  ordClamp_exec_with .unwind true w cm x lo hi hCM hX hLo hHi hLoHi

/-- `Ord::clamp` executes cleanly under `--panic abort` (`stdlibAbortProg`)
whenever `uintVal lo ≤ uintVal hi`, composing with `ordClamp_aborts_of_gt`
on the same `Program`. -/
theorem ordClamp_exec_abort (w : IntWidth) (cm : CallerMemory)
    (x lo hi : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hX : checkVal (.scalar x) (.int w false) = true)
    (hLo : checkVal (.scalar lo) (.int w false) = true)
    (hHi : checkVal (.scalar hi) (.int w false) = true)
    (hLoHi : uintVal lo ≤ uintVal hi) :
    PureStdlibAbortResultV2 (ordClampBody w)
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm }
      (.scalar (mkUint w (specOrdClamp (uintVal x) (uintVal lo)
        (uintVal hi)))) :=
  ordClamp_exec_with .abort false w cm x lo hi hCM hX hLo hHi hLoHi

/-- `Ord::clamp` aborts cleanly under `--panic abort` (`stdlibAbortProg`)
with caller memory preserved whenever `uintVal hi < uintVal lo`
(`min > max`). -/
theorem ordClamp_aborts_of_gt (w : IntWidth) (cm : CallerMemory)
    (x lo hi : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hX : checkVal (.scalar x) (.int w false) = true)
    (hLo : checkVal (.scalar lo) (.int w false) = true)
    (hHi : checkVal (.scalar hi) (.int w false) = true)
    (hGt : uintVal hi < uintVal lo) :
    PureStdlibAbortV2 (ordClampBody w)
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm } := by
  let ⟨_, _, _⟩ := checkVal_uint_elim hX
  let ⟨hloW, hloS, _⟩ := checkVal_uint_elim hLo
  let ⟨hhiW, hhiS, _⟩ := checkVal_uint_elim hHi
  have hInit : initStateV2 (stdlibAbortProg (ordClampBody w))
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar x)),
         .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
         .immediate none, .immediate none, .immediate none,
         .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.scalar x, .scalar lo, .scalar hi]
        [.int w false, .int w false, .int w false] = true := by
      change (checkVal (.scalar x) (.int w false) &&
        (checkVal (.scalar lo) (.int w false) &&
         (checkVal (.scalar hi) (.int w false) && true))) = true
      rw [hX, hLo, hHi]; rfl
    exact stdlib_init_ok hCM
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) hChkArgs
      (by cases w <;> rfl) (by cases w <;> rfl)
      (by cases w <;> rfl) (by cases w <;> rfl) (by cases w <;> rfl)
  apply pureStdlibAbortV2_of_runs hInit
  have hBleFalse : Nat.ble (uintVal lo) (uintVal hi) = false := by
    cases h : Nat.ble (uintVal lo) (uintVal hi) with
    | false => rfl
    | true =>
      exact False.elim (Nat.not_le_of_gt hGt (Nat.le_of_ble_eq_true h))
  have hLeLoHi : evalBinOp .le (.scalar lo) (.scalar hi) =
      .ok (.bool false) := by
    rw [evalBinOp_le_uint hloW hloS hhiW hhiS, hBleFalse]
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.scalar x)),
     .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
     .immediate (some (.bool false)), .immediate none, .immediate none,
     .immediate none])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.scalar x)),
                .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
                .immediate none, .immediate none, .immediate none,
                .immediate none])
        (v := .bool false)
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          (stdlib_evalPrimitiveOperandV2_copy_local
            rfl rfl (by cases w <;> rfl) (by cases w <;> rfl))
          hLeLoHi)
        rfl rfl
  apply runsV2_step (s' := stdlibState cm 6 0
    [.immediate none, .immediate (some (.scalar x)),
     .immediate (some (.scalar lo)), .immediate (some (.scalar hi)),
     .immediate (some (.bool false)), .immediate none, .immediate none,
     .immediate none])
  · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
  apply runsV2_done (out := .aborted cm)
  · exact stdlibAbort_panicAbort_rodata_ok hCM rfl rfl rfl rfl rfl
      (by cases w <;> rfl) rfl rfl rfl
  · rfl

/-- Total Profile v2 operational contract for `Ord::clamp` on the single
`--panic abort` program `stdlibAbortProg (ordClampBody w)`: returns
`specOrdClamp` when `uintVal lo ≤ uintVal hi` and aborts cleanly with
unchanged caller memory when `uintVal hi < uintVal lo`. -/
theorem ordClamp_total_abort (w : IntWidth) (cm : CallerMemory)
    (x lo hi : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hX : checkVal (.scalar x) (.int w false) = true)
    (hLo : checkVal (.scalar lo) (.int w false) = true)
    (hHi : checkVal (.scalar hi) (.int w false) = true) :
    let q : Query :=
      { args := [.scalar x, .scalar lo, .scalar hi], callerMem := cm }
    let out : TerminalOut :=
      if Nat.ble (uintVal lo) (uintVal hi) then
        .returned ⟨.scalar (mkUint w (specOrdClamp (uintVal x)
          (uintVal lo) (uintVal hi))), cm⟩
      else
        .aborted cm
    WellFormedV2 (stdlibAbortProg (ordClampBody w)) q ∧
      BehaviorV2 (stdlibAbortProg (ordClampBody w)) q out ∧
      ¬ DivergesV2 (stdlibAbortProg (ordClampBody w)) q := by
  dsimp only
  cases h : Nat.ble (uintVal lo) (uintVal hi) with
  | true =>
    rw [ite_true_of rfl]
    exact ordClamp_exec_abort w cm x lo hi hCM hX hLo hHi
      (Nat.le_of_ble_eq_true h)
  | false =>
    rw [ite_false_of (fun hc => by cases hc)]
    have hGt : uintVal hi < uintVal lo :=
      Nat.lt_of_not_le (fun hle => by
        have ht := Nat.ble_eq_true_of_le hle
        rw [h] at ht
        cases ht)
    exact ordClamp_aborts_of_gt w cm x lo hi hCM hX hLo hHi hGt

/-- Equivalence with trusted `CoreCallOp.cmpMin` on unsigned scalars. -/
theorem coreCall_cmpMin_eq_spec {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpInfallible m (.cmpMin w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.int w false) =
      .ok (.scalar (mkUint w (specOrdMin (uintVal a) (uintVal b))), m) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false]
  change (if (!true || !true || !true || !true || !true) = true then
      Except.error FaultKind.unsupported
    else if decide (decodeScalar a ≤ decodeScalar b) = true then
      Except.ok (Val.scalar a, m)
    else Except.ok (Val.scalar b, m)) = _
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS]
  unfold specOrdMin
  cases h : Nat.ble (uintVal a) (uintVal b) with
  | true =>
    have hle : Int.ofNat (uintVal a) ≤ Int.ofNat (uintVal b) :=
      (int_ofNat_le_iff _ _).mpr (Nat.le_of_ble_eq_true h)
    rw [decide_eq_true hle, ite_true_of rfl, ite_true_of rfl]
    rw [mkUint_uintVal_eq haW haS haWf]
    rfl
  | false =>
    have hNle : ¬ (Int.ofNat (uintVal a) ≤ Int.ofNat (uintVal b)) := fun hi => by
      have ht := Nat.ble_eq_true_of_le ((int_ofNat_le_iff _ _).mp hi)
      rw [h] at ht; cases ht
    rw [decide_eq_false hNle, ite_false_of (fun hc => by cases hc),
      ite_false_of (fun hc => by cases hc),
      ite_false_of (fun hc => by cases hc), mkUint_uintVal_eq hbW hbS hbWf]

/-- Equivalence with trusted `CoreCallOp.cmpMax` on unsigned scalars. -/
theorem coreCall_cmpMax_eq_spec {m : MemoryState} {w : IntWidth}
    {a b : ScalarVal}
    (hA : checkVal (.scalar a) (.int w false) = true)
    (hB : checkVal (.scalar b) (.int w false) = true) :
    execCoreContractOpInfallible m (.cmpMax w false)
      [(.int w false, .scalar a), (.int w false, .scalar b)]
      (.int w false) =
      .ok (.scalar (mkUint w (specOrdMax (uintVal a) (uintVal b))), m) := by
  let ⟨haW, haS, haWf⟩ := checkVal_uint_elim hA
  let ⟨hbW, hbS, hbWf⟩ := checkVal_uint_elim hB
  unfold execCoreContractOpInfallible
  dsimp only
  rw [stdlib_intWidth_beq_refl w, mirTy_int_beq_refl w false]
  change (if (!true || !true || !true || !true || !true) = true then
      Except.error FaultKind.unsupported
    else if decide (decodeScalar b < decodeScalar a) = true then
      Except.ok (Val.scalar a, m)
    else Except.ok (Val.scalar b, m)) = _
  rw [stdlib_decodeScalar_eq_uintVal haS, stdlib_decodeScalar_eq_uintVal hbS]
  unfold specOrdMax
  cases h : Nat.blt (uintVal b) (uintVal a) with
  | true =>
    have hlt : Int.ofNat (uintVal b) < Int.ofNat (uintVal a) :=
      (int_ofNat_lt_iff _ _).mpr (Nat.le_of_ble_eq_true h)
    rw [decide_eq_true hlt, ite_true_of rfl, ite_true_of rfl]
    rw [mkUint_uintVal_eq haW haS haWf]
    rfl
  | false =>
    have hNlt : ¬ (Int.ofNat (uintVal b) < Int.ofNat (uintVal a)) := fun hi => by
      have ht : Nat.blt _ _ = true :=
        Nat.ble_eq_true_of_le ((int_ofNat_lt_iff _ _).mp hi)
      rw [h] at ht; cases ht
    rw [decide_eq_false hNlt, ite_false_of (fun hc => by cases hc),
      ite_false_of (fun hc => by cases hc),
      ite_false_of (fun hc => by cases hc), mkUint_uintVal_eq hbW hbS hbWf]

end Anneal.Stdlib.Ord

end
