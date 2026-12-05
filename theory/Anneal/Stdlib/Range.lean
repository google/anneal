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

namespace Anneal.Stdlib.Range

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::ops::Range::contains` MIR Model (`Anneal.Stdlib.Range`)

Hand-written by-value Profile v2 MIR model and kernel-checked operational
contract for `Range::<usize>::contains`
(`self.start <= item && item < self.end`), executed strictly via
`ProjectionElem.field 0`/`field 1` on `Val.range`, `BinOp.le`, `BinOp.lt`, and
`SwitchInt` — zero trusted `CoreCallOp` axioms.

Gap: this body uses non-core identity `anneal::stdlib_model::range::contains`
and by-value `(Range<usize>, usize)` parameters rather than captured `&self` /
`&U` sysroot `core` MIR; bridging to captured `core` MIR is not yet
implemented.
-/

/-! ## Pure Specification & Algebraic Laws -/

/-- Pure specification of `Range::contains` (`start ≤ item && item < end_`). -/
@[expose] def specRangeContains (start end_ item : Nat) : Bool :=
  Nat.ble start item && Nat.blt item end_

/-- `specRangeContains start end_ item = true ↔ start ≤ item ∧ item < end_`. -/
theorem specRangeContains_iff (start end_ item : Nat) :
    specRangeContains start end_ item = true ↔
      (start ≤ item ∧ item < end_) := by
  unfold specRangeContains
  rw [bool_and_iff, nat_ble_iff, nat_blt_iff]

/-- An empty range (`end_ ≤ start`) contains no element. -/
theorem specRangeContains_empty_of_ge {start end_ item : Nat}
    (hEmpty : end_ ≤ start) :
    specRangeContains start end_ item = false := by
  cases h : specRangeContains start end_ item with
  | false => rfl
  | true =>
    let ⟨h1, h2⟩ := (specRangeContains_iff start end_ item).mp h
    exact False.elim (Nat.not_lt_of_ge hEmpty (Nat.lt_of_le_of_lt h1 h2))

/-- A non-empty range (`start < end_`) always contains its `start`. -/
theorem specRangeContains_start {start end_ : Nat} (h : start < end_) :
    specRangeContains start end_ start = true :=
  (specRangeContains_iff start end_ start).mpr ⟨Nat.le_refl start, h⟩

/-- A half-open range `start..end_` never contains `end_`. -/
theorem specRangeContains_end_false (start end_ : Nat) :
    specRangeContains start end_ end_ = false := by
  cases h : specRangeContains start end_ end_ with
  | false => rfl
  | true =>
    let ⟨_, h2⟩ := (specRangeContains_iff start end_ end_).mp h
    exact False.elim (Nat.lt_irrefl end_ h2)

/-- Splitting a range at `mid` (`start ≤ mid ≤ end_`): membership in
`start..end_` equals membership in `start..mid` or `mid..end_`. -/
theorem specRangeContains_split {start mid end_ item : Nat}
    (h1 : start ≤ mid) (h2 : mid ≤ end_) :
    specRangeContains start end_ item =
      (specRangeContains start mid item || specRangeContains mid end_ item) := by
  cases hL : specRangeContains start end_ item with
  | true =>
    let ⟨hS, hE⟩ := (specRangeContains_iff start end_ item).mp hL
    cases hM : Nat.blt item mid with
    | true =>
      have hLeft : specRangeContains start mid item = true :=
        (specRangeContains_iff start mid item).mpr
          ⟨hS, (nat_blt_iff _ _).mp hM⟩
      rw [hLeft]; rfl
    | false =>
      have hMidLe : mid ≤ item := (nat_blt_false_iff _ _).mp hM
      have hRight : specRangeContains mid end_ item = true :=
        (specRangeContains_iff mid end_ item).mpr ⟨hMidLe, hE⟩
      rw [hRight, Bool.or_true]
  | false =>
    cases hA : specRangeContains start mid item with
    | true =>
      let ⟨hS, hM⟩ := (specRangeContains_iff start mid item).mp hA
      have hIn : specRangeContains start end_ item = true :=
        (specRangeContains_iff start end_ item).mpr
          ⟨hS, Nat.lt_of_lt_of_le hM h2⟩
      rw [hL] at hIn; cases hIn
    | false =>
      cases hB : specRangeContains mid end_ item with
      | true =>
        let ⟨hM, hE⟩ := (specRangeContains_iff mid end_ item).mp hB
        have hIn : specRangeContains start end_ item = true :=
          (specRangeContains_iff start end_ item).mpr
            ⟨Nat.le_trans h1 hM, hE⟩
        rw [hL] at hIn; cases hIn
      | false => rfl

/-! ## Pure-MIR Body (Zero `CoreCallOp`) -/

/-- Pure-MIR `Body` for `core::ops::Range::<usize>::contains`
(`self.start <= item && item < self.end`), using a by-value monomorphic
lowering (`Range<usize>` and `usize` by value rather than `&self` and `&U`).
Locals: `_0 : bool`, `_1 : Range<usize>`, `_2 : usize`, `_3 : bool`. -/
@[expose] noncomputable def rangeContainsBody : Body :=
  { identity := "anneal::stdlib_model::range::contains"
    argumentCount := 2
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.bool, .range (.int .isize false), .int .isize false, .bool]
    basicBlocks := [
      -- bb0: _3 = le(_1.0, _2); switchInt(_3) [1: bb1, otherwise: bb2]
      { statements := [
          .assign ⟨3, []⟩
            (.binaryOp .le
              (.copy ⟨1, [.field 0 (.int .isize false)]⟩)
              (.copy ⟨2, []⟩))
        ]
        terminator := .switchInt (.copy ⟨3, []⟩)
          { branches := [(1, 1)], otherwise := 2 } },
      -- bb1 (start <= item): _0 = lt(_2, _1.1); return
      { statements := [
          .assign ⟨0, []⟩
            (.binaryOp .lt
              (.copy ⟨2, []⟩)
              (.copy ⟨1, [.field 1 (.int .isize false)]⟩))
        ]
        terminator := .return_ },
      -- bb2 (item < start): _0 = const false; return
      { statements := [
          .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 0⟩))
        ]
        terminator := .return_ }
    ] }

/-! ## Operational Execution Proof (Profile v2) -/

private theorem evalBinOp_le_usize_u64 (s : UInt64) {item : ScalarVal}
    (hiW : item.width = .isize) (hiS : item.signed = false) :
    evalBinOp .le
      (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 s.toNat)⟩)
      (.scalar item) =
      .ok (.bool (Nat.ble s.toNat (uintVal item))) := by
  have hsLt : s.toNat < uintMod .isize := u64_toNat_lt s
  cases item with
  | mk iw is ib =>
    dsimp only at hiW hiS
    subst hiW; subst hiS
    unfold evalBinOp decodeScalar uintVal
    dsimp only
    rw [truncateBits_idem, truncateBits_ofNat_toNat, nat_mod_eq_of_lt hsLt]
    change Except.ok (Val.bool (decide (Int.ofNat s.toNat ≤
      Int.ofNat (truncateBits .isize ib).toNat))) =
      Except.ok (Val.bool (Nat.ble s.toNat (truncateBits .isize ib).toNat))
    cases h : Nat.ble s.toNat (truncateBits .isize ib).toNat with
    | true =>
      rw [decide_eq_true ((int_ofNat_le_iff _ _).mpr ((nat_ble_iff _ _).mp h))]
    | false =>
      have hNle : ¬ (Int.ofNat s.toNat ≤
          Int.ofNat (truncateBits .isize ib).toNat) := fun hi => by
        have ht := (nat_ble_iff _ _).mpr ((int_ofNat_le_iff _ _).mp hi)
        rw [h] at ht; cases ht
      rw [decide_eq_false hNle]

private theorem evalBinOp_lt_usize_u64 {item : ScalarVal} (e : UInt64)
    (hiW : item.width = .isize) (hiS : item.signed = false) :
    evalBinOp .lt
      (.scalar item)
      (.scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 e.toNat)⟩) =
      .ok (.bool (Nat.blt (uintVal item) e.toNat)) := by
  have heLt : e.toNat < uintMod .isize := u64_toNat_lt e
  cases item with
  | mk iw is ib =>
    dsimp only at hiW hiS
    subst hiW; subst hiS
    unfold evalBinOp decodeScalar uintVal
    dsimp only
    rw [truncateBits_idem, truncateBits_ofNat_toNat, nat_mod_eq_of_lt heLt]
    change Except.ok (Val.bool (decide (Int.ofNat (truncateBits .isize ib).toNat <
      Int.ofNat e.toNat))) =
      Except.ok (Val.bool (Nat.blt (truncateBits .isize ib).toNat e.toNat))
    cases h : Nat.blt (truncateBits .isize ib).toNat e.toNat with
    | true =>
      rw [decide_eq_true ((int_ofNat_lt_iff _ _).mpr ((nat_blt_iff _ _).mp h))]
    | false =>
      have hNlt : ¬ (Int.ofNat (truncateBits .isize ib).toNat <
          Int.ofNat e.toNat) := fun hi => by
        have ht := (nat_blt_iff _ _).mpr ((int_ofNat_lt_iff _ _).mp hi)
        rw [h] at ht; cases ht
      rw [decide_eq_false hNlt]

/-- `Range::<usize>::contains` executes cleanly in Profile v2, preserves caller
memory, and returns `specRangeContains s.toNat e.toNat (uintVal item)`. -/
theorem rangeContains_exec (cm : CallerMemory) (s e : UInt64)
    (item : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hItem : checkVal (.scalar item) (.int .isize false) = true) :
    PureStdlibResultV2 rangeContainsBody
      { args := [.range s e, .scalar item], callerMem := cm }
      (.bool (specRangeContains s.toNat e.toNat (uintVal item))) := by
  let ⟨hiW, hiS, _⟩ := checkVal_uint_elim hItem
  have hInit : initStateV2 (stdlibProg rangeContainsBody)
      { args := [.range s e, .scalar item], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.range s e)),
         .immediate (some (.scalar item)), .immediate none]) := by
    have hChkArgs : checkArgsMatchV2 [.range s e, .scalar item]
        [.range (.int .isize false), .int .isize false] = true := by
      change (true && (checkVal (.scalar item) (.int .isize false) && true)) = true
      rw [hItem]; rfl
    exact stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hChkArgs rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hLe := evalBinOp_le_usize_u64 s hiW hiS
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.range s e)),
     .immediate (some (.scalar item)),
     .immediate (some (.bool (Nat.ble s.toNat (uintVal item))))])
  · refine stdlib_assign_local_ok
        (l1 := [.immediate none, .immediate (some (.range s e)),
                .immediate (some (.scalar item)), .immediate none])
        (v := .bool (Nat.ble s.toNat (uintVal item)))
        rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
          (stdlib_evalPrimitiveOperandV2_copy_field rfl rfl rfl rfl)
          (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
          hLe)
        rfl rfl
  unfold specRangeContains
  cases h1 : Nat.ble s.toNat (uintVal item) with
  | true =>
    dsimp only [Bool.true_and]
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some (.range s e)),
       .immediate (some (.scalar item)), .immediate (some (.bool true))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    have hLt := evalBinOp_lt_usize_u64 e hiW hiS
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate (some (.bool (Nat.blt (uintVal item) e.toNat))),
       .immediate (some (.range s e)), .immediate (some (.scalar item)),
       .immediate (some (.bool true))])
    · refine stdlib_assign_local_ok
          (l1 := [.immediate none, .immediate (some (.range s e)),
                  .immediate (some (.scalar item)),
                  .immediate (some (.bool true))])
          (v := .bool (Nat.blt (uintVal item) e.toNat))
          rfl rfl rfl
          (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h)
            (stdlib_evalPrimitiveOperandV2_copy_local rfl rfl rfl rfl)
            (stdlib_evalPrimitiveOperandV2_copy_field rfl rfl rfl rfl)
            hLt)
          rfl rfl
    apply runsV2_done
        (out := .returned ⟨.bool (Nat.blt (uintVal item) e.toNat), cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | false =>
    dsimp only [Bool.false_and]
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some (.range s e)),
       .immediate (some (.scalar item)), .immediate (some (.bool false))])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.bool false)), .immediate (some (.range s e)),
       .immediate (some (.scalar item)), .immediate (some (.bool false))])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool false, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

end Anneal.Stdlib.Range

end
