-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Init.Data.BitVec.BasicAux
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.MirWp.Core
public import Anneal.MirWp.Scalars
public import Anneal.MirWp.Reflection

public section

/-!
# Opt-In Profile v2 Memory & `BodyCtx` Helpers (`Anneal.MirWp.V2Memory`)

Opt-in shared lemmas for Profile v2 `CallerMemory`, byte-slice invariants,
`initStateV2`, `BodyCtx`, and statement/terminator execution. Not re-exported
by `Anneal.Wp`, `Anneal.Scalar`, or `Anneal.MirWp` so targets opt in only when
needed.
-/

namespace Anneal.MirWp

open Trusted.MirAst Trusted.MirSemantics

/-! ## Section 1: `Nat`, `UInt64`, `BitVec`, and `ScalarVal` Helpers -/

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) :
    a = true := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) :
    b = true := by
  cases a <;> cases b <;> first | rfl | cases h

private theorem eq_false_of_not_eq_true {b : Bool} (h : (!b) = true) :
    b = false := by
  cases b with
  | false => rfl
  | true => cases h

private theorem ite_err_eq_ok {α : Type} {c : Bool} {k : FaultKind}
    {rest : Except FaultKind α} {v : α}
    (h : (if c = true then Except.error k else rest) = Except.ok v) :
    c = false ∧ rest = Except.ok v := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

/-- Convert `Nat.blt a b = true` into `a < b`. -/
theorem lt_of_blt_true {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.le_of_ble_eq_true h

/-- Convert `a < b` into `Nat.blt a b = true`. -/
theorem blt_true_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

/-- Round-trip identity `UInt64.ofNat x.toNat = x`. -/
theorem uint64_ofNat_toNat (x : UInt64) : UInt64.ofNat x.toNat = x := by
  cases x with
  | ofBitVec bv =>
    have hNat : (BitVec.ofNat 64 bv.toNat).toNat = bv.toNat :=
      Nat.mod_eq_of_lt bv.isLt
    exact congrArg UInt64.ofBitVec (bitVec_eq_of_toNat_eq hNat)

/-- `.toNat` of `UInt64.ofNat n` when `n < 2^64`. -/
theorem toNat_uint64_ofNat_lt {n : Nat} (h : n < Nat.pow 2 64) :
    (UInt64.ofNat n).toNat = n :=
  Nat.mod_eq_of_lt h

/-- `.toNat` of `BitVec.ofNat 128 n` when `n < 2^128`. -/
theorem toNat_bvOfNat_128 {n : Nat} (h : n < Nat.pow 2 128) :
    (BitVec.ofNat 128 n).toNat = n :=
  Nat.mod_eq_of_lt h

/-- Every `IntWidth` modulus fits in `2^128`. -/
theorem intWidthModulus_le_2_128 (w : IntWidth) :
    intWidthModulus w ≤ Nat.pow 2 128 := by
  cases w <;> decide

/-- `truncateBits w` preserves `BitVec.ofNat 128 n` when
`n < intWidthModulus w`. -/
theorem truncateBits_ofNat_of_lt (w : IntWidth) {n : Nat}
    (h : n < intWidthModulus w) :
    truncateBits w (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply truncateBits_of_toNat_lt
  rw [toNat_bvOfNat_128 (Nat.lt_of_lt_of_le h (intWidthModulus_le_2_128 w))]
  exact h

/-- `.i32` specialization of `truncateBits_ofNat_of_lt`. -/
theorem truncateBits_i32_of_lt {n : Nat} (h : n < Nat.pow 2 32) :
    truncateBits .i32 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n :=
  truncateBits_ofNat_of_lt .i32 h

/-! ## Section 2: Profile v2 Execution and `BodyCtx` -/

/-- Single-body verification context pairing a captured `program : Program`,
body index `defId`, and the indexed `body : Body`. -/
structure BodyCtx where
  program : Program
  defId : DefId
  body : Body

/-- Entry program specialized to execute `ctx.defId` inside `ctx.program`.
Defined via `{ ... with ... }` record update so it inherits all other `Program`
fields automatically. -/
@[expose] def BodyCtx.entryProg (ctx : BodyCtx) : Program :=
  { ctx.program with entryDefId := ctx.defId }

/-- Proposition that `ctx.program.bodies` maps `ctx.defId` to `ctx.body`. -/
@[expose] def BodyCtx.HasBody (ctx : BodyCtx) : Prop :=
  Trusted.MirSemantics.getElem? ctx.program.bodies ctx.defId = some ctx.body

/-- Advance one Profile v2 `evalStepV2` step in `execOutcomeStateV2`. -/
theorem execOutcomeStateV2_step {p : Program} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop} {fuel : Nat} {s s' : State}
    (hStep : evalStepV2 p s = .step s')
    (hNext : execOutcomeStateV2 p onDone onFault fuel s') :
    execOutcomeStateV2 p onDone onFault (fuel + 1) s := by
  change (match evalStepV2 p s with
    | .step st' => execOutcomeStateV2 p onDone onFault fuel st'
    | .done out => onDone out
    | .fault k => onFault k)
  rw [hStep]
  exact hNext

/-- Discharge `execOutcomeStateV2` directly on a terminal `.done` step. -/
theorem execOutcomeStateV2_done {p : Program} {onDone : TerminalOut → Prop}
    {onFault : FaultKind → Prop} {fuel : Nat} {s : State} {out : TerminalOut}
    (hStep : evalStepV2 p s = .done out)
    (hDone : onDone out) :
    execOutcomeStateV2 p onDone onFault (fuel + 1) s := by
  change (match evalStepV2 p s with
    | .step st' => execOutcomeStateV2 p onDone onFault fuel st'
    | .done out => onDone out
    | .fault k => onFault k)
  rw [hStep]
  exact hDone

/-! ## Section 3: `CallerMemory`, `findAllocation`, and Entry Memory -/

/-- Split `natNotElem x (y :: ys) = true` into `x ≠ y` and tail validity. -/
theorem natNotElem_cons_ne {x y : Nat} {ys : List Nat} :
    natNotElem x (y :: ys) = true → x ≠ y ∧ natNotElem x ys = true := by
  intro h
  unfold natNotElem at h
  cases hEq : Nat.beq x y with
  | true => rw [hEq] at h; cases h
  | false =>
    rw [hEq] at h
    exact ⟨(fun hxy => by subst hxy; rw [Nat.beq_refl] at hEq; cases hEq), h⟩

/-- Equivalence between `natNotElem x xs = true` and `∀ y ∈ xs, x ≠ y`. -/
theorem natNotElem_iff_not_mem (x : Nat) :
    ∀ xs : List Nat, natNotElem x xs = true ↔ ∀ y, y ∈ xs → x ≠ y
  | [] =>
    ⟨(fun _ _ h => by cases h), (fun _ => rfl)⟩
  | y :: ys => by
    constructor
    · intro h z hz
      have hC := natNotElem_cons_ne h
      cases hz with
      | head _ => exact hC.1
      | tail _ hMem => exact (natNotElem_iff_not_mem x ys).mp hC.2 z hMem
    · intro h
      have hNe : x ≠ y := h y (.head _)
      have hBeq : Nat.beq x y = false := by
        cases hEq : Nat.beq x y with
        | false => rfl
        | true => exact False.elim (hNe (Nat.eq_of_beq_eq_true hEq))
      have hTail :=
        (natNotElem_iff_not_mem x ys).mpr (fun z hz => h z (.tail _ hz))
      unfold natNotElem
      rw [hBeq]
      exact hTail

/-- Construct `natNotElem x xs = true` from pointwise disequality. -/
theorem natNotElem_of_forall_ne {x : Nat} :
    ∀ {xs : List Nat}, (∀ y, y ∈ xs → x ≠ y) → natNotElem x xs = true :=
  fun h => (natNotElem_iff_not_mem x _).mpr h

/-- Membership lift on `List.map Allocation.allocId` along list append. -/
theorem mem_map_append_left {pref : List Allocation} {x : Allocation}
    {w : AllocId}
    (hw : w ∈ pref.map Allocation.allocId) :
    w ∈ (pref ++ [x]).map Allocation.allocId := by
  induction pref with
  | nil => cases hw
  | cons p ps ih =>
    cases hw with
    | head _ => exact .head _
    | tail _ hp => exact .tail _ (ih hp)

/-- Membership decomposition on `(pref ++ [x]).map Allocation.allocId`. -/
theorem mem_map_reverse_append {x : Allocation} {pref : List Allocation}
    {y : AllocId}
    (h : y ∈ (pref ++ [x]).map Allocation.allocId) :
    y = x.allocId ∨ y ∈ pref.map Allocation.allocId := by
  induction pref with
  | nil =>
    cases h with
    | head _ => exact .inl rfl
    | tail _ ht => cases ht
  | cons p ps ih =>
    cases h with
    | head _ => exact .inr (.head _)
    | tail _ ht =>
      cases ih ht with
      | inl hx => exact .inl hx
      | inr hp => exact .inr (.tail _ hp)

/-- `x.allocId` is always in `(pref ++ [x]).map Allocation.allocId`. -/
theorem mem_map_self_append (pref : List Allocation) (x : Allocation) :
    x.allocId ∈ (pref ++ [x]).map Allocation.allocId := by
  induction pref with
  | nil => exact .head _
  | cons _ _ ih => exact .tail _ ih

/-- `findAllocation` skips `pref` when `x.allocId` is not in `pref`. -/
theorem findAllocation_append_of_not_in_prefix :
    ∀ (pref : List Allocation) (x : Allocation) (xs : List Allocation),
      natNotElem x.allocId (pref.map Allocation.allocId) = true →
      findAllocation x.allocId (pref ++ x :: xs) = some x
  | [], x, _, _ => by
    unfold findAllocation
    dsimp only [List.nil_append]
    rw [Nat.beq_refl]
    rfl
  | p :: ps, x, xs, hNot => by
    have hC := natNotElem_cons_ne hNot
    have hBeq : Nat.beq p.allocId x.allocId = false := by
      cases hEq : Nat.beq p.allocId x.allocId with
      | false => rfl
      | true => exact False.elim (hC.1 (Nat.eq_of_beq_eq_true hEq).symm)
    unfold findAllocation
    dsimp only [List.cons_append]
    rw [hBeq]
    exact findAllocation_append_of_not_in_prefix ps x xs hC.2

/-- Every allocation in `pref ++ xs` satisfying `allocIdsValid seen xs` is found
by `findAllocation a.allocId`. -/
theorem findAllocation_in_allocIdsValid (pref : List Allocation) :
    ∀ (xs : List Allocation) (seen : List AllocId),
      (∀ z, z ∈ seen →
        natNotElem z (pref.map Allocation.allocId) = true → False) →
      (∀ z, z ∈ pref.map Allocation.allocId → z ∈ seen) →
      allocIdsValid seen xs = true →
      ∀ a, a ∈ xs → findAllocation a.allocId (pref ++ xs) = some a
  | [], _, _, _, _, _, ha => by cases ha
  | x :: xs, seen, hSeenSub, hPrefSub, hValid, a, ha => by
    unfold allocIdsValid at hValid
    -- `&&` is left-associative: `(((!beq && notElem) && blt) && ble) && tail`
    have hHead := bool_and_left hValid
    have hValidTail := bool_and_right hValid
    have hRest2 := bool_and_left hHead
    have hRest1 := bool_and_left hRest2
    have hNotElem : natNotElem x.allocId seen = true := bool_and_right hRest1
    have hForallX := (natNotElem_iff_not_mem x.allocId seen).mp hNotElem
    cases ha with
    | head _ =>
      have hNotPref :
          natNotElem x.allocId (pref.map Allocation.allocId) = true :=
        natNotElem_of_forall_ne (fun y hy => hForallX y (hPrefSub y hy))
      exact findAllocation_append_of_not_in_prefix pref x xs hNotPref
    | tail _ hIn =>
      have hEq : pref ++ x :: xs = (pref ++ [x]) ++ xs := by
        rw [List.append_assoc]; rfl
      rw [hEq]
      exact findAllocation_in_allocIdsValid (pref ++ [x]) xs
        (x.allocId :: seen)
        (fun z hz hNot => by
          cases hz with
          | head _ =>
            exact (natNotElem_iff_not_mem x.allocId _).mp hNot x.allocId
              (mem_map_self_append pref x) rfl
          | tail _ hZ =>
            exact hSeenSub z hZ (natNotElem_of_forall_ne (fun w hw =>
              (natNotElem_iff_not_mem z _).mp hNot w
                (mem_map_append_left hw))))
        (fun z hz => by
          cases mem_map_reverse_append hz with
          | inl hEqZ => subst hEqZ; exact .head _
          | inr hInP => exact .tail _ (hPrefSub z hInP))
        hValidTail a hIn

/-- Suffix preservation for `extractCallerAllocations` when every suffix
allocation resolves to itself in `m.allocations`. -/
theorem extractCallerAllocations_suffix (m : MemoryState) :
    ∀ (pref suff : List Allocation),
      m.allocations = pref ++ suff →
      (∀ a, a ∈ suff → findAllocation a.allocId m.allocations = some a) →
      extractCallerAllocations m suff = suff
  | _, [], _, _ => rfl
  | pref, a :: rest, hEq, hFind => by
    have hFoundA : findAllocation a.allocId m.allocations = some a :=
      hFind a (.head _)
    have hTail : extractCallerAllocations m rest = rest :=
      extractCallerAllocations_suffix m (pref ++ [a]) rest
        (by rw [hEq, List.append_assoc]; rfl)
        (fun b hb => hFind b (.tail _ hb))
    change (findAllocation a.allocId m.allocations).getD a ::
      extractCallerAllocations m rest = a :: rest
    rw [hFoundA, hTail]
    rfl

/-- Any allocation returned by `findAllocation aid allocs` is in `allocs`. -/
theorem findAllocation_mem {aid : AllocId} :
    ∀ {allocs : List Allocation} {a : Allocation},
      findAllocation aid allocs = some a → a ∈ allocs
  | [], _, h => by cases h
  | x :: xs, a, h => by
    unfold findAllocation at h
    cases hEq : Nat.beq x.allocId aid with
    | true =>
      rw [hEq] at h
      cases h
      exact .head _
    | false =>
      rw [hEq] at h
      exact .tail _ (findAllocation_mem h)

/-- `extractCallerMemory cm (entryMemoryWithCaller cm) = cm` for every valid
caller memory. -/
theorem extractCallerMemory_entry (cm : CallerMemory)
    (hValid : validCallerMemory cm = true) :
    extractCallerMemory cm (entryMemoryWithCaller cm) = cm := by
  cases cm with
  | mk allocs =>
    unfold extractCallerMemory
    have hEq := extractCallerAllocations_suffix
      (entryMemoryWithCaller ⟨allocs⟩) [] allocs rfl
      (findAllocation_in_allocIdsValid [] allocs []
        (fun _ hz => by cases hz) (fun _ hz => by cases hz) hValid)
    rw [hEq]

/-- Every allocation in an `allocIdsValid seen allocs` list has
`bytes.length < isizeMaxBytes` (and hence `< 2^64`). -/
theorem allocIdsValid_bytes_lt_isize :
    ∀ (seen : List AllocId) (allocs : List Allocation),
      allocIdsValid seen allocs = true →
      ∀ a, a ∈ allocs → a.bytes.length < isizeMaxBytes
  | _, [], _, _, ha => by cases ha
  | seen, x :: xs, hValid, a, ha => by
    unfold allocIdsValid at hValid
    have hHead := bool_and_left hValid
    have hValidTail := bool_and_right hValid
    have hRest2 := bool_and_left hHead
    have hLen : Nat.blt x.bytes.length isizeMaxBytes = true :=
      bool_and_right hRest2
    cases ha with
    | head _ => exact lt_of_blt_true hLen
    | tail _ hIn => exact allocIdsValid_bytes_lt_isize _ xs hValidTail a hIn

/-- Compatibility corollary bounding allocation byte lengths below `2^64`. -/
theorem allocIdsValid_bytes_lt {seen : List AllocId} {allocs : List Allocation}
    (hValid : allocIdsValid seen allocs = true) {a : Allocation}
    (ha : a ∈ allocs) :
    a.bytes.length < Nat.pow 2 64 :=
  Nat.lt_trans
    (allocIdsValid_bytes_lt_isize seen allocs hValid a ha) (by decide)

/-- Every resolved `entryMemoryWithCaller cm` allocation has
`bytes.length < 2^64`. -/
theorem entryMemoryWithCaller_bytes_lt (cm : CallerMemory)
    (hValid : validCallerMemory cm = true) {aid : AllocId} {a : Allocation}
    (hFind :
      findAllocation aid (entryMemoryWithCaller cm).allocations = some a) :
    a.bytes.length < Nat.pow 2 64 :=
  allocIdsValid_bytes_lt hValid (findAllocation_mem hFind)

/-! ## Section 4: Byte Slices, Subslices, References, and Byte Bounds -/

/-- `isSliceAllInit` is preserved under taking a prefix of any length. -/
theorem isSliceAllInit_take :
    ∀ (n : Nat) (bs : List AllocByte),
      isSliceAllInit bs = true → isSliceAllInit (bs.take n) = true
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, .uninit :: _, h => by cases h
  | n + 1, .init _ _ :: rest, h => isSliceAllInit_take n rest h

/-- `isSliceAllInit` is preserved under dropping any prefix. -/
theorem isSliceAllInit_drop :
    ∀ (off : Nat) (bs : List AllocByte),
      isSliceAllInit bs = true → isSliceAllInit (bs.drop off) = true
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | _ + 1, .uninit :: _, h => by cases h
  | off + 1, .init _ _ :: rest, h => isSliceAllInit_drop off rest h

private theorem list_drop_nil {α : Type} :
    ∀ (n : Nat), ([].drop n : List α) = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem list_take_nil {α : Type} :
    ∀ (n : Nat), ([].take n : List α) = []
  | 0 => rfl
  | _ + 1 => rfl

private theorem list_take_take_le {α : Type} :
    ∀ (a b : Nat) (xs : List α), a ≤ b → (xs.take b).take a = xs.take a
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ + 1, _ + 1, [], _ => rfl
  | a + 1, b + 1, x :: xs, h => by
    dsimp only [List.take]
    exact congrArg (x :: ·)
      (list_take_take_le a b xs (Nat.le_of_succ_le_succ h))

private theorem list_take_drop {α : Type} :
    ∀ (o l : Nat) (xs : List α), (xs.take l).drop o = (xs.drop o).take (l - o)
  | 0, _, xs => by dsimp only [List.drop]; rw [Nat.sub_zero]
  | _ + 1, 0, xs => by
    rw [Nat.zero_sub]
    change ([].drop _ : List α) = [].take 0
    exact list_drop_nil _
  | _ + 1, _ + 1, [] => by
    change ([].drop _ : List α) = [].take _
    rw [list_drop_nil, list_take_nil]
  | o + 1, l + 1, _ :: xs => by
    dsimp only [List.take, List.drop]
    have hSub : l + 1 - (o + 1) = l - o := by rw [Nat.succ_sub_succ_eq_sub]
    rw [hSub]
    exact list_take_drop o l xs

private theorem list_drop_drop {α : Type} :
    ∀ (a b : Nat) (xs : List α), (xs.drop a).drop b = xs.drop (a + b)
  | 0, b, xs => by dsimp only [List.drop]; rw [Nat.zero_add]
  | a + 1, b, [] => by rw [list_drop_nil, list_drop_nil, list_drop_nil]
  | a + 1, b, _ :: xs => by
    dsimp only [List.drop]
    rw [Nat.succ_add]
    exact list_drop_drop a b xs

/-- Drop-take subslice initialization from initialization of a larger slice. -/
theorem isSliceAllInit_drop_take (base len off subLen : Nat)
    (bs : List AllocByte)
    (hSub : off + subLen ≤ len)
    (hInit : isSliceAllInit ((bs.drop base).take len) = true) :
    isSliceAllInit ((bs.drop (base + off)).take subLen) = true := by
  have hSubLe : subLen ≤ len - off :=
    Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact hSub)
  have hTake :
      (((bs.drop base).take len).drop off).take subLen =
        (bs.drop (base + off)).take subLen := by
    rw [list_take_drop, list_drop_drop, list_take_take_le _ _ _ hSubLe]
  rw [← hTake]
  exact isSliceAllInit_take subLen (((bs.drop base).take len).drop off)
    (isSliceAllInit_drop off ((bs.drop base).take len) hInit)

/-- Length of `(bs.drop off).take n` when `off + n ≤ bs.length`. -/
theorem list_drop_take_len {α : Type} :
    ∀ (off n : Nat) (bs : List α),
      off + n ≤ bs.length → ((bs.drop off).take n).length = n := by
  intro off n bs hLe
  induction off generalizing bs with
  | zero =>
    dsimp only [List.drop]
    induction n generalizing bs with
    | zero => rfl
    | succ k ih =>
      cases bs with
      | nil => cases hLe
      | cons _ rest =>
        dsimp only [List.take, List.length]
        exact congrArg Nat.succ (ih rest (Nat.le_of_succ_le_succ hLe))
  | succ k ih =>
    cases bs with
    | nil =>
      rw [Nat.succ_add] at hLe
      exact False.elim (Nat.not_succ_le_zero _ hLe)
    | cons _ rest =>
      dsimp only [List.drop, List.length] at hLe
      dsimp only [List.drop, List.length]
      apply ih rest
      rw [Nat.succ_add] at hLe
      exact Nat.le_of_succ_le_succ hLe

/-- Four-byte specialization of `list_drop_take_len`. -/
theorem list_drop_take_four_len (off : Nat) (bs : List AllocByte)
    (hLe : off + 4 ≤ bs.length) :
    ((bs.drop off).take 4).length = 4 :=
  list_drop_take_len off 4 bs hLe

/-- Destructure a 4-byte all-initialized `List AllocByte`. -/
theorem isSliceAllInit_take_four (bs : List AllocByte)
    (hLen : bs.length = 4) (hInit : isSliceAllInit bs = true) :
    ∃ b0 b1 b2 b3 p0 p1 p2 p3,
      bs = [.init b0 p0, .init b1 p1, .init b2 p2, .init b3 p3] := by
  cases bs with
  | nil => cases hLen
  | cons x0 r0 =>
    cases x0 with
    | uninit => exact Bool.noConfusion hInit
    | init b0 p0 =>
      cases r0 with
      | nil => cases hLen
      | cons x1 r1 =>
        cases x1 with
        | uninit => exact Bool.noConfusion hInit
        | init b1 p1 =>
          cases r1 with
          | nil => cases hLen
          | cons x2 r2 =>
            cases x2 with
            | uninit => exact Bool.noConfusion hInit
            | init b2 p2 =>
              cases r2 with
              | nil => cases hLen
              | cons x3 r3 =>
                cases x3 with
                | uninit => exact Bool.noConfusion hInit
                | init b3 p3 =>
                  cases r3 with
                  | nil => exact ⟨b0, b1, b2, b3, p0, p1, p2, p3, rfl⟩
                  | cons _ _ => cases hLen

/-- Strict upper bound `natOfLeBytes bs < 256 ^ bs.length` without
`Init.Data.Nat.Lemmas`. -/
theorem natOfLeBytes_lt : ∀ (bs : List UInt8),
    natOfLeBytes bs < Nat.pow 256 bs.length
  | [] => by unfold natOfLeBytes; decide
  | b :: rest => by
    unfold natOfLeBytes
    have hb : b.toNat < 256 := b.toBitVec.isLt
    have hr : natOfLeBytes rest + 1 ≤ Nat.pow 256 rest.length :=
      natOfLeBytes_lt rest
    have hStep :
        b.toNat + 256 * natOfLeBytes rest < 256 + 256 * natOfLeBytes rest :=
      Nat.add_lt_add_right hb (256 * natOfLeBytes rest)
    have hMul :
        256 + 256 * natOfLeBytes rest = 256 * (natOfLeBytes rest + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have hBound :
        256 * (natOfLeBytes rest + 1) ≤ 256 * Nat.pow 256 rest.length :=
      Nat.mul_le_mul_left 256 hr
    have hPow : 256 * Nat.pow 256 rest.length = Nat.pow 256 (rest.length + 1) :=
      Nat.mul_comm 256 (Nat.pow 256 rest.length)
    rw [hMul] at hStep
    dsimp only [List.length]
    rw [← hPow]
    exact Nat.lt_of_lt_of_le hStep hBound

/-- Four-byte little-endian decode fits strictly below `2^32`. -/
theorem decodeUInt_little_four_lt (b0 b1 b2 b3 : UInt8) :
    decodeUInt TargetEndian.little [b0, b1, b2, b3] < Nat.pow 2 32 := by
  unfold decodeUInt
  have hLt := natOfLeBytes_lt [b0, b1, b2, b3]
  have hEq : Nat.pow 256 [b0, b1, b2, b3].length = Nat.pow 2 32 := by
    change Nat.pow 256 4 = Nat.pow 2 32
    decide
  rw [hEq] at hLt
  exact hLt

/-- Exact value returned by `sliceFromRawPartsCheck` on `.ok`. -/
theorem sliceFromRawPartsCheck_ok_val {m : MemoryState} {isMut : Bool}
    {elemSize alignLog2 : Nat} {ptr : PtrVal} {len : UInt64} {val : Val}
    (h : sliceFromRawPartsCheck m isMut elemSize alignLog2 ptr len = .ok val) :
    val = .slicePtr ptr len := by
  unfold sliceFromRawPartsCheck at h
  cases hRaw : sliceRefRawCheck m isMut elemSize alignLog2 ptr len with
  | error k => rw [hRaw] at h; cases h
  | ok optAlloc =>
    rw [hRaw] at h
    cases optAlloc with
    | none => cases h; rfl
    | some a =>
      have ⟨_, hOk⟩ := ite_err_eq_ok h
      cases hOk
      rfl

/-- Weaken mutable `sliceRefRawCheck` to shared mode. -/
theorem sliceRefRawCheck_shared_of_mut {m : MemoryState}
    {elemSize alignLog2 : Nat} {ptr : PtrVal} {len : UInt64}
    {optAlloc : Option Allocation}
    (h : sliceRefRawCheck m true elemSize alignLog2 ptr len = .ok optAlloc) :
    sliceRefRawCheck m false elemSize alignLog2 ptr len = .ok optAlloc := by
  unfold sliceRefRawCheck at h
  unfold sliceRefRawCheck
  have ⟨hNotTot, h1⟩ := ite_err_eq_ok h
  rw [ite_bool_false hNotTot]
  cases hAid : ptr.allocId with
  | none => rw [hAid] at h1; exact h1
  | some aid =>
    rw [hAid] at h1
    dsimp only at h1
    dsimp only
    cases hFind : findAllocation aid m.allocations with
    | none => rw [hFind] at h1; dsimp only at h1; cases h1
    | some a =>
      rw [hFind] at h1
      dsimp only at h1
      dsimp only
      have ⟨hG1, h3⟩ := ite_err_eq_ok h1
      have ⟨_, h4⟩ := ite_err_eq_ok h3
      rw [ite_bool_false hG1,
        ite_bool_false
          (rfl : (false && Nat.blt 0 (len.toNat * elemSize) &&
            !Mutability.beq a.mutability .mut) = false)]
      exact h4

/-- Weaken mutable `sliceFromRawPartsCheck` to shared mode. -/
theorem sliceCheck_shared_of_mut {m : MemoryState} {elemSize alignLog2 : Nat}
    {ptr : PtrVal} {len : UInt64} {v : Val}
    (h : sliceFromRawPartsCheck m true elemSize alignLog2 ptr len = .ok v) :
    sliceFromRawPartsCheck m false elemSize alignLog2 ptr len = .ok v := by
  unfold sliceFromRawPartsCheck at h
  unfold sliceFromRawPartsCheck
  cases hRaw : sliceRefRawCheck m true elemSize alignLog2 ptr len with
  | error k => rw [hRaw] at h; cases h
  | ok optAlloc =>
    rw [hRaw] at h
    rw [sliceRefRawCheck_shared_of_mut hRaw]
    exact h

/-- Invert byte-slice `sliceFromRawPartsCheck m isMut 1 0 ptr len = .ok v`. -/
theorem sliceFromRawPartsCheck_u8_inv {m : MemoryState} {isMut : Bool}
    {ptr : PtrVal} {len : UInt64} {v : Val}
    (h : sliceFromRawPartsCheck m isMut 1 0 ptr len = .ok v) :
    v = .slicePtr ptr len ∧
    len.toNat < isizeMaxBytes ∧
    (ptr.allocId = none → ptr.offsetBytes.toNat ≠ 0 ∧ len.toNat = 0) ∧
    (∀ aid, ptr.allocId = some aid →
      ∃ a, findAllocation aid m.allocations = some a ∧
        a.live = true ∧
        ptr.offsetBytes.toNat + len.toNat ≤ a.bytes.length ∧
        (isMut = true → 0 < len.toNat → a.mutability = .mut) ∧
        isSliceAllInit
          ((a.bytes.drop ptr.offsetBytes.toNat).take len.toNat) = true) := by
  have hVal := sliceFromRawPartsCheck_ok_val h
  unfold sliceFromRawPartsCheck at h
  cases hRaw : sliceRefRawCheck m isMut 1 0 ptr len with
  | error k => rw [hRaw] at h; cases h
  | ok optAlloc =>
    rw [hRaw] at h
    unfold sliceRefRawCheck at hRaw
    have ⟨hNotTot, h1⟩ := ite_err_eq_ok hRaw
    have hTot : Nat.blt (len.toNat * 1) isizeMaxBytes = true := by
      cases hB : Nat.blt (len.toNat * 1) isizeMaxBytes with
      | true => rfl
      | false => rw [hB] at hNotTot; cases hNotTot
    have hLenLt : len.toNat < isizeMaxBytes := by
      rw [Nat.mul_one] at hTot
      exact lt_of_blt_true hTot
    refine ⟨hVal, hLenLt, ?_, ?_⟩
    · intro hNone
      rw [hNone] at h1
      dsimp only at h1
      have ⟨hOr, _⟩ := ite_err_eq_ok h1
      cases hNz : Nat.beq ptr.offsetBytes.toNat 0 with
      | true => rw [hNz] at hOr; cases hOr
      | false =>
        rw [hNz] at hOr
        refine ⟨(fun h0 => by rw [h0] at hNz; cases hNz), ?_⟩
        rw [Nat.mul_one] at hOr
        cases hZ : len.toNat with
        | zero => rfl
        | succ k =>
          have hPos : Nat.blt 0 (k + 1) = true :=
            blt_true_of_lt (Nat.succ_pos k)
          rw [hZ, hPos] at hOr
          cases hOr
    · intro aid hSome
      rw [hSome] at h1
      dsimp only at h1
      cases hFind : findAllocation aid m.allocations with
      | none => rw [hFind] at h1; dsimp only at h1; cases h1
      | some a =>
        rw [hFind] at h1
        dsimp only at h1
        have ⟨hG1, h3⟩ := ite_err_eq_ok h1
        have ⟨hG2, h4⟩ := ite_err_eq_ok h3
        cases h4
        have ⟨hG3, _⟩ := ite_err_eq_ok h
        have hLive : a.live = true := by
          cases hL : a.live with
          | true => rfl
          | false => rw [hL] at hG1; cases hG1
        have hBnd :
            isInBounds a ptr.offsetBytes.toNat (len.toNat * 1) = true := by
          cases hB : isInBounds a ptr.offsetBytes.toNat (len.toNat * 1) with
          | true => rfl
          | false => rw [hLive, hB] at hG1; cases hG1
        rw [Nat.mul_one] at hBnd
        have hMut' : isMut = true → 0 < len.toNat → a.mutability = .mut := by
          intro hm hPos
          subst hm
          have hPosBlt : Nat.blt 0 (len.toNat * 1) = true := by
            rw [Nat.mul_one]
            exact blt_true_of_lt hPos
          rw [hPosBlt] at hG2
          cases hM : Mutability.beq a.mutability .mut with
          | true => exact Mutability.beq_iff.mp hM
          | false => rw [hM] at hG2; cases hG2
        have hInit :
            isSliceAllInit
              ((a.bytes.drop ptr.offsetBytes.toNat).take len.toNat) = true := by
          rw [← Nat.mul_one len.toNat]
          cases hI : isSliceAllInit
              ((a.bytes.drop ptr.offsetBytes.toNat).take (len.toNat * 1)) with
          | true => rfl
          | false => rw [hI] at hG3; cases hG3
        exact ⟨a, rfl, hLive, Nat.le_of_ble_eq_true hBnd, hMut', hInit⟩

/-- Subslice preservation for `sliceFromRawPartsCheck m _ 1 0`: any subrange
`[off .. off + subLen]` of a valid byte slice `(ptr, len)` whose offset
fits in `UInt64` yields a valid byte slice. -/
theorem sliceFromRawPartsCheck_u8_to_subslice {m : MemoryState}
    {inMut outMut : Bool} {ptr : PtrVal} {len : UInt64} {v : Val}
    (off subLen : Nat)
    (hMut : outMut = true → inMut = true)
    (hSlice : sliceFromRawPartsCheck m inMut 1 0 ptr len = .ok v)
    (hSub : off + subLen ≤ len.toNat)
    (hOffLt : ptr.offsetBytes.toNat + off < Nat.pow 2 64) :
    sliceFromRawPartsCheck m outMut 1 0
      ⟨ptr.allocId, UInt64.ofNat (ptr.offsetBytes.toNat + off), ptr.width⟩
      (UInt64.ofNat subLen) =
    .ok (.slicePtr
      ⟨ptr.allocId, UInt64.ofNat (ptr.offsetBytes.toNat + off), ptr.width⟩
      (UInt64.ofNat subLen)) := by
  let ⟨_, hLenLt, hNoneInv, hSomeInv⟩ := sliceFromRawPartsCheck_u8_inv hSlice
  have hSubLeLen : subLen ≤ len.toNat :=
    Nat.le_trans (Nat.le_add_left subLen off) hSub
  have hSubLt64 : subLen < Nat.pow 2 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hSubLeLen hLenLt) (by decide)
  have hSubLenNat : (UInt64.ofNat subLen).toNat = subLen :=
    toNat_uint64_ofNat_lt hSubLt64
  have hSubIsize : subLen < isizeMaxBytes := Nat.lt_of_le_of_lt hSubLeLen hLenLt
  have hTotBlt :
      Nat.blt ((UInt64.ofNat subLen).toNat * 1) isizeMaxBytes = true := by
    rw [hSubLenNat, Nat.mul_one]
    exact blt_true_of_lt hSubIsize
  have hOffNat : (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat =
      ptr.offsetBytes.toNat + off :=
    toNat_uint64_ofNat_lt hOffLt
  unfold sliceFromRawPartsCheck sliceRefRawCheck
  dsimp only
  rw [hTotBlt]
  cases hAid : ptr.allocId with
  | none =>
    let ⟨hNz, hLen0⟩ := hNoneInv hAid
    rw [hLen0] at hSub
    have hOff0 : off = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right off subLen) hSub)
    have hSub0 : subLen = 0 :=
      Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_left subLen off) hSub)
    have hNzSub :
        Nat.beq (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat 0 =
          false := by
      rw [hOffNat, hOff0, Nat.add_zero]
      cases hEq : Nat.beq ptr.offsetBytes.toNat 0 with
      | false => rfl
      | true => exact False.elim (hNz (Nat.eq_of_beq_eq_true hEq))
    have hPos0 : Nat.blt 0 ((UInt64.ofNat subLen).toNat * 1) = false := by
      rw [hSubLenNat, hSub0, Nat.mul_one]
      rfl
    have hMod1 :
        Nat.beq (Nat.mod (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat
          (Nat.pow 2 0)) 0 = true := by
      have hM :
          Nat.mod (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat 1 = 0 :=
        Nat.mod_one _
      change Nat.beq (Nat.mod _ 1) 0 = true
      rw [hM]
      rfl
    dsimp only
    rw [hNzSub, hPos0, hMod1]
    rfl
  | some aid =>
    let ⟨a, hFind, hLive, hBnd, hMutIn, hInit⟩ := hSomeInv aid hAid
    dsimp only
    rw [hFind]
    dsimp only
    have hNotLive : (!a.live) = false := by rw [hLive]; rfl
    have hInBnd :
        isInBounds a (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat
          ((UInt64.ofNat subLen).toNat * 1) = true := by
      unfold isInBounds
      rw [hOffNat, hSubLenNat, Nat.mul_one, Nat.add_assoc]
      exact Nat.ble_eq_true_of_le
        (Nat.le_trans (Nat.add_le_add_left hSub ptr.offsetBytes.toNat) hBnd)
    have hAligned0 :
        isAligned a (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat 0 =
          true := by
      unfold isAligned
      have hMod :
          Nat.beq (Nat.mod (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat
            (Nat.pow 2 0)) 0 = true := by
        have hM :
            Nat.mod (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat 1 = 0 :=
          Nat.mod_one _
        change Nat.beq (Nat.mod _ 1) 0 = true
        rw [hM]
        rfl
      rw [Nat.ble_eq_true_of_le (Nat.zero_le _), hMod]
      rfl
    have hGuard1 :
        (!a.live ||
          !isInBounds a (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat
            ((UInt64.ofNat subLen).toNat * 1) ||
          !isAligned a (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat 0) =
          false := by
      rw [hNotLive, hInBnd, hAligned0]
      rfl
    have hGuard2 :
        (outMut && Nat.blt 0 ((UInt64.ofNat subLen).toNat * 1) &&
          !Mutability.beq a.mutability .mut) = false := by
      cases outMut with
      | false => rfl
      | true =>
        cases hSubZ : subLen with
        | zero => rfl
        | succ k =>
          have hSubLe : k + 1 ≤ len.toNat := by
            rw [← hSubZ]; exact hSubLeLen
          have hLenPos : 0 < len.toNat :=
            Nat.lt_of_lt_of_le (Nat.zero_lt_succ k) hSubLe
          rw [Mutability.beq_iff.mpr (hMutIn (hMut rfl) hLenPos)]
          cases Nat.blt 0 ((UInt64.ofNat (k + 1)).toNat * 1) <;> rfl
    have hInitSub : isSliceAllInit
        ((a.bytes.drop (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat).take
          ((UInt64.ofNat subLen).toNat * 1)) = true := by
      rw [hOffNat, hSubLenNat, Nat.mul_one]
      exact isSliceAllInit_drop_take
        ptr.offsetBytes.toNat len.toNat off subLen a.bytes hSub hInit
    have hNotInit : (!isSliceAllInit
        ((a.bytes.drop (UInt64.ofNat (ptr.offsetBytes.toNat + off)).toNat).take
          ((UInt64.ofNat subLen).toNat * 1))) = false := by
      rw [hInitSub]; rfl
    rw [ite_bool_false (rfl : (!true) = false),
      ite_bool_false hGuard1, ite_bool_false hGuard2]
    dsimp only
    rw [ite_bool_false hNotInit]

/-- `ptrAddInMem m 1 ptr off` succeeds at any subslice offset `off ≤ len.toNat`
of a valid `sliceFromRawPartsCheck m isMut 1 0 ptr len`. -/
theorem ptrAddInMem_u8_of_sliceCheck {m : MemoryState} {isMut : Bool}
    {ptr : PtrVal} {len : UInt64} {v : Val} (off : Nat)
    (hSlice : sliceFromRawPartsCheck m isMut 1 0 ptr len = .ok v)
    (hOffLe : off ≤ len.toNat) :
    ptrAddInMem m 1 ptr off =
      .ok ⟨ptr.allocId,
        UInt64.ofNat (ptr.offsetBytes.toNat + off), ptr.width⟩ := by
  let ⟨_, hLenLt, hNoneInv, hSomeInv⟩ := sliceFromRawPartsCheck_u8_inv hSlice
  have hDeltaLt : Nat.blt (off * 1) isizeMaxBytes = true := by
    rw [Nat.mul_one]
    exact blt_true_of_lt (Nat.lt_of_le_of_lt hOffLe hLenLt)
  unfold ptrAddInMem
  dsimp only
  rw [ite_bool_false (by rw [hDeltaLt]; rfl)]
  cases hPtr : ptr with
  | mk pAid pOff pW =>
    cases pAid with
    | none =>
      let ⟨_, hLen0⟩ := hNoneInv (by rw [hPtr])
      rw [hLen0] at hOffLe
      have hOff0 : off = 0 := Nat.eq_zero_of_le_zero hOffLe
      subst hOff0
      have hB0 : Nat.beq (0 * 1) 0 = true := rfl
      dsimp only
      rw [ite_bool_true hB0, Nat.add_zero, uint64_ofNat_toNat]
    | some aid =>
      let ⟨a, hFind, hLive, hBnd, _, _⟩ := hSomeInv aid (by rw [hPtr])
      dsimp only
      rw [hFind]
      dsimp only
      have hNotLive : (!a.live) = false := by rw [hLive]; rfl
      have hBle : Nat.ble (pOff.toNat + off * 1) a.bytes.length = true := by
        rw [Nat.mul_one]
        exact Nat.ble_eq_true_of_le
          (Nat.le_trans (Nat.add_le_add_left hOffLe _)
            (by rw [hPtr] at hBnd; exact hBnd))
      have hGuard :
          (!a.live || !Nat.ble (pOff.toNat + off * 1) a.bytes.length) =
            false := by
        rw [hNotLive, hBle]; rfl
      rw [ite_bool_false hGuard]
      rw [Nat.mul_one]

/-- `sliceFromRawPartsCheck` for `.i8` proves
`refValidInMem m reqMut (.slice (.int .i8 false))`. -/
theorem refValidInMem_of_sliceCheck {m : MemoryState} {reqMut : Mutability}
    {ptr : PtrVal} {len : UInt64} {v : Val}
    (h : sliceFromRawPartsCheck m (Mutability.beq reqMut .mut) 1 0 ptr len =
      .ok v) :
    refValidInMem m reqMut (.slice (.int .i8 false)) (.slicePtr ptr len) =
      .ok () := by
  unfold refValidInMem
  dsimp only
  rw [ite_bool_false
      (rfl : (!isSizedNoRefV2Ty (.int .i8 false) &&
        !isOwnedDataTyV2 (.int .i8 false)) = false),
    show layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ from rfl]
  dsimp only
  rw [h]

/-- Invert `refValidInMem m reqMut (.slice (.int .i8 false))`
back to `sliceFromRawPartsCheck`. -/
theorem sliceCheck_of_refValidInMem {m : MemoryState} {reqMut : Mutability}
    {ptr : PtrVal} {len : UInt64}
    (h : refValidInMem m reqMut (.slice (.int .i8 false)) (.slicePtr ptr len) =
      .ok ()) :
    sliceFromRawPartsCheck m (Mutability.beq reqMut .mut) 1 0 ptr len =
      .ok (.slicePtr ptr len) := by
  unfold refValidInMem at h
  dsimp only at h
  rw [ite_bool_false
      (rfl : (!isSizedNoRefV2Ty (.int .i8 false) &&
        !isOwnedDataTyV2 (.int .i8 false)) = false),
    show layoutOfTyV2 (.int .i8 false) = some ⟨1, 0⟩ from rfl] at h
  dsimp only at h
  cases hS : sliceFromRawPartsCheck m
      (Mutability.beq reqMut .mut) 1 0 ptr len with
  | error k => rw [hS] at h; cases h
  | ok v =>
    rw [sliceFromRawPartsCheck_ok_val hS]

/-- Weaken mutable `heapBufValidInMem` to shared mode. -/
theorem heapBufValidInMem_shared_of_mut {m : MemoryState} {elem : MirTy}
    {p : PtrVal} {cap len : UInt64}
    (h : heapBufValidInMem m true elem p cap len = .ok ()) :
    heapBufValidInMem m false elem p cap len = .ok () := by
  unfold heapBufValidInMem at h
  unfold heapBufValidInMem
  have ⟨hW, h1⟩ := ite_err_eq_ok h
  rw [ite_bool_false hW]
  cases hLay : layoutOfTyV2 elem with
  | none => rw [hLay] at h1; cases h1
  | some lay =>
    rw [hLay] at h1
    dsimp only at h1
    dsimp only
    have ⟨hLe, h2⟩ := ite_err_eq_ok h1
    have ⟨hCap, h3⟩ := ite_err_eq_ok h2
    rw [ite_bool_false hLe, ite_bool_false hCap]
    cases hZ : Nat.beq lay.size 0 with
    | true =>
      rw [hZ, ite_bool_true rfl] at h3
      rw [ite_bool_true rfl]
      exact h3
    | false =>
      rw [hZ, ite_bool_false rfl] at h3
      rw [ite_bool_false rfl]
      cases hC : Nat.beq cap.toNat 0 with
      | true =>
        rw [hC, ite_bool_true rfl] at h3
        rw [ite_bool_true rfl]
        exact h3
      | false =>
        rw [hC, ite_bool_false rfl] at h3
        rw [ite_bool_false rfl]
        cases hAid : p.allocId with
        | none => rw [hAid] at h3; cases h3
        | some aid =>
          rw [hAid] at h3
          dsimp only at h3
          dsimp only
          cases hFind : findAllocation aid m.allocations with
          | none => rw [hFind] at h3; dsimp only at h3; cases h3
          | some a =>
            rw [hFind] at h3
            dsimp only at h3
            dsimp only
            have ⟨hG, h4⟩ := ite_err_eq_ok h3
            have ⟨_, h5⟩ := ite_err_eq_ok h4
            rw [ite_bool_false hG,
              ite_bool_false
                (rfl : (false && !Mutability.beq a.mutability .mut) = false)]
            exact h5

/-- Weaken mutable `ownedHeapBufValidInMem` to shared mode. -/
theorem ownedHeapBufValidInMem_shared_of_mut {m : MemoryState} {elem : MirTy}
    {p : PtrVal} {cap len : UInt64}
    (h : ownedHeapBufValidInMem m true elem p cap len = .ok ()) :
    ownedHeapBufValidInMem m false elem p cap len = .ok () := by
  unfold ownedHeapBufValidInMem at h
  unfold ownedHeapBufValidInMem
  cases hB : heapBufValidInMem m true elem p cap len with
  | error k => rw [hB] at h; cases h
  | ok u =>
    rw [hB] at h
    rw [heapBufValidInMem_shared_of_mut hB]
    exact h

/-- Weaken mutable `boxPointeeValidInMem` to shared mode. -/
theorem boxPointeeValidInMem_shared_of_mut {m : MemoryState} {pt : MirTy}
    {p : PtrVal} {optLen : Option UInt64}
    (h : boxPointeeValidInMem m true pt p optLen = .ok ()) :
    boxPointeeValidInMem m false pt p optLen = .ok () := by
  unfold boxPointeeValidInMem at h
  unfold boxPointeeValidInMem
  cases pt with
  | slice elem =>
    cases optLen with
    | none =>
      dsimp only at h
      have ⟨hU, _⟩ := ite_err_eq_ok h
      cases hU
    | some len =>
      dsimp only at h
      dsimp only
      exact ownedHeapBufValidInMem_shared_of_mut h
  | int _ _ | bool | char | ordering | unit | tuple _ | enum _
  | unsupported | ref _ _ | rawPtr _ _ | rangeTo _ | rangeFrom _
  | array _ _ | never | option _ | range _ | vec _ | box _
  | struct_ _ _ | str | recAdt _ _ | recSelf _ | adtEnum _ _ | dynTrait _ | dynMetadata _ =>
    cases optLen with
    | none =>
      dsimp only at h
      dsimp only
      have ⟨hU, h1⟩ := ite_err_eq_ok h
      rw [ite_bool_false hU]
      exact ownedHeapBufValidInMem_shared_of_mut h1
    | some len => cases h

/-- `recAllValsV2` is monotone in its check. -/
theorem recAllValsV2_mono
    {f g : List AllocId → Val → Except FaultKind (List AllocId)}
    (hfg : ∀ vis v r, f vis v = .ok r → g vis v = .ok r) :
    ∀ vis vs r, recAllValsV2 f vis vs = .ok r → recAllValsV2 g vis vs = .ok r
  | _, [], _, h => h
  | vis, v :: vs, r, h => by
    dsimp only [recAllValsV2] at h
    dsimp only [recAllValsV2]
    cases hf : f vis v with
    | error k => rw [hf] at h; cases h
    | ok vis' =>
      rw [hf] at h
      rw [hfg vis v vis' hf]
      exact recAllValsV2_mono hfg vis' vs r h

/-- Weaken a mutable `recEnterBufV2` to shared mode, given the same
weakening for the walk it hands the buffer's elements to. -/
theorem recEnterBufV2_shared_of_mut {m : MemoryState}
    {hT hF : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    (hRec : ∀ vis t v r, hT vis t v = .ok r → hF vis t v = .ok r)
    {vis : List AllocId} {elem : MirTy} {p : PtrVal} {cap len : UInt64}
    {r : List AllocId}
    (h : recEnterBufV2 m true hT vis elem p cap len = .ok r) :
    recEnterBufV2 m false hF vis elem p cap len = .ok r := by
  have hBody : ∀ vis' : List AllocId,
      (match ownedHeapBufValidInMem m true elem p cap len with
       | Except.error k => Except.error k
       | Except.ok () =>
         if !tyHasHeapHandleV2 elem then
           Except.ok vis'
         else
           match heapElemsOfV2 m elem p len.toNat with
           | Except.error k => Except.error k
           | Except.ok vs => recAllValsV2 (fun vs' v => hT vs' elem v) vis' vs) =
        Except.ok r →
      (match ownedHeapBufValidInMem m false elem p cap len with
       | Except.error k => Except.error k
       | Except.ok () =>
         if !tyHasHeapHandleV2 elem then
           Except.ok vis'
         else
           match heapElemsOfV2 m elem p len.toNat with
           | Except.error k => Except.error k
           | Except.ok vs => recAllValsV2 (fun vs' v => hF vs' elem v) vis' vs) =
        Except.ok r := by
    intro vis' hIn
    cases hB : ownedHeapBufValidInMem m true elem p cap len with
    | error k => rw [hB] at hIn; cases hIn
    | ok u =>
      cases u
      rw [hB] at hIn
      rw [ownedHeapBufValidInMem_shared_of_mut hB]
      dsimp only at hIn
      dsimp only
      cases hH : tyHasHeapHandleV2 elem with
      | false =>
        rw [hH, ite_bool_true (rfl : (!false) = true)] at hIn
        rw [ite_bool_true (rfl : (!false) = true)]
        exact hIn
      | true =>
        rw [hH, ite_bool_false (rfl : (!true) = false)] at hIn
        rw [ite_bool_false (rfl : (!true) = false)]
        cases hE : heapElemsOfV2 m elem p len.toNat with
        | error k => rw [hE] at hIn; cases hIn
        | ok vs =>
          rw [hE] at hIn
          exact recAllValsV2_mono (fun vis v r hv => hRec vis elem v r hv)
            vis' vs r hIn
  unfold recEnterBufV2 at h
  unfold recEnterBufV2
  dsimp only at h
  dsimp only
  cases hPid : p.allocId with
  | none =>
    rw [hPid] at h
    dsimp only at h
    dsimp only
    exact hBody vis h
  | some aid =>
    rw [hPid] at h
    dsimp only at h
    dsimp only
    cases hC : allocIdListContains aid vis with
    | true =>
      rw [hC] at h
      cases h
    | false =>
      rw [hC] at h
      exact hBody (aid :: vis) h

mutual
  /-- Weaken a mutable `recOwnedWalkV2` to shared mode, given the same
  weakening for the walk it hands heap buffers to. -/
  theorem recOwnedWalkV2_shared_of_mut {m : MemoryState}
      {hT hF : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hRec : ∀ vis t v r, hT vis t v = .ok r → hF vis t v = .ok r) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (ty : MirTy)
        (v : Val) (r : List AllocId),
        recOwnedWalkV2 m true hT self vis ty v = .ok r →
        recOwnedWalkV2 m false hF self vis ty v = .ok r
    | _, vis, .recAdt j defn, v, r, h =>
      recOwnedWalkV2_shared_of_mut hRec (some (j, defn)) vis defn v r h
    | self, vis, .vec e, v, r, h => by
      cases v with
      | vec p cap len =>
        dsimp only [recOwnedWalkV2] at h
        dsimp only [recOwnedWalkV2]
        cases hR : recResolveV2 self e with
        | none => rw [hR] at h; cases h
        | some e' =>
          rw [hR] at h
          cases hCap : Nat.blt cap.toNat isizeMaxBytes with
          | false => rw [hCap] at h; cases h
          | true =>
            rw [hCap] at h
            exact recEnterBufV2_shared_of_mut hRec h
      | _ => cases h
    | self, vis, .box (.slice e), .boxPtr p (some len), r, h => by
      dsimp only [recOwnedWalkV2] at h
      dsimp only [recOwnedWalkV2]
      cases hR : recResolveV2 self e with
      | none => rw [hR] at h; cases h
      | some e' =>
        rw [hR] at h
        exact recEnterBufV2_shared_of_mut hRec h
    | _, _, .box (.int _ _), .boxPtr _ (some _), _, h
    | _, _, .box .bool, .boxPtr _ (some _), _, h
    | _, _, .box .char, .boxPtr _ (some _), _, h
    | _, _, .box .ordering, .boxPtr _ (some _), _, h
    | _, _, .box .unit, .boxPtr _ (some _), _, h
    | _, _, .box .never, .boxPtr _ (some _), _, h
    | _, _, .box (.enum _), .boxPtr _ (some _), _, h
    | _, _, .box (.tuple _), .boxPtr _ (some _), _, h
    | _, _, .box (.ref _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.rawPtr _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.array _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.vec _), .boxPtr _ (some _), _, h
    | _, _, .box (.box _), .boxPtr _ (some _), _, h
    | _, _, .box (.rangeTo _), .boxPtr _ (some _), _, h
    | _, _, .box (.rangeFrom _), .boxPtr _ (some _), _, h
    | _, _, .box (.range _), .boxPtr _ (some _), _, h
    | _, _, .box (.option _), .boxPtr _ (some _), _, h
    | _, _, .box (.struct_ _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.recAdt _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.recSelf _), .boxPtr _ (some _), _, h
    | _, _, .box (.adtEnum _ _), .boxPtr _ (some _), _, h
    | _, _, .box (.dynTrait _), .boxPtr _ (some _), _, h
    | _, _, .box (.dynMetadata _), .boxPtr _ (some _), _, h
    | _, _, .box .unsupported, .boxPtr _ (some _), _, h => by
      cases h
    | self, vis, .box pt, .boxPtr p none, r, h => by
      cases pt <;>
      (dsimp only [recOwnedWalkV2] at h
       dsimp only [recOwnedWalkV2]
       cases hR : recResolveV2 self _ with
       | none => rw [hR] at h; cases h
       | some pt' =>
         rw [hR] at h
         dsimp only at h
         dsimp only
         have ⟨hU, h⟩ := ite_err_eq_ok h
         rw [ite_bool_false hU]
         exact recEnterBufV2_shared_of_mut hRec h)
    | _, _, .box pt, .scalar _, _, h
    | _, _, .box pt, .bool _, _, h
    | _, _, .box pt, .char _, _, h
    | _, _, .box pt, .ordering _, _, h
    | _, _, .box pt, .unit, _, h
    | _, _, .box pt, .enumVal _ _, _, h
    | _, _, .box pt, .ptr _, _, h
    | _, _, .box pt, .slicePtr _ _, _, h
    | _, _, .box pt, .dynPtr _ _, _, h
    | _, _, .box pt, .dynMeta _, _, h
    | _, _, .box pt, .rangeTo _, _, h
    | _, _, .box pt, .rangeFrom _, _, h
    | _, _, .box pt, .range _ _, _, h
    | _, _, .box pt, .tuple _, _, h
    | _, _, .box pt, .array _, _, h
    | _, _, .box pt, .bytes _, _, h
    | _, _, .box pt, .optionVal _, _, h
    | _, _, .box pt, .vec _ _ _, _, h
    | _, _, .box pt, .adtVal _ _, _, h => by
      cases pt <;> cases h
    | self, vis, .struct_ _ fs, v, r, h => by
      cases v with
      | tuple vs =>
        exact recOwnedWalkListV2_shared_of_mut hRec self vis fs vs r h
      | _ => cases h
    | self, vis, .tuple fs, v, r, h => by
      cases v with
      | tuple vs =>
        exact recOwnedWalkListV2_shared_of_mut hRec self vis fs vs r h
      | _ => cases h
    | self, vis, .option inner, v, r, h => by
      cases v with
      | optionVal o =>
        cases o with
        | none => exact h
        | some iv =>
          exact recOwnedWalkV2_shared_of_mut hRec self vis inner iv r h
      | _ => cases h
    | self, vis, .array elem n, v, r, h => by
      cases v with
      | array vs =>
        dsimp only [recOwnedWalkV2] at h
        dsimp only [recOwnedWalkV2]
        cases hR : recResolveV2 self elem with
        | none => rw [hR] at h; cases h
        | some _ =>
          rw [hR] at h
          dsimp only at h
          dsimp only
          cases hL : Nat.beq vs.length n with
          | false =>
            rw [hL, ite_bool_true (rfl : (!false) = true)] at h
            cases h
          | true =>
            rw [hL, ite_bool_false (rfl : (!true) = false)] at h
            rw [ite_bool_false (rfl : (!true) = false)]
            exact recAllValsV2_mono
              (fun vis' v r hv =>
                recOwnedWalkV2_shared_of_mut hRec self vis' elem v r hv)
              vis vs r h
      | _ => cases h
    | self, vis, .adtEnum _ ts, v, r, h => by
      cases v with
      | adtVal i p =>
        exact recOwnedWalkNthV2_shared_of_mut hRec self vis p i ts r h
      | _ => cases h
    | _, _, .recSelf _, _, _, h => by cases h
    | _, _, .int _ _, v, _, h | _, _, .bool, v, _, h | _, _, .char, v, _, h
    | _, _, .ordering, v, _, h | _, _, .unit, v, _, h
    | _, _, .never, v, _, h | _, _, .enum _, v, _, h
    | _, _, .ref _ _, v, _, h | _, _, .rawPtr _ _, v, _, h
    | _, _, .slice _, v, _, h
    | _, _, .rangeTo _, v, _, h | _, _, .rangeFrom _, v, _, h
    | _, _, .range _, v, _, h | _, _, .unsupported, v, _, h
    | _, _, .dynTrait _, v, _, h | _, _, .dynMetadata _, v, _, h
    | _, _, .str, v, _, h => by
      cases v <;> exact h

  /-- List form of `recOwnedWalkV2_shared_of_mut`. -/
  theorem recOwnedWalkListV2_shared_of_mut {m : MemoryState}
      {hT hF : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hRec : ∀ vis t v r, hT vis t v = .ok r → hF vis t v = .ok r) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (ts : List MirTy)
        (vs : List Val) (r : List AllocId),
        recOwnedWalkListV2 m true hT self vis ts vs = .ok r →
        recOwnedWalkListV2 m false hF self vis ts vs = .ok r
    | _, _, [], [], _, h => h
    | _, _, [], _ :: _, _, h => by cases h
    | _, _, _ :: _, [], _, h => by cases h
    | self, vis, t :: ts, v :: vs, r, h => by
      dsimp only [recOwnedWalkListV2] at h
      dsimp only [recOwnedWalkListV2]
      cases hW : recOwnedWalkV2 m true hT self vis t v with
      | error k => rw [hW] at h; cases h
      | ok vis' =>
        rw [hW] at h
        rw [recOwnedWalkV2_shared_of_mut hRec self vis t v vis' hW]
        exact recOwnedWalkListV2_shared_of_mut hRec self vis' ts vs r h

  /-- Variant form of `recOwnedWalkV2_shared_of_mut`. -/
  theorem recOwnedWalkNthV2_shared_of_mut {m : MemoryState}
      {hT hF : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hRec : ∀ vis t v r, hT vis t v = .ok r → hF vis t v = .ok r) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (p : Val)
        (i : Nat) (ts : List MirTy) (r : List AllocId),
        recOwnedWalkNthV2 m true hT self vis p i ts = .ok r →
        recOwnedWalkNthV2 m false hF self vis p i ts = .ok r
    | _, _, _, _, [], _, h => by cases h
    | self, vis, p, 0, t :: _, r, h =>
      recOwnedWalkV2_shared_of_mut hRec self vis t p r h
    | self, vis, p, i + 1, _ :: ts, r, h =>
      recOwnedWalkNthV2_shared_of_mut hRec self vis p i ts r h
end

/-- Weaken a mutable fuelled `recOwnedValidAtV2` to shared mode. -/
theorem recOwnedValidAtV2_shared_of_mut {m : MemoryState} :
    ∀ (fuel : Nat) (vis : List AllocId) (ty : MirTy) (v : Val)
      (r : List AllocId),
      recOwnedValidAtV2 m true fuel vis ty v = .ok r →
      recOwnedValidAtV2 m false fuel vis ty v = .ok r
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, vis, ty, v, r, h =>
    recOwnedWalkV2_shared_of_mut
      (fun vis' t' v' r' hv =>
        recOwnedValidAtV2_shared_of_mut fuel vis' t' v' r' hv)
      none vis ty v r h

/-- Weaken mutable `recOwnedValidFromV2` to shared mode. -/
theorem recOwnedValidFromV2_shared_of_mut {m : MemoryState}
    {vis : List AllocId} {ty : MirTy} {v : Val}
    (h : recOwnedValidFromV2 m true vis ty v = .ok ()) :
    recOwnedValidFromV2 m false vis ty v = .ok () := by
  unfold recOwnedValidFromV2 at h
  unfold recOwnedValidFromV2
  cases hA : recOwnedValidAtV2 m true (m.allocations.length + 2) vis ty v with
  | error k => rw [hA] at h; cases h
  | ok r =>
    rw [recOwnedValidAtV2_shared_of_mut _ _ _ _ _ hA]

/-- Weaken mutable `recOwnedValidV2` to shared mode. -/
theorem recOwnedValidV2_shared_of_mut {m : MemoryState} {ty : MirTy}
    {v : Val} (h : recOwnedValidV2 m true ty v = .ok ()) :
    recOwnedValidV2 m false ty v = .ok () := by
  unfold recOwnedValidV2 at h
  unfold recOwnedValidV2
  cases hA : recOwnedValidAtV2 m true (m.allocations.length + 2) [] ty v with
  | error k => rw [hA] at h; cases h
  | ok r =>
    rw [recOwnedValidAtV2_shared_of_mut _ _ _ _ _ hA]

/-- Weaken mutable `ownedValidInMem` to shared mode. -/
theorem ownedValidInMem_shared_of_mut {m : MemoryState} (ty : MirTy)
    (v : Val) (h : ownedValidInMem m true ty v = .ok ()) :
    ownedValidInMem m false ty v = .ok () :=
  recOwnedValidV2_shared_of_mut h

private noncomputable def isIntMirTy : MirTy → Bool
  | .int _ _ => true
  | .bool | .unit | .never | .char | .str | .ordering | .enum _
  | .rawPtr _ _ | .ref _ _ | .slice _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .adtEnum _ _
  | .dynTrait _ | .dynMetadata _
  | .unsupported => false

private noncomputable def isSharedIntRef : MirTy → Bool
  | .ref .shared pt => isIntMirTy pt
  | .ref .mut _
  | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
  | .enum _ | .rawPtr _ _ | .slice _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .adtEnum _ _
  | .dynTrait _ | .dynMetadata _
  | .unsupported => false

private noncomputable def isRefOrStrTy : MirTy → Bool
  | .ref _ _ => true
  | .str => true
  | .bool | .int _ _ | .unit | .never | .char | .ordering | .enum _
  | .rawPtr _ _ | .slice _ | .rangeTo _ | .rangeFrom _ | .range _
  | .option _ | .tuple _ | .array _ _ | .vec _ | .box _ | .struct_ _ _
  | .recAdt _ _ | .recSelf _ | .adtEnum _ _
  | .dynTrait _ | .dynMetadata _ | .unsupported => false

private noncomputable def isSliceTy : MirTy → Bool
  | .slice _ => true
  | .bool | .int _ _ | .unit | .never | .char | .str | .ordering
  | .enum _ | .rawPtr _ _ | .ref _ _ | .rangeTo _ | .rangeFrom _
  | .range _ | .option _ | .tuple _ | .array _ _ | .vec _ | .box _
  | .struct_ _ _ | .recAdt _ _ | .recSelf _ | .adtEnum _ _
  | .dynTrait _ | .dynMetadata _
  | .unsupported => false

private noncomputable def isPtrOrSliceVal : Val → Bool
  | .ptr _ => true
  | .slicePtr _ _ => true
  | .scalar _ | .bool _ | .char _ | .ordering _ | .unit | .enumVal _ _
  | .rangeTo _ | .rangeFrom _ | .range _ _ | .optionVal _ | .tuple _
  | .array _ | .vec _ _ _ | .boxPtr _ _ | .bytes _ | .adtVal _ _
  | .dynPtr _ _ | .dynMeta _ => false

private theorem bool_false_ne_true : false ≠ true := Bool.noConfusion

private theorem eq_ptr_or_slicePtr_of_isPtrOrSliceVal {v : Val} :
    isPtrOrSliceVal v = true →
    (∃ p, v = .ptr p) ∨ (∃ p len, v = .slicePtr p len) := by
  cases v with
  | ptr p => intro _; exact Or.inl ⟨p, rfl⟩
  | slicePtr p len => intro _; exact Or.inr ⟨p, len, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_slice_of_isSliceTy {t : MirTy} :
    isSliceTy t = true → ∃ elem, t = .slice elem := by
  cases t with
  | slice elem => intro _; exact ⟨elem, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_int_of_isIntMirTy {t : MirTy} :
    isIntMirTy t = true → ∃ w s, t = .int w s := by
  cases t with
  | int w s => intro _; exact ⟨w, s, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_ref_or_str_of_isRefOrStrTy {t : MirTy} :
    isRefOrStrTy t = true → t = .str ∨ ∃ rm rpt, t = .ref rm rpt := by
  cases t with
  | str => intro _; exact Or.inl rfl
  | ref rm rpt => intro _; exact Or.inr ⟨rm, rpt, rfl⟩
  | _ => exact Function.comp False.elim bool_false_ne_true

private theorem eq_shared_int_ref_of_isSharedIntRef {rm : Mutability}
    {rpt : MirTy} :
    isSharedIntRef (.ref rm rpt) = true →
    rm = .shared ∧ ∃ w s, rpt = .int w s := by
  cases rm with
  | «mut» => exact Function.comp False.elim bool_false_ne_true
  | shared =>
    cases rpt with
    | int w s => intro _; exact ⟨rfl, w, s, rfl⟩
    | _ => exact Function.comp False.elim bool_false_ne_true

private noncomputable def sliceNonIntBody (m : MemoryState) (isMut : Bool)
    (elem : MirTy) (lay : LayoutData) (p : PtrVal) (len : UInt64) :
    Except FaultKind Unit :=
  if Nat.blt 0 len.toNat && !isInhabitedV2Ty elem then
    .error .undefined
  else
    match sliceRefRawCheck m isMut lay.size lay.alignLog2 p len with
    | .error k => .error k
    | .ok optAlloc =>
      if Nat.beq len.toNat 0 || Nat.beq lay.size 0 then .ok ()
      else match optAlloc with
        | none => .error .undefined
        | some a =>
          match validateSliceElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
              len.toNat with
          | .error k => .error k
          | .ok () =>
            if !tyHasHeapHandleV2 elem then .ok ()
            else match decodeElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
                len.toNat with
              | .error k => .error k
              | .ok vs =>
                match recAllValsV2
                    (fun vis v => recOwnedValidAtV2 m isMut
                      (m.allocations.length + 2) vis elem v)
                    [a.allocId] vs with
                | .ok _ => .ok ()
                | .error k => .error k

private noncomputable def refPtrBody (m : MemoryState) (reqMut : Mutability)
    (pointee : MirTy) (p : PtrVal) : Except FaultKind Unit :=
  if !isSupportedV2PointeeTy pointee && !isOwnedDataTyV2 pointee then
    .error .unsupported
  else
    match layoutOfTyV2 pointee with
    | none => .error .unsupported
    | some lay =>
      match p.allocId with
      | none =>
        if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 lay.size then
          .error .undefined
        else if !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0 then
          .error .undefined
        else match decodeValV2 profileV2TargetEndian pointee [] with
          | .ok (some decVal) =>
            ownedValidInMem m (Mutability.beq reqMut .mut) pointee decVal
          | .ok none => .error .undefined
          | .error k => .error k
      | some aid =>
        match findAllocation aid m.allocations with
        | none => .error .undefined
        | some a =>
          if !a.live || !isInBounds a p.offsetBytes.toNat lay.size ||
              !isAligned a p.offsetBytes.toNat lay.alignLog2 then
            .error .undefined
          else if Mutability.beq reqMut .mut && Nat.blt 0 lay.size &&
              !Mutability.beq a.mutability .mut then
            .error .undefined
          else
            let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take lay.size
            match decodeValV2 profileV2TargetEndian pointee sliceBytes with
            | .ok (some decVal) =>
              recOwnedValidFromV2 m (Mutability.beq reqMut .mut) [aid] pointee decVal
            | .ok none => .error .undefined
            | .error k => .error k

private noncomputable def refNestedRefBody (m : MemoryState)
    (reqMut innerMut : Mutability) (innerPt : MirTy) (p : PtrVal) :
    Except FaultKind Unit :=
  if !Mutability.beq reqMut .shared || !isNestedRefInnerPointeeV2 innerPt then
    .error .unsupported
  else
    match p.allocId with
    | none => .error .undefined
    | some aid =>
      match findAllocation aid m.allocations with
      | none => .error .undefined
      | some a =>
        if !a.live || !isInBounds a p.offsetBytes.toNat 8 ||
            !isAligned a p.offsetBytes.toNat 3 then
          .error .undefined
        else
          let sliceBytes := (a.bytes.drop p.offsetBytes.toNat).take 8
          match decodeValV2 profileV2TargetEndian (.ref innerMut innerPt)
              sliceBytes with
          | .ok (some (.ptr innerP)) =>
            ptrValidInMemFromV2 m (Mutability.beq innerMut .mut) [aid] innerPt innerP
          | .ok (some (.scalar _)) | .ok (some (.bool _)) | .ok (some (.char _))
          | .ok (some (.ordering _)) | .ok (some .unit) | .ok (some (.enumVal _ _))
          | .ok (some (.slicePtr _ _)) | .ok (some (.rangeTo _))
          | .ok (some (.rangeFrom _)) | .ok (some (.range _ _))
          | .ok (some (.optionVal _)) | .ok (some (.tuple _))
          | .ok (some (.array _)) | .ok (some (.vec _ _ _))
          | .ok (some (.boxPtr _ _)) | .ok (some (.bytes _))
          | .ok (some (.adtVal _ _)) | .ok (some (.dynPtr _ _))
          | .ok (some (.dynMeta _)) => .error .unsupported
          | .ok none => .error .undefined
          | .error k => .error k

private theorem refValidInMem_slice_int_eq (m : MemoryState)
    (reqMut : Mutability) (w : IntWidth) (s : Bool) (p : PtrVal)
    (len : UInt64) :
    refValidInMem m reqMut (.slice (.int w s)) (.slicePtr p len) =
      if !isSizedNoRefV2Ty (.int w s) && !isOwnedDataTyV2 (.int w s) then
        .error .unsupported
      else match layoutOfTyV2 (.int w s) with
        | none => .error .unsupported
        | some lay =>
          match sliceFromRawPartsCheck m (Mutability.beq reqMut .mut) lay.size
              lay.alignLog2 p len with
          | .error k => .error k
          | .ok _ => .ok () := rfl

private theorem refValidInMem_slice_nonint_eq (m : MemoryState)
    (reqMut : Mutability) (elem : MirTy) (p : PtrVal) (len : UInt64)
    (hNotInt : isIntMirTy elem = false) :
    refValidInMem m reqMut (.slice elem) (.slicePtr p len) =
      if !isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem then
        .error .unsupported
      else match layoutOfTyV2 elem with
        | none => .error .unsupported
        | some lay =>
          sliceNonIntBody m (Mutability.beq reqMut .mut) elem lay p len := by
  cases elem with
  | int _ _ => cases hNotInt
  | _ => rfl

private theorem refValidInMem_other_val_err (m : MemoryState)
    (reqMut : Mutability) (pointee : MirTy) (v : Val)
    (hNot : isPtrOrSliceVal v = false) :
    refValidInMem m reqMut pointee v = .error .unsupported := by
  cases v with
  | ptr _ => cases hNot
  | slicePtr _ _ => cases hNot
  | _ =>
    cases pointee with
    | ref rm rpt => cases rm <;> (cases rpt <;> rfl)
    | _ => rfl

private theorem refValidInMem_ptr_eq (m : MemoryState) (reqMut : Mutability)
    (pointee : MirTy) (p : PtrVal) (hNotRS : isRefOrStrTy pointee = false) :
    refValidInMem m reqMut pointee (.ptr p) =
      refPtrBody m reqMut pointee p := by
  cases pointee with
  | ref _ _ => cases hNotRS
  | str => cases hNotRS
  | _ => rfl

private theorem refValidInMem_nestedRef_eq (m : MemoryState)
    (reqMut innerMut : Mutability) (innerPt : MirTy) (p : PtrVal)
    (hNotSR : isSharedIntRef (.ref innerMut innerPt) = false) :
    refValidInMem m reqMut (.ref innerMut innerPt) (.ptr p) =
      refNestedRefBody m reqMut innerMut innerPt p := by
  cases h1 : (!Mutability.beq reqMut .shared || !isNestedRefInnerPointeeV2 innerPt) with
  | true =>
    cases innerMut with
    | «mut» =>
      unfold refValidInMem refNestedRefBody; dsimp only; rw [h1]; rfl
    | shared =>
      cases innerPt with
      | int _ _ => cases hNotSR
      | _ => unfold refValidInMem refNestedRefBody; dsimp only; rw [h1]; rfl
  | false =>
    cases p with | mk pAid pOff pW =>
    cases pAid with
    | none =>
      cases innerMut with
      | «mut» => rfl
      | shared =>
        cases innerPt with
        | int _ _ => cases hNotSR
        | _ => rfl
    | some aid =>
      cases hF : findAllocation aid m.allocations with
      | none =>
        cases innerMut with
        | «mut» =>
          unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]
        | shared =>
          cases innerPt with
          | int _ _ => cases hNotSR
          | _ => unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]
      | some a =>
        cases hB : (!a.live || !isInBounds a pOff.toNat 8 || !isAligned a pOff.toNat 3) with
        | true =>
          cases innerMut with
          | «mut» =>
            unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB]; rfl
          | shared =>
            cases innerPt with
            | int _ _ => cases hNotSR
            | _ => unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB]; rfl
        | false =>
          cases hDec : decodeValV2 profileV2TargetEndian (.ref innerMut innerPt)
              ((a.bytes.drop pOff.toNat).take 8) with
          | error k =>
            cases innerMut with
            | «mut» =>
              unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec]
            | shared =>
              cases innerPt with
              | int _ _ => cases hNotSR
              | _ => unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec]
          | ok opt =>
            cases opt with
            | none =>
              cases innerMut with
              | «mut» =>
                unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec]
              | shared =>
                cases innerPt with
                | int _ _ => cases hNotSR
                | _ => unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec]
            | some dv =>
              cases dv <;> (
                cases innerMut with
                | «mut» =>
                  unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec]
                | shared =>
                  cases innerPt with
                  | int _ _ => cases hNotSR
                  | _ => unfold refValidInMem refNestedRefBody; dsimp only; rw [h1, hF]; dsimp only; rw [hB, hDec])

private theorem refValidInMem_mut_ref_or_str_ptr_err (m : MemoryState)
    (pointee : MirTy) (p : PtrVal) (hRS : isRefOrStrTy pointee = true) :
    refValidInMem m .mut pointee (.ptr p) = .error .unsupported := by
  cases pointee with
  | str => rfl
  | ref rm rpt =>
    cases rm with
    | «mut» => rfl
    | shared =>
      cases rpt with
      | int _ _ => rfl
      | _ => rfl
  | _ => cases hRS

private theorem refValidInMem_mut_nonSlice_slicePtr_err (m : MemoryState)
    (pointee : MirTy) (p : PtrVal) (len : UInt64)
    (hNot : isSliceTy pointee = false) :
    refValidInMem m .mut pointee (.slicePtr p len) = .error .unsupported := by
  cases pointee with
  | slice _ => cases hNot
  | str => rfl
  | ref rm rpt => cases rm <;> (cases rpt <;> rfl)
  | _ => rfl

private theorem sliceNonIntBody_shared_of_mut
    {m : MemoryState} {elem : MirTy} {lay : LayoutData} {p : PtrVal}
    {len : UInt64}
    (h2 : sliceNonIntBody m (Mutability.beq .mut .mut) elem lay p len = .ok ()) :
    sliceNonIntBody m (Mutability.beq .shared .mut) elem lay p len = .ok () := by
  unfold sliceNonIntBody at h2; unfold sliceNonIntBody
  let ⟨hInh, hRest⟩ := ite_err_eq_ok h2
  rw [ite_bool_false hInh]
  cases hS : sliceRefRawCheck m (Mutability.beq .mut .mut) lay.size lay.alignLog2 p len with
  | error k => rw [hS] at hRest; cases hRest
  | ok optAlloc =>
    rw [hS] at hRest
    rw [show Mutability.beq .shared .mut = false from rfl,
      sliceRefRawCheck_shared_of_mut hS]
    dsimp only at hRest; dsimp only
    cases hZ : (Nat.beq len.toNat 0 || Nat.beq lay.size 0) with
    | true => rfl
    | false =>
      rw [hZ, ite_bool_false rfl] at hRest; rw [ite_bool_false rfl]
      cases optAlloc with
      | none => cases hRest
      | some a =>
        dsimp only at hRest; dsimp only
        cases hV : validateSliceElemsV2 elem a.bytes lay.size
            p.offsetBytes.toNat len.toNat with
        | error k => rw [hV] at hRest; cases hRest
        | ok u =>
          cases u; rw [hV] at hRest; dsimp only at hRest; dsimp only
          cases hH : tyHasHeapHandleV2 elem with
          | false => rfl
          | true =>
            rw [hH, ite_bool_false (rfl : (!true) = false)] at hRest
            rw [ite_bool_false (rfl : (!true) = false)]
            cases hE : decodeElemsV2 elem a.bytes lay.size
                p.offsetBytes.toNat len.toNat with
            | error k => rw [hE] at hRest; cases hRest
            | ok vs =>
              rw [hE, show Mutability.beq .mut .mut = true from rfl] at hRest
              dsimp only at hRest; dsimp only
              cases hA : recAllValsV2
                  (fun vis v => recOwnedValidAtV2 m true
                    (m.allocations.length + 2) vis elem v)
                  [a.allocId] vs with
              | error k => rw [hA] at hRest; cases hRest
              | ok vis' =>
                rw [recAllValsV2_mono
                  (fun vis v r hv => recOwnedValidAtV2_shared_of_mut _ vis elem v r hv)
                  [a.allocId] vs vis' hA]

private theorem refPtrBody_shared_of_mut
    {m : MemoryState} {pointee : MirTy} {p : PtrVal}
    (h : refPtrBody m .mut pointee p = .ok ()) :
    refPtrBody m .shared pointee p = .ok () := by
  unfold refPtrBody at h; unfold refPtrBody
  let ⟨hSup, h0⟩ := ite_err_eq_ok h
  rw [ite_bool_false hSup]
  cases hLay : layoutOfTyV2 pointee with
  | none => rw [hLay] at h0; dsimp only at h0; cases h0
  | some lay =>
    rw [hLay] at h0; dsimp only at h0; dsimp only
    cases hAid : p.allocId with
    | none =>
      rw [hAid] at h0; dsimp only at h0; dsimp only
      have ⟨hN1, h01⟩ := ite_err_eq_ok h0
      have ⟨hN2, h02⟩ := ite_err_eq_ok h01
      rw [ite_bool_false hN1, ite_bool_false hN2]
      cases hD : decodeValV2 profileV2TargetEndian pointee [] with
      | error k => rw [hD] at h02; cases h02
      | ok o =>
        rw [hD] at h02
        cases o with
        | none => cases h02
        | some decVal => exact ownedValidInMem_shared_of_mut pointee decVal h02
    | some aid =>
      rw [hAid] at h0; dsimp only at h0; dsimp only
      cases hFind : findAllocation aid m.allocations with
      | none => rw [hFind] at h0; dsimp only at h0; cases h0
      | some a =>
        rw [hFind] at h0; dsimp only at h0; dsimp only
        let ⟨hG, h3⟩ := ite_err_eq_ok h0
        let ⟨_, h4⟩ := ite_err_eq_ok h3
        rw [ite_bool_false hG,
          ite_bool_false (rfl : (Mutability.beq .shared .mut && Nat.blt 0 lay.size &&
            !Mutability.beq a.mutability .mut) = false)]
        cases hD : decodeValV2 profileV2TargetEndian pointee
            ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
        | error k => rw [hD] at h4; cases h4
        | ok o =>
          rw [hD] at h4
          cases o with
          | none => cases h4
          | some decVal => exact recOwnedValidFromV2_shared_of_mut h4

/-- Weaken `&mut T` / `&mut [T]` `refValidInMem` to shared `&T` / `&[T]`. -/
theorem refValid_shared_of_mut {m : MemoryState} {pointee : MirTy} {v : Val}
    (h : refValidInMem m .mut pointee v = .ok ()) :
    refValidInMem m .shared pointee v = .ok () := by
  cases hPS : isPtrOrSliceVal v with
  | false =>
    rw [refValidInMem_other_val_err m .mut pointee v hPS] at h; cases h
  | true =>
    cases eq_ptr_or_slicePtr_of_isPtrOrSliceVal hPS with
    | inl hPtr =>
      let ⟨p, hp⟩ := hPtr
      subst hp
      cases hRS : isRefOrStrTy pointee with
      | true =>
        rw [refValidInMem_mut_ref_or_str_ptr_err m pointee p hRS] at h; cases h
      | false =>
        rw [refValidInMem_ptr_eq m .mut pointee p hRS] at h
        rw [refValidInMem_ptr_eq m .shared pointee p hRS]
        exact refPtrBody_shared_of_mut h
    | inr hSp =>
      let ⟨p, len, hsp⟩ := hSp
      subst hsp
      cases hSl : isSliceTy pointee with
      | false =>
        rw [refValidInMem_mut_nonSlice_slicePtr_err m pointee p len hSl] at h
        cases h
      | true =>
        let ⟨elem, helem⟩ := eq_slice_of_isSliceTy hSl
        subst helem
        cases hInt : isIntMirTy elem with
        | true =>
          let ⟨w, s, hws⟩ := eq_int_of_isIntMirTy hInt
          subst hws
          rw [refValidInMem_slice_int_eq m .mut w s p len] at h
          rw [refValidInMem_slice_int_eq m .shared w s p len]
          let ⟨hSz, h1⟩ := ite_err_eq_ok h
          rw [ite_bool_false hSz]
          cases hLay : layoutOfTyV2 (.int w s) with
          | none => rw [hLay] at h1; cases h1
          | some lay =>
            rw [hLay] at h1; dsimp only at h1; dsimp only
            cases hS : sliceFromRawPartsCheck m (Mutability.beq .mut .mut)
                lay.size lay.alignLog2 p len with
            | error k => rw [hS] at h1; cases h1
            | ok _ =>
              rw [hS] at h1
              have hSm : Mutability.beq .shared .mut = false := rfl
              rw [hSm, sliceCheck_shared_of_mut hS]
        | false =>
          rw [refValidInMem_slice_nonint_eq m .mut elem p len hInt] at h
          rw [refValidInMem_slice_nonint_eq m .shared elem p len hInt]
          let ⟨hSz, h1⟩ := ite_err_eq_ok h
          rw [ite_bool_false hSz]
          cases hLay : layoutOfTyV2 elem with
          | none => rw [hLay] at h1; cases h1
          | some lay =>
            rw [hLay] at h1; dsimp only at h1; dsimp only
            exact sliceNonIntBody_shared_of_mut h1

/-- Lift `refValidInMem` into boolean `refsValidInMem`. -/
theorem refsValidInMem_of_refValid {m : MemoryState} {reqMut : Mutability}
    {pt : MirTy} {v : Val}
    (h : refValidInMem m reqMut pt v = .ok ()) :
    refsValidInMem m (.ref reqMut pt) v = true := by
  unfold refsValidInMem
  rw [h]

/-- `sliceElemsValidV2` over the `count * elemSize` bytes at `off` implies
`validateSliceElemsV2` at `off`: both decode the same `count` elements. -/
theorem validateSliceElemsV2_of_sliceElemsValidV2 {elem : MirTy}
    {elemSize : Nat} (bs : List AllocByte) :
    ∀ (count off : Nat),
      sliceElemsValidV2 elem elemSize count
          ((bs.drop off).take (count * elemSize)) = .ok () →
      validateSliceElemsV2 elem bs elemSize off count = .ok ()
  | 0, _, _ => rfl
  | n + 1, off, h => by
    have hMul : (n + 1) * elemSize = n * elemSize + elemSize := by
      rw [Nat.add_mul, Nat.one_mul]
    have hTake : ((bs.drop off).take ((n + 1) * elemSize)).take elemSize =
        (bs.drop off).take elemSize :=
      list_take_take_le _ _ _ (by rw [hMul]; exact Nat.le_add_left _ _)
    have hDrop : ((bs.drop off).take ((n + 1) * elemSize)).drop elemSize =
        (bs.drop (off + elemSize)).take (n * elemSize) := by
      rw [list_take_drop, list_drop_drop, hMul, Nat.add_sub_cancel]
    unfold sliceElemsValidV2 at h
    first | dsimp only at h | refine ?_
    rw [hTake, hDrop] at h
    unfold validateSliceElemsV2
    first | dsimp only | refine ?_
    cases hD : decodeValV2 profileV2TargetEndian elem
        ((bs.drop off).take elemSize) with
    | error k => rw [hD] at h; cases h
    | ok o =>
      rw [hD] at h
      cases o with
      | none => cases h
      | some _ =>
        exact validateSliceElemsV2_of_sliceElemsValidV2 bs n (off + elemSize) h

/-- A pointer valid for a zero-capacity buffer passes `sliceRefRawCheck` for
a slice that spans no bytes. -/
theorem sliceRefRawCheck_of_zeroCap {m : MemoryState} {isMut : Bool}
    {elemSize alignLog2 : Nat} {p : PtrVal} {len : UInt64}
    (hZ : len.toNat * elemSize = 0)
    (h : zeroCapPtrValidInMem m alignLog2 p = .ok ()) :
    ∃ o, sliceRefRawCheck m isMut elemSize alignLog2 p len = .ok o := by
  revert h
  unfold zeroCapPtrValidInMem sliceRefRawCheck
  dsimp only
  rw [hZ]
  cases p.allocId with
  | none =>
    dsimp only
    cases Nat.beq p.offsetBytes.toNat 0 <;>
      cases Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 alignLog2)) 0 <;>
      intro h <;> first | exact ⟨_, rfl⟩ | cases h
  | some aid =>
    dsimp only
    cases findAllocation aid m.allocations with
    | none => intro h; cases h
    | some a =>
      dsimp only
      cases a.live <;> cases isInBounds a p.offsetBytes.toNat 0 <;>
        cases isAligned a p.offsetBytes.toNat alignLog2 <;> cases isMut <;>
        cases Mutability.beq a.mutability .mut <;>
        intro h <;> first | exact ⟨_, rfl⟩ | cases h

/-- A valid heap buffer of `len` elements of a sized, inhabited type `elem`
that is not an integer is a valid slice reference of length `len`, also when
the padding of its elements is uninitialized, provided that the elements' own
heap buffers are valid (and do not alias the slice backing allocation) when
`elem` owns any (`hHeap`). This is what `Vec::deref` (`evalVecDeref`) checks
of a valid `Vec`; see `refValidInMem_slice_of_ownedValidInMem_vec`. -/
theorem refValidInMem_slice_of_heapBufValidInMem {m : MemoryState}
    {reqMut : Mutability} {elem : MirTy} {p : PtrVal} {cap len : UInt64}
    (hAdm : (!isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem) = false)
    (hNotInt : isIntMirTy elem = false)
    (hInh : isInhabitedV2Ty elem = true)
    (hHeap : tyHasHeapHandleV2 elem = true → ∀ aid a, p.allocId = some aid →
      findAllocation aid m.allocations = some a → ∃ vs vis',
      heapElemsOfV2 m elem p len.toNat = .ok vs ∧
        recAllValsV2
          (fun vis v =>
            recOwnedValidAtV2 m (Mutability.beq reqMut .mut)
              (m.allocations.length + 2) vis elem v)
          [a.allocId] vs = .ok vis')
    (h : heapBufValidInMem m (Mutability.beq reqMut .mut) elem p cap len =
      .ok ()) :
    refValidInMem m reqMut (.slice elem) (.slicePtr p len) = .ok () := by
  cases hHB : tyHasHeapHandleV2 elem <;> (
  unfold heapBufValidInMem at h
  have ⟨_, h1⟩ := ite_err_eq_ok h
  cases hLay : layoutOfTyV2 elem with
  | none => rw [hLay] at h1; cases h1
  | some lay =>
    rw [hLay] at h1
    dsimp only at h1
    have ⟨hLe, h2⟩ := ite_err_eq_ok h1
    have ⟨hCapB, h3⟩ := ite_err_eq_ok h2
    have hCapLt : cap.toNat * lay.size < isizeMaxBytes := by
      cases hb : Nat.blt (cap.toNat * lay.size) isizeMaxBytes with
      | true => exact lt_of_blt_true hb
      | false => rw [hb] at hCapB; cases hCapB
    unfold refValidInMem
    dsimp only
    rw [ite_bool_false hAdm, hLay]
    dsimp only
    cases elem with
    | int _ _ => cases hNotInt
    | _ =>
      first | dsimp only | refine ?_
      rw [hInh, Bool.not_true, Bool.and_false, ite_bool_false rfl]
      cases hZ : Nat.beq lay.size 0 with
      | true =>
        have hSz : lay.size = 0 := Nat.eq_of_beq_eq_true hZ
        rw [hZ, ite_bool_true rfl] at h3
        cases hZc : zeroCapPtrValidInMem m lay.alignLog2 p with
        | error k => rw [hZc] at h3; cases h3
        | ok u =>
          cases u
          have ⟨o, hR⟩ :=
            sliceRefRawCheck_of_zeroCap (isMut := Mutability.beq reqMut .mut)
              (len := len) (elemSize := lay.size)
              (by rw [hSz, Nat.mul_zero]) hZc
          rw [hR]
          first | dsimp only | refine ?_
          rw [Bool.or_true]
          rfl
      | false =>
        rw [hZ] at hLe
        have hLenCap : len.toNat ≤ cap.toNat := by
          cases hb : Nat.ble len.toNat cap.toNat with
          | true => exact Nat.le_of_ble_eq_true hb
          | false => rw [hb] at hLe; cases hLe
        have hLenLt : len.toNat * lay.size < isizeMaxBytes :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hLenCap) hCapLt
        rw [hZ, ite_bool_false rfl] at h3
        cases hC : Nat.beq cap.toNat 0 with
        | true =>
          have hCap0 : cap.toNat = 0 := Nat.eq_of_beq_eq_true hC
          have hLen0 : len.toNat = 0 :=
            Nat.eq_zero_of_le_zero (hCap0 ▸ hLenCap)
          rw [hC, ite_bool_true rfl] at h3
          have ⟨o, hR⟩ :=
            sliceRefRawCheck_of_zeroCap (isMut := Mutability.beq reqMut .mut)
              (len := len) (elemSize := lay.size)
              (by rw [hLen0, Nat.zero_mul]) h3
          rw [hR]
          first | dsimp only | refine ?_
          have hL : Nat.beq len.toNat 0 = true := by rw [hLen0]; rfl
          rw [hL, Bool.true_or]
          rfl
        | false =>
          rw [hC, ite_bool_false rfl] at h3
          cases hAid : p.allocId with
          | none => rw [hAid] at h3; cases h3
          | some aid =>
            rw [hAid] at h3
            first | dsimp only at h3 | refine ?_
            cases hFind : findAllocation aid m.allocations with
            | none => rw [hFind] at h3; cases h3
            | some a =>
              rw [hFind] at h3
              first | dsimp only at h3 | refine ?_
              have ⟨hG, h4⟩ := ite_err_eq_ok h3
              have ⟨hM, h5⟩ := ite_err_eq_ok h4
              rw [hNotInt, ite_bool_false rfl] at h5
              have hLive : a.live = true := by
                cases hL : a.live with
                | true => rfl
                | false => rw [hL] at hG; cases hG
              rw [hLive] at hG
              have hInCap :
                  isInBounds a p.offsetBytes.toNat (cap.toNat * lay.size) =
                    true := by
                cases hI : isInBounds a p.offsetBytes.toNat
                    (cap.toNat * lay.size) with
                | true => rfl
                | false => rw [hI] at hG; cases hG
              rw [hInCap] at hG
              have hAl : isAligned a p.offsetBytes.toNat lay.alignLog2 =
                  true := by
                cases hA : isAligned a p.offsetBytes.toNat lay.alignLog2 with
                | true => rfl
                | false => rw [hA] at hG; cases hG
              have hInLen :
                  isInBounds a p.offsetBytes.toNat (len.toNat * lay.size) =
                    true :=
                Nat.ble_eq_true_of_le (Nat.le_trans
                  (Nat.add_le_add_left (Nat.mul_le_mul_right _ hLenCap) _)
                  (Nat.le_of_ble_eq_true hInCap))
              have hMutSlice :
                  (Mutability.beq reqMut .mut &&
                    Nat.blt 0 (len.toNat * lay.size) &&
                    !Mutability.beq a.mutability .mut) = false := by
                cases hReq : Mutability.beq reqMut .mut with
                | false => rfl
                | true =>
                  rw [hReq] at hM
                  cases hAM : Mutability.beq a.mutability .mut with
                  | true => cases Nat.blt 0 (len.toNat * lay.size) <;> rfl
                  | false => rw [hAM] at hM; cases hM
              have hRaw : sliceRefRawCheck m (Mutability.beq reqMut .mut)
                  lay.size lay.alignLog2 p len = .ok (some a) := by
                unfold sliceRefRawCheck
                dsimp only
                have hB : Nat.blt (len.toNat * lay.size) isizeMaxBytes =
                    true := Nat.ble_eq_true_of_le hLenLt
                rw [hB, hAid]
                first | dsimp only | refine ?_
                rw [hFind]
                first | dsimp only | refine ?_
                rw [hLive, hInLen, hAl, hMutSlice]
                rfl
              rw [hRaw]
              first | dsimp only | refine ?_
              cases hL0 : Nat.beq len.toNat 0 with
              | true => rfl
              | false =>
                first | dsimp only | refine ?_
                rw [validateSliceElemsV2_of_sliceElemsValidV2 a.bytes len.toNat
                  p.offsetBytes.toNat h5]
                first | dsimp only | refine ?_
                rw [hHB]
                first
                  | rfl
                  | (have ⟨vs, vis', hvs, hall⟩ := hHeap hHB aid a hAid hFind
                     unfold heapElemsOfV2 at hvs
                     rw [hLay] at hvs
                     first | dsimp only at hvs | refine ?_
                     rw [hAid] at hvs
                     first | dsimp only at hvs | refine ?_
                     rw [hFind] at hvs
                     first | dsimp only at hvs | refine ?_
                     first | dsimp only | refine ?_
                     rw [hvs]
                     first | dsimp only | refine ?_
                     rw [hall]
                     rfl))

/-- A valid `Vec<elem>` of a sized, inhabited, non-integer, heap-free `elem`
is a valid slice reference to its `len` elements, also when their padding is
uninitialized. -/
theorem refValidInMem_slice_of_ownedValidInMem_vec {m : MemoryState}
    {reqMut : Mutability} {elem : MirTy} {p : PtrVal} {cap len : UInt64}
    (hAdm : (!isSizedNoRefV2Ty elem && !isOwnedDataTyV2 elem) = false)
    (hNotInt : isIntMirTy elem = false)
    (hInh : isInhabitedV2Ty elem = true)
    (hClosed : recResolveV2 none elem = some elem)
    (hNoHeap : tyHasHeapHandleV2 elem = false)
    (h : ownedValidInMem m (Mutability.beq reqMut .mut) (.vec elem)
      (.vec p cap len) = .ok ()) :
    refValidInMem m reqMut (.slice elem) (.slicePtr p len) = .ok () := by
  unfold ownedValidInMem recOwnedValidV2 recOwnedValidAtV2 at h
  dsimp only [recOwnedWalkV2] at h
  rw [hClosed] at h
  dsimp only at h
  cases hCap : Nat.blt cap.toNat isizeMaxBytes with
  | false => rw [hCap] at h; cases h
  | true =>
    rw [hCap, Bool.not_true, ite_bool_false rfl] at h
    dsimp only [recEnterBufV2] at h
    have hO : ownedHeapBufValidInMem m (Mutability.beq reqMut .mut) elem p cap
        len = .ok () := by
      cases hO : ownedHeapBufValidInMem m (Mutability.beq reqMut .mut) elem p
          cap len with
      | ok u => cases u; rfl
      | error k =>
        rw [hO] at h
        cases hP : p.allocId <;> (rw [hP] at h; cases h)
    have hB : heapBufValidInMem m (Mutability.beq reqMut .mut) elem p cap
        len = .ok () := by
      unfold ownedHeapBufValidInMem at hO
      cases hHB : heapBufValidInMem m (Mutability.beq reqMut .mut) elem p cap
          len with
      | error k => rw [hHB] at hO; cases hO
      | ok u => cases u; rfl
    exact refValidInMem_slice_of_heapBufValidInMem hAdm hNotInt hInh
      (fun hT => Bool.noConfusion (hNoHeap.symm.trans hT)) hB

private theorem refAllocIds_ref_ptr (reqMut : Mutability) (pt : MirTy)
    (p : PtrVal) :
    refAllocIds (.ref reqMut pt) (.ptr p) =
      match p.allocId with | some aid => [aid] | none => [] := by
  cases pt <;> rfl

private theorem refAllocIds_ref_slicePtr_none (allocs : List Allocation)
    (reqMut : Mutability) (pt : MirTy) (pOff : UInt64) (pW : IntWidth)
    (len : UInt64) :
    (refAllocIds (.ref reqMut pt) (.slicePtr ⟨none, pOff, pW⟩ len)).all
      (fun aid => (findAllocation aid allocs).isSome) = true := by
  cases pt <;> rfl

private theorem refAllocIds_ref_slice_or_str_some (reqMut : Mutability)
    (pt : MirTy) (aid : AllocId) (pOff : UInt64) (pW : IntWidth)
    (len : UInt64) (hOk : isSliceTy pt = true ∨ pt = .str) :
    refAllocIds (.ref reqMut pt) (.slicePtr ⟨some aid, pOff, pW⟩ len) = [aid] := by
  cases hOk with
  | inl hSl =>
    let ⟨_, heq⟩ := eq_slice_of_isSliceTy hSl
    subst heq; rfl
  | inr hStr => subst hStr; rfl

private theorem refValidInMem_nonSlice_nonStr_slicePtr_err (m : MemoryState)
    (reqMut : Mutability) (pointee : MirTy) (p : PtrVal) (len : UInt64)
    (hNotSl : isSliceTy pointee = false) (hNotStr : pointee ≠ .str) :
    refValidInMem m reqMut pointee (.slicePtr p len) = .error .unsupported := by
  cases pointee with
  | slice _ => cases hNotSl
  | str => exact False.elim (hNotStr rfl)
  | ref rm rpt => cases rm <;> (cases rpt <;> rfl)
  | _ => rfl

/-- Any valid reference in `entryMemoryWithCaller cm` stays in `cm`. -/
theorem refsStayInCallerMem_of_refValid {cm : CallerMemory}
    {reqMut : Mutability} {pt : MirTy} {v : Val}
    (h : refValidInMem (entryMemoryWithCaller cm) reqMut pt v = .ok ()) :
    refsStayInCallerMem cm (.ref reqMut pt) v = true := by
  unfold refsStayInCallerMem
  cases hPS : isPtrOrSliceVal v with
  | false =>
    rw [refValidInMem_other_val_err _ reqMut pt v hPS] at h; cases h
  | true =>
    cases eq_ptr_or_slicePtr_of_isPtrOrSliceVal hPS with
    | inl hPtr =>
      let ⟨p, hp⟩ := hPtr
      subst hp
      cases p with
      | mk pAid pOff pW =>
        cases pAid with
        | none => rw [refAllocIds_ref_ptr]; rfl
        | some aid =>
          have hFind : ∃ a, findAllocation aid cm.allocations = some a := by
            cases hRS : isRefOrStrTy pt with
            | false =>
              rw [refValidInMem_ptr_eq _ reqMut pt ⟨some aid, pOff, pW⟩ hRS] at h
              unfold refPtrBody entryMemoryWithCaller at h
              let ⟨_, h0⟩ := ite_err_eq_ok h
              cases hLay : layoutOfTyV2 pt with
              | none => rw [hLay] at h0; dsimp only at h0; cases h0
              | some lay =>
                rw [hLay] at h0; dsimp only at h0
                cases hF : findAllocation aid cm.allocations with
                | none => rw [hF] at h0; dsimp only at h0; cases h0
                | some a => exact ⟨a, rfl⟩
            | true =>
              cases eq_ref_or_str_of_isRefOrStrTy hRS with
              | inl hStr => subst hStr; unfold refValidInMem at h; cases h
              | inr hRef =>
                let ⟨innerMut, innerPt, hRefEq⟩ := hRef
                subst hRefEq
                cases hSR : isSharedIntRef (.ref innerMut innerPt) with
                | true =>
                  let ⟨hMutEq, w, s, hPtEq⟩ := eq_shared_int_ref_of_isSharedIntRef hSR
                  subst hMutEq; subst hPtEq
                  unfold refValidInMem entryMemoryWithCaller at h
                  dsimp only at h
                  let ⟨_, h0⟩ := ite_err_eq_ok h
                  cases hF : findAllocation aid cm.allocations with
                  | none => rw [hF] at h0; dsimp only at h0; cases h0
                  | some a => exact ⟨a, rfl⟩
                | false =>
                  rw [refValidInMem_nestedRef_eq _ reqMut innerMut innerPt
                    ⟨some aid, pOff, pW⟩ hSR] at h
                  unfold refNestedRefBody entryMemoryWithCaller at h
                  let ⟨_, h0⟩ := ite_err_eq_ok h
                  dsimp only at h0
                  cases hF : findAllocation aid cm.allocations with
                  | none => rw [hF] at h0; dsimp only at h0; cases h0
                  | some a => exact ⟨a, rfl⟩
          let ⟨_, hF⟩ := hFind
          rw [refAllocIds_ref_ptr]
          dsimp only [List.all]
          rw [hF]; rfl
    | inr hSp =>
      let ⟨p, len, hsp⟩ := hSp
      subst hsp
      cases p with
      | mk pAid pOff pW =>
        cases pAid with
        | none =>
          exact refAllocIds_ref_slicePtr_none cm.allocations reqMut pt pOff pW len
        | some aid =>
          have hFind : (isSliceTy pt = true ∨ pt = .str) ∧
              ∃ a, findAllocation aid cm.allocations = some a := by
            cases hSl : isSliceTy pt with
            | true =>
              refine ⟨Or.inl rfl, ?_⟩
              let ⟨elem, helem⟩ := eq_slice_of_isSliceTy hSl
              subst helem
              cases hInt : isIntMirTy elem with
              | true =>
                let ⟨w, s, hws⟩ := eq_int_of_isIntMirTy hInt
                subst hws
                rw [refValidInMem_slice_int_eq _ reqMut w s
                  ⟨some aid, pOff, pW⟩ len] at h
                let ⟨_, h1⟩ := ite_err_eq_ok h
                cases hLay : layoutOfTyV2 (.int w s) with
                | none => rw [hLay] at h1; cases h1
                | some lay =>
                  rw [hLay] at h1; dsimp only at h1
                  cases hRes : sliceFromRawPartsCheck (entryMemoryWithCaller cm)
                      (Mutability.beq reqMut .mut) lay.size lay.alignLog2
                      ⟨some aid, pOff, pW⟩ len with
                  | error k => rw [hRes] at h1; cases h1
                  | ok _ =>
                    unfold sliceFromRawPartsCheck at hRes
                    cases hRaw : sliceRefRawCheck (entryMemoryWithCaller cm)
                        (Mutability.beq reqMut .mut) lay.size lay.alignLog2
                        ⟨some aid, pOff, pW⟩ len with
                    | error k => rw [hRaw] at hRes; cases hRes
                    | ok _ =>
                      unfold sliceRefRawCheck entryMemoryWithCaller at hRaw
                      let ⟨_, h2⟩ := ite_err_eq_ok hRaw
                      dsimp only at h2
                      cases hF : findAllocation aid cm.allocations with
                      | none => rw [hF] at h2; dsimp only at h2; cases h2
                      | some a => exact ⟨a, rfl⟩
              | false =>
                rw [refValidInMem_slice_nonint_eq _ reqMut elem
                  ⟨some aid, pOff, pW⟩ len hInt] at h
                let ⟨_, h1⟩ := ite_err_eq_ok h
                cases hLay : layoutOfTyV2 elem with
                | none => rw [hLay] at h1; cases h1
                | some lay =>
                  rw [hLay] at h1; dsimp only at h1
                  unfold sliceNonIntBody at h1
                  let ⟨_, h1b⟩ := ite_err_eq_ok h1
                  cases hRes : sliceRefRawCheck (entryMemoryWithCaller cm)
                      (Mutability.beq reqMut .mut) lay.size lay.alignLog2
                      ⟨some aid, pOff, pW⟩ len with
                  | error k => rw [hRes] at h1b; cases h1b
                  | ok _ =>
                    unfold sliceRefRawCheck entryMemoryWithCaller at hRes
                    let ⟨_, h2⟩ := ite_err_eq_ok hRes
                    dsimp only at h2
                    cases hF : findAllocation aid cm.allocations with
                    | none => rw [hF] at h2; dsimp only at h2; cases h2
                    | some a => exact ⟨a, rfl⟩
            | false =>
              cases pt with
              | str =>
                refine ⟨Or.inr rfl, ?_⟩
                cases reqMut with
                | «mut» => unfold refValidInMem at h; cases h
                | shared =>
                  unfold refValidInMem at h
                  dsimp only [Mutability.beq] at h
                  cases hRes : sliceFromRawPartsCheck (entryMemoryWithCaller cm)
                      false 1 0 ⟨some aid, pOff, pW⟩ len with
                  | error k => rw [hRes] at h; cases h
                  | ok _ =>
                    unfold sliceFromRawPartsCheck at hRes
                    cases hRaw : sliceRefRawCheck (entryMemoryWithCaller cm)
                        false 1 0 ⟨some aid, pOff, pW⟩ len with
                    | error k => rw [hRaw] at hRes; cases hRes
                    | ok _ =>
                      unfold sliceRefRawCheck entryMemoryWithCaller at hRaw
                      let ⟨_, h1⟩ := ite_err_eq_ok hRaw
                      dsimp only at h1
                      cases hF : findAllocation aid cm.allocations with
                      | none => rw [hF] at h1; dsimp only at h1; cases h1
                      | some a => exact ⟨a, rfl⟩
              | slice _ => cases hSl
              | _ =>
                rw [refValidInMem_nonSlice_nonStr_slicePtr_err _ reqMut _
                  ⟨some aid, pOff, pW⟩ len hSl (fun hc => by cases hc)] at h
                cases h
          let ⟨hOk, _, hF⟩ := hFind
          rw [refAllocIds_ref_slice_or_str_some reqMut pt aid pOff pW len hOk]
          dsimp only [List.all]
          rw [hF]; rfl

/-- A single reference's access spans are trivially pairwise disjoint. -/
theorem spansDisjoint_single {reqMut : Mutability} {pt : MirTy} {v : Val} :
    spansPairwiseDisjoint (refAccessSpans (.ref reqMut pt) v) = true := by
  have hAtMostOne :
      ∀ xs : List (Bool × AllocId × Nat × Nat),
        xs.length ≤ 1 → spansPairwiseDisjoint xs = true := by
    intro xs h
    cases xs with
    | nil => rfl
    | cons _ rest =>
      cases rest with
      | nil => rfl
      | cons _ _ =>
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
  apply hAtMostOne
  unfold refAccessSpans
  cases pt with
  | slice elem =>
    cases v with
    | slicePtr p len =>
      dsimp only
      cases layoutOfTyV2 elem with
      | none => exact Nat.zero_le 1
      | some _ =>
        cases p with
        | mk pAid _ _ =>
          cases pAid with
          | none => exact Nat.zero_le 1
          | some _ => exact Nat.le_refl 1
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
    | ptr _ | rangeTo _ | rangeFrom _ | bytes _ | tuple _ | array _
    | optionVal _ | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
      exact Nat.zero_le 1
  | str =>
    cases v with
    | slicePtr p len =>
      cases p with
      | mk pAid _ _ =>
        cases pAid with
        | none => exact Nat.zero_le 1
        | some _ => exact Nat.le_refl 1
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
    | ptr _ | rangeTo _ | rangeFrom _ | bytes _ | tuple _ | array _
    | optionVal _ | range _ _ | boxPtr _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
      exact Nat.zero_le 1
  | int _ _ | bool | char | ordering | unit | tuple _ | enum _ | unsupported
  | ref _ _ | rawPtr _ _ | rangeTo _ | rangeFrom _ | array _ _ | never
  | option _ | range _ | vec _ | box _ | struct_ _ _ | recAdt _ _
  | recSelf _ | adtEnum _ _ | dynTrait _ | dynMetadata _ =>
    cases v with
    | ptr p =>
      dsimp only
      cases layoutOfTyV2 _ with
      | none => exact Nat.zero_le 1
      | some _ =>
        cases p with
        | mk pAid _ _ =>
          cases pAid with
          | none => exact Nat.zero_le 1
          | some _ => exact Nat.le_refl 1
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | bytes _ | tuple _ | array _
    | optionVal _ | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
      exact Nat.zero_le 1

/-- Pairwise disjointness for two `&[u8]`/`&mut [u8]` subslice pointers from
splitting or aliasing. -/
theorem spansPairwiseDisjoint_slice_u8_pair {m1 m2 : Mutability}
    {ptr pR : PtrVal} {lenL lenR : UInt64}
    (hDisj : (m1 = .shared ∧ m2 = .shared) ∨
      match ptr.allocId with
      | none => pR.allocId = none
      | some aid => pR.allocId = some aid ∧
          pR.offsetBytes.toNat = ptr.offsetBytes.toNat + lenL.toNat) :
    spansPairwiseDisjoint
      (refAccessSpansList
        [.ref m1 (.slice (.int .i8 false)), .ref m2 (.slice (.int .i8 false))]
        [.slicePtr ptr lenL, .slicePtr pR lenR]) = true := by
  cases hDisj with
  | inl hSh =>
    let ⟨hm1, hm2⟩ := hSh
    subst hm1; subst hm2
    dsimp only [refAccessSpansList, refAccessSpans]
    cases ptr.allocId <;> cases pR.allocId <;> rfl
  | inr hMut =>
    dsimp only [refAccessSpansList, refAccessSpans]
    cases hAid : ptr.allocId with
    | none =>
      rw [hAid] at hMut
      dsimp only at hMut
      rw [hMut]
      rfl
    | some aid =>
      rw [hAid] at hMut
      rw [hMut.1]
      change spansPairwiseDisjoint
        [(Mutability.beq m1 .mut, aid, ptr.offsetBytes.toNat, lenL.toNat * 1),
         (Mutability.beq m2 .mut, aid, pR.offsetBytes.toNat, lenR.toNat * 1)] =
        true
      dsimp only [spansPairwiseDisjoint, spanDisjointWith, spanDisjoint]
      cases hM : (Mutability.beq m1 .mut || Mutability.beq m2 .mut) with
      | false => rfl
      | true =>
        have hBle :
            Nat.ble (ptr.offsetBytes.toNat + lenL.toNat * 1)
              pR.offsetBytes.toNat = true := by
          rw [Nat.mul_one, hMut.2]
          exact Nat.ble_eq_true_of_le (Nat.le_refl _)
        rw [hBle, Nat.beq_refl]
        cases Nat.beq (lenL.toNat * 1) 0 <;>
          cases Nat.beq (lenR.toNat * 1) 0 <;> rfl

/-- Any offset is aligned for 1-byte alignment (`alignLog2 = 0`). -/
theorem isAligned_zero (a : Allocation) (offset : Nat) :
    isAligned a offset 0 = true := by
  unfold isAligned
  have h0 : Nat.ble 0 a.alignLog2 = true :=
    Nat.ble_eq_true_of_le (Nat.zero_le _)
  have hMod : Nat.mod offset 1 = 0 := Nat.mod_one _
  have hPow : Nat.pow 2 0 = 1 := rfl
  rw [h0, hPow, hMod]
  rfl

/-- Checked `readBytes` on a live, in-bounds, aligned allocation. -/
theorem readBytes_ok_of_alloc {m : MemoryState} {place : MemPlace}
    {size alignLog2 : Nat} {a : Allocation}
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hBounds : isInBounds a place.offset size = true)
    (hAlign : isAligned a place.offset alignLog2 = true) :
    readBytes m place size alignLog2 =
      .ok ((a.bytes.drop place.offset).take size) := by
  unfold readBytes
  rw [hFind]
  dsimp only
  cases hZero : Nat.beq size 0 with
  | true =>
    have hS : size = 0 := Nat.eq_of_beq_eq_true hZero
    subst hS
    rw [ite_bool_true rfl, ite_bool_false (by rw [hAlign]; rfl)]
    rfl
  | false =>
    rw [ite_bool_false rfl,
      ite_bool_false (by rw [hLive, hBounds, hAlign]; rfl)]

/-- Checked `writeBytes` on a live, mutable, in-bounds, aligned allocation. -/
theorem writeBytes_ok_of_alloc {m : MemoryState} {place : MemPlace}
    {alignLog2 : Nat} {bytes : List AllocByte} {a : Allocation}
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hBounds : isInBounds a place.offset bytes.length = true)
    (hAlign : isAligned a place.offset alignLog2 = true) :
    writeBytes m place alignLog2 bytes =
      if Nat.beq bytes.length 0 then
        .ok m
      else
        let bytes' := a.bytes.take place.offset ++ bytes ++
          a.bytes.drop (place.offset + bytes.length)
        .ok { m with
          allocations :=
            replaceAllocation { a with bytes := bytes' } m.allocations } := by
  unfold writeBytes
  rw [hFind]
  dsimp only
  cases hZero : Nat.beq bytes.length 0 with
  | true =>
    rw [ite_bool_true rfl, ite_bool_true rfl,
      ite_bool_false (by rw [hAlign]; rfl)]
  | false =>
    rw [ite_bool_false rfl, ite_bool_false rfl,
      ite_bool_false (by rw [hLive, hBounds, hAlign]; rfl), hMut]

/-- Non-empty `writeBytes` on a live, mutable, in-bounds, aligned allocation. -/
theorem writeBytes_nonempty_ok_of_alloc {m : MemoryState} {place : MemPlace}
    {alignLog2 : Nat} {bytes : List AllocByte} {a : Allocation}
    (hPos : Nat.beq bytes.length 0 = false)
    (hFind : findAllocation place.allocId m.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hBounds : isInBounds a place.offset bytes.length = true)
    (hAlign : isAligned a place.offset alignLog2 = true) :
    writeBytes m place alignLog2 bytes =
      let bytes' := a.bytes.take place.offset ++ bytes ++
        a.bytes.drop (place.offset + bytes.length)
      .ok { m with
        allocations :=
          replaceAllocation { a with bytes := bytes' } m.allocations } := by
  rw [writeBytes_ok_of_alloc hFind hLive hMut hBounds hAlign,
    ite_bool_false hPos]

/-! ## Section 5: `checkValV2`, `checkArgsMatchV2`, and `initStateV2` -/

/-- Invert `checkValV2 v (.ref reqMut (.slice (.int .i8 false))) = true`. -/
theorem checkValV2_slice_u8_inv {reqMut : Mutability} {v : Val}
    (h : checkValV2 v (.ref reqMut (.slice (.int .i8 false))) = true) :
    ∃ ptr len, v = .slicePtr ptr len ∧ ptr.width = .isize := by
  cases v with
  | slicePtr ptr len =>
    change IntWidth.beq ptr.width .isize = true at h
    cases hW : ptr.width with
    | i8 | i16 | i32 | i64 | i128 => rw [hW] at h; cases h
    | isize => exact ⟨ptr, len, rfl, hW⟩
  | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | rangeTo _ | rangeFrom _ | tuple _ | array _ | bytes _ | range _ _
  | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ =>
    cases h
  | boxPtr _ o => cases o <;> cases h
  | optionVal o => cases o <;> cases h

/-- Field-level inversion for unsigned `.isize` `checkValV2 (.scalar s)`. -/
theorem checkValV2_isize_fields {s : ScalarVal}
    (h : checkValV2 (.scalar s) (.int .isize false) = true) :
    s.width = .isize ∧ s.signed = false ∧ ScalarVal.wf s = true := by
  cases s with
  | mk w sg bits =>
    have h' :
        (match (if ScalarVal.wf { width := w, signed := sg, bits := bits } =
            true then some (MirTy.int w sg) else none) with
          | some vTy => vTy.beq (.int .isize false)
          | none => false) = true := h
    cases hWf : ScalarVal.wf { width := w, signed := sg, bits := bits } with
    | false => rw [hWf] at h'; cases h'
    | true =>
      rw [hWf] at h'
      cases w <;> cases sg <;> cases h'
      exact ⟨rfl, rfl, rfl⟩

/-- Scalar inversion for unsigned `.isize` `checkValV2 v`. -/
theorem checkValV2_isize_scalar {v : Val}
    (h : checkValV2 v (.int .isize false) = true) :
    ∃ s : ScalarVal, v = .scalar s ∧ s.width = .isize ∧ s.signed = false ∧
      ScalarVal.wf s = true := by
  cases v with
  | scalar s => exact ⟨s, rfl, checkValV2_isize_fields h⟩
  | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | rangeTo _ | rangeFrom _ | bytes _ | tuple _
  | array _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
  | boxPtr _ o => cases o <;> cases h
  | optionVal optV => cases optV <;> cases h

/-- Bitvector inversion for unsigned `.isize` `checkValV2 v`. -/
theorem checkValV2_isize_inv {v : Val}
    (h : checkValV2 v (.int .isize false) = true) :
    ∃ bits : BitVec 128,
      v = .scalar ⟨.isize, false, bits⟩ ∧
      ScalarVal.wf ⟨.isize, false, bits⟩ = true := by
  let ⟨s, hs, hW, hS, hWf⟩ := checkValV2_isize_scalar h
  cases s with
  | mk w sg bits =>
    dsimp only at hW hS hWf
    subst hW hS hs
    exact ⟨bits, rfl, hWf⟩

/-- A `MirTy` that is neither a slice, `str`, nor `dynTrait` has
`isUnsizedTy ty = false`. -/
theorem isUnsizedTy_eq_false_iff {ty : MirTy} :
    isUnsizedTy ty = false ↔
      (∀ elem, ty ≠ .slice elem) ∧ ty ≠ .str ∧ (∀ tid, ty ≠ .dynTrait tid) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro elem hEq
      subst hEq
      cases h
    · intro hEq
      subst hEq
      cases h
    · intro tid hEq
      subst hEq
      cases h
  · intro ⟨hNonSlice, hNonStr, hNonDyn⟩
    cases ty with
    | slice elem => exact absurd rfl (hNonSlice elem)
    | str => exact absurd rfl hNonStr
    | dynTrait tid => exact absurd rfl (hNonDyn tid)
    | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
    | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _ | rangeTo _
    | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _ | recSelf _
    | adtEnum _ _ | dynMetadata _ | unsupported => rfl

/-- Exact inversion and introduction law for `checkValV2` at integer types. -/
theorem checkValV2_int_iff {v : Val} {w : IntWidth} {s : Bool} :
    checkValV2 v (.int w s) = true ↔
      ∃ bits : BitVec 128,
        v = .scalar ⟨w, s, bits⟩ ∧ truncateBits w bits = bits := by
  constructor
  · intro h
    cases v with
    | scalar sv => exact checkVal_int_iff.mp h
    | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨bits, hv, hTrunc⟩
    subst hv
    exact checkVal_int_iff.mpr ⟨bits, rfl, hTrunc⟩

/-- Exact inversion and introduction law for `checkValV2` at `.bool`. -/
theorem checkValV2_bool_iff {v : Val} :
    checkValV2 v .bool = true ↔ ∃ b : Bool, v = .bool b := by
  constructor
  · intro h
    cases v with
    | bool b => exact ⟨b, rfl⟩
    | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨b, hb⟩
    subst hb
    rfl

/-- Exact characterization of `checkValV2` at reference types `&T` / `&mut T`,
covering thin pointers, fat slice / `&str` pointers, and `&dyn Trait`. -/
theorem checkValV2_ref_iff {v : Val} {reqMut : Mutability} {pt : MirTy} :
    checkValV2 v (.ref reqMut pt) = true ↔
      (isUnsizedTy pt = false ∧
        ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize) ∨
      (((∃ elem, pt = .slice elem) ∨ (reqMut = .shared ∧ pt = .str)) ∧
        ∃ p : PtrVal, ∃ len : UInt64,
          v = .slicePtr p len ∧ p.width = .isize) ∨
      ((∃ tid, pt = .dynTrait tid) ∧
        ∃ p : PtrVal, ∃ vtId : Nat,
          v = .dynPtr p vtId ∧ p.width = .isize ∧
            Nat.blt vtId (Nat.pow 2 64) = true) := by
  constructor
  · intro h
    cases v with
    | ptr p =>
      change (!isUnsizedTy pt && IntWidth.beq p.width .isize) = true at h
      cases hU : isUnsizedTy pt with
      | true => rw [hU] at h; cases h
      | false =>
        rw [hU] at h
        exact Or.inl ⟨rfl, p, rfl, IntWidth.beq_iff.mp h⟩
    | slicePtr p len =>
      cases pt with
      | slice elem =>
        exact Or.inr (Or.inl ⟨Or.inl ⟨elem, rfl⟩, p, len, rfl, IntWidth.beq_iff.mp h⟩)
      | str =>
        cases reqMut with
        | «mut» => cases h
        | shared =>
          exact Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, p, len, rfl, IntWidth.beq_iff.mp h⟩)
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
      | recSelf _ | adtEnum _ _ | dynTrait _ | dynMetadata _ | unsupported => cases h
    | dynPtr p vtId =>
      cases pt with
      | dynTrait tid =>
        change (IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 64)) = true at h
        exact Or.inr (Or.inr ⟨⟨tid, rfl⟩, p, vtId, rfl,
          IntWidth.beq_iff.mp (bool_and_left h), bool_and_right h⟩)
      | bool | int _ _ | unit | never | char | ordering | enum _ | tuple _
      | ref _ _ | rawPtr _ _ | slice _ | str | array _ _ | vec _ | box _ | rangeTo _
      | rangeFrom _ | range _ | option _ | struct_ _ _ | recAdt _ _
      | recSelf _ | adtEnum _ _ | dynMetadata _ | unsupported => cases h
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
    | rangeTo _ | rangeFrom _ | tuple _ | array _ | bytes _ | range _ _
    | vec _ _ _ | adtVal _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro h
    cases h with
    | inl h1 =>
      let ⟨hSized, p, hv, hW⟩ := h1
      subst hv
      change (!isUnsizedTy pt && IntWidth.beq p.width .isize) = true
      rw [hSized, IntWidth.beq_iff.mpr hW]
      rfl
    | inr h2 =>
      cases h2 with
      | inl hSlice =>
        let ⟨hUnsized, p, len, hv, hW⟩ := hSlice
        subst hv
        cases hUnsized with
        | inl hEl =>
          let ⟨elem, he⟩ := hEl
          subst he
          exact IntWidth.beq_iff.mpr hW
        | inr hSt =>
          let ⟨hm, hs⟩ := hSt
          subst hm hs
          exact IntWidth.beq_iff.mpr hW
      | inr hDyn =>
        let ⟨⟨tid, hT⟩, p, vtId, hv, hW, hVt⟩ := hDyn
        subst hT hv
        change (IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 64)) = true
        rw [IntWidth.beq_iff.mpr hW, hVt]
        rfl

/-- Exact characterization of `checkValV2` at raw pointer types `*const T` /
`*mut T`, covering thin pointers, wide slice pointers, and
`*const/*mut dyn Trait`. -/
theorem checkValV2_rawPtr_iff {v : Val} {reqMut : Mutability} {pt : MirTy} :
    checkValV2 v (.rawPtr reqMut pt) = true ↔
      (isUnsizedTy pt = false ∧
        ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize) ∨
      ((∃ elem, pt = .slice elem) ∧
        ∃ p : PtrVal, ∃ len : UInt64,
          v = .slicePtr p len ∧ p.width = .isize) ∨
      ((∃ tid, pt = .dynTrait tid) ∧
        ∃ p : PtrVal, ∃ vtId : Nat,
          v = .dynPtr p vtId ∧ p.width = .isize ∧
            Nat.blt vtId (Nat.pow 2 64) = true) := by
  constructor
  · intro h
    cases v with
    | ptr p =>
      change (!isUnsizedTy pt && IntWidth.beq p.width .isize) = true at h
      cases hU : isUnsizedTy pt with
      | true => rw [hU] at h; cases h
      | false =>
        rw [hU] at h
        exact Or.inl ⟨rfl, p, rfl, IntWidth.beq_iff.mp h⟩
    | slicePtr p len =>
      cases pt with
      | slice elem =>
        exact Or.inr (Or.inl ⟨⟨elem, rfl⟩, p, len, rfl, IntWidth.beq_iff.mp h⟩)
      | str | bool | int _ _ | unit | never | char | ordering | enum _
      | tuple _ | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _
      | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | dynTrait _ | dynMetadata _ | unsupported => cases h
    | dynPtr p vtId =>
      cases pt with
      | dynTrait tid =>
        change (IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 64)) = true at h
        exact Or.inr (Or.inr ⟨⟨tid, rfl⟩, p, vtId, rfl,
          IntWidth.beq_iff.mp (bool_and_left h), bool_and_right h⟩)
      | str | bool | int _ _ | unit | never | char | ordering | enum _
      | tuple _ | ref _ _ | rawPtr _ _ | slice _ | array _ _ | vec _ | box _
      | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
      | recAdt _ _ | recSelf _ | adtEnum _ _ | dynMetadata _ | unsupported => cases h
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
    | rangeTo _ | rangeFrom _ | tuple _ | array _ | bytes _ | range _ _
    | vec _ _ _ | adtVal _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro h
    cases h with
    | inl h1 =>
      let ⟨hSized, p, hv, hW⟩ := h1
      subst hv
      change (!isUnsizedTy pt && IntWidth.beq p.width .isize) = true
      rw [hSized, IntWidth.beq_iff.mpr hW]
      rfl
    | inr h2 =>
      cases h2 with
      | inl hSlice =>
        let ⟨⟨elem, he⟩, p, len, hv, hW⟩ := hSlice
        subst he hv
        exact IntWidth.beq_iff.mpr hW
      | inr hDyn =>
        let ⟨⟨tid, hT⟩, p, vtId, hv, hW, hVt⟩ := hDyn
        subst hT hv
        change (IntWidth.beq p.width .isize && Nat.blt vtId (Nat.pow 2 64)) = true
        rw [IntWidth.beq_iff.mpr hW, hVt]
        rfl

/-- Exact inversion and introduction law for `checkValV2` at sized references
`&pt` / `&mut pt`, insulating callers from `Val` variants. -/
theorem checkValV2_ref_sized_iff {v : Val} {reqMut : Mutability} {pt : MirTy}
    (hSized : isUnsizedTy pt = false := by rfl) :
    checkValV2 v (.ref reqMut pt) = true ↔
      ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  rw [checkValV2_ref_iff]
  constructor
  · intro h
    cases h with
    | inl h1 => exact h1.2
    | inr h2 =>
      cases h2 with
      | inl hSlice =>
        cases hSlice.1 with
        | inl hEl =>
          let ⟨_, hSl⟩ := hEl
          subst hSl; cases hSized
        | inr hSt =>
          let ⟨_, hStr⟩ := hSt
          subst hStr; cases hSized
      | inr hDyn =>
        let ⟨⟨_, hT⟩, _⟩ := hDyn
        subst hT; cases hSized
  · intro hp
    exact Or.inl ⟨hSized, hp⟩

/-- Exact inversion and introduction law for `checkValV2` at sized raw pointers
`*const pt` / `*mut pt`. -/
theorem checkValV2_rawPtr_sized_iff {v : Val} {reqMut : Mutability}
    {pt : MirTy} (hSized : isUnsizedTy pt = false := by rfl) :
    checkValV2 v (.rawPtr reqMut pt) = true ↔
      ∃ p : PtrVal, v = .ptr p ∧ p.width = .isize := by
  rw [checkValV2_rawPtr_iff]
  constructor
  · intro h
    cases h with
    | inl h1 => exact h1.2
    | inr h2 =>
      cases h2 with
      | inl hSlice =>
        let ⟨_, hSl⟩ := hSlice.1
        subst hSl; cases hSized
      | inr hDyn =>
        let ⟨⟨_, hT⟩, _⟩ := hDyn
        subst hT; cases hSized
  · intro hp
    exact Or.inl ⟨hSized, hp⟩

/-- Exact inversion and introduction law for `checkValV2` at slice references
`&[elem]` / `&mut [elem]`. -/
theorem checkValV2_slicePtr_iff {v : Val} {reqMut : Mutability}
    {elem : MirTy} :
    checkValV2 v (.ref reqMut (.slice elem)) = true ↔
      ∃ p : PtrVal, ∃ len : UInt64,
        v = .slicePtr p len ∧ p.width = .isize := by
  rw [checkValV2_ref_iff]
  constructor
  · intro h
    cases h with
    | inl h1 => cases h1.1
    | inr h2 =>
      cases h2 with
      | inl hSlice => exact hSlice.2
      | inr hDyn =>
        let ⟨⟨_, hT⟩, _⟩ := hDyn
        cases hT
  · intro hp
    exact Or.inr (Or.inl ⟨Or.inl ⟨elem, rfl⟩, hp⟩)

/-- Exact inversion and introduction law for `checkValV2` at `Vec<T>`. -/
theorem checkValV2_vec_iff {v : Val} {elem : MirTy} :
    checkValV2 v (.vec elem) = true ↔
      ∃ p : PtrVal, ∃ cap len : UInt64,
        v = .vec p cap len ∧ p.width = .isize ∧ cap.toNat < Nat.pow 2 63 := by
  constructor
  · intro h
    cases v with
    | vec p cap len =>
      change (IntWidth.beq p.width .isize &&
        Nat.blt cap.toNat (Nat.pow 2 63)) = true at h
      exact ⟨p, cap, len, rfl, IntWidth.beq_iff.mp (bool_and_left h),
        lt_of_blt_true (bool_and_right h)⟩
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | array _
    | bytes _ | range _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨p, cap, len, hv, hW, hCap⟩
    subst hv
    change (IntWidth.beq p.width .isize &&
      Nat.blt cap.toNat (Nat.pow 2 63)) = true
    rw [IntWidth.beq_iff.mpr hW, blt_true_of_lt hCap]
    rfl

/-- Exact characterization of `checkValV2` at `Box<pt>`, covering both sized
pointees and boxed slices `Box<[elem]>`. -/
theorem checkValV2_box_iff {v : Val} {pt : MirTy} :
    checkValV2 v (.box pt) = true ↔
      (isUnsizedTy pt = false ∧
        ∃ p : PtrVal, v = .boxPtr p none ∧ p.width = .isize) ∨
      ((∃ elem, pt = .slice elem) ∧
        ∃ p : PtrVal, ∃ len : UInt64,
          v = .boxPtr p (some len) ∧ p.width = .isize) := by
  constructor
  · intro h
    cases v with
    | boxPtr p o =>
      cases o with
      | none =>
        change (!isUnsizedTy pt && IntWidth.beq p.width .isize) = true at h
        cases hU : isUnsizedTy pt with
        | true => rw [hU] at h; cases h
        | false =>
          rw [hU] at h
          exact Or.inl ⟨rfl, p, rfl, IntWidth.beq_iff.mp h⟩
      | some len =>
        cases pt with
        | slice elem =>
          exact Or.inr ⟨⟨elem, rfl⟩, p, len, rfl, IntWidth.beq_iff.mp h⟩
        | str | bool | int _ _ | unit | never | char | ordering | enum _
        | tuple _ | ref _ _ | rawPtr _ _ | array _ _ | vec _ | box _
        | rangeTo _ | rangeFrom _ | range _ | option _ | struct_ _ _
        | recAdt _ _ | recSelf _ | adtEnum _ _ | dynTrait _ | dynMetadata _ | unsupported => cases h
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | optionVal o => cases o <;> cases h
  · intro h
    cases h with
    | inl h1 =>
      let ⟨hSized, p, hv, hW⟩ := h1
      subst hv
      change (!isUnsizedTy pt && IntWidth.beq p.width .isize) = true
      rw [hSized, IntWidth.beq_iff.mpr hW]
      rfl
    | inr h2 =>
      let ⟨⟨elem, he⟩, p, len, hv, hW⟩ := h2
      subst he hv
      exact IntWidth.beq_iff.mpr hW

/-- Exact inversion and introduction law for `checkValV2` at sized `Box<pt>`,
insulating proofs from `Val.boxPtr`'s nested `Option UInt64` payload. -/
theorem checkValV2_boxPtr_iff {v : Val} {pt : MirTy}
    (hSized : isUnsizedTy pt = false := by rfl) :
    checkValV2 v (.box pt) = true ↔
      ∃ p : PtrVal, v = .boxPtr p none ∧ p.width = .isize := by
  rw [checkValV2_box_iff]
  constructor
  · intro h
    cases h with
    | inl h1 => exact h1.2
    | inr h2 =>
      let ⟨_, hSl⟩ := h2.1
      subst hSl; cases hSized
  · intro hp
    exact Or.inl ⟨hSized, hp⟩

/-- Exact inversion and introduction law for `checkValV2` at `Box<[elem]>`. -/
theorem checkValV2_boxSlice_iff {v : Val} {elem : MirTy} :
    checkValV2 v (.box (.slice elem)) = true ↔
      ∃ p : PtrVal, ∃ len : UInt64,
        v = .boxPtr p (some len) ∧ p.width = .isize := by
  rw [checkValV2_box_iff]
  constructor
  · intro h
    cases h with
    | inl h1 => cases h1.1
    | inr h2 => exact h2.2
  · intro hp
    exact Or.inr ⟨⟨elem, rfl⟩, hp⟩

/-- Exact inversion and introduction law for `checkValV2` at `Option<inner>`. -/
theorem checkValV2_option_iff {v : Val} {inner : MirTy} :
    checkValV2 v (.option inner) = true ↔
      v = .optionVal none ∨
        ∃ w : Val, v = .optionVal (some w) ∧ checkValV2 w inner = true := by
  constructor
  · intro h
    cases v with
    | optionVal o =>
      cases o with
      | none => exact Or.inl rfl
      | some w => exact Or.inr ⟨w, rfl, h⟩
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | tuple _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
  · intro h
    cases h with
    | inl hNone => subst hNone; rfl
    | inr hSome =>
      let ⟨w, hv, hw⟩ := hSome
      subst hv
      exact hw

/-- Exact index-lookup characterization for `checkValV2Nth`. -/
theorem checkValV2Nth_iff {p : Val} :
    ∀ {i : Nat} {vs : List MirTy},
      checkValV2Nth p i vs = true ↔
        ∃ ty : MirTy, Trusted.MirSemantics.getElem? vs i = some ty ∧
          checkValV2 p ty = true
  | _, [] => by
    constructor
    · intro h; cases h
    · intro ⟨_, hG, _⟩; cases hG
  | 0, t :: _ => by
    constructor
    · intro h; exact ⟨t, rfl, h⟩
    · intro ⟨ty, hG, hC⟩; cases hG; exact hC
  | i + 1, _ :: ts => by
    change checkValV2Nth p i ts = true ↔
      ∃ ty : MirTy, Trusted.MirSemantics.getElem? ts i = some ty ∧
        checkValV2 p ty = true
    exact checkValV2Nth_iff (p := p) (i := i) (vs := ts)

/-- Exact inversion and introduction law for `checkValV2` at payload enums
`MirTy.adtEnum`. -/
theorem checkValV2_adtEnum_iff {v : Val} {lay : AdtEnumLayout}
    {vs : List MirTy} :
    checkValV2 v (.adtEnum lay vs) = true ↔
      ∃ i : Nat, ∃ p : Val,
        v = .adtVal i p ∧ checkValV2Nth p i vs = true := by
  constructor
  · intro h
    cases v with
    | adtVal i p => exact ⟨i, p, rfl, h⟩
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
    | tuple _ | array _
    | bytes _ | range _ _ | vec _ _ _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨i, p, hv, hNth⟩
    subst hv
    exact hNth

/-- Empty field/element-list equivalence for `checkValV2List`. -/
theorem checkValV2List_nil_iff {vs : List Val} :
    checkValV2List vs [] = true ↔ vs = [] := by
  constructor
  · intro h
    cases vs with
    | nil => rfl
    | cons _ _ => cases h
  · intro h
    subst h
    rfl

/-- Cons-cell equivalence for `checkValV2List`. -/
theorem checkValV2List_cons_iff {vs : List Val} {ty : MirTy}
    {tys : List MirTy} :
    checkValV2List vs (ty :: tys) = true ↔
      ∃ v rest, vs = v :: rest ∧
        checkValV2 v ty = true ∧ checkValV2List rest tys = true := by
  constructor
  · intro h
    cases vs with
    | nil => cases h
    | cons v rest =>
      dsimp only [checkValV2List] at h
      cases hV : checkValV2 v ty with
      | false => rw [hV] at h; cases h
      | true =>
        rw [hV] at h
        exact ⟨v, rest, rfl, hV, h⟩
  · intro ⟨v, rest, hEq, hV, hRest⟩
    subst hEq
    change (checkValV2 v ty && checkValV2List rest tys) = true
    rw [hV, hRest]
    rfl

/-- Exact inversion and introduction law for `checkValV2` at tuples
`MirTy.tuple`. -/
theorem checkValV2_tuple_iff {v : Val} {ts : List MirTy} :
    checkValV2 v (.tuple ts) = true ↔
      ∃ vs : List Val, v = .tuple vs ∧ checkValV2List vs ts = true := by
  constructor
  · intro h
    cases v with
    | tuple vs => exact ⟨vs, rfl, h⟩
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨vs, hv, hL⟩
    subst hv
    exact hL

/-- Exact inversion and introduction law for `checkValV2` at structs
`MirTy.struct_`. -/
theorem checkValV2_struct_iff {v : Val} {lay : StructLayout}
    {fs : List MirTy} :
    checkValV2 v (.struct_ lay fs) = true ↔
      ∃ vs : List Val, v = .tuple vs ∧ checkValV2List vs fs = true := by
  constructor
  · intro h
    cases v with
    | tuple vs => exact ⟨vs, rfl, h⟩
    | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
    | slicePtr _ _ | rangeTo _ | rangeFrom _ | array _
    | bytes _ | range _ _ | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases h
    | boxPtr _ o => cases o <;> cases h
    | optionVal o => cases o <;> cases h
  · intro ⟨vs, hv, hL⟩
    subst hv
    exact hL

/-- Empty parameter-list equivalence for `checkArgsMatchV2`. -/
theorem checkArgsMatchV2_nil_iff {args : List Val} :
    checkArgsMatchV2 args [] = true ↔ args = [] := by
  constructor
  · intro h
    cases args with
    | nil => rfl
    | cons _ _ => cases h
  · intro h
    subst h
    rfl

/-- Cons-cell equivalence for `checkArgsMatchV2`. -/
theorem checkArgsMatchV2_cons_iff {args : List Val} {ty : MirTy}
    {tys : List MirTy} :
    checkArgsMatchV2 args (ty :: tys) = true ↔
      ∃ v rest, args = v :: rest ∧
        checkValV2 v ty = true ∧ checkArgsMatchV2 rest tys = true := by
  constructor
  · intro h
    cases args with
    | nil => cases h
    | cons v rest =>
      dsimp only [checkArgsMatchV2] at h
      cases hV : checkValV2 v ty with
      | false => rw [hV] at h; cases h
      | true =>
        rw [hV] at h
        exact ⟨v, rest, rfl, hV, h⟩
  · intro ⟨v, rest, hEq, hV, hRest⟩
    subst hEq
    change (checkValV2 v ty && checkArgsMatchV2 rest tys) = true
    rw [hV, hRest]
    rfl

/-- Generic singleton inversion for `checkArgsMatchV2 args [t0] = true`. -/
theorem checkArgsMatchV2_singleton_inv {args : List Val} {t0 : MirTy}
    (h : checkArgsMatchV2 args [t0] = true) :
    ∃ v0 : Val, args = [v0] ∧ checkValV2 v0 t0 = true := by
  cases args with
  | nil => cases h
  | cons v0 rest =>
    cases rest with
    | cons _ _ =>
      dsimp only [checkArgsMatchV2] at h
      cases hV0 : checkValV2 v0 t0 <;> rw [hV0] at h <;> cases h
    | nil =>
      dsimp only [checkArgsMatchV2] at h
      cases hV0 : checkValV2 v0 t0 with
      | false => rw [hV0] at h; cases h
      | true => exact ⟨v0, rfl, hV0⟩

/-- Generic pair inversion for `checkArgsMatchV2 args [t0, t1] = true`. -/
theorem checkArgsMatchV2_pair_inv {args : List Val} {t0 t1 : MirTy}
    (h : checkArgsMatchV2 args [t0, t1] = true) :
    ∃ v0 v1 : Val, args = [v0, v1] ∧
      checkValV2 v0 t0 = true ∧ checkValV2 v1 t1 = true := by
  cases args with
  | nil => cases h
  | cons v0 rest1 =>
    cases rest1 with
    | nil =>
      dsimp only [checkArgsMatchV2] at h
      cases hV0 : checkValV2 v0 t0 <;> rw [hV0] at h <;> cases h
    | cons v1 rest2 =>
      cases rest2 with
      | cons _ _ =>
        dsimp only [checkArgsMatchV2] at h
        cases hV0 : checkValV2 v0 t0 with
        | false => rw [hV0] at h; cases h
        | true =>
          rw [hV0] at h
          cases hV1 : checkValV2 v1 t1 <;> rw [hV1] at h <;> cases h
      | nil =>
        dsimp only [checkArgsMatchV2] at h
        cases hV0 : checkValV2 v0 t0 with
        | false => rw [hV0] at h; cases h
        | true =>
          rw [hV0] at h
          cases hV1 : checkValV2 v1 t1 with
          | false => rw [hV1] at h; cases h
          | true => exact ⟨v0, v1, rfl, hV0, hV1⟩

/-- Invert `checkArgsMatchV2 args [.ref reqMut (.slice (.int .i8 false))]`. -/
theorem checkArgsMatchV2_slice_u8_inv {reqMut : Mutability} {args : List Val}
    (h : checkArgsMatchV2 args [.ref reqMut (.slice (.int .i8 false))] = true) :
    ∃ (ptrAid : Option AllocId) (ptrOff : UInt64) (len : UInt64),
      args = [.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len] := by
  let ⟨v0, hv0, hMatch⟩ := checkArgsMatchV2_singleton_inv h
  let ⟨ptr, len, hPtr, hW⟩ := checkValV2_slice_u8_inv hMatch
  cases ptr with
  | mk ptrAid ptrOff ptrW =>
    dsimp only at hW
    subst hW hPtr hv0
    exact ⟨ptrAid, ptrOff, len, rfl⟩

/-- Invert `checkArgsMatchV2` for `[&'a [u8] / &'a mut [u8], usize]`. -/
theorem checkArgsMatchV2_slice_u8_isize_inv {reqMut : Mutability}
    {args : List Val}
    (h : checkArgsMatchV2 args
      [.ref reqMut (.slice (.int .i8 false)), .int .isize false] = true) :
    ∃ (ptr : PtrVal) (len : UInt64) (midBits : BitVec 128),
      args = [.slicePtr ptr len, .scalar ⟨.isize, false, midBits⟩] ∧
      ptr.width = .isize ∧
      ScalarVal.wf ⟨.isize, false, midBits⟩ = true := by
  let ⟨v0, v1, hArgs, h0, h1⟩ := checkArgsMatchV2_pair_inv h
  let ⟨ptr, len, hv0, hPtrW⟩ := checkValV2_slice_u8_inv h0
  let ⟨midBits, hv1, hMidWf⟩ := checkValV2_isize_inv h1
  subst hv0 hv1 hArgs
  exact ⟨ptr, len, midBits, rfl, hPtrW, hMidWf⟩

/-- Invert `ValidEntryArgsV2` for one `&[u8]`/`&mut [u8]` slice param. -/
theorem validEntryArgsV2_slice_u8_inv {body : Body} {reqMut : Mutability}
    {q : Query}
    (hParams : (body.locals.drop 1).take body.argumentCount =
      [.ref reqMut (.slice (.int .i8 false))])
    (hValid : ValidEntryArgsV2 body q) :
    ∃ (ptrAid : Option AllocId) (ptrOff : UInt64) (len : UInt64),
      q.args = [.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len] ∧
      validCallerMemory q.callerMem = true ∧
      refValidInMem (entryMemoryWithCaller q.callerMem) reqMut
        (.slice (.int .i8 false)) (.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len) =
        .ok () := by
  let ⟨hCM, hMatch, hRefs, _, _⟩ := hValid
  have hMatch' :
      checkArgsMatchV2 q.args
        [.ref reqMut (.slice (.int .i8 false))] = true := by
    rw [← hParams]; exact hMatch
  let ⟨ptrAid, ptrOff, len, hArgs⟩ := checkArgsMatchV2_slice_u8_inv hMatch'
  refine ⟨ptrAid, ptrOff, len, hArgs, hCM, ?_⟩
  have hNoDyn :
      tyListHasDynV2 [.ref reqMut (.slice (.int .i8 false))] = false := rfl
  have hRefs' :
      refsValidInMemList (entryMemoryWithCaller q.callerMem)
        [.ref reqMut (.slice (.int .i8 false))]
        [.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len] = true := by
    rw [hParams, hNoDyn] at hRefs
    rw [hArgs] at hRefs
    exact hRefs
  dsimp only [refsValidInMemList, refsValidInMem] at hRefs'
  cases hR : refValidInMem (entryMemoryWithCaller q.callerMem) reqMut
      (.slice (.int .i8 false)) (.slicePtr ⟨ptrAid, ptrOff, .isize⟩ len) with
  | error k => rw [hR] at hRefs'; cases hRefs'
  | ok u => cases u; rfl

private theorem heapElemsOfV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (elem : MirTy) (p : PtrVal)
    (n : Nat) : heapElemsOfV2 m1 elem p n = heapElemsOfV2 m2 elem p n := by
  unfold heapElemsOfV2
  rw [hEq]


private theorem ownedHeapBufValidInMem_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (elem : MirTy)
    (p : PtrVal) (cap len : UInt64) :
    ownedHeapBufValidInMem m1 isMut elem p cap len =
      ownedHeapBufValidInMem m2 isMut elem p cap len := by
  cases m1 with
  | mk n1 a1 =>
    cases m2 with
    | mk n2 a2 =>
      dsimp only at hEq
      subst hEq
      rfl

private theorem recAllValsV2_congr
    {f g : List AllocId → Val → Except FaultKind (List AllocId)}
    (h : ∀ vis v, f vis v = g vis v) :
    ∀ vis vs, recAllValsV2 f vis vs = recAllValsV2 g vis vs
  | _, [] => rfl
  | vis, v :: vs => by
    unfold recAllValsV2
    rw [h vis v]
    cases g vis v with
    | error k => rfl
    | ok vis' => exact recAllValsV2_congr h vis' vs

private theorem recEnterBufV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool)
    {r1 r2 : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
    (hr : ∀ vis t v, r1 vis t v = r2 vis t v) (vis : List AllocId)
    (elem : MirTy) (p : PtrVal) (cap len : UInt64) :
    recEnterBufV2 m1 isMut r1 vis elem p cap len =
      recEnterBufV2 m2 isMut r2 vis elem p cap len := by
  have hBody : ∀ vis' : List AllocId,
      (match ownedHeapBufValidInMem m1 isMut elem p cap len with
       | Except.error k => Except.error k
       | Except.ok () =>
         if !tyHasHeapHandleV2 elem then
           Except.ok vis'
         else
           match heapElemsOfV2 m1 elem p len.toNat with
           | Except.error k => Except.error k
           | Except.ok vs => recAllValsV2 (fun vs' v => r1 vs' elem v) vis' vs) =
      (match ownedHeapBufValidInMem m2 isMut elem p cap len with
       | Except.error k => Except.error k
       | Except.ok () =>
         if !tyHasHeapHandleV2 elem then
           Except.ok vis'
         else
           match heapElemsOfV2 m2 elem p len.toNat with
           | Except.error k => Except.error k
           | Except.ok vs => recAllValsV2 (fun vs' v => r2 vs' elem v) vis' vs) := by
    intro vis'
    rw [ownedHeapBufValidInMem_allocations_eq hEq,
      heapElemsOfV2_allocations_eq hEq]
    cases ownedHeapBufValidInMem m2 isMut elem p cap len with
    | error k => rfl
    | ok u =>
      cases u
      cases tyHasHeapHandleV2 elem with
      | false => rfl
      | true =>
        cases heapElemsOfV2 m2 elem p len.toNat with
        | error k => rfl
        | ok vs =>
          dsimp only
          exact recAllValsV2_congr (fun vs' v => hr vs' elem v) vis' vs
  unfold recEnterBufV2
  dsimp only
  cases p.allocId with
  | none =>
    dsimp only
    exact hBody vis
  | some aid =>
    dsimp only
    cases allocIdListContains aid vis with
    | true => rfl
    | false => exact hBody (aid :: vis)

mutual
  private theorem recOwnedWalkV2_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (isMut : Bool)
      {r1 r2 : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hr : ∀ vis t v, r1 vis t v = r2 vis t v) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (ty : MirTy)
        (v : Val),
        recOwnedWalkV2 m1 isMut r1 self vis ty v =
          recOwnedWalkV2 m2 isMut r2 self vis ty v
    | _, vis, .recAdt j defn, v => by
      unfold recOwnedWalkV2
      exact recOwnedWalkV2_allocations_eq hEq isMut hr _ vis defn v
    | self, vis, .struct_ _ fs, v => by
      cases v with
      | tuple vs =>
        unfold recOwnedWalkV2
        exact recOwnedWalkListV2_allocations_eq hEq isMut hr self vis fs vs
      | _ => rfl
    | self, vis, .tuple fs, v => by
      cases v with
      | tuple vs =>
        unfold recOwnedWalkV2
        exact recOwnedWalkListV2_allocations_eq hEq isMut hr self vis fs vs
      | _ => rfl
    | self, vis, .option inner, v => by
      cases v with
      | optionVal o =>
        cases o with
        | none => rfl
        | some w =>
          unfold recOwnedWalkV2
          exact recOwnedWalkV2_allocations_eq hEq isMut hr self vis inner w
      | _ => rfl
    | self, vis, .vec e, v => by
      cases v with
      | vec p cap len =>
        unfold recOwnedWalkV2
        cases recResolveV2 self e with
        | none => rfl
        | some e' =>
          cases Nat.blt cap.toNat isizeMaxBytes with
          | false => rfl
          | true => exact recEnterBufV2_allocations_eq hEq isMut hr _ _ _ _ _
      | _ => rfl
    | self, vis, .box pt, v => by
      cases v with
      | boxPtr p o =>
        cases o with
        | some len =>
          cases pt with
          | slice e =>
            unfold recOwnedWalkV2
            cases recResolveV2 self e with
            | none => rfl
            | some e' =>
              exact recEnterBufV2_allocations_eq hEq isMut hr _ _ _ _ _
          | _ => rfl
        | none =>
          -- Case on `pt` to reduce the walk's match, then fold it back so
          -- that one proof names `recResolveV2 self pt` for every `pt`.
          cases hpt : pt <;>
          ( unfold recOwnedWalkV2
            rw [← hpt]
            cases recResolveV2 self pt with
            | none => rfl
            | some pt' =>
              dsimp only
              rw [recEnterBufV2_allocations_eq hEq isMut hr])
      | _ => cases pt <;> rfl
    | self, vis, .array elem n, v => by
      cases v with
      | array vs =>
        unfold recOwnedWalkV2
        cases recResolveV2 self elem with
        | none => rfl
        | some _ =>
          dsimp only
          cases Nat.beq vs.length n with
          | false => rfl
          | true =>
            exact recAllValsV2_congr
              (fun vis' x =>
                recOwnedWalkV2_allocations_eq hEq isMut hr self vis' elem x)
              vis vs
      | _ => rfl
    | self, vis, .adtEnum _ ts, v => by
      cases v with
      | adtVal i p =>
        unfold recOwnedWalkV2
        exact recOwnedWalkNthV2_allocations_eq hEq isMut hr self vis p i ts
      | _ => rfl
    | _, _, .bool, _ | _, _, .int _ _, _ | _, _, .unit, _ | _, _, .never, _
    | _, _, .char, _ | _, _, .ordering, _ | _, _, .enum _, _
    | _, _, .rawPtr _ _, _ | _, _, .slice _, _ | _, _, .rangeTo _, _
    | _, _, .rangeFrom _, _ | _, _, .range _, _ | _, _, .unsupported, _
    | _, _, .ref _ _, _ | _, _, .recSelf _, _
    | _, _, .dynTrait _, _ | _, _, .dynMetadata _, _
    | _, _, .str, _ => rfl

  private theorem recOwnedWalkListV2_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (isMut : Bool)
      {r1 r2 : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hr : ∀ vis t v, r1 vis t v = r2 vis t v) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (ts : List MirTy)
        (vs : List Val),
        recOwnedWalkListV2 m1 isMut r1 self vis ts vs =
          recOwnedWalkListV2 m2 isMut r2 self vis ts vs
    | _, _, [], [] => rfl
    | _, _, [], _ :: _ | _, _, _ :: _, [] => rfl
    | self, vis, t :: ts, v :: vs => by
      unfold recOwnedWalkListV2
      rw [recOwnedWalkV2_allocations_eq hEq isMut hr self vis t v]
      cases recOwnedWalkV2 m2 isMut r2 self vis t v with
      | error k => rfl
      | ok vis' =>
        exact recOwnedWalkListV2_allocations_eq hEq isMut hr self vis' ts vs

  private theorem recOwnedWalkNthV2_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (isMut : Bool)
      {r1 r2 : List AllocId → MirTy → Val → Except FaultKind (List AllocId)}
      (hr : ∀ vis t v, r1 vis t v = r2 vis t v) :
      ∀ (self : Option (Nat × MirTy)) (vis : List AllocId) (p : Val) (i : Nat)
        (ts : List MirTy),
        recOwnedWalkNthV2 m1 isMut r1 self vis p i ts =
          recOwnedWalkNthV2 m2 isMut r2 self vis p i ts
    | _, _, _, _, [] => rfl
    | self, vis, p, 0, t :: _ => by
      unfold recOwnedWalkNthV2
      exact recOwnedWalkV2_allocations_eq hEq isMut hr self vis t p
    | self, vis, p, i + 1, _ :: ts => by
      unfold recOwnedWalkNthV2
      exact recOwnedWalkNthV2_allocations_eq hEq isMut hr self vis p i ts
end

private theorem recOwnedValidAtV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) :
    ∀ (fuel : Nat) (vis : List AllocId) (ty : MirTy) (v : Val),
      recOwnedValidAtV2 m1 isMut fuel vis ty v =
        recOwnedValidAtV2 m2 isMut fuel vis ty v
  | 0, _, _, _ => rfl
  | fuel + 1, vis, ty, v => by
    unfold recOwnedValidAtV2
    exact recOwnedWalkV2_allocations_eq hEq isMut
      (recOwnedValidAtV2_allocations_eq hEq isMut fuel) none vis ty v

private theorem recOwnedValidFromV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool)
    (vis : List AllocId) (ty : MirTy) (v : Val) :
    recOwnedValidFromV2 m1 isMut vis ty v =
      recOwnedValidFromV2 m2 isMut vis ty v := by
  unfold recOwnedValidFromV2
  rw [hEq, recOwnedValidAtV2_allocations_eq hEq]

private theorem recOwnedValidV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (ty : MirTy)
    (v : Val) :
    recOwnedValidV2 m1 isMut ty v = recOwnedValidV2 m2 isMut ty v := by
  unfold recOwnedValidV2
  rw [hEq, recOwnedValidAtV2_allocations_eq hEq]

/-- `ownedValidInMem` depends only on `m.allocations`. -/
theorem ownedValidInMem_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (ty : MirTy)
    (v : Val) :
    ownedValidInMem m1 isMut ty v = ownedValidInMem m2 isMut ty v :=
  recOwnedValidV2_allocations_eq hEq isMut ty v


private theorem sliceRefRawCheck_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (sz al : Nat)
    (p : PtrVal) (len : UInt64) :
    sliceRefRawCheck m1 isMut sz al p len =
      sliceRefRawCheck m2 isMut sz al p len := by
  cases m1 with
  | mk n1 a1 =>
    cases m2 with
    | mk n2 a2 =>
      dsimp only at hEq
      subst hEq
      rfl

private theorem sliceFromRawPartsCheck_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (sz al : Nat)
    (p : PtrVal) (len : UInt64) :
    sliceFromRawPartsCheck m1 isMut sz al p len =
      sliceFromRawPartsCheck m2 isMut sz al p len := by
  cases m1 with
  | mk n1 a1 =>
    cases m2 with
    | mk n2 a2 =>
      dsimp only at hEq
      subst hEq
      rfl

-- Stated for the partial application so that `rw` can rewrite it under the
-- `.ptr innerP` arm of `refValidInMem`, without splitting that match.
private theorem sharedIntRefValidInMem_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (w : IntWidth) (sg : Bool) :
    sharedIntRefValidInMem m1 w sg = sharedIntRefValidInMem m2 w sg := by
  cases m1 with
  | mk n1 a1 =>
    cases m2 with
    | mk n2 a2 =>
      dsimp only at hEq
      subst hEq
      rfl

private theorem ptrValidInMemFromV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool)
    (outerVis : List AllocId) (pointee : MirTy) (p : PtrVal) :
    ptrValidInMemFromV2 m1 isMut outerVis pointee p =
      ptrValidInMemFromV2 m2 isMut outerVis pointee p := by
  -- Case on each discriminant that binds the decoded value, so that the
  -- rewrite meets `recOwnedValidFromV2` outside any binder (no `funext`).
  unfold ptrValidInMemFromV2
  rw [hEq]
  cases layoutOfTyV2 pointee with
  | none => rfl
  | some lay =>
    dsimp only
    cases p.allocId with
    | none =>
      dsimp only
      cases decodeValV2 profileV2TargetEndian pointee [] with
      | error k => rfl
      | ok o =>
        cases o with
        | none => rfl
        | some d => dsimp only; rw [recOwnedValidFromV2_allocations_eq hEq]
    | some aid =>
      dsimp only
      cases findAllocation aid m2.allocations with
      | none => rfl
      | some a =>
        dsimp only
        cases decodeValV2 profileV2TargetEndian pointee
            ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
        | error k => rfl
        | ok o =>
          cases o with
          | none => rfl
          | some d => dsimp only; rw [recOwnedValidFromV2_allocations_eq hEq]

private theorem sliceNonIntBody_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (isMut : Bool) (elem : MirTy)
    (lay : LayoutData) (p : PtrVal) (len : UInt64) :
    sliceNonIntBody m1 isMut elem lay p len =
      sliceNonIntBody m2 isMut elem lay p len := by
  unfold sliceNonIntBody
  rw [sliceRefRawCheck_allocations_eq hEq]
  cases sliceRefRawCheck m2 isMut lay.size lay.alignLog2 p len with
  | error k => rfl
  | ok o =>
    cases o with
    | none => rfl
    | some a =>
      dsimp only
      cases validateSliceElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
          len.toNat with
      | error k => rfl
      | ok u =>
        cases u
        cases decodeElemsV2 elem a.bytes lay.size p.offsetBytes.toNat
            len.toNat with
        | error k => rfl
        | ok vs =>
          dsimp only
          rw [hEq, recAllValsV2_congr
            (fun vis v => recOwnedValidAtV2_allocations_eq hEq _
              (m2.allocations.length + 2) vis elem v)
            [a.allocId] vs]

private theorem refPtrBody_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (reqMut : Mutability) (pt : MirTy)
    (p : PtrVal) :
    refPtrBody m1 reqMut pt p = refPtrBody m2 reqMut pt p := by
  unfold refPtrBody
  rw [hEq]
  cases layoutOfTyV2 pt with
  | none => rfl
  | some lay =>
    cases p.allocId with
    | none =>
      cases decodeValV2 profileV2TargetEndian pt [] with
      | error k => rfl
      | ok o =>
        cases o with
        | none => rfl
        | some d => dsimp only; rw [ownedValidInMem_allocations_eq hEq]
    | some aid =>
      dsimp only
      cases findAllocation aid m2.allocations with
      | none => rfl
      | some a =>
        dsimp only
        cases decodeValV2 profileV2TargetEndian pt
            ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
        | error k => rfl
        | ok o =>
          cases o with
          | none => rfl
          | some d => dsimp only; rw [recOwnedValidFromV2_allocations_eq hEq]

private theorem refNestedRefBody_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (reqMut innerMut : Mutability)
    (innerPt : MirTy) (p : PtrVal) :
    refNestedRefBody m1 reqMut innerMut innerPt p =
      refNestedRefBody m2 reqMut innerMut innerPt p := by
  unfold refNestedRefBody
  rw [hEq]
  cases p.allocId with
  | none => rfl
  | some aid =>
    dsimp only
    cases findAllocation aid m2.allocations with
    | none => rfl
    | some a =>
      dsimp only
      cases decodeValV2 profileV2TargetEndian (.ref innerMut innerPt)
          ((a.bytes.drop p.offsetBytes.toNat).take 8) with
      | error k => rfl
      | ok o =>
        cases o with
        | none => rfl
        | some w =>
          cases w with
          | ptr innerP =>
            dsimp only
            rw [ptrValidInMemFromV2_allocations_eq hEq]
          | _ => rfl

private theorem refValidInMem_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (reqMut : Mutability)
    (pt : MirTy) (v : Val) :
    refValidInMem m1 reqMut pt v = refValidInMem m2 reqMut pt v := by
  cases hPS : isPtrOrSliceVal v with
  | false =>
    rw [refValidInMem_other_val_err m1 reqMut pt v hPS,
        refValidInMem_other_val_err m2 reqMut pt v hPS]
  | true =>
    cases eq_ptr_or_slicePtr_of_isPtrOrSliceVal hPS with
    | inl hPtr =>
      let ⟨p, hp⟩ := hPtr
      subst hp
      cases hRS : isRefOrStrTy pt with
      | false =>
        rw [refValidInMem_ptr_eq m1 reqMut pt p hRS,
            refValidInMem_ptr_eq m2 reqMut pt p hRS]
        exact refPtrBody_allocations_eq hEq reqMut pt p
      | true =>
        cases eq_ref_or_str_of_isRefOrStrTy hRS with
        | inl hStr => subst hStr; rfl
        | inr hRef =>
          let ⟨innerMut, innerPt, hRefEq⟩ := hRef
          subst hRefEq
          cases hSR : isSharedIntRef (.ref innerMut innerPt) with
          | true =>
            let ⟨hMutEq, w, s, hPtEq⟩ := eq_shared_int_ref_of_isSharedIntRef hSR
            subst hMutEq; subst hPtEq
            unfold refValidInMem
            dsimp only
            rw [hEq, sharedIntRefValidInMem_allocations_eq hEq]
          | false =>
            rw [refValidInMem_nestedRef_eq m1 reqMut innerMut innerPt p hSR,
                refValidInMem_nestedRef_eq m2 reqMut innerMut innerPt p hSR]
            exact refNestedRefBody_allocations_eq hEq reqMut innerMut innerPt p
    | inr hSp =>
      let ⟨p, len, hsp⟩ := hSp
      subst hsp
      cases pt with
      | str =>
        unfold refValidInMem
        dsimp only
        rw [sliceFromRawPartsCheck_allocations_eq hEq]
      | slice elem =>
        cases hInt : isIntMirTy elem with
        | true =>
          let ⟨w, s, hws⟩ := eq_int_of_isIntMirTy hInt
          subst hws
          rw [refValidInMem_slice_int_eq m1 reqMut w s p len,
              refValidInMem_slice_int_eq m2 reqMut w s p len]
          cases layoutOfTyV2 (.int w s) with
          | none => rfl
          | some lay =>
            dsimp only
            rw [sliceFromRawPartsCheck_allocations_eq hEq]
        | false =>
          rw [refValidInMem_slice_nonint_eq m1 reqMut elem p len hInt,
              refValidInMem_slice_nonint_eq m2 reqMut elem p len hInt]
          cases layoutOfTyV2 elem with
          | none => rfl
          | some lay =>
            dsimp only
            rw [sliceNonIntBody_allocations_eq hEq (Mutability.beq reqMut .mut)
              elem lay p len]
      | ref rm rpt =>
        unfold refValidInMem
        cases rm <;> cases rpt <;> rfl
      | _ =>
        unfold refValidInMem; rfl

mutual
  /-- `refsValidInMem` depends only on `m.allocations`, not `m.nextAllocId`. -/
  theorem refsValidInMem_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) :
      ∀ (ty : MirTy) (v : Val),
        refsValidInMem m1 ty v = refsValidInMem m2 ty v
    | .ref reqMut pt, v => by
      unfold refsValidInMem
      rw [refValidInMem_allocations_eq hEq reqMut pt v]
    | .tuple fs, .tuple vs => by
      unfold refsValidInMem
      exact refsValidInMemList_allocations_eq hEq fs vs
    | .tuple _, .scalar _ | .tuple _, .bool _ | .tuple _, .char _
    | .tuple _, .ordering _ | .tuple _, .unit | .tuple _, .enumVal _ _
    | .tuple _, .ptr _ | .tuple _, .slicePtr _ _
    | .tuple _, .dynPtr _ _ | .tuple _, .dynMeta _ | .tuple _, .rangeTo _
    | .tuple _, .rangeFrom _ | .tuple _, .range _ _ | .tuple _, .optionVal _
    | .tuple _, .array _ | .tuple _, .vec _ _ _ | .tuple _, .boxPtr _ _
    | .tuple _, .bytes _ | .tuple _, .adtVal _ _ => rfl
    | .array elem _, .array vs => by
      unfold refsValidInMem
      dsimp only
      rw [ownedValidInMem_allocations_eq hEq,
        refsValidInMemArray_allocations_eq hEq elem vs]
    | .array _ _, .scalar _ | .array _ _, .bool _ | .array _ _, .char _
    | .array _ _, .ordering _ | .array _ _, .unit | .array _ _, .enumVal _ _
    | .array _ _, .ptr _ | .array _ _, .slicePtr _ _
    | .array _ _, .dynPtr _ _ | .array _ _, .dynMeta _ | .array _ _, .rangeTo _
    | .array _ _, .rangeFrom _ | .array _ _, .range _ _
    | .array _ _, .optionVal _ | .array _ _, .tuple _
    | .array _ _, .vec _ _ _ | .array _ _, .boxPtr _ _
    | .array _ _, .bytes _ | .array _ _, .adtVal _ _ => by
      unfold refsValidInMem
      dsimp only
      rw [ownedValidInMem_allocations_eq hEq]
    | .option inner, .optionVal (some innerV) => by
      unfold refsValidInMem
      exact refsValidInMem_allocations_eq hEq inner innerV
    | .option _, .optionVal none => rfl
    | .option _, .scalar _ | .option _, .bool _ | .option _, .char _
    | .option _, .ordering _ | .option _, .unit | .option _, .enumVal _ _
    | .option _, .ptr _ | .option _, .slicePtr _ _
    | .option _, .dynPtr _ _ | .option _, .dynMeta _ | .option _, .rangeTo _
    | .option _, .rangeFrom _ | .option _, .range _ _ | .option _, .tuple _
    | .option _, .array _ | .option _, .vec _ _ _ | .option _, .boxPtr _ _
    | .option _, .bytes _ | .option _, .adtVal _ _ => rfl
    | .struct_ _ fs, .tuple vs => by
      unfold refsValidInMem
      exact refsValidInMemList_allocations_eq hEq fs vs
    | .struct_ _ _, .scalar _ | .struct_ _ _, .ptr _
    | .struct_ _ _, .slicePtr _ _ | .struct_ _ _, .dynPtr _ _
    | .struct_ _ _, .dynMeta _ | .struct_ _ _, .vec _ _ _
    | .struct_ _ _, .boxPtr _ _ | .struct_ _ _, .rangeTo _
    | .struct_ _ _, .rangeFrom _ | .struct_ _ _, .range _ _
    | .struct_ _ _, .optionVal _ | .struct_ _ _, .bool _
    | .struct_ _ _, .char _ | .struct_ _ _, .ordering _
    | .struct_ _ _, .unit | .struct_ _ _, .enumVal _ _
    | .struct_ _ _, .array _ | .struct_ _ _, .bytes _
    | .struct_ _ _, .adtVal _ _ => rfl
    | .vec _, v => by
      unfold refsValidInMem
      cases v <;> first
        | rfl
        | (dsimp only; rw [ownedValidInMem_allocations_eq hEq])
    | .box _, v => by
      unfold refsValidInMem
      cases v <;> first
        | rfl
        | (dsimp only; rw [ownedValidInMem_allocations_eq hEq])
    | .recAdt _ _, v => by
      unfold refsValidInMem
      rw [ownedValidInMem_allocations_eq hEq]
    | .bool, v | .int _ _, v | .unit, v | .never, v | .char, v | .str, v
    | .ordering, v | .enum _, v | .rawPtr _ _, v | .slice _, v
    | .rangeTo _, v | .rangeFrom _, v | .range _, v | .recSelf _, v
    | .dynTrait _, v | .dynMetadata _, v
    | .unsupported, v => by
      unfold refsValidInMem
      cases v <;> rfl
    -- A payload enum recurses into the payload fields, so its value is
    -- matched here to keep the recursion structural.
    | .adtEnum _ ts, .adtVal i (.tuple pvs) => by
      unfold refsValidInMem
      rw [ownedValidInMem_allocations_eq hEq]
      dsimp only
      cases Trusted.MirSemantics.getElem? ts i with
      | none => rfl
      | some t =>
        cases t with
        | struct_ _ fs =>
          dsimp only
          rw [refsValidInMemList_allocations_eq hEq fs pvs]
        | _ => rfl
    | .adtEnum _ _, .adtVal _ (.scalar _) | .adtEnum _ _, .adtVal _ (.ptr _)
    | .adtEnum _ _, .adtVal _ (.slicePtr _ _)
    | .adtEnum _ _, .adtVal _ (.dynPtr _ _)
    | .adtEnum _ _, .adtVal _ (.dynMeta _)
    | .adtEnum _ _, .adtVal _ (.vec _ _ _)
    | .adtEnum _ _, .adtVal _ (.boxPtr _ _)
    | .adtEnum _ _, .adtVal _ (.rangeTo _)
    | .adtEnum _ _, .adtVal _ (.rangeFrom _)
    | .adtEnum _ _, .adtVal _ (.range _ _)
    | .adtEnum _ _, .adtVal _ (.optionVal _)
    | .adtEnum _ _, .adtVal _ (.bool _) | .adtEnum _ _, .adtVal _ (.char _)
    | .adtEnum _ _, .adtVal _ (.ordering _) | .adtEnum _ _, .adtVal _ .unit
    | .adtEnum _ _, .adtVal _ (.enumVal _ _)
    | .adtEnum _ _, .adtVal _ (.adtVal _ _)
    | .adtEnum _ _, .adtVal _ (.array _) | .adtEnum _ _, .adtVal _ (.bytes _)
    | .adtEnum _ _, .scalar _ | .adtEnum _ _, .ptr _
    | .adtEnum _ _, .slicePtr _ _ | .adtEnum _ _, .dynPtr _ _
    | .adtEnum _ _, .dynMeta _ | .adtEnum _ _, .vec _ _ _
    | .adtEnum _ _, .boxPtr _ _ | .adtEnum _ _, .rangeTo _
    | .adtEnum _ _, .rangeFrom _ | .adtEnum _ _, .range _ _
    | .adtEnum _ _, .optionVal _ | .adtEnum _ _, .bool _
    | .adtEnum _ _, .char _ | .adtEnum _ _, .ordering _
    | .adtEnum _ _, .unit | .adtEnum _ _, .enumVal _ _
    | .adtEnum _ _, .tuple _ | .adtEnum _ _, .array _
    | .adtEnum _ _, .bytes _ => by
      unfold refsValidInMem
      dsimp only
      rw [ownedValidInMem_allocations_eq hEq]

  /-- `refsValidInMemList` depends only on `m.allocations`. -/
  theorem refsValidInMemList_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) :
      ∀ (tys : List MirTy) (vs : List Val),
        refsValidInMemList m1 tys vs = refsValidInMemList m2 tys vs
    | [], [] => rfl
    | t :: ts, v :: vs => by
      unfold refsValidInMemList
      rw [refsValidInMem_allocations_eq hEq t v,
        refsValidInMemList_allocations_eq hEq ts vs]
    | [], _ :: _ | _ :: _, [] => rfl

  /-- `refsValidInMemArray` depends only on `m.allocations`. -/
  theorem refsValidInMemArray_allocations_eq {m1 m2 : MemoryState}
      (hEq : m1.allocations = m2.allocations) (elem : MirTy) :
      ∀ (vs : List Val),
        refsValidInMemArray m1 elem vs = refsValidInMemArray m2 elem vs
    | [] => rfl
    | v :: vs => by
      unfold refsValidInMemArray
      rw [refsValidInMem_allocations_eq hEq elem v,
        refsValidInMemArray_allocations_eq hEq elem vs]
end

/-- `entryMemoryForArgsV2` preserves `entryMemoryWithCaller`'s allocations. -/
theorem entryMemoryForArgsV2_allocations_eq (cm : CallerMemory)
    (paramTys : List MirTy) (args : List Val) :
    (entryMemoryForArgsV2 cm paramTys args).allocations =
      (entryMemoryWithCaller cm).allocations := by
  unfold entryMemoryForArgsV2
  cases tyListHasRawPtrV2 paramTys <;> rfl

private theorem collectValSpansV2_congr
    {f g : Val → List (Bool × AllocId × Nat × Nat)}
    (h : ∀ v, f v = g v) :
    ∀ vs : List Val, collectValSpansV2 f vs = collectValSpansV2 g vs
  | [] => rfl
  | v :: vs => by
    unfold collectValSpansV2
    rw [h v, collectValSpansV2_congr h vs]

private theorem nestedOwnedEnterBufSpansV2_allocations_eq
    {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
    {r1 r2 : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat)}
    (hr : ∀ b t v, r1 b t v = r2 b t v) (inHeap isMut : Bool) (elem : MirTy)
    (p : PtrVal) (cap len : UInt64) :
    nestedOwnedEnterBufSpansV2 m1 r1 inHeap isMut elem p cap len =
      nestedOwnedEnterBufSpansV2 m2 r2 inHeap isMut elem p cap len := by
  unfold nestedOwnedEnterBufSpansV2
  rw [heapElemsOfV2_allocations_eq hEq]
  cases tyHasHeapHandleV2 elem with
  | false => rfl
  | true =>
    cases heapElemsOfV2 m2 elem p len.toNat with
    | error _ => rfl
    | ok vs =>
      dsimp only
      rw [collectValSpansV2_congr (fun v => hr isMut elem v) vs]

private theorem nestedOwnedRefSpansV2_allocations_eq
    {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
    {r1 r2 : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat)}
    (hr : ∀ b t v, r1 b t v = r2 b t v) (isMut : Bool) (reqMut : Mutability)
    (pt : MirTy) (v : Val) :
    nestedOwnedRefSpansV2 m1 r1 isMut reqMut pt v =
      nestedOwnedRefSpansV2 m2 r2 isMut reqMut pt v := by
  cases v with
  | slicePtr p len =>
    cases pt with
    | slice elem =>
      unfold nestedOwnedRefSpansV2
      dsimp only
      rw [hEq]
      cases layoutOfTyV2 elem with
      | none => rfl
      | some lay =>
        cases p.allocId with
        | none => rfl
        | some aid =>
          dsimp only
          cases findAllocation aid m2.allocations with
          | none => rfl
          | some a =>
            dsimp only
            cases decodeElemsV2 elem a.bytes lay.size
                p.offsetBytes.toNat len.toNat with
            | error _ => rfl
            | ok vs =>
              dsimp only
              rw [collectValSpansV2_congr
                (fun w => hr (isMut && Mutability.beq reqMut .mut) elem w) vs]
    | _ => rfl
  | ptr p =>
    cases hpt : pt <;>
    ( unfold nestedOwnedRefSpansV2
      dsimp only
      rw [← hpt, hEq]
      cases layoutOfTyV2 pt with
      | none => rfl
      | some lay =>
        cases p.allocId with
        | none => rfl
        | some aid =>
          dsimp only
          cases findAllocation aid m2.allocations with
          | none => rfl
          | some a =>
            dsimp only
            cases decodeValV2 profileV2TargetEndian pt
                ((a.bytes.drop p.offsetBytes.toNat).take lay.size) with
            | error _ => rfl
            | ok o =>
              cases o with
              | none => rfl
              | some decVal =>
                dsimp only
                rw [hr (isMut && Mutability.beq reqMut .mut) pt decVal])
  | _ => cases pt <;> rfl

mutual
  private theorem nestedOwnedWalkSpansV2_allocations_eq
      {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
      {r1 r2 : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat)}
      (hr : ∀ b t v, r1 b t v = r2 b t v) :
      ∀ (inHeap isMut : Bool) (self : Option (Nat × MirTy)) (ty : MirTy)
        (v : Val),
        nestedOwnedWalkSpansV2 m1 r1 inHeap isMut self ty v =
          nestedOwnedWalkSpansV2 m2 r2 inHeap isMut self ty v
    | inHeap, isMut, _, .recAdt j defn, v => by
      unfold nestedOwnedWalkSpansV2
      exact nestedOwnedWalkSpansV2_allocations_eq hEq hr inHeap isMut _ defn v
    | inHeap, isMut, self, .struct_ _ fs, v => by
      cases v with
      | tuple vs =>
        unfold nestedOwnedWalkSpansV2
        exact nestedOwnedWalkSpansListV2_allocations_eq hEq hr inHeap isMut
          self fs vs
      | _ => rfl
    | inHeap, isMut, self, .tuple fs, v => by
      cases v with
      | tuple vs =>
        unfold nestedOwnedWalkSpansV2
        exact nestedOwnedWalkSpansListV2_allocations_eq hEq hr inHeap isMut
          self fs vs
      | _ => rfl
    | inHeap, isMut, self, .option inner, v => by
      cases v with
      | optionVal o =>
        cases o with
        | none => rfl
        | some w =>
          unfold nestedOwnedWalkSpansV2
          exact nestedOwnedWalkSpansV2_allocations_eq hEq hr inHeap isMut self
            inner w
      | _ => rfl
    | inHeap, isMut, self, .array elem _, v => by
      cases v with
      | array vs =>
        unfold nestedOwnedWalkSpansV2
        exact collectValSpansV2_congr
          (fun x =>
            nestedOwnedWalkSpansV2_allocations_eq hEq hr inHeap isMut self
              elem x)
          vs
      | _ => rfl
    | inHeap, isMut, self, .vec e, v => by
      cases v with
      | vec p cap len =>
        unfold nestedOwnedWalkSpansV2
        cases recResolveV2 self e with
        | none => rfl
        | some e' =>
          exact nestedOwnedEnterBufSpansV2_allocations_eq hEq hr inHeap isMut
            e' p cap len
      | _ => rfl
    | inHeap, isMut, self, .box pt, v => by
      cases v with
      | boxPtr p o =>
        cases o with
        | some len =>
          cases pt with
          | slice e =>
            unfold nestedOwnedWalkSpansV2
            cases recResolveV2 self e with
            | none => rfl
            | some e' =>
              exact nestedOwnedEnterBufSpansV2_allocations_eq hEq hr inHeap
                isMut e' p len len
          | _ => rfl
        | none =>
          cases hpt : pt <;>
          ( unfold nestedOwnedWalkSpansV2
            rw [← hpt]
            cases recResolveV2 self pt with
            | none => rfl
            | some pt' =>
              dsimp only
              rw [nestedOwnedEnterBufSpansV2_allocations_eq hEq hr])
      | _ => cases pt <;> rfl
    | _, isMut, _, .ref reqMut pt, v => by
      unfold nestedOwnedWalkSpansV2
      exact nestedOwnedRefSpansV2_allocations_eq hEq hr isMut reqMut pt v
    | inHeap, isMut, self, .adtEnum _ ts, v => by
      cases v with
      | adtVal i p =>
        unfold nestedOwnedWalkSpansV2
        exact nestedOwnedWalkSpansNthV2_allocations_eq hEq hr inHeap isMut
          self p i ts
      | _ => rfl
    | _, _, _, .bool, _ | _, _, _, .int _ _, _ | _, _, _, .unit, _
    | _, _, _, .never, _ | _, _, _, .char, _ | _, _, _, .ordering, _
    | _, _, _, .enum _, _ | _, _, _, .rawPtr _ _, _ | _, _, _, .slice _, _
    | _, _, _, .rangeTo _, _ | _, _, _, .rangeFrom _, _ | _, _, _, .range _, _
    | _, _, _, .unsupported, _ | _, _, _, .recSelf _, _
    | _, _, _, .dynTrait _, _ | _, _, _, .dynMetadata _, _
    | _, _, _, .str, _ => rfl

  private theorem nestedOwnedWalkSpansListV2_allocations_eq
      {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
      {r1 r2 : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat)}
      (hr : ∀ b t v, r1 b t v = r2 b t v) :
      ∀ (inHeap isMut : Bool) (self : Option (Nat × MirTy)) (ts : List MirTy)
        (vs : List Val),
        nestedOwnedWalkSpansListV2 m1 r1 inHeap isMut self ts vs =
          nestedOwnedWalkSpansListV2 m2 r2 inHeap isMut self ts vs
    | _, _, _, [], [] => rfl
    | _, _, _, [], _ :: _ | _, _, _, _ :: _, [] => rfl
    | inHeap, isMut, self, t :: ts, v :: vs => by
      unfold nestedOwnedWalkSpansListV2
      rw [nestedOwnedWalkSpansV2_allocations_eq hEq hr inHeap isMut self t v,
        nestedOwnedWalkSpansListV2_allocations_eq hEq hr inHeap isMut self ts vs]

  private theorem nestedOwnedWalkSpansNthV2_allocations_eq
      {m1 m2 : MemoryState} (hEq : m1.allocations = m2.allocations)
      {r1 r2 : Bool → MirTy → Val → List (Bool × AllocId × Nat × Nat)}
      (hr : ∀ b t v, r1 b t v = r2 b t v) :
      ∀ (inHeap isMut : Bool) (self : Option (Nat × MirTy)) (p : Val)
        (i : Nat) (ts : List MirTy),
        nestedOwnedWalkSpansNthV2 m1 r1 inHeap isMut self p i ts =
          nestedOwnedWalkSpansNthV2 m2 r2 inHeap isMut self p i ts
    | _, _, _, _, _, [] => rfl
    | inHeap, isMut, self, p, 0, t :: _ => by
      unfold nestedOwnedWalkSpansNthV2
      exact nestedOwnedWalkSpansV2_allocations_eq hEq hr inHeap isMut self t p
    | inHeap, isMut, self, p, i + 1, _ :: ts => by
      unfold nestedOwnedWalkSpansNthV2
      exact nestedOwnedWalkSpansNthV2_allocations_eq hEq hr inHeap isMut self
        p i ts
end

private theorem nestedOwnedSpansAtV2_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) :
    ∀ (fuel : Nat) (inHeap isMut : Bool) (ty : MirTy) (v : Val),
      nestedOwnedSpansAtV2 m1 fuel inHeap isMut ty v =
        nestedOwnedSpansAtV2 m2 fuel inHeap isMut ty v
  | 0, _, _, _, _ => rfl
  | fuel + 1, inHeap, isMut, ty, v => by
    unfold nestedOwnedSpansAtV2
    exact nestedOwnedWalkSpansV2_allocations_eq hEq
      (nestedOwnedSpansAtV2_allocations_eq hEq fuel true) inHeap isMut none ty v

theorem nestedOwnedAccessSpans_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (ty : MirTy) (v : Val) :
    nestedOwnedAccessSpans m1 ty v = nestedOwnedAccessSpans m2 ty v := by
  unfold nestedOwnedAccessSpans
  rw [hEq, nestedOwnedSpansAtV2_allocations_eq hEq]

theorem nestedOwnedAccessSpansList_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) :
    ∀ (tys : List MirTy) (vs : List Val),
      nestedOwnedAccessSpansList m1 tys vs =
        nestedOwnedAccessSpansList m2 tys vs
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => rfl
  | t :: ts, v :: vs => by
    unfold nestedOwnedAccessSpansList
    rw [nestedOwnedAccessSpans_allocations_eq hEq t v,
      nestedOwnedAccessSpansList_allocations_eq hEq ts vs]

/-- `valueAccessSpans` depends only on `m.allocations`. -/
theorem valueAccessSpans_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (ty : MirTy) (v : Val) :
    valueAccessSpans m1 ty v = valueAccessSpans m2 ty v := by
  unfold valueAccessSpans
  rw [nestedOwnedAccessSpans_allocations_eq hEq]

/-- `valueAccessSpansList` depends only on `m.allocations`. -/
theorem valueAccessSpansList_allocations_eq {m1 m2 : MemoryState}
    (hEq : m1.allocations = m2.allocations) (tys : List MirTy)
    (vs : List Val) :
    valueAccessSpansList m1 tys vs = valueAccessSpansList m2 tys vs := by
  unfold valueAccessSpansList
  rw [nestedOwnedAccessSpansList_allocations_eq hEq]

/-- Reduce `initStateV2 p q` directly to `.ok` from its component checks. -/
theorem initStateV2_ok_of {p : Program} {q : Query} {body : Body}
    (hPW : Nat.beq p.pointerWidthBits 64 = true)
    (hPV : Nat.beq p.mirProfileVersion 2 = true)
    (hCM : validCallerMemory q.callerMem = true)
    (hEntry : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hNonEmpty : body.basicBlocks.isEmpty = false)
    (hArgLt : Nat.blt body.argumentCount body.locals.length = true)
    (hSto : storageAnnotationsInBounds body = true)
    (hDiscr : discriminantTypesValidV2 body = true)
    (hCast : castTypesValid body = true)
    (hAct : assertConditionTypesValid body = true)
    (hLocs : body.locals.all isSupportedV2LocalTy = true)
    (hArgs : checkArgsMatchV2 q.args
      ((body.locals.drop 1).take body.argumentCount) = true)
    (hRefs : refsValidInMemList (entryMemoryWithCaller q.callerMem)
      ((body.locals.drop 1).take body.argumentCount) q.args = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller q.callerMem)
      ((body.locals.drop 1).take body.argumentCount) q.args) = true)
    (hNotExt : body.isExternal = false := by rfl)
    (hNoDyn : tyListHasDynV2 ((body.locals.drop 1).take body.argumentCount) = false := by rfl)
    (hVt : ((p.vtables.isEmpty && body.vtables.isEmpty) ||
      vtableDescListBeq body.vtables p.vtables) = true := by rfl) :
    initStateV2 p q = .ok ⟨[⟨p.entryDefId, 0, 0,
      initLocalsLoop body q.args 0 body.locals, none, none, none⟩],
      q.callerMem,
      entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args⟩ := by
  have hAllocEq := entryMemoryForArgsV2_allocations_eq q.callerMem
    ((body.locals.drop 1).take body.argumentCount) q.args
  have hRefsForArgs :
      refsValidInMemList
        (entryMemoryForArgsV2 q.callerMem
          ((body.locals.drop 1).take body.argumentCount) q.args)
        ((body.locals.drop 1).take body.argumentCount) q.args = true := by
    rw [refsValidInMemList_allocations_eq hAllocEq]
    exact hRefs
  have hSpansForArgs :
      valueAccessSpansList
        (entryMemoryForArgsV2 q.callerMem
          ((body.locals.drop 1).take body.argumentCount) q.args)
        ((body.locals.drop 1).take body.argumentCount) q.args =
      valueAccessSpansList (entryMemoryWithCaller q.callerMem)
        ((body.locals.drop 1).take body.argumentCount) q.args :=
    valueAccessSpansList_allocations_eq hAllocEq _ _
  unfold initStateV2
  rw [ite_bool_false (by rw [hPW, hPV]; rfl)]
  rw [ite_bool_false (by rw [hCM]; rfl)]
  rw [hEntry]
  dsimp only
  rw [ite_bool_false (by rw [hNotExt, hNonEmpty]; rfl)]
  rw [ite_bool_false (by rw [hArgLt]; rfl)]
  rw [ite_bool_false (by rw [hSto]; rfl)]
  rw [ite_bool_false (by rw [hDiscr]; rfl)]
  rw [ite_bool_false (by rw [hCast]; rfl)]
  rw [ite_bool_false (by rw [hAct]; rfl)]
  rw [ite_bool_false (by rw [hLocs]; rfl)]
  rw [ite_bool_false (by rw [hVt]; rfl)]
  rw [ite_bool_false (by rw [hArgs]; rfl)]
  rw [hNoDyn, ite_bool_true (rfl : (!false) = true),
    ite_bool_true (rfl : (!false) = true)]
  rw [ite_bool_false (by rw [hRefsForArgs, hSpansForArgs, hDisj]; rfl)]

/-- Program-parameterized entry initialization from `BodyStaticAdmittedV2` and
`ValidEntryArgsV2` alone (shielding proofs from individual `Program` header
checks and future `Program` configuration fields). -/
theorem initStateV2_ok_of_admitted {p : Program} {q : Query} {body : Body}
    (hEntry : Trusted.MirSemantics.getElem? p.bodies p.entryDefId = some body)
    (hAdm : BodyStaticAdmittedV2 p body = true)
    (hValid : ValidEntryArgsV2 body q)
    (hNoDyn : tyListHasDynV2 ((body.locals.drop 1).take body.argumentCount) = false := by rfl) :
    initStateV2 p q = .ok ⟨[⟨p.entryDefId, 0, 0,
      initLocalsLoop body q.args 0 body.locals, none, none, none⟩],
      q.callerMem,
      entryMemoryForArgsV2 q.callerMem
        ((body.locals.drop 1).take body.argumentCount) q.args⟩ := by
  unfold BodyStaticAdmittedV2 at hAdm
  let ⟨hCM, hArgs, hRefs, hDisj, _⟩ := hValid
  rw [hNoDyn] at hRefs hDisj
  change refsValidInMemList (entryMemoryWithCaller q.callerMem)
      ((body.locals.drop 1).take body.argumentCount) q.args = true at hRefs
  change spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller q.callerMem)
      ((body.locals.drop 1).take body.argumentCount) q.args) = true at hDisj
  -- `&&` is left-associative in `BodyStaticAdmittedV2`.
  have hRecVt := bool_and_right hAdm
  unfold programRecTysAndVTablesAdmittedV2 at hRecVt
  have hProgVt := bool_and_right hRecVt
  unfold programVTablesAdmittedV2 at hProgVt
  have hVt := bool_and_left (bool_and_left (bool_and_left hProgVt))
  have r11 := bool_and_left hAdm
  have hLocs := bool_and_right r11
  have r10 := bool_and_left r11
  have r9 := bool_and_left r10
  have r8 := bool_and_left (bool_and_left r9)
  have hAct := bool_and_right r8
  have r7 := bool_and_left r8
  have hCast := bool_and_right r7
  have r6 := bool_and_left r7
  have hDiscr := bool_and_right r6
  have r5 := bool_and_left r6
  have hSto := bool_and_right r5
  have r4 := bool_and_left r5
  have hArgLt := bool_and_right r4
  have r3 := bool_and_left r4
  have hNotExtOrEmpty := eq_false_of_not_eq_true (bool_and_right r3)
  have hNotExt : body.isExternal = false := by
    cases h : body.isExternal
    · rfl
    · rw [h] at hNotExtOrEmpty; cases hNotExtOrEmpty
  have hEmpty : body.basicBlocks.isEmpty = false := by
    rw [hNotExt] at hNotExtOrEmpty
    exact hNotExtOrEmpty
  have r2 := bool_and_left r3
  have r1 := bool_and_left r2
  have hPV := bool_and_right r1
  have hPW := bool_and_left r1
  exact initStateV2_ok_of hPW hPV hCM hEntry hEmpty hArgLt hSto
    hDiscr hCast hAct hLocs hArgs hRefs hDisj hNotExt hNoDyn hVt

/-- Entry initialization equation specialized to `ctx.entryProg`. -/
theorem BodyCtx.initStateV2_ok_of (ctx : BodyCtx) (h_body : ctx.HasBody)
    {q : Query}
    (hAdm : BodyStaticAdmittedV2 ctx.program ctx.body = true)
    (hValid : ValidEntryArgsV2 ctx.body q)
    (hNoDyn : tyListHasDynV2 ((ctx.body.locals.drop 1).take ctx.body.argumentCount) = false := by rfl) :
    initStateV2 ctx.entryProg q = .ok ⟨[⟨ctx.defId, 0, 0,
      initLocalsLoop ctx.body q.args 0 ctx.body.locals, none, none, none⟩],
      q.callerMem,
      entryMemoryForArgsV2 q.callerMem
        ((ctx.body.locals.drop 1).take ctx.body.argumentCount) q.args⟩ :=
  Anneal.MirWp.initStateV2_ok_of_admitted
    (p := ctx.entryProg) h_body hAdm hValid hNoDyn

/-- Convert an exact-outcome Profile v2 execution into the slice-identity
`WellFormedV2`, `BehaviorV2`, and `SatisfiesPostV2` postcondition. -/
theorem stable_slice_of_exec {p : Program} {defId : DefId} {q : Query}
    {fuel : Nat} {ptr : PtrVal} {len : UInt64}
    (hArgs : q.args = [.slicePtr ptr len])
    (hExec : execProgV2 (entryProgForBody p defId) fuel q
      (fun o => o = .returned ⟨.slicePtr ptr len, q.callerMem⟩)) :
    WellFormedV2 (entryProgForBody p defId) q ∧
    match q.args with
    | [.slicePtr ptr len] =>
      let out := TerminalOut.returned ⟨.slicePtr ptr len, q.callerMem⟩
      BehaviorV2 (entryProgForBody p defId) q out ∧
      SatisfiesPostV2 (entryProgForBody p defId) q (fun o => o = out)
    | _ => False := by
  have hRes := spec_and_behaviorV2_of_exec_eq hExec
  rw [hArgs]
  exact ⟨hRes.1, hRes.2.1, hRes.2.2.2 _ rfl⟩

/-! ## Section 6: Profile v2 Place, Rvalue, CoreCallOp, and Terminators -/

/-- Copy an unprojected immediate local in Profile v2. -/
theorem readPlaceV2_copy_local {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {optVal : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate optVal))
    (hSup : isSupportedV2LocalTy ty = true) :
    readPlaceV2 bodyLocals locals mem false ⟨lid, []⟩ =
      .ok (ty, optVal, locals, mem) := by
  unfold readPlaceV2
  rw [hTy, hSlot]
  dsimp only
  rw [hSup]
  change (if false = true then Except.error FaultKind.unsupported else _) = _
  rw [ite_bool_false rfl]
  rfl

/-- Move an unprojected immediate local in Profile v2. -/
theorem readPlaceV2_move_local {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {optVal : Option Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate optVal))
    (hSup : isSupportedV2LocalTy ty = true)
    (hSet : Trusted.MirSemantics.setElem? locals lid (liveUninitSlot ty) =
      some locals') :
    readPlaceV2 bodyLocals locals mem true ⟨lid, []⟩ =
      .ok (ty, optVal, locals', mem) := by
  unfold readPlaceV2
  rw [hTy, hSlot]
  dsimp only
  rw [hSup]
  change (if false = true then Except.error FaultKind.unsupported else _) = _
  rw [ite_bool_false rfl]
  change (if true = true then match setElem? locals lid (liveUninitSlot ty) with
    | some locals1 => Except.ok (ty, optVal, locals1, mem)
    | none => Except.error FaultKind.unsupported else _) = _
  rw [hSet]
  rfl

/-- Evaluate `Rvalue.use (.copy ⟨lid, []⟩)` on an immediate local. -/
theorem evalRvalueV2_use_copy_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {dstTy : MirTy}
    {lid : LocalId} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some dstTy)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy dstTy = true) :
    evalRvalueV2 bodyLocals locals mem dstTy (.use (.copy ⟨lid, []⟩)) =
      .ok (v, locals, mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [readPlaceV2_copy_local hTy hSlot hSup]
  dsimp only
  rw [mirTy_beq_refl dstTy]
  rfl

/-- Evaluate `Rvalue.useRetag (.copy ⟨lid, []⟩)` on a reference-valid local. -/
theorem evalRvalueV2_useRetag_copy_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {ty : MirTy}
    {lid : LocalId} {v : Val}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some ty)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hSup : isSupportedV2LocalTy ty = true)
    (hRV : refsValidInMem mem ty v = true)
    (hNoDyn : tyHasDynV2 ty = false := by rfl) :
    evalRvalueV2 bodyLocals locals mem ty (.useRetag (.copy ⟨lid, []⟩)) =
      .ok (v, locals, mem) := by
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [readPlaceV2_copy_local hTy hSlot hSup]
  dsimp only
  rw [ite_bool_false (by rw [mirTy_beq_refl ty]; rfl)]
  rw [hNoDyn, ite_bool_true (rfl : (!false) = true)]
  rw [ite_bool_false (by rw [hRV]; rfl)]

/-- Resolve an unprojected local destination `⟨lid, []⟩` in Profile v2. -/
theorem resolvePlaceDestV2_local_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {dstTy : MirTy} :
    resolvePlaceDestV2 bodyLocals locals mem ⟨lid, []⟩ dstTy =
      .ok (.local lid) := rfl

/-- Write a validated value into a resolved local destination `.local lid` in
Profile v2. -/
theorem writePlaceDestV2_immediate_ok {locals locals' : List LocalSlot}
    {mem : MemoryState} {lid : LocalId} {ty : MirTy} {val : Val}
    {oldOpt : Option Val}
    (hCheck : checkValV2 val ty = true)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate (some val)) =
      some locals') :
    writePlaceDestV2 locals mem (.local lid) ty val = .ok (locals', mem) := by
  unfold writePlaceDestV2
  rw [ite_bool_false (by rw [hCheck]; rfl)]
  dsimp only
  rw [hSlot]
  dsimp only
  rw [hSet]

/-- Write a validated value into a resolved dereference destination
`.deref pt lay pv` backed by a live mutable allocation in Profile v2. -/
theorem writePlaceDestV2_deref_ok {locals : List LocalSlot}
    {mem mem' : MemoryState} {pt : MirTy} {pv : PtrVal} {aid : AllocId}
    {a : Allocation} {lay : LayoutData} {val : Val}
    (hCheck : checkValV2 val pt = true)
    (hAid : pv.allocId = some aid)
    (hFind : findAllocation aid mem.allocations = some a)
    (hLive : a.live = true)
    (hMut : a.mutability = .mut)
    (hStore : storeIndirectV2 mem pt ⟨aid, pv.offsetBytes.toNat⟩ val =
      .ok mem') :
    writePlaceDestV2 locals mem (.deref pt lay pv) pt val =
      .ok (locals, mem') := by
  unfold writePlaceDestV2
  rw [ite_bool_false (by rw [hCheck]; rfl)]
  dsimp only
  rw [hAid]
  dsimp only
  rw [hFind]
  dsimp only
  rw [ite_bool_false (by
    rw [hLive, Mutability.beq_iff.mpr hMut]
    cases Nat.blt 0 lay.size <;> rfl)]
  rw [hStore]

/-- Write a validated value into an immediate local in Profile v2. -/
theorem writePlaceV2_immediate_ok {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {ty : MirTy} {val : Val} {oldOpt : Option Val}
    (hCheck : checkValV2 val ty = true)
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate oldOpt))
    (hSet : Trusted.MirSemantics.setElem? locals lid (.immediate (some val)) =
      some locals') :
    writePlaceV2 bodyLocals locals mem ⟨lid, []⟩ ty val =
      .ok (locals', mem) := by
  unfold writePlaceV2
  rw [resolvePlaceDestV2_local_ok]
  exact writePlaceDestV2_immediate_ok hCheck hSlot hSet

/-- Writing a value to an unprojected local in `writePlaceV2` witnesses that
the destination local slot exists and is live (`.dead` would fault). -/
theorem writePlaceV2_local_live {bodyLocals : List MirTy}
    {locals locals' : List LocalSlot} {mem mem' : MemoryState}
    {dst : Place} {ty : MirTy} {val : Val}
    (hEmp : dst.projection.isEmpty = true)
    (hWr : writePlaceV2 bodyLocals locals mem dst ty val = .ok (locals', mem')) :
    ∃ slot, Trusted.MirSemantics.getElem? locals dst.localId = some slot ∧
      slot ≠ .dead := by
  cases hP : dst.projection with
  | cons _ _ => rw [hP] at hEmp; cases hEmp
  | nil =>
    have hRes : resolvePlaceDestV2 bodyLocals locals mem dst ty =
        .ok (.local dst.localId) := by
      unfold resolvePlaceDestV2
      rw [hP]
    unfold writePlaceV2 at hWr
    rw [hRes] at hWr
    dsimp only at hWr
    unfold writePlaceDestV2 at hWr
    cases hChk : checkValV2 val ty with
    | false => rw [ite_bool_true (by rw [hChk]; rfl)] at hWr; cases hWr
    | true =>
      rw [ite_bool_false (by rw [hChk]; rfl)] at hWr
      dsimp only at hWr
      cases hSlot : Trusted.MirSemantics.getElem? locals dst.localId with
      | none => rw [hSlot] at hWr; cases hWr
      | some slot =>
        cases slot with
        | dead => rw [hSlot] at hWr; cases hWr
        | immediate _ | indirect _ | partialTuple _ | movedEnumDiscr _ =>
          exact ⟨_, rfl, by intro h; cases h⟩

/-- Evaluate `CoreCallOp.sliceGetUncheckedRangeTo` on a `[u8]` slice. -/
theorem execCoreCallOp_sliceGetUncheckedRangeTo_ok {m : MemoryState}
    {inMut outMut : Mutability} {p pOut : PtrVal} {len lenOut endOff : UInt64}
    (hMut : (Mutability.beq inMut .shared &&
      Mutability.beq outMut .mut) = false)
    (hRef : refValidInMem m inMut (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ())
    (hGet : sliceGetUncheckedCheck m p len.toNat 0 endOff.toNat =
      .ok (.slicePtr pOut lenOut)) :
    execCoreCallOp m .sliceGetUncheckedRangeTo
      [(.ref inMut (.slice (.int .i8 false)), .slicePtr p len),
       (.rangeTo (.int .isize false), .rangeTo endOff)]
      (.ref outMut (.slice (.int .i8 false))) =
      .ok (.slicePtr pOut lenOut) := by
  unfold execCoreCallOp
  dsimp only
  have hW : (!IntWidth.beq .i8 .i8 || !(false == false)) = false := rfl
  rw [ite_bool_false hW]
  rw [ite_bool_false hMut]
  rw [hRef]
  exact hGet

/-- Specialize `execCoreCallOp_sliceGetUncheckedRangeTo_ok` to `&[u8]`. -/
theorem execCoreCallOp_sliceGetUncheckedRangeTo_shared_ok {m : MemoryState}
    {p pOut : PtrVal} {len lenOut endOff : UInt64}
    (hRef : refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ())
    (hGet : sliceGetUncheckedCheck m p len.toNat 0 endOff.toNat =
      .ok (.slicePtr pOut lenOut)) :
    execCoreCallOp m .sliceGetUncheckedRangeTo
      [(.ref .shared (.slice (.int .i8 false)), .slicePtr p len),
       (.rangeTo (.int .isize false), .rangeTo endOff)]
      (.ref .shared (.slice (.int .i8 false))) = .ok (.slicePtr pOut lenOut) :=
  execCoreCallOp_sliceGetUncheckedRangeTo_ok rfl hRef hGet

/-- Evaluate `CoreCallOp.sliceGetUncheckedRangeFrom` on a `[u8]` slice. -/
theorem execCoreCallOp_sliceGetUncheckedRangeFrom_ok {m : MemoryState}
    {inMut outMut : Mutability} {p pOut : PtrVal} {len lenOut startOff : UInt64}
    (hMut : (Mutability.beq inMut .shared &&
      Mutability.beq outMut .mut) = false)
    (hRef : refValidInMem m inMut (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ())
    (hGet : sliceGetUncheckedCheck m p len.toNat startOff.toNat len.toNat =
      .ok (.slicePtr pOut lenOut)) :
    execCoreCallOp m .sliceGetUncheckedRangeFrom
      [(.ref inMut (.slice (.int .i8 false)), .slicePtr p len),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)]
      (.ref outMut (.slice (.int .i8 false))) =
      .ok (.slicePtr pOut lenOut) := by
  unfold execCoreCallOp
  dsimp only
  have hW : (!IntWidth.beq .i8 .i8 || !(false == false)) = false := rfl
  rw [ite_bool_false hW]
  rw [ite_bool_false hMut]
  rw [hRef]
  exact hGet

/-- Specialize `execCoreCallOp_sliceGetUncheckedRangeFrom_ok` to `&[u8]`. -/
theorem execCoreCallOp_sliceGetUncheckedRangeFrom_shared_ok {m : MemoryState}
    {p pOut : PtrVal} {len lenOut startOff : UInt64}
    (hRef : refValidInMem m .shared (.slice (.int .i8 false))
      (.slicePtr p len) = .ok ())
    (hGet : sliceGetUncheckedCheck m p len.toNat startOff.toNat len.toNat =
      .ok (.slicePtr pOut lenOut)) :
    execCoreCallOp m .sliceGetUncheckedRangeFrom
      [(.ref .shared (.slice (.int .i8 false)), .slicePtr p len),
       (.rangeFrom (.int .isize false), .rangeFrom startOff)]
      (.ref .shared (.slice (.int .i8 false))) = .ok (.slicePtr pOut lenOut) :=
  execCoreCallOp_sliceGetUncheckedRangeFrom_ok rfl hRef hGet

/-- Evaluate `Rvalue.ref` / `&(*local)` reborrow when `refValidInMem` holds. -/
theorem evalRefRvalueV2_deref_ok {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {lid : LocalId}
    {srcMut reqMut : Mutability} {pt : MirTy} {v : Val}
    {vtables : List VTableDesc}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals lid = some (.ref srcMut pt))
    (hSlot : Trusted.MirSemantics.getElem? locals lid =
      some (.immediate (some v)))
    (hMut : (Mutability.beq srcMut .shared &&
      Mutability.beq reqMut .mut) = false)
    (hRef : refValidInMem mem reqMut pt v = .ok ()) :
    evalRefRvalueV2 bodyLocals locals mem (.ref reqMut pt) reqMut
      ⟨lid, [.deref]⟩ vtables = .ok (v, locals, mem) := by
  have hRefVT : refValidInMemWithVTables vtables mem reqMut pt v = .ok () := by
    cases pt with
    | dynTrait _ =>
      cases v <;> cases hRef
    | _ => exact hRef
  unfold evalRefRvalueV2
  rw [hTy, hSlot]
  dsimp only
  rw [ite_bool_false hMut]
  rw [ite_bool_false (by rw [mirTy_beq_refl (.ref reqMut pt)]; rfl)]
  rw [hRefVT]

/-- If every allocation id in `ids` belongs to `cm`, none is a callee
`.rodata` allocation. -/
theorem anyRodataAllocId_false_of_all_in_caller {cm : CallerMemory}
    {mem : MemoryState} :
    ∀ (ids : List AllocId),
      ids.all (fun aid => (findAllocation aid cm.allocations).isSome) = true →
      anyRodataAllocId cm mem ids = false
  | [], _ => rfl
  | aid :: rest, hAll => by
    change ((findAllocation aid cm.allocations).isSome &&
      rest.all (fun a => (findAllocation a cm.allocations).isSome)) = true
      at hAll
    cases hFind : findAllocation aid cm.allocations with
    | none => rw [hFind] at hAll; cases hAll
    | some _ =>
      rw [hFind] at hAll
      have hRest :
          rest.all (fun a => (findAllocation a cm.allocations).isSome) =
            true := hAll
      unfold anyRodataAllocId isRodataAllocId
      rw [hFind]
      exact anyRodataAllocId_false_of_all_in_caller rest hRest

/-- A payload enum's variant has no raw pointer when the enum has none. -/
theorem tyHasRawPtrV2_of_getElem :
    ∀ {vs : List MirTy} {i : Nat} {t : MirTy},
      tyListHasRawPtrV2 vs = false →
      Trusted.MirSemantics.getElem? vs i = some t → tyHasRawPtrV2 t = false
  | [], _, _, _, h => by cases h
  | v :: vs, 0, _, hNo, h => by
    cases h
    have hNo' : (tyHasRawPtrV2 v || tyListHasRawPtrV2 vs) = false := hNo
    cases hv : tyHasRawPtrV2 v with
    | false => rfl
    | true => rw [hv] at hNo'; cases hNo'
  | v :: vs, _ + 1, _, hNo, h => by
    have hNo' : (tyHasRawPtrV2 v || tyListHasRawPtrV2 vs) = false := hNo
    cases hv : tyHasRawPtrV2 v with
    | true => rw [hv] at hNo'; cases hNo'
    | false =>
      rw [hv] at hNo'
      exact tyHasRawPtrV2_of_getElem hNo' h

mutual
  /-- On types containing no raw pointers, `ptrOrRefAllocIds` agrees with
  `refAllocIds`. -/
  theorem ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr :
      ∀ (ty : MirTy) (v : Val),
        tyHasRawPtrV2 ty = false →
        ptrOrRefAllocIds ty v = refAllocIds ty v
    | .rawPtr _ _, _, hNoRaw => by cases hNoRaw
    | .tuple ts, v, hNoRaw => by
      cases v with
      | tuple vs => exact ptrOrRefAllocIdsList_eq_refAllocIdsList ts vs hNoRaw
      | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
      | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
      | array _ | bytes _
      | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ => rfl
      | optionVal optV => cases optV <;> rfl
    | .array elem _, v, hNoRaw => by
      cases v with
      | array vs =>
        exact ptrOrRefAllocIdsArray_eq_refAllocIdsArray elem vs hNoRaw
      | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
      | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
      | tuple _ | bytes _
      | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ => rfl
      | optionVal optV => cases optV <;> rfl
    | .option inner, v, hNoRaw => by
      cases v with
      | optionVal optV =>
        cases optV with
        | none => rfl
        | some iv =>
          exact ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr inner iv hNoRaw
      | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
      | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
      | tuple _ | array _ | bytes _
      | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ => rfl
    | .struct_ _ ts, v, hNoRaw => by
      cases v with
      | tuple vs => exact ptrOrRefAllocIdsList_eq_refAllocIdsList ts vs hNoRaw
      | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
      | slicePtr _ _ | dynPtr _ _ | dynMeta _ | rangeTo _ | rangeFrom _
      | array _ | bytes _
      | range _ _ | vec _ _ _ | boxPtr _ _ | adtVal _ _ => rfl
      | optionVal optV => cases optV <;> rfl
    | .ref _ pt, v, _ => by cases pt <;> cases v <;> rfl
    | .int _ _, v, _ | .bool, v, _ | .char, v, _ | .ordering, v, _
    | .unit, v, _ | .slice _, v, _ | .str, v, _ | .enum _, v, _ | .rangeTo _, v, _
    | .rangeFrom _, v, _ | .unsupported, v, _ | .never, v, _
    | .range _, v, _ | .vec _, v, _ | .box _, v, _ | .recAdt _ _, v, _
    | .recSelf _, v, _ | .dynTrait _, v, _ | .dynMetadata _, v, _ => by
      cases v <;> rfl
    | .adtEnum _ vs, v, hNoRaw => by
      cases v with
      | adtVal i p =>
        dsimp only [ptrOrRefAllocIds, refAllocIds]
        cases hG : Trusted.MirSemantics.getElem? vs i with
        | none => rfl
        | some t =>
          exact ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr t p
            (tyHasRawPtrV2_of_getElem hNoRaw hG)
      | _ => rfl

  theorem ptrOrRefAllocIdsList_eq_refAllocIdsList :
      ∀ (ts : List MirTy) (vs : List Val),
        tyListHasRawPtrV2 ts = false →
        ptrOrRefAllocIdsList ts vs = refAllocIdsList ts vs
    | [], [], _ => rfl
    | [], _ :: _, _ => rfl
    | _ :: _, [], _ => rfl
    | t :: ts, v :: vs, hNoRaw => by
      change (tyHasRawPtrV2 t || tyListHasRawPtrV2 ts) = false at hNoRaw
      cases ht : tyHasRawPtrV2 t with
      | true => rw [ht] at hNoRaw; cases hNoRaw
      | false =>
        rw [ht] at hNoRaw
        unfold ptrOrRefAllocIdsList refAllocIdsList
        rw [ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr t v ht,
          ptrOrRefAllocIdsList_eq_refAllocIdsList ts vs hNoRaw]

  theorem ptrOrRefAllocIdsArray_eq_refAllocIdsArray (elem : MirTy) :
      ∀ (vs : List Val),
        tyHasRawPtrV2 elem = false →
        ptrOrRefAllocIdsArray elem vs = refAllocIdsArray elem vs
    | [], _ => rfl
    | v :: vs, hNoRaw => by
      unfold ptrOrRefAllocIdsArray refAllocIdsArray
      rw [ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr elem v hNoRaw,
        ptrOrRefAllocIdsArray_eq_refAllocIdsArray elem vs hNoRaw]
end

/-- A raw-pointer-free return value whose references stay in `cm` cannot carry
an escaping callee `.rodata` pointer. -/
theorem hasEscapingRodataPtr_false_of_refsStay {cm : CallerMemory}
    {mem : MemoryState} {ty : MirTy} {v : Val}
    (hStay : refsStayInCallerMem cm ty v = true)
    (hNoRaw : tyHasRawPtrV2 ty = false) :
    hasEscapingRodataPtr cm mem ty v = false := by
  unfold hasEscapingRodataPtr
  rw [ptrOrRefAllocIds_eq_refAllocIds_of_noRawPtr ty v hNoRaw]
  exact anyRodataAllocId_false_of_all_in_caller _ hStay

/-- When `mem.allocations = cm.allocations`, no allocation id can identify a
callee `.rodata` allocation. -/
theorem isRodataAllocId_false_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hEq : mem.allocations = cm.allocations)
    (aid : AllocId) :
    isRodataAllocId cm mem aid = false := by
  unfold isRodataAllocId
  rw [hEq]
  cases findAllocation aid cm.allocations <;> rfl

/-- When `mem.allocations = cm.allocations`, no list of allocation ids contains
a callee `.rodata` pointer. -/
theorem anyRodataAllocId_false_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hEq : mem.allocations = cm.allocations) :
    ∀ ids : List AllocId, anyRodataAllocId cm mem ids = false
  | [] => rfl
  | aid :: rest => by
    unfold anyRodataAllocId
    rw [isRodataAllocId_false_of_allocations_eq hEq aid,
      anyRodataAllocId_false_of_allocations_eq hEq rest]
    rfl

/-- When `mem.allocations = cm.allocations`, no return value (including raw
pointers) can carry an escaping callee `.rodata` pointer. -/
theorem hasEscapingRodataPtr_false_of_allocations_eq {cm : CallerMemory}
    {mem : MemoryState} (hEq : mem.allocations = cm.allocations)
    (ty : MirTy) (v : Val) :
    hasEscapingRodataPtr cm mem ty v = false :=
  anyRodataAllocId_false_of_allocations_eq hEq _

/-- Evaluate `TerminatorKind.return_` on an initialized immediate `_0` given an
explicit non-escaping `.rodata` witness. -/
theorem evalTerminatorV2_return_ok_of_noRodata {body : Body} {bb : BasicBlock}
    {frame : FrameState} {mem : MemoryState} {callerMem : CallerMemory}
    {ps : PanicStrategy} {hLocal : Bool} {oc : Bool}
    {retTy : MirTy} {retVal : Val}
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hNoRodata : hasEscapingRodataPtr callerMem mem retTy retVal = false)
    (hStay : refsStayInCallerMem callerMem retTy retVal = true)
    (hValid : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalTerminatorV2 body bb frame mem callerMem ps hLocal oc =
      .done (.returned
        ⟨retVal, extractReturnMemoryV2 callerMem mem frame.locals⟩) := by
  unfold evalTerminatorV2
  rw [hTerm, hCleanup, ite_bool_false rfl, hRetTy, hRetSlot]
  dsimp only
  rw [hNoRodata, ite_bool_false rfl, hNoDyn,
    ite_bool_true (rfl : (!false) = true),
    ite_bool_true (rfl : (!false) = true),
    ite_bool_false (by rw [hStay, hValid, hDisj]; rfl)]

/-- Evaluate `TerminatorKind.return_` on an initialized immediate `_0` whose
return type contains no raw pointers (`tyHasRawPtrV2 retTy = false`, discharged
by `rfl` for concrete types). -/
theorem evalTerminatorV2_return_ok {body : Body} {bb : BasicBlock}
    {frame : FrameState} {mem : MemoryState} {callerMem : CallerMemory}
    {ps : PanicStrategy} {hLocal : Bool} {oc : Bool}
    {retTy : MirTy} {retVal : Val}
    (hTerm : bb.terminator = .return_)
    (hCleanup : bb.cleanup = false)
    (hRetTy : Trusted.MirSemantics.getElem? body.locals 0 = some retTy)
    (hRetSlot : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some retVal)))
    (hStay : refsStayInCallerMem callerMem retTy retVal = true)
    (hValid : refsValidInMem mem retTy retVal = true)
    (hDisj : spansPairwiseDisjoint (valueAccessSpans mem retTy retVal) = true)
    (hNoRaw : tyHasRawPtrV2 retTy = false := by rfl)
    (hNoDyn : tyHasDynV2 retTy = false := by rfl) :
    evalTerminatorV2 body bb frame mem callerMem ps hLocal oc =
      .done (.returned
        ⟨retVal, extractReturnMemoryV2 callerMem mem frame.locals⟩) :=
  evalTerminatorV2_return_ok_of_noRodata hTerm hCleanup hRetTy hRetSlot
    (hasEscapingRodataPtr_false_of_refsStay hStay hNoRaw) hStay hValid hDisj hNoDyn

end Anneal.MirWp

end
