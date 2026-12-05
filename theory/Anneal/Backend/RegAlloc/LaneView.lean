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
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.InitLemmas

public section

/-!
# Sub-Register `LaneView` and SIMD `WriteMode` Algebra (`Anneal.Backend.RegAlloc.LaneView`)

Foundational 0-TCB register-family, sub-register width, and SIMD lane-framing
definitions for translation validation of register allocation:

1. **Width-Tagged GPR `LaneView` (`w8`/`w16`/`w32`/`w64`):** Models x86-64
   sub-register write semantics (`writeSubReg64` merges low 8/16 bits while
   zero-extending 32-bit writes into `[63:32]`), proves exact read-after-write
   round-trips (`readSubReg64_writeSubReg64_same`) and upper-bit preservation /
   zeroing laws, and provides `killAllocFamily` to invalidate every width
   binding in an overwritten physical register family.
2. **SIMD `(SubRegSlice × WriteMode)` Algebra (`legacySsePreserveUpper` vs.
   `vex128ZeroUpper`):** Unifies byte/word/dword/qword GPR slices with 128-bit
   and 256-bit vector lanes on `Reg256`, distinguishing legacy SSE upper-lane
   preservation (`(.xmm128, .preserveUpper)`) from VEX-128 upper-lane zeroing
   (`(.xmm128, .zeroExtend256)`).
3. **Lane-Aware Framing and Safe Reload/Move Transfer (`writePhysLoc_frame`,
   `stepSimdMove_sound`, `checkWriteSafe_reload_sound`):** Proves that
   `nonInterferingWrite` and `killOverlapping` preserve symbolic refinement
   across co-allocated lanes and live-range splits.
-/

namespace Anneal.Backend.RegAlloc

open Anneal.InitLemmas

/-! ## 1. Total `List` Combinators (`0` `._unsafe_rec`, `0` `Quot.sound`) -/

/-- Total boolean universal quantifier over a list via `List.foldr`. -/
@[expose] noncomputable def listAll {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  List.foldr (fun x acc => p x && acc) true xs

/-- Total boolean existential quantifier over a list via `List.foldr`. -/
@[expose] noncomputable def listAny {α : Type} (p : α → Bool) (xs : List α) : Bool :=
  List.foldr (fun x acc => p x || acc) false xs

/-- Total list filter via `List.foldr`. -/
@[expose] noncomputable def listFilter {α : Type} (p : α → Bool) (xs : List α) : List α :=
  List.foldr (fun x acc => if p x then x :: acc else acc) [] xs

/-- Total list map via `List.foldr`. -/
@[expose] noncomputable def listMap {α β : Type} (f : α → β) (xs : List α) : List β :=
  List.foldr (fun x acc => f x :: acc) [] xs

/-- Total list lookup returning the first matching element via `List.foldr`. -/
@[expose] noncomputable def listFindOpt {α : Type} (p : α → Bool) (xs : List α) : Option α :=
  List.foldr (fun x acc => if p x then some x else acc) none xs

theorem listAll_mem {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, listAll p xs = true → ∀ x, x ∈ xs → p x = true
  | [], _, _, hMem => nomatch hMem
  | a :: as, hAll, x, hMem => by
    have hHead : p a = true := bool_and_left hAll
    have hTail : listAll p as = true := bool_and_right hAll
    cases hMem with
    | head => exact hHead
    | tail _ hIn => exact listAll_mem hTail x hIn

theorem listAny_of_mem {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ xs → p x = true → listAny p xs = true
  | [], _, hMem, _ => nomatch hMem
  | a :: as, _, hMem, hPx => by
    cases hMem with
    | head =>
      change (p a || listAny p as) = true
      rw [hPx]
      rfl
    | tail _ hIn =>
      change (p a || listAny p as) = true
      rw [listAny_of_mem hIn hPx]
      cases p a <;> rfl

theorem exists_mem_of_listAny {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, listAny p xs = true → ∃ x, x ∈ xs ∧ p x = true
  | [], hAny => nomatch hAny
  | a :: as, hAny => by
    change (p a || listAny p as) = true at hAny
    cases hPa : p a with
    | true => exact ⟨a, List.Mem.head as, hPa⟩
    | false =>
      rw [hPa] at hAny
      have ⟨x, hIn, hPx⟩ := exists_mem_of_listAny hAny
      exact ⟨x, List.Mem.tail a hIn, hPx⟩

theorem mem_listFilter {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ listFilter p xs → x ∈ xs ∧ p x = true
  | [], _, hMem => nomatch hMem
  | a :: as, x, hMem => by
    change x ∈ (if p a = true then a :: listFilter p as else listFilter p as) at hMem
    cases hPa : p a with
    | true =>
      rw [hPa] at hMem
      cases hMem with
      | head => exact ⟨List.Mem.head as, hPa⟩
      | tail _ hIn =>
        have ⟨hInAs, hPx⟩ := mem_listFilter hIn
        exact ⟨List.Mem.tail a hInAs, hPx⟩
    | false =>
      rw [hPa] at hMem
      have ⟨hInAs, hPx⟩ := mem_listFilter hMem
      exact ⟨List.Mem.tail a hInAs, hPx⟩

theorem mem_listFilter_of {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, x ∈ xs → p x = true → x ∈ listFilter p xs
  | [], _, hMem, _ => nomatch hMem
  | a :: as, _, hMem, hPx => by
    change _ ∈ (if p a = true then a :: listFilter p as else listFilter p as)
    cases hMem with
    | head =>
      rw [hPx]
      exact List.Mem.head _
    | tail _ hIn =>
      cases hPa : p a with
      | true => exact List.Mem.tail a (mem_listFilter_of hIn hPx)
      | false => exact mem_listFilter_of hIn hPx

theorem mem_listMap {α β : Type} {f : α → β} :
    ∀ {xs : List α} {y : β}, y ∈ listMap f xs → ∃ x, x ∈ xs ∧ f x = y
  | [], _, hMem => nomatch hMem
  | a :: as, y, hMem => by
    cases hMem with
    | head => exact ⟨a, List.Mem.head as, rfl⟩
    | tail _ hIn =>
      have ⟨x, hInAs, hEq⟩ := mem_listMap hIn
      exact ⟨x, List.Mem.tail a hInAs, hEq⟩

theorem mem_listMap_of {α β : Type} {f : α → β} :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ∈ listMap f xs
  | [], _, hMem => nomatch hMem
  | a :: as, _, hMem => by
    cases hMem with
    | head => exact List.Mem.head _
    | tail _ hIn => exact List.Mem.tail (f a) (mem_listMap_of hIn)

theorem mem_append_cases {α : Type} :
    ∀ {xs ys : List α} {x : α}, x ∈ xs ++ ys → x ∈ xs ∨ x ∈ ys
  | [], _, _, hMem => Or.inr hMem
  | a :: as, _, _, hMem => by
    cases hMem with
    | head => exact Or.inl (List.Mem.head as)
    | tail _ hIn =>
      cases mem_append_cases hIn with
      | inl hL => exact Or.inl (List.Mem.tail a hL)
      | inr hR => exact Or.inr hR

theorem mem_append_left {α : Type} :
    ∀ {xs ys : List α} {x : α}, x ∈ xs → x ∈ xs ++ ys
  | [], _, _, hMem => nomatch hMem
  | a :: as, _, _, hMem => by
    cases hMem with
    | head => exact List.Mem.head _
    | tail _ hIn => exact List.Mem.tail a (mem_append_left hIn)

theorem mem_append_right {α : Type} :
    ∀ (xs : List α) {ys : List α} {x : α}, x ∈ ys → x ∈ xs ++ ys
  | [], _, _, hMem => hMem
  | a :: as, _, _, hMem => List.Mem.tail a (mem_append_right as hMem)

theorem listFindOpt_some {α : Type} {p : α → Bool} :
    ∀ {xs : List α} {x : α}, listFindOpt p xs = some x → x ∈ xs ∧ p x = true
  | [], _, h => nomatch h
  | a :: as, x, h => by
    change (if p a = true then some a else listFindOpt p as) = some x at h
    cases hPa : p a with
    | true =>
      rw [hPa] at h
      injection h with hEq
      subst hEq
      exact ⟨List.Mem.head as, hPa⟩
    | false =>
      rw [hPa] at h
      have ⟨hIn, hPx⟩ := listFindOpt_some h
      exact ⟨List.Mem.tail a hIn, hPx⟩

/-! ## 2. Core Register and Allocation Identifiers -/

/-- Virtual register identifier. -/
abbrev VReg := Nat

/-- Abstract function-local stack slot identifier. -/
abbrev LocalSlot := Nat

/-- Basic-block identifier in a function CFG. -/
abbrev BlockId := Nat

/-- Private spill-slot identifier assigned by register allocation. -/
abbrev SpillSlot := Nat

/-- Physical architectural register family identifier (e.g., `0` for the
`rax`/`eax`/`ax`/`al` family). -/
structure PReg where
  idx : Nat

/-- Structural boolean equality on `PReg`. -/
@[expose] def PReg.beq (a b : PReg) : Bool :=
  Nat.beq a.idx b.idx

theorem preg_beq_refl (r : PReg) : PReg.beq r r = true :=
  nat_beq_refl r.idx

theorem preg_eq_of_beq {a b : PReg} (h : PReg.beq a b = true) : a = b := by
  cases a with
  | mk i =>
    cases b with
    | mk j =>
      have hEq : i = j := nat_eq_of_beq h
      subst hEq
      rfl

theorem preg_beq_iff (a b : PReg) : PReg.beq a b = true ↔ a = b :=
  beq_iff_of_refl_and_eq PReg.beq preg_beq_refl preg_eq_of_beq a b

theorem preg_beq_false_of_ne {a b : PReg} (hNe : a ≠ b) : PReg.beq a b = false := by
  cases h : PReg.beq a b with
  | false => rfl
  | true => exact False.elim (hNe (preg_eq_of_beq h))

theorem preg_ne_of_beq_false {a b : PReg} (hF : PReg.beq a b = false) : a ≠ b := by
  intro hEq
  subst hEq
  rw [preg_beq_refl] at hF
  nomatch hF

/-- Physical allocation assigned to a virtual register: a physical register
family or a private spill slot. -/
inductive Allocation where
  | preg (r : PReg)
  | spill (s : SpillSlot)

/-- Structural boolean equality on `Allocation` (explicit 4-arm match, `0`
`_sparseCasesOn`). -/
@[expose] def Allocation.beq : Allocation → Allocation → Bool
  | .preg r1, .preg r2 => PReg.beq r1 r2
  | .preg _, .spill _ => false
  | .spill _, .preg _ => false
  | .spill s1, .spill s2 => Nat.beq s1 s2

theorem alloc_beq_refl (a : Allocation) : Allocation.beq a a = true := by
  cases a with
  | preg r => exact preg_beq_refl r
  | spill s => exact nat_beq_refl s

theorem alloc_eq_of_beq {a b : Allocation} (h : Allocation.beq a b = true) : a = b := by
  cases a with
  | preg r1 =>
    cases b with
    | preg r2 =>
      rw [preg_eq_of_beq h]
    | spill _ => nomatch h
  | spill s1 =>
    cases b with
    | preg _ => nomatch h
    | spill s2 =>
      rw [nat_eq_of_beq h]

theorem alloc_beq_iff (a b : Allocation) : Allocation.beq a b = true ↔ a = b :=
  beq_iff_of_refl_and_eq Allocation.beq alloc_beq_refl alloc_eq_of_beq a b

theorem alloc_beq_false_of_ne {a b : Allocation} (hNe : a ≠ b) :
    Allocation.beq a b = false := by
  cases h : Allocation.beq a b with
  | false => rfl
  | true => exact False.elim (hNe (alloc_eq_of_beq h))

theorem alloc_ne_of_beq_false {a b : Allocation} (hF : Allocation.beq a b = false) :
    a ≠ b := by
  intro hEq
  subst hEq
  rw [alloc_beq_refl] at hF
  nomatch hF

/-! ## 3. Width-Tagged GPR `LaneView` (`w8`/`w16`/`w32`/`w64`) -/

/-- Width-tagged GPR sub-register view within a 64-bit architectural register
family (`al`/`ax`/`eax`/`rax`). -/
inductive LaneView where
  | w8
  | w16
  | w32
  | w64

/-- Numeric discriminant of `LaneView` (`0` `_sparseCasesOn`). -/
@[expose] def LaneView.tag : LaneView → Nat
  | .w8 => 0
  | .w16 => 1
  | .w32 => 2
  | .w64 => 3

/-- Structural boolean equality on `LaneView`. -/
@[expose] def LaneView.beq (a b : LaneView) : Bool :=
  Nat.beq a.tag b.tag

theorem laneView_beq_refl (w : LaneView) : LaneView.beq w w = true :=
  nat_beq_refl w.tag

theorem laneView_eq_of_beq {a b : LaneView} (h : LaneView.beq a b = true) : a = b := by
  have hTag : a.tag = b.tag := nat_eq_of_beq h
  cases a with
  | w8 =>
    cases b with
    | w8 => rfl
    | w16 => nomatch hTag
    | w32 => nomatch hTag
    | w64 => nomatch hTag
  | w16 =>
    cases b with
    | w8 => nomatch hTag
    | w16 => rfl
    | w32 => nomatch hTag
    | w64 => nomatch hTag
  | w32 =>
    cases b with
    | w8 => nomatch hTag
    | w16 => nomatch hTag
    | w32 => rfl
    | w64 => nomatch hTag
  | w64 =>
    cases b with
    | w8 => nomatch hTag
    | w16 => nomatch hTag
    | w32 => nomatch hTag
    | w64 => rfl

theorem laneView_beq_iff (a b : LaneView) : LaneView.beq a b = true ↔ a = b :=
  beq_iff_of_refl_and_eq LaneView.beq laneView_beq_refl laneView_eq_of_beq a b

/-- Modulus `2 ^ W` associated with a GPR `LaneView`. -/
@[expose] def LaneView.modulus : LaneView → Nat
  | .w8 => 256
  | .w16 => 65536
  | .w32 => 4294967296
  | .w64 => 18446744073709551616

theorem laneView_modulus_pos (w : LaneView) : 0 < w.modulus := by
  cases w with
  | w8 => decide
  | w16 => decide
  | w32 => decide
  | w64 => decide

/-- Truncates a natural number to the low bits of `w : LaneView`. -/
@[expose] def truncateWidth (w : LaneView) (val : Nat) : Nat :=
  Nat.mod val w.modulus

theorem truncateWidth_lt (w : LaneView) (val : Nat) :
    truncateWidth w val < w.modulus :=
  nat_mod_lt val (laneView_modulus_pos w)

theorem truncateWidth_idem (w : LaneView) (val : Nat) :
    truncateWidth w (truncateWidth w val) = truncateWidth w val :=
  nat_mod_mod val w.modulus

/-- Reads the low `w` bits of a 64-bit architectural GPR value. -/
@[expose] def readSubReg64 (reg64 : Nat) (w : LaneView) : Nat :=
  truncateWidth w reg64

/-- Hardware x86-64 sub-register write semantics on a 64-bit GPR holding
`old64`:
- `.w8` (`al`) and `.w16` (`ax`) merge low bits and preserve upper bits;
- `.w32` (`eax`) zero-extends into `[63:32]`;
- `.w64` (`rax`) overwrites all 64 bits. -/
@[expose] def writeSubReg64 (old64 : Nat) (w : LaneView) (val : Nat) : Nat :=
  match w with
  | .w8 => Nat.div old64 256 * 256 + Nat.mod val 256
  | .w16 => Nat.div old64 65536 * 65536 + Nat.mod val 65536
  | .w32 => Nat.mod val 4294967296
  | .w64 => Nat.mod val 18446744073709551616

private theorem mod_merge_same (old m val : Nat) :
    Nat.mod (Nat.div old m * m + Nat.mod val m) m = Nat.mod val m := by
  rw [Nat.mul_comm (Nat.div old m) m, Nat.add_comm (m * Nat.div old m) (Nat.mod val m)]
  rw [nat_add_mul_mod_self_left, nat_mod_mod]

private theorem div_merge_upper (old m val : Nat) (hm : 0 < m) :
    Nat.div (Nat.div old m * m + Nat.mod val m) m = Nat.div old m := by
  rw [Nat.mul_comm (Nat.div old m) m, Nat.add_comm (m * Nat.div old m) (Nat.mod val m)]
  have hDiv :
      Nat.div (Nat.mod val m + m * Nat.div old m) m =
        Nat.div (Nat.mod val m) m + Nat.div old m :=
    Nat.add_mul_div_left (Nat.mod val m) (Nat.div old m) hm
  rw [hDiv, nat_div_eq_of_lt (nat_mod_lt val hm), Nat.zero_add]

/-- Reading a GPR sub-register at the exact `LaneView` just written recovers
`truncateWidth w val`, whether the hardware merged (`w8`/`w16`) or
zero-extended (`w32`/`w64`). -/
theorem readSubReg64_writeSubReg64_same (old64 : Nat) (w : LaneView) (val : Nat) :
    readSubReg64 (writeSubReg64 old64 w val) w = truncateWidth w val := by
  cases w with
  | w8 => exact mod_merge_same old64 256 val
  | w16 => exact mod_merge_same old64 65536 val
  | w32 => exact nat_mod_mod val 4294967296
  | w64 => exact nat_mod_mod val 18446744073709551616

/-- A 32-bit GPR write (`w32`) zeroes upper bits `[63:32]`. -/
theorem writeSubReg64_w32_zeroes_upper32 (old64 val : Nat) :
    Nat.div (writeSubReg64 old64 .w32 val) 4294967296 = 0 :=
  nat_div_eq_of_lt (nat_mod_lt val (by decide : 0 < 4294967296))

/-- An 8-bit GPR write (`w8`) preserves upper bits `[63:8]`. -/
theorem writeSubReg64_w8_preserves_upper56 (old64 val : Nat) :
    Nat.div (writeSubReg64 old64 .w8 val) 256 = Nat.div old64 256 :=
  div_merge_upper old64 256 val (by decide : 0 < 256)

/-- A 16-bit GPR write (`w16`) preserves upper bits `[63:16]`. -/
theorem writeSubReg64_w16_preserves_upper48 (old64 val : Nat) :
    Nat.div (writeSubReg64 old64 .w16 val) 65536 = Nat.div old64 65536 :=
  div_merge_upper old64 65536 val (by decide : 0 < 65536)

/-- Reads an `Allocation` at width `w` from `(pregs, spills)`. -/
@[expose] def readAllocWidth (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (a : Allocation) (w : LaneView) : Nat :=
  match a with
  | .preg r => readSubReg64 (pregs r) w
  | .spill s => truncateWidth w (spills s)

/-- Functional update of a physical register file using decidable `PReg.beq`. -/
@[expose] def updatePReg (pregs : PReg → Nat) (r : PReg) (val : Nat) : PReg → Nat :=
  fun r' => if PReg.beq r' r then val else pregs r'

/-- Functional update of a spill-slot map using `Nat.beq`. -/
@[expose] def updateSpill (spills : SpillSlot → Nat) (s : SpillSlot) (val : Nat) :
    SpillSlot → Nat :=
  fun s' => if Nat.beq s' s then val else spills s'

theorem updatePReg_eq (pregs : PReg → Nat) (r : PReg) (val : Nat) :
    updatePReg pregs r val r = val := by
  change (if PReg.beq r r = true then val else pregs r) = val
  rw [preg_beq_refl]
  rfl

theorem updatePReg_ne (pregs : PReg → Nat) {r r' : PReg} (hNe : r' ≠ r) (val : Nat) :
    updatePReg pregs r val r' = pregs r' := by
  change (if PReg.beq r' r = true then val else pregs r') = pregs r'
  rw [preg_beq_false_of_ne hNe]
  rfl

theorem updateSpill_eq (spills : SpillSlot → Nat) (s : SpillSlot) (val : Nat) :
    updateSpill spills s val s = val := by
  change (if Nat.beq s s = true then val else spills s) = val
  rw [nat_beq_refl]
  rfl

theorem updateSpill_ne (spills : SpillSlot → Nat) {s s' : SpillSlot}
    (hNe : s' ≠ s) (val : Nat) :
    updateSpill spills s val s' = spills s' := by
  change (if Nat.beq s' s = true then val else spills s') = spills s'
  cases hB : Nat.beq s' s with
  | false => rfl
  | true => exact False.elim (hNe (nat_eq_of_beq hB))

/-- Writes `val` at width `w` to `a : Allocation` in `(pregs, spills)`. -/
@[expose] def writeAllocWidth (pregs : PReg → Nat) (spills : SpillSlot → Nat)
    (a : Allocation) (w : LaneView) (val : Nat) :
    (PReg → Nat) × (SpillSlot → Nat) :=
  match a with
  | .preg r => (updatePReg pregs r (writeSubReg64 (pregs r) w val), spills)
  | .spill s => (pregs, updateSpill spills s (truncateWidth w val))

theorem readAllocWidth_writeAllocWidth_same (pregs : PReg → Nat)
    (spills : SpillSlot → Nat) (a : Allocation) (w : LaneView) (val : Nat) :
    readAllocWidth (writeAllocWidth pregs spills a w val).1
      (writeAllocWidth pregs spills a w val).2 a w =
      truncateWidth w val := by
  cases a with
  | preg r =>
    change readSubReg64 (updatePReg pregs r (writeSubReg64 (pregs r) w val) r) w =
      truncateWidth w val
    rw [updatePReg_eq]
    exact readSubReg64_writeSubReg64_same (pregs r) w val
  | spill s =>
    change truncateWidth w (updateSpill spills s (truncateWidth w val) s) =
      truncateWidth w val
    rw [updateSpill_eq]
    exact truncateWidth_idem w val

theorem readAllocWidth_writeAllocWidth_ne (pregs : PReg → Nat)
    (spills : SpillSlot → Nat) {a b : Allocation} (hNe : a ≠ b)
    (wRead wWrite : LaneView) (val : Nat) :
    readAllocWidth (writeAllocWidth pregs spills b wWrite val).1
      (writeAllocWidth pregs spills b wWrite val).2 a wRead =
      readAllocWidth pregs spills a wRead := by
  cases a with
  | preg r1 =>
    cases b with
    | preg r2 =>
      have hNeR : r1 ≠ r2 := fun hEq => hNe (congrArg Allocation.preg hEq)
      change readSubReg64 (updatePReg pregs r2 (writeSubReg64 (pregs r2) wWrite val) r1) wRead =
        readSubReg64 (pregs r1) wRead
      rw [updatePReg_ne pregs hNeR]
    | spill _ => rfl
  | spill s1 =>
    cases b with
    | preg _ => rfl
    | spill s2 =>
      have hNeS : s1 ≠ s2 := fun hEq => hNe (congrArg Allocation.spill hEq)
      change truncateWidth wRead (updateSpill spills s2 (truncateWidth wWrite val) s1) =
        truncateWidth wRead (spills s1)
      rw [updateSpill_ne spills hNeS]

/-! ## 4. Width-Tagged Symbolic State and `killAllocFamily` -/

/-- A width-tagged symbolic binding asserting that `alloc` holds `vreg` at
exact GPR width `width`. -/
structure SymBinding where
  alloc : Allocation
  width : LaneView
  vreg : VReg

/-- Structural boolean equality on `SymBinding`. -/
@[expose] def SymBinding.beq (a b : SymBinding) : Bool :=
  Allocation.beq a.alloc b.alloc && LaneView.beq a.width b.width && Nat.beq a.vreg b.vreg

theorem symBinding_beq_refl (b : SymBinding) : SymBinding.beq b b = true := by
  change (Allocation.beq b.alloc b.alloc && LaneView.beq b.width b.width &&
    Nat.beq b.vreg b.vreg) = true
  rw [alloc_beq_refl, laneView_beq_refl, nat_beq_refl]
  rfl

theorem symBinding_eq_of_beq {a b : SymBinding} (h : SymBinding.beq a b = true) :
    a = b := by
  cases a with
  | mk a1 w1 v1 =>
    cases b with
    | mk a2 w2 v2 =>
      have hV : v1 = v2 := nat_eq_of_beq (bool_and_right h)
      have hAW := bool_and_left h
      have hA : a1 = a2 := alloc_eq_of_beq (bool_and_left hAW)
      have hW : w1 = w2 := laneView_eq_of_beq (bool_and_right hAW)
      subst hA; subst hW; subst hV
      rfl

theorem symBinding_beq_iff (a b : SymBinding) : SymBinding.beq a b = true ↔ a = b :=
  beq_iff_of_refl_and_eq SymBinding.beq symBinding_beq_refl symBinding_eq_of_beq a b

/-- Symbolic checker state: finite list of active width-tagged bindings. -/
abbrev SymState := List SymBinding

/-- Checks whether `alloc` is guaranteed to hold `vreg` at exact width `w`. -/
@[expose] noncomputable def hasVRegWidth (st : SymState) (a : Allocation) (w : LaneView)
    (v : VReg) : Bool :=
  listAny (fun b => SymBinding.beq b { alloc := a, width := w, vreg := v }) st

/-- Checks whether every binding in `required` is present in `actual`. -/
@[expose] noncomputable def subState (required actual : SymState) : Bool :=
  listAll (fun b => listAny (fun c => SymBinding.beq c b) actual) required

/-- Kills **all** symbolic bindings for `Allocation` `a` across **all** widths
(`w8`, `w16`, `w32`, `w64`). When `a = .preg r`, this invalidates the entire
architectural register family (`al`/`ax`/`eax`/`rax`). -/
@[expose] noncomputable def killAllocFamily (st : SymState) (a : Allocation) : SymState :=
  listFilter (fun b => !(Allocation.beq b.alloc a)) st

/-- Kills all width bindings in every physical register family in `rs`. -/
@[expose] noncomputable def killPRegFamilies (st : SymState) (rs : List PReg) : SymState :=
  List.foldl (fun acc r => killAllocFamily acc (.preg r)) st rs

/-- Semantic compatibility between virtual registers `vregs` and physical
`(pregs, spills)` under width-tagged symbolic state `st`. -/
@[expose] def StateCompat (st : SymState) (vregs : VReg → Nat)
    (pregs : PReg → Nat) (spills : SpillSlot → Nat) : Prop :=
  ∀ b, b ∈ st →
    readAllocWidth pregs spills b.alloc b.width =
      truncateWidth b.width (vregs b.vreg)

theorem hasVRegWidth_mem {st : SymState} {a : Allocation} {w : LaneView} {v : VReg}
    (h : hasVRegWidth st a w v = true) :
    { alloc := a, width := w, vreg := v } ∈ st := by
  have ⟨b, hIn, hEqB⟩ := exists_mem_of_listAny h
  have hEq : b = { alloc := a, width := w, vreg := v } := symBinding_eq_of_beq hEqB
  subst hEq
  exact hIn

theorem hasVRegWidth_sound {st : SymState} {vregs : VReg → Nat}
    {pregs : PReg → Nat} {spills : SpillSlot → Nat}
    (hCompat : StateCompat st vregs pregs spills)
    {a : Allocation} {w : LaneView} {v : VReg}
    (hHas : hasVRegWidth st a w v = true) :
    readAllocWidth pregs spills a w = truncateWidth w (vregs v) :=
  hCompat { alloc := a, width := w, vreg := v } (hasVRegWidth_mem hHas)

theorem subState_compat {req actual : SymState} {vregs : VReg → Nat}
    {pregs : PReg → Nat} {spills : SpillSlot → Nat}
    (hSub : subState req actual = true)
    (hCompat : StateCompat actual vregs pregs spills) :
    StateCompat req vregs pregs spills := by
  intro b hMem
  have hAny := listAll_mem hSub b hMem
  have ⟨c, hInAct, hEqB⟩ := exists_mem_of_listAny hAny
  have hEq : c = b := symBinding_eq_of_beq hEqB
  subst hEq
  exact hCompat c hInAct

theorem killAllocFamily_write_compat {st : SymState} {vregs : VReg → Nat}
    {pregs : PReg → Nat} {spills : SpillSlot → Nat}
    (hCompat : StateCompat st vregs pregs spills)
    (dst : Allocation) (wWrite : LaneView) (val : Nat) :
    StateCompat (killAllocFamily st dst) vregs
      (writeAllocWidth pregs spills dst wWrite val).1
      (writeAllocWidth pregs spills dst wWrite val).2 := by
  intro b hMem
  have ⟨hInSt, hNotB⟩ := mem_listFilter hMem
  have hNe : b.alloc ≠ dst :=
    alloc_ne_of_beq_false (bool_not_true_eq_false hNotB)
  rw [readAllocWidth_writeAllocWidth_ne pregs spills hNe]
  exact hCompat b hInSt

theorem killAllocFamily_preg_compat {st : SymState} {vregs : VReg → Nat}
    {pregs : PReg → Nat} {spills : SpillSlot → Nat}
    (hCompat : StateCompat st vregs pregs spills)
    (r : PReg) (val : Nat) :
    StateCompat (killAllocFamily st (.preg r)) vregs
      (updatePReg pregs r val) spills := by
  intro b hMem
  have ⟨hInSt, hNotB⟩ := mem_listFilter hMem
  have hNeA : b.alloc ≠ .preg r :=
    alloc_ne_of_beq_false (bool_not_true_eq_false hNotB)
  have hOrig := hCompat b hInSt
  cases hA : b.alloc with
  | preg r' =>
    have hNeR : r' ≠ r := fun hEq => hNeA (by rw [hA, hEq])
    rw [hA] at hOrig
    change readSubReg64 (updatePReg pregs r val r') b.width =
      truncateWidth b.width (vregs b.vreg)
    rw [updatePReg_ne pregs hNeR]
    exact hOrig
  | spill s =>
    rw [hA] at hOrig
    exact hOrig

/-- Applies arbitrary caller-saved clobber values `clobberVal r` across `rs`. -/
@[expose] def applyPRegClobbers (pregs : PReg → Nat) (clobberVal : PReg → Nat)
    (rs : List PReg) : PReg → Nat :=
  List.foldl (fun acc r => updatePReg acc r (clobberVal r)) pregs rs

theorem killPRegFamilies_compat (clobberVal : PReg → Nat) :
    ∀ (rs : List PReg) {st : SymState} {vregs : VReg → Nat}
      {pregs : PReg → Nat} {spills : SpillSlot → Nat},
      StateCompat st vregs pregs spills →
      StateCompat (killPRegFamilies st rs) vregs
        (applyPRegClobbers pregs clobberVal rs) spills
  | [], _, _, _, _, hCompat => hCompat
  | r :: rs, _, _, _, _, hCompat =>
    killPRegFamilies_compat clobberVal rs
      (killAllocFamily_preg_compat hCompat r (clobberVal r))

/-! ## 5. SIMD `(SubRegSlice × WriteMode)` and `Reg256` Lane Framing -/

/-- Architectural sub-register slice spanning GPR bytes and 128/256-bit SIMD
lanes (including disjoint upper 128-bit lane `ymmHi128`). -/
inductive SubRegSlice where
  | lo8
  | hi8
  | lo16
  | lo32
  | hi32
  | full64
  | xmm128
  | ymm256
  | ymmHi128

/-- Upper-lane write policy for sub-register and SIMD writes:
- `.preserveUpper`: upper lanes outside the written slice remain intact
  (x86-64 `al`/`ax`, legacy SSE 128-bit);
- `.zeroExtend64`: bits `[63:32]` are zeroed (x86-64 32-bit `movl`);
- `.zeroExtend256`: upper vector lanes `[255:128]` (and any other lanes outside
  the written slice) are zeroed (VEX-128 / VEX-256). -/
inductive WriteMode where
  | preserveUpper
  | zeroExtend64
  | zeroExtend256

/-- Legacy SSE 128-bit write specification: writes `XMM[127:0]` and preserves
`YMM[255:128]`. -/
@[expose] def legacySsePreserveUpper : SubRegSlice × WriteMode :=
  (.xmm128, .preserveUpper)

/-- VEX-128 write specification: writes `XMM[127:0]` and zeroes `YMM[255:128]`.
 -/
@[expose] def vex128ZeroUpper : SubRegSlice × WriteMode :=
  (.xmm128, .zeroExtend256)

/-- VEX-256 full-register write specification. -/
@[expose] def vex256ZeroUpper : SubRegSlice × WriteMode :=
  (.ymm256, .zeroExtend256)

/-- Embeds a GPR `LaneView` into `(SubRegSlice × WriteMode)`. -/
@[expose] def LaneView.toSliceMode : LaneView → SubRegSlice × WriteMode
  | .w8 => (.lo8, .preserveUpper)
  | .w16 => (.lo16, .preserveUpper)
  | .w32 => (.lo32, .zeroExtend64)
  | .w64 => (.full64, .preserveUpper)

/-- Individual non-overlapping architectural lanes of a 256-bit register. -/
inductive LaneId where
  | b0
  | b1
  | b2
  | b3
  | b4
  | b5
  | b6
  | b7
  | xmmHi
  | ymmHi

@[expose] def SubRegSlice.tag : SubRegSlice → Nat
  | .lo8 => 0
  | .hi8 => 1
  | .lo16 => 2
  | .lo32 => 3
  | .hi32 => 4
  | .full64 => 5
  | .xmm128 => 6
  | .ymm256 => 7
  | .ymmHi128 => 8

@[expose] def SubRegSlice.ofTag : Nat → SubRegSlice
  | 0 => .lo8
  | 1 => .hi8
  | 2 => .lo16
  | 3 => .lo32
  | 4 => .hi32
  | 5 => .full64
  | 6 => .xmm128
  | 7 => .ymm256
  | _ => .ymmHi128

private theorem subRegSlice_ofTag_tag (s : SubRegSlice) : SubRegSlice.ofTag s.tag = s := by
  cases s with
  | lo8 => rfl
  | hi8 => rfl
  | lo16 => rfl
  | lo32 => rfl
  | hi32 => rfl
  | full64 => rfl
  | xmm128 => rfl
  | ymm256 => rfl
  | ymmHi128 => rfl

@[expose] def SubRegSlice.beq (a b : SubRegSlice) : Bool :=
  Nat.beq a.tag b.tag

theorem subRegSlice_beq_refl (s : SubRegSlice) : SubRegSlice.beq s s = true :=
  nat_beq_refl s.tag

theorem subRegSlice_eq_of_beq {a b : SubRegSlice} (h : SubRegSlice.beq a b = true) :
    a = b := by
  have hTag : a.tag = b.tag := nat_eq_of_beq h
  have ha := subRegSlice_ofTag_tag a
  have hb := subRegSlice_ofTag_tag b
  rw [← ha, ← hb, hTag]

@[expose] def WriteMode.tag : WriteMode → Nat
  | .preserveUpper => 0
  | .zeroExtend64 => 1
  | .zeroExtend256 => 2

@[expose] def WriteMode.beq (a b : WriteMode) : Bool :=
  Nat.beq a.tag b.tag

@[expose] def LaneId.tag : LaneId → Nat
  | .b0 => 0
  | .b1 => 1
  | .b2 => 2
  | .b3 => 3
  | .b4 => 4
  | .b5 => 5
  | .b6 => 6
  | .b7 => 7
  | .xmmHi => 8
  | .ymmHi => 9

@[expose] def LaneId.beq (a b : LaneId) : Bool :=
  Nat.beq a.tag b.tag

/-- Structured 256-bit architectural register (`b0..b7`, `xmmHi`, `ymmHi`). -/
structure Reg256 where
  b0 : BitVec 8 := BitVec.ofNat 8 0
  b1 : BitVec 8 := BitVec.ofNat 8 0
  b2 : BitVec 8 := BitVec.ofNat 8 0
  b3 : BitVec 8 := BitVec.ofNat 8 0
  b4 : BitVec 8 := BitVec.ofNat 8 0
  b5 : BitVec 8 := BitVec.ofNat 8 0
  b6 : BitVec 8 := BitVec.ofNat 8 0
  b7 : BitVec 8 := BitVec.ofNat 8 0
  xmmHi : BitVec 64 := BitVec.ofNat 64 0
  ymmHi : BitVec 128 := BitVec.ofNat 128 0

/-- Typed lane value extracted from `Reg256`. -/
inductive LaneVal where
  | u8 (v : BitVec 8)
  | u64 (v : BitVec 64)
  | u128 (v : BitVec 128)

/-- Reads a single lane from `Reg256`. -/
@[expose] def readLane (l : LaneId) (r : Reg256) : LaneVal :=
  match l with
  | .b0 => .u8 r.b0
  | .b1 => .u8 r.b1
  | .b2 => .u8 r.b2
  | .b3 => .u8 r.b3
  | .b4 => .u8 r.b4
  | .b5 => .u8 r.b5
  | .b6 => .u8 r.b6
  | .b7 => .u8 r.b7
  | .xmmHi => .u64 r.xmmHi
  | .ymmHi => .u128 r.ymmHi

/-- Ordered list of lanes covered by `SubRegSlice`. -/
@[expose] def sliceLanes : SubRegSlice → List LaneId
  | .lo8 => [.b0]
  | .hi8 => [.b1]
  | .lo16 => [.b0, .b1]
  | .lo32 => [.b0, .b1, .b2, .b3]
  | .hi32 => [.b4, .b5, .b6, .b7]
  | .full64 => [.b0, .b1, .b2, .b3, .b4, .b5, .b6, .b7]
  | .xmm128 => [.b0, .b1, .b2, .b3, .b4, .b5, .b6, .b7, .xmmHi]
  | .ymm256 => [.b0, .b1, .b2, .b3, .b4, .b5, .b6, .b7, .xmmHi, .ymmHi]
  | .ymmHi128 => [.ymmHi]

/-- Whether lane `l` lies inside slice `s`. -/
@[expose] noncomputable def laneInSlice (l : LaneId) (s : SubRegSlice) : Bool :=
  listAny (fun k => LaneId.beq k l) (sliceLanes s)

/-- Whether lane `l` is zeroed as a side effect of writing `(s, m)`. -/
@[expose] noncomputable def zeroedByMode (s : SubRegSlice) (m : WriteMode) (l : LaneId) : Bool :=
  if laneInSlice l s then false
  else
    match m with
    | .preserveUpper => false
    | .zeroExtend64 => laneInSlice l .full64
    | .zeroExtend256 => true

/-- Whether writing `(s, m)` modifies lane `l` (either written or zeroed). -/
@[expose] noncomputable def touchedByWrite (s : SubRegSlice) (m : WriteMode) (l : LaneId) : Bool :=
  laneInSlice l s || zeroedByMode s m l

/-- Applies a single `(SubRegSlice, WriteMode)` write from `payload` into `dst`.
 -/
@[expose] noncomputable def applyReg256Write (s : SubRegSlice) (m : WriteMode)
    (payload dst : Reg256) : Reg256 :=
  let step {w : Nat} (l : LaneId) (cur src : BitVec w) : BitVec w :=
    if laneInSlice l s then src
    else if zeroedByMode s m l then BitVec.ofNat w 0
    else cur
  { b0 := step .b0 dst.b0 payload.b0
  , b1 := step .b1 dst.b1 payload.b1
  , b2 := step .b2 dst.b2 payload.b2
  , b3 := step .b3 dst.b3 payload.b3
  , b4 := step .b4 dst.b4 payload.b4
  , b5 := step .b5 dst.b5 payload.b5
  , b6 := step .b6 dst.b6 payload.b6
  , b7 := step .b7 dst.b7 payload.b7
  , xmmHi := step .xmmHi dst.xmmHi payload.xmmHi
  , ymmHi := step .ymmHi dst.ymmHi payload.ymmHi }

/-- Extracts the lane values of slice `s` from `r`. -/
@[expose] noncomputable def extractSlice (s : SubRegSlice) (r : Reg256) : List LaneVal :=
  listMap (fun l => readLane l r) (sliceLanes s)

@[expose] def unpackU8 : LaneVal → BitVec 8
  | .u8 v => v
  | .u64 _ => BitVec.ofNat 8 0
  | .u128 _ => BitVec.ofNat 8 0

@[expose] def unpackU64 : LaneVal → BitVec 64
  | .u8 _ => BitVec.ofNat 64 0
  | .u64 v => v
  | .u128 _ => BitVec.ofNat 64 0

@[expose] def unpackU128 : LaneVal → BitVec 128
  | .u8 _ => BitVec.ofNat 128 0
  | .u64 _ => BitVec.ofNat 128 0
  | .u128 v => v

@[expose] def nthLaneVal (vals : List LaneVal) (i : Nat) : LaneVal :=
  match listNth vals i with
  | some v => v
  | none => .u8 (BitVec.ofNat 8 0)

/-- Packs a lane-value list into the lanes of slice `s` (`0` `_sparseCasesOn`).
 -/
@[expose] def packSlice (s : SubRegSlice) (vals : List LaneVal) : Reg256 :=
  match s with
  | .lo8 => { b0 := unpackU8 (nthLaneVal vals 0) }
  | .hi8 => { b1 := unpackU8 (nthLaneVal vals 0) }
  | .lo16 =>
    { b0 := unpackU8 (nthLaneVal vals 0)
    , b1 := unpackU8 (nthLaneVal vals 1) }
  | .lo32 =>
    { b0 := unpackU8 (nthLaneVal vals 0)
    , b1 := unpackU8 (nthLaneVal vals 1)
    , b2 := unpackU8 (nthLaneVal vals 2)
    , b3 := unpackU8 (nthLaneVal vals 3) }
  | .hi32 =>
    { b4 := unpackU8 (nthLaneVal vals 0)
    , b5 := unpackU8 (nthLaneVal vals 1)
    , b6 := unpackU8 (nthLaneVal vals 2)
    , b7 := unpackU8 (nthLaneVal vals 3) }
  | .full64 =>
    { b0 := unpackU8 (nthLaneVal vals 0)
    , b1 := unpackU8 (nthLaneVal vals 1)
    , b2 := unpackU8 (nthLaneVal vals 2)
    , b3 := unpackU8 (nthLaneVal vals 3)
    , b4 := unpackU8 (nthLaneVal vals 4)
    , b5 := unpackU8 (nthLaneVal vals 5)
    , b6 := unpackU8 (nthLaneVal vals 6)
    , b7 := unpackU8 (nthLaneVal vals 7) }
  | .xmm128 =>
    { b0 := unpackU8 (nthLaneVal vals 0)
    , b1 := unpackU8 (nthLaneVal vals 1)
    , b2 := unpackU8 (nthLaneVal vals 2)
    , b3 := unpackU8 (nthLaneVal vals 3)
    , b4 := unpackU8 (nthLaneVal vals 4)
    , b5 := unpackU8 (nthLaneVal vals 5)
    , b6 := unpackU8 (nthLaneVal vals 6)
    , b7 := unpackU8 (nthLaneVal vals 7)
    , xmmHi := unpackU64 (nthLaneVal vals 8) }
  | .ymm256 =>
    { b0 := unpackU8 (nthLaneVal vals 0)
    , b1 := unpackU8 (nthLaneVal vals 1)
    , b2 := unpackU8 (nthLaneVal vals 2)
    , b3 := unpackU8 (nthLaneVal vals 3)
    , b4 := unpackU8 (nthLaneVal vals 4)
    , b5 := unpackU8 (nthLaneVal vals 5)
    , b6 := unpackU8 (nthLaneVal vals 6)
    , b7 := unpackU8 (nthLaneVal vals 7)
    , xmmHi := unpackU64 (nthLaneVal vals 8)
    , ymmHi := unpackU128 (nthLaneVal vals 9) }
  | .ymmHi128 =>
    { ymmHi := unpackU128 (nthLaneVal vals 0) }

/-- Any lane outside `touchedByWrite s m` is preserved by `applyReg256Write`. -/
theorem applyReg256Write_preserves_untouched
    (s : SubRegSlice) (m : WriteMode) (payload dst : Reg256) (l : LaneId)
    (hUntouched : touchedByWrite s m l = false) :
    readLane l (applyReg256Write s m payload dst) = readLane l dst := by
  have ⟨hIn, hZero⟩ := bool_or_eq_false hUntouched
  cases l with
  | b0 =>
    change LaneVal.u8 (if laneInSlice .b0 s = true then payload.b0 else
      if zeroedByMode s m .b0 = true then BitVec.ofNat 8 0 else dst.b0) = LaneVal.u8 dst.b0
    rw [hIn, hZero]; rfl
  | b1 =>
    change LaneVal.u8 (if laneInSlice .b1 s = true then payload.b1 else
      if zeroedByMode s m .b1 = true then BitVec.ofNat 8 0 else dst.b1) = LaneVal.u8 dst.b1
    rw [hIn, hZero]; rfl
  | b2 =>
    change LaneVal.u8 (if laneInSlice .b2 s = true then payload.b2 else
      if zeroedByMode s m .b2 = true then BitVec.ofNat 8 0 else dst.b2) = LaneVal.u8 dst.b2
    rw [hIn, hZero]; rfl
  | b3 =>
    change LaneVal.u8 (if laneInSlice .b3 s = true then payload.b3 else
      if zeroedByMode s m .b3 = true then BitVec.ofNat 8 0 else dst.b3) = LaneVal.u8 dst.b3
    rw [hIn, hZero]; rfl
  | b4 =>
    change LaneVal.u8 (if laneInSlice .b4 s = true then payload.b4 else
      if zeroedByMode s m .b4 = true then BitVec.ofNat 8 0 else dst.b4) = LaneVal.u8 dst.b4
    rw [hIn, hZero]; rfl
  | b5 =>
    change LaneVal.u8 (if laneInSlice .b5 s = true then payload.b5 else
      if zeroedByMode s m .b5 = true then BitVec.ofNat 8 0 else dst.b5) = LaneVal.u8 dst.b5
    rw [hIn, hZero]; rfl
  | b6 =>
    change LaneVal.u8 (if laneInSlice .b6 s = true then payload.b6 else
      if zeroedByMode s m .b6 = true then BitVec.ofNat 8 0 else dst.b6) = LaneVal.u8 dst.b6
    rw [hIn, hZero]; rfl
  | b7 =>
    change LaneVal.u8 (if laneInSlice .b7 s = true then payload.b7 else
      if zeroedByMode s m .b7 = true then BitVec.ofNat 8 0 else dst.b7) = LaneVal.u8 dst.b7
    rw [hIn, hZero]; rfl
  | xmmHi =>
    change LaneVal.u64 (if laneInSlice .xmmHi s = true then payload.xmmHi else
      if zeroedByMode s m .xmmHi = true then BitVec.ofNat 64 0 else dst.xmmHi) = LaneVal.u64 dst.xmmHi
    rw [hIn, hZero]; rfl
  | ymmHi =>
    change LaneVal.u128 (if laneInSlice .ymmHi s = true then payload.ymmHi else
      if zeroedByMode s m .ymmHi = true then BitVec.ofNat 128 0 else dst.ymmHi) = LaneVal.u128 dst.ymmHi
    rw [hIn, hZero]; rfl

/-- Every lane inside `s` reads back directly from `payload`. -/
theorem applyReg256Write_reads_written
    (s : SubRegSlice) (m : WriteMode) (payload dst : Reg256) (l : LaneId)
    (hIn : laneInSlice l s = true) :
    readLane l (applyReg256Write s m payload dst) = readLane l payload := by
  cases l with
  | b0 =>
    change LaneVal.u8 (if laneInSlice .b0 s = true then payload.b0 else _) = LaneVal.u8 payload.b0
    rw [hIn]; rfl
  | b1 =>
    change LaneVal.u8 (if laneInSlice .b1 s = true then payload.b1 else _) = LaneVal.u8 payload.b1
    rw [hIn]; rfl
  | b2 =>
    change LaneVal.u8 (if laneInSlice .b2 s = true then payload.b2 else _) = LaneVal.u8 payload.b2
    rw [hIn]; rfl
  | b3 =>
    change LaneVal.u8 (if laneInSlice .b3 s = true then payload.b3 else _) = LaneVal.u8 payload.b3
    rw [hIn]; rfl
  | b4 =>
    change LaneVal.u8 (if laneInSlice .b4 s = true then payload.b4 else _) = LaneVal.u8 payload.b4
    rw [hIn]; rfl
  | b5 =>
    change LaneVal.u8 (if laneInSlice .b5 s = true then payload.b5 else _) = LaneVal.u8 payload.b5
    rw [hIn]; rfl
  | b6 =>
    change LaneVal.u8 (if laneInSlice .b6 s = true then payload.b6 else _) = LaneVal.u8 payload.b6
    rw [hIn]; rfl
  | b7 =>
    change LaneVal.u8 (if laneInSlice .b7 s = true then payload.b7 else _) = LaneVal.u8 payload.b7
    rw [hIn]; rfl
  | xmmHi =>
    change LaneVal.u64 (if laneInSlice .xmmHi s = true then payload.xmmHi else _) = LaneVal.u64 payload.xmmHi
    rw [hIn]; rfl
  | ymmHi =>
    change LaneVal.u128 (if laneInSlice .ymmHi s = true then payload.ymmHi else _) = LaneVal.u128 payload.ymmHi
    rw [hIn]; rfl

/-- Legacy SSE 128-bit write (`legacySsePreserveUpper`) preserves
`YMM[255:128]`. -/
theorem legacySsePreserveUpper_preserves_ymmHi (payload dst : Reg256) :
    (applyReg256Write legacySsePreserveUpper.1 legacySsePreserveUpper.2 payload dst).ymmHi =
      dst.ymmHi :=
  rfl

/-- VEX-128 write (`vex128ZeroUpper`) zeroes `YMM[255:128]`. -/
theorem vex128ZeroUpper_zeroes_ymmHi (payload dst : Reg256) :
    (applyReg256Write vex128ZeroUpper.1 vex128ZeroUpper.2 payload dst).ymmHi =
      BitVec.ofNat 128 0 :=
  rfl

/-- Embedding GPR `LaneView` into `(SubRegSlice × WriteMode)` preserves exact
lane read-back, zeroes `[63:32]` on `.w32`, preserves `ymmHi` across GPR writes,
and distinguishes `legacySsePreserveUpper` from `vex128ZeroUpper`. -/
theorem laneView_toSliceMode_exact (lv : LaneView) (payload dst : Reg256) :
    let sm := lv.toSliceMode
    let post := applyReg256Write sm.1 sm.2 payload dst
    (∀ l, laneInSlice l sm.1 = true → readLane l post = readLane l payload) ∧
    post.ymmHi = dst.ymmHi ∧
    (lv = .w32 →
      post.b4 = BitVec.ofNat 8 0 ∧ post.b5 = BitVec.ofNat 8 0 ∧
      post.b6 = BitVec.ofNat 8 0 ∧ post.b7 = BitVec.ofNat 8 0) ∧
    (applyReg256Write legacySsePreserveUpper.1 legacySsePreserveUpper.2 payload dst).ymmHi =
      dst.ymmHi ∧
    (applyReg256Write vex128ZeroUpper.1 vex128ZeroUpper.2 payload dst).ymmHi =
      BitVec.ofNat 128 0 := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · intro l hIn
    exact applyReg256Write_reads_written lv.toSliceMode.1 lv.toSliceMode.2 payload dst l hIn
  · cases lv with
    | w8 => rfl
    | w16 => rfl
    | w32 => rfl
    | w64 => rfl
  · intro hW
    subst hW
    exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 6. Lane-Aware Physical Locations, Framing, and Safe SIMD Moves -/

/-- Slice-tagged physical storage location (register slice or spill-slot slice).
 -/
inductive PhysLoc where
  | reg (r : PReg) (slice : SubRegSlice)
  | spill (slot : SpillSlot) (slice : SubRegSlice)

@[expose] def PhysLoc.beq : PhysLoc → PhysLoc → Bool
  | .reg r1 s1, .reg r2 s2 => PReg.beq r1 r2 && SubRegSlice.beq s1 s2
  | .reg _ _, .spill _ _ => false
  | .spill _ _, .reg _ _ => false
  | .spill k1 s1, .spill k2 s2 => Nat.beq k1 k2 && SubRegSlice.beq s1 s2

theorem physLoc_beq_refl (loc : PhysLoc) : PhysLoc.beq loc loc = true := by
  cases loc with
  | reg r s =>
    change (PReg.beq r r && SubRegSlice.beq s s) = true
    rw [preg_beq_refl, subRegSlice_beq_refl]; rfl
  | spill k s =>
    change (Nat.beq k k && SubRegSlice.beq s s) = true
    rw [nat_beq_refl, subRegSlice_beq_refl]; rfl

theorem physLoc_eq_of_beq {a b : PhysLoc} (h : PhysLoc.beq a b = true) : a = b := by
  cases a with
  | reg r1 s1 =>
    cases b with
    | reg r2 s2 =>
      rw [preg_eq_of_beq (bool_and_left h), subRegSlice_eq_of_beq (bool_and_right h)]
    | spill _ _ => nomatch h
  | spill k1 s1 =>
    cases b with
    | reg _ _ => nomatch h
    | spill k2 s2 =>
      rw [nat_eq_of_beq (bool_and_left h), subRegSlice_eq_of_beq (bool_and_right h)]

@[expose] def locSlice : PhysLoc → SubRegSlice
  | .reg _ sl => sl
  | .spill _ sl => sl

/-- Concrete 256-bit SIMD register and stack state. -/
structure SimdAllocState where
  regs : PReg → Reg256
  stack : SpillSlot → Reg256

@[expose] noncomputable def readPhysLoc (st : SimdAllocState) : PhysLoc → List LaneVal
  | .reg r sl => extractSlice sl (st.regs r)
  | .spill s sl => extractSlice sl (st.stack s)

@[expose] def updateSimdReg (st : SimdAllocState) (r : PReg) (v : Reg256) :
    SimdAllocState :=
  { st with regs := fun r' => if PReg.beq r' r then v else st.regs r' }

@[expose] def updateSimdStack (st : SimdAllocState) (s : SpillSlot) (v : Reg256) :
    SimdAllocState :=
  { st with stack := fun s' => if Nat.beq s' s then v else st.stack s' }

@[expose] noncomputable def writePhysLoc (st : SimdAllocState) (loc : PhysLoc) (m : WriteMode)
    (vals : List LaneVal) : SimdAllocState :=
  match loc with
  | .reg r sl =>
    updateSimdReg st r (applyReg256Write sl m (packSlice sl vals) (st.regs r))
  | .spill s sl =>
    updateSimdStack st s (applyReg256Write sl .preserveUpper (packSlice sl vals) (st.stack s))

/-- Checks whether writing `(dst, m)` leaves every lane of `other` untouched. -/
@[expose] noncomputable def nonInterferingWrite (dst : PhysLoc) (m : WriteMode)
    (other : PhysLoc) : Bool :=
  match dst, other with
  | .reg r1 sl1, .reg r2 sl2 =>
    if PReg.beq r1 r2 then
      listAll (fun l => !(touchedByWrite sl1 m l)) (sliceLanes sl2)
    else true
  | .reg _ _, .spill _ _ => true
  | .spill _ _, .reg _ _ => true
  | .spill s1 sl1, .spill s2 sl2 =>
    if Nat.beq s1 s2 then
      listAll (fun l => !(touchedByWrite sl1 .preserveUpper l)) (sliceLanes sl2)
    else true

private theorem extractSlice_write_roundtrip (sl : SubRegSlice) (m : WriteMode)
    (src dst : Reg256) :
    extractSlice sl (applyReg256Write sl m (packSlice sl (extractSlice sl src)) dst) =
      extractSlice sl src := by
  cases sl with
  | lo8 => rfl
  | hi8 => rfl
  | lo16 => rfl
  | lo32 => rfl
  | hi32 => rfl
  | full64 => rfl
  | xmm128 => rfl
  | ymm256 => rfl
  | ymmHi128 => rfl

private theorem listMap_eq_of_pointwise {α β : Type} (f g : α → β) :
    ∀ (xs : List α), (∀ x, x ∈ xs → f x = g x) → listMap f xs = listMap g xs
  | [], _ => rfl
  | a :: as, h => by
    change f a :: listMap f as = g a :: listMap g as
    rw [h a (List.Mem.head as)]
    rw [listMap_eq_of_pointwise f g as (fun x hx => h x (List.Mem.tail a hx))]

private theorem extractSlice_preserved_of_all_untouched
    (sl1 : SubRegSlice) (m : WriteMode) (payload dst : Reg256) (sl2 : SubRegSlice)
    (hDisj : listAll (fun l => !(touchedByWrite sl1 m l)) (sliceLanes sl2) = true) :
    extractSlice sl2 (applyReg256Write sl1 m payload dst) = extractSlice sl2 dst := by
  apply listMap_eq_of_pointwise
  intro l hMem
  have hNot := bool_not_true_eq_false (listAll_mem hDisj l hMem)
  exact applyReg256Write_preserves_untouched sl1 m payload dst l hNot

/-- Non-interfering `writePhysLoc` preserves `other`. -/
theorem writePhysLoc_frame
    (st : SimdAllocState) (dst : PhysLoc) (m : WriteMode) (vals : List LaneVal)
    (other : PhysLoc) (hNi : nonInterferingWrite dst m other = true) :
    readPhysLoc (writePhysLoc st dst m vals) other = readPhysLoc st other := by
  cases dst with
  | reg r1 sl1 =>
    cases other with
    | reg r2 sl2 =>
      change (if PReg.beq r1 r2 = true then
        listAll (fun l => !(touchedByWrite sl1 m l)) (sliceLanes sl2) else true) = true at hNi
      cases hEq : PReg.beq r1 r2 with
      | true =>
        have hr : r1 = r2 := preg_eq_of_beq hEq
        subst hr
        rw [hEq] at hNi
        change extractSlice sl2 (if PReg.beq r1 r1 = true then
          applyReg256Write sl1 m (packSlice sl1 vals) (st.regs r1) else st.regs r1) =
          extractSlice sl2 (st.regs r1)
        rw [preg_beq_refl]
        exact extractSlice_preserved_of_all_untouched sl1 m _ _ sl2 hNi
      | false =>
        have hNe : r2 ≠ r1 := fun h => preg_ne_of_beq_false hEq (Eq.symm h)
        change extractSlice sl2 (if PReg.beq r2 r1 = true then
          applyReg256Write sl1 m (packSlice sl1 vals) (st.regs r1) else st.regs r2) =
          extractSlice sl2 (st.regs r2)
        rw [preg_beq_false_of_ne hNe]
        rfl
    | spill _ _ => rfl
  | spill s1 sl1 =>
    cases other with
    | reg _ _ => rfl
    | spill s2 sl2 =>
      change (if Nat.beq s1 s2 = true then
        listAll (fun l => !(touchedByWrite sl1 .preserveUpper l)) (sliceLanes sl2)
        else true) = true at hNi
      cases hEq : Nat.beq s1 s2 with
      | true =>
        have hs : s1 = s2 := nat_eq_of_beq hEq
        subst hs
        rw [hEq] at hNi
        change extractSlice sl2 (if Nat.beq s1 s1 = true then
          applyReg256Write sl1 .preserveUpper (packSlice sl1 vals) (st.stack s1) else st.stack s1) =
          extractSlice sl2 (st.stack s1)
        rw [nat_beq_refl]
        exact extractSlice_preserved_of_all_untouched sl1 .preserveUpper _ _ sl2 hNi
      | false =>
        have hEqRev : Nat.beq s2 s1 = false := by
          cases hR : Nat.beq s2 s1 with
          | false => rfl
          | true =>
            have hS : s2 = s1 := nat_eq_of_beq hR
            subst hS
            rw [nat_beq_refl] at hEq
            nomatch hEq
        change extractSlice sl2 (if Nat.beq s2 s1 = true then
          applyReg256Write sl1 .preserveUpper (packSlice sl1 vals) (st.stack s1) else st.stack s2) =
          extractSlice sl2 (st.stack s2)
        rw [hEqRev]
        rfl

/-- Reading back the exact slice just written recovers the source slice. -/
theorem writePhysLoc_same (st : SimdAllocState) (loc : PhysLoc) (m : WriteMode)
    (src : Reg256) :
    readPhysLoc (writePhysLoc st loc m (extractSlice (locSlice loc) src)) loc =
      extractSlice (locSlice loc) src := by
  cases loc with
  | reg r sl =>
    change extractSlice sl (if PReg.beq r r = true then
      applyReg256Write sl m (packSlice sl (extractSlice sl src)) (st.regs r) else st.regs r) =
      extractSlice sl src
    rw [preg_beq_refl]
    exact extractSlice_write_roundtrip sl m src (st.regs r)
  | spill s sl =>
    change extractSlice sl (if Nat.beq s s = true then
      applyReg256Write sl .preserveUpper (packSlice sl (extractSlice sl src)) (st.stack s) else st.stack s) =
      extractSlice sl src
    rw [nat_beq_refl]
    exact extractSlice_write_roundtrip sl .preserveUpper src (st.stack s)

/-- Symbolic state tracking slice-tagged `(PhysLoc, VReg)` bindings. -/
abbrev SimdSymState := List (PhysLoc × VReg)

/-- Lane-aware symbolic refinement invariant. -/
@[expose] def SimdSymRefines (ssa : VReg → Reg256) (st : SimdAllocState)
    (sym : SimdSymState) : Prop :=
  ∀ loc v, (loc, v) ∈ sym → readPhysLoc st loc = extractSlice (locSlice loc) (ssa v)

/-- Looks up the virtual register currently bound to `loc` in `sym`. -/
@[expose] noncomputable def lookupSimdSym (sym : SimdSymState) (loc : PhysLoc) : Option VReg :=
  match listFindOpt (fun p => PhysLoc.beq p.1 loc) sym with
  | some (_, v) => some v
  | none => none

/-- Removes all bindings whose lanes interfere with writing `(dst, m)`. -/
@[expose] noncomputable def killOverlapping (sym : SimdSymState) (dst : PhysLoc)
    (m : WriteMode) : SimdSymState :=
  listFilter (fun p => nonInterferingWrite dst m p.1) sym

/-- Repaired lane-aware symbolic move: unconditionally kills all overlapping
lanes in `dst` under `m` before copying any tracked binding from `src`. -/
@[expose] noncomputable def stepSimdMove (sym : SimdSymState) (src dst : PhysLoc)
    (m : WriteMode) : SimdSymState :=
  let cleaned := killOverlapping sym dst m
  match lookupSimdSym sym src with
  | some v =>
    if SubRegSlice.beq (locSlice src) (locSlice dst) then (dst, v) :: cleaned
    else cleaned
  | none => cleaned

/-- Concrete lane-aware move execution. -/
@[expose] noncomputable def execSimdMove (st : SimdAllocState) (src dst : PhysLoc)
    (m : WriteMode) : SimdAllocState :=
  writePhysLoc st dst m (readPhysLoc st src)

/-- Checks whether writing `(dst, m)` does not clobber any live binding in `sym`
at a different location. -/
@[expose] noncomputable def checkWriteSafe (sym : SimdSymState) (dst : PhysLoc)
    (m : WriteMode) : Bool :=
  listAll (fun p => PhysLoc.beq p.1 dst || nonInterferingWrite dst m p.1) sym

/-- Repaired SIMD/sub-register move soundness: unconditionally killing
overlapping lanes preserves `SimdSymRefines` even when `src` is untracked or
`m` zeroes upper vector lanes. -/
theorem stepSimdMove_sound
    (ssa : VReg → Reg256) (st : SimdAllocState) (sym : SimdSymState)
    (src dst : PhysLoc) (m : WriteMode)
    (hRef : SimdSymRefines ssa st sym) :
    SimdSymRefines ssa (execSimdMove st src dst m) (stepSimdMove sym src dst m) := by
  intro loc v hMem
  unfold stepSimdMove at hMem
  cases hLook : lookupSimdSym sym src with
  | none =>
    rw [hLook] at hMem
    have ⟨hIn, hNi⟩ := mem_listFilter hMem
    unfold execSimdMove
    rw [writePhysLoc_frame st dst m _ loc hNi]
    exact hRef loc v hIn
  | some vSrc =>
    rw [hLook] at hMem
    cases hSl : SubRegSlice.beq (locSlice src) (locSlice dst) with
    | false =>
      rw [hSl] at hMem
      have ⟨hIn, hNi⟩ := mem_listFilter hMem
      unfold execSimdMove
      rw [writePhysLoc_frame st dst m _ loc hNi]
      exact hRef loc v hIn
    | true =>
      rw [hSl] at hMem
      have hSameSl : locSlice src = locSlice dst := subRegSlice_eq_of_beq hSl
      cases hMem with
      | head =>
        unfold lookupSimdSym at hLook
        cases hFind : listFindOpt (fun p => PhysLoc.beq p.1 src) sym with
        | none => rw [hFind] at hLook; nomatch hLook
        | some p =>
          rw [hFind] at hLook
          cases p with
          | mk l0 v0 =>
            injection hLook with hVeq
            subst hVeq
            have ⟨hInSrc, hLocEqB⟩ := listFindOpt_some hFind
            have hLocEq : l0 = src := physLoc_eq_of_beq hLocEqB
            subst hLocEq
            have hSrcVal := hRef l0 v0 hInSrc
            unfold execSimdMove
            rw [hSrcVal, hSameSl]
            exact writePhysLoc_same st dst m (ssa v0)
      | tail _ hInClean =>
        have ⟨hIn, hNi⟩ := mem_listFilter hInClean
        unfold execSimdMove
        rw [writePhysLoc_frame st dst m _ loc hNi]
        exact hRef loc v hIn

/-- Reloading `(.spill slot sl, v)` into `dst` under `WriteMode` `m` guarded by
`checkWriteSafe` preserves all co-allocated live lanes. -/
theorem checkWriteSafe_reload_sound
    (ssa : VReg → Reg256) (st : SimdAllocState) (sym : SimdSymState)
    (slot : SpillSlot) (dst : PhysLoc) (m : WriteMode) (v : VReg)
    (hSlot : (.spill slot (locSlice dst), v) ∈ sym)
    (hRef : SimdSymRefines ssa st sym)
    (hSafe : checkWriteSafe sym dst m = true) :
    SimdSymRefines ssa
      (execSimdMove st (.spill slot (locSlice dst)) dst m)
      ((dst, v) :: listFilter (fun p => !(PhysLoc.beq p.1 dst)) sym) := by
  intro loc v' hMem
  cases hMem with
  | head =>
    have hSlotVal := hRef (.spill slot (locSlice dst)) v hSlot
    unfold execSimdMove
    rw [hSlotVal]
    exact writePhysLoc_same st dst m (ssa v)
  | tail _ hInF =>
    have ⟨hInSym, hNotEq⟩ := mem_listFilter hInF
    have hEqFalse : PhysLoc.beq loc dst = false := bool_not_true_eq_false hNotEq
    have hEach := listAll_mem hSafe (loc, v') hInSym
    change (PhysLoc.beq loc dst || nonInterferingWrite dst m loc) = true at hEach
    rw [hEqFalse] at hEach
    unfold execSimdMove
    rw [writePhysLoc_frame st dst m _ loc hEach]
    exact hRef loc v' hInSym

/-- Legacy SSE 128-bit reload (`legacySsePreserveUpper`) preserves a
co-allocated live `ymmHi128` binding via `checkWriteSafe_reload_sound` while
restoring `xmm128`. -/
theorem liveRangeSplit_sse_preserves_ymmHi
    (ssa : VReg → Reg256) (st : SimdAllocState)
    (r : PReg) (slot : SpillSlot) (vLo vHi : VReg)
    (hRef : SimdSymRefines ssa st [(.reg r .ymmHi128, vHi), (.spill slot .xmm128, vLo)]) :
    let st' := execSimdMove st (.spill slot .xmm128)
      (.reg r legacySsePreserveUpper.1) legacySsePreserveUpper.2
    SimdSymRefines ssa st'
      [(.reg r .xmm128, vLo), (.reg r .ymmHi128, vHi), (.spill slot .xmm128, vLo)] ∧
    (st'.regs r).ymmHi = (st.regs r).ymmHi := by
  have hSafe : checkWriteSafe [(.reg r .ymmHi128, vHi), (.spill slot .xmm128, vLo)]
      (.reg r .xmm128) .preserveUpper = true := by
    dsimp only [checkWriteSafe, listAll, List.foldr, PhysLoc.beq, nonInterferingWrite,
      SubRegSlice.beq, SubRegSlice.tag, sliceLanes, touchedByWrite,
      laneInSlice, zeroedByMode, listAny, LaneId.beq, LaneId.tag]
    rw [preg_beq_refl]
    rfl
  have hReload := checkWriteSafe_reload_sound ssa st
    [(.reg r .ymmHi128, vHi), (.spill slot .xmm128, vLo)] slot
    (.reg r .xmm128) .preserveUpper vLo
    (List.Mem.tail _ (List.Mem.head _)) hRef hSafe
  have hCond : (!(PhysLoc.beq (.reg r .ymmHi128) (.reg r .xmm128))) = true := by
    dsimp only [PhysLoc.beq, SubRegSlice.beq, SubRegSlice.tag]
    rw [preg_beq_refl]
    rfl
  refine ⟨?_, ?_⟩
  · intro loc v hMem
    cases hMem with
    | head => exact hReload _ _ (List.Mem.head _)
    | tail _ hMem2 =>
      cases hMem2 with
      | head =>
        exact hReload _ _ (List.Mem.tail _ (mem_listFilter_of (List.Mem.head _) hCond))
      | tail _ hMem3 =>
        cases hMem3 with
        | head =>
          exact hReload _ _
            (List.Mem.tail _ (mem_listFilter_of (List.Mem.tail _ (List.Mem.head _)) rfl))
        | tail _ hNil => nomatch hNil
  · dsimp only [execSimdMove, writePhysLoc, updateSimdReg, legacySsePreserveUpper]
    rw [preg_beq_refl]
    rfl

end Anneal.Backend.RegAlloc
