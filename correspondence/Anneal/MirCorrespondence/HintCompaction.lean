-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Init.Control.Except
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics
import Trusted.Correspondence.HintCompaction

namespace Anneal.MirCorrespondence.HintCompaction

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence

/-!
# Hint-Marker Compaction Soundness Proof
(`Anneal.MirCorrespondence.HintCompaction`)

Kernel-checked Lean 4 proof of
`Trusted.Correspondence.HintMarkerCompactionClaim`:
1. Exact 3-step no-op and unit-constant equivalence of `rustc`'s empty-tuple
   marker triple `(StorageLive k, _k = (), StorageDead k)` under
   `evalStatementV2`.
2. Full multi-body operational equivalence (`WellFormed`, `Behavior`,
   `Diverges`, and `ReachesResult` for all faults) for eliding isolated
   unit-marker triples, deleting `_k` from `Body.locals`, and renumbering
   remaining locals (`compactProgUnitLocal`), lifted to arbitrary finite
   sequences (`compactProgUnitLocals`).
3. Concrete non-vacuity canary witness (`hintMarkerCanaryBody`).
-/

/-! ## Section 1: Elementary `Nat`, `getElem?`, `setElem?`, `removeAt`, and `replaceAt` Lemmas -/

theorem nat_beq_true_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  Iff.of_eq Nat.beq_eq

theorem nat_blt_true_iff (a b : Nat) : Nat.blt a b = true ↔ a < b :=
  Iff.of_eq Nat.blt_eq

theorem nat_ble_true_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b :=
  Iff.of_eq Nat.ble_eq

theorem nat_blt_false_iff (a b : Nat) : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    cases Nat.lt_or_ge a b with
    | inl hlt =>
      have ht : Nat.blt a b = true := (nat_blt_true_iff a b).mpr hlt
      rw [ht] at h; cases h
    | inr hge => exact hge
  · intro hge
    cases h : Nat.blt a b with
    | false => rfl
    | true =>
      have hlt : a < b := (nat_blt_true_iff a b).mp h
      exact False.elim (Nat.not_lt_of_ge hge hlt)

theorem nat_beq_false_iff (a b : Nat) : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h heq
    subst heq
    rw [Nat.beq_refl] at h
    cases h
  · intro hne
    cases h : Nat.beq a b with
    | false => rfl
    | true => exact False.elim (hne ((nat_beq_true_iff a b).mp h))

theorem nat_eq_or_ne (a b : Nat) : a = b ∨ a ≠ b := by
  cases h : Nat.beq a b with
  | true => exact Or.inl ((nat_beq_true_iff a b).mp h)
  | false => exact Or.inr ((nat_beq_false_iff a b).mp h)

theorem bool_eq_false_of_ne_true {b : Bool} (h : ¬ b = true) :
    b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

theorem list_length_map {α β : Type} (f : α → β) (xs : List α) :
    (xs.map f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => exact congrArg Nat.succ ih

theorem list_map_append {α β : Type} (f : α → β) (xs ys : List α) :
    (xs ++ ys).map f = xs.map f ++ ys.map f := by
  induction xs with
  | nil => rfl
  | cons a rest ih => exact congrArg (List.cons (f a)) ih

theorem list_mem_append_mp {α : Type} {x : α} {xs ys : List α}
    (h : x ∈ xs ++ ys) : x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => exact Or.inr h
  | cons a rest ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head rest)
    | tail _ h' =>
      cases ih h' with
      | inl h1 => exact Or.inl (List.Mem.tail a h1)
      | inr h2 => exact Or.inr h2

theorem getElem?_lt_of_some {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : MirSemantics.getElem? xs i = some x) : i < xs.length := by
  induction xs generalizing i with
  | nil => cases h
  | cons _ rest ih =>
    cases i with
    | zero => exact Nat.zero_lt_succ rest.length
    | succ j => exact Nat.succ_lt_succ (ih h)

theorem getElem?_some_of_lt {α : Type} {xs : List α} {i : Nat}
    (h : i < xs.length) : ∃ x : α, MirSemantics.getElem? xs i = some x := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a rest ih =>
    cases i with
    | zero => exact ⟨a, rfl⟩
    | succ j => exact ih (Nat.lt_of_succ_lt_succ h)

theorem getElem?_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    MirSemantics.getElem? (xs.map f) i = (MirSemantics.getElem? xs i).map f := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j

theorem setElem?_some_of_getElem? {α : Type} {xs : List α} {i : Nat}
    {x : α} (v : α) (h : MirSemantics.getElem? xs i = some x) :
    ∃ ys : List α, MirSemantics.setElem? xs i v = some ys := by
  induction xs generalizing i with
  | nil => cases h
  | cons a rest ih =>
    cases i with
    | zero => exact ⟨v :: rest, rfl⟩
    | succ j =>
      let ⟨ys, hys⟩ := ih h
      exact ⟨a :: ys, by dsimp [MirSemantics.setElem?]; rw [hys]⟩

theorem getElem?_setElem?_eq {α : Type} {xs ys : List α} {i : Nat}
    {v : α} (h : MirSemantics.setElem? xs i v = some ys) :
    MirSemantics.getElem? ys i = some v := by
  induction xs generalizing i ys with
  | nil => cases h
  | cons a rest ih =>
    cases i with
    | zero =>
      dsimp [MirSemantics.setElem?] at h
      injection h with h_eq
      subst h_eq
      rfl
    | succ j =>
      dsimp [MirSemantics.setElem?] at h
      cases h' : MirSemantics.setElem? rest j v with
      | none => rw [h'] at h; cases h
      | some zs =>
        rw [h'] at h
        injection h with h_eq
        subst h_eq
        dsimp [MirSemantics.getElem?]
        exact ih h'

theorem getElem?_setElem?_ne {α : Type} {xs ys : List α} {i j : Nat}
    {v : α} (h : MirSemantics.setElem? xs i v = some ys) (hne : j ≠ i) :
    MirSemantics.getElem? ys j = MirSemantics.getElem? xs j := by
  induction xs generalizing i j ys with
  | nil => cases h
  | cons a rest ih =>
    cases i with
    | zero =>
      dsimp [MirSemantics.setElem?] at h
      injection h with h_eq
      subst h_eq
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ m => rfl
    | succ n =>
      dsimp [MirSemantics.setElem?] at h
      cases h' : MirSemantics.setElem? rest n v with
      | none => rw [h'] at h; cases h
      | some zs =>
        rw [h'] at h
        injection h with h_eq
        subst h_eq
        cases j with
        | zero => rfl
        | succ m =>
          exact ih h' (fun hm => hne (congrArg Nat.succ hm))

theorem setElem?_same_of_getElem? {α : Type} {xs : List α} {i : Nat}
    {v : α} (h : MirSemantics.getElem? xs i = some v) :
    MirSemantics.setElem? xs i v = some xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons a rest ih =>
    cases i with
    | zero =>
      dsimp [MirSemantics.getElem?] at h
      injection h with h_eq
      subst h_eq
      rfl
    | succ j =>
      dsimp [MirSemantics.setElem?]
      rw [ih h]

theorem setElem?_setElem?_restore {α : Type} {xs ys : List α} {i : Nat}
    {old v : α} (hget : MirSemantics.getElem? xs i = some old)
    (hset : MirSemantics.setElem? xs i v = some ys) :
    MirSemantics.setElem? ys i old = some xs := by
  induction xs generalizing i ys with
  | nil => cases hget
  | cons a rest ih =>
    cases i with
    | zero =>
      dsimp [MirSemantics.getElem?] at hget
      injection hget with h_a
      subst h_a
      dsimp [MirSemantics.setElem?] at hset
      injection hset with h_y
      subst h_y
      rfl
    | succ j =>
      dsimp [MirSemantics.setElem?] at hset
      cases h' : MirSemantics.setElem? rest j v with
      | none => rw [h'] at hset; cases hset
      | some zs =>
        rw [h'] at hset
        injection hset with h_y
        subst h_y
        dsimp [MirSemantics.setElem?]
        rw [ih hget h']

theorem removeAt_length {α : Type} (xs : List α) (k : Nat)
    (hk : k < xs.length) : (removeAt k xs).length + 1 = xs.length := by
  induction xs generalizing k with
  | nil => exact False.elim (Nat.not_lt_zero _ hk)
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ j =>
      dsimp [removeAt, List.length]
      exact congrArg Nat.succ (ih j (Nat.lt_of_succ_lt_succ hk))

theorem getElem?_removeAt_lt {α : Type} (xs : List α) (k i : Nat)
    (hlt : i < k) :
    MirSemantics.getElem? (removeAt k xs) i = MirSemantics.getElem? xs i := by
  induction xs generalizing k i with
  | nil => cases k <;> rfl
  | cons a rest ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hlt)
    | succ k' =>
      cases i with
      | zero => rfl
      | succ i' =>
        dsimp [removeAt, MirSemantics.getElem?]
        exact ih k' i' (Nat.lt_of_succ_lt_succ hlt)

theorem getElem?_removeAt_ge {α : Type} (xs : List α) (k i : Nat)
    (hge : k ≤ i) :
    MirSemantics.getElem? (removeAt k xs) i =
      MirSemantics.getElem? xs (i + 1) := by
  induction xs generalizing k i with
  | nil => cases k <;> rfl
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      cases i with
      | zero => exact False.elim (Nat.not_lt_zero _ hge)
      | succ i' =>
        dsimp [removeAt, MirSemantics.getElem?]
        exact ih k' i' (Nat.le_of_succ_le_succ hge)

theorem remapLocalId_of_lt {k i : Nat} (hlt : i < k) :
    remapLocalId k i = i := by
  dsimp [remapLocalId]
  rw [(nat_blt_true_iff i k).mpr hlt]
  rfl

theorem remapLocalId_of_gt {k i : Nat} (hgt : k < i) :
    remapLocalId k i = i - 1 := by
  dsimp [remapLocalId]
  rw [(nat_blt_false_iff i k).mpr (Nat.le_of_lt hgt)]
  rfl

theorem getElem?_removeAt_remap {α : Type} (xs : List α) (k i : Nat)
    (hne : i ≠ k) :
    MirSemantics.getElem? (removeAt k xs) (remapLocalId k i) =
      MirSemantics.getElem? xs i := by
  cases Nat.lt_or_ge i k with
  | inl hlt =>
    rw [remapLocalId_of_lt hlt]
    exact getElem?_removeAt_lt xs k i hlt
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => exact False.elim (hne (Eq.symm heq))
    | inr hgt =>
      rw [remapLocalId_of_gt hgt]
      have hge' : k ≤ i - 1 := Nat.le_sub_of_add_le hgt
      have h_add : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le k) hgt)
      rw [getElem?_removeAt_ge xs k (i - 1) hge', h_add]

theorem setElem?_removeAt_lt {α : Type} (xs : List α) (k i : Nat)
    (v : α) (hlt : i < k) :
    (MirSemantics.setElem? xs i v).map (removeAt k) =
      MirSemantics.setElem? (removeAt k xs) i v := by
  induction xs generalizing k i with
  | nil => cases k <;> rfl
  | cons a rest ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hlt)
    | succ k' =>
      cases i with
      | zero => rfl
      | succ i' =>
        dsimp [removeAt, MirSemantics.setElem?]
        have hrec := ih k' i' (Nat.lt_of_succ_lt_succ hlt)
        cases h1 : MirSemantics.setElem? rest i' v with
        | none =>
          rw [h1] at hrec
          dsimp [Option.map] at hrec
          rw [← hrec]; rfl
        | some ys =>
          rw [h1] at hrec
          dsimp [Option.map] at hrec
          rw [← hrec]; rfl

theorem setElem?_removeAt_ge {α : Type} (xs : List α) (k i : Nat)
    (v : α) (hge : k ≤ i) :
    (MirSemantics.setElem? xs (i + 1) v).map (removeAt k) =
      MirSemantics.setElem? (removeAt k xs) i v := by
  induction xs generalizing k i with
  | nil => cases k <;> rfl
  | cons a rest ih =>
    cases k with
    | zero =>
      dsimp [removeAt, MirSemantics.setElem?]
      cases MirSemantics.setElem? rest i v with
      | none => rfl
      | some _ => rfl
    | succ k' =>
      cases i with
      | zero => exact False.elim (Nat.not_lt_zero _ hge)
      | succ i' =>
        dsimp [removeAt, MirSemantics.setElem?]
        have hrec := ih k' i' (Nat.le_of_succ_le_succ hge)
        cases h1 : MirSemantics.setElem? rest (i' + 1) v with
        | none =>
          rw [h1] at hrec
          dsimp [Option.map] at hrec
          rw [← hrec]; rfl
        | some ys =>
          rw [h1] at hrec
          dsimp [Option.map] at hrec
          rw [← hrec]; rfl

theorem setElem?_removeAt_remap {α : Type} (xs : List α) (k i : Nat)
    (v : α) (hne : i ≠ k) :
    (MirSemantics.setElem? xs i v).map (removeAt k) =
      MirSemantics.setElem? (removeAt k xs) (remapLocalId k i) v := by
  cases Nat.lt_or_ge i k with
  | inl hlt =>
    rw [remapLocalId_of_lt hlt]
    exact setElem?_removeAt_lt xs k i v hlt
  | inr hge =>
    cases Nat.eq_or_lt_of_le hge with
    | inl heq => exact False.elim (hne (Eq.symm heq))
    | inr hgt =>
      rw [remapLocalId_of_gt hgt]
      have hge' : k ≤ i - 1 := Nat.le_sub_of_add_le hgt
      have h_add : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le k) hgt)
      rw [← setElem?_removeAt_ge xs k (i - 1) v hge', h_add]

theorem remapLocalId_inj {k a b : Nat} (ha : a ≠ k) (hb : b ≠ k)
    (heq : remapLocalId k a = remapLocalId k b) : a = b := by
  cases Nat.lt_or_ge a k with
  | inl ha_lt =>
    rw [remapLocalId_of_lt ha_lt] at heq
    cases Nat.lt_or_ge b k with
    | inl hb_lt =>
      rw [remapLocalId_of_lt hb_lt] at heq
      exact heq
    | inr hb_ge =>
      cases Nat.eq_or_lt_of_le hb_ge with
      | inl hbk => exact False.elim (hb (Eq.symm hbk))
      | inr hb_gt =>
        rw [remapLocalId_of_gt hb_gt] at heq
        have hge : k ≤ b - 1 := Nat.le_sub_of_add_le hb_gt
        rw [← heq] at hge
        exact False.elim (Nat.not_lt_of_ge hge ha_lt)
  | inr ha_ge =>
    cases Nat.eq_or_lt_of_le ha_ge with
    | inl hak => exact False.elim (ha (Eq.symm hak))
    | inr ha_gt =>
      rw [remapLocalId_of_gt ha_gt] at heq
      cases Nat.lt_or_ge b k with
      | inl hb_lt =>
        rw [remapLocalId_of_lt hb_lt] at heq
        have hge : k ≤ a - 1 := Nat.le_sub_of_add_le ha_gt
        rw [heq] at hge
        exact False.elim (Nat.not_lt_of_ge hge hb_lt)
      | inr hb_ge =>
        cases Nat.eq_or_lt_of_le hb_ge with
        | inl hbk => exact False.elim (hb (Eq.symm hbk))
        | inr hb_gt =>
          rw [remapLocalId_of_gt hb_gt] at heq
          have ha1 : a - 1 + 1 = a := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le k) ha_gt)
          have hb1 : b - 1 + 1 = b := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le k) hb_gt)
          rw [← ha1, ← hb1, heq]

theorem remapLocalId_zero {k : Nat} (hk : 0 < k) :
    remapLocalId k 0 = 0 :=
  remapLocalId_of_lt hk

theorem remapLocalId_ne_zero {k id : Nat} (hk : 0 < k)
    (hid : id ≠ 0) (hne : id ≠ k) : remapLocalId k id ≠ 0 := by
  intro hz
  have h0 : remapLocalId k 0 = 0 := remapLocalId_zero hk
  have heq : remapLocalId k id = remapLocalId k 0 := Eq.trans hz (Eq.symm h0)
  exact hid (remapLocalId_inj hne (Nat.ne_of_lt hk) heq)

theorem getElem?_replaceAt_eq {α : Type} (xs : List α) (i : Nat)
    (v : α) (hlt : i < xs.length) :
    MirSemantics.getElem? (replaceAt i v xs) i = some v := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hlt)
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hlt)

theorem getElem?_replaceAt_ne {α : Type} (xs : List α) (i j : Nat)
    (v : α) (hne : j ≠ i) :
    MirSemantics.getElem? (replaceAt i v xs) j = MirSemantics.getElem? xs j := by
  induction xs generalizing i j with
  | nil => cases i <;> rfl
  | cons a rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ m => rfl
    | succ n =>
      cases j with
      | zero => rfl
      | succ m => exact ih n m (fun hm => hne (congrArg Nat.succ hm))

theorem take_removeAt_of_le {α : Type} (xs : List α) (k n : Nat)
    (hle : n ≤ k) : (removeAt k xs).take n = xs.take n := by
  induction xs generalizing k n with
  | nil => cases k <;> rfl
  | cons a rest ih =>
    cases n with
    | zero => rfl
    | succ n' =>
      cases k with
      | zero => exact False.elim (Nat.not_lt_zero _ hle)
      | succ k' =>
        dsimp [removeAt, List.take]
        exact congrArg (List.cons a) (ih k' n' (Nat.le_of_succ_le_succ hle))

theorem take_drop_removeAt {α : Type} (xs : List α) (k n : Nat)
    (hk : n < k) :
    ((removeAt k xs).drop 1).take n = (xs.drop 1).take n := by
  cases xs with
  | nil => cases k <;> rfl
  | cons a rest =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ hk)
    | succ k' =>
      dsimp [removeAt, List.drop]
      exact take_removeAt_of_le rest k' n (Nat.le_of_lt_succ hk)

theorem list_all_removeAt {α : Type} (xs : List α) (k : Nat)
    (p : α → Bool) (x : α) (hx : MirSemantics.getElem? xs k = some x)
    (hpx : p x = true) :
    (removeAt k xs).all p = xs.all p := by
  induction xs generalizing k with
  | nil => cases hx
  | cons a rest ih =>
    cases k with
    | zero =>
      dsimp [MirSemantics.getElem?] at hx
      injection hx with h_a
      subst h_a
      dsimp [removeAt, List.all]
      rw [hpx]
      cases rest.all p <;> rfl
    | succ k' =>
      dsimp [removeAt, List.all]
      rw [ih k' hx]

theorem list_any_removeAt {α : Type} (xs : List α) (k : Nat)
    (p : α → Bool) (x : α) (hx : MirSemantics.getElem? xs k = some x)
    (hpx : p x = false) :
    (removeAt k xs).any p = xs.any p := by
  induction xs generalizing k with
  | nil => cases hx
  | cons a rest ih =>
    cases k with
    | zero =>
      dsimp [MirSemantics.getElem?] at hx
      injection hx with h_a
      subst h_a
      dsimp [removeAt, List.any]
      rw [hpx]
      cases rest.any p <;> rfl
    | succ k' =>
      dsimp [removeAt, List.any]
      rw [ih k' hx]

theorem list_all_replaceAt {α : Type} (xs : List α) (i : Nat)
    (v : α) (p : α → Bool) (old : α)
    (hold : MirSemantics.getElem? xs i = some old)
    (heq : p v = p old) :
    (replaceAt i v xs).all p = xs.all p := by
  induction xs generalizing i with
  | nil => cases hold
  | cons a rest ih =>
    cases i with
    | zero =>
      dsimp [MirSemantics.getElem?] at hold
      injection hold with h_a
      subst h_a
      dsimp [replaceAt, List.all]
      rw [heq]
    | succ i' =>
      dsimp [replaceAt, List.all]
      rw [ih i' hold]

theorem list_all_iff {α : Type} (xs : List α) (p : α → Bool) :
    xs.all p = true ↔ ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ h; cases h
    · intro _; rfl
  | cons a rest ih =>
    dsimp [List.all]
    constructor
    · intro h x hx
      cases hpa : p a with
      | false => rw [hpa] at h; cases h
      | true =>
        rw [hpa] at h
        cases hx with
        | head => exact hpa
        | tail _ hmem => exact (ih.mp h) x hmem
    · intro hall
      have hpa : p a = true := hall a (List.Mem.head rest)
      rw [hpa]
      exact ih.mpr (fun x hmem => hall x (List.Mem.tail a hmem))

theorem list_all_map_eq {α β : Type} (xs : List α) (f : α → β)
    (p : α → Bool) (q : β → Bool)
    (h : ∀ x, x ∈ xs → q (f x) = p x) :
    (xs.map f).all q = xs.all p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    dsimp [List.map, List.all]
    rw [h a (List.Mem.head rest)]
    rw [ih (fun x hx => h x (List.Mem.tail a hx))]

theorem list_any_map_eq {α β : Type} (xs : List α) (f : α → β)
    (p : α → Bool) (q : β → Bool)
    (h : ∀ x, x ∈ xs → q (f x) = p x) :
    (xs.map f).any q = xs.any p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    dsimp [List.map, List.any]
    rw [h a (List.Mem.head rest)]
    rw [ih (fun x hx => h x (List.Mem.tail a hx))]

/-! ## Section 2: Clause 1 — Exact `evalStatementV2` 3-Step No-Op for `AggregateTuple []` -/

theorem evalStatementV2_unit_marker_triple
    (body : Body) (frame : FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) (k : LocalId)
    (hk_pos : 0 < k)
    (h_ty : MirSemantics.getElem? body.locals k = some .unit)
    (h_dead : MirSemantics.getElem? frame.locals k = some .dead) :
    ∃ frame₁ frame₂ : FrameState,
      evalStatementV2 body frame mem callerMem (.storageLive k) =
        .step { frames := [frame₁], callerMem := callerMem, mem := mem } ∧
      evalStatementV2 body frame₁ mem callerMem
          (.assign ⟨k, []⟩ (.aggregateTuple [])) =
        .step { frames := [frame₂], callerMem := callerMem, mem := mem } ∧
      evalStatementV2 body frame₁ mem callerMem
          (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))) =
        .step { frames := [frame₂], callerMem := callerMem, mem := mem } ∧
      evalStatementV2 body frame₂ mem callerMem (.storageDead k) =
        .step { frames := [{ frame with stmtIdx := frame.stmtIdx + 3 }],
                callerMem := callerMem, mem := mem } := by
  let ⟨locals₁, h_set1⟩ := setElem?_some_of_getElem? (.immediate (some .unit)) h_dead
  have h_get1 : MirSemantics.getElem? locals₁ k = some (.immediate (some .unit)) :=
    getElem?_setElem?_eq h_set1
  have h_set_id : MirSemantics.setElem? locals₁ k (.immediate (some .unit)) =
      some locals₁ := setElem?_same_of_getElem? h_get1
  have h_restore : MirSemantics.setElem? locals₁ k .dead = some frame.locals :=
    setElem?_setElem?_restore h_dead h_set1
  have hk_ne0 : Nat.beq k 0 = false :=
    (nat_beq_false_iff k 0).mpr (Nat.ne_of_gt hk_pos)
  let frame₁ : FrameState :=
    { frame with stmtIdx := frame.stmtIdx + 1, locals := locals₁ }
  let frame₂ : FrameState :=
    { frame₁ with stmtIdx := frame₁.stmtIdx + 1 }
  refine ⟨frame₁, frame₂, ?_, ?_, ?_, ?_⟩
  · -- Step 1: `StorageLive k`
    dsimp [evalStatementV2]
    rw [h_ty, h_dead]
    dsimp [liveUninitSlot, deallocateLocal]
    rw [h_set1]
  · -- Step 2a: `_k = ()` (`Rvalue.aggregateTuple []`)
    dsimp [evalStatementV2, placeStaticTyV2, resolvePlaceDestV2,
      evalRvalueV2, writePlaceDestV2, writePlaceV2, checkValV2,
      checkAssignCopyHazardV2, copyReprOfTyV2, layoutOfTyV2, frame₁, frame₂]
    rw [h_ty]
    dsimp [evalRvalueV2, checkAssignCopyHazardV2, writePlaceDestV2, writePlaceV2, checkValV2]
    rw [h_get1]
    dsimp
    rw [h_set_id]
    dsimp [copyReprOfTyV2]
  · -- Step 2b: `_k = const ()` (`Rvalue.use (.constant ⟨.unit, .zeroSized⟩)`)
    dsimp [evalStatementV2, placeStaticTyV2, resolvePlaceDestV2,
      evalRvalueV2, evalOperandToSlotV2, evalConstLit, MirTy.beq,
      writePlaceDestV2, writePlaceV2, checkValV2, checkAssignCopyHazardV2, frame₁, frame₂]
    rw [h_ty]
    dsimp [evalRvalueV2, evalOperandToSlotV2, evalConstLit, MirTy.beq,
      checkAssignCopyHazardV2, writePlaceDestV2, writePlaceV2, checkValV2]
    rw [h_get1]
    dsimp
    rw [h_set_id]
  · -- Step 3: `StorageDead k`
    dsimp [evalStatementV2, frame₂, frame₁]
    rw [hk_ne0, h_get1]
    dsimp [deallocateLocal]
    rw [h_restore]

/-! ## Section 3: Statement List Elision and `StmtCursorSim` -/

/-- Cursor relation tracking matching statement indices `(i, j)` in an original
statement list `stmts` and its compacted counterpart
`(elideUnitMarkerTriples k stmts).map (remapStmt k)`. -/
inductive StmtCursorSim (k : LocalId) :
    List StatementKind → Nat → Nat → Prop where
  | zero (stmts : List StatementKind) : StmtCursorSim k stmts 0 0
  | triple {s0 s1 s2 : StatementKind} {rest : List StatementKind} {i j : Nat} :
      isUnitConstMarkerTriple k s0 s1 s2 = true →
      StmtCursorSim k rest i j →
      StmtCursorSim k (s0 :: s1 :: s2 :: rest) (i + 3) j
  | step {s : StatementKind} {rest : List StatementKind} {i j : Nat} :
      (match rest with
       | s1 :: s2 :: _ => isUnitMarkerTriple k s s1 s2 = false
       | _ => True) →
      StmtCursorSim k rest i j →
      StmtCursorSim k (s :: rest) (i + 1) (j + 1)

theorem isUnitConstMarkerTriple_spec {k : LocalId}
    {s0 s1 s2 : StatementKind}
    (h : isUnitConstMarkerTriple k s0 s1 s2 = true) :
    s0 = .storageLive k ∧
    s1 = .assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩)) ∧
    s2 = .storageDead k := by
  cases s0 with
  | storageLive k0 =>
    cases s1 with
    | assign dst rv =>
      cases rv with
      | use opnd =>
        cases opnd with
        | constant c =>
          cases c with
          | mk cty clit =>
            cases cty with
            | unit =>
              cases clit with
              | zeroSized =>
                cases s2 with
                | storageDead k2 =>
                  dsimp [isUnitConstMarkerTriple] at h
                  cases dst with
                  | mk dl dp =>
                    dsimp at h
                    cases dp with
                    | nil =>
                      dsimp [List.isEmpty] at h
                      cases h0 : Nat.beq k0 k <;> rw [h0] at h
                      · cases h
                      · cases h1 : Nat.beq dl k <;> rw [h1] at h
                        · cases h
                        · cases h2 : Nat.beq k2 k <;> rw [h2] at h
                          · cases h
                          · have ek0 := (nat_beq_true_iff k0 k).mp h0
                            have edl := (nat_beq_true_iff dl k).mp h1
                            have ek2 := (nat_beq_true_iff k2 k).mp h2
                            subst ek0; subst edl; subst ek2
                            exact ⟨rfl, rfl, rfl⟩
                    | cons _ _ =>
                      dsimp [List.isEmpty] at h
                      cases hb1 : Nat.beq k0 k <;> rw [hb1] at h
                      · cases h
                      · cases hb2 : Nat.beq dl k <;> rw [hb2] at h <;> cases h
                | _ => cases h
              | _ => cases h
            | _ => cases h
        | _ => cases h
      | _ => cases h
    | _ => cases h
  | _ => cases h

theorem isUnitMarkerTriple_of_const {k : LocalId}
    {s0 s1 s2 : StatementKind}
    (h : isUnitConstMarkerTriple k s0 s1 s2 = true) :
    isUnitMarkerTriple k s0 s1 s2 = true := by
  dsimp [isUnitMarkerTriple]
  rw [h]
  cases isUnitTupleMarkerTriple k s0 s1 s2 <;> rfl

theorem elide_cons_of_not_triple {k : LocalId}
    (s : StatementKind) (rest : List StatementKind)
    (h : match rest with
         | s1 :: s2 :: _ => isUnitMarkerTriple k s s1 s2 = false
         | _ => True) :
    elideUnitMarkerTriples k (s :: rest) =
      s :: elideUnitMarkerTriples k rest := by
  cases rest with
  | nil => rfl
  | cons s1 rest1 =>
    cases rest1 with
    | nil => rfl
    | cons s2 rest2 =>
      dsimp [elideUnitMarkerTriples]
      dsimp at h
      rw [h]; rfl

theorem elide_cons_of_triple {k : LocalId}
    (s0 s1 s2 : StatementKind) (rest : List StatementKind)
    (h : isUnitConstMarkerTriple k s0 s1 s2 = true) :
    elideUnitMarkerTriples k (s0 :: s1 :: s2 :: rest) =
      elideUnitMarkerTriples k rest := by
  dsimp [elideUnitMarkerTriples]
  rw [isUnitMarkerTriple_of_const h]; rfl

theorem noTuple_cons_of_not_triple {k : LocalId}
    (s : StatementKind) (rest : List StatementKind)
    (h : match rest with
         | s1 :: s2 :: _ => isUnitMarkerTriple k s s1 s2 = false
         | _ => True)
    (hnt : stmtsHaveNoTupleMarkerTriple k (s :: rest) = true) :
    stmtsHaveNoTupleMarkerTriple k rest = true := by
  cases rest with
  | nil => rfl
  | cons s1 rest1 =>
    cases rest1 with
    | nil => rfl
    | cons s2 rest2 =>
      dsimp [stmtsHaveNoTupleMarkerTriple] at hnt
      dsimp [isUnitMarkerTriple] at h
      cases ht : isUnitTupleMarkerTriple k s s1 s2 with
      | true => rw [ht] at h; cases h
      | false =>
        rw [ht] at h
        cases hc : isUnitConstMarkerTriple k s s1 s2 with
        | true => rw [hc] at h; cases h
        | false =>
          rw [ht, hc] at hnt
          exact hnt

theorem noTuple_cons_of_triple {k : LocalId}
    (s0 s1 s2 : StatementKind) (rest : List StatementKind)
    (hnt : stmtsHaveNoTupleMarkerTriple k (s0 :: s1 :: s2 :: rest) = true)
    (hc : isUnitConstMarkerTriple k s0 s1 s2 = true) :
    stmtsHaveNoTupleMarkerTriple k rest = true := by
  dsimp [stmtsHaveNoTupleMarkerTriple] at hnt
  cases ht : isUnitTupleMarkerTriple k s0 s1 s2 with
  | true => rw [ht] at hnt; cases hnt
  | false =>
    rw [ht, hc] at hnt
    exact hnt

/-- Classification of the next instruction at cursor `(i, j)` under
`StmtCursorSim k stmts i j`: either `i` sits at the start of a 3-statement
unit-const marker triple (leaving `j` unchanged), or `i` and `j` sit at matching
non-marker statements `(s, remapStmt k s)` with `stmtMentionsLocal k s = false`,
or both cursors sit at the end of their statement lists (terminator). -/
inductive CursorStepKind (k : LocalId) (stmts : List StatementKind)
    (i j : Nat) : Prop where
  | atTriple
      (h0 : MirSemantics.getElem? stmts i = some (.storageLive k))
      (h1 : MirSemantics.getElem? stmts (i + 1) =
        some (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))))
      (h2 : MirSemantics.getElem? stmts (i + 2) = some (.storageDead k))
      (hnext : StmtCursorSim k stmts (i + 3) j)
      (hlt : i + 3 ≤ stmts.length) :
      CursorStepKind k stmts i j
  | atStmt (s : StatementKind)
      (h1 : MirSemantics.getElem? stmts i = some s)
      (h2 : MirSemantics.getElem?
        ((elideUnitMarkerTriples k stmts).map (remapStmt k)) j =
        some (remapStmt k s))
      (hno : stmtMentionsLocal k s = false)
      (hnext : StmtCursorSim k stmts (i + 1) (j + 1)) :
      CursorStepKind k stmts i j
  | atEnd
      (h1 : MirSemantics.getElem? stmts i = none)
      (hlen1 : i = stmts.length)
      (h2 : MirSemantics.getElem?
        ((elideUnitMarkerTriples k stmts).map (remapStmt k)) j = none)
      (hlen2 : j = ((elideUnitMarkerTriples k stmts).map (remapStmt k)).length) :
      CursorStepKind k stmts i j

theorem cursor_classify {k : LocalId} {stmts : List StatementKind}
    {i j : Nat}
    (hcur : StmtCursorSim k stmts i j)
    (hnt : stmtsHaveNoTupleMarkerTriple k stmts = true)
    (hiso : (elideUnitMarkerTriples k stmts).all
      (fun s => !stmtMentionsLocal k s) = true) :
    CursorStepKind k stmts i j := by
  induction hcur with
  | zero stmts =>
    cases stmts with
    | nil =>
      exact CursorStepKind.atEnd rfl rfl rfl rfl
    | cons s0 rest0 =>
      cases rest0 with
      | nil =>
        dsimp [elideUnitMarkerTriples, List.all] at hiso
        cases hm : stmtMentionsLocal k s0 with
        | true => rw [hm] at hiso; cases hiso
        | false =>
          exact CursorStepKind.atStmt s0 rfl rfl hm
            (StmtCursorSim.step trivial (StmtCursorSim.zero []))
      | cons s1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp [elideUnitMarkerTriples, List.all] at hiso
          cases hm : stmtMentionsLocal k s0 with
          | true => rw [hm] at hiso; cases hiso
          | false =>
            exact CursorStepKind.atStmt s0 rfl rfl hm
              (StmtCursorSim.step trivial (StmtCursorSim.zero [s1]))
        | cons s2 rest2 =>
          cases htri : isUnitMarkerTriple k s0 s1 s2 with
          | true =>
            dsimp [stmtsHaveNoTupleMarkerTriple] at hnt
            cases ht : isUnitTupleMarkerTriple k s0 s1 s2 with
            | true => rw [ht] at hnt; cases hnt
            | false =>
              dsimp [isUnitMarkerTriple] at htri
              rw [ht] at htri
              cases hc : isUnitConstMarkerTriple k s0 s1 s2 with
              | false => rw [hc] at htri; cases htri
              | true =>
                let ⟨e0, e1, e2⟩ := isUnitConstMarkerTriple_spec hc
                subst e0; subst e1; subst e2
                exact CursorStepKind.atTriple rfl rfl rfl
                  (StmtCursorSim.triple hc (StmtCursorSim.zero rest2))
                  (Nat.add_le_add_right (Nat.zero_le rest2.length) 3)
          | false =>
            have helide : elideUnitMarkerTriples k (s0 :: s1 :: s2 :: rest2) =
                s0 :: elideUnitMarkerTriples k (s1 :: s2 :: rest2) :=
              elide_cons_of_not_triple s0 (s1 :: s2 :: rest2) htri
            rw [helide] at hiso
            dsimp [List.all] at hiso
            cases hm : stmtMentionsLocal k s0 with
            | true => rw [hm] at hiso; cases hiso
            | false =>
              refine CursorStepKind.atStmt s0 rfl ?_ hm
                (StmtCursorSim.step htri (StmtCursorSim.zero (s1 :: s2 :: rest2)))
              rw [helide]; rfl
  | @triple s0 s1 s2 rest i j hc hsub ih =>
    have hnt' := noTuple_cons_of_triple s0 s1 s2 rest hnt hc
    have helide := elide_cons_of_triple s0 s1 s2 rest hc
    rw [helide] at hiso
    cases ih hnt' hiso with
    | atTriple h0 h1 h2 hnext hlt =>
      exact CursorStepKind.atTriple h0 h1 h2
        (StmtCursorSim.triple hc hnext)
        (Nat.add_le_add_right hlt 3)
    | atStmt s h1 h2 hno hnext =>
      refine CursorStepKind.atStmt s h1 ?_ hno (StmtCursorSim.triple hc hnext)
      rw [helide]; exact h2
    | atEnd h1 hlen1 h2 hlen2 =>
      refine CursorStepKind.atEnd h1 ?_ ?_ ?_
      · dsimp [List.length]; rw [hlen1]
      · rw [helide]; exact h2
      · rw [helide]; exact hlen2
  | @step s rest i j hnot hsub ih =>
    have hnt' := noTuple_cons_of_not_triple s rest hnot hnt
    have helide := elide_cons_of_not_triple s rest hnot
    rw [helide] at hiso
    dsimp [List.all] at hiso
    have hiso' : (elideUnitMarkerTriples k rest).all
        (fun st => !stmtMentionsLocal k st) = true := by
      cases h1 : (!stmtMentionsLocal k s) with
      | false => rw [h1] at hiso; cases hiso
      | true => rw [h1] at hiso; exact hiso
    cases ih hnt' hiso' with
    | atTriple h0 h1 h2 hnext hlt =>
      exact CursorStepKind.atTriple h0 h1 h2
        (StmtCursorSim.step hnot hnext)
        (Nat.succ_le_succ hlt)
    | atStmt st h1 h2 hno hnext =>
      refine CursorStepKind.atStmt st h1 ?_ hno (StmtCursorSim.step hnot hnext)
      rw [helide]; exact h2
    | atEnd h1 hlen1 h2 hlen2 =>
      refine CursorStepKind.atEnd h1 ?_ ?_ ?_
      · dsimp [List.length]; rw [hlen1]
      · rw [helide]; exact h2
      · rw [helide]; dsimp [List.map, List.length]; rw [hlen2]

/-! ## Section 4: Static Predicate Preservation Under `compactBodyUnitLocal` -/

theorem hasStorageAnnotation_stmts_ne {k idx : LocalId}
    (hne : idx ≠ k) (stmts : List StatementKind)
    (hnt : stmtsHaveNoTupleMarkerTriple k stmts = true)
    (hiso : (elideUnitMarkerTriples k stmts).all
      (fun s => !stmtMentionsLocal k s) = true) :
    ((elideUnitMarkerTriples k stmts).map (remapStmt k)).any
      (stmtHasStorageMarker (remapLocalId k idx)) =
    stmts.any (stmtHasStorageMarker idx) := by
  induction stmts using elideUnitMarkerTriples.induct k with
  | case1 s0 s1 s2 rest htri ih =>
    have hnt_t : isUnitTupleMarkerTriple k s0 s1 s2 = false := by
      dsimp [stmtsHaveNoTupleMarkerTriple] at hnt
      cases ht : isUnitTupleMarkerTriple k s0 s1 s2 with
      | true => rw [ht] at hnt; cases hnt
      | false => rfl
    have hc : isUnitConstMarkerTriple k s0 s1 s2 = true := by
      dsimp [isUnitMarkerTriple] at htri
      rw [hnt_t] at htri
      exact htri
    have hnt' := noTuple_cons_of_triple s0 s1 s2 rest hnt hc
    have helide := elide_cons_of_triple s0 s1 s2 rest hc
    rw [helide] at hiso
    rw [helide]
    let ⟨e0, e1, e2⟩ := isUnitConstMarkerTriple_spec hc
    subst e0; subst e1; subst e2
    have hne_b : Nat.beq k idx = false :=
      (nat_beq_false_iff k idx).mpr (Ne.symm hne)
    dsimp [List.any, stmtHasStorageMarker]
    rw [hne_b]
    exact ih hnt' hiso
  | case2 s0 s1 s2 rest hntri ih =>
    have hntri' : isUnitMarkerTriple k s0 s1 s2 = false := bool_eq_false_of_ne_true hntri
    have hnt' := noTuple_cons_of_not_triple s0 (s1 :: s2 :: rest) hntri' hnt
    have helide := elide_cons_of_not_triple s0 (s1 :: s2 :: rest) hntri'
    rw [helide] at hiso
    rw [helide]
    dsimp [List.all] at hiso
    cases hm0 : stmtMentionsLocal k s0 with
    | true => rw [hm0] at hiso; cases hiso
    | false =>
      rw [hm0] at hiso
      dsimp [List.map, List.any]
      have hhead : stmtHasStorageMarker (remapLocalId k idx) (remapStmt k s0) =
          stmtHasStorageMarker idx s0 := by
        cases s0 with
        | storageLive id | storageDead id =>
          dsimp [stmtMentionsLocal] at hm0
          have hid_ne : id ≠ k := (nat_beq_false_iff id k).mp hm0
          dsimp [remapStmt, stmtHasStorageMarker]
          cases heq : Nat.beq id idx with
          | true =>
            have e := (nat_beq_true_iff id idx).mp heq
            subst e
            exact Nat.beq_refl _
          | false =>
            have hne' := (nat_beq_false_iff id idx).mp heq
            exact (nat_beq_false_iff _ _).mpr
              (fun h => hne' (remapLocalId_inj hid_ne hne h))
        | assign _ _ | nop | placeMention _ | unsupported => rfl
      rw [hhead, ih hnt' hiso]; rfl
  | case3 stmts hshort =>
    cases stmts with
    | nil => rfl
    | cons s0 rest0 =>
      cases rest0 with
      | nil =>
        dsimp [elideUnitMarkerTriples, List.all] at hiso
        cases hm0 : stmtMentionsLocal k s0 with
        | true => rw [hm0] at hiso; cases hiso
        | false =>
          dsimp [elideUnitMarkerTriples, List.map, List.any]
          have hhead : stmtHasStorageMarker (remapLocalId k idx) (remapStmt k s0) =
              stmtHasStorageMarker idx s0 := by
            cases s0 with
            | storageLive id | storageDead id =>
              dsimp [stmtMentionsLocal] at hm0
              have hid_ne : id ≠ k := (nat_beq_false_iff id k).mp hm0
              dsimp [remapStmt, stmtHasStorageMarker]
              cases heq : Nat.beq id idx with
              | true =>
                have e := (nat_beq_true_iff id idx).mp heq
                subst e
                exact Nat.beq_refl _
              | false =>
                have hne' := (nat_beq_false_iff id idx).mp heq
                exact (nat_beq_false_iff _ _).mpr
                  (fun h => hne' (remapLocalId_inj hid_ne hne h))
            | assign _ _ | nop | placeMention _ | unsupported => rfl
          rw [hhead]
      | cons s1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp [elideUnitMarkerTriples, List.all] at hiso
          cases hm0 : stmtMentionsLocal k s0 with
          | true => rw [hm0] at hiso; cases hiso
          | false =>
            rw [hm0] at hiso
            cases hm1 : stmtMentionsLocal k s1 with
            | true => rw [hm1] at hiso; cases hiso
            | false =>
              dsimp [elideUnitMarkerTriples, List.map, List.any]
              have mkH : ∀ s, stmtMentionsLocal k s = false →
                  stmtHasStorageMarker (remapLocalId k idx) (remapStmt k s) =
                    stmtHasStorageMarker idx s := by
                intro s hms
                cases s with
                | storageLive id | storageDead id =>
                  dsimp [stmtMentionsLocal] at hms
                  have hid_ne : id ≠ k := (nat_beq_false_iff id k).mp hms
                  dsimp [remapStmt, stmtHasStorageMarker]
                  cases heq : Nat.beq id idx with
                  | true =>
                    have e := (nat_beq_true_iff id idx).mp heq
                    subst e
                    exact Nat.beq_refl _
                  | false =>
                    have hne' := (nat_beq_false_iff id idx).mp heq
                    exact (nat_beq_false_iff _ _).mpr
                      (fun h => hne' (remapLocalId_inj hid_ne hne h))
                | assign _ _ | nop | placeMention _ | unsupported => rfl
              rw [mkH s0 hm0, mkH s1 hm1]
        | cons s2 rest2 =>
          exact False.elim (hshort s0 s1 s2 rest2 rfl)

theorem isolation_parts {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    body.argumentCount < k ∧
    MirSemantics.getElem? body.locals k = some .unit ∧
    ∀ bb, bb ∈ body.basicBlocks →
      (elideUnitMarkerTriples k bb.statements).all
        (fun s => !stmtMentionsLocal k s) = true ∧
      terminatorMentionsLocalV2 k bb.terminator = false := by
  dsimp [isIsolatedUnitMarkerLocal] at hiso
  cases hlt : Nat.blt body.argumentCount k with
  | false => rw [hlt] at hiso; cases hiso
  | true =>
    rw [hlt] at hiso
    cases hty : MirSemantics.getElem? body.locals k with
    | none => rw [hty] at hiso; cases hiso
    | some ty =>
      rw [hty] at hiso
      cases ty with
      | unit =>
        dsimp at hiso
        refine ⟨(nat_blt_true_iff _ _).mp hlt, rfl, ?_⟩
        intro bb hbb
        have hbb_ok := (list_all_iff body.basicBlocks _).mp hiso bb hbb
        cases h1 : (elideUnitMarkerTriples k bb.statements).all
            (fun s => !stmtMentionsLocal k s) with
        | false => rw [h1] at hbb_ok; cases hbb_ok
        | true =>
          rw [h1] at hbb_ok
          cases h2 : terminatorMentionsLocalV2 k bb.terminator with
          | true => rw [h2] at hbb_ok; cases hbb_ok
          | false => exact ⟨rfl, rfl⟩
      | _ => cases hiso

theorem hasStorageAnnotation_compact_ne {body : Body} {k idx : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (hne : idx ≠ k) :
    hasStorageAnnotation (compactBodyUnitLocal body k) (remapLocalId k idx) =
      hasStorageAnnotation body idx := by
  let ⟨_, _, hbbs⟩ := isolation_parts hiso
  dsimp [hasStorageAnnotation, compactBodyUnitLocal]
  apply list_any_map_eq
  intro bb hbb
  have hbb_nt := (list_all_iff body.basicBlocks _).mp hnt bb hbb
  have hbb_iso := (hbbs bb hbb).1
  exact hasStorageAnnotation_stmts_ne hne bb.statements hbb_nt hbb_iso

theorem initLocalsLoop_removeAt (body : Body) (k : LocalId)
    (args : List Val)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    ∀ (idx : Nat) (tys : List MirTy),
      (∀ i, idx ≤ i → i ≠ k →
        hasStorageAnnotation (compactBodyUnitLocal body k)
          (remapLocalId k i) = hasStorageAnnotation body i) →
      (idx ≤ k →
        removeAt (k - idx) (initLocalsLoop body args idx tys) =
          initLocalsLoop (compactBodyUnitLocal body k) args idx
            (removeAt (k - idx) tys)) ∧
      (k < idx →
        initLocalsLoop body args idx tys =
          initLocalsLoop (compactBodyUnitLocal body k) args (idx - 1) tys) := by
  let ⟨harg_lt, _, _⟩ := isolation_parts hiso
  intro idx tys
  induction tys generalizing idx with
  | nil =>
    intro _
    exact ⟨fun _ => by dsimp [initLocalsLoop]; cases (k - idx) <;> rfl, fun _ => rfl⟩
  | cons ty rest ih =>
    intro hstor
    constructor
    · intro hle
      cases Nat.eq_or_lt_of_le hle with
      | inl heq =>
        subst heq
        rw [Nat.sub_self]
        dsimp [initLocalsLoop, removeAt]
        have hrec := (ih (idx + 1) (fun i hi hne =>
          hstor i (Nat.le_of_succ_le hi) hne)).2 (Nat.lt_succ_self idx)
        have hsub : idx + 1 - 1 = idx := Nat.add_sub_cancel idx 1
        rw [hsub] at hrec
        exact hrec
      | inr hlt =>
        have hsub_pos : 0 < k - idx := Nat.sub_pos_of_lt hlt
        have hsub_eq : k - idx = (k - (idx + 1)) + 1 := by
          have h1 : k - (idx + 1) = (k - idx) - 1 := Nat.sub_sub k idx 1
          rw [h1]
          exact Eq.symm (Nat.sub_add_cancel hsub_pos)
        rw [hsub_eq]
        dsimp [initLocalsLoop, removeAt]
        have hslot :
            (if Nat.beq idx 0 then liveUninitSlot ty
             else if Nat.ble idx body.argumentCount then
               match MirSemantics.getElem? args (idx - 1) with
               | some v => .immediate (some v)
               | none => .dead
             else if hasStorageAnnotation body idx then .dead
             else liveUninitSlot ty) =
            (if Nat.beq idx 0 then liveUninitSlot ty
             else if Nat.ble idx (compactBodyUnitLocal body k).argumentCount then
               match MirSemantics.getElem? args (idx - 1) with
               | some v => .immediate (some v)
               | none => .dead
             else if hasStorageAnnotation (compactBodyUnitLocal body k) idx then .dead
             else liveUninitSlot ty) := by
          have hne : idx ≠ k := Nat.ne_of_lt hlt
          have hst := hstor idx (Nat.le_refl idx) hne
          rw [remapLocalId_of_lt hlt] at hst
          have harg_eq : (compactBodyUnitLocal body k).argumentCount = body.argumentCount := rfl
          rw [harg_eq, hst]
        have hrec := (ih (idx + 1) (fun i hi hne =>
          hstor i (Nat.le_of_succ_le hi) hne)).1 (Nat.succ_le_of_lt hlt)
        exact congr (congrArg List.cons hslot) hrec
    · intro hgt
      dsimp [initLocalsLoop]
      have hidx_ne0 : Nat.beq idx 0 = false :=
        (nat_beq_false_iff idx 0).mpr (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le k) hgt))
      have hidx1_ne0 : Nat.beq (idx - 1) 0 = false := by
        have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le body.argumentCount) harg_lt
        have hge : k ≤ idx - 1 := Nat.le_sub_of_add_le hgt
        exact (nat_beq_false_iff (idx - 1) 0).mpr
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le hk_pos hge))
      have hidx_gt_arg : Nat.ble idx body.argumentCount = false := by
        have h : body.argumentCount < idx := Nat.lt_trans harg_lt hgt
        cases hb : Nat.ble idx body.argumentCount with
        | false => rfl
        | true =>
          exact False.elim (Nat.not_lt_of_ge ((nat_ble_true_iff _ _).mp hb) h)
      have hidx1_gt_arg : Nat.ble (idx - 1)
          (compactBodyUnitLocal body k).argumentCount = false := by
        dsimp [compactBodyUnitLocal]
        have h : body.argumentCount < idx - 1 :=
          Nat.lt_of_lt_of_le harg_lt (Nat.le_sub_of_add_le hgt)
        cases hb : Nat.ble (idx - 1) body.argumentCount with
        | false => rfl
        | true =>
          exact False.elim (Nat.not_lt_of_ge ((nat_ble_true_iff _ _).mp hb) h)
      have hst := hstor idx (Nat.le_refl idx) (Nat.ne_of_gt hgt)
      rw [remapLocalId_of_gt hgt] at hst
      rw [hidx_ne0, hidx1_ne0, hidx_gt_arg, hidx1_gt_arg, hst]
      have hrec := (ih (idx + 1) (fun i hi hne =>
        hstor i (Nat.le_of_succ_le hi) hne)).2 (Nat.lt_succ_of_lt hgt)
      have hsub : idx + 1 - 1 = (idx - 1) + 1 := by
        have h1 : idx + 1 - 1 = idx := Nat.add_sub_cancel idx 1
        have h2 : idx - 1 + 1 = idx :=
          Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le k) hgt)
        rw [h1, h2]
      rw [hsub] at hrec
      exact congrArg (List.cons _) hrec

theorem initLocalsLoop_getElem?_k (body : Body) (k : LocalId)
    (args : List Val)
    (harg_lt : body.argumentCount < k) :
    ∀ (idx : Nat) (tys : List MirTy),
      idx ≤ k →
      MirSemantics.getElem? tys (k - idx) = some .unit →
      MirSemantics.getElem? (initLocalsLoop body args idx tys) (k - idx) =
        some (if hasStorageAnnotation body k then .dead
              else .immediate (some .unit)) := by
  intro idx tys
  induction tys generalizing idx with
  | nil => intro _ h; cases h
  | cons ty rest ih =>
    intro hle hty
    cases Nat.eq_or_lt_of_le hle with
    | inl heq =>
      subst heq
      rw [Nat.sub_self] at hty
      rw [Nat.sub_self]
      dsimp [MirSemantics.getElem?] at hty
      injection hty with h_ty
      subst h_ty
      dsimp [initLocalsLoop, MirSemantics.getElem?, liveUninitSlot]
      have hk_ne0 : Nat.beq idx 0 = false :=
        (nat_beq_false_iff idx 0).mpr
          (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le body.argumentCount) harg_lt))
      have hk_gt_arg : Nat.ble idx body.argumentCount = false := by
        cases hb : Nat.ble idx body.argumentCount with
        | false => rfl
        | true =>
          exact False.elim (Nat.not_lt_of_ge ((nat_ble_true_iff _ _).mp hb) harg_lt)
      rw [hk_ne0, hk_gt_arg]
      rfl
    | inr hlt =>
      have hsub_pos : 0 < k - idx := Nat.sub_pos_of_lt hlt
      have hsub_eq : k - idx = (k - (idx + 1)) + 1 := by
        have h1 : k - (idx + 1) = (k - idx) - 1 := Nat.sub_sub k idx 1
        rw [h1]
        exact Eq.symm (Nat.sub_add_cancel hsub_pos)
      rw [hsub_eq] at hty
      rw [hsub_eq]
      dsimp [initLocalsLoop, MirSemantics.getElem?] at hty
      dsimp [initLocalsLoop, MirSemantics.getElem?]
      exact ih (idx + 1) (Nat.succ_le_of_lt hlt) hty

/-! ### Static Admission Checkers Under `compactBodyUnitLocal` -/

theorem storageAnnotationsInBounds_stmts_eq {k len : Nat}
    (hk_lt : k < len) (stmts : List StatementKind)
    (hnt : stmtsHaveNoTupleMarkerTriple k stmts = true)
    (hiso : (elideUnitMarkerTriples k stmts).all
      (fun s => !stmtMentionsLocal k s) = true) :
    ((elideUnitMarkerTriples k stmts).map (remapStmt k)).all (fun stmt =>
      match stmt with
      | .storageLive id | .storageDead id => Nat.blt id (len - 1)
      | _ => true) =
    stmts.all (fun stmt =>
      match stmt with
      | .storageLive id | .storageDead id => Nat.blt id len
      | _ => true) := by
  have hk_blt : Nat.blt k len = true := (nat_blt_true_iff k len).mpr hk_lt
  have mkStmt : ∀ s, stmtMentionsLocal k s = false →
      (match remapStmt k s with
       | .storageLive id | .storageDead id => Nat.blt id (len - 1)
       | _ => true) =
      (match s with
       | .storageLive id | .storageDead id => Nat.blt id len
       | _ => true) := by
    intro s hms
    cases s with
    | storageLive id | storageDead id =>
      dsimp [stmtMentionsLocal] at hms
      have hid_ne : id ≠ k := (nat_beq_false_iff id k).mp hms
      dsimp [remapStmt]
      cases Nat.lt_or_ge id k with
      | inl hlt =>
        rw [remapLocalId_of_lt hlt]
        have h1 : id < len - 1 := Nat.lt_of_lt_of_le hlt (Nat.le_sub_of_add_le hk_lt)
        have h2 : id < len := Nat.lt_trans hlt hk_lt
        rw [(nat_blt_true_iff id (len - 1)).mpr h1, (nat_blt_true_iff id len).mpr h2]
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq => exact False.elim (hid_ne (Eq.symm heq))
        | inr hgt =>
          rw [remapLocalId_of_gt hgt]
          have hpos_id : 0 < id := Nat.lt_of_le_of_lt (Nat.zero_le k) hgt
          have hpos_len : 0 < len := Nat.lt_of_le_of_lt (Nat.zero_le k) hk_lt
          cases h1 : Nat.blt (id - 1) (len - 1) with
          | true =>
            have hlt1 := (nat_blt_true_iff _ _).mp h1
            have hlt2 : id < len := by
              have h_add := Nat.add_lt_add_right hlt1 1
              rw [Nat.sub_add_cancel hpos_id, Nat.sub_add_cancel hpos_len] at h_add
              exact h_add
            rw [(nat_blt_true_iff id len).mpr hlt2]
          | false =>
            have hge1 := (nat_blt_false_iff _ _).mp h1
            have hge2 : len ≤ id := by
              have h_add := Nat.add_le_add_right hge1 1
              rw [Nat.sub_add_cancel hpos_id, Nat.sub_add_cancel hpos_len] at h_add
              exact h_add
            rw [(nat_blt_false_iff id len).mpr hge2]
    | assign _ _ | nop | placeMention _ | unsupported => rfl
  induction stmts using elideUnitMarkerTriples.induct k with
  | case1 s0 s1 s2 rest htri ih =>
    have hnt_t : isUnitTupleMarkerTriple k s0 s1 s2 = false := by
      dsimp [stmtsHaveNoTupleMarkerTriple] at hnt
      cases ht : isUnitTupleMarkerTriple k s0 s1 s2 with
      | true => rw [ht] at hnt; cases hnt
      | false => rfl
    have hc : isUnitConstMarkerTriple k s0 s1 s2 = true := by
      dsimp [isUnitMarkerTriple] at htri
      rw [hnt_t] at htri
      exact htri
    have hnt' := noTuple_cons_of_triple s0 s1 s2 rest hnt hc
    have helide := elide_cons_of_triple s0 s1 s2 rest hc
    rw [helide] at hiso
    rw [helide]
    let ⟨e0, e1, e2⟩ := isUnitConstMarkerTriple_spec hc
    subst e0; subst e1; subst e2
    dsimp [List.all]
    rw [hk_blt]
    exact ih hnt' hiso
  | case2 s0 s1 s2 rest hntri ih =>
    have hntri' : isUnitMarkerTriple k s0 s1 s2 = false := bool_eq_false_of_ne_true hntri
    have hnt' := noTuple_cons_of_not_triple s0 (s1 :: s2 :: rest) hntri' hnt
    have helide := elide_cons_of_not_triple s0 (s1 :: s2 :: rest) hntri'
    rw [helide] at hiso
    rw [helide]
    dsimp [List.all] at hiso
    cases hm0 : stmtMentionsLocal k s0 with
    | true => rw [hm0] at hiso; cases hiso
    | false =>
      rw [hm0] at hiso
      dsimp [List.map, List.all]
      rw [mkStmt s0 hm0, ih hnt' hiso]; rfl
  | case3 stmts hshort =>
    cases stmts with
    | nil => rfl
    | cons s0 rest0 =>
      cases rest0 with
      | nil =>
        dsimp [elideUnitMarkerTriples, List.all] at hiso
        cases hm0 : stmtMentionsLocal k s0 with
        | true => rw [hm0] at hiso; cases hiso
        | false =>
          dsimp [elideUnitMarkerTriples, List.map, List.all]
          rw [mkStmt s0 hm0]
      | cons s1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp [elideUnitMarkerTriples, List.all] at hiso
          cases hm0 : stmtMentionsLocal k s0 with
          | true => rw [hm0] at hiso; cases hiso
          | false =>
            rw [hm0] at hiso
            cases hm1 : stmtMentionsLocal k s1 with
            | true => rw [hm1] at hiso; cases hiso
            | false =>
              dsimp [elideUnitMarkerTriples, List.map, List.all]
              rw [mkStmt s0 hm0, mkStmt s1 hm1]
        | cons s2 rest2 =>
          exact False.elim (hshort s0 s1 s2 rest2 rfl)

theorem storageAnnotationsInBounds_compact {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    storageAnnotationsInBounds (compactBodyUnitLocal body k) =
      storageAnnotationsInBounds body := by
  let ⟨_, hty, hbbs⟩ := isolation_parts hiso
  have hk_lt : k < body.locals.length := getElem?_lt_of_some hty
  have hlen : (removeAt k body.locals).length = body.locals.length - 1 := by
    have h := removeAt_length body.locals k hk_lt
    have h1 := congrArg (fun n => n - 1) h
    dsimp at h1
    exact h1
  dsimp [storageAnnotationsInBounds, compactBodyUnitLocal]
  rw [hlen]
  apply list_all_map_eq
  intro bb hbb
  exact storageAnnotationsInBounds_stmts_eq hk_lt bb.statements
    ((list_all_iff body.basicBlocks _).mp hnt bb hbb) (hbbs bb hbb).1

theorem stmts_all_elide_remap {k : LocalId}
    (p1 p2 : StatementKind → Bool)
    (stmts : List StatementKind)
    (hnt : stmtsHaveNoTupleMarkerTriple k stmts = true)
    (hiso : (elideUnitMarkerTriples k stmts).all
      (fun s => !stmtMentionsLocal k s) = true)
    (htri_ok : p1 (.storageLive k) = true ∧
      p1 (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))) = true ∧
      p1 (.storageDead k) = true)
    (hstep : ∀ s, stmtMentionsLocal k s = false → p2 (remapStmt k s) = p1 s) :
    ((elideUnitMarkerTriples k stmts).map (remapStmt k)).all p2 =
      stmts.all p1 := by
  induction stmts using elideUnitMarkerTriples.induct k with
  | case1 s0 s1 s2 rest htri ih =>
    have hnt_t : isUnitTupleMarkerTriple k s0 s1 s2 = false := by
      dsimp [stmtsHaveNoTupleMarkerTriple] at hnt
      cases ht : isUnitTupleMarkerTriple k s0 s1 s2 with
      | true => rw [ht] at hnt; cases hnt
      | false => rfl
    have hc : isUnitConstMarkerTriple k s0 s1 s2 = true := by
      dsimp [isUnitMarkerTriple] at htri
      rw [hnt_t] at htri
      exact htri
    have hnt' := noTuple_cons_of_triple s0 s1 s2 rest hnt hc
    have helide := elide_cons_of_triple s0 s1 s2 rest hc
    rw [helide] at hiso
    rw [helide]
    let ⟨e0, e1, e2⟩ := isUnitConstMarkerTriple_spec hc
    subst e0; subst e1; subst e2
    dsimp [List.all]
    rw [htri_ok.1, htri_ok.2.1, htri_ok.2.2]
    exact ih hnt' hiso
  | case2 s0 s1 s2 rest hntri ih =>
    have hntri' : isUnitMarkerTriple k s0 s1 s2 = false := bool_eq_false_of_ne_true hntri
    have hnt' := noTuple_cons_of_not_triple s0 (s1 :: s2 :: rest) hntri' hnt
    have helide := elide_cons_of_not_triple s0 (s1 :: s2 :: rest) hntri'
    rw [helide] at hiso
    rw [helide]
    dsimp [List.all] at hiso
    cases hm0 : stmtMentionsLocal k s0 with
    | true => rw [hm0] at hiso; cases hiso
    | false =>
      rw [hm0] at hiso
      dsimp [List.map, List.all]
      rw [hstep s0 hm0, ih hnt' hiso]; rfl
  | case3 stmts hshort =>
    cases stmts with
    | nil => rfl
    | cons s0 rest0 =>
      cases rest0 with
      | nil =>
        dsimp [elideUnitMarkerTriples, List.all] at hiso
        cases hm0 : stmtMentionsLocal k s0 with
        | true => rw [hm0] at hiso; cases hiso
        | false =>
          dsimp [elideUnitMarkerTriples, List.map, List.all]
          rw [hstep s0 hm0]
      | cons s1 rest1 =>
        cases rest1 with
        | nil =>
          dsimp [elideUnitMarkerTriples, List.all] at hiso
          cases hm0 : stmtMentionsLocal k s0 with
          | true => rw [hm0] at hiso; cases hiso
          | false =>
            rw [hm0] at hiso
            cases hm1 : stmtMentionsLocal k s1 with
            | true => rw [hm1] at hiso; cases hiso
            | false =>
              dsimp [elideUnitMarkerTriples, List.map, List.all]
              rw [hstep s0 hm0, hstep s1 hm1]
        | cons s2 rest2 =>
          exact False.elim (hshort s0 s1 s2 rest2 rfl)

theorem place_localId_ne {k : LocalId} {p : Place}
    (h : placeMentionsLocalV2 k p = false) : p.localId ≠ k := by
  dsimp [placeMentionsLocalV2] at h
  cases hb : Nat.beq p.localId k with
  | true => rw [hb] at h; cases h
  | false => exact (nat_beq_false_iff p.localId k).mp hb

theorem remapPlace_localId (k : LocalId) (p : Place) :
    (remapPlace k p).localId = remapLocalId k p.localId := rfl

theorem remapPlace_projection_isEmpty (k : LocalId) (p : Place) :
    (remapPlace k p).projection.isEmpty = p.projection.isEmpty := by
  cases p with
  | mk lid proj =>
    cases proj <;> rfl

theorem operandTy?_remap {locals : List MirTy} {k : LocalId}
    {opnd : Operand} (hno : operandMentionsLocalV2 k opnd = false) :
    operandTy? (removeAt k locals) (remapOperand k opnd) =
      operandTy? locals opnd := by
  cases opnd with
  | copy p | move p =>
    dsimp [operandMentionsLocalV2] at hno
    dsimp [remapOperand, operandTy?]
    rw [remapPlace_projection_isEmpty, remapPlace_localId,
      getElem?_removeAt_remap locals k p.localId (place_localId_ne hno)]
  | constant c => rfl

theorem localOperandMatchesTy_remap {locals : List MirTy} {k : LocalId}
    {opnd : Operand} {ty : MirTy}
    (hno : operandMentionsLocalV2 k opnd = false) :
    localOperandMatchesTy (removeAt k locals) (remapOperand k opnd) ty =
      localOperandMatchesTy locals opnd ty := by
  cases opnd with
  | copy p | move p =>
    dsimp [operandMentionsLocalV2] at hno
    dsimp [remapOperand, localOperandMatchesTy]
    rw [remapPlace_projection_isEmpty, remapPlace_localId,
      getElem?_removeAt_remap locals k p.localId (place_localId_ne hno)]
  | constant c => rfl

theorem discriminantTypesValid_compact {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    discriminantTypesValid (compactBodyUnitLocal body k) =
      discriminantTypesValid body := by
  let ⟨_, _, hbbs⟩ := isolation_parts hiso
  dsimp [discriminantTypesValid, compactBodyUnitLocal]
  apply list_all_map_eq
  intro bb hbb
  apply stmts_all_elide_remap _ _ bb.statements
    ((list_all_iff body.basicBlocks _).mp hnt bb hbb) (hbbs bb hbb).1
  · exact ⟨rfl, rfl, rfl⟩
  · intro s hms
    cases s with
    | assign dst rv =>
      dsimp [stmtMentionsLocal] at hms
      cases h1 : placeMentionsLocalV2 k dst with
      | true => rw [h1] at hms; cases hms
      | false =>
        rw [h1] at hms
        cases rv with
        | discriminant src =>
          dsimp [rvalueMentionsLocalV2] at hms
          dsimp [remapStmt, remapRvalue]
          rw [remapPlace_projection_isEmpty, remapPlace_projection_isEmpty,
            remapPlace_localId, remapPlace_localId,
            getElem?_removeAt_remap body.locals k src.localId (place_localId_ne hms),
            getElem?_removeAt_remap body.locals k dst.localId (place_localId_ne h1)]
        | _ => rfl
    | storageLive _ | storageDead _ | nop | placeMention _ | unsupported => rfl

theorem castTypesValid_compact {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    castTypesValid (compactBodyUnitLocal body k) = castTypesValid body := by
  let ⟨_, _, hbbs⟩ := isolation_parts hiso
  dsimp [castTypesValid, compactBodyUnitLocal]
  apply list_all_map_eq
  intro bb hbb
  apply stmts_all_elide_remap _ _ bb.statements
    ((list_all_iff body.basicBlocks _).mp hnt bb hbb) (hbbs bb hbb).1
  · exact ⟨rfl, rfl, rfl⟩
  · intro s hms
    cases s with
    | assign dst rv =>
      dsimp [stmtMentionsLocal] at hms
      cases h1 : placeMentionsLocalV2 k dst with
      | true => rw [h1] at hms; cases hms
      | false =>
        cases rv with
        | cast kind opnd castTy =>
          cases kind with
          | intToInt =>
            dsimp [remapStmt, remapRvalue]
            rw [remapPlace_projection_isEmpty, remapPlace_localId,
              getElem?_removeAt_remap body.locals k dst.localId (place_localId_ne h1)]
          | _ => rfl
        | _ => rfl
    | storageLive _ | storageDead _ | nop | placeMention _ | unsupported => rfl

theorem assertConditionTypesValid_compact {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    assertConditionTypesValid (compactBodyUnitLocal body k) =
      assertConditionTypesValid body := by
  let ⟨_, _, hbbs⟩ := isolation_parts hiso
  dsimp [assertConditionTypesValid, compactBodyUnitLocal]
  apply list_all_map_eq
  intro bb hbb
  have ht := (hbbs bb hbb).2
  cases hterm : bb.terminator with
  | assert cond expected msg tgt unwind =>
    rw [hterm] at ht
    dsimp [terminatorMentionsLocalV2] at ht
    dsimp [remapTerminator]
    cases cond with
    | copy p | move p =>
      dsimp [operandMentionsLocalV2] at ht
      dsimp [remapOperand]
      rw [remapPlace_projection_isEmpty, remapPlace_localId,
        getElem?_removeAt_remap body.locals k p.localId (place_localId_ne ht)]
    | constant c => rfl
  | _ => rfl

theorem assignTypesValid_compact {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    assignTypesValid (compactBodyUnitLocal body k) =
      assignTypesValid body := by
  let ⟨_, hty, hbbs⟩ := isolation_parts hiso
  dsimp [assignTypesValid, compactBodyUnitLocal]
  apply list_all_map_eq
  intro bb hbb
  apply stmts_all_elide_remap _ _ bb.statements
    ((list_all_iff body.basicBlocks _).mp hnt bb hbb) (hbbs bb hbb).1
  · refine ⟨rfl, ?_, rfl⟩
    dsimp [List.isEmpty, localOperandMatchesTy, MirTy.beq]
    rw [hty]
  · intro s hms
    cases s with
    | assign dst rv =>
      dsimp [stmtMentionsLocal] at hms
      cases h1 : placeMentionsLocalV2 k dst with
      | true => rw [h1] at hms; cases hms
      | false =>
        rw [h1] at hms
        dsimp [remapStmt, remapRvalue]
        rw [remapPlace_projection_isEmpty, remapPlace_localId,
          getElem?_removeAt_remap body.locals k dst.localId (place_localId_ne h1)]
        cases rv with
        | use opnd =>
          dsimp [rvalueMentionsLocalV2] at hms
          dsimp [remapRvalue]
          cases MirSemantics.getElem? body.locals dst.localId with
          | none => rfl
          | some dstTy =>
            cases dst.projection.isEmpty with
            | false => rfl
            | true => exact localOperandMatchesTy_remap hms
        | binaryOp op lhs rhs =>
          dsimp [rvalueMentionsLocalV2] at hms
          cases hl : operandMentionsLocalV2 k lhs with
          | true => rw [hl] at hms; cases hms
          | false =>
            rw [hl] at hms
            dsimp [remapRvalue]
            cases MirSemantics.getElem? body.locals dst.localId with
            | none => rfl
            | some dstTy =>
              cases dst.projection.isEmpty with
              | false => rfl
              | true =>
                dsimp
                rw [localOperandMatchesTy_remap hl, operandTy?_remap hl]
                cases operandTy? body.locals lhs with
                | none => rfl
                | some lTy => dsimp; rw [localOperandMatchesTy_remap hms]
        | unaryOp op opnd =>
          dsimp [rvalueMentionsLocalV2] at hms
          dsimp [remapRvalue]
          cases MirSemantics.getElem? body.locals dst.localId with
          | none => rfl
          | some dstTy =>
            cases dst.projection.isEmpty with
            | false => rfl
            | true =>
              dsimp
              rw [localOperandMatchesTy_remap hms]
        | _ => rfl
    | storageLive _ | storageDead _ | nop | placeMention _ | unsupported => rfl

theorem natListContains_remap {k : LocalId} {x : LocalId}
    {seen : List LocalId}
    (hx : x ≠ k) (hseen : ∀ y, y ∈ seen → y ≠ k) :
    natListContains (remapLocalId k x) (seen.map (remapLocalId k)) =
      natListContains x seen := by
  induction seen with
  | nil => rfl
  | cons y rest ih =>
    dsimp [List.map, natListContains]
    have hy : y ≠ k := hseen y (List.Mem.head rest)
    have hhead : Nat.beq (remapLocalId k x) (remapLocalId k y) = Nat.beq x y := by
      cases heq : Nat.beq x y with
      | true =>
        have e := (nat_beq_true_iff x y).mp heq
        subst e
        exact Nat.beq_refl _
      | false =>
        have hne := (nat_beq_false_iff x y).mp heq
        exact (nat_beq_false_iff _ _).mpr
          (fun h => hne (remapLocalId_inj hx hy h))
    rw [hhead, ih (fun z hz => hseen z (List.Mem.tail y hz))]

theorem movePlaceList_map_remap (k : LocalId) (args : List Operand) :
    movePlaceList (args.map (remapOperand k)) =
      (movePlaceList args).map (remapPlace k) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | copy p => exact ih
    | move p =>
      dsimp [List.map, movePlaceList, remapOperand]
      exact congrArg (List.cons (remapPlace k p)) ih
    | constant c => exact ih

theorem placesDisjointAux_remap {k : LocalId}
    (seen : List LocalId) (ps : List Place)
    (hseen : ∀ y, y ∈ seen → y ≠ k)
    (hps : ∀ p, p ∈ ps → placeMentionsLocalV2 k p = false) :
    placesDisjointAux (seen.map (remapLocalId k)) (ps.map (remapPlace k)) =
      placesDisjointAux seen ps := by
  induction ps generalizing seen with
  | nil => rfl
  | cons p rest ih =>
    dsimp [List.map, placesDisjointAux]
    have hp_no : placeMentionsLocalV2 k p = false := hps p (List.Mem.head rest)
    have hp_ne : p.localId ≠ k := place_localId_ne hp_no
    rw [remapPlace_projection_isEmpty, remapPlace_localId, natListContains_remap hp_ne hseen]
    cases hcond : (!p.projection.isEmpty || natListContains p.localId seen) with
    | true => rfl
    | false =>
      have hseen' : ∀ y, y ∈ (p.localId :: seen) → y ≠ k := by
        intro y hy
        cases hy with
        | head => exact hp_ne
        | tail _ hm => exact hseen y hm
      exact ih (p.localId :: seen) hseen'
        (fun q hq => hps q (List.Mem.tail p hq))

theorem movePlaceList_no_mention {k : LocalId} {args : List Operand}
    (hno : operandListMentionsLocalV2 k args = false) :
    ∀ p, p ∈ movePlaceList args → placeMentionsLocalV2 k p = false := by
  induction args with
  | nil => intro _ hp; cases hp
  | cons a rest ih =>
    dsimp [operandListMentionsLocalV2] at hno
    cases ha : operandMentionsLocalV2 k a with
    | true => rw [ha] at hno; cases hno
    | false =>
      rw [ha] at hno
      intro p hp
      cases a with
      | copy _ => exact ih hno p hp
      | constant _ => exact ih hno p hp
      | move q =>
        dsimp [movePlaceList] at hp
        cases hp with
        | head => exact ha
        | tail _ hmem => exact ih hno p hmem

theorem moveDefinitelyDisjoint_remap {k : LocalId}
    {args : List Operand} {dst : Place}
    (hargs : operandListMentionsLocalV2 k args = false)
    (hdst : placeMentionsLocalV2 k dst = false) :
    moveDefinitelyDisjoint (args.map (remapOperand k)) (remapPlace k dst) =
      moveDefinitelyDisjoint args dst := by
  dsimp [moveDefinitelyDisjoint]
  rw [movePlaceList_map_remap]
  have hmap : (movePlaceList args).map (remapPlace k) ++ [remapPlace k dst] =
      (movePlaceList args ++ [dst]).map (remapPlace k) := by
    rw [list_map_append]; rfl
  rw [hmap]
  have hall : ∀ p, p ∈ (movePlaceList args ++ [dst]) →
      placeMentionsLocalV2 k p = false := by
    intro p hp
    cases list_mem_append_mp hp with
    | inl h1 => exact movePlaceList_no_mention hargs p h1
    | inr h2 =>
      cases h2 with
      | head => exact hdst
      | tail _ hnil => cases hnil
  exact placesDisjointAux_remap [] (movePlaceList args ++ [dst])
    (fun _ h => by cases h) hall

theorem callArgsMatchBody_remap {locals : List MirTy} {k : LocalId}
    {args : List Operand} {paramTys : List MirTy}
    (hargs : operandListMentionsLocalV2 k args = false) :
    callArgsMatchBody (removeAt k locals) (args.map (remapOperand k)) paramTys =
      callArgsMatchBody locals args paramTys := by
  induction args generalizing paramTys with
  | nil =>
    cases paramTys <;> rfl
  | cons a rest ih =>
    dsimp [operandListMentionsLocalV2] at hargs
    cases ha : operandMentionsLocalV2 k a with
    | true => rw [ha] at hargs; cases hargs
    | false =>
      rw [ha] at hargs
      cases paramTys with
      | nil => rfl
      | cons pty restP =>
        dsimp [List.map, callArgsMatchBody]
        rw [ih hargs]
        cases a with
        | copy p | move p =>
          dsimp [operandMentionsLocalV2] at ha
          dsimp [remapOperand]
          rw [remapPlace_projection_isEmpty, remapPlace_localId,
            getElem?_removeAt_remap locals k p.localId (place_localId_ne ha)]
        | constant _ => rfl

theorem callee_sig_preserved {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    let body' := compactBodyUnitLocal body k
    body'.argumentCount = body.argumentCount ∧
    body'.isExternal = body.isExternal ∧
    body'.isUnsafe = body.isUnsafe ∧
    body'.identity = body.identity ∧
    body'.basicBlocks.length = body.basicBlocks.length ∧
    Nat.blt body'.argumentCount body'.locals.length =
      Nat.blt body.argumentCount body.locals.length ∧
    MirSemantics.getElem? body'.locals 0 = MirSemantics.getElem? body.locals 0 ∧
    (body'.locals.drop 1).take body'.argumentCount =
      (body.locals.drop 1).take body.argumentCount := by
  let ⟨harg_lt, hty, _⟩ := isolation_parts hiso
  have hk_lt : k < body.locals.length := getElem?_lt_of_some hty
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le body.argumentCount) harg_lt
  have hlen := removeAt_length body.locals k hk_lt
  have harg_lt1 : body.argumentCount < (removeAt k body.locals).length := by
    have h1 : body.argumentCount + 1 ≤ k := harg_lt
    have h2 : body.argumentCount + 1 < (removeAt k body.locals).length + 1 := by
      rw [hlen]; exact Nat.lt_of_le_of_lt h1 hk_lt
    exact Nat.lt_of_succ_lt_succ h2
  have harg_lt2 : body.argumentCount < body.locals.length :=
    Nat.lt_trans harg_lt hk_lt
  refine ⟨rfl, rfl, rfl, rfl, list_length_map _ _, ?_, ?_, ?_⟩
  · dsimp [compactBodyUnitLocal]
    rw [(nat_blt_true_iff _ _).mpr harg_lt1, (nat_blt_true_iff _ _).mpr harg_lt2]
  · dsimp [compactBodyUnitLocal]
    exact getElem?_removeAt_lt body.locals k 0 hk_pos
  · dsimp [compactBodyUnitLocal]
    exact take_drop_removeAt body.locals k body.argumentCount harg_lt

theorem callTargetAdmitted_callee_compact
    {callerBody : Body} {bb : BasicBlock} {calleeBody : Body} {k : LocalId}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId}
    {unwind : UnwindAction}
    (hiso : isIsolatedUnitMarkerLocal calleeBody k = true) :
    callTargetAdmitted callerBody bb (compactBodyUnitLocal calleeBody k)
        args dst target unwind =
      callTargetAdmitted callerBody bb calleeBody args dst target unwind := by
  let ⟨harg, _, _, _, _, hblt, hret, hparams⟩ := callee_sig_preserved hiso
  dsimp [callTargetAdmitted]
  rw [hblt, hparams, harg, hret]

theorem callTargetAdmitted_caller_compact
    {callerBody : Body} {bb : BasicBlock} {calleeBody : Body} {k : LocalId}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId}
    {unwind : UnwindAction}
    (hargs : operandListMentionsLocalV2 k args = false)
    (hdst : placeMentionsLocalV2 k dst = false) :
    callTargetAdmitted (compactBodyUnitLocal callerBody k)
        { bb with
          statements := (elideUnitMarkerTriples k bb.statements).map (remapStmt k)
          terminator := remapTerminator k bb.terminator }
        calleeBody (args.map (remapOperand k)) (remapPlace k dst)
        target unwind =
      callTargetAdmitted callerBody bb calleeBody args dst target unwind := by
  dsimp [callTargetAdmitted, compactBodyUnitLocal]
  rw [list_length_map, list_length_map, remapPlace_projection_isEmpty,
    remapPlace_localId, moveDefinitelyDisjoint_remap hargs hdst,
    getElem?_removeAt_remap callerBody.locals k dst.localId (place_localId_ne hdst),
    callArgsMatchBody_remap hargs]

theorem callsAdmitted_other_body {p : Program} {bIdx : DefId}
    {body other : Body} {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    callsAdmitted (compactProgUnitLocal p bIdx k) other =
      callsAdmitted p other := by
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  dsimp [callsAdmitted, compactProgUnitLocal]
  rw [hb]
  dsimp
  induction other.basicBlocks with
  | nil => rfl
  | cons bb rest ih =>
    dsimp [List.all]
    rw [ih]
    cases bb.terminator with
    | call callee args dst tgt unwind =>
      dsimp
      cases nat_eq_or_ne callee bIdx with
      | inl heq =>
        subst heq
        rw [getElem?_replaceAt_eq p.bodies callee _ hb_lt, hb]
        dsimp
        let ⟨_, hext, huns, _, _, _, _, _⟩ := callee_sig_preserved hiso
        rw [hext, huns, callTargetAdmitted_callee_compact hiso]
      | inr hne =>
        rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]
    | _ => rfl

theorem callsAdmitted_self_compact {p : Program} {bIdx : DefId}
    {body : Body} {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    callsAdmitted (compactProgUnitLocal p bIdx k) (compactBodyUnitLocal body k) =
      callsAdmitted p body := by
  let ⟨_, _, hbbs⟩ := isolation_parts hiso
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  dsimp [callsAdmitted, compactProgUnitLocal]
  rw [hb]
  dsimp
  change (body.basicBlocks.map (fun bb =>
      { bb with
        statements := (elideUnitMarkerTriples k bb.statements).map (remapStmt k)
        terminator := remapTerminator k bb.terminator })).all _ = _
  apply list_all_map_eq
  intro bb hbb
  have ht := (hbbs bb hbb).2
  cases hterm : bb.terminator with
  | call callee args dst tgt unwind =>
    rw [hterm] at ht
    dsimp [terminatorMentionsLocalV2] at ht
    cases h1 : operandListMentionsLocalV2 k args with
    | true => rw [h1] at ht; cases ht
    | false =>
      rw [h1] at ht
      dsimp [remapTerminator]
      cases nat_eq_or_ne callee bIdx with
      | inl heq =>
        subst heq
        rw [getElem?_replaceAt_eq p.bodies callee _ hb_lt, hb]
        dsimp
        let ⟨_, hext, huns, _, _, _, _, _⟩ := callee_sig_preserved hiso
        rw [hext, huns]
        have hsub := callTargetAdmitted_caller_compact (callerBody := body)
          (bb := bb) (calleeBody := compactBodyUnitLocal body k) (target := tgt) (unwind := unwind) h1 ht
        rw [hterm] at hsub
        dsimp [remapTerminator] at hsub
        rw [hsub]
        rw [callTargetAdmitted_callee_compact hiso]
      | inr hne =>
        rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]
        cases MirSemantics.getElem? p.bodies callee with
        | none => rfl
        | some calleeBody =>
          dsimp
          have hsub := callTargetAdmitted_caller_compact (callerBody := body)
            (bb := bb) (calleeBody := calleeBody) (target := tgt) (unwind := unwind) h1 ht
          rw [hterm] at hsub
          dsimp [remapTerminator] at hsub
          rw [hsub]
  | sysrootCall op args dst tgt unwind =>
    rw [hterm] at ht
    dsimp [terminatorMentionsLocalV2] at ht
    cases h1 : operandListMentionsLocalV2 k args with
    | true => rw [h1] at ht; cases ht
    | false =>
      rw [h1] at ht
      dsimp [remapTerminator]
      exact callTargetAdmitted_caller_compact (callerBody := body)
        (bb := bb) (calleeBody := sysrootNumBody op) (target := tgt) (unwind := unwind) h1 ht
  | _ => rfl

theorem bodyHasAnyCall_compact (body : Body) (k : LocalId) :
    bodyHasAnyCall (compactBodyUnitLocal body k) = bodyHasAnyCall body := by
  dsimp [bodyHasAnyCall, compactBodyUnitLocal]
  apply list_any_map_eq
  intro bb _
  cases bb.terminator <;> rfl

theorem singleBodyStaticAdmitted_other {p : Program} {bIdx : DefId}
    {body other : Body} {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    singleBodyStaticAdmitted (compactProgUnitLocal p bIdx k) other =
      singleBodyStaticAdmitted p other := by
  dsimp [singleBodyStaticAdmitted]
  have h1 : (compactProgUnitLocal p bIdx k).pointerWidthBits =
      p.pointerWidthBits := by
    dsimp [compactProgUnitLocal]; rw [hb]
  have h2 : (compactProgUnitLocal p bIdx k).mirProfileVersion =
      p.mirProfileVersion := by
    dsimp [compactProgUnitLocal]; rw [hb]
  rw [h1, h2, callsAdmitted_other_body hb hiso]

theorem singleBodyStaticAdmitted_self {p : Program} {bIdx : DefId}
    {body : Body} {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    singleBodyStaticAdmitted (compactProgUnitLocal p bIdx k)
        (compactBodyUnitLocal body k) =
      singleBodyStaticAdmitted p body := by
  let ⟨_, hty, _⟩ := isolation_parts hiso
  let ⟨_, hext, _, hid, _, hblt, _, _⟩ := callee_sig_preserved hiso
  have h1 : (compactProgUnitLocal p bIdx k).pointerWidthBits =
      p.pointerWidthBits := by
    dsimp [compactProgUnitLocal]; rw [hb]
  have h2 : (compactProgUnitLocal p bIdx k).mirProfileVersion =
      p.mirProfileVersion := by
    dsimp [compactProgUnitLocal]; rw [hb]
  have hemp : (compactBodyUnitLocal body k).basicBlocks.isEmpty =
      body.basicBlocks.isEmpty := by
    dsimp [compactBodyUnitLocal]
    cases body.basicBlocks <;> rfl
  have hsup : (compactBodyUnitLocal body k).locals.all isSupportedScalarOrUnitTy =
      body.locals.all isSupportedScalarOrUnitTy := by
    dsimp [compactBodyUnitLocal]
    exact list_all_removeAt body.locals k isSupportedScalarOrUnitTy .unit hty rfl
  dsimp [singleBodyStaticAdmitted]
  rw [h1, h2, hid, hext, hemp, hblt,
    storageAnnotationsInBounds_compact hiso hnt,
    discriminantTypesValid_compact hiso hnt,
    castTypesValid_compact hiso hnt,
    assertConditionTypesValid_compact hiso,
    hsup, callsAdmitted_self_compact hb hiso]

theorem allBodiesCallStaticAdmitted_compact {p : Program}
    {bIdx : DefId} {body : Body} {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    (compactProgUnitLocal p bIdx k).bodies.all
      (callBodyStaticAdmitted (compactProgUnitLocal p bIdx k)) =
    p.bodies.all (callBodyStaticAdmitted p) := by
  have hp_bodies : (compactProgUnitLocal p bIdx k).bodies =
      replaceAt bIdx (compactBodyUnitLocal body k) p.bodies := by
    dsimp [compactProgUnitLocal]; rw [hb]
  rw [hp_bodies]
  have hself : callBodyStaticAdmitted (compactProgUnitLocal p bIdx k)
        (compactBodyUnitLocal body k) =
      callBodyStaticAdmitted (compactProgUnitLocal p bIdx k) body := by
    dsimp [callBodyStaticAdmitted]
    rw [singleBodyStaticAdmitted_self hb hiso hnt,
      singleBodyStaticAdmitted_other hb hiso,
      assignTypesValid_compact hiso hnt]
  rw [list_all_replaceAt p.bodies bIdx (compactBodyUnitLocal body k) _ body hb hself]
  induction p.bodies with
  | nil => rfl
  | cons b rest ih =>
    dsimp [List.all]
    have hhead : callBodyStaticAdmitted (compactProgUnitLocal p bIdx k) b =
        callBodyStaticAdmitted p b := by
      dsimp [callBodyStaticAdmitted]
      rw [singleBodyStaticAdmitted_other hb hiso]
    rw [hhead, ih]

theorem allCallBodiesStaticAdmitted_other {p : Program} {bIdx : DefId}
    {body other : Body} {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    allCallBodiesStaticAdmitted (compactProgUnitLocal p bIdx k) other =
      allCallBodiesStaticAdmitted p other := by
  dsimp [allCallBodiesStaticAdmitted]
  rw [allBodiesCallStaticAdmitted_compact hb hiso hnt]

theorem allCallBodiesStaticAdmitted_self {p : Program} {bIdx : DefId}
    {body : Body} {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    allCallBodiesStaticAdmitted (compactProgUnitLocal p bIdx k)
        (compactBodyUnitLocal body k) =
      allCallBodiesStaticAdmitted p body := by
  dsimp [allCallBodiesStaticAdmitted]
  rw [bodyHasAnyCall_compact, assignTypesValid_compact hiso hnt,
    allBodiesCallStaticAdmitted_compact hb hiso hnt]

/-! ## Section 5: Operational Simulation Relation & Lockstep / Stuttering Lemmas -/

/-- Slot invariant on the compacted local `k` in a frame executing `body`. -/
def UnitSlotInv (body : Body) (k : LocalId) (locals : List LocalSlot) :
    Prop :=
  MirSemantics.getElem? locals k =
    some (if hasStorageAnnotation body k then .dead
          else .immediate (some .unit))

theorem unitSlotInv_not_indirect {body : Body} {k : LocalId}
    {locals : List LocalSlot} (h : UnitSlotInv body k locals) :
    localsHaveIndirect (removeAt k locals) = localsHaveIndirect locals := by
  dsimp [UnitSlotInv] at h
  dsimp [localsHaveIndirect]
  apply list_any_removeAt locals k _ _ h
  cases hasStorageAnnotation body k <;> rfl

/-- Per-frame relation between a frame in `p` and a frame in
`compactProgUnitLocal p bIdx k`. -/
def FrameSim (body : Body) (bIdx : DefId) (k : LocalId)
    (f1 f2 : FrameState) : Prop :=
  f1.defId = f2.defId ∧
  f1.blockIdx = f2.blockIdx ∧
  f1.sysrootOp? = f2.sysrootOp? ∧
  f1.retTarget? = f2.retTarget? ∧
  (if f1.sysrootOp?.isNone && Nat.beq f1.defId bIdx then
     removeAt k f1.locals = f2.locals ∧
     UnitSlotInv body k f1.locals ∧
     (match MirSemantics.getElem? body.basicBlocks f1.blockIdx with
      | some bb => StmtCursorSim k bb.statements f1.stmtIdx f2.stmtIdx
      | none => f1.stmtIdx = f2.stmtIdx)
   else
     f1.locals = f2.locals ∧ f1.stmtIdx = f2.stmtIdx)

/-- Return-destination relation between a callee frame and its caller frame. -/
def RetDstSim (bIdx : DefId) (k : LocalId)
    (caller : FrameState) (f1 f2 : FrameState) : Prop :=
  if caller.sysrootOp?.isNone && Nat.beq caller.defId bIdx then
    match f1.retDst?, f2.retDst? with
    | none, none => True
    | some d1, some d2 =>
      d2 = remapPlace k d1 ∧ placeMentionsLocalV2 k d1 = false
    | _, _ => False
  else
    f1.retDst? = f2.retDst?

/-- Call-stack relation matching `frames₁` in `p` with `frames₂` in `p'`. -/
inductive StackSim (body : Body) (bIdx : DefId) (k : LocalId) :
    List FrameState → List FrameState → Prop where
  | nil : StackSim body bIdx k [] []
  | single {f1 f2 : FrameState} :
      FrameSim body bIdx k f1 f2 →
      f1.retDst? = f2.retDst? →
      StackSim body bIdx k [f1] [f2]
  | cons {f1 f2 c1 c2 : FrameState} {r1 r2 : List FrameState} :
      FrameSim body bIdx k f1 f2 →
      RetDstSim bIdx k c1 f1 f2 →
      StackSim body bIdx k (c1 :: r1) (c2 :: r2) →
      StackSim body bIdx k (f1 :: c1 :: r1) (f2 :: c2 :: r2)

/-- Full machine-state relation between `s₁` in `p` and `s₂` in `p'`. -/
def StateSim (body : Body) (bIdx : DefId) (k : LocalId)
    (s1 s2 : State) : Prop :=
  StackSim body bIdx k s1.frames s2.frames ∧
  s1.callerMem = s2.callerMem ∧
  s1.mem = s2.mem

/-! ### `initState` Simulation -/

private theorem initState_sim {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId} {q : Query}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    let p' := compactProgUnitLocal p bIdx k
    (∀ fk, initState p q = .error fk → initState p' q = .error fk) ∧
    (∀ fk, initState p' q = .error fk → initState p q = .error fk) ∧
    (∀ s1, initState p q = .ok s1 →
      ∃ s2, initState p' q = .ok s2 ∧ StateSim body bIdx k s1 s2) ∧
    (∀ s2, initState p' q = .ok s2 →
      ∃ s1, initState p q = .ok s1 ∧ StateSim body bIdx k s1 s2) := by
  let ⟨harg_lt, hty, _⟩ := isolation_parts hiso
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  have hmeta :
      (compactProgUnitLocal p bIdx k).pointerWidthBits = p.pointerWidthBits ∧
      (compactProgUnitLocal p bIdx k).mirProfileVersion = p.mirProfileVersion ∧
      (compactProgUnitLocal p bIdx k).entryDefId = p.entryDefId := by
    dsimp [compactProgUnitLocal]; rw [hb]; exact ⟨rfl, rfl, rfl⟩
  have hmain :
      (∀ fk, initState p q = .error fk ↔
        initState (compactProgUnitLocal p bIdx k) q = .error fk) ∧
      (∀ s1, initState p q = .ok s1 →
        ∃ s2, initState (compactProgUnitLocal p bIdx k) q = .ok s2 ∧
          StateSim body bIdx k s1 s2) ∧
      (∀ s2, initState (compactProgUnitLocal p bIdx k) q = .ok s2 →
        ∃ s1, initState p q = .ok s1 ∧
          StateSim body bIdx k s1 s2) := by
    dsimp [initState]
    rw [hmeta.1, hmeta.2.1, hmeta.2.2]
    cases (!Nat.beq p.pointerWidthBits 64 || !Nat.beq p.mirProfileVersion 1) with
    | true =>
      exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | false =>
      cases (!q.callerMem.allocations.isEmpty) with
      | true =>
        exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      | false =>
        have hp'_bodies : (compactProgUnitLocal p bIdx k).bodies =
            replaceAt bIdx (compactBodyUnitLocal body k) p.bodies := by
          dsimp [compactProgUnitLocal]; rw [hb]
        rw [hp'_bodies]
        cases nat_eq_or_ne p.entryDefId bIdx with
        | inl heq =>
          rw [heq, getElem?_replaceAt_eq p.bodies bIdx _ hb_lt, hb]
          dsimp
          let ⟨harg, hext, _, _, _, hblt, _, hparams⟩ := callee_sig_preserved hiso
          have hemp : (compactBodyUnitLocal body k).basicBlocks.isEmpty =
              body.basicBlocks.isEmpty := by
            dsimp [compactBodyUnitLocal]; cases body.basicBlocks <;> rfl
          have hsup : (compactBodyUnitLocal body k).locals.all
              isSupportedScalarOrUnitTy =
              body.locals.all isSupportedScalarOrUnitTy := by
            dsimp [compactBodyUnitLocal]
            exact list_all_removeAt body.locals k isSupportedScalarOrUnitTy .unit
              hty rfl
          have hcall := callsAdmitted_self_compact hb hiso
          have hall := allCallBodiesStaticAdmitted_self hb hiso hnt
          have hst := storageAnnotationsInBounds_compact hiso hnt
          have hdi := discriminantTypesValid_compact hiso hnt
          have hca := castTypesValid_compact hiso hnt
          have has := assertConditionTypesValid_compact hiso
          rw [hext, hemp, hblt, hst, hdi, hca, has, hsup, hcall, hall, hparams]
          cases (body.isExternal || body.basicBlocks.isEmpty) with
          | true =>
            exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
          | false =>
            cases (!Nat.blt body.argumentCount body.locals.length) with
            | true =>
              exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
            | false =>
              cases (!storageAnnotationsInBounds body) with
              | true =>
                exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
              | false =>
                cases (!discriminantTypesValid body) with
                | true =>
                  exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                | false =>
                  cases (!castTypesValid body) with
                  | true =>
                    exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                  | false =>
                    cases (!assertConditionTypesValid body) with
                    | true =>
                      exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                    | false =>
                      cases (!body.locals.all isSupportedScalarOrUnitTy) with
                      | true =>
                        exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                      | false =>
                        cases (!callsAdmitted p body) with
                        | true =>
                          exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                        | false =>
                          cases (!allCallBodiesStaticAdmitted p body) with
                          | true =>
                            exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                          | false =>
                            cases (!checkArgsMatch q.args ((body.locals.drop 1).take body.argumentCount)) with
                            | true =>
                              exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                            | false =>
                              have hloc_rem :
                                  removeAt k (initLocalsLoop body q.args 0 body.locals) =
                                    initLocalsLoop (compactBodyUnitLocal body k) q.args 0
                                      (compactBodyUnitLocal body k).locals := by
                                have h := (initLocalsLoop_removeAt body k q.args hiso hnt 0
                                  body.locals (fun i _ hne =>
                                    hasStorageAnnotation_compact_ne hiso hnt hne)).1 (Nat.zero_le k)
                                rw [Nat.sub_zero] at h
                                exact h
                              have hslot_k : UnitSlotInv body k
                                  (initLocalsLoop body q.args 0 body.locals) := by
                                have h := initLocalsLoop_getElem?_k body k q.args harg_lt 0
                                  body.locals (Nat.zero_le k) (by rw [Nat.sub_zero]; exact hty)
                                rw [Nat.sub_zero] at h
                                exact h
                              have hsim : StateSim body bIdx k
                                  { frames := [{
                                      defId := bIdx, blockIdx := 0, stmtIdx := 0,
                                      locals := initLocalsLoop body q.args 0 body.locals }],
                                    callerMem := q.callerMem,
                                    mem := entryMemory }
                                  { frames := [{
                                      defId := bIdx, blockIdx := 0, stmtIdx := 0,
                                      locals := initLocalsLoop (compactBodyUnitLocal body k) q.args 0
                                        (compactBodyUnitLocal body k).locals }],
                                    callerMem := q.callerMem,
                                    mem := entryMemory } := by
                                refine ⟨StackSim.single ?_ rfl, rfl, rfl⟩
                                refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                                dsimp [Option.isNone]
                                rw [Nat.beq_refl]
                                refine ⟨hloc_rem, hslot_k, ?_⟩
                                cases MirSemantics.getElem? body.basicBlocks 0 with
                                | none => rfl
                                | some bb => exact StmtCursorSim.zero bb.statements
                              refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
                                ?_, ?_⟩
                              · intro s1 hs1
                                injection hs1 with e1; subst e1
                                exact ⟨_, rfl, hsim⟩
                              · intro s2 hs2
                                injection hs2 with e2; subst e2
                                exact ⟨_, rfl, hsim⟩
        | inr hne =>
          rw [getElem?_replaceAt_ne p.bodies bIdx p.entryDefId _ hne]
          cases MirSemantics.getElem? p.bodies p.entryDefId with
          | none =>
            exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
          | some ebody =>
            dsimp
            rw [callsAdmitted_other_body hb hiso,
              allCallBodiesStaticAdmitted_other hb hiso hnt]
            cases (ebody.isExternal || ebody.basicBlocks.isEmpty) with
            | true =>
              exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
            | false =>
              cases (!Nat.blt ebody.argumentCount ebody.locals.length) with
              | true =>
                exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
              | false =>
                cases (!storageAnnotationsInBounds ebody) with
                | true =>
                  exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                | false =>
                  cases (!discriminantTypesValid ebody) with
                  | true =>
                    exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                  | false =>
                    cases (!castTypesValid ebody) with
                    | true =>
                      exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                    | false =>
                      cases (!assertConditionTypesValid ebody) with
                      | true =>
                        exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                      | false =>
                        cases (!ebody.locals.all isSupportedScalarOrUnitTy) with
                        | true =>
                          exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                        | false =>
                          cases (!callsAdmitted p ebody) with
                          | true =>
                            exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                          | false =>
                            cases (!allCallBodiesStaticAdmitted p ebody) with
                            | true =>
                              exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                            | false =>
                              cases (!checkArgsMatch q.args ((ebody.locals.drop 1).take ebody.argumentCount)) with
                              | true =>
                                exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                              | false =>
                                have hsim : StateSim body bIdx k
                                    { frames := [{
                                        defId := p.entryDefId, blockIdx := 0, stmtIdx := 0,
                                        locals := initLocalsLoop ebody q.args 0 ebody.locals }],
                                      callerMem := q.callerMem,
                                      mem := entryMemory }
                                    { frames := [{
                                        defId := p.entryDefId, blockIdx := 0, stmtIdx := 0,
                                        locals := initLocalsLoop ebody q.args 0 ebody.locals }],
                                      callerMem := q.callerMem,
                                      mem := entryMemory } := by
                                  refine ⟨StackSim.single ?_ rfl, rfl, rfl⟩
                                  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                                  dsimp [Option.isNone]
                                  rw [(nat_beq_false_iff p.entryDefId bIdx).mpr hne]
                                  exact ⟨rfl, rfl⟩
                                refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
                                  ?_, ?_⟩
                                · intro s1 hs1
                                  injection hs1 with e1; subst e1
                                  exact ⟨_, rfl, hsim⟩
                                · intro s2 hs2
                                  injection hs2 with e2; subst e2
                                  exact ⟨_, rfl, hsim⟩
  exact ⟨fun fk h => (hmain.1 fk).mp h, fun fk h => (hmain.1 fk).mpr h,
    hmain.2.1, hmain.2.2⟩

/-! ### Operand, Rvalue, Statement, and Terminator Lockstep Lemmas -/

private theorem evalOperandToSlot_remap {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {k : LocalId}
    {tyPred : MirTy → Bool} {opnd : Operand}
    (hno : operandMentionsLocalV2 k opnd = false) :
    (match evalOperandToSlot bodyLocals locals mem tyPred opnd with
     | .error fk => .error fk
     | .ok (ty, ov, locs', mem') => .ok (ty, ov, removeAt k locs', mem')) =
    evalOperandToSlot (removeAt k bodyLocals) (removeAt k locals) mem tyPred
      (remapOperand k opnd) := by
  cases opnd with
  | constant c =>
    dsimp [evalOperandToSlot, remapOperand]
    cases evalConstLit c.ty c.lit <;> rfl
  | copy p =>
    dsimp [operandMentionsLocalV2] at hno
    have hne := place_localId_ne hno
    dsimp [evalOperandToSlot, remapOperand]
    rw [remapPlace_projection_isEmpty, remapPlace_localId,
      getElem?_removeAt_remap bodyLocals k p.localId hne,
      getElem?_removeAt_remap locals k p.localId hne]
    cases MirSemantics.getElem? bodyLocals p.localId with
    | none => rfl
    | some ty =>
      cases MirSemantics.getElem? locals p.localId with
      | none => rfl
      | some slot =>
        cases slot with
        | dead | partialTuple _ => rfl
        | immediate ov =>
          cases p.projection.isEmpty <;> rfl
        | indirect mplace =>
          dsimp
          cases p.projection.isEmpty with
          | false => rfl
          | true =>
            dsimp
            cases tyPred ty with
            | false => rfl
            | true =>
              dsimp
              cases loadIndirect mem ty mplace <;> rfl
  | move p =>
    dsimp [operandMentionsLocalV2] at hno
    have hne := place_localId_ne hno
    dsimp [evalOperandToSlot, remapOperand]
    rw [remapPlace_projection_isEmpty, remapPlace_localId,
      getElem?_removeAt_remap bodyLocals k p.localId hne,
      getElem?_removeAt_remap locals k p.localId hne]
    cases MirSemantics.getElem? bodyLocals p.localId with
    | none => rfl
    | some ty =>
      cases MirSemantics.getElem? locals p.localId with
      | none => rfl
      | some slot =>
        cases slot with
        | dead | partialTuple _ => rfl
        | immediate ov =>
          dsimp
          cases p.projection.isEmpty with
          | false => rfl
          | true =>
            dsimp
            have hset := setElem?_removeAt_remap locals k p.localId
              (liveUninitSlot ty) hne
            cases h1 : MirSemantics.setElem? locals p.localId (liveUninitSlot ty) with
            | none =>
              rw [h1] at hset
              dsimp [Option.map] at hset
              rw [← hset]
            | some locs' =>
              rw [h1] at hset
              dsimp [Option.map] at hset
              rw [← hset]
        | indirect mplace =>
          dsimp
          cases p.projection.isEmpty with
          | false => rfl
          | true =>
            dsimp
            cases tyPred ty with
            | false => rfl
            | true =>
              dsimp
              cases loadIndirect mem ty mplace with
              | error _ => rfl
              | ok ov =>
                dsimp
                cases deinitIndirect mem ty mplace <;> rfl

private theorem evalOperandToSlot_preserves_k {bodyLocals : List MirTy}
    {locals locs' : List LocalSlot} {mem mem' : MemoryState} {k : LocalId}
    {tyPred : MirTy → Bool} {opnd : Operand} {ty : MirTy} {ov : Option Val}
    (hno : operandMentionsLocalV2 k opnd = false)
    (heval : evalOperandToSlot bodyLocals locals mem tyPred opnd =
      .ok (ty, ov, locs', mem')) :
    MirSemantics.getElem? locs' k = MirSemantics.getElem? locals k := by
  cases opnd with
  | constant c =>
    dsimp [evalOperandToSlot] at heval
    cases hc : evalConstLit c.ty c.lit with
    | error _ => rw [hc] at heval; cases heval
    | ok _ =>
      rw [hc] at heval
      injection heval with h
      injection h with _ h1
      injection h1 with _ h2
      injection h2 with hloc _
      rw [hloc]
  | copy p =>
    dsimp [evalOperandToSlot] at heval
    cases h2 : MirSemantics.getElem? bodyLocals p.localId with
    | none => rw [h2] at heval; cases heval
    | some t =>
      rw [h2] at heval
      cases h3 : MirSemantics.getElem? locals p.localId with
      | none => rw [h3] at heval; cases heval
      | some slot =>
        rw [h3] at heval
        cases slot with
        | dead | partialTuple _ => cases heval
        | immediate _ =>
          cases h1 : p.projection.isEmpty with
          | false => rw [h1] at heval; cases heval
          | true =>
            rw [h1] at heval; dsimp at heval
            injection heval with h
            injection h with _ h'
            injection h' with _ h''
            injection h'' with hloc _
            rw [hloc]
        | indirect mp =>
          cases h1 : p.projection.isEmpty with
          | false => rw [h1] at heval; cases heval
          | true =>
            rw [h1] at heval; dsimp at heval
            cases hty : tyPred t with
            | false => rw [hty] at heval; cases heval
            | true =>
              rw [hty] at heval; dsimp at heval
              cases h4 : loadIndirect mem t mp with
              | error _ => rw [h4] at heval; cases heval
              | ok _ =>
                rw [h4] at heval
                injection heval with h
                injection h with _ h'
                injection h' with _ h''
                injection h'' with hloc _
                rw [hloc]
  | move p =>
    dsimp [operandMentionsLocalV2] at hno
    have hne := place_localId_ne hno
    dsimp [evalOperandToSlot] at heval
    cases h2 : MirSemantics.getElem? bodyLocals p.localId with
    | none => rw [h2] at heval; cases heval
    | some t =>
      rw [h2] at heval
      cases h3 : MirSemantics.getElem? locals p.localId with
      | none => rw [h3] at heval; cases heval
      | some slot =>
        rw [h3] at heval
        cases slot with
        | dead | partialTuple _ => cases heval
        | immediate _ =>
          cases h1 : p.projection.isEmpty with
          | false => rw [h1] at heval; cases heval
          | true =>
            rw [h1] at heval; dsimp at heval
            cases h6 : MirSemantics.setElem? locals p.localId (liveUninitSlot t) with
            | none => rw [h6] at heval; cases heval
            | some ls =>
              rw [h6] at heval
              injection heval with h
              injection h with _ h'
              injection h' with _ h''
              injection h'' with hloc _
              subst hloc
              exact getElem?_setElem?_ne h6 (Ne.symm hne)
        | indirect mp =>
          cases h1 : p.projection.isEmpty with
          | false => rw [h1] at heval; cases heval
          | true =>
            rw [h1] at heval; dsimp at heval
            cases hty : tyPred t with
            | false => rw [hty] at heval; cases heval
            | true =>
              rw [hty] at heval; dsimp at heval
              cases h4 : loadIndirect mem t mp with
              | error _ => rw [h4] at heval; cases heval
              | ok _ =>
                rw [h4] at heval
                cases h7 : deinitIndirect mem t mp with
                | error _ => rw [h7] at heval; cases heval
                | ok _ =>
                  rw [h7] at heval
                  injection heval with h
                  injection h with _ h'
                  injection h' with _ h''
                  injection h'' with hloc _
                  rw [hloc]

private theorem evalPrimitiveOperand_remap {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {k : LocalId}
    {opnd : Operand} (hno : operandMentionsLocalV2 k opnd = false) :
    (match evalPrimitiveOperand bodyLocals locals mem opnd with
     | .error fk => .error fk
     | .ok (v, locs', mem') => .ok (v, removeAt k locs', mem')) =
    evalPrimitiveOperand (removeAt k bodyLocals) (removeAt k locals) mem
      (remapOperand k opnd) := by
  dsimp [evalPrimitiveOperand]
  have h := evalOperandToSlot_remap (bodyLocals := bodyLocals) (locals := locals)
    (mem := mem) (tyPred := isPrimitiveReadableTy) hno
  cases h1 : evalOperandToSlot bodyLocals locals mem isPrimitiveReadableTy opnd with
  | error fk =>
    rw [h1] at h; rw [← h]
  | ok r =>
    let ⟨ty, ov, locs', mem'⟩ := r
    rw [h1] at h; rw [← h]; dsimp
    cases isPrimitiveReadableTy ty with
    | false => rfl
    | true => dsimp; cases ov <;> rfl

private theorem evalPrimitiveOperand_preserves_k {bodyLocals : List MirTy}
    {locals locs' : List LocalSlot} {mem mem' : MemoryState} {k : LocalId}
    {opnd : Operand} {v : Val}
    (hno : operandMentionsLocalV2 k opnd = false)
    (heval : evalPrimitiveOperand bodyLocals locals mem opnd =
      .ok (v, locs', mem')) :
    MirSemantics.getElem? locs' k = MirSemantics.getElem? locals k := by
  dsimp [evalPrimitiveOperand] at heval
  cases h1 : evalOperandToSlot bodyLocals locals mem isPrimitiveReadableTy opnd with
  | error _ => rw [h1] at heval; cases heval
  | ok r =>
    let ⟨ty, ov, ls, m⟩ := r
    rw [h1] at heval; dsimp at heval
    cases h2 : isPrimitiveReadableTy ty with
    | false => rw [h2] at heval; cases heval
    | true =>
      rw [h2] at heval; dsimp at heval
      cases ov with
      | none => cases heval
      | some val =>
        injection heval with h
        injection h with _ h'
        injection h' with hloc _
        subst hloc
        exact evalOperandToSlot_preserves_k hno h1

private theorem evalDiscriminantOfVal_map_locals (ety : EnumTy) (ov : Option Val)
    (locals : List LocalSlot) (mem : MemoryState)
    (f : List LocalSlot → List LocalSlot) :
    (match evalDiscriminantOfVal ety ov locals mem with
     | .error fk => .error fk
     | .ok (v, ls, m) => .ok (v, f ls, m)) =
    evalDiscriminantOfVal ety ov (f locals) mem := by
  dsimp [evalDiscriminantOfVal]
  cases enumAdmitted ety with
  | false => rfl
  | true =>
    dsimp
    cases ety.tagRepr with
    | zeroSized =>
      cases ov with
      | none => cases MirSemantics.getElem? ety.discriminants 0 <;> rfl
      | some v =>
        cases v with
        | enumVal ety' vi =>
          dsimp
          cases (EnumTy.beq ety ety' && Nat.beq vi 0) with
          | false => rfl
          | true => dsimp; cases MirSemantics.getElem? ety.discriminants 0 <;> rfl
        | _ => rfl
    | scalar _ _ =>
      cases ov with
      | none => rfl
      | some v =>
        cases v with
        | enumVal ety' vi =>
          dsimp
          cases (EnumTy.beq ety ety' && Nat.blt vi ety.discriminants.length) with
          | false => rfl
          | true => dsimp; cases MirSemantics.getElem? ety.discriminants vi <;> rfl
        | _ => rfl

private theorem evalDiscriminantOfVal_locals_eq {ety : EnumTy} {ov : Option Val}
    {locals ls : List LocalSlot} {mem m : MemoryState} {v : Val}
    (h : evalDiscriminantOfVal ety ov locals mem = .ok (v, ls, m)) :
    ls = locals := by
  dsimp [evalDiscriminantOfVal] at h
  cases ha : enumAdmitted ety with
  | false => rw [ha] at h; cases h
  | true =>
    rw [ha] at h; dsimp at h
    cases htr : ety.tagRepr with
    | zeroSized =>
      rw [htr] at h
      cases ov with
      | none =>
        cases hd : MirSemantics.getElem? ety.discriminants 0 with
        | none => rw [hd] at h; cases h
        | some _ =>
          rw [hd] at h
          injection h with h1; injection h1 with _ h2; injection h2 with hloc _
          exact Eq.symm hloc
      | some v' =>
        cases v' with
        | enumVal ety' vi =>
          dsimp at h
          cases hc : (EnumTy.beq ety ety' && Nat.beq vi 0) with
          | false => rw [hc] at h; cases h
          | true =>
            rw [hc] at h; dsimp at h
            cases hd : MirSemantics.getElem? ety.discriminants 0 with
            | none => rw [hd] at h; cases h
            | some _ =>
              rw [hd] at h
              injection h with h1; injection h1 with _ h2; injection h2 with hloc _
              exact Eq.symm hloc
        | _ => cases h
    | scalar _ _ =>
      rw [htr] at h
      cases ov with
      | none => cases h
      | some v' =>
        cases v' with
        | enumVal ety' vi =>
          dsimp at h
          cases hc : (EnumTy.beq ety ety' && Nat.blt vi ety.discriminants.length) with
          | false => rw [hc] at h; cases h
          | true =>
            rw [hc] at h; dsimp at h
            cases hd : MirSemantics.getElem? ety.discriminants vi with
            | none => rw [hd] at h; cases h
            | some _ =>
              rw [hd] at h
              injection h with h1; injection h1 with _ h2; injection h2 with hloc _
              exact Eq.symm hloc
        | _ => cases h

private theorem evalOrderingDiscriminantOfVal_map_locals (ov : Option Val)
    (locals : List LocalSlot) (mem : MemoryState)
    (f : List LocalSlot → List LocalSlot) :
    (match evalOrderingDiscriminantOfVal ov locals mem with
     | .error fk => .error fk
     | .ok (v, ls, m) => .ok (v, f ls, m)) =
    evalOrderingDiscriminantOfVal ov (f locals) mem := by
  dsimp [evalOrderingDiscriminantOfVal]
  cases ov with
  | none => rfl
  | some v => cases v <;> rfl

private theorem evalOrderingDiscriminantOfVal_locals_eq {ov : Option Val}
    {locals ls : List LocalSlot} {mem m : MemoryState} {v : Val}
    (h : evalOrderingDiscriminantOfVal ov locals mem = .ok (v, ls, m)) :
    ls = locals := by
  dsimp [evalOrderingDiscriminantOfVal] at h
  cases ov with
  | none => cases h
  | some v' =>
    cases v' with
    | ordering _ =>
      injection h with h1; injection h1 with _ h2; injection h2 with hloc _
      exact Eq.symm hloc
    | _ => cases h

private theorem evalRvalue_remap {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {dstTy : MirTy}
    {k : LocalId} {rv : Rvalue}
    (hno : rvalueMentionsLocalV2 k rv = false) :
    (match evalRvalue bodyLocals locals mem dstTy rv with
     | .error fk => .error fk
     | .ok (v, locs', mem') => .ok (v, removeAt k locs', mem')) =
    evalRvalue (removeAt k bodyLocals) (removeAt k locals) mem dstTy
      (remapRvalue k rv) := by
  cases rv with
  | use opnd =>
    dsimp [rvalueMentionsLocalV2] at hno
    dsimp [evalRvalue, remapRvalue]
    have h := evalOperandToSlot_remap (bodyLocals := bodyLocals) (locals := locals)
      (mem := mem) (tyPred := fun srcTy => MirTy.beq srcTy dstTy) hno
    cases h1 : evalOperandToSlot bodyLocals locals mem
        (fun srcTy => MirTy.beq srcTy dstTy) opnd with
    | error _ => rw [h1] at h; rw [← h]
    | ok r =>
      let ⟨srcTy, ov, locs', mem'⟩ := r
      rw [h1] at h; rw [← h]; dsimp
      cases MirTy.beq srcTy dstTy with
      | false => rfl
      | true => dsimp; cases ov <;> rfl
  | binaryOp op lhs rhs =>
    dsimp [rvalueMentionsLocalV2] at hno
    cases hl : operandMentionsLocalV2 k lhs with
    | true => rw [hl] at hno; cases hno
    | false =>
      rw [hl] at hno
      dsimp [evalRvalue, remapRvalue]
      have h1 := evalPrimitiveOperand_remap (bodyLocals := bodyLocals)
        (locals := locals) (mem := mem) hl
      cases he1 : evalPrimitiveOperand bodyLocals locals mem lhs with
      | error _ => rw [he1] at h1; rw [← h1]
      | ok r1 =>
        let ⟨lv, locs1, mem1⟩ := r1
        rw [he1] at h1; rw [← h1]; dsimp
        have h2 := evalPrimitiveOperand_remap (bodyLocals := bodyLocals)
          (locals := locs1) (mem := mem1) hno
        cases he2 : evalPrimitiveOperand bodyLocals locs1 mem1 rhs with
        | error _ => rw [he2] at h2; rw [← h2]
        | ok r2 =>
          let ⟨rv', locs2, mem2⟩ := r2
          rw [he2] at h2; rw [← h2]; dsimp
          cases evalBinOp op lv rv' <;> rfl
  | unaryOp op opnd =>
    dsimp [rvalueMentionsLocalV2] at hno
    dsimp [evalRvalue, remapRvalue]
    have h1 := evalPrimitiveOperand_remap (bodyLocals := bodyLocals)
      (locals := locals) (mem := mem) hno
    cases he1 : evalPrimitiveOperand bodyLocals locals mem opnd with
    | error _ => rw [he1] at h1; rw [← h1]
    | ok r1 =>
      let ⟨v, locs1, mem1⟩ := r1
      rw [he1] at h1; rw [← h1]; dsimp
      cases evalUnOp op v <;> rfl
  | cast kind opnd castTy =>
    cases kind with
    | intToInt =>
      dsimp [rvalueMentionsLocalV2] at hno
      dsimp [evalRvalue, remapRvalue]
      have h := evalOperandToSlot_remap (bodyLocals := bodyLocals)
        (locals := locals) (mem := mem) (tyPred := isIntLikeTy) hno
      cases h1 : evalOperandToSlot bodyLocals locals mem isIntLikeTy opnd with
      | error _ => rw [h1] at h; rw [← h]
      | ok r =>
        let ⟨srcTy, ov, locs1, mem1⟩ := r
        rw [h1] at h; rw [← h]; dsimp
        cases isIntLikeTy srcTy with
        | false => rfl
        | true =>
          dsimp
          cases ov with
          | none => rfl
          | some v => dsimp; cases evalIntToIntCast v castTy <;> rfl
    | _ => rfl
  | discriminant place =>
    dsimp [rvalueMentionsLocalV2] at hno
    have hne := place_localId_ne hno
    dsimp [evalRvalue, remapRvalue]
    rw [remapPlace_localId, remapPlace_projection_isEmpty,
      getElem?_removeAt_remap bodyLocals k place.localId hne,
      getElem?_removeAt_remap locals k place.localId hne]
    cases MirSemantics.getElem? bodyLocals place.localId with
    | none => rfl
    | some srcTy =>
      cases MirSemantics.getElem? locals place.localId with
      | none => rfl
      | some slot =>
        cases slot with
        | dead | partialTuple _ => rfl
        | immediate ov =>
          dsimp
          cases place.projection.isEmpty with
          | false => rfl
          | true =>
            dsimp
            cases srcTy with
            | enum ety =>
              exact evalDiscriminantOfVal_map_locals ety ov locals mem (removeAt k)
            | ordering =>
              exact evalOrderingDiscriminantOfVal_map_locals ov locals mem (removeAt k)
            | _ => rfl
        | indirect mp =>
          dsimp
          cases place.projection.isEmpty with
          | false => rfl
          | true =>
            dsimp
            cases srcTy with
            | enum ety =>
              dsimp
              cases loadIndirect mem (.enum ety) mp with
              | error _ => rfl
              | ok ov =>
                dsimp
                exact evalDiscriminantOfVal_map_locals ety ov locals mem (removeAt k)
            | ordering =>
              dsimp
              cases loadIndirect mem .ordering mp with
              | error _ => rfl
              | ok ov =>
                dsimp
                exact evalOrderingDiscriminantOfVal_map_locals ov locals mem (removeAt k)
            | _ => rfl
  | useRetag _ | ref _ _ | addressOf _ _ | fakeAddressOf _
  | aggregateTuple _ | aggregateArray _ _ | repeat_ _ _ _
  | aggregateRangeTo _ _ | aggregateRangeFrom _ _ | aggregateRange _ _ _
  | aggregateOption _ _ _ | aggregateStruct _ _ | aggregateAdtEnum _ _ _
  | aggregateOrdering _ | unsupported => rfl

private theorem evalRvalue_preserves_k {bodyLocals : List MirTy}
    {locals locs' : List LocalSlot} {mem mem' : MemoryState} {dstTy : MirTy}
    {k : LocalId} {rv : Rvalue} {v : Val}
    (hno : rvalueMentionsLocalV2 k rv = false)
    (heval : evalRvalue bodyLocals locals mem dstTy rv = .ok (v, locs', mem')) :
    MirSemantics.getElem? locs' k = MirSemantics.getElem? locals k := by
  cases rv with
  | use opnd =>
    dsimp [rvalueMentionsLocalV2] at hno
    dsimp [evalRvalue] at heval
    cases h1 : evalOperandToSlot bodyLocals locals mem
        (fun srcTy => MirTy.beq srcTy dstTy) opnd with
    | error _ => rw [h1] at heval; cases heval
    | ok r =>
      let ⟨srcTy, ov, ls, m⟩ := r
      rw [h1] at heval; dsimp at heval
      cases h2 : MirTy.beq srcTy dstTy with
      | false => rw [h2] at heval; cases heval
      | true =>
        rw [h2] at heval; dsimp at heval
        cases ov with
        | none => cases heval
        | some val =>
          injection heval with h
          injection h with _ h'
          injection h' with hloc _
          subst hloc
          exact evalOperandToSlot_preserves_k hno h1
  | binaryOp op lhs rhs =>
    dsimp [rvalueMentionsLocalV2] at hno
    cases hl : operandMentionsLocalV2 k lhs with
    | true => rw [hl] at hno; cases hno
    | false =>
      rw [hl] at hno
      dsimp [evalRvalue] at heval
      cases h1 : evalPrimitiveOperand bodyLocals locals mem lhs with
      | error _ => rw [h1] at heval; cases heval
      | ok r1 =>
        let ⟨lv, l1, m1⟩ := r1
        rw [h1] at heval; dsimp at heval
        cases h2 : evalPrimitiveOperand bodyLocals l1 m1 rhs with
        | error _ => rw [h2] at heval; cases heval
        | ok r2 =>
          let ⟨rv', l2, m2⟩ := r2
          rw [h2] at heval; dsimp at heval
          cases h3 : evalBinOp op lv rv' with
          | error _ => rw [h3] at heval; cases heval
          | ok res =>
            rw [h3] at heval
            injection heval with h
            injection h with _ h'
            injection h' with hloc _
            subst hloc
            exact Eq.trans (evalPrimitiveOperand_preserves_k hno h2)
              (evalPrimitiveOperand_preserves_k hl h1)
  | unaryOp op opnd =>
    dsimp [rvalueMentionsLocalV2] at hno
    dsimp [evalRvalue] at heval
    cases h1 : evalPrimitiveOperand bodyLocals locals mem opnd with
    | error _ => rw [h1] at heval; cases heval
    | ok r1 =>
      let ⟨v1, l1, m1⟩ := r1
      rw [h1] at heval; dsimp at heval
      cases h2 : evalUnOp op v1 with
      | error _ => rw [h2] at heval; cases heval
      | ok res =>
        rw [h2] at heval
        injection heval with h
        injection h with _ h'
        injection h' with hloc _
        subst hloc
        exact evalPrimitiveOperand_preserves_k hno h1
  | cast kind opnd castTy =>
    cases kind with
    | intToInt =>
      dsimp [rvalueMentionsLocalV2] at hno
      dsimp [evalRvalue] at heval
      cases h1 : evalOperandToSlot bodyLocals locals mem isIntLikeTy opnd with
      | error _ => rw [h1] at heval; cases heval
      | ok r1 =>
        let ⟨st, ov, l1, m1⟩ := r1
        rw [h1] at heval; dsimp at heval
        cases h2 : isIntLikeTy st with
        | false => rw [h2] at heval; cases heval
        | true =>
          rw [h2] at heval; dsimp at heval
          cases ov with
          | none => cases heval
          | some v1 =>
            dsimp at heval
            cases h3 : evalIntToIntCast v1 castTy with
            | error _ => rw [h3] at heval; cases heval
            | ok res =>
              rw [h3] at heval
              injection heval with h
              injection h with _ h'
              injection h' with hloc _
              subst hloc
              exact evalOperandToSlot_preserves_k hno h1
    | _ => cases heval
  | discriminant place =>
    dsimp [evalRvalue] at heval
    cases h1 : MirSemantics.getElem? bodyLocals place.localId with
    | none => rw [h1] at heval; cases heval
    | some st =>
      rw [h1] at heval
      cases h2 : MirSemantics.getElem? locals place.localId with
      | none => rw [h2] at heval; cases heval
      | some slot =>
        rw [h2] at heval
        cases slot with
        | dead | partialTuple _ => cases heval
        | immediate ov =>
          cases h3 : place.projection.isEmpty with
          | false => rw [h3] at heval; cases heval
          | true =>
            rw [h3] at heval; dsimp at heval
            cases st with
            | enum ety =>
              rw [evalDiscriminantOfVal_locals_eq heval]
            | ordering =>
              rw [evalOrderingDiscriminantOfVal_locals_eq heval]
            | _ => cases heval
        | indirect mp =>
          cases h3 : place.projection.isEmpty with
          | false => rw [h3] at heval; cases heval
          | true =>
            rw [h3] at heval; dsimp at heval
            cases st with
            | enum ety =>
              cases h4 : loadIndirect mem (.enum ety) mp with
              | error _ => rw [h4] at heval; cases heval
              | ok ov =>
                rw [h4] at heval
                rw [evalDiscriminantOfVal_locals_eq heval]
            | ordering =>
              cases h4 : loadIndirect mem .ordering mp with
              | error _ => rw [h4] at heval; cases heval
              | ok ov =>
                rw [h4] at heval
                rw [evalOrderingDiscriminantOfVal_locals_eq heval]
            | _ => cases heval
  | useRetag _ | ref _ _ | addressOf _ _ | fakeAddressOf _
  | aggregateTuple _ | aggregateArray _ _ | repeat_ _ _ _
  | aggregateRangeTo _ _ | aggregateRangeFrom _ _ | aggregateRange _ _ _
  | aggregateOption _ _ _ | aggregateStruct _ _ | aggregateAdtEnum _ _ _
  | aggregateOrdering _ | unsupported => cases heval

private theorem writePlace_remap {locals : List LocalSlot} {mem : MemoryState}
    {k dst : LocalId} {dstTy : MirTy} {val : Val} (hne : dst ≠ k) :
    (match writePlace locals mem dst dstTy val with
     | .error fk => .error fk
     | .ok (locs', mem') => .ok (removeAt k locs', mem')) =
    writePlace (removeAt k locals) mem (remapLocalId k dst) dstTy val := by
  dsimp [writePlace]
  cases checkVal val dstTy with
  | false => rfl
  | true =>
    dsimp
    rw [getElem?_removeAt_remap locals k dst hne]
    cases MirSemantics.getElem? locals dst with
    | none => rfl
    | some slot =>
      cases slot with
      | dead | partialTuple _ => rfl
      | immediate _ =>
        dsimp
        have hset := setElem?_removeAt_remap locals k dst (.immediate (some val)) hne
        cases h1 : MirSemantics.setElem? locals dst (.immediate (some val)) with
        | none =>
          rw [h1] at hset
          dsimp [Option.map] at hset
          rw [← hset]
        | some ls =>
          rw [h1] at hset
          dsimp [Option.map] at hset
          rw [← hset]
      | indirect mp =>
        dsimp
        cases storeIndirect mem dstTy mp val <;> rfl

private theorem writePlace_preserves_k {locals locs' : List LocalSlot}
    {mem mem' : MemoryState} {k dst : LocalId} {dstTy : MirTy} {val : Val}
    (hne : dst ≠ k)
    (hw : writePlace locals mem dst dstTy val = .ok (locs', mem')) :
    MirSemantics.getElem? locs' k = MirSemantics.getElem? locals k := by
  dsimp [writePlace] at hw
  cases h1 : checkVal val dstTy with
  | false => rw [h1] at hw; cases hw
  | true =>
    rw [h1] at hw; dsimp at hw
    cases h2 : MirSemantics.getElem? locals dst with
    | none => rw [h2] at hw; cases hw
    | some slot =>
      rw [h2] at hw
      cases slot with
      | dead | partialTuple _ => cases hw
      | immediate _ =>
        cases h3 : MirSemantics.setElem? locals dst (.immediate (some val)) with
        | none => rw [h3] at hw; cases hw
        | some ls =>
          rw [h3] at hw
          injection hw with h
          injection h with hloc _
          subst hloc
          exact getElem?_setElem?_ne h3 (Ne.symm hne)
      | indirect mp =>
        dsimp at hw
        cases h3 : storeIndirect mem dstTy mp val with
        | error _ => rw [h3] at hw; cases hw
        | ok _ =>
          rw [h3] at hw
          injection hw with h
          injection h with hloc _
          rw [hloc]

private theorem evalCallArg_remap {callerLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {hasMove : Bool}
    {k : LocalId} {opnd : Operand} {paramTy : MirTy}
    (hno : operandMentionsLocalV2 k opnd = false) :
    (match evalCallArg callerLocals locals mem hasMove opnd paramTy with
     | .error fk => .error fk
     | .ok (v, locs', mem') => .ok (v, removeAt k locs', mem')) =
    evalCallArg (removeAt k callerLocals) (removeAt k locals) mem hasMove
      (remapOperand k opnd) paramTy := by
  dsimp [evalCallArg]
  have hbody : ∀ (b1 b2 : Bool), b1 = b2 →
      (match
        (if b1 = true then Except.error FaultKind.unsupported
         else
           match evalOperandToSlot callerLocals locals mem
               (fun srcTy => MirTy.beq srcTy paramTy) opnd with
           | .error fk => .error fk
           | .ok (srcTy, optVal, locals', mem') =>
             if !MirTy.beq srcTy paramTy then .error .unsupported
             else
               match optVal with
               | some v => .ok (v, locals', mem')
               | none => .error .undefined) with
       | .error fk => .error fk
       | .ok (v, locs', mem') => .ok (v, removeAt k locs', mem')) =
      (if b2 = true then Except.error FaultKind.unsupported
       else
         match evalOperandToSlot (removeAt k callerLocals) (removeAt k locals) mem
             (fun srcTy => MirTy.beq srcTy paramTy) (remapOperand k opnd) with
         | .error fk => .error fk
         | .ok (srcTy, optVal, locals', mem') =>
           if !MirTy.beq srcTy paramTy then .error .unsupported
           else
             match optVal with
             | some v => .ok (v, locals', mem')
             | none => .error .undefined) := by
    intro b1 b2 heq; subst heq
    cases b1 with
    | true => rfl
    | false =>
      dsimp
      have h := evalOperandToSlot_remap (bodyLocals := callerLocals)
        (locals := locals) (mem := mem)
        (tyPred := fun srcTy => MirTy.beq srcTy paramTy) hno
      cases h1 : evalOperandToSlot callerLocals locals mem
          (fun srcTy => MirTy.beq srcTy paramTy) opnd with
      | error _ => rw [h1] at h; rw [← h]
      | ok r =>
        let ⟨srcTy, ov, locs1, mem1⟩ := r
        rw [h1] at h; rw [← h]; dsimp
        cases MirTy.beq srcTy paramTy with
        | false => rfl
        | true => dsimp; cases ov <;> rfl
  apply hbody
  cases opnd with
  | copy p | move p =>
    dsimp [operandMentionsLocalV2] at hno
    dsimp [remapOperand]
    rw [remapPlace_localId,
      getElem?_removeAt_remap locals k p.localId (place_localId_ne hno)]
  | constant _ => rfl

private theorem evalCallArg_preserves_k {callerLocals : List MirTy}
    {locals locs' : List LocalSlot} {mem mem' : MemoryState} {hasMove : Bool}
    {k : LocalId} {opnd : Operand} {paramTy : MirTy} {v : Val}
    (hno : operandMentionsLocalV2 k opnd = false)
    (heval : evalCallArg callerLocals locals mem hasMove opnd paramTy =
      .ok (v, locs', mem')) :
    MirSemantics.getElem? locs' k = MirSemantics.getElem? locals k := by
  dsimp [evalCallArg] at heval
  have haux : ∀ (b : Bool),
      (if b = true then Except.error FaultKind.unsupported
       else
         match evalOperandToSlot callerLocals locals mem
             (fun srcTy => MirTy.beq srcTy paramTy) opnd with
         | .error fk => .error fk
         | .ok (srcTy, optVal, locals', mem') =>
           if !MirTy.beq srcTy paramTy then .error .unsupported
           else
             match optVal with
             | some v => .ok (v, locals', mem')
             | none => .error .undefined) = .ok (v, locs', mem') →
      MirSemantics.getElem? locs' k = MirSemantics.getElem? locals k := by
    intro b hb
    cases b with
    | true => cases hb
    | false =>
      dsimp at hb
      cases h1 : evalOperandToSlot callerLocals locals mem
          (fun srcTy => MirTy.beq srcTy paramTy) opnd with
      | error _ => rw [h1] at hb; cases hb
      | ok r =>
        let ⟨srcTy, ov, ls, m⟩ := r
        rw [h1] at hb; dsimp at hb
        cases h2 : MirTy.beq srcTy paramTy with
        | false => rw [h2] at hb; cases hb
        | true =>
          rw [h2] at hb; dsimp at hb
          cases ov with
          | none => cases hb
          | some val =>
            injection hb with h
            injection h with _ h'
            injection h' with hloc _
            subst hloc
            exact evalOperandToSlot_preserves_k hno h1
  exact haux _ heval
private theorem evalCallArgs_remap {callerLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {hasMove : Bool}
    {k : LocalId} {args : List Operand} {paramTys : List MirTy}
    (hno : operandListMentionsLocalV2 k args = false) :
    (match evalCallArgs callerLocals locals mem hasMove args paramTys with
     | .error fk => .error fk
     | .ok (vs, locs', mem') => .ok (vs, removeAt k locs', mem')) =
    evalCallArgs (removeAt k callerLocals) (removeAt k locals) mem hasMove
      (args.map (remapOperand k)) paramTys := by
  induction args generalizing locals mem paramTys with
  | nil =>
    cases paramTys <;> rfl
  | cons a rest ih =>
    dsimp [operandListMentionsLocalV2] at hno
    cases ha : operandMentionsLocalV2 k a with
    | true => rw [ha] at hno; cases hno
    | false =>
      rw [ha] at hno
      cases paramTys with
      | nil => rfl
      | cons pty restP =>
        dsimp [List.map, evalCallArgs]
        have h1 := evalCallArg_remap (callerLocals := callerLocals)
          (locals := locals) (mem := mem) (hasMove := hasMove)
          (paramTy := pty) ha
        cases he1 : evalCallArg callerLocals locals mem hasMove a pty with
        | error _ => rw [he1] at h1; rw [← h1]
        | ok r1 =>
          let ⟨v, locs1, mem1⟩ := r1
          rw [he1] at h1; rw [← h1]; dsimp
          have h2 := ih (locals := locs1) (mem := mem1) (paramTys := restP) hno
          cases he2 : evalCallArgs callerLocals locs1 mem1 hasMove rest restP with
          | error _ => rw [he2] at h2; rw [← h2]
          | ok r2 =>
            let ⟨vs, locs2, mem2⟩ := r2
            rw [he2] at h2; rw [← h2]

private theorem evalCallArgs_preserves_k {callerLocals : List MirTy}
    {locals locs' : List LocalSlot} {mem mem' : MemoryState} {hasMove : Bool}
    {k : LocalId} {args : List Operand} {paramTys : List MirTy}
    {vs : List Val}
    (hno : operandListMentionsLocalV2 k args = false)
    (heval : evalCallArgs callerLocals locals mem hasMove args paramTys =
      .ok (vs, locs', mem')) :
    MirSemantics.getElem? locs' k = MirSemantics.getElem? locals k := by
  induction args generalizing locals locs' mem mem' paramTys vs with
  | nil =>
    cases paramTys with
    | nil =>
      dsimp [evalCallArgs] at heval
      injection heval with h
      injection h with _ h'
      injection h' with hloc _
      rw [hloc]
    | cons _ _ => cases heval
  | cons a rest ih =>
    dsimp [operandListMentionsLocalV2] at hno
    cases ha : operandMentionsLocalV2 k a with
    | true => rw [ha] at hno; cases hno
    | false =>
      rw [ha] at hno
      cases paramTys with
      | nil => cases heval
      | cons pty restP =>
        dsimp [evalCallArgs] at heval
        cases h1 : evalCallArg callerLocals locals mem hasMove a pty with
        | error _ => rw [h1] at heval; cases heval
        | ok r1 =>
          let ⟨v, l1, m1⟩ := r1
          rw [h1] at heval; dsimp at heval
          cases h2 : evalCallArgs callerLocals l1 m1 hasMove rest restP with
          | error _ => rw [h2] at heval; cases heval
          | ok r2 =>
            let ⟨vs', l2, m2⟩ := r2
            rw [h2] at heval
            injection heval with h
            injection h with _ h'
            injection h' with hloc _
            subst hloc
            exact Eq.trans (ih hno h2) (evalCallArg_preserves_k ha h1)

/-! ### Stuttering + Lockstep Single-Step Simulation -/

private theorem mem_of_getElem? {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : MirSemantics.getElem? xs i = some x) : x ∈ xs := by
  induction xs generalizing i with
  | nil => cases h
  | cons a rest ih =>
    cases i with
    | zero =>
      dsimp [MirSemantics.getElem?] at h
      injection h with e; subst e
      exact List.Mem.head rest
    | succ n => exact List.Mem.tail a (ih h)

private theorem list_any_true_of_mem {α : Type} {xs : List α} {p : α → Bool}
    {x : α} (hmem : x ∈ xs) (hp : p x = true) : xs.any p = true := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    dsimp [List.any]
    cases hmem with
    | head => rw [hp]; rfl
    | tail _ hm =>
      rw [ih hm]
      cases p a <;> rfl

private theorem hasStorageAnnotation_true_of_getElem?_storageLive
    {body : Body} {bb : BasicBlock} {k i : Nat}
    (hbb : MirSemantics.getElem? body.basicBlocks i = some bb)
    {j : Nat}
    (hstmt : MirSemantics.getElem? bb.statements j = some (.storageLive k)) :
    hasStorageAnnotation body k = true := by
  have hmem_bb : bb ∈ body.basicBlocks := mem_of_getElem? hbb
  have hmem_st : StatementKind.storageLive k ∈ bb.statements := mem_of_getElem? hstmt
  have hany_st : bb.statements.any (stmtHasStorageMarker k) = true :=
    list_any_true_of_mem hmem_st (by dsimp [stmtHasStorageMarker]; exact Nat.beq_refl k)
  exact list_any_true_of_mem hmem_bb hany_st

/-- Step-result relation lifting `StateSim` to `StepResult`. -/
private def StepResSim (body : Body) (bIdx : DefId) (k : LocalId) :
    StepResult State TerminalOut → StepResult State TerminalOut → Prop
  | .step s1, .step s2 => StateSim body bIdx k s1 s2
  | .done o1, .done o2 => o1 = o2
  | .fault fk1, .fault fk2 => fk1 = fk2
  | _, _ => False

private def TopRetSim (bIdx : DefId) (k : LocalId) (callers1 : List FrameState)
    (f1 f2 : FrameState) : Prop :=
  match callers1 with
  | [] => f1.retDst? = f2.retDst?
  | c1 :: _ => RetDstSim bIdx k c1 f1 f2

private theorem attachCallers_stepResSim {body : Body} {bIdx : DefId}
    {k : LocalId} {f1 f2 : FrameState} {callers1 callers2 : List FrameState}
    {r1 r2 : StepResult State TerminalOut}
    (hcallers : StackSim body bIdx k callers1 callers2)
    (hr : match r1, r2 with
          | .step s1, .step s2 =>
            ∃ f1' f2',
              s1.frames = [f1'] ∧ s2.frames = [f2'] ∧
              FrameSim body bIdx k f1' f2' ∧
              f1'.retDst? = f1.retDst? ∧ f2'.retDst? = f2.retDst? ∧
              s1.callerMem = s2.callerMem ∧ s1.mem = s2.mem
          | .done o1, .done o2 => o1 = o2
          | .fault fk1, .fault fk2 => fk1 = fk2
          | _, _ => False)
    (hret : TopRetSim bIdx k callers1 f1 f2) :
    StepResSim body bIdx k (attachCallers callers1 r1)
      (attachCallers callers2 r2) := by
  cases r1 with
  | step s1 =>
    cases r2 with
    | step s2 =>
      dsimp at hr
      let ⟨f1', f2', hf1, hf2, hfs, er1, er2, hcm, hm⟩ := hr
      cases s1 with
      | mk fr1 cm1 m1 =>
        cases s2 with
        | mk fr2 cm2 m2 =>
          dsimp at hf1 hf2 hcm hm
          subst hf1; subst hf2; subst hcm; subst hm
          cases hcallers with
          | nil =>
            dsimp [attachCallers, StepResSim, TopRetSim] at hret
            dsimp [attachCallers, StepResSim, TopRetSim]
            refine ⟨StackSim.single hfs ?_, rfl, rfl⟩
            rw [er1, er2]; exact hret
          | single hc hcr =>
            dsimp [attachCallers, StepResSim, TopRetSim] at hret
            dsimp [attachCallers, StepResSim, TopRetSim]
            refine ⟨StackSim.cons hfs ?_ (StackSim.single hc hcr), rfl, rfl⟩
            dsimp [RetDstSim] at hret
            dsimp [RetDstSim]
            rw [er1, er2]; exact hret
          | cons hc hcr hrest =>
            dsimp [attachCallers, StepResSim, TopRetSim] at hret
            dsimp [attachCallers, StepResSim, TopRetSim]
            refine ⟨StackSim.cons hfs ?_ (StackSim.cons hc hcr hrest), rfl, rfl⟩
            dsimp [RetDstSim] at hret
            dsimp [RetDstSim]
            rw [er1, er2]; exact hret
    | done _ => exact False.elim hr
    | fault _ => exact False.elim hr
  | done o1 =>
    cases r2 with
    | done o2 =>
      dsimp at hr
      cases hcallers <;> exact hr
    | step _ => exact False.elim hr
    | fault _ => exact False.elim hr
  | fault fk1 =>
    cases r2 with
    | fault fk2 =>
      dsimp at hr
      cases hcallers <;> exact hr
    | step _ => exact False.elim hr
    | done _ => exact False.elim hr

private theorem evalStep_triple_three_steps
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId}
    {f1 : FrameState} {callers1 : List FrameState}
    {mem : MemoryState} {callerMem : CallerMemory} {bb : BasicBlock}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hdef : f1.defId = bIdx) (hsys : f1.sysrootOp? = none)
    (hbb : MirSemantics.getElem? body.basicBlocks f1.blockIdx = some bb)
    (hslot : UnitSlotInv body k f1.locals)
    (h0 : MirSemantics.getElem? bb.statements f1.stmtIdx =
      some (.storageLive k))
    (h1 : MirSemantics.getElem? bb.statements (f1.stmtIdx + 1) =
      some (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))))
    (h2 : MirSemantics.getElem? bb.statements (f1.stmtIdx + 2) =
      some (.storageDead k)) :
    let s0 : State := { frames := f1 :: callers1, callerMem, mem }
    let s3 : State := { frames := { f1 with stmtIdx := f1.stmtIdx + 3 } :: callers1,
                        callerMem, mem }
    ∃ s1 s2 : State,
      evalStep p 0 s0 = .step s1 ∧
      evalStep p 0 s1 = .step s2 ∧
      evalStep p 0 s2 = .step s3 := by
  let ⟨harg_lt, hty, _⟩ := isolation_parts hiso
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le body.argumentCount) harg_lt
  have hk_ne0 : Nat.beq k 0 = false :=
    (nat_beq_false_iff k 0).mpr (Nat.ne_of_gt hk_pos)
  have hhas : hasStorageAnnotation body k = true :=
    hasStorageAnnotation_true_of_getElem?_storageLive hbb h0
  dsimp [UnitSlotInv] at hslot
  rw [hhas] at hslot
  dsimp at hslot
  let ⟨locals1, hset1⟩ := setElem?_some_of_getElem? (.immediate (some .unit)) hslot
  have hget1 : MirSemantics.getElem? locals1 k = some (.immediate (some .unit)) :=
    getElem?_setElem?_eq hset1
  have hset_id : MirSemantics.setElem? locals1 k (.immediate (some .unit)) =
      some locals1 := setElem?_same_of_getElem? hget1
  have hrestore : MirSemantics.setElem? locals1 k .dead = some f1.locals :=
    setElem?_setElem?_restore hslot hset1
  let f1a : FrameState := { f1 with stmtIdx := f1.stmtIdx + 1, locals := locals1 }
  let f1b : FrameState := { f1a with stmtIdx := f1a.stmtIdx + 1 }
  refine ⟨{ frames := f1a :: callers1, callerMem, mem },
          { frames := f1b :: callers1, callerMem, mem }, ?_, ?_, ?_⟩
  · -- Step 1: StorageLive k
    dsimp [evalStep, activeFrameBody]
    rw [hsys, hdef, hb]; dsimp
    rw [hbb]; dsimp
    rw [h0]; dsimp [evalStatement, liveUninitSlot]
    rw [hty, hslot]; dsimp [deallocateLocal]
    rw [hset1]; dsimp [attachCallers]; cases callers1 <;> rfl
  · -- Step 2: _k = const ()
    dsimp [evalStep, activeFrameBody, f1b, f1a]
    rw [hsys, hdef, hb]; dsimp
    rw [hbb]; dsimp
    rw [h1]; dsimp [evalStatement, evalRvalue, evalOperandToSlot, evalConstLit,
      MirTy.beq, writePlace]
    rw [hty]; dsimp [checkVal, Val.ty?, MirTy.beq]
    rw [hget1]; dsimp
    rw [hset_id]; dsimp [attachCallers]; cases callers1 <;> rfl
  · -- Step 3: StorageDead k
    dsimp [evalStep, activeFrameBody, f1b, f1a]
    rw [hsys, hdef, hb]; dsimp
    rw [hbb]; dsimp
    rw [h2]; dsimp [evalStatement]
    rw [hk_ne0, hget1]; dsimp [deallocateLocal]
    rw [hrestore]; dsimp [attachCallers]; cases callers1 <;> rfl

private theorem stepResSim_match_call {α β γ : Type} {body : Body}
    {bIdx : DefId} {k : LocalId} {r : Except FaultKind (α × β × γ)}
    {g1 g2 : α → β → γ → StepResult State TerminalOut}
    (hok : ∀ a b c, StepResSim body bIdx k (g1 a b c) (g2 a b c)) :
    StepResSim body bIdx k
      (match r with | .error fk => .fault fk | .ok (a, b, c) => g1 a b c)
      (match r with | .error fk => .fault fk | .ok (a, b, c) => g2 a b c) := by
  cases r with
  | error fk => rfl
  | ok x =>
    let ⟨a, b, c⟩ := x
    exact hok a b c

theorem evalAssertFailure_not_step (msg : AssertKind)
    (ps : PanicStrategy) (u : UnwindAction) (cm : CallerMemory)
    (hl : Bool) (oc : Bool) (s : State) :
    evalAssertFailure msg ps u cm hl oc ≠ .step s := by
  have hbranch : ∀ (ps : PanicStrategy) (u : UnwindAction),
      (match ps, u with
       | .abort, .continue_ | .abort, .unreachable | .abort, .terminate =>
         StepResult.done (TerminalOut.aborted cm)
       | _, _ => StepResult.fault FaultKind.unsupported) ≠ StepResult.step s := by
    intro ps' u'
    cases ps' with
    | unwind => intro h; cases h
    | abort => cases u' <;> intro h <;> cases h
  cases msg with
  | misalignedPtrDeref | nullPtrDeref | unsupported => intro h; cases h
  | boundsCheck | divByZero | remByZero =>
    dsimp [evalAssertFailure]
    cases hl with
    | true => intro h; cases h
    | false => exact hbranch ps u
  | overflow op =>
    cases op with
    | div | rem =>
      dsimp [evalAssertFailure]
      cases hl with
      | true => intro h; cases h
      | false => exact hbranch ps u
    | add | sub | mul | shl | shr =>
      dsimp [evalAssertFailure]
      cases (!oc || hl) with
      | true => intro h; cases h
      | false => exact hbranch ps u
    | _ => intro h; cases h
  | overflowNeg =>
    dsimp [evalAssertFailure]
    cases (!oc || hl) with
    | true => intro h; cases h
    | false => exact hbranch ps u

private theorem stepResSim_of_call_dst_slot {body : Body} {bIdx : DefId}
    {k : LocalId} {opt : Option LocalSlot}
    {g1 g2 : Option Val → StepResult State TerminalOut}
    (hok : ∀ ov, StepResSim body bIdx k (g1 ov) (g2 ov)) :
    StepResSim body bIdx k
      (match opt with
       | none => .fault .unsupported
       | some .dead => .fault .undefined
       | some (.indirect _) => .fault .unsupported
       | some (.partialTuple _) => .fault .unsupported
       | some (.immediate ov) => g1 ov)
      (match opt with
       | none => .fault .unsupported
       | some .dead => .fault .undefined
       | some (.indirect _) => .fault .unsupported
       | some (.partialTuple _) => .fault .unsupported
       | some (.immediate ov) => g2 ov) := by
  cases opt with
  | none => rfl
  | some slot =>
    cases slot with
    | dead | indirect _ | partialTuple _ => rfl
    | immediate ov => exact hok ov

private theorem evalNonRootReturn_sim {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId} {fbody1 fbody2 : Body} {bb1 bb2 : BasicBlock}
    {f1 f2 c1 c2 : FrameState} {rest1 rest2 : List FrameState}
    {m1 : MemoryState} {cm1 : CallerMemory}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (_hiso : isIsolatedUnitMarkerLocal body k = true)
    (hclean : bb2.cleanup = bb1.cleanup)
    (hind : localsHaveIndirect f2.locals = localsHaveIndirect f1.locals)
    (hloc0 : MirSemantics.getElem? f2.locals 0 = MirSemantics.getElem? f1.locals 0)
    (hty0 : MirSemantics.getElem? fbody2.locals 0 = MirSemantics.getElem? fbody1.locals 0)
    (hrt : f2.retTarget? = f1.retTarget?)
    (hret : RetDstSim bIdx k c1 f1 f2)
    (hc : FrameSim body bIdx k c1 c2)
    (hrest_stk : ∀ c1' c2', FrameSim body bIdx k c1' c2' →
      c1'.retDst? = c1.retDst? → c2'.retDst? = c2.retDst? →
      StackSim body bIdx k (c1' :: rest1) (c2' :: rest2)) :
    StepResSim body bIdx k
      (evalNonRootReturn p fbody1 bb1 f1 c1 rest1 m1 cm1)
      (evalNonRootReturn (compactProgUnitLocal p bIdx k) fbody2 bb2 f2 c2 rest2 m1 cm1) := by
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  dsimp [evalNonRootReturn]
  rw [hclean, hind, hloc0, hty0]
  cases (bb1.cleanup || localsHaveIndirect f1.locals) with
  | true => rfl
  | false =>
    dsimp
    have hcont : ∀ (retVal : Val),
        StepResSim body bIdx k
          (match f1.retDst? with
           | none => .fault .unsupported
           | some dst =>
             if !dst.projection.isEmpty then .fault .unsupported
             else
               match activeFrameBody p c1 with
               | none => .fault .unsupported
               | some callerBody =>
                 match MirSemantics.getElem? callerBody.locals dst.localId with
                 | none => .fault .unsupported
                 | some dstTy =>
                   match writePlace c1.locals m1 dst.localId dstTy retVal with
                   | .error fk => .fault fk
                   | .ok (callerLocals', mem') =>
                     match f1.retTarget? with
                     | none => .fault .undefined
                     | some tgt =>
                       let callerFrame' : FrameState :=
                         { c1 with blockIdx := tgt, stmtIdx := 0, locals := callerLocals' }
                       .step { frames := callerFrame' :: rest1, callerMem := cm1, mem := mem' })
          (match f2.retDst? with
           | none => .fault .unsupported
           | some dst =>
             if !dst.projection.isEmpty then .fault .unsupported
             else
               match activeFrameBody (compactProgUnitLocal p bIdx k) c2 with
               | none => .fault .unsupported
               | some callerBody =>
                 match MirSemantics.getElem? callerBody.locals dst.localId with
                 | none => .fault .unsupported
                 | some dstTy =>
                   match writePlace c2.locals m1 dst.localId dstTy retVal with
                   | .error fk => .fault fk
                   | .ok (callerLocals', mem') =>
                     match f2.retTarget? with
                     | none => .fault .undefined
                     | some tgt =>
                       let callerFrame' : FrameState :=
                         { c2 with blockIdx := tgt, stmtIdx := 0, locals := callerLocals' }
                       .step { frames := callerFrame' :: rest2, callerMem := cm1, mem := mem' }) := by
      intro retVal
      let ⟨hc_def, hc_blk, hc_sys, hc_rt, hc_body⟩ := hc
      dsimp [RetDstSim] at hret
      cases hcs : (c1.sysrootOp?.isNone && Nat.beq c1.defId bIdx) with
      | true =>
        rw [hcs] at hret hc_body
        let ⟨hc_loc, hc_slot, _⟩ := hc_body
        cases hcs_sys : c1.sysrootOp? with
        | some _ => rw [hcs_sys] at hcs; cases hcs
        | none =>
          rw [hcs_sys] at hcs
          dsimp [Option.isNone] at hcs
          have hc_eq : c1.defId = bIdx := (nat_beq_true_iff _ _).mp hcs
          have hact_c1 : activeFrameBody p c1 = some body := by
            dsimp [activeFrameBody]; rw [hcs_sys, hc_eq, hb]
          have hact_c2 : activeFrameBody (compactProgUnitLocal p bIdx k) c2 =
              some (compactBodyUnitLocal body k) := by
            dsimp [activeFrameBody, compactProgUnitLocal]
            rw [hb, ← hc_sys, hcs_sys, ← hc_def, hc_eq,
              getElem?_replaceAt_eq p.bodies bIdx _ hb_lt]
          cases hfd1 : f1.retDst? with
          | none =>
            cases hfd2 : f2.retDst? with
            | none => rfl
            | some _ => rw [hfd1, hfd2] at hret; exact False.elim hret
          | some d1 =>
            cases hfd2 : f2.retDst? with
            | none => rw [hfd1, hfd2] at hret; exact False.elim hret
            | some d2 =>
              rw [hfd1, hfd2] at hret
              let ⟨edst, hdst_no⟩ := hret
              subst edst
              dsimp
              rw [remapPlace_projection_isEmpty]
              cases d1.projection.isEmpty with
              | false => rfl
              | true =>
                dsimp
                rw [hact_c1, hact_c2]
                dsimp [compactBodyUnitLocal]
                have hne_d := place_localId_ne hdst_no
                rw [remapPlace_localId, getElem?_removeAt_remap body.locals k d1.localId hne_d]
                cases MirSemantics.getElem? body.locals d1.localId with
                | none => rfl
                | some dstTy =>
                  dsimp
                  have hwp := writePlace_remap (locals := c1.locals) (mem := m1)
                    (dstTy := dstTy) (val := retVal) hne_d
                  rw [hc_loc] at hwp
                  cases hw : writePlace c1.locals m1 d1.localId dstTy retVal with
                  | error _ => rw [hw] at hwp; rw [← hwp]; rfl
                  | ok rw' =>
                    let ⟨clocs', m'⟩ := rw'
                    rw [hw] at hwp; rw [← hwp]; dsimp
                    rw [hrt]
                    cases f1.retTarget? with
                    | none => rfl
                    | some tgt =>
                      dsimp [StepResSim]
                      refine ⟨hrest_stk _ _ ?_ rfl rfl, rfl, rfl⟩
                      refine ⟨hc_def, rfl, Eq.trans (Eq.symm hcs_sys) hc_sys, hc_rt, ?_⟩
                      dsimp [Option.isNone]
                      rw [hc_eq, Nat.beq_refl]
                      refine ⟨rfl, ?_, ?_⟩
                      · dsimp [UnitSlotInv] at hc_slot
                        dsimp [UnitSlotInv]
                        rw [writePlace_preserves_k hne_d hw, hc_slot]
                      · cases MirSemantics.getElem? body.basicBlocks tgt with
                        | none => rfl
                        | some bb' => exact StmtCursorSim.zero bb'.statements
      | false =>
        rw [hcs] at hret hc_body
        let ⟨hc_loc, _⟩ := hc_body
        have hact_c : activeFrameBody (compactProgUnitLocal p bIdx k) c2 =
            activeFrameBody p c1 := by
          dsimp [activeFrameBody, compactProgUnitLocal]
          rw [hb, ← hc_sys, ← hc_def]
          cases hcs_sys : c1.sysrootOp? with
          | some _ => rfl
          | none =>
            rw [hcs_sys] at hcs
            dsimp [Option.isNone] at hcs
            have hne := (nat_beq_false_iff c1.defId bIdx).mp hcs
            exact getElem?_replaceAt_ne p.bodies bIdx c1.defId _ hne
        rw [← hret, hact_c, ← hc_loc, hrt]
        cases f1.retDst? with
        | none => rfl
        | some dst =>
          dsimp
          cases dst.projection.isEmpty with
          | false => rfl
          | true =>
            dsimp
            cases activeFrameBody p c1 with
            | none => rfl
            | some cbody =>
              dsimp
              cases MirSemantics.getElem? cbody.locals dst.localId with
              | none => rfl
              | some dstTy =>
                dsimp
                cases writePlace c1.locals m1 dst.localId dstTy retVal with
                | error _ => rfl
                | ok rw' =>
                  let ⟨clocs', m'⟩ := rw'
                  dsimp
                  cases f1.retTarget? with
                  | none => rfl
                  | some tgt =>
                    dsimp [StepResSim]
                    refine ⟨hrest_stk _ _ ?_ rfl rfl, rfl, rfl⟩
                    refine ⟨hc_def, rfl, hc_sys, hc_rt, ?_⟩
                    rw [hcs]; exact ⟨rfl, rfl⟩
    cases MirSemantics.getElem? f1.locals 0 with
    | none => rfl
    | some slot =>
      cases slot with
      | dead | partialTuple _ => rfl
      | immediate ov =>
        cases ov with
        | none => rfl
        | some retVal => exact hcont retVal
      | indirect mp =>
        dsimp
        cases MirSemantics.getElem? fbody1.locals 0 with
        | none => rfl
        | some retTy =>
          dsimp
          cases loadIndirect m1 retTy mp with
          | error _ => rfl
          | ok ov =>
            cases ov with
            | none => rfl
            | some retVal => exact hcont retVal

private theorem evalStep_lockstep_non_compacted_frame
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId}
    {s1 s2 : State} {f1 f2 : FrameState} {callers1 callers2 : List FrameState}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (hs1 : s1.frames = f1 :: callers1) (hs2 : s2.frames = f2 :: callers2)
    (hsim : StateSim body bIdx k s1 s2)
    (hnot_self : (f1.sysrootOp?.isNone && Nat.beq f1.defId bIdx) = false) :
    StepResSim body bIdx k (evalStep p 0 s1)
      (evalStep (compactProgUnitLocal p bIdx k) 0 s2) := by
  let ⟨hstk, hcm, hm⟩ := hsim
  rw [hs1, hs2] at hstk
  have hframe_and_tail :
      FrameSim body bIdx k f1 f2 ∧
      StackSim body bIdx k callers1 callers2 ∧
      TopRetSim bIdx k callers1 f1 f2 := by
    cases hstk with
    | single hf hr => exact ⟨hf, StackSim.nil, hr⟩
    | cons hf hr hrest => exact ⟨hf, hrest, hr⟩
  let ⟨hf, hcallers, hret⟩ := hframe_and_tail
  let ⟨hdef, hblk, hsys, hrt, hbody_sim⟩ := hf
  rw [hnot_self] at hbody_sim
  let ⟨hloc, hstmt⟩ := hbody_sim
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  have hact : activeFrameBody (compactProgUnitLocal p bIdx k) f2 =
      activeFrameBody p f1 := by
    dsimp [activeFrameBody, compactProgUnitLocal]
    rw [hb, ← hsys, ← hdef]
    cases hsys1 : f1.sysrootOp? with
    | some op => rfl
    | none =>
      rw [hsys1] at hnot_self
      dsimp [Option.isNone] at hnot_self
      have hne := (nat_beq_false_iff f1.defId bIdx).mp hnot_self
      exact getElem?_replaceAt_ne p.bodies bIdx f1.defId _ hne
  have hps : (compactProgUnitLocal p bIdx k).panicStrategy = p.panicStrategy ∧
      (compactProgUnitLocal p bIdx k).hasLocalPanicHandler =
        p.hasLocalPanicHandler := by
    dsimp [compactProgUnitLocal]; rw [hb]; exact ⟨rfl, rfl⟩
  cases s1 with
  | mk fr1 cm1 m1 =>
    cases s2 with
    | mk fr2 cm2 m2 =>
      dsimp at hs1 hs2 hcm hm
      subst hs1; subst hs2; subst hcm; subst hm
      dsimp [evalStep]
      rw [hact]
      cases activeFrameBody p f1 with
      | none => exact rfl
      | some fbody =>
        dsimp
        rw [← hblk]
        cases MirSemantics.getElem? fbody.basicBlocks f1.blockIdx with
        | none => exact rfl
        | some bb =>
          dsimp
          rw [← hstmt]
          cases MirSemantics.getElem? bb.statements f1.stmtIdx with
          | some stmt =>
            dsimp
            have heval_eq :
                evalStatement fbody f2 m1 cm1 stmt =
                match evalStatement fbody f1 m1 cm1 stmt with
                | .step st =>
                  match st.frames with
                  | [f1'] => .step { st with frames := [{ f1' with retDst? := f2.retDst? }] }
                  | _ => .step st
                | other => other := by
              cases f1 with
              | mk d1 b1 st1 l1 sy1 rd1 rt1 =>
                cases f2 with
                | mk d2 b2 st2 l2 sy2 rd2 rt2 =>
                  dsimp at hdef hblk hsys hrt hloc hstmt
                  subst hdef; subst hblk; subst hsys; subst hrt; subst hloc; subst hstmt
                  cases stmt with
                  | nop => rfl
                  | placeMention _ | unsupported => rfl
                  | storageLive id =>
                    dsimp [evalStatement]
                    cases MirSemantics.getElem? fbody.locals id with
                    | none => rfl
                    | some ty =>
                      cases MirSemantics.getElem? l1 id with
                      | none => rfl
                      | some old =>
                        dsimp
                        cases MirSemantics.setElem? l1 id (liveUninitSlot ty) with
                        | none => rfl
                        | some ls =>
                          dsimp
                          cases deallocateLocal m1 old <;> rfl
                  | storageDead id =>
                    dsimp [evalStatement]
                    cases Nat.beq id 0 with
                    | true => rfl
                    | false =>
                      dsimp
                      cases MirSemantics.getElem? l1 id with
                      | none => rfl
                      | some old =>
                        dsimp
                        cases MirSemantics.setElem? l1 id .dead with
                        | none => rfl
                        | some ls =>
                          dsimp
                          cases deallocateLocal m1 old <;> rfl
                  | assign dst rv =>
                    dsimp [evalStatement]
                    cases dst.projection.isEmpty with
                    | false => rfl
                    | true =>
                      dsimp
                      cases MirSemantics.getElem? fbody.locals dst.localId with
                      | none => rfl
                      | some dstTy =>
                        dsimp
                        cases evalRvalue fbody.locals l1 m1 dstTy rv with
                        | error _ => rfl
                        | ok r =>
                          let ⟨v, ls1, m1'⟩ := r
                          dsimp
                          cases writePlace ls1 m1' dst.localId dstTy v <;> rfl
            apply attachCallers_stepResSim hcallers _ hret
            rw [heval_eq]
            cases hr1 : evalStatement fbody f1 m1 cm1 stmt with
            | done _ => rfl
            | fault _ => rfl
            | step st =>
              have hsf : ∃ f1', st.frames = [f1'] ∧ f1'.defId = f1.defId ∧
                  f1'.sysrootOp? = f1.sysrootOp? ∧ f1'.retDst? = f1.retDst? ∧
                  f1'.retTarget? = f1.retTarget? := by
                cases stmt with
                | nop =>
                  dsimp [evalStatement] at hr1
                  injection hr1 with e; subst e
                  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
                | storageLive id =>
                  dsimp [evalStatement] at hr1
                  cases h1 : MirSemantics.getElem? fbody.locals id <;> rw [h1] at hr1
                  · cases hr1
                  · dsimp at hr1
                    cases h2 : MirSemantics.getElem? f1.locals id <;> rw [h2] at hr1
                    · cases hr1
                    · dsimp at hr1
                      cases h3 : MirSemantics.setElem? f1.locals id (liveUninitSlot _) <;> rw [h3] at hr1
                      · cases hr1
                      · dsimp at hr1
                        cases h4 : deallocateLocal m1 _ <;> rw [h4] at hr1
                        · cases hr1
                        · injection hr1 with e; subst e
                          exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
                | storageDead id =>
                  dsimp [evalStatement] at hr1
                  cases h0 : Nat.beq id 0 <;> rw [h0] at hr1
                  · dsimp at hr1
                    cases h2 : MirSemantics.getElem? f1.locals id <;> rw [h2] at hr1
                    · cases hr1
                    · dsimp at hr1
                      cases h3 : MirSemantics.setElem? f1.locals id .dead <;> rw [h3] at hr1
                      · cases hr1
                      · dsimp at hr1
                        cases h4 : deallocateLocal m1 _ <;> rw [h4] at hr1
                        · cases hr1
                        · injection hr1 with e; subst e
                          exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
                  · cases hr1
                | assign dst rv =>
                  dsimp [evalStatement] at hr1
                  cases h0 : dst.projection.isEmpty <;> rw [h0] at hr1
                  · cases hr1
                  · dsimp at hr1
                    cases h1 : MirSemantics.getElem? fbody.locals dst.localId <;> rw [h1] at hr1
                    · cases hr1
                    · dsimp at hr1
                      cases h2 : evalRvalue fbody.locals f1.locals m1 _ rv <;> rw [h2] at hr1
                      · cases hr1
                      · dsimp at hr1
                        cases h3 : writePlace _ _ dst.localId _ _ <;> rw [h3] at hr1
                        · cases hr1
                        · injection hr1 with e; subst e
                          exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
                | placeMention _ | unsupported => cases hr1
              let ⟨f1', hfr, hd', hs', hrd', hrt'⟩ := hsf
              dsimp
              rw [hfr]
              refine ⟨f1', { f1' with retDst? := f2.retDst? }, hfr, rfl, ?_, hrd', rfl, rfl, rfl⟩
              refine ⟨rfl, rfl, rfl, rfl, ?_⟩
              rw [hs', hd', hnot_self]
              exact ⟨rfl, rfl⟩
          | none =>
            dsimp
            cases Nat.beq f1.stmtIdx bb.statements.length with
            | false => exact rfl
            | true =>
              dsimp
              cases bb with
              | mk bb_stmts bb_term bb_clean =>
              dsimp
              cases bb_term with
              | call callee args dst tgt unwind =>
                dsimp [compactProgUnitLocal]
                rw [hb]; dsimp
                cases nat_eq_or_ne callee bIdx with
                | inl heq =>
                  subst heq
                  rw [getElem?_replaceAt_eq p.bodies callee _ hb_lt, hb]
                  dsimp [evalCallTerminator]
                  let ⟨harg_lt, hty, _⟩ := isolation_parts hiso
                  let ⟨harg, hext, _, _, _, _, _, hparams⟩ := callee_sig_preserved hiso
                  have hemp : (compactBodyUnitLocal body k).basicBlocks.isEmpty =
                      body.basicBlocks.isEmpty := by
                    dsimp [compactBodyUnitLocal]; cases body.basicBlocks <;> rfl
                  have hsup : (compactBodyUnitLocal body k).locals.all
                      isSupportedScalarOrUnitTy =
                      body.locals.all isSupportedScalarOrUnitTy := by
                    dsimp [compactBodyUnitLocal]
                    exact list_all_removeAt body.locals k isSupportedScalarOrUnitTy .unit hty rfl
                  rw [callTargetAdmitted_callee_compact hiso, hext, hemp,
                    storageAnnotationsInBounds_compact hiso hnt,
                    discriminantTypesValid_compact hiso hnt,
                    castTypesValid_compact hiso hnt,
                    assignTypesValid_compact hiso hnt, hsup, hparams, ← hloc]
                  cases (!callTargetAdmitted fbody
                      { statements := bb_stmts, terminator := .call callee args dst tgt unwind, cleanup := bb_clean }
                      body args dst tgt unwind ||
                      body.isExternal || body.basicBlocks.isEmpty ||
                      !storageAnnotationsInBounds body ||
                      !discriminantTypesValid body ||
                      !castTypesValid body ||
                      !assignTypesValid body ||
                      !body.locals.all isSupportedScalarOrUnitTy) with
                  | true => exact rfl
                  | false =>
                    dsimp
                    have hcall_res : ∀ (r : Except FaultKind (List Val × List LocalSlot × MemoryState)),
                        StepResSim body callee k
                          (match r with
                           | .error fk => .fault fk
                           | .ok (argVals, clocs', mem') =>
                             match MirSemantics.getElem? clocs' dst.localId with
                             | none => .fault .unsupported
                             | some .dead => .fault .undefined
                             | some (.indirect _) => .fault .unsupported
                             | some (.partialTuple _) => .fault .unsupported
                             | some (.immediate _) =>
                               .step {
                                 frames :=
                                   { defId := callee, blockIdx := 0, stmtIdx := 0,
                                     locals := initLocalsLoop body argVals 0 body.locals,
                                     sysrootOp? := none, retDst? := some dst, retTarget? := tgt } ::
                                   { f1 with locals := clocs' } :: callers1,
                                 callerMem := cm1, mem := mem' })
                          (match r with
                           | .error fk => .fault fk
                           | .ok (argVals, clocs', mem') =>
                             match MirSemantics.getElem? clocs' dst.localId with
                             | none => .fault .unsupported
                             | some .dead => .fault .undefined
                             | some (.indirect _) => .fault .unsupported
                             | some (.partialTuple _) => .fault .unsupported
                             | some (.immediate _) =>
                               .step {
                                 frames :=
                                   { defId := callee, blockIdx := 0, stmtIdx := 0,
                                     locals := initLocalsLoop (compactBodyUnitLocal body k) argVals 0
                                       (compactBodyUnitLocal body k).locals,
                                     sysrootOp? := none, retDst? := some dst, retTarget? := tgt } ::
                                   { f2 with locals := clocs' } :: callers2,
                                 callerMem := cm1, mem := mem' }) := by
                      intro r
                      cases r with
                      | error _ => rfl
                      | ok x =>
                        let ⟨argVals, clocs', mem'⟩ := x
                        dsimp
                        apply stepResSim_of_call_dst_slot
                        intro _
                        dsimp [StepResSim]
                        refine ⟨?_, rfl, rfl⟩
                        have hloc_rem :
                            removeAt k (initLocalsLoop body argVals 0 body.locals) =
                              initLocalsLoop (compactBodyUnitLocal body k) argVals 0
                                (compactBodyUnitLocal body k).locals := by
                          have h := (initLocalsLoop_removeAt body k argVals hiso hnt 0
                            body.locals (fun i _ hne =>
                              hasStorageAnnotation_compact_ne hiso hnt hne)).1 (Nat.zero_le k)
                          rw [Nat.sub_zero] at h; exact h
                        have hslot_k : UnitSlotInv body k
                            (initLocalsLoop body argVals 0 body.locals) := by
                          have h := initLocalsLoop_getElem?_k body k argVals harg_lt 0
                            body.locals (Nat.zero_le k) (by rw [Nat.sub_zero]; exact hty)
                          rw [Nat.sub_zero] at h; exact h
                        have hf_callee : FrameSim body callee k
                            { defId := callee, blockIdx := 0, stmtIdx := 0,
                              locals := initLocalsLoop body argVals 0 body.locals,
                              sysrootOp? := none, retDst? := some dst, retTarget? := tgt }
                            { defId := callee, blockIdx := 0, stmtIdx := 0,
                              locals := initLocalsLoop (compactBodyUnitLocal body k) argVals 0
                                (compactBodyUnitLocal body k).locals,
                              sysrootOp? := none, retDst? := some dst, retTarget? := tgt } := by
                          refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                          dsimp [Option.isNone]
                          rw [Nat.beq_refl]
                          refine ⟨hloc_rem, hslot_k, ?_⟩
                          cases MirSemantics.getElem? body.basicBlocks 0 with
                          | none => rfl
                          | some bb0 => exact StmtCursorSim.zero bb0.statements
                        have hf_caller : FrameSim body callee k
                            { f1 with locals := clocs' }
                            { f2 with locals := clocs' } := by
                          refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                          rw [hnot_self]; exact ⟨rfl, hstmt⟩
                        have hrd : RetDstSim callee k { f1 with locals := clocs' }
                            { defId := callee, blockIdx := 0, stmtIdx := 0,
                              locals := initLocalsLoop body argVals 0 body.locals,
                              sysrootOp? := none, retDst? := some dst, retTarget? := tgt }
                            { defId := callee, blockIdx := 0, stmtIdx := 0,
                              locals := initLocalsLoop (compactBodyUnitLocal body k) argVals 0
                                (compactBodyUnitLocal body k).locals,
                              sysrootOp? := none, retDst? := some dst, retTarget? := tgt } := by
                          dsimp [RetDstSim]; rw [hnot_self]; rfl
                        cases hcallers with
                        | nil =>
                          exact StackSim.cons hf_callee hrd (StackSim.single hf_caller hret)
                        | single hc hcr =>
                          exact StackSim.cons hf_callee hrd
                            (StackSim.cons hf_caller hret (StackSim.single hc hcr))
                        | cons hc hcr hrest =>
                          exact StackSim.cons hf_callee hrd
                            (StackSim.cons hf_caller hret (StackSim.cons hc hcr hrest))
                    exact hcall_res _
                | inr hne =>
                  rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]
                  cases MirSemantics.getElem? p.bodies callee with
                  | none => exact rfl
                  | some cbody =>
                    dsimp [evalCallTerminator]
                    rw [← hloc]
                    cases (!callTargetAdmitted fbody
                        { statements := bb_stmts, terminator := .call callee args dst tgt unwind, cleanup := bb_clean }
                        cbody args dst tgt unwind ||
                        cbody.isExternal || cbody.basicBlocks.isEmpty ||
                        !storageAnnotationsInBounds cbody ||
                        !discriminantTypesValid cbody ||
                        !castTypesValid cbody ||
                        !assignTypesValid cbody ||
                        !cbody.locals.all isSupportedScalarOrUnitTy) with
                    | true => exact rfl
                    | false =>
                      dsimp
                      have hcall_res : ∀ (r : Except FaultKind (List Val × List LocalSlot × MemoryState)),
                          StepResSim body bIdx k
                            (match r with
                             | .error fk => .fault fk
                             | .ok (argVals, clocs', mem') =>
                               match MirSemantics.getElem? clocs' dst.localId with
                               | none => .fault .unsupported
                               | some .dead => .fault .undefined
                               | some (.indirect _) => .fault .unsupported
                               | some (.partialTuple _) => .fault .unsupported
                               | some (.immediate _) =>
                                 .step {
                                   frames :=
                                     { defId := callee, blockIdx := 0, stmtIdx := 0,
                                       locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                       sysrootOp? := none, retDst? := some dst, retTarget? := tgt } ::
                                     { f1 with locals := clocs' } :: callers1,
                                   callerMem := cm1, mem := mem' })
                            (match r with
                             | .error fk => .fault fk
                             | .ok (argVals, clocs', mem') =>
                               match MirSemantics.getElem? clocs' dst.localId with
                               | none => .fault .unsupported
                               | some .dead => .fault .undefined
                               | some (.indirect _) => .fault .unsupported
                               | some (.partialTuple _) => .fault .unsupported
                               | some (.immediate _) =>
                                 .step {
                                   frames :=
                                     { defId := callee, blockIdx := 0, stmtIdx := 0,
                                       locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                       sysrootOp? := none, retDst? := some dst, retTarget? := tgt } ::
                                     { f2 with locals := clocs' } :: callers2,
                                   callerMem := cm1, mem := mem' }) := by
                        intro r
                        cases r with
                        | error _ => rfl
                        | ok x =>
                          let ⟨argVals, clocs', mem'⟩ := x
                          dsimp
                          apply stepResSim_of_call_dst_slot
                          intro _
                          dsimp [StepResSim]
                          refine ⟨?_, rfl, rfl⟩
                          have hf_callee : FrameSim body bIdx k
                              { defId := callee, blockIdx := 0, stmtIdx := 0,
                                locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                sysrootOp? := none, retDst? := some dst, retTarget? := tgt }
                              { defId := callee, blockIdx := 0, stmtIdx := 0,
                                locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                sysrootOp? := none, retDst? := some dst, retTarget? := tgt } := by
                            refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                            dsimp [Option.isNone]
                            rw [(nat_beq_false_iff callee bIdx).mpr hne]
                            exact ⟨rfl, rfl⟩
                          have hf_caller : FrameSim body bIdx k
                              { f1 with locals := clocs' }
                              { f2 with locals := clocs' } := by
                            refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                            rw [hnot_self]; exact ⟨rfl, hstmt⟩
                          have hrd : RetDstSim bIdx k { f1 with locals := clocs' }
                              { defId := callee, blockIdx := 0, stmtIdx := 0,
                                locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                sysrootOp? := none, retDst? := some dst, retTarget? := tgt }
                              { defId := callee, blockIdx := 0, stmtIdx := 0,
                                locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                sysrootOp? := none, retDst? := some dst, retTarget? := tgt } := by
                            dsimp [RetDstSim]; rw [hnot_self]; rfl
                          cases hcallers with
                          | nil =>
                            exact StackSim.cons hf_callee hrd (StackSim.single hf_caller hret)
                          | single hc hcr =>
                            exact StackSim.cons hf_callee hrd
                              (StackSim.cons hf_caller hret (StackSim.single hc hcr))
                          | cons hc hcr hrest =>
                            exact StackSim.cons hf_callee hrd
                              (StackSim.cons hf_caller hret (StackSim.cons hc hcr hrest))
                      exact hcall_res _
              | sysrootCall op args dst tgt unwind =>
                dsimp [evalCallTerminator]
                rw [← hloc]
                let cbody := sysrootNumBody op
                cases (!callTargetAdmitted fbody
                    { statements := bb_stmts, terminator := .sysrootCall op args dst tgt unwind, cleanup := bb_clean }
                    cbody args dst tgt unwind ||
                    cbody.isExternal || cbody.basicBlocks.isEmpty ||
                    !storageAnnotationsInBounds cbody ||
                    !discriminantTypesValid cbody ||
                    !castTypesValid cbody ||
                    !assignTypesValid cbody ||
                    !cbody.locals.all isSupportedScalarOrUnitTy) with
                | true => exact rfl
                | false =>
                  dsimp
                  have hcall_res : ∀ (r : Except FaultKind (List Val × List LocalSlot × MemoryState)),
                      StepResSim body bIdx k
                        (match r with
                         | .error fk => .fault fk
                         | .ok (argVals, clocs', mem') =>
                           match MirSemantics.getElem? clocs' dst.localId with
                           | none => .fault .unsupported
                           | some .dead => .fault .undefined
                           | some (.indirect _) => .fault .unsupported
                           | some (.partialTuple _) => .fault .unsupported
                           | some (.immediate _) =>
                             .step {
                               frames :=
                                 { defId := 0, blockIdx := 0, stmtIdx := 0,
                                   locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                   sysrootOp? := some op, retDst? := some dst, retTarget? := tgt } ::
                                 { f1 with locals := clocs' } :: callers1,
                               callerMem := cm1, mem := mem' })
                        (match r with
                         | .error fk => .fault fk
                         | .ok (argVals, clocs', mem') =>
                           match MirSemantics.getElem? clocs' dst.localId with
                           | none => .fault .unsupported
                           | some .dead => .fault .undefined
                           | some (.indirect _) => .fault .unsupported
                           | some (.partialTuple _) => .fault .unsupported
                           | some (.immediate _) =>
                             .step {
                               frames :=
                                 { defId := 0, blockIdx := 0, stmtIdx := 0,
                                   locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                   sysrootOp? := some op, retDst? := some dst, retTarget? := tgt } ::
                                 { f2 with locals := clocs' } :: callers2,
                               callerMem := cm1, mem := mem' }) := by
                    intro r
                    cases r with
                    | error _ => rfl
                    | ok x =>
                      let ⟨argVals, clocs', mem'⟩ := x
                      dsimp
                      apply stepResSim_of_call_dst_slot
                      intro _
                      dsimp [StepResSim]
                      refine ⟨?_, rfl, rfl⟩
                      have hf_callee : FrameSim body bIdx k
                          { defId := 0, blockIdx := 0, stmtIdx := 0,
                            locals := initLocalsLoop cbody argVals 0 cbody.locals,
                            sysrootOp? := some op, retDst? := some dst, retTarget? := tgt }
                          { defId := 0, blockIdx := 0, stmtIdx := 0,
                            locals := initLocalsLoop cbody argVals 0 cbody.locals,
                            sysrootOp? := some op, retDst? := some dst, retTarget? := tgt } := by
                        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                        dsimp [Option.isNone]
                        exact ⟨rfl, rfl⟩
                      have hf_caller : FrameSim body bIdx k
                          { f1 with locals := clocs' }
                          { f2 with locals := clocs' } := by
                        refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                        rw [hnot_self]; exact ⟨rfl, hstmt⟩
                      have hrd : RetDstSim bIdx k { f1 with locals := clocs' }
                          { defId := 0, blockIdx := 0, stmtIdx := 0,
                            locals := initLocalsLoop cbody argVals 0 cbody.locals,
                            sysrootOp? := some op, retDst? := some dst, retTarget? := tgt }
                          { defId := 0, blockIdx := 0, stmtIdx := 0,
                            locals := initLocalsLoop cbody argVals 0 cbody.locals,
                            sysrootOp? := some op, retDst? := some dst, retTarget? := tgt } := by
                        dsimp [RetDstSim]; rw [hnot_self]; rfl
                      cases hcallers with
                      | nil =>
                        exact StackSim.cons hf_callee hrd (StackSim.single hf_caller hret)
                      | single hc hcr =>
                        exact StackSim.cons hf_callee hrd
                          (StackSim.cons hf_caller hret (StackSim.single hc hcr))
                      | cons hc hcr hrest =>
                        exact StackSim.cons hf_callee hrd
                          (StackSim.cons hf_caller hret (StackSim.cons hc hcr hrest))
                  exact hcall_res _
              | return_ =>
                cases hcallers with
                | nil =>
                  dsimp [evalTerminator]
                  rw [← hloc]
                  cases bb_clean with
                  | true => exact rfl
                  | false =>
                    dsimp
                    cases MirSemantics.getElem? f1.locals 0 with
                    | none => exact rfl
                    | some slot =>
                      cases slot with
                      | dead | partialTuple _ => exact rfl
                      | immediate ov => cases ov <;> exact rfl
                      | indirect mp =>
                        dsimp
                        cases MirSemantics.getElem? fbody.locals 0 with
                        | none => exact rfl
                        | some rty =>
                          dsimp
                          cases loadIndirect m1 rty mp with
                          | error _ => exact rfl
                          | ok ov => cases ov <;> exact rfl
                | @single c1 c2 hc hcr =>
                  exact evalNonRootReturn_sim hb hiso rfl
                    (congrArg localsHaveIndirect (Eq.symm hloc))
                    (congrArg (fun ls => MirSemantics.getElem? ls 0) (Eq.symm hloc))
                    rfl (Eq.symm hrt) hret hc
                    (fun _ _ hcf er1 er2 => StackSim.single hcf (by rw [er1, er2]; exact hcr))
                | @cons c1 c2 d1 d2 r1 r2 hc hcr hrest =>
                  exact evalNonRootReturn_sim hb hiso rfl
                    (congrArg localsHaveIndirect (Eq.symm hloc))
                    (congrArg (fun ls => MirSemantics.getElem? ls 0) (Eq.symm hloc))
                    rfl (Eq.symm hrt) hret hc
                    (fun _ _ hcf er1 er2 => StackSim.cons hcf
                      (by dsimp [RetDstSim] at hcr; dsimp [RetDstSim]; rw [er1, er2]; exact hcr) hrest)
              | goto tgt =>
                apply attachCallers_stepResSim hcallers _ hret
                dsimp [evalTerminator, jumpToBlock]
                refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
                refine ⟨hdef, rfl, hsys, hrt, ?_⟩
                rw [hnot_self]; exact ⟨hloc, rfl⟩
              | unreachable | unwindResume | coreCall _ _ _ _ _
              | callNe _ _ _ _ _ | callVia _ _ _ _ _ _ | drop _ _ _
              | unsupported =>
                apply attachCallers_stepResSim hcallers _ hret
                dsimp [evalTerminator]
              | switchInt discr targets =>
                apply attachCallers_stepResSim hcallers _ hret
                dsimp [evalTerminator]
                rw [← hloc]
                cases evalPrimitiveOperand fbody.locals f1.locals m1 discr with
                | error _ => rfl
                | ok r =>
                  let ⟨dv, ls', m'⟩ := r
                  dsimp
                  have hsw : ∀ (res : Except FaultKind BasicBlockId),
                      match
                        (match res with
                         | .error fk => StepResult.fault fk
                         | .ok tgt => jumpToBlock { f1 with locals := ls' } m' cm1 tgt),
                        (match res with
                         | .error fk => StepResult.fault fk
                         | .ok tgt => jumpToBlock { f2 with locals := ls' } m' cm1 tgt) with
                      | .step s1, .step s2 =>
                        ∃ f1' f2',
                          s1.frames = [f1'] ∧ s2.frames = [f2'] ∧
                          FrameSim body bIdx k f1' f2' ∧
                          f1'.retDst? = f1.retDst? ∧ f2'.retDst? = f2.retDst? ∧
                          s1.callerMem = s2.callerMem ∧ s1.mem = s2.mem
                      | .done o1, .done o2 => o1 = o2
                      | .fault fk1, .fault fk2 => fk1 = fk2
                      | _, _ => False := by
                    intro res
                    cases res with
                    | error _ => rfl
                    | ok tgt =>
                      dsimp [jumpToBlock]
                      refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
                      refine ⟨hdef, rfl, hsys, hrt, ?_⟩
                      rw [hnot_self]; exact ⟨rfl, rfl⟩
                  cases dv with
                  | scalar sv => exact hsw _
                  | bool b => exact hsw _
                  | char c => exact hsw _
                  | _ => exact hsw _
              | assert cond expected msg tgt unwind =>
                apply attachCallers_stepResSim hcallers _ hret
                dsimp [evalTerminator]
                rw [← hloc]
                cases evalPrimitiveOperand fbody.locals f1.locals m1 cond with
                | error _ => rfl
                | ok r =>
                  let ⟨cv, ls', m'⟩ := r
                  dsimp
                  cases cv with
                  | bool b =>
                    dsimp
                    cases (b == expected) with
                    | true =>
                      dsimp [jumpToBlock]
                      refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
                      refine ⟨hdef, rfl, hsys, hrt, ?_⟩
                      rw [hnot_self]; exact ⟨rfl, rfl⟩
                    | false => rfl
                  | _ => rfl

/-- Remaining statements in the active block of `body` for `s`, used as a
strictly decreasing measure across elided marker triples. -/
private noncomputable def stateFuel (body : Body) (s : State) : Nat :=
  match s.frames with
  | f :: _ =>
    match MirSemantics.getElem? body.basicBlocks f.blockIdx with
    | some bb => bb.statements.length - f.stmtIdx
    | none => 0
  | [] => 0

theorem sub_add3_lt_sub {len i : Nat} (hlt : i + 3 ≤ len) :
    len - (i + 3) < len - i := by
  have heq : i + (3 + (len - (i + 3))) = len := by
    rw [← Nat.add_assoc]
    exact Nat.add_sub_of_le hlt
  have h1 : len - i = 3 + (len - (i + 3)) := by
    have h2 : len - i = i + (3 + (len - (i + 3))) - i := congrArg (· - i) (Eq.symm heq)
    rw [Nat.add_sub_cancel_left] at h2
    exact h2
  rw [h1]
  exact Nat.lt_add_of_pos_left (Nat.zero_lt_succ 2)

/-- Core single-step-or-stutter theorem: from any simulated pair `(s₁, s₂)`,
either `s₁` sits at the start of an isolated 3-statement unit-marker triple
(so `p` takes 3 deterministic steps to a simulated `s₁'` with strictly smaller
remaining block suffix, while `s₂` does not move), or `p` and `p'` step in
exact lockstep with related `StepResult`s. -/
private inductive StepOrStutter (p p' : Program) (body : Body) (bIdx : DefId)
    (k : LocalId) (s1 s2 : State) : Prop where
  | stutter (s1a s1b s1' : State)
      (h1 : evalStep p 0 s1 = .step s1a)
      (h2 : evalStep p 0 s1a = .step s1b)
      (h3 : evalStep p 0 s1b = .step s1')
      (hsim' : StateSim body bIdx k s1' s2)
      (hfuel : stateFuel body s1' < stateFuel body s1) :
      StepOrStutter p p' body bIdx k s1 s2
  | lockstep
      (hres : StepResSim body bIdx k (evalStep p 0 s1) (evalStep p' 0 s2)) :
      StepOrStutter p p' body bIdx k s1 s2

private theorem evalStep_step_or_stutter_nonempty
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId}
    {s1 s2 : State} {f1 f2 : FrameState} {callers1 callers2 : List FrameState}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (hs1 : s1.frames = f1 :: callers1)
    (hs2 : s2.frames = f2 :: callers2)
    (hsim : StateSim body bIdx k s1 s2) :
    StepOrStutter p (compactProgUnitLocal p bIdx k) body bIdx k s1 s2 := by
    cases hself : (f1.sysrootOp?.isNone && Nat.beq f1.defId bIdx) with
    | false =>
      exact StepOrStutter.lockstep
        (evalStep_lockstep_non_compacted_frame hb hiso hnt hs1 hs2 hsim hself)
    | true =>
      let ⟨harg_lt, hty, hbbs⟩ := isolation_parts hiso
      have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le body.argumentCount) harg_lt
      have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
      let ⟨hstk, hcm, hm⟩ := hsim
      rw [hs1, hs2] at hstk
      have hframe_and_tail :
          FrameSim body bIdx k f1 f2 ∧
          StackSim body bIdx k callers1 callers2 ∧
          TopRetSim bIdx k callers1 f1 f2 := by
        cases hstk with
        | single hf hr => exact ⟨hf, StackSim.nil, hr⟩
        | cons hf hr hrest => exact ⟨hf, hrest, hr⟩
      let ⟨hf, hcallers, hret⟩ := hframe_and_tail
      let ⟨hdef, hblk, hsys, hrt, hbody_sim⟩ := hf
      rw [hself] at hbody_sim
      let ⟨hloc, hslot, hcur⟩ := hbody_sim
      cases hsys1 : f1.sysrootOp? with
      | some _ => rw [hsys1] at hself; cases hself
      | none =>
        rw [hsys1] at hself
        dsimp [Option.isNone] at hself
        have hdef_eq : f1.defId = bIdx := (nat_beq_true_iff _ _).mp hself
        have hact1 : activeFrameBody p f1 = some body := by
          dsimp [activeFrameBody]; rw [hsys1, hdef_eq, hb]
        have hact2 : activeFrameBody (compactProgUnitLocal p bIdx k) f2 =
            some (compactBodyUnitLocal body k) := by
          dsimp [activeFrameBody, compactProgUnitLocal]
          rw [hb, ← hsys, hsys1, ← hdef, hdef_eq,
            getElem?_replaceAt_eq p.bodies bIdx _ hb_lt]
        have hps : (compactProgUnitLocal p bIdx k).panicStrategy = p.panicStrategy ∧
            (compactProgUnitLocal p bIdx k).hasLocalPanicHandler =
              p.hasLocalPanicHandler := by
          dsimp [compactProgUnitLocal]; rw [hb]; exact ⟨rfl, rfl⟩
        cases s1 with
        | mk fr1 cm1 m1 =>
          cases s2 with
          | mk fr2 cm2 m2 =>
            dsimp at hs1 hs2 hcm hm
            subst hs1; subst hs2; subst hcm; subst hm
            cases hbb : MirSemantics.getElem? body.basicBlocks f1.blockIdx with
            | none =>
              apply StepOrStutter.lockstep
              dsimp [evalStep]
              rw [hact1, hact2, ← hblk]
              dsimp [compactBodyUnitLocal]
              rw [getElem?_map, hbb]
              rfl
            | some bb =>
              rw [hbb] at hcur
              have hbb_mem : bb ∈ body.basicBlocks := mem_of_getElem? hbb
              have hbb_nt := (list_all_iff body.basicBlocks _).mp hnt bb hbb_mem
              have hbb_iso := (hbbs bb hbb_mem).1
              have hbb_term_no := (hbbs bb hbb_mem).2
              cases cursor_classify hcur hbb_nt hbb_iso with
              | atTriple h0 h1 h2 hnext hlt =>
                let ⟨s1a, s1b, he1, he2, he3⟩ :=
                  evalStep_triple_three_steps (callers1 := callers1) (mem := m1) (callerMem := cm1)
                    hb hiso hdef_eq hsys1 hbb hslot h0 h1 h2
                refine StepOrStutter.stutter s1a s1b
                  { frames := { f1 with stmtIdx := f1.stmtIdx + 3 } :: callers1
                    callerMem := cm1, mem := m1 } he1 he2 he3 ?_ ?_
                · refine ⟨?_, rfl, rfl⟩
                  have hf' : FrameSim body bIdx k
                      { f1 with stmtIdx := f1.stmtIdx + 3 } f2 := by
                    refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                    dsimp
                    rw [hsys1, hdef_eq, Nat.beq_refl]
                    refine ⟨hloc, hslot, ?_⟩
                    rw [hbb]; exact hnext
                  cases hcallers with
                  | nil => exact StackSim.single hf' hret
                  | single hc hcr =>
                    exact StackSim.cons hf' hret (StackSim.single hc hcr)
                  | cons hc hcr hrest =>
                    exact StackSim.cons hf' hret (StackSim.cons hc hcr hrest)
                · dsimp [stateFuel]
                  rw [hbb]
                  exact sub_add3_lt_sub hlt
              | atStmt stmt h1 h2 hno hnext =>
                apply StepOrStutter.lockstep
                dsimp [evalStep]
                rw [hact1, hact2, ← hblk]
                dsimp [compactBodyUnitLocal]
                rw [getElem?_map, hbb]
                dsimp [Option.map]
                rw [h1, h2]
                apply attachCallers_stepResSim hcallers _ hret
                cases stmt with
                | nop =>
                  dsimp [evalStatement, remapStmt]
                  refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
                  refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                  dsimp; rw [hsys1, hdef_eq, Nat.beq_refl]
                  refine ⟨hloc, hslot, ?_⟩
                  rw [hbb]; exact hnext
                | placeMention _ | unsupported =>
                  dsimp [evalStatement, remapStmt]
                | storageLive id =>
                  dsimp [stmtMentionsLocal] at hno
                  have hid_ne : id ≠ k := (nat_beq_false_iff id k).mp hno
                  dsimp [evalStatement, remapStmt, compactBodyUnitLocal]
                  rw [getElem?_removeAt_remap body.locals k id hid_ne,
                    ← hloc, getElem?_removeAt_remap f1.locals k id hid_ne]
                  cases MirSemantics.getElem? body.locals id with
                  | none => rfl
                  | some lty =>
                    dsimp
                    cases MirSemantics.getElem? f1.locals id with
                    | none => rfl
                    | some old =>
                      dsimp
                      have hset := setElem?_removeAt_remap f1.locals k id
                        (liveUninitSlot lty) hid_ne
                      cases hs : MirSemantics.setElem? f1.locals id (liveUninitSlot lty) with
                      | none =>
                        rw [hs] at hset; dsimp [Option.map] at hset; rw [← hset]
                      | some ls1 =>
                        rw [hs] at hset; dsimp [Option.map] at hset; rw [← hset]; dsimp
                        cases deallocateLocal m1 old with
                        | error _ => rfl
                        | ok m1' =>
                          dsimp
                          refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
                          refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                          dsimp; rw [hsys1, hdef_eq, Nat.beq_refl]
                          refine ⟨rfl, ?_, ?_⟩
                          · dsimp [UnitSlotInv] at hslot
                            dsimp [UnitSlotInv]
                            rw [getElem?_setElem?_ne hs (Ne.symm hid_ne), hslot]
                          · rw [hbb]; exact hnext
                | storageDead id =>
                  dsimp [stmtMentionsLocal] at hno
                  have hid_ne : id ≠ k := (nat_beq_false_iff id k).mp hno
                  dsimp [evalStatement, remapStmt]
                  have hbeq0 : Nat.beq (remapLocalId k id) 0 = Nat.beq id 0 := by
                    cases hz : Nat.beq id 0 with
                    | true =>
                      have e := (nat_beq_true_iff id 0).mp hz; subst e
                      rw [remapLocalId_zero hk_pos]; rfl
                    | false =>
                      have hne0 := (nat_beq_false_iff id 0).mp hz
                      exact (nat_beq_false_iff _ 0).mpr
                        (remapLocalId_ne_zero hk_pos hne0 hid_ne)
                  rw [hbeq0]
                  cases Nat.beq id 0 with
                  | true => rfl
                  | false =>
                    dsimp
                    rw [← hloc, getElem?_removeAt_remap f1.locals k id hid_ne]
                    cases MirSemantics.getElem? f1.locals id with
                    | none => rfl
                    | some old =>
                      dsimp
                      have hset := setElem?_removeAt_remap f1.locals k id .dead hid_ne
                      cases hs : MirSemantics.setElem? f1.locals id .dead with
                      | none =>
                        rw [hs] at hset; dsimp [Option.map] at hset; rw [← hset]
                      | some ls1 =>
                        rw [hs] at hset; dsimp [Option.map] at hset; rw [← hset]; dsimp
                        cases deallocateLocal m1 old with
                        | error _ => rfl
                        | ok m1' =>
                          dsimp
                          refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
                          refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                          dsimp; rw [hsys1, hdef_eq, Nat.beq_refl]
                          refine ⟨rfl, ?_, ?_⟩
                          · dsimp [UnitSlotInv] at hslot
                            dsimp [UnitSlotInv]
                            rw [getElem?_setElem?_ne hs (Ne.symm hid_ne), hslot]
                          · rw [hbb]; exact hnext
                | assign dst rv =>
                  dsimp [stmtMentionsLocal] at hno
                  cases hdno : placeMentionsLocalV2 k dst with
                  | true => rw [hdno] at hno; cases hno
                  | false =>
                    rw [hdno] at hno
                    have hdst_ne := place_localId_ne hdno
                    dsimp [evalStatement, remapStmt, compactBodyUnitLocal]
                    rw [remapPlace_projection_isEmpty]
                    cases dst.projection.isEmpty with
                    | false => rfl
                    | true =>
                      dsimp
                      rw [remapPlace_localId, getElem?_removeAt_remap body.locals k dst.localId hdst_ne, ← hloc]
                      cases MirSemantics.getElem? body.locals dst.localId with
                      | none => rfl
                      | some dstTy =>
                        dsimp
                        have hrv := evalRvalue_remap (bodyLocals := body.locals)
                          (locals := f1.locals) (mem := m1) (dstTy := dstTy) hno
                        cases hev : evalRvalue body.locals f1.locals m1 dstTy rv with
                        | error _ => rw [hev] at hrv; rw [← hrv]
                        | ok r =>
                          let ⟨val, ls1, m1'⟩ := r
                          rw [hev] at hrv; rw [← hrv]; dsimp
                          have hwp := writePlace_remap (locals := ls1) (mem := m1')
                            (dstTy := dstTy) (val := val) hdst_ne
                          cases hw : writePlace ls1 m1' dst.localId dstTy val with
                          | error _ => rw [hw] at hwp; rw [← hwp]
                          | ok rw' =>
                            let ⟨ls2, m2'⟩ := rw'
                            rw [hw] at hwp; rw [← hwp]; dsimp
                            refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
                            refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                            dsimp; rw [hsys1, hdef_eq, Nat.beq_refl]
                            refine ⟨rfl, ?_, ?_⟩
                            · dsimp [UnitSlotInv] at hslot
                              dsimp [UnitSlotInv]
                              rw [writePlace_preserves_k hdst_ne hw,
                                evalRvalue_preserves_k hno hev, hslot]
                            · rw [hbb]; exact hnext
              | atEnd h1 hlen1 h2 hlen2 =>
                apply StepOrStutter.lockstep
                dsimp [evalStep]
                rw [hact1, hact2, ← hblk]; dsimp
                have hbb2 : MirSemantics.getElem? (compactBodyUnitLocal body k).basicBlocks f1.blockIdx =
                    some { statements := (elideUnitMarkerTriples k bb.statements).map (remapStmt k),
                           terminator := remapTerminator k bb.terminator, cleanup := bb.cleanup } := by
                  dsimp [compactBodyUnitLocal]; rw [getElem?_map, hbb]; rfl
                rw [hbb, hbb2]
                dsimp
                rw [h1, h2, hlen1, hlen2, Nat.beq_refl, Nat.beq_refl]
                dsimp
                cases bb with
                | mk bb_stmts bb_term bb_clean =>
                dsimp at hbb hbb2 hbb_term_no h1 hlen1 h2 hlen2 hcur
                dsimp
                cases bb_term with
                | call callee args dst tgt unwind =>
                  dsimp [terminatorMentionsLocalV2] at hbb_term_no
                  cases ha_no : operandListMentionsLocalV2 k args with
                  | true => rw [ha_no] at hbb_term_no; cases hbb_term_no
                  | false =>
                    rw [ha_no] at hbb_term_no
                    have hdst_ne := place_localId_ne hbb_term_no
                    dsimp [remapTerminator, compactProgUnitLocal]
                    rw [hb]
                    have hhasMove_fn : ∀ (f : Operand → Bool),
                        (∀ a, f (remapOperand k a) = f a) →
                        (args.map (remapOperand k)).any f = args.any f := by
                      intro f hf_eq
                      exact list_any_map_eq args (remapOperand k) f f (fun a _ => hf_eq a)
                    cases nat_eq_or_ne callee bIdx with
                    | inl heq =>
                      subst heq
                      rw [getElem?_replaceAt_eq p.bodies callee _ hb_lt, hb]
                      dsimp [evalCallTerminator]
                      let ⟨harg, hext, _, _, _, _, _, hparams⟩ := callee_sig_preserved hiso
                      have hemp : (compactBodyUnitLocal body k).basicBlocks.isEmpty =
                          body.basicBlocks.isEmpty := by
                        dsimp [compactBodyUnitLocal]; cases body.basicBlocks <;> rfl
                      have hsup : (compactBodyUnitLocal body k).locals.all
                          isSupportedScalarOrUnitTy =
                          body.locals.all isSupportedScalarOrUnitTy := by
                        dsimp [compactBodyUnitLocal]
                        exact list_all_removeAt body.locals k isSupportedScalarOrUnitTy .unit hty rfl
                      have hcta :
                          callTargetAdmitted (compactBodyUnitLocal body k)
                            { statements := (elideUnitMarkerTriples k bb_stmts).map (remapStmt k),
                              terminator := remapTerminator k (.call callee args dst tgt unwind),
                              cleanup := bb_clean }
                            (compactBodyUnitLocal body k) (args.map (remapOperand k))
                            (remapPlace k dst) tgt unwind =
                          callTargetAdmitted body
                            { statements := bb_stmts, terminator := .call callee args dst tgt unwind, cleanup := bb_clean }
                            body args dst tgt unwind := by
                        rw [callTargetAdmitted_callee_compact hiso]
                        exact callTargetAdmitted_caller_compact
                          (bb := { statements := bb_stmts, terminator := .call callee args dst tgt unwind, cleanup := bb_clean })
                          ha_no hbb_term_no
                      dsimp [remapTerminator] at hcta
                      rw [hcta, hext, hemp,
                        storageAnnotationsInBounds_compact hiso hnt,
                        discriminantTypesValid_compact hiso hnt,
                        castTypesValid_compact hiso hnt,
                        assignTypesValid_compact hiso hnt, hsup, hparams,
                        hhasMove_fn _ (fun a => by cases a <;> rfl), ← hloc]
                      cases (!callTargetAdmitted body
                          { statements := bb_stmts, terminator := .call callee args dst tgt unwind, cleanup := bb_clean }
                          body args dst tgt unwind ||
                          body.isExternal || body.basicBlocks.isEmpty ||
                          !storageAnnotationsInBounds body ||
                          !discriminantTypesValid body ||
                          !castTypesValid body ||
                          !assignTypesValid body ||
                          !body.locals.all isSupportedScalarOrUnitTy) with
                      | true => exact rfl
                      | false =>
                        dsimp
                        have hcall_hm : ∀ (hm : Bool),
                            StepResSim body callee k
                              (match evalCallArgs body.locals f1.locals m1 hm args
                                  ((body.locals.drop 1).take body.argumentCount) with
                               | .error fk => .fault fk
                               | .ok (argVals, clocs', mem') =>
                                 match MirSemantics.getElem? clocs' dst.localId with
                                 | none => .fault .unsupported
                                 | some .dead => .fault .undefined
                                 | some (.indirect _) => .fault .unsupported
                                 | some (.partialTuple _) => .fault .unsupported
                                 | some (.immediate _) =>
                                   .step {
                                     frames :=
                                       { defId := callee, blockIdx := 0, stmtIdx := 0,
                                         locals := initLocalsLoop body argVals 0 body.locals,
                                         sysrootOp? := none, retDst? := some dst, retTarget? := tgt } ::
                                       { f1 with locals := clocs' } :: callers1,
                                     callerMem := cm1, mem := mem' })
                              (match evalCallArgs (compactBodyUnitLocal body k).locals (removeAt k f1.locals) m1 hm
                                  (args.map (remapOperand k))
                                  ((body.locals.drop 1).take body.argumentCount) with
                               | .error fk => .fault fk
                               | .ok (argVals, clocs', mem') =>
                                 match MirSemantics.getElem? clocs' (remapPlace k dst).localId with
                                 | none => .fault .unsupported
                                 | some .dead => .fault .undefined
                                 | some (.indirect _) => .fault .unsupported
                                 | some (.partialTuple _) => .fault .unsupported
                                 | some (.immediate _) =>
                                   .step {
                                     frames :=
                                       { defId := callee, blockIdx := 0, stmtIdx := 0,
                                         locals := initLocalsLoop (compactBodyUnitLocal body k) argVals 0
                                           (compactBodyUnitLocal body k).locals,
                                         sysrootOp? := none, retDst? := some (remapPlace k dst),
                                         retTarget? := tgt } ::
                                       { f2 with locals := clocs' } :: callers2,
                                     callerMem := cm1, mem := mem' }) := by
                          intro hm
                          have hca := evalCallArgs_remap (callerLocals := body.locals)
                            (locals := f1.locals) (mem := m1) (hasMove := hm)
                            (paramTys := (body.locals.drop 1).take body.argumentCount) ha_no
                          have hloc_c : (compactBodyUnitLocal body k).locals = removeAt k body.locals := rfl
                          rw [hloc_c]
                          cases hea : evalCallArgs body.locals f1.locals m1 hm
                              args ((body.locals.drop 1).take body.argumentCount) with
                          | error _ => rw [hea] at hca; rw [← hca]; rfl
                          | ok r =>
                            let ⟨argVals, clocs', mem'⟩ := r
                            rw [hea] at hca; rw [← hca]; dsimp
                            rw [remapPlace_localId, getElem?_removeAt_remap clocs' k dst.localId hdst_ne]
                            cases MirSemantics.getElem? clocs' dst.localId with
                            | none => exact rfl
                            | some slot =>
                              cases slot with
                              | dead | indirect _ | partialTuple _ => exact rfl
                              | immediate _ =>
                                dsimp [StepResSim]
                                refine ⟨?_, rfl, rfl⟩
                                have hloc_rem :
                                    removeAt k (initLocalsLoop body argVals 0 body.locals) =
                                      initLocalsLoop (compactBodyUnitLocal body k) argVals 0
                                        (compactBodyUnitLocal body k).locals := by
                                  have h := (initLocalsLoop_removeAt body k argVals hiso hnt 0
                                    body.locals (fun i _ hne =>
                                      hasStorageAnnotation_compact_ne hiso hnt hne)).1 (Nat.zero_le k)
                                  rw [Nat.sub_zero] at h; exact h
                                have hslot_k : UnitSlotInv body k
                                    (initLocalsLoop body argVals 0 body.locals) := by
                                  have h := initLocalsLoop_getElem?_k body k argVals harg_lt 0
                                    body.locals (Nat.zero_le k) (by rw [Nat.sub_zero]; exact hty)
                                  rw [Nat.sub_zero] at h; exact h
                                have hf_callee : FrameSim body callee k
                                    { defId := callee, blockIdx := 0, stmtIdx := 0,
                                      locals := initLocalsLoop body argVals 0 body.locals,
                                      sysrootOp? := none, retDst? := some dst, retTarget? := tgt }
                                    { defId := callee, blockIdx := 0, stmtIdx := 0,
                                      locals := initLocalsLoop (compactBodyUnitLocal body k) argVals 0
                                        (compactBodyUnitLocal body k).locals,
                                      sysrootOp? := none, retDst? := some (remapPlace k dst),
                                      retTarget? := tgt } := by
                                  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                                  dsimp [Option.isNone]; rw [Nat.beq_refl]
                                  refine ⟨hloc_rem, hslot_k, ?_⟩
                                  cases MirSemantics.getElem? body.basicBlocks 0 with
                                  | none => rfl
                                  | some bb0 => exact StmtCursorSim.zero bb0.statements
                                have hf_caller : FrameSim body callee k
                                    { f1 with locals := clocs' }
                                    { f2 with locals := removeAt k clocs' } := by
                                  refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                                  dsimp; rw [hsys1, hdef_eq, Nat.beq_refl]
                                  refine ⟨rfl, ?_, ?_⟩
                                  · dsimp [UnitSlotInv] at hslot
                                    dsimp [UnitSlotInv]
                                    rw [evalCallArgs_preserves_k ha_no hea, hslot]
                                  · rw [hbb]; exact hcur
                                have hrd : RetDstSim callee k { f1 with locals := clocs' }
                                    { defId := callee, blockIdx := 0, stmtIdx := 0,
                                      locals := initLocalsLoop body argVals 0 body.locals,
                                      sysrootOp? := none, retDst? := some dst, retTarget? := tgt }
                                    { defId := callee, blockIdx := 0, stmtIdx := 0,
                                      locals := initLocalsLoop (compactBodyUnitLocal body k) argVals 0
                                        (compactBodyUnitLocal body k).locals,
                                      sysrootOp? := none, retDst? := some (remapPlace k dst),
                                      retTarget? := tgt } := by
                                  dsimp [RetDstSim, Option.isNone]
                                  rw [hsys1, hdef_eq, Nat.beq_refl]
                                  exact ⟨rfl, hbb_term_no⟩
                                cases hcallers with
                                | nil =>
                                  exact StackSim.cons hf_callee hrd (StackSim.single hf_caller hret)
                                | single hc hcr =>
                                  exact StackSim.cons hf_callee hrd
                                    (StackSim.cons hf_caller hret (StackSim.single hc hcr))
                                | cons hc hcr hrest =>
                                  exact StackSim.cons hf_callee hrd
                                    (StackSim.cons hf_caller hret (StackSim.cons hc hcr hrest))
                        exact hcall_hm _
                    | inr hne =>
                      rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]
                      cases MirSemantics.getElem? p.bodies callee with
                      | none => exact rfl
                      | some cbody =>
                        dsimp [evalCallTerminator]
                        have hcta := callTargetAdmitted_caller_compact
                          (callerBody := body)
                          (bb := { statements := bb_stmts, terminator := .call callee args dst tgt unwind, cleanup := bb_clean })
                          (calleeBody := cbody) (target := tgt) (unwind := unwind) ha_no hbb_term_no
                        dsimp [remapTerminator] at hcta
                        rw [hcta, hhasMove_fn _ (fun a => by cases a <;> rfl), ← hloc]
                        cases (!callTargetAdmitted body
                            { statements := bb_stmts, terminator := .call callee args dst tgt unwind, cleanup := bb_clean }
                            cbody args dst tgt unwind ||
                            cbody.isExternal || cbody.basicBlocks.isEmpty ||
                            !storageAnnotationsInBounds cbody ||
                            !discriminantTypesValid cbody ||
                            !castTypesValid cbody ||
                            !assignTypesValid cbody ||
                            !cbody.locals.all isSupportedScalarOrUnitTy) with
                        | true => exact rfl
                        | false =>
                          dsimp
                          have hcall_hm : ∀ (hm : Bool),
                              StepResSim body bIdx k
                                (match evalCallArgs body.locals f1.locals m1 hm args
                                    ((cbody.locals.drop 1).take cbody.argumentCount) with
                                 | .error fk => .fault fk
                                 | .ok (argVals, clocs', mem') =>
                                   match MirSemantics.getElem? clocs' dst.localId with
                                   | none => .fault .unsupported
                                   | some .dead => .fault .undefined
                                   | some (.indirect _) => .fault .unsupported
                                   | some (.partialTuple _) => .fault .unsupported
                                   | some (.immediate _) =>
                                     .step {
                                       frames :=
                                         { defId := callee, blockIdx := 0, stmtIdx := 0,
                                           locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                           sysrootOp? := none, retDst? := some dst, retTarget? := tgt } ::
                                         { f1 with locals := clocs' } :: callers1,
                                       callerMem := cm1, mem := mem' })
                                (match evalCallArgs (compactBodyUnitLocal body k).locals (removeAt k f1.locals) m1 hm
                                    (args.map (remapOperand k))
                                    ((cbody.locals.drop 1).take cbody.argumentCount) with
                                 | .error fk => .fault fk
                                 | .ok (argVals, clocs', mem') =>
                                   match MirSemantics.getElem? clocs' (remapPlace k dst).localId with
                                   | none => .fault .unsupported
                                   | some .dead => .fault .undefined
                                   | some (.indirect _) => .fault .unsupported
                                   | some (.partialTuple _) => .fault .unsupported
                                   | some (.immediate _) =>
                                     .step {
                                       frames :=
                                         { defId := callee, blockIdx := 0, stmtIdx := 0,
                                           locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                           sysrootOp? := none, retDst? := some (remapPlace k dst),
                                           retTarget? := tgt } ::
                                         { f2 with locals := clocs' } :: callers2,
                                       callerMem := cm1, mem := mem' }) := by
                            intro hm
                            have hca := evalCallArgs_remap (callerLocals := body.locals)
                              (locals := f1.locals) (mem := m1) (hasMove := hm)
                              (paramTys := (cbody.locals.drop 1).take cbody.argumentCount) ha_no
                            have hloc_c : (compactBodyUnitLocal body k).locals = removeAt k body.locals := rfl
                            rw [hloc_c]
                            cases hea : evalCallArgs body.locals f1.locals m1 hm
                                args ((cbody.locals.drop 1).take cbody.argumentCount) with
                            | error _ => rw [hea] at hca; rw [← hca]; rfl
                            | ok r =>
                              let ⟨argVals, clocs', mem'⟩ := r
                              rw [hea] at hca; rw [← hca]; dsimp
                              rw [remapPlace_localId, getElem?_removeAt_remap clocs' k dst.localId hdst_ne]
                              cases MirSemantics.getElem? clocs' dst.localId with
                              | none => exact rfl
                              | some slot =>
                                cases slot with
                                | dead | indirect _ | partialTuple _ => exact rfl
                                | immediate _ =>
                                  dsimp [StepResSim]
                                  refine ⟨?_, rfl, rfl⟩
                                  have hf_callee : FrameSim body bIdx k
                                      { defId := callee, blockIdx := 0, stmtIdx := 0,
                                        locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                        sysrootOp? := none, retDst? := some dst, retTarget? := tgt }
                                      { defId := callee, blockIdx := 0, stmtIdx := 0,
                                        locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                        sysrootOp? := none, retDst? := some (remapPlace k dst),
                                        retTarget? := tgt } := by
                                    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                                    dsimp [Option.isNone]
                                    rw [(nat_beq_false_iff callee bIdx).mpr hne]
                                    exact ⟨rfl, rfl⟩
                                  have hf_caller : FrameSim body bIdx k
                                      { f1 with locals := clocs' }
                                      { f2 with locals := removeAt k clocs' } := by
                                    refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                                    dsimp; rw [hsys1, hdef_eq, Nat.beq_refl]
                                    refine ⟨rfl, ?_, ?_⟩
                                    · dsimp [UnitSlotInv] at hslot
                                      dsimp [UnitSlotInv]
                                      rw [evalCallArgs_preserves_k ha_no hea, hslot]
                                    · rw [hbb]; exact hcur
                                  have hrd : RetDstSim bIdx k { f1 with locals := clocs' }
                                      { defId := callee, blockIdx := 0, stmtIdx := 0,
                                        locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                        sysrootOp? := none, retDst? := some dst, retTarget? := tgt }
                                      { defId := callee, blockIdx := 0, stmtIdx := 0,
                                        locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                        sysrootOp? := none, retDst? := some (remapPlace k dst),
                                        retTarget? := tgt } := by
                                    dsimp [RetDstSim, Option.isNone]
                                    rw [hsys1, hdef_eq, Nat.beq_refl]
                                    exact ⟨rfl, hbb_term_no⟩
                                  cases hcallers with
                                  | nil =>
                                    exact StackSim.cons hf_callee hrd (StackSim.single hf_caller hret)
                                  | single hc hcr =>
                                    exact StackSim.cons hf_callee hrd
                                      (StackSim.cons hf_caller hret (StackSim.single hc hcr))
                                  | cons hc hcr hrest =>
                                    exact StackSim.cons hf_callee hrd
                                      (StackSim.cons hf_caller hret (StackSim.cons hc hcr hrest))
                          exact hcall_hm _
                | sysrootCall op args dst tgt unwind =>
                  dsimp [terminatorMentionsLocalV2] at hbb_term_no
                  cases ha_no : operandListMentionsLocalV2 k args with
                  | true => rw [ha_no] at hbb_term_no; cases hbb_term_no
                  | false =>
                    rw [ha_no] at hbb_term_no
                    have hdst_ne := place_localId_ne hbb_term_no
                    dsimp [remapTerminator, evalCallTerminator]
                    let cbody := sysrootNumBody op
                    have hhasMove_fn : ∀ (f : Operand → Bool),
                        (∀ a, f (remapOperand k a) = f a) →
                        (args.map (remapOperand k)).any f = args.any f := by
                      intro f hf_eq
                      exact list_any_map_eq args (remapOperand k) f f (fun a _ => hf_eq a)
                    have hcta := callTargetAdmitted_caller_compact
                      (callerBody := body)
                      (bb := { statements := bb_stmts, terminator := .sysrootCall op args dst tgt unwind, cleanup := bb_clean })
                      (calleeBody := cbody) (target := tgt) (unwind := unwind) ha_no hbb_term_no
                    dsimp [remapTerminator] at hcta
                    rw [hcta, hhasMove_fn _ (fun a => by cases a <;> rfl), ← hloc]
                    cases (!callTargetAdmitted body
                        { statements := bb_stmts, terminator := .sysrootCall op args dst tgt unwind, cleanup := bb_clean }
                        cbody args dst tgt unwind ||
                        cbody.isExternal || cbody.basicBlocks.isEmpty ||
                        !storageAnnotationsInBounds cbody ||
                        !discriminantTypesValid cbody ||
                        !castTypesValid cbody ||
                        !assignTypesValid cbody ||
                        !cbody.locals.all isSupportedScalarOrUnitTy) with
                    | true => exact rfl
                    | false =>
                      dsimp
                      have hcall_hm : ∀ (hm : Bool),
                          StepResSim body bIdx k
                            (match evalCallArgs body.locals f1.locals m1 hm args
                                ((cbody.locals.drop 1).take cbody.argumentCount) with
                             | .error fk => .fault fk
                             | .ok (argVals, clocs', mem') =>
                               match MirSemantics.getElem? clocs' dst.localId with
                               | none => .fault .unsupported
                               | some .dead => .fault .undefined
                               | some (.indirect _) => .fault .unsupported
                               | some (.partialTuple _) => .fault .unsupported
                               | some (.immediate _) =>
                                 .step {
                                   frames :=
                                     { defId := 0, blockIdx := 0, stmtIdx := 0,
                                       locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                       sysrootOp? := some op, retDst? := some dst, retTarget? := tgt } ::
                                     { f1 with locals := clocs' } :: callers1,
                                   callerMem := cm1, mem := mem' })
                            (match evalCallArgs (compactBodyUnitLocal body k).locals (removeAt k f1.locals) m1 hm
                                (args.map (remapOperand k))
                                ((cbody.locals.drop 1).take cbody.argumentCount) with
                             | .error fk => .fault fk
                             | .ok (argVals, clocs', mem') =>
                               match MirSemantics.getElem? clocs' (remapPlace k dst).localId with
                               | none => .fault .unsupported
                               | some .dead => .fault .undefined
                               | some (.indirect _) => .fault .unsupported
                               | some (.partialTuple _) => .fault .unsupported
                               | some (.immediate _) =>
                                 .step {
                                   frames :=
                                     { defId := 0, blockIdx := 0, stmtIdx := 0,
                                       locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                       sysrootOp? := some op, retDst? := some (remapPlace k dst),
                                       retTarget? := tgt } ::
                                     { f2 with locals := clocs' } :: callers2,
                                   callerMem := cm1, mem := mem' }) := by
                        intro hm
                        have hca := evalCallArgs_remap (callerLocals := body.locals)
                          (locals := f1.locals) (mem := m1) (hasMove := hm)
                          (paramTys := (cbody.locals.drop 1).take cbody.argumentCount) ha_no
                        have hloc_c : (compactBodyUnitLocal body k).locals = removeAt k body.locals := rfl
                        rw [hloc_c]
                        cases hea : evalCallArgs body.locals f1.locals m1 hm
                            args ((cbody.locals.drop 1).take cbody.argumentCount) with
                        | error _ => rw [hea] at hca; rw [← hca]; rfl
                        | ok r =>
                          let ⟨argVals, clocs', mem'⟩ := r
                          rw [hea] at hca; rw [← hca]; dsimp
                          rw [remapPlace_localId, getElem?_removeAt_remap clocs' k dst.localId hdst_ne]
                          cases MirSemantics.getElem? clocs' dst.localId with
                          | none => exact rfl
                          | some slot =>
                            cases slot with
                            | dead | indirect _ | partialTuple _ => exact rfl
                            | immediate _ =>
                              dsimp [StepResSim]
                              refine ⟨?_, rfl, rfl⟩
                              have hf_callee : FrameSim body bIdx k
                                  { defId := 0, blockIdx := 0, stmtIdx := 0,
                                    locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                    sysrootOp? := some op, retDst? := some dst, retTarget? := tgt }
                                  { defId := 0, blockIdx := 0, stmtIdx := 0,
                                    locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                    sysrootOp? := some op, retDst? := some (remapPlace k dst),
                                    retTarget? := tgt } := by
                                refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                                dsimp [Option.isNone]; exact ⟨rfl, rfl⟩
                              have hf_caller : FrameSim body bIdx k
                                  { f1 with locals := clocs' }
                                  { f2 with locals := removeAt k clocs' } := by
                                refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                                dsimp; rw [hsys1, hdef_eq, Nat.beq_refl]
                                refine ⟨rfl, ?_, ?_⟩
                                · dsimp [UnitSlotInv] at hslot
                                  dsimp [UnitSlotInv]
                                  rw [evalCallArgs_preserves_k ha_no hea, hslot]
                                · rw [hbb]; exact hcur
                              have hrd : RetDstSim bIdx k { f1 with locals := clocs' }
                                  { defId := 0, blockIdx := 0, stmtIdx := 0,
                                    locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                    sysrootOp? := some op, retDst? := some dst, retTarget? := tgt }
                                  { defId := 0, blockIdx := 0, stmtIdx := 0,
                                    locals := initLocalsLoop cbody argVals 0 cbody.locals,
                                    sysrootOp? := some op, retDst? := some (remapPlace k dst),
                                    retTarget? := tgt } := by
                                dsimp [RetDstSim, Option.isNone]
                                rw [hsys1, hdef_eq, Nat.beq_refl]
                                exact ⟨rfl, hbb_term_no⟩
                              cases hcallers with
                              | nil =>
                                exact StackSim.cons hf_callee hrd (StackSim.single hf_caller hret)
                              | single hc hcr =>
                                exact StackSim.cons hf_callee hrd
                                  (StackSim.cons hf_caller hret (StackSim.single hc hcr))
                              | cons hc hcr hrest =>
                                exact StackSim.cons hf_callee hrd
                                  (StackSim.cons hf_caller hret (StackSim.cons hc hcr hrest))
                      exact hcall_hm _
                | return_ =>
                  dsimp [remapTerminator]
                  have hloc0 : MirSemantics.getElem? f2.locals 0 =
                      MirSemantics.getElem? f1.locals 0 := by
                    rw [← hloc]; exact getElem?_removeAt_lt f1.locals k 0 hk_pos
                  have hty0 : MirSemantics.getElem? (removeAt k body.locals) 0 =
                      MirSemantics.getElem? body.locals 0 :=
                    getElem?_removeAt_lt body.locals k 0 hk_pos
                  have hind : localsHaveIndirect f2.locals = localsHaveIndirect f1.locals := by
                    rw [← hloc]; exact unitSlotInv_not_indirect hslot
                  cases hcallers with
                  | nil =>
                    dsimp [evalTerminator, compactBodyUnitLocal]
                    rw [hloc0, hty0]
                    cases bb_clean with
                    | true => exact rfl
                    | false =>
                      dsimp
                      cases MirSemantics.getElem? f1.locals 0 with
                      | none => exact rfl
                      | some slot =>
                        cases slot with
                        | dead | partialTuple _ => exact rfl
                        | immediate ov => cases ov <;> exact rfl
                        | indirect mp =>
                          dsimp
                          cases MirSemantics.getElem? body.locals 0 with
                          | none => exact rfl
                          | some rty =>
                            dsimp
                            cases loadIndirect m1 rty mp with
                            | error _ => exact rfl
                            | ok ov => cases ov <;> exact rfl
                  | @single c1 c2 hc hcr =>
                    exact evalNonRootReturn_sim hb hiso rfl hind hloc0 hty0 (Eq.symm hrt) hret hc
                      (fun _ _ hcf er1 er2 => StackSim.single hcf (by rw [er1, er2]; exact hcr))
                  | @cons c1 c2 d1 d2 r1 r2 hc hcr hrest =>
                    exact evalNonRootReturn_sim hb hiso rfl hind hloc0 hty0 (Eq.symm hrt) hret hc
                      (fun _ _ hcf er1 er2 => StackSim.cons hcf
                        (by dsimp [RetDstSim] at hcr; dsimp [RetDstSim]; rw [er1, er2]; exact hcr) hrest)
                | goto tgt =>
                  apply attachCallers_stepResSim hcallers _ hret
                  dsimp [remapTerminator, evalTerminator, jumpToBlock]
                  refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
                  refine ⟨hdef, rfl, hsys, hrt, ?_⟩
                  dsimp; rw [hsys1, hdef_eq, Nat.beq_refl]
                  refine ⟨hloc, hslot, ?_⟩
                  cases MirSemantics.getElem? body.basicBlocks tgt with
                  | none => rfl
                  | some bb' => exact StmtCursorSim.zero bb'.statements
                | unreachable | unwindResume | coreCall _ _ _ _ _
                | callNe _ _ _ _ _ | callVia _ _ _ _ _ _ | drop _ _ _
                | unsupported =>
                  apply attachCallers_stepResSim hcallers _ hret
                  dsimp [remapTerminator, evalTerminator]
                | switchInt discr targets =>
                  dsimp [terminatorMentionsLocalV2] at hbb_term_no
                  apply attachCallers_stepResSim hcallers _ hret
                  dsimp [remapTerminator, evalTerminator, compactBodyUnitLocal]
                  have hpo := evalPrimitiveOperand_remap (bodyLocals := body.locals)
                    (locals := f1.locals) (mem := m1) hbb_term_no
                  rw [← hloc]
                  cases hev : evalPrimitiveOperand body.locals f1.locals m1 discr with
                  | error _ => rw [hev] at hpo; rw [← hpo]
                  | ok r =>
                    let ⟨dv, ls', m'⟩ := r
                    rw [hev] at hpo; rw [← hpo]; dsimp
                    have hsw : ∀ (res : Except FaultKind BasicBlockId),
                        match
                          (match res with
                           | .error fk => StepResult.fault fk
                           | .ok tgt => jumpToBlock { f1 with locals := ls' } m' cm1 tgt),
                          (match res with
                           | .error fk => StepResult.fault fk
                           | .ok tgt => jumpToBlock { f2 with locals := removeAt k ls' } m' cm1 tgt) with
                        | .step s1, .step s2 =>
                          ∃ f1' f2',
                            s1.frames = [f1'] ∧ s2.frames = [f2'] ∧
                            FrameSim body bIdx k f1' f2' ∧
                            f1'.retDst? = f1.retDst? ∧ f2'.retDst? = f2.retDst? ∧
                            s1.callerMem = s2.callerMem ∧ s1.mem = s2.mem
                        | .done o1, .done o2 => o1 = o2
                        | .fault fk1, .fault fk2 => fk1 = fk2
                        | _, _ => False := by
                      intro res
                      cases res with
                      | error _ => rfl
                      | ok tgt =>
                        dsimp [jumpToBlock]
                        refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
                        refine ⟨hdef, rfl, hsys, hrt, ?_⟩
                        dsimp; rw [hsys1, hdef_eq, Nat.beq_refl]
                        refine ⟨rfl, ?_, ?_⟩
                        · dsimp [UnitSlotInv] at hslot
                          dsimp [UnitSlotInv]
                          rw [evalPrimitiveOperand_preserves_k hbb_term_no hev, hslot]
                        · cases MirSemantics.getElem? body.basicBlocks tgt with
                          | none => rfl
                          | some bb' => exact StmtCursorSim.zero bb'.statements
                    cases dv with
                    | scalar sv => exact hsw _
                    | bool b => exact hsw _
                    | char c => exact hsw _
                    | _ => exact hsw _
                | assert cond expected msg tgt unwind =>
                  dsimp [terminatorMentionsLocalV2] at hbb_term_no
                  apply attachCallers_stepResSim hcallers _ hret
                  dsimp [remapTerminator, evalTerminator, compactBodyUnitLocal]
                  have hpo := evalPrimitiveOperand_remap (bodyLocals := body.locals)
                    (locals := f1.locals) (mem := m1) hbb_term_no
                  rw [← hloc]
                  cases hev : evalPrimitiveOperand body.locals f1.locals m1 cond with
                  | error _ => rw [hev] at hpo; rw [← hpo]
                  | ok r =>
                    let ⟨cv, ls', m'⟩ := r
                    rw [hev] at hpo; rw [← hpo]; dsimp
                    cases cv with
                    | bool b =>
                      dsimp
                      cases (b == expected) with
                      | true =>
                        dsimp [jumpToBlock]
                        refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
                        refine ⟨hdef, rfl, hsys, hrt, ?_⟩
                        dsimp; rw [hsys1, hdef_eq, Nat.beq_refl]
                        refine ⟨rfl, ?_, ?_⟩
                        · dsimp [UnitSlotInv] at hslot
                          dsimp [UnitSlotInv]
                          rw [evalPrimitiveOperand_preserves_k hbb_term_no hev, hslot]
                        · cases MirSemantics.getElem? body.basicBlocks tgt with
                          | none => rfl
                          | some bb' => exact StmtCursorSim.zero bb'.statements
                      | false => rfl
                    | _ => rfl

private theorem evalStep_step_or_stutter
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId}
    {s1 s2 : State}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (hsim : StateSim body bIdx k s1 s2) :
    StepOrStutter p (compactProgUnitLocal p bIdx k) body bIdx k s1 s2 := by
  cases s1 with
  | mk fr1 cm1 m1 =>
    cases s2 with
    | mk fr2 cm2 m2 =>
      let ⟨hstk, hcm, hm⟩ := hsim
      dsimp at hstk hcm hm
      subst hcm; subst hm
      cases hstk with
      | nil =>
        apply StepOrStutter.lockstep
        dsimp [evalStep, StepResSim]
      | @single f1 f2 hf hret =>
        exact evalStep_step_or_stutter_nonempty (f1 := f1) (f2 := f2) (callers1 := []) (callers2 := [])
          hb hiso hnt rfl rfl ⟨StackSim.single hf hret, rfl, rfl⟩
      | @cons f1 f2 c1 c2 r1 r2 hf hret hrest =>
        exact evalStep_step_or_stutter_nonempty (f1 := f1) (f2 := f2)
          (callers1 := c1 :: r1) (callers2 := c2 :: r2)
          hb hiso hnt rfl rfl ⟨StackSim.cons hf hret hrest, rfl, rfl⟩

/-! ## Section 6: Finite Stutter Skipping, Trace Equivalence, and Divergence -/

/-- Determinism of `Step p s res`: since `ValidChoice p s c` is `c = 0`,
`Step p s res ↔ evalStep p 0 s = res`. -/
private theorem step_iff_evalStep_zero {p : Program} {s : State}
    {res : StepResult State TerminalOut} :
    Step p s res ↔ evalStep p 0 s = res := by
  constructor
  · intro h_rintro
    let ⟨c, hc, hev⟩ := h_rintro
    dsimp [ValidChoice] at hc; subst hc; exact hev
  · intro hev
    exact ⟨0, rfl, hev⟩

private theorem reaches_trans {p : Program} {s1 s2 s3 : State}
    (h12 : Reaches p s1 s2) (h23 : Reaches p s2 s3) :
    Reaches p s1 s3 := by
  induction h23 with
  | refl => exact h12
  | tail _ hstep ih => exact Reaches.tail ih hstep

private inductive ReachesN (p : Program) : Nat → State → State → Prop where
  | zero (s : State) : ReachesN p 0 s s
  | succ {n : Nat} {s1 s2 s3 : State} :
      Step p s1 (.step s2) →
      ReachesN p n s2 s3 →
      ReachesN p (n + 1) s1 s3

private theorem reaches_of_reachesN {p : Program} {n : Nat} {s1 s2 : State}
    (h : ReachesN p n s1 s2) : Reaches p s1 s2 := by
  induction h with
  | zero s => exact Reaches.refl s
  | succ hstep _ ih =>
    exact reaches_trans (Reaches.tail (Reaches.refl _) hstep) ih

private theorem reachesN_tail {p : Program} {n : Nat} {s1 s2 s3 : State}
    (h12 : ReachesN p n s1 s2) (h23 : Step p s2 (.step s3)) :
    ReachesN p (n + 1) s1 s3 := by
  induction h12 with
  | zero s => exact ReachesN.succ h23 (ReachesN.zero s3)
  | succ hstep _ ih => exact ReachesN.succ hstep (ih h23)

private theorem exists_reachesN_of_reaches {p : Program} {s1 s2 : State}
    (h : Reaches p s1 s2) : ∃ n, ReachesN p n s1 s2 := by
  induction h with
  | refl => exact ⟨0, ReachesN.zero _⟩
  | tail _ hstep ih =>
    let ⟨n, hn⟩ := ih
    exact ⟨n + 1, reachesN_tail hn hstep⟩

/-- Deterministic infinite execution trace starting from `s0`. -/
private noncomputable def detTrace (p : Program) (s0 : State) : Nat → State
  | 0 => s0
  | n + 1 =>
    match evalStep p 0 (detTrace p s0 n) with
    | .step s' => s'
    | _ => detTrace p s0 n

private theorem detTrace_step_eq {p : Program} {s0 s' : State} {n : Nat}
    (hev : evalStep p 0 (detTrace p s0 n) = .step s') :
    detTrace p s0 (n + 1) = s' := by
  dsimp [detTrace]
  rw [hev]

/-- Bounded-fuel stutter skipping: starting from any `StateSim s1 s2`, advance
`p` through `0, 3, 6, ...` deterministic triple steps until reaching a
simulated state `s1'` where `p` and `p'` step in lockstep. -/
private theorem skip_triples_to_lockstep
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    ∀ (fuel : Nat) (s1 s2 : State),
      stateFuel body s1 ≤ fuel →
      StateSim body bIdx k s1 s2 →
      ∃ (d : Nat) (s1' : State),
        Reaches p s1 s1' ∧
        StateSim body bIdx k s1' s2 ∧
        StepResSim body bIdx k (evalStep p 0 s1')
          (evalStep (compactProgUnitLocal p bIdx k) 0 s2) ∧
        (∀ (s0 : State) (N : Nat),
          detTrace p s0 N = s1 →
          detTrace p s0 (N + d) = s1' ∧
          ∀ j, j < d →
            Step p (detTrace p s0 (N + j)) (.step (detTrace p s0 (N + j + 1)))) ∧
        (∀ (n : Nat) (trace : Nat → State),
          trace n = s1 →
          (∀ m, Step p (trace m) (.step (trace (m + 1)))) →
          trace (n + d) = s1') := by
  intro fuel
  induction fuel with
  | zero =>
    intro s1 s2 hfuel hsim
    cases evalStep_step_or_stutter hb hiso hnt hsim with
    | lockstep hres =>
      refine ⟨0, s1, Reaches.refl s1, hsim, hres, ?_, ?_⟩
      · intro s0 N hN
        refine ⟨by rw [Nat.add_zero]; exact hN, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
      · intro n trace htn _
        rw [Nat.add_zero]; exact htn
    | stutter _ _ _ _ _ _ _ hlt =>
      have hlt0 : stateFuel body _ < 0 := Nat.lt_of_lt_of_le hlt hfuel
      exact False.elim (Nat.not_lt_zero _ hlt0)
  | succ n ih =>
    intro s1 s2 hfuel hsim
    cases evalStep_step_or_stutter hb hiso hnt hsim with
    | lockstep hres =>
      refine ⟨0, s1, Reaches.refl s1, hsim, hres, ?_, ?_⟩
      · intro s0 N hN
        refine ⟨by rw [Nat.add_zero]; exact hN, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
      · intro m trace htm _
        rw [Nat.add_zero]; exact htm
    | stutter s1a s1b s1_mid he1 he2 he3 hsim_mid hlt =>
      have hfuel_mid : stateFuel body s1_mid ≤ n :=
        Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_of_lt hlt) hfuel)
      let ⟨d, s1', hreach, hsim', hres', hdet, htr⟩ := ih s1_mid s2 hfuel_mid hsim_mid
      have hreach3 : Reaches p s1 s1_mid :=
        Reaches.tail
          (Reaches.tail
            (Reaches.tail (Reaches.refl s1) (step_iff_evalStep_zero.mpr he1))
            (step_iff_evalStep_zero.mpr he2))
          (step_iff_evalStep_zero.mpr he3)
      refine ⟨d + 3, s1', reaches_trans hreach3 hreach, hsim', hres', ?_, ?_⟩
      · intro s0 N hN
        have hstep1 : evalStep p 0 (detTrace p s0 N) = .step s1a := by
          rw [hN]; exact he1
        have hN1 : detTrace p s0 (N + 1) = s1a := detTrace_step_eq hstep1
        have hstep2 : evalStep p 0 (detTrace p s0 (N + 1)) = .step s1b := by
          rw [hN1]; exact he2
        have hN2 : detTrace p s0 (N + 2) = s1b := detTrace_step_eq hstep2
        have hstep3 : evalStep p 0 (detTrace p s0 (N + 2)) = .step s1_mid := by
          rw [hN2]; exact he3
        have hN3 : detTrace p s0 (N + 3) = s1_mid := detTrace_step_eq hstep3
        let ⟨hNd, hNj⟩ := hdet s0 (N + 3) hN3
        constructor
        · have hadd : N + (d + 3) = N + 3 + d := by
            rw [Nat.add_comm d 3, ← Nat.add_assoc]
          rw [hadd]; exact hNd
        · intro j hj
          cases j with
          | zero =>
            rw [Nat.add_zero, hN1]
            exact step_iff_evalStep_zero.mpr hstep1
          | succ j1 =>
            cases j1 with
            | zero =>
              rw [hN2]
              exact step_iff_evalStep_zero.mpr hstep2
            | succ j2 =>
              cases j2 with
              | zero =>
                rw [hN3]
                exact step_iff_evalStep_zero.mpr hstep3
              | succ j3 =>
                have hj3 : j3 < d :=
                  Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hj))
                have hidx1 : N + (j3 + 3) = N + 3 + j3 := by
                  rw [Nat.add_comm j3 3, ← Nat.add_assoc]
                rw [hidx1]
                exact hNj j3 hj3
      · intro m trace htm hsteps
        have hm1 : trace (m + 1) = s1a := by
          have hs := (step_iff_evalStep_zero.mp (hsteps m))
          rw [htm, he1] at hs; injection hs with e; exact Eq.symm e
        have hm2 : trace (m + 2) = s1b := by
          have hs := (step_iff_evalStep_zero.mp (hsteps (m + 1)))
          rw [hm1, he2] at hs; injection hs with e; exact Eq.symm e
        have hm3 : trace (m + 3) = s1_mid := by
          have hs := (step_iff_evalStep_zero.mp (hsteps (m + 2)))
          rw [hm2, he3] at hs; injection hs with e; exact Eq.symm e
        have hadd : m + (d + 3) = m + 3 + d := by
          rw [Nat.add_comm d 3, ← Nat.add_assoc]
        rw [hadd]
        exact htr (m + 3) trace hm3 hsteps

/-- Forward finite-trace transfer for non-step (`.done` / `.fault`) results. -/
private theorem reaches_nonstep_fwd
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    {res : StepResult State TerminalOut}
    (hnonstep : ∀ s', res ≠ .step s') :
    ∀ (bound : Nat) (n : Nat) (s1 s2 w : State),
      n ≤ bound →
      StateSim body bIdx k s1 s2 →
      ReachesN p n s1 w →
      Step p w res →
      ∃ w2 : State,
        Reaches (compactProgUnitLocal p bIdx k) s2 w2 ∧
        Step (compactProgUnitLocal p bIdx k) w2 res := by
  intro bound
  induction bound with
  | zero =>
    intro n s1 s2 w hle hsim hreach hstep
    cases hreach with
    | zero =>
      cases evalStep_step_or_stutter hb hiso hnt hsim with
      | stutter s1a _ _ he1 _ _ _ _ =>
        have hs := step_iff_evalStep_zero.mp hstep
        rw [he1] at hs
        exact False.elim (hnonstep s1a (Eq.symm hs))
      | lockstep hres =>
        have hs := step_iff_evalStep_zero.mp hstep
        rw [hs] at hres
        cases res with
        | step s' => exact False.elim (hnonstep s' rfl)
        | done out =>
          cases h2 : evalStep (compactProgUnitLocal p bIdx k) 0 s2 with
          | step _ => rw [h2] at hres; exact False.elim hres
          | fault _ => rw [h2] at hres; cases hres
          | done out2 =>
            rw [h2] at hres; dsimp [StepResSim] at hres; subst hres
            exact ⟨s2, Reaches.refl s2, step_iff_evalStep_zero.mpr h2⟩
        | fault fk =>
          cases h2 : evalStep (compactProgUnitLocal p bIdx k) 0 s2 with
          | step _ => rw [h2] at hres; exact False.elim hres
          | done _ => rw [h2] at hres; cases hres
          | fault fk2 =>
            rw [h2] at hres; dsimp [StepResSim] at hres; subst hres
            exact ⟨s2, Reaches.refl s2, step_iff_evalStep_zero.mpr h2⟩
    | succ _ _ => exact False.elim (Nat.not_succ_le_zero _ hle)
  | succ b ih =>
    intro n s1 s2 w hle hsim hreach hstep
    cases evalStep_step_or_stutter hb hiso hnt hsim with
    | stutter s1a s1b s1_mid he1 he2 he3 hsim_mid _ =>
      cases hreach with
      | zero =>
        have hs := step_iff_evalStep_zero.mp hstep
        rw [he1] at hs
        exact False.elim (hnonstep s1a (Eq.symm hs))
      | @succ n1 _ s_next _ hst1 hr1 =>
        have e1 : s_next = s1a := by
          have hs := step_iff_evalStep_zero.mp hst1
          rw [he1] at hs; injection hs with e; exact Eq.symm e
        subst e1
        cases hr1 with
        | zero =>
          have hs := step_iff_evalStep_zero.mp hstep
          rw [he2] at hs
          exact False.elim (hnonstep s1b (Eq.symm hs))
        | @succ n2 _ s_next2 _ hst2 hr2 =>
          have e2 : s_next2 = s1b := by
            have hs := step_iff_evalStep_zero.mp hst2
            rw [he2] at hs; injection hs with e; exact Eq.symm e
          subst e2
          cases hr2 with
          | zero =>
            have hs := step_iff_evalStep_zero.mp hstep
            rw [he3] at hs
            exact False.elim (hnonstep s1_mid (Eq.symm hs))
          | @succ n3 _ s_next3 _ hst3 hr3 =>
            have e3 : s_next3 = s1_mid := by
              have hs := step_iff_evalStep_zero.mp hst3
              rw [he3] at hs; injection hs with e; exact Eq.symm e
            subst e3
            have hle3 : n3 ≤ b :=
              Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ n3)) (Nat.le_of_succ_le_succ hle)
            exact ih n3 s_next3 s2 w hle3 hsim_mid hr3 hstep
    | lockstep hres =>
      cases hreach with
      | zero =>
        have hs := step_iff_evalStep_zero.mp hstep
        rw [hs] at hres
        cases res with
        | step s' => exact False.elim (hnonstep s' rfl)
        | done out =>
          cases h2 : evalStep (compactProgUnitLocal p bIdx k) 0 s2 with
          | step _ => rw [h2] at hres; exact False.elim hres
          | fault _ => rw [h2] at hres; cases hres
          | done out2 =>
            rw [h2] at hres; dsimp [StepResSim] at hres; subst hres
            exact ⟨s2, Reaches.refl s2, step_iff_evalStep_zero.mpr h2⟩
        | fault fk =>
          cases h2 : evalStep (compactProgUnitLocal p bIdx k) 0 s2 with
          | step _ => rw [h2] at hres; exact False.elim hres
          | done _ => rw [h2] at hres; cases hres
          | fault fk2 =>
            rw [h2] at hres; dsimp [StepResSim] at hres; subst hres
            exact ⟨s2, Reaches.refl s2, step_iff_evalStep_zero.mpr h2⟩
      | @succ n' _ s1_next _ hst1 hr1 =>
        have hs1 := step_iff_evalStep_zero.mp hst1
        rw [hs1] at hres
        cases h2 : evalStep (compactProgUnitLocal p bIdx k) 0 s2 with
        | done _ => rw [h2] at hres; exact False.elim hres
        | fault _ => rw [h2] at hres; exact False.elim hres
        | step s2_next =>
          rw [h2] at hres
          have hle' : n' ≤ b := Nat.le_of_succ_le_succ hle
          let ⟨w2, hr2, hst2⟩ := ih n' s1_next s2_next w hle' hres hr1 hstep
          exact ⟨w2,
            reaches_trans (Reaches.tail (Reaches.refl s2) (step_iff_evalStep_zero.mpr h2)) hr2,
            hst2⟩

/-- Backward finite-trace transfer for non-step (`.done` / `.fault`) results. -/
private theorem reaches_nonstep_bwd
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    {res : StepResult State TerminalOut}
    (hnonstep : ∀ s', res ≠ .step s') :
    ∀ (n : Nat) (s1 s2 w2 : State),
      StateSim body bIdx k s1 s2 →
      ReachesN (compactProgUnitLocal p bIdx k) n s2 w2 →
      Step (compactProgUnitLocal p bIdx k) w2 res →
      ∃ w1 : State,
        Reaches p s1 w1 ∧ Step p w1 res := by
  intro n
  induction n with
  | zero =>
    intro s1 s2 w2 hsim hreach hstep
    cases hreach with
    | zero =>
      let ⟨_, s1', hreach1, _, hres, _, _⟩ := skip_triples_to_lockstep hb hiso hnt (stateFuel body s1) s1 s2 (Nat.le_refl _) hsim
      have hs2 := step_iff_evalStep_zero.mp hstep
      rw [hs2] at hres
      cases res with
      | step s' => exact False.elim (hnonstep s' rfl)
      | done out =>
        cases h1 : evalStep p 0 s1' with
        | step _ => rw [h1] at hres; exact False.elim hres
        | fault _ => rw [h1] at hres; cases hres
        | done out1 =>
          rw [h1] at hres; dsimp [StepResSim] at hres; subst hres
          exact ⟨s1', hreach1, step_iff_evalStep_zero.mpr h1⟩
      | fault fk =>
        cases h1 : evalStep p 0 s1' with
        | step _ => rw [h1] at hres; exact False.elim hres
        | done _ => rw [h1] at hres; cases hres
        | fault fk1 =>
          rw [h1] at hres; dsimp [StepResSim] at hres; subst hres
          exact ⟨s1', hreach1, step_iff_evalStep_zero.mpr h1⟩
  | succ n' ih =>
    intro s1 s2 w2 hsim hreach hstep
    cases hreach with
    | @succ _ _ s2_next _ hst2 hr2 =>
      let ⟨_, s1', hreach1, _, hres, _, _⟩ := skip_triples_to_lockstep hb hiso hnt (stateFuel body s1) s1 s2 (Nat.le_refl _) hsim
      have hs2 := step_iff_evalStep_zero.mp hst2
      rw [hs2] at hres
      cases h1 : evalStep p 0 s1' with
      | done _ => rw [h1] at hres; exact False.elim hres
      | fault _ => rw [h1] at hres; exact False.elim hres
      | step s1_next =>
        rw [h1] at hres
        let ⟨w1, hr1, hst1⟩ := ih s1_next s2_next w2 hres hr2 hstep
        exact ⟨w1,
          reaches_trans hreach1
            (reaches_trans (Reaches.tail (Reaches.refl s1') (step_iff_evalStep_zero.mpr h1)) hr1),
          hst1⟩

private theorem reachesResult_nonstep_iff
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId} {q : Query}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    {res : StepResult State TerminalOut}
    (hnonstep : ∀ s', res ≠ .step s') :
    ReachesResult p q res ↔
      ReachesResult (compactProgUnitLocal p bIdx k) q res := by
  let ⟨herr1, herr2, hok1, hok2⟩ := initState_sim (q := q) hb hiso hnt
  dsimp [ReachesResult]
  cases hi1 : initState p q with
  | error fk =>
    rw [herr1 fk hi1]
  | ok s0_1 =>
    let ⟨s0_2, hi2, hsim0⟩ := hok1 s0_1 hi1
    rw [hi2]
    constructor
    · intro h_rintro
      let ⟨w1, hreach, hstep⟩ := h_rintro
      let ⟨n, hn⟩ := exists_reachesN_of_reaches hreach
      exact reaches_nonstep_fwd hb hiso hnt hnonstep n n s0_1 s0_2 w1
        (Nat.le_refl n) hsim0 hn hstep
    · intro h_rintro
      let ⟨w2, hreach, hstep⟩ := h_rintro
      let ⟨n, hn⟩ := exists_reachesN_of_reaches hreach
      exact reaches_nonstep_bwd hb hiso hnt hnonstep n s0_1 s0_2 w2
        hsim0 hn hstep

private theorem behavior_iff
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId} {q : Query}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (out : TerminalOut) :
    Behavior p q out ↔ Behavior (compactProgUnitLocal p bIdx k) q out :=
  reachesResult_nonstep_iff hb hiso hnt (fun _ h => by cases h)

private theorem fault_iff
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId} {q : Query}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (fk : FaultKind) :
    ReachesResult p q (.fault fk) ↔
      ReachesResult (compactProgUnitLocal p bIdx k) q (.fault fk) :=
  reachesResult_nonstep_iff hb hiso hnt (fun _ h => by cases h)

private theorem wellFormed_iff
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId} {q : Query}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    WellFormed p q ↔ WellFormed (compactProgUnitLocal p bIdx k) q := by
  let ⟨_, _, hok1, hok2⟩ := initState_sim (q := q) hb hiso hnt
  have hfault : ∀ fk,
      ReachesResult p q (.fault fk) ↔
        ReachesResult (compactProgUnitLocal p bIdx k) q (.fault fk) :=
    fault_iff hb hiso hnt
  dsimp [WellFormed]
  constructor
  · intro h_rintro
    let ⟨⟨s0_1, hi1, _⟩, hnofault⟩ := h_rintro
    let ⟨s0_2, hi2, _⟩ := hok1 s0_1 hi1
    refine ⟨⟨s0_2, hi2, fun _ _ => ⟨0, rfl⟩⟩, fun fk hf =>
      hnofault fk ((hfault fk).mpr hf)⟩
  · intro h_rintro
    let ⟨⟨s0_2, hi2, _⟩, hnofault⟩ := h_rintro
    let ⟨s0_1, hi1, _⟩ := hok2 s0_2 hi2
    refine ⟨⟨s0_1, hi1, fun _ _ => ⟨0, rfl⟩⟩, fun fk hf =>
      hnofault fk ((hfault fk).mp hf)⟩

theorem nat_lt_of_add_lt_add_left : ∀ {a b c : Nat}, a + b < a + c → b < c
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, b, c, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact nat_lt_of_add_lt_add_left (Nat.lt_of_succ_lt_succ h)

private theorem diverges_iff
    {p : Program} {bIdx : DefId} {body : Body} {k : LocalId} {q : Query}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    Diverges p q ↔ Diverges (compactProgUnitLocal p bIdx k) q := by
  let ⟨_, _, hok1, hok2⟩ := initState_sim (q := q) hb hiso hnt
  dsimp [Diverges]
  constructor
  · intro h_rintro
    let ⟨s0_1, hi1, trace1, ht0, hsteps⟩ := h_rintro
    let ⟨s0_2, hi2, hsim0⟩ := hok1 s0_1 hi1
    have hinv : ∀ m : Nat,
        ∃ idx : Nat,
          StateSim body bIdx k (trace1 idx)
            (detTrace (compactProgUnitLocal p bIdx k) s0_2 m) ∧
          Step (compactProgUnitLocal p bIdx k)
            (detTrace (compactProgUnitLocal p bIdx k) s0_2 m)
            (.step (detTrace (compactProgUnitLocal p bIdx k) s0_2 (m + 1))) := by
      have hstep_sim : ∀ m : Nat,
          ∃ idx : Nat,
            StateSim body bIdx k (trace1 idx)
              (detTrace (compactProgUnitLocal p bIdx k) s0_2 m) := by
        intro m
        induction m with
        | zero =>
          exact ⟨0, by rw [ht0]; exact hsim0⟩
        | succ m ih =>
          let ⟨idx, hsim⟩ := ih
          let ⟨d, s1', _, _, hres, _, htr⟩ := skip_triples_to_lockstep hb hiso hnt (stateFuel body (trace1 idx)) (trace1 idx) (detTrace (compactProgUnitLocal p bIdx k) s0_2 m) (Nat.le_refl _) hsim
          have hs1' : trace1 (idx + d) = s1' := htr idx trace1 rfl hsteps
          have hev1 : evalStep p 0 s1' = .step (trace1 (idx + d + 1)) := by
            rw [← hs1']
            exact step_iff_evalStep_zero.mp (hsteps (idx + d))
          rw [hev1] at hres
          cases h2 : evalStep (compactProgUnitLocal p bIdx k) 0
              (detTrace (compactProgUnitLocal p bIdx k) s0_2 m) with
          | done _ => rw [h2] at hres; exact False.elim hres
          | fault _ => rw [h2] at hres; exact False.elim hres
          | step s2' =>
            rw [h2] at hres
            have hnext : detTrace (compactProgUnitLocal p bIdx k) s0_2 (m + 1) = s2' :=
              detTrace_step_eq h2
            rw [hnext]
            exact ⟨idx + d + 1, hres⟩
      intro m
      let ⟨idx, hsim⟩ := hstep_sim m
      let ⟨d, s1', _, _, hres, _, htr⟩ := skip_triples_to_lockstep hb hiso hnt (stateFuel body (trace1 idx)) (trace1 idx) (detTrace (compactProgUnitLocal p bIdx k) s0_2 m) (Nat.le_refl _) hsim
      have hs1' : trace1 (idx + d) = s1' := htr idx trace1 rfl hsteps
      have hev1 : evalStep p 0 s1' = .step (trace1 (idx + d + 1)) := by
        rw [← hs1']
        exact step_iff_evalStep_zero.mp (hsteps (idx + d))
      rw [hev1] at hres
      cases h2 : evalStep (compactProgUnitLocal p bIdx k) 0
          (detTrace (compactProgUnitLocal p bIdx k) s0_2 m) with
      | done _ => rw [h2] at hres; exact False.elim hres
      | fault _ => rw [h2] at hres; exact False.elim hres
      | step s2' =>
        have hnext : detTrace (compactProgUnitLocal p bIdx k) s0_2 (m + 1) = s2' :=
          detTrace_step_eq h2
        refine ⟨idx, hsim, ?_⟩
        rw [hnext]
        exact step_iff_evalStep_zero.mpr h2
    exact ⟨s0_2, hi2, detTrace (compactProgUnitLocal p bIdx k) s0_2, rfl,
      fun m => let ⟨_, _, hst⟩ := hinv m; hst⟩
  · intro h_rintro
    let ⟨s0_2, hi2, trace2, ht0, hsteps⟩ := h_rintro
    let ⟨s0_1, hi1, hsim0⟩ := hok2 s0_2 hi2
    have hprefix : ∀ m : Nat,
        ∃ N : Nat,
          m ≤ N ∧
          StateSim body bIdx k (detTrace p s0_1 N) (trace2 m) ∧
          ∀ j, j < N → Step p (detTrace p s0_1 j) (.step (detTrace p s0_1 (j + 1))) := by
      intro m
      induction m with
      | zero =>
        exact ⟨0, Nat.le_refl 0, by rw [ht0]; exact hsim0,
          fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
      | succ m ih =>
        let ⟨N, hle, hsim, hprev⟩ := ih
        let ⟨d, s1', _, _, hres, hdet, _⟩ := skip_triples_to_lockstep hb hiso hnt (stateFuel body (detTrace p s0_1 N)) (detTrace p s0_1 N) (trace2 m) (Nat.le_refl _) hsim
        let ⟨hNd, hNj⟩ := hdet s0_1 N rfl
        have hev2 : evalStep (compactProgUnitLocal p bIdx k) 0 (trace2 m) =
            .step (trace2 (m + 1)) :=
          step_iff_evalStep_zero.mp (hsteps m)
        rw [hev2] at hres
        cases h1 : evalStep p 0 s1' with
        | done _ => rw [h1] at hres; exact False.elim hres
        | fault _ => rw [h1] at hres; exact False.elim hres
        | step s1_next =>
          rw [h1] at hres
          have hstep_Nd : evalStep p 0 (detTrace p s0_1 (N + d)) = .step s1_next := by
            rw [hNd]; exact h1
          have hnext : detTrace p s0_1 (N + d + 1) = s1_next :=
            detTrace_step_eq hstep_Nd
          refine ⟨N + d + 1, Nat.succ_le_succ (Nat.le_trans hle (Nat.le_add_right N d)),
            by rw [hnext]; exact hres, ?_⟩
          intro j hj
          cases Nat.lt_or_ge j N with
          | inl hltN => exact hprev j hltN
          | inr hgeN =>
            cases Nat.lt_or_ge j (N + d) with
            | inl hltNd =>
              have hdiff_lt : j - N < d := by
                have h1' : N + (j - N) = j := Nat.add_sub_of_le hgeN
                exact nat_lt_of_add_lt_add_left (by rw [h1']; exact hltNd)
              have hrew : N + (j - N) = j := Nat.add_sub_of_le hgeN
              have hst := hNj (j - N) hdiff_lt
              rw [hrew] at hst
              exact hst
            | inr hgeNd =>
              have heq : j = N + d :=
                Nat.le_antisymm (Nat.le_of_lt_succ hj) hgeNd
              subst heq
              rw [hnext]
              exact step_iff_evalStep_zero.mpr hstep_Nd
    refine ⟨s0_1, hi1, detTrace p s0_1, rfl, fun n => ?_⟩
    let ⟨N, hle, _, hprev⟩ := hprefix (n + 1)
    exact hprev n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle)

/-! ## Section 6.5: Whole-Program `evalStepV2` Normalization of `AggregateTuple []` Triples -/

theorem isUnitTupleMarkerTriple_eq {k : LocalId}
    {s0 s1 s2 : StatementKind}
    (htup : isUnitTupleMarkerTriple k s0 s1 s2 = true) :
    s0 = .storageLive k ∧
    s1 = .assign ⟨k, []⟩ (.aggregateTuple []) ∧
    s2 = .storageDead k := by
  cases s0 with
  | storageLive k0 =>
    cases s1 with
    | assign dst rv =>
      cases rv with
      | aggregateTuple fs =>
        cases fs with
        | nil =>
          cases s2 with
          | storageDead k2 =>
            cases dst with
            | mk lid proj =>
              dsimp [isUnitTupleMarkerTriple] at htup
              cases h0 : Nat.beq k0 k with
              | false => rw [h0] at htup; cases htup
              | true =>
                rw [h0] at htup
                cases h1 : Nat.beq lid k with
                | false => rw [h1] at htup; cases htup
                | true =>
                  rw [h1] at htup
                  cases proj with
                  | cons _ _ => dsimp [List.isEmpty] at htup; cases htup
                  | nil =>
                    dsimp [List.isEmpty] at htup
                    have h0' : k0 = k := Nat.eq_of_beq_eq_true h0
                    have h1' : lid = k := Nat.eq_of_beq_eq_true h1
                    have h2' : k2 = k := Nat.eq_of_beq_eq_true htup
                    rw [h0', h1', h2']
                    exact ⟨rfl, rfl, rfl⟩
          | _ => dsimp [isUnitTupleMarkerTriple] at htup; cases htup
        | cons _ _ => dsimp [isUnitTupleMarkerTriple] at htup; cases htup
      | _ => dsimp [isUnitTupleMarkerTriple] at htup; cases htup
    | _ => dsimp [isUnitTupleMarkerTriple] at htup; cases htup
  | _ => dsimp [isUnitTupleMarkerTriple] at htup; cases htup

private theorem evalStatementV2_unit_tuple_eq_const
    (body : Body) (frame : FrameState) (mem : MemoryState)
    (callerMem : CallerMemory) (k : LocalId)
    (hty : MirSemantics.getElem? body.locals k = some .unit) :
    evalStatementV2 body frame mem callerMem
        (.assign ⟨k, []⟩ (.aggregateTuple [])) =
      evalStatementV2 body frame mem callerMem
        (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))) := by
  dsimp [evalStatementV2, placeStaticTyV2]
  rw [hty]
  dsimp
  cases resolvePlaceDestV2 body.locals frame.locals mem ⟨k, []⟩ .unit with
  | error fk => rfl
  | ok dest =>
    dsimp
    have hrv :
        evalRvalueV2 body.locals frame.locals mem .unit (.aggregateTuple []) =
          evalRvalueV2 body.locals frame.locals mem .unit
            (.use (.constant ⟨.unit, .zeroSized⟩)) := rfl
    have hch :
        checkAssignCopyHazardV2 body.locals frame.locals mem dest .unit
            (.aggregateTuple []) =
          checkAssignCopyHazardV2 body.locals frame.locals mem dest .unit
            (.use (.constant ⟨.unit, .zeroSized⟩)) := rfl
    rw [hrv, hch]

private theorem normalizeTupleMarkersStmts_length (k : LocalId)
    (stmts : List StatementKind) :
    (normalizeTupleMarkersStmts k stmts).length = stmts.length := by
  have haux : ∀ n (l : List StatementKind), l.length ≤ n →
      (normalizeTupleMarkersStmts k l).length = l.length := by
    intro n
    induction n with
    | zero =>
      intro l hle
      cases l with
      | nil => rfl
      | cons _ _ => cases hle
    | succ n ih =>
      intro l hle
      cases l with
      | nil => rfl
      | cons s0 r0 =>
        cases r0 with
        | nil => rfl
        | cons s1 r1 =>
          cases r1 with
          | nil => rfl
          | cons s2 rest =>
            dsimp [normalizeTupleMarkersStmts]
            cases isUnitTupleMarkerTriple k s0 s1 s2 with
            | true =>
              dsimp [List.length]
              have hle' : rest.length ≤ n :=
                Nat.le_trans (Nat.le_succ _)
                  (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
              rw [ih rest hle']
            | false =>
              cases isUnitConstMarkerTriple k s0 s1 s2 with
              | true =>
                dsimp [List.length]
                have hle' : rest.length ≤ n :=
                  Nat.le_trans (Nat.le_succ _)
                    (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
                rw [ih rest hle']
              | false =>
                dsimp [List.length]
                have hle' : (s1 :: s2 :: rest).length ≤ n :=
                  Nat.le_of_succ_le_succ hle
                rw [ih (s1 :: s2 :: rest) hle']
                rfl
  exact haux stmts.length stmts (Nat.le_refl _)

private theorem normalizeTupleMarkersStmts_head (k : LocalId)
    (a : StatementKind) (rest : List StatementKind) :
    ∃ rest', normalizeTupleMarkersStmts k (a :: rest) = a :: rest' := by
  cases rest with
  | nil => exact ⟨[], rfl⟩
  | cons b r1 =>
    cases r1 with
    | nil => exact ⟨[b], rfl⟩
    | cons c d =>
      dsimp [normalizeTupleMarkersStmts]
      cases isUnitTupleMarkerTriple k a b c with
      | true => exact ⟨_, rfl⟩
      | false =>
        cases isUnitConstMarkerTriple k a b c with
        | true => exact ⟨_, rfl⟩
        | false => exact ⟨_, rfl⟩

private theorem normalizeTupleMarkersStmts_getElem? (k : LocalId)
    (stmts : List StatementKind) (i : Nat) :
    MirSemantics.getElem? (normalizeTupleMarkersStmts k stmts) i =
      MirSemantics.getElem? stmts i ∨
    (MirSemantics.getElem? stmts i =
        some (.assign ⟨k, []⟩ (.aggregateTuple [])) ∧
      MirSemantics.getElem? (normalizeTupleMarkersStmts k stmts) i =
        some (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩)))) := by
  have haux : ∀ n (l : List StatementKind) (idx : Nat), l.length ≤ n →
      MirSemantics.getElem? (normalizeTupleMarkersStmts k l) idx =
        MirSemantics.getElem? l idx ∨
      (MirSemantics.getElem? l idx =
          some (.assign ⟨k, []⟩ (.aggregateTuple [])) ∧
        MirSemantics.getElem? (normalizeTupleMarkersStmts k l) idx =
          some (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩)))) := by
    intro n
    induction n with
    | zero =>
      intro l idx hle
      cases l with
      | nil => exact Or.inl rfl
      | cons _ _ => cases hle
    | succ n ih =>
      intro l idx hle
      cases l with
      | nil => exact Or.inl rfl
      | cons s0 r0 =>
        cases r0 with
        | nil => exact Or.inl rfl
        | cons s1 r1 =>
          cases r1 with
          | nil => exact Or.inl rfl
          | cons s2 rest =>
            dsimp [normalizeTupleMarkersStmts]
            cases htup : isUnitTupleMarkerTriple k s0 s1 s2 with
            | true =>
              let ⟨_, hs1, _⟩ := isUnitTupleMarkerTriple_eq htup
              cases idx with
              | zero => exact Or.inl rfl
              | succ i1 =>
                cases i1 with
                | zero =>
                  dsimp [MirSemantics.getElem?]
                  rw [hs1]
                  exact Or.inr ⟨rfl, rfl⟩
                | succ i2 =>
                  cases i2 with
                  | zero => exact Or.inl rfl
                  | succ i3 =>
                    dsimp [MirSemantics.getElem?]
                    have hle' : rest.length ≤ n :=
                      Nat.le_trans (Nat.le_succ _)
                        (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
                    exact ih rest i3 hle'
            | false =>
              cases isUnitConstMarkerTriple k s0 s1 s2 with
              | true =>
                cases idx with
                | zero => exact Or.inl rfl
                | succ i1 =>
                  cases i1 with
                  | zero => exact Or.inl rfl
                  | succ i2 =>
                    cases i2 with
                    | zero => exact Or.inl rfl
                    | succ i3 =>
                      dsimp [MirSemantics.getElem?]
                      have hle' : rest.length ≤ n :=
                        Nat.le_trans (Nat.le_succ _)
                          (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
                      exact ih rest i3 hle'
              | false =>
                cases idx with
                | zero => exact Or.inl rfl
                | succ i1 =>
                  dsimp [MirSemantics.getElem?]
                  exact ih (s1 :: s2 :: rest) i1 (Nat.le_of_succ_le_succ hle)
  exact haux stmts.length stmts i (Nat.le_refl _)

private theorem normalizeTupleMarkersStmts_preserves_all_non_unit_assign
    (k : LocalId) (p : StatementKind → Bool)
    (hp : p (.assign ⟨k, []⟩ (.aggregateTuple [])) =
      p (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))))
    (stmts : List StatementKind) :
    (normalizeTupleMarkersStmts k stmts).all p = stmts.all p := by
  have haux : ∀ n (l : List StatementKind), l.length ≤ n →
      (normalizeTupleMarkersStmts k l).all p = l.all p := by
    intro n
    induction n with
    | zero =>
      intro l hle
      cases l with
      | nil => rfl
      | cons _ _ => cases hle
    | succ n ih =>
      intro l hle
      cases l with
      | nil => rfl
      | cons s0 r0 =>
        cases r0 with
        | nil => rfl
        | cons s1 r1 =>
          cases r1 with
          | nil => rfl
          | cons s2 rest =>
            dsimp [normalizeTupleMarkersStmts]
            cases htup : isUnitTupleMarkerTriple k s0 s1 s2 with
            | true =>
              let ⟨_, hs1, _⟩ := isUnitTupleMarkerTriple_eq htup
              rw [hs1]
              dsimp [List.all]
              have hle' : rest.length ≤ n :=
                Nat.le_trans (Nat.le_succ _)
                  (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
              rw [hp, ih rest hle']
            | false =>
              cases isUnitConstMarkerTriple k s0 s1 s2 with
              | true =>
                dsimp [List.all]
                have hle' : rest.length ≤ n :=
                  Nat.le_trans (Nat.le_succ _)
                    (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
                rw [ih rest hle']
              | false =>
                dsimp [List.all]
                rw [ih (s1 :: s2 :: rest) (Nat.le_of_succ_le_succ hle)]
                rfl
  exact haux stmts.length stmts (Nat.le_refl _)

private theorem normalizeTupleMarkersStmts_preserves_any_non_unit_assign
    (k : LocalId) (p : StatementKind → Bool)
    (hp : p (.assign ⟨k, []⟩ (.aggregateTuple [])) =
      p (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))))
    (stmts : List StatementKind) :
    (normalizeTupleMarkersStmts k stmts).any p = stmts.any p := by
  have haux : ∀ n (l : List StatementKind), l.length ≤ n →
      (normalizeTupleMarkersStmts k l).any p = l.any p := by
    intro n
    induction n with
    | zero =>
      intro l hle
      cases l with
      | nil => rfl
      | cons _ _ => cases hle
    | succ n ih =>
      intro l hle
      cases l with
      | nil => rfl
      | cons s0 r0 =>
        cases r0 with
        | nil => rfl
        | cons s1 r1 =>
          cases r1 with
          | nil => rfl
          | cons s2 rest =>
            dsimp [normalizeTupleMarkersStmts]
            cases htup : isUnitTupleMarkerTriple k s0 s1 s2 with
            | true =>
              let ⟨_, hs1, _⟩ := isUnitTupleMarkerTriple_eq htup
              rw [hs1]
              dsimp [List.any]
              have hle' : rest.length ≤ n :=
                Nat.le_trans (Nat.le_succ _)
                  (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
              rw [hp, ih rest hle']
            | false =>
              cases isUnitConstMarkerTriple k s0 s1 s2 with
              | true =>
                dsimp [List.any]
                have hle' : rest.length ≤ n :=
                  Nat.le_trans (Nat.le_succ _)
                    (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
                rw [ih rest hle']
              | false =>
                dsimp [List.any]
                rw [ih (s1 :: s2 :: rest) (Nat.le_of_succ_le_succ hle)]
                rfl
  exact haux stmts.length stmts (Nat.le_refl _)

private theorem isUnitTupleMarkerTriple_assign_third (k : LocalId)
    (s0 s1 : StatementKind) (d : Place) (r : Rvalue) :
    isUnitTupleMarkerTriple k s0 s1 (.assign d r) = false := by
  cases s0 with
  | storageLive _ =>
    cases s1 with
    | assign _ rv =>
      cases rv with
      | aggregateTuple fs =>
        cases fs <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

private theorem isUnitConstMarkerTriple_assign_third (k : LocalId)
    (s0 s1 : StatementKind) (d : Place) (r : Rvalue) :
    isUnitConstMarkerTriple k s0 s1 (.assign d r) = false := by
  cases s0 with
  | storageLive _ =>
    cases s1 with
    | assign _ rv =>
      cases rv with
      | use op =>
        cases op with
        | constant c =>
          cases c with
          | mk ty lit =>
            cases ty <;> cases lit <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

private theorem stmtsHaveNoTupleMarkerTriple_normalize (k : LocalId)
    (stmts : List StatementKind) :
    stmtsHaveNoTupleMarkerTriple k (normalizeTupleMarkersStmts k stmts) = true := by
  have haux : ∀ n (l : List StatementKind), l.length ≤ n →
      stmtsHaveNoTupleMarkerTriple k (normalizeTupleMarkersStmts k l) = true := by
    intro n
    induction n with
    | zero =>
      intro l hle
      cases l with
      | nil => rfl
      | cons _ _ => cases hle
    | succ n ih =>
      intro l hle
      cases l with
      | nil => rfl
      | cons s0 r0 =>
        cases r0 with
        | nil => rfl
        | cons s1 r1 =>
          cases r1 with
          | nil => rfl
          | cons s2 rest =>
            dsimp [normalizeTupleMarkersStmts]
            cases htup : isUnitTupleMarkerTriple k s0 s1 s2 with
            | true =>
              let ⟨hs0, _, hs2⟩ := isUnitTupleMarkerTriple_eq htup
              rw [hs0, hs2]
              have hnot : isUnitTupleMarkerTriple k (.storageLive k)
                  (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩)))
                  (.storageDead k) = false := rfl
              have hcon1 : isUnitConstMarkerTriple k (.storageLive k)
                  (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩)))
                  (.storageDead k) = true := by
                dsimp [isUnitConstMarkerTriple, List.isEmpty]
                rw [Nat.beq_refl]
                rfl
              dsimp [stmtsHaveNoTupleMarkerTriple]
              rw [hnot, hcon1]
              dsimp
              have hle' : rest.length ≤ n :=
                Nat.le_trans (Nat.le_succ _)
                  (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
              exact ih rest hle'
            | false =>
              cases hcon : isUnitConstMarkerTriple k s0 s1 s2 with
              | true =>
                dsimp [stmtsHaveNoTupleMarkerTriple]
                rw [htup, hcon]
                have hle' : rest.length ≤ n :=
                  Nat.le_trans (Nat.le_succ _)
                    (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
                exact ih rest hle'
              | false =>
                let ⟨rest1, hrest1⟩ := normalizeTupleMarkersStmts_head k s1 (s2 :: rest)
                have hlen := normalizeTupleMarkersStmts_length k (s1 :: s2 :: rest)
                rw [hrest1] at hlen
                cases rest1 with
                | nil => cases hlen
                | cons t2 rest2 =>
                  rw [hrest1]
                  have h1_eq := normalizeTupleMarkersStmts_getElem? k (s1 :: s2 :: rest) 1
                  rw [hrest1] at h1_eq
                  dsimp [MirSemantics.getElem?] at h1_eq
                  have htup' : isUnitTupleMarkerTriple k s0 s1 t2 = false := by
                    cases h1_eq with
                    | inl e1 =>
                      injection e1 with et2; subst et2; exact htup
                    | inr pair =>
                      injection pair.2 with et2; subst et2
                      exact isUnitTupleMarkerTriple_assign_third k s0 s1 _ _
                  have hcon' : isUnitConstMarkerTriple k s0 s1 t2 = false := by
                    cases h1_eq with
                    | inl e1 =>
                      injection e1 with et2; subst et2; exact hcon
                    | inr pair =>
                      injection pair.2 with et2; subst et2
                      exact isUnitConstMarkerTriple_assign_third k s0 s1 _ _
                  dsimp [stmtsHaveNoTupleMarkerTriple]
                  rw [htup', hcon']
                  have hrec := ih (s1 :: s2 :: rest) (Nat.le_of_succ_le_succ hle)
                  rw [hrest1] at hrec
                  exact hrec
  exact haux stmts.length stmts (Nat.le_refl _)

private theorem elideUnitMarkerTriples_normalize (k : LocalId)
    (stmts : List StatementKind) :
    elideUnitMarkerTriples k (normalizeTupleMarkersStmts k stmts) =
      elideUnitMarkerTriples k stmts := by
  have haux : ∀ n (l : List StatementKind), l.length ≤ n →
      elideUnitMarkerTriples k (normalizeTupleMarkersStmts k l) =
        elideUnitMarkerTriples k l := by
    intro n
    induction n with
    | zero =>
      intro l hle
      cases l with
      | nil => rfl
      | cons _ _ => cases hle
    | succ n ih =>
      intro l hle
      cases l with
      | nil => rfl
      | cons s0 r0 =>
        cases r0 with
        | nil => rfl
        | cons s1 r1 =>
          cases r1 with
          | nil => rfl
          | cons s2 rest =>
            dsimp [normalizeTupleMarkersStmts]
            cases htup : isUnitTupleMarkerTriple k s0 s1 s2 with
            | true =>
              let ⟨hs0, hs1, hs2⟩ := isUnitTupleMarkerTriple_eq htup
              rw [hs0, hs1, hs2]
              have hm1 : isUnitMarkerTriple k (.storageLive k)
                  (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩)))
                  (.storageDead k) = true := by
                dsimp [isUnitMarkerTriple, isUnitTupleMarkerTriple,
                  isUnitConstMarkerTriple, List.isEmpty]
                rw [Nat.beq_refl]
                rfl
              have hm2 : isUnitMarkerTriple k (.storageLive k)
                  (.assign ⟨k, []⟩ (.aggregateTuple []))
                  (.storageDead k) = true := by
                dsimp [isUnitMarkerTriple, isUnitTupleMarkerTriple, List.isEmpty]
                rw [Nat.beq_refl]
                rfl
              dsimp [elideUnitMarkerTriples]
              rw [hm1, hm2]
              dsimp
              have hle' : rest.length ≤ n :=
                Nat.le_trans (Nat.le_succ _)
                  (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
              exact ih rest hle'
            | false =>
              cases hcon : isUnitConstMarkerTriple k s0 s1 s2 with
              | true =>
                have hm : isUnitMarkerTriple k s0 s1 s2 = true := by
                  dsimp [isUnitMarkerTriple]
                  rw [htup, hcon]
                  rfl
                dsimp [elideUnitMarkerTriples]
                rw [hm]
                dsimp
                have hle' : rest.length ≤ n :=
                  Nat.le_trans (Nat.le_succ _)
                    (Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ hle))
                exact ih rest hle'
              | false =>
                let ⟨rest1, hrest1⟩ := normalizeTupleMarkersStmts_head k s1 (s2 :: rest)
                have hlen := normalizeTupleMarkersStmts_length k (s1 :: s2 :: rest)
                rw [hrest1] at hlen
                cases rest1 with
                | nil => cases hlen
                | cons t2 rest2 =>
                  rw [hrest1]
                  have h1_eq := normalizeTupleMarkersStmts_getElem? k (s1 :: s2 :: rest) 1
                  rw [hrest1] at h1_eq
                  dsimp [MirSemantics.getElem?] at h1_eq
                  have hnot_mark : isUnitMarkerTriple k s0 s1 t2 = false := by
                    cases h1_eq with
                    | inl e1 =>
                      injection e1 with et2; subst et2
                      dsimp [isUnitMarkerTriple]
                      rw [htup, hcon]
                      rfl
                    | inr pair =>
                      injection pair.2 with et2; subst et2
                      dsimp [isUnitMarkerTriple]
                      rw [isUnitTupleMarkerTriple_assign_third k s0 s1 _ _,
                        isUnitConstMarkerTriple_assign_third k s0 s1 _ _]
                      rfl
                  have hnot_orig : isUnitMarkerTriple k s0 s1 s2 = false := by
                    dsimp [isUnitMarkerTriple]
                    rw [htup, hcon]
                    rfl
                  dsimp [elideUnitMarkerTriples]
                  rw [hnot_mark, hnot_orig]
                  dsimp
                  have hrec := ih (s1 :: s2 :: rest) (Nat.le_of_succ_le_succ hle)
                  rw [hrest1] at hrec
                  rw [hrec]
  exact haux stmts.length stmts (Nat.le_refl _)

private theorem bodyHasNoTupleMarkerTriple_normalize (body : Body) (k : LocalId) :
    bodyHasNoTupleMarkerTriple (normalizeTupleMarkersBody body k) k = true := by
  dsimp [bodyHasNoTupleMarkerTriple, normalizeTupleMarkersBody]
  induction body.basicBlocks with
  | nil => rfl
  | cons bb rest ih =>
    dsimp [List.map, List.all]
    rw [stmtsHaveNoTupleMarkerTriple_normalize k bb.statements, ih]
    rfl

private theorem isIsolatedUnitMarkerLocal_normalize (body : Body) (k : LocalId) :
    isIsolatedUnitMarkerLocal (normalizeTupleMarkersBody body k) k =
      isIsolatedUnitMarkerLocal body k := by
  dsimp [isIsolatedUnitMarkerLocal, normalizeTupleMarkersBody]
  have hall :
      (body.basicBlocks.map (fun bb =>
        { bb with statements := normalizeTupleMarkersStmts k bb.statements })).all
          (fun bb => (elideUnitMarkerTriples k bb.statements).all
            (fun s => !stmtMentionsLocal k s) &&
            !terminatorMentionsLocalV2 k bb.terminator) =
      body.basicBlocks.all
          (fun bb => (elideUnitMarkerTriples k bb.statements).all
            (fun s => !stmtMentionsLocal k s) &&
            !terminatorMentionsLocalV2 k bb.terminator) := by
    induction body.basicBlocks with
    | nil => rfl
    | cons bb rest ih =>
      dsimp [List.map, List.all]
      rw [elideUnitMarkerTriples_normalize k bb.statements, ih]
  rw [hall]

private theorem compactBodyUnitLocal_normalize (body : Body) (k : LocalId) :
    compactBodyUnitLocal (normalizeTupleMarkersBody body k) k =
      compactBodyUnitLocal body k := by
  dsimp [compactBodyUnitLocal, normalizeTupleMarkersBody]
  have hmap :
      (body.basicBlocks.map (fun bb =>
        { bb with statements := normalizeTupleMarkersStmts k bb.statements })).map
          (fun bb =>
            { bb with
              statements := (elideUnitMarkerTriples k bb.statements).map (remapStmt k)
              terminator := remapTerminator k bb.terminator }) =
      body.basicBlocks.map
          (fun bb =>
            { bb with
              statements := (elideUnitMarkerTriples k bb.statements).map (remapStmt k)
              terminator := remapTerminator k bb.terminator }) := by
    induction body.basicBlocks with
    | nil => rfl
    | cons bb rest ih =>
      dsimp [List.map]
      rw [elideUnitMarkerTriples_normalize k bb.statements, ih]
  rw [hmap]

private theorem list_all_map_blocks_eq (k : LocalId)
    (blocks : List BasicBlock) (f : BasicBlock → Bool)
    (hf : ∀ bb, f { bb with statements := normalizeTupleMarkersStmts k bb.statements } = f bb) :
    (blocks.map (fun bb =>
      { bb with statements := normalizeTupleMarkersStmts k bb.statements })).all f =
      blocks.all f := by
  induction blocks with
  | nil => rfl
  | cons bb rest ih =>
    dsimp [List.map, List.all]
    rw [hf bb, ih]

private theorem list_any_map_blocks_eq (k : LocalId)
    (blocks : List BasicBlock) (f : BasicBlock → Bool)
    (hf : ∀ bb, f { bb with statements := normalizeTupleMarkersStmts k bb.statements } = f bb) :
    (blocks.map (fun bb =>
      { bb with statements := normalizeTupleMarkersStmts k bb.statements })).any f =
      blocks.any f := by
  induction blocks with
  | nil => rfl
  | cons bb rest ih =>
    dsimp [List.map, List.any]
    rw [hf bb, ih]

private theorem hasStorageAnnotation_normalize (body : Body) (k lid : LocalId) :
    hasStorageAnnotation (normalizeTupleMarkersBody body k) lid =
      hasStorageAnnotation body lid := by
  dsimp [hasStorageAnnotation, normalizeTupleMarkersBody]
  exact list_any_map_blocks_eq k body.basicBlocks _ (fun bb =>
    normalizeTupleMarkersStmts_preserves_any_non_unit_assign k
      (stmtHasStorageMarker lid) rfl bb.statements)

private theorem initLocalsLoop_normalize (body : Body) (k : LocalId)
    (args : List Val) (idx : Nat) (tys : List MirTy) :
    initLocalsLoop (normalizeTupleMarkersBody body k) args idx tys =
      initLocalsLoop body args idx tys := by
  induction tys generalizing idx with
  | nil => rfl
  | cons ty rest ih =>
    dsimp [initLocalsLoop]
    rw [hasStorageAnnotation_normalize body k idx]
    rw [ih (idx + 1)]
    rfl

private theorem storageAnnotationsInBounds_normalize (body : Body) (k : LocalId) :
    storageAnnotationsInBounds (normalizeTupleMarkersBody body k) =
      storageAnnotationsInBounds body := by
  dsimp [storageAnnotationsInBounds, normalizeTupleMarkersBody]
  exact list_all_map_blocks_eq k body.basicBlocks _ (fun bb =>
    normalizeTupleMarkersStmts_preserves_all_non_unit_assign k _ rfl bb.statements)

private theorem discriminantTypesValid_normalize (body : Body) (k : LocalId) :
    discriminantTypesValid (normalizeTupleMarkersBody body k) =
      discriminantTypesValid body := by
  dsimp [discriminantTypesValid, normalizeTupleMarkersBody]
  exact list_all_map_blocks_eq k body.basicBlocks _ (fun bb =>
    normalizeTupleMarkersStmts_preserves_all_non_unit_assign k _ rfl bb.statements)

private theorem discriminantTypesValidV2_normalize (body : Body) (k : LocalId) :
    discriminantTypesValidV2 (normalizeTupleMarkersBody body k) =
      discriminantTypesValidV2 body := by
  dsimp [discriminantTypesValidV2]
  rw [discriminantTypesValid_normalize body k]
  dsimp [normalizeTupleMarkersBody]
  rw [list_all_map_blocks_eq k body.basicBlocks _ (fun bb =>
    normalizeTupleMarkersStmts_preserves_all_non_unit_assign k _ rfl bb.statements)]

private theorem castTypesValid_normalize (body : Body) (k : LocalId) :
    castTypesValid (normalizeTupleMarkersBody body k) = castTypesValid body := by
  dsimp [castTypesValid, normalizeTupleMarkersBody]
  exact list_all_map_blocks_eq k body.basicBlocks _ (fun bb =>
    normalizeTupleMarkersStmts_preserves_all_non_unit_assign k _ rfl bb.statements)

private theorem assertConditionTypesValid_normalize (body : Body) (k : LocalId) :
    assertConditionTypesValid (normalizeTupleMarkersBody body k) =
      assertConditionTypesValid body := by
  dsimp [assertConditionTypesValid, normalizeTupleMarkersBody]
  exact list_all_map_blocks_eq k body.basicBlocks _ (fun _ => rfl)

private theorem basicBlocks_isEmpty_normalize (body : Body) (k : LocalId) :
    (normalizeTupleMarkersBody body k).basicBlocks.isEmpty =
      body.basicBlocks.isEmpty := by
  dsimp [normalizeTupleMarkersBody]
  cases body.basicBlocks <;> rfl

private theorem isFakePtrMetadataLocalV2_normalize (body : Body) (k lid : LocalId) :
    isFakePtrMetadataLocalV2 (normalizeTupleMarkersBody body k) lid =
      isFakePtrMetadataLocalV2 body lid := by
  dsimp [isFakePtrMetadataLocalV2, normalizeTupleMarkersBody]
  cases MirSemantics.getElem? body.locals lid with
  | none => rfl
  | some ty =>
    cases ty with
    | rawPtr m _ =>
      cases m with
      | shared =>
        dsimp
        rw [list_any_map_blocks_eq k body.basicBlocks _ (fun bb =>
          normalizeTupleMarkersStmts_preserves_any_non_unit_assign k
            (stmtAssignsFakeAddressOfToV2 lid) rfl bb.statements)]
        rw [list_all_map_blocks_eq k body.basicBlocks _ (fun bb => by
          dsimp
          rw [normalizeTupleMarkersStmts_preserves_all_non_unit_assign k
            (stmtRespectsFakePtrMetadataLocalV2 body.locals lid) rfl bb.statements])]
      | _ => rfl
    | _ => rfl

private theorem bodyFakeAddressOfValidV2_normalize (body : Body) (k : LocalId) :
    bodyFakeAddressOfValidV2 (normalizeTupleMarkersBody body k) =
      bodyFakeAddressOfValidV2 body := by
  have hstmt : ∀ (stmts : List StatementKind),
      (normalizeTupleMarkersStmts k stmts).all (fun stmt =>
        match stmt with
        | .assign dst rv =>
          match rv with
          | .fakeAddressOf _ =>
            dst.projection.isEmpty &&
              isFakePtrMetadataLocalV2 (normalizeTupleMarkersBody body k) dst.localId
          | _ => true
        | _ => true) =
      stmts.all (fun stmt =>
        match stmt with
        | .assign dst rv =>
          match rv with
          | .fakeAddressOf _ =>
            dst.projection.isEmpty && isFakePtrMetadataLocalV2 body dst.localId
          | _ => true
        | _ => true) := by
    intro stmts
    rw [normalizeTupleMarkersStmts_preserves_all_non_unit_assign k _ rfl stmts]
    induction stmts with
    | nil => rfl
    | cons st rest ih =>
      dsimp [List.all]
      rw [ih]
      cases st with
      | assign dst rv =>
        cases rv with
        | fakeAddressOf _ =>
          dsimp
          rw [isFakePtrMetadataLocalV2_normalize]
        | _ => rfl
      | _ => rfl
  dsimp [bodyFakeAddressOfValidV2]
  have hblks :
      (body.basicBlocks.map (fun bb =>
        { bb with statements := normalizeTupleMarkersStmts k bb.statements })).all
          (fun bb => bb.statements.all (fun stmt =>
            match stmt with
            | .assign dst rv =>
              match rv with
              | .fakeAddressOf _ =>
                dst.projection.isEmpty &&
                  isFakePtrMetadataLocalV2 (normalizeTupleMarkersBody body k) dst.localId
              | _ => true
            | _ => true)) =
      body.basicBlocks.all
          (fun bb => bb.statements.all (fun stmt =>
            match stmt with
            | .assign dst rv =>
              match rv with
              | .fakeAddressOf _ =>
                dst.projection.isEmpty && isFakePtrMetadataLocalV2 body dst.localId
              | _ => true
            | _ => true)) := by
    induction body.basicBlocks with
    | nil => rfl
    | cons bb rest ih =>
      dsimp [List.map, List.all]
      rw [hstmt bb.statements, ih]
  exact hblks

private theorem bodyHasRawPtrLocalLoopV2_normalize (body : Body) (k : LocalId)
    (idx : Nat) (tys : List MirTy) :
    bodyHasRawPtrLocalLoopV2 (normalizeTupleMarkersBody body k) idx tys =
      bodyHasRawPtrLocalLoopV2 body idx tys := by
  induction tys generalizing idx with
  | nil => rfl
  | cons ty rest ih =>
    dsimp [bodyHasRawPtrLocalLoopV2]
    rw [isFakePtrMetadataLocalV2_normalize body k idx, ih (idx + 1)]

private theorem bodyMixesRefsAndRawPtrsV2_normalize (body : Body) (k : LocalId) :
    bodyMixesRefsAndRawPtrsV2 (normalizeTupleMarkersBody body k) =
      bodyMixesRefsAndRawPtrsV2 body := by
  dsimp [bodyMixesRefsAndRawPtrsV2, bodyHasRawPtrLocalV2]
  rw [bodyHasRawPtrLocalLoopV2_normalize]
  rfl

private theorem bodyCallAdmittedV2_normalize (body : Body) (k : LocalId) :
    bodyCallAdmittedV2 (normalizeTupleMarkersBody body k) =
      bodyCallAdmittedV2 body := by
  dsimp [bodyCallAdmittedV2]
  rw [basicBlocks_isEmpty_normalize, storageAnnotationsInBounds_normalize,
    discriminantTypesValidV2_normalize, castTypesValid_normalize,
    assertConditionTypesValid_normalize, bodyMixesRefsAndRawPtrsV2_normalize,
    bodyFakeAddressOfValidV2_normalize]
  rfl

private theorem initStateV2_normalize (p : Program) (bIdx : DefId) (body : Body)
    (k : LocalId) (q : Query)
    (hb : MirSemantics.getElem? p.bodies bIdx = some body) :
    initStateV2 (normalizeTupleMarkersProg p bIdx k) q = initStateV2 p q := by
  dsimp [normalizeTupleMarkersProg]
  rw [hb]
  dsimp [initStateV2]
  cases (!Nat.beq p.pointerWidthBits 64 || !Nat.beq p.mirProfileVersion 2) with
  | true => rfl
  | false =>
    cases (!validCallerMemory q.callerMem) with
    | true => rfl
    | false =>
      cases hcmp : Nat.beq p.entryDefId bIdx with
      | true =>
        have heq : p.entryDefId = bIdx := Nat.eq_of_beq_eq_true hcmp
        subst heq
        have hlt : p.entryDefId < p.bodies.length := getElem?_lt_of_some hb
        rw [getElem?_replaceAt_eq p.bodies p.entryDefId _ hlt, hb]
        dsimp
        rw [basicBlocks_isEmpty_normalize, storageAnnotationsInBounds_normalize,
          discriminantTypesValidV2_normalize, castTypesValid_normalize,
          assertConditionTypesValid_normalize, initLocalsLoop_normalize]
        rfl
      | false =>
        have hne : p.entryDefId ≠ bIdx := (nat_beq_false_iff _ _).mp hcmp
        rw [getElem?_replaceAt_ne p.bodies bIdx p.entryDefId _ hne]

private theorem getElem?_map_normalizeBlocks (k : LocalId)
    (blocks : List BasicBlock) (idx : Nat) :
    MirSemantics.getElem?
        (blocks.map (fun bb =>
          { bb with statements := normalizeTupleMarkersStmts k bb.statements }))
        idx =
      (MirSemantics.getElem? blocks idx).map (fun bb =>
        { bb with statements := normalizeTupleMarkersStmts k bb.statements }) := by
  induction blocks generalizing idx with
  | nil => cases idx <;> rfl
  | cons bb rest ih =>
    cases idx with
    | zero => rfl
    | succ idx' => exact ih idx'

private theorem activeFrameBody_normalize_eq (p : Program) (bIdx : DefId)
    (body : Body) (k : LocalId) (frame : FrameState)
    (hb : MirSemantics.getElem? p.bodies bIdx = some body) :
    (frame.sysrootOp? = none → frame.defId = bIdx →
      activeFrameBody (normalizeTupleMarkersProg p bIdx k) frame =
        some (normalizeTupleMarkersBody body k) ∧
      activeFrameBody p frame = some body) ∧
    (frame.sysrootOp? ≠ none ∨ frame.defId ≠ bIdx →
      activeFrameBody (normalizeTupleMarkersProg p bIdx k) frame =
        activeFrameBody p frame) := by
  constructor
  · intro hsr heq
    dsimp [normalizeTupleMarkersProg, activeFrameBody]
    rw [hb, hsr, heq]
    have hlt : bIdx < p.bodies.length := getElem?_lt_of_some hb
    dsimp
    rw [getElem?_replaceAt_eq p.bodies bIdx _ hlt, hb]
    exact ⟨rfl, rfl⟩
  · intro hor
    dsimp [normalizeTupleMarkersProg, activeFrameBody]
    rw [hb]
    cases hsr : frame.sysrootOp? with
    | some _ => rfl
    | none =>
      cases hor with
      | inl hne => exact False.elim (hne hsr)
      | inr hne =>
        dsimp
        rw [getElem?_replaceAt_ne p.bodies bIdx frame.defId _ hne]

private theorem evalCallV2_normalize_prog (p : Program) (bIdx : DefId)
    (body : Body) (k : LocalId)
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (callerBody : Body) (frame : FrameState) (callers : List FrameState)
    (mem : MemoryState) (callerMem : CallerMemory) (callee : DefId)
    (args : List Operand) (dst : Place) (target : Option BasicBlockId)
    (unwind : UnwindAction) :
    evalCallV2 (normalizeTupleMarkersProg p bIdx k) callerBody frame callers mem
        callerMem callee args dst target unwind =
      evalCallV2 p callerBody frame callers mem callerMem callee args dst target
        unwind := by
  have hmain : ∀ (t : BasicBlockId) (calleeBody1 calleeBody2 : Body),
      bodyCallAdmittedV2 calleeBody1 = bodyCallAdmittedV2 calleeBody2 →
      calleeBody1.locals = calleeBody2.locals →
      calleeBody1.argumentCount = calleeBody2.argumentCount →
      (∀ argVals,
        initLocalsLoop calleeBody1 argVals 0 calleeBody1.locals =
          initLocalsLoop calleeBody2 argVals 0 calleeBody2.locals) →
      (∀ (dstTy : MirTy),
        ((if !bodyCallAdmittedV2 calleeBody1 then
          StepResult.fault FaultKind.unsupported
        else
          match MirSemantics.getElem? calleeBody1.locals 0 with
          | none => .fault .unsupported
          | some retTy =>
            if !MirTy.beq retTy dstTy then
              .fault .unsupported
            else
              let paramTys := (calleeBody1.locals.drop 1).take calleeBody1.argumentCount
              match evalArgOperandsV2 callerBody.locals frame.locals mem args with
              | .error fk => .fault fk
              | .ok (typedArgs, locals1, mem1) =>
                match MirSemantics.getElem? locals1 dst.localId with
                | none => .fault .unsupported
                | some .dead => .fault .undefined
                | some _ =>
                  let argVals := argValues typedArgs
                  if !typedArgsMatchV2 typedArgs paramTys ||
                      !checkArgsMatchV2 argVals paramTys then
                    .fault .unsupported
                  else if !refsValidInMemList mem1 paramTys argVals ||
                      !spansPairwiseDisjoint
                        (valueAccessSpansList mem1 paramTys argVals) then
                    .fault .undefined
                  else
                    let calleeFrame : FrameState := {
                      defId := callee
                      blockIdx := 0
                      stmtIdx := 0
                      locals :=
                        initLocalsLoop calleeBody1 argVals 0 calleeBody1.locals
                      retDst? := some dst
                      retTarget? := some t
                    }
                    let callerNext : FrameState := { frame with locals := locals1 }
                    let nextState : State := {
                      frames := calleeFrame :: callerNext :: callers
                      callerMem
                      mem := mem1
                    }
                    StepResult.step nextState) : StepResult State TerminalOut) =
        ((if !bodyCallAdmittedV2 calleeBody2 then
          StepResult.fault FaultKind.unsupported
        else
          match MirSemantics.getElem? calleeBody2.locals 0 with
          | none => .fault .unsupported
          | some retTy =>
            if !MirTy.beq retTy dstTy then
              .fault .unsupported
            else
              let paramTys := (calleeBody2.locals.drop 1).take calleeBody2.argumentCount
              match evalArgOperandsV2 callerBody.locals frame.locals mem args with
              | .error fk => .fault fk
              | .ok (typedArgs, locals1, mem1) =>
                match MirSemantics.getElem? locals1 dst.localId with
                | none => .fault .unsupported
                | some .dead => .fault .undefined
                | some _ =>
                  let argVals := argValues typedArgs
                  if !typedArgsMatchV2 typedArgs paramTys ||
                      !checkArgsMatchV2 argVals paramTys then
                    .fault .unsupported
                  else if !refsValidInMemList mem1 paramTys argVals ||
                      !spansPairwiseDisjoint
                        (valueAccessSpansList mem1 paramTys argVals) then
                    .fault .undefined
                  else
                    let calleeFrame : FrameState := {
                      defId := callee
                      blockIdx := 0
                      stmtIdx := 0
                      locals :=
                        initLocalsLoop calleeBody2 argVals 0 calleeBody2.locals
                      retDst? := some dst
                      retTarget? := some t
                    }
                    let callerNext : FrameState := { frame with locals := locals1 }
                    let nextState : State := {
                      frames := calleeFrame :: callerNext :: callers
                      callerMem
                      mem := mem1
                    }
                    StepResult.step nextState) : StepResult State TerminalOut)) := by
    intro t c1 c2 hadm hloc harg hinit dstTy
    rw [hadm, hloc, harg]
    cases (!bodyCallAdmittedV2 c2) with
    | true => rfl
    | false =>
      dsimp
      cases MirSemantics.getElem? c2.locals 0 with
      | none => rfl
      | some retTy =>
        dsimp
        cases (!MirTy.beq retTy dstTy) with
        | true => rfl
        | false =>
          dsimp
          cases evalArgOperandsV2 callerBody.locals frame.locals mem args with
          | error _ => rfl
          | ok triple =>
            cases triple with
            | mk typedArgs pair =>
              cases pair with
              | mk locals1 mem1 =>
                dsimp
                cases MirSemantics.getElem? locals1 dst.localId with
                | none => rfl
                | some slot =>
                  cases slot with
                  | dead => rfl
                  | immediate _ =>
                    dsimp
                    have hi := hinit (argValues typedArgs)
                    rw [hloc] at hi
                    rw [hi]
                  | indirect _ =>
                    dsimp
                    have hi := hinit (argValues typedArgs)
                    rw [hloc] at hi
                    rw [hi]
                  | partialTuple _ =>
                    dsimp
                    have hi := hinit (argValues typedArgs)
                    rw [hloc] at hi
                    rw [hi]
  dsimp [normalizeTupleMarkersProg]
  rw [hb]
  dsimp [evalCallV2]
  cases target with
  | none => rfl
  | some t =>
    cases unwind with
    | cleanup _ => rfl
    | continue_ =>
      dsimp
      cases (!moveDefinitelyDisjoint args dst) with
      | true => rfl
      | false =>
        dsimp
        cases (callInPlaceArgsV2 frame.locals args) with
        | true => rfl
        | false =>
          dsimp
          cases (localIsIndirectV2 frame.locals dst.localId) with
          | true => rfl
          | false =>
            dsimp
            cases MirSemantics.getElem? callerBody.locals dst.localId with
            | none => rfl
            | some dstTy =>
              cases hcmp : Nat.beq callee bIdx with
              | true =>
                have heq : callee = bIdx := Nat.eq_of_beq_eq_true hcmp
                subst heq
                have hlt : callee < p.bodies.length := getElem?_lt_of_some hb
                rw [getElem?_replaceAt_eq p.bodies callee _ hlt, hb]
                exact hmain t (normalizeTupleMarkersBody body k) body
                  (bodyCallAdmittedV2_normalize body k) rfl rfl
                  (fun av => initLocalsLoop_normalize body k av 0 body.locals) dstTy
              | false =>
                have hne : callee ≠ bIdx := (nat_beq_false_iff _ _).mp hcmp
                rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]
    | unreachable =>
      dsimp
      cases (!moveDefinitelyDisjoint args dst) with
      | true => rfl
      | false =>
        dsimp
        cases (callInPlaceArgsV2 frame.locals args) with
        | true => rfl
        | false =>
          dsimp
          cases (localIsIndirectV2 frame.locals dst.localId) with
          | true => rfl
          | false =>
            dsimp
            cases MirSemantics.getElem? callerBody.locals dst.localId with
            | none => rfl
            | some dstTy =>
              cases hcmp : Nat.beq callee bIdx with
              | true =>
                have heq : callee = bIdx := Nat.eq_of_beq_eq_true hcmp
                subst heq
                have hlt : callee < p.bodies.length := getElem?_lt_of_some hb
                rw [getElem?_replaceAt_eq p.bodies callee _ hlt, hb]
                exact hmain t (normalizeTupleMarkersBody body k) body
                  (bodyCallAdmittedV2_normalize body k) rfl rfl
                  (fun av => initLocalsLoop_normalize body k av 0 body.locals) dstTy
              | false =>
                have hne : callee ≠ bIdx := (nat_beq_false_iff _ _).mp hcmp
                rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]
    | terminate =>
      dsimp
      cases (!moveDefinitelyDisjoint args dst) with
      | true => rfl
      | false =>
        dsimp
        cases (callInPlaceArgsV2 frame.locals args) with
        | true => rfl
        | false =>
          dsimp
          cases (localIsIndirectV2 frame.locals dst.localId) with
          | true => rfl
          | false =>
            dsimp
            cases MirSemantics.getElem? callerBody.locals dst.localId with
            | none => rfl
            | some dstTy =>
              cases hcmp : Nat.beq callee bIdx with
              | true =>
                have heq : callee = bIdx := Nat.eq_of_beq_eq_true hcmp
                subst heq
                have hlt : callee < p.bodies.length := getElem?_lt_of_some hb
                rw [getElem?_replaceAt_eq p.bodies callee _ hlt, hb]
                exact hmain t (normalizeTupleMarkersBody body k) body
                  (bodyCallAdmittedV2_normalize body k) rfl rfl
                  (fun av => initLocalsLoop_normalize body k av 0 body.locals) dstTy
              | false =>
                have hne : callee ≠ bIdx := (nat_beq_false_iff _ _).mp hcmp
                rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]

private theorem enterCalleeV2_normalize (frame : FrameState)
    (callers : List FrameState) (callerMem : CallerMemory) (callee : DefId)
    (body : Body) (k : LocalId) (typedArgs : List (MirTy × Val))
    (locals1 : List LocalSlot) (mem1 : MemoryState) (dst : Place)
    (target : Option BasicBlockId) :
    enterCalleeV2 frame callers callerMem callee
        (normalizeTupleMarkersBody body k) typedArgs locals1 mem1 dst target =
      enterCalleeV2 frame callers callerMem callee body typedArgs locals1 mem1
        dst target := by
  dsimp [enterCalleeV2]
  rw [initLocalsLoop_normalize]
  rfl

private theorem evalCallViaV2_normalize_prog (p : Program) (bIdx : DefId)
    (body : Body) (k : LocalId)
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (callerBody : Body) (frame : FrameState) (callers : List FrameState)
    (mem : MemoryState) (callerMem : CallerMemory) (via : CallVia)
    (callee : DefId) (args : List Operand) (dst : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction) :
    evalCallViaV2 (normalizeTupleMarkersProg p bIdx k) callerBody frame callers
        mem callerMem via callee args dst target unwind =
      evalCallViaV2 p callerBody frame callers mem callerMem via callee args dst
        target unwind := by
  have hstep_callee : ∀ (t : BasicBlockId) (dstTy : MirTy) (calleeBody1 calleeBody2 : Body),
      bodyCallAdmittedV2 calleeBody1 = bodyCallAdmittedV2 calleeBody2 →
      calleeBody1.locals = calleeBody2.locals →
      (∀ typedArgs locals1 mem1,
        enterCalleeV2 frame callers callerMem callee calleeBody1 typedArgs
            locals1 mem1 dst (some t) =
          enterCalleeV2 frame callers callerMem callee calleeBody2 typedArgs
            locals1 mem1 dst (some t)) →
      (if !bodyCallAdmittedV2 calleeBody1 then
        StepResult.fault FaultKind.unsupported
      else
        match MirSemantics.getElem? calleeBody1.locals 0 with
        | none => .fault .unsupported
        | some retTy =>
          match via with
          | .refPartialEq _ =>
            if !MirTy.beq retTy .bool || !MirTy.beq dstTy .bool ||
                !Nat.beq args.length 2 then
              .fault .unsupported
            else
              match evalArgOperandsV2 callerBody.locals frame.locals mem args with
              | .error fk => .fault fk
              | .ok (outerArgs, locals1, mem1) =>
                match MirSemantics.getElem? locals1 dst.localId with
                | none => .fault .unsupported
                | some .dead => .fault .undefined
                | some _ =>
                  let outerTys := argTypes outerArgs
                  let outerVals := argValues outerArgs
                  if !refsValidInMemList mem1 outerTys outerVals ||
                      !spansPairwiseDisjoint
                        (refAccessSpansList outerTys outerVals) then
                    .fault .undefined
                  else
                    match derefSharedRefArgsV2 mem1 outerArgs with
                    | .error fk => .fault fk
                    | .ok typedArgs =>
                      enterCalleeV2 frame callers callerMem callee
                        calleeBody1 typedArgs locals1 mem1 dst (some t)
          | .boxClone pointee =>
            if !MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
                isUnsizedTy pointee || !isOwnedDataTyV2 pointee then
              .fault .unsupported
            else
              match layoutOfTyV2 pointee,
                  evalArgOperandsV2 callerBody.locals frame.locals mem args with
              | none, _ => .fault .unsupported
              | _, .error fk => .fault fk
              | some lay, .ok (outerArgs, locals1, mem1) =>
                match MirSemantics.getElem? locals1 dst.localId with
                | none => .fault .unsupported
                | some .dead => .fault .undefined
                | some _ =>
                  let outerTys := argTypes outerArgs
                  let outerVals := argValues outerArgs
                  if !refsValidInMemList mem1 outerTys outerVals ||
                      !spansPairwiseDisjoint
                        (refAccessSpansList outerTys outerVals) then
                    .fault .undefined
                  else
                    match outerArgs with
                    | [(.ref .shared (.box pt), .ptr selfPtr)] =>
                      if !MirTy.beq pt pointee then
                        .fault .unsupported
                      else
                        match readBoxFromRef mem1 false pointee selfPtr with
                        | .error fk => .fault fk
                        | .ok b =>
                          match b.len with
                          | some _ => .fault .unsupported
                          | none =>
                            let (mem2, newPtr) :=
                              if Nat.beq lay.size 0 then
                                (mem1, danglingAligned lay.alignLog2)
                              else
                                allocHeapBuffer mem1 lay.size lay.alignLog2
                            match writePlaceV2 callerBody.locals locals1 mem2 dst
                                (.box pointee) (.boxPtr newPtr none) with
                            | .error fk => .fault fk
                            | .ok (locals2, mem3) =>
                              enterCalleeV2 frame callers callerMem callee
                                calleeBody1
                                [(.ref .shared pointee, .ptr b.ptr)]
                                locals2 mem3 dst (some t)
                    | _ => .fault .unsupported
          | .partialOrd _ _ =>
            if !isOptionOrderingTyV2 retTy || !MirTy.beq dstTy .bool ||
                !Nat.beq args.length 2 then
              .fault .unsupported
            else
              match evalArgOperandsV2 callerBody.locals frame.locals mem args with
              | .error fk => .fault fk
              | .ok (typedArgs, locals1, mem1) =>
                match MirSemantics.getElem? locals1 dst.localId with
                | none => .fault .unsupported
                | some .dead => .fault .undefined
                | some _ =>
                  match typedArgs with
                  | [(.ref .shared ty1, _), (.ref .shared ty2, _)] =>
                    if !MirTy.beq ty1 ty2 then
                      .fault .unsupported
                    else
                      enterCalleeV2 frame callers callerMem callee
                        calleeBody1 typedArgs locals1 mem1 dst (some t)
                  | _ => .fault .unsupported) =
      (if !bodyCallAdmittedV2 calleeBody2 then
        StepResult.fault FaultKind.unsupported
      else
        match MirSemantics.getElem? calleeBody2.locals 0 with
        | none => .fault .unsupported
        | some retTy =>
          match via with
          | .refPartialEq _ =>
            if !MirTy.beq retTy .bool || !MirTy.beq dstTy .bool ||
                !Nat.beq args.length 2 then
              .fault .unsupported
            else
              match evalArgOperandsV2 callerBody.locals frame.locals mem args with
              | .error fk => .fault fk
              | .ok (outerArgs, locals1, mem1) =>
                match MirSemantics.getElem? locals1 dst.localId with
                | none => .fault .unsupported
                | some .dead => .fault .undefined
                | some _ =>
                  let outerTys := argTypes outerArgs
                  let outerVals := argValues outerArgs
                  if !refsValidInMemList mem1 outerTys outerVals ||
                      !spansPairwiseDisjoint
                        (refAccessSpansList outerTys outerVals) then
                    .fault .undefined
                  else
                    match derefSharedRefArgsV2 mem1 outerArgs with
                    | .error fk => .fault fk
                    | .ok typedArgs =>
                      enterCalleeV2 frame callers callerMem callee
                        calleeBody2 typedArgs locals1 mem1 dst (some t)
          | .boxClone pointee =>
            if !MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
                isUnsizedTy pointee || !isOwnedDataTyV2 pointee then
              .fault .unsupported
            else
              match layoutOfTyV2 pointee,
                  evalArgOperandsV2 callerBody.locals frame.locals mem args with
              | none, _ => .fault .unsupported
              | _, .error fk => .fault fk
              | some lay, .ok (outerArgs, locals1, mem1) =>
                match MirSemantics.getElem? locals1 dst.localId with
                | none => .fault .unsupported
                | some .dead => .fault .undefined
                | some _ =>
                  let outerTys := argTypes outerArgs
                  let outerVals := argValues outerArgs
                  if !refsValidInMemList mem1 outerTys outerVals ||
                      !spansPairwiseDisjoint
                        (refAccessSpansList outerTys outerVals) then
                    .fault .undefined
                  else
                    match outerArgs with
                    | [(.ref .shared (.box pt), .ptr selfPtr)] =>
                      if !MirTy.beq pt pointee then
                        .fault .unsupported
                      else
                        match readBoxFromRef mem1 false pointee selfPtr with
                        | .error fk => .fault fk
                        | .ok b =>
                          match b.len with
                          | some _ => .fault .unsupported
                          | none =>
                            let (mem2, newPtr) :=
                              if Nat.beq lay.size 0 then
                                (mem1, danglingAligned lay.alignLog2)
                              else
                                allocHeapBuffer mem1 lay.size lay.alignLog2
                            match writePlaceV2 callerBody.locals locals1 mem2 dst
                                (.box pointee) (.boxPtr newPtr none) with
                            | .error fk => .fault fk
                            | .ok (locals2, mem3) =>
                              enterCalleeV2 frame callers callerMem callee
                                calleeBody2
                                [(.ref .shared pointee, .ptr b.ptr)]
                                locals2 mem3 dst (some t)
                    | _ => .fault .unsupported
          | .partialOrd _ _ =>
            if !isOptionOrderingTyV2 retTy || !MirTy.beq dstTy .bool ||
                !Nat.beq args.length 2 then
              .fault .unsupported
            else
              match evalArgOperandsV2 callerBody.locals frame.locals mem args with
              | .error fk => .fault fk
              | .ok (typedArgs, locals1, mem1) =>
                match MirSemantics.getElem? locals1 dst.localId with
                | none => .fault .unsupported
                | some .dead => .fault .undefined
                | some _ =>
                  match typedArgs with
                  | [(.ref .shared ty1, _), (.ref .shared ty2, _)] =>
                    if !MirTy.beq ty1 ty2 then
                      .fault .unsupported
                    else
                      enterCalleeV2 frame callers callerMem callee
                        calleeBody2 typedArgs locals1 mem1 dst (some t)
                  | _ => .fault .unsupported) := by
    intro t dstTy c1 c2 hadm hloc hent
    rw [hadm, hloc]
    cases (!bodyCallAdmittedV2 c2) with
    | true => rfl
    | false =>
      dsimp
      cases MirSemantics.getElem? c2.locals 0 with
      | none => rfl
      | some retTy =>
        cases via with
        | refPartialEq _ =>
          dsimp
          cases (!MirTy.beq retTy .bool || !MirTy.beq dstTy .bool || !Nat.beq args.length 2) with
          | true => rfl
          | false =>
            dsimp
            cases evalArgOperandsV2 callerBody.locals frame.locals mem args with
            | error _ => rfl
            | ok triple =>
              cases triple with
              | mk outerArgs pair =>
                cases pair with
                | mk locals1 mem1 =>
                  dsimp
                  cases MirSemantics.getElem? locals1 dst.localId with
                  | none => rfl
                  | some slot =>
                    cases slot with
                    | dead => rfl
                    | immediate _ =>
                      dsimp
                      cases (!refsValidInMemList mem1 (argTypes outerArgs) (argValues outerArgs) ||
                          !spansPairwiseDisjoint (refAccessSpansList (argTypes outerArgs) (argValues outerArgs))) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases derefSharedRefArgsV2 mem1 outerArgs with
                        | error _ => rfl
                        | ok typedArgs => exact hent typedArgs locals1 mem1
                    | indirect _ =>
                      dsimp
                      cases (!refsValidInMemList mem1 (argTypes outerArgs) (argValues outerArgs) ||
                          !spansPairwiseDisjoint (refAccessSpansList (argTypes outerArgs) (argValues outerArgs))) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases derefSharedRefArgsV2 mem1 outerArgs with
                        | error _ => rfl
                        | ok typedArgs => exact hent typedArgs locals1 mem1
                    | partialTuple _ =>
                      dsimp
                      cases (!refsValidInMemList mem1 (argTypes outerArgs) (argValues outerArgs) ||
                          !spansPairwiseDisjoint (refAccessSpansList (argTypes outerArgs) (argValues outerArgs))) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases derefSharedRefArgsV2 mem1 outerArgs with
                        | error _ => rfl
                        | ok typedArgs => exact hent typedArgs locals1 mem1
        | boxClone pointee =>
          dsimp
          cases (!MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
              isUnsizedTy pointee || !isOwnedDataTyV2 pointee) with
          | true => rfl
          | false =>
            dsimp
            cases layoutOfTyV2 pointee with
            | none => rfl
            | some lay =>
              cases evalArgOperandsV2 callerBody.locals frame.locals mem args with
              | error _ => rfl
              | ok triple =>
                cases triple with
                | mk outerArgs pair =>
                  cases pair with
                  | mk locals1 mem1 =>
                    dsimp
                    have hslot_done :
                        (if !refsValidInMemList mem1 (argTypes outerArgs) (argValues outerArgs) ||
                            !spansPairwiseDisjoint (refAccessSpansList (argTypes outerArgs) (argValues outerArgs)) then
                          StepResult.fault FaultKind.undefined
                        else
                          match outerArgs with
                          | [(.ref .shared (.box pt), .ptr selfPtr)] =>
                            if !MirTy.beq pt pointee then
                              .fault .unsupported
                            else
                              match readBoxFromRef mem1 false pointee selfPtr with
                              | .error fk => .fault fk
                              | .ok b =>
                                match b.len with
                                | some _ => .fault .unsupported
                                | none =>
                                  let (mem2, newPtr) :=
                                    if Nat.beq lay.size 0 then
                                      (mem1, danglingAligned lay.alignLog2)
                                    else
                                      allocHeapBuffer mem1 lay.size lay.alignLog2
                                  match writePlaceV2 callerBody.locals locals1 mem2 dst
                                      (.box pointee) (.boxPtr newPtr none) with
                                  | .error fk => .fault fk
                                  | .ok (locals2, mem3) =>
                                    enterCalleeV2 frame callers callerMem callee c1
                                      [(.ref .shared pointee, .ptr b.ptr)]
                                      locals2 mem3 dst (some t)
                          | _ => .fault .unsupported) =
                        (if !refsValidInMemList mem1 (argTypes outerArgs) (argValues outerArgs) ||
                            !spansPairwiseDisjoint (refAccessSpansList (argTypes outerArgs) (argValues outerArgs)) then
                          StepResult.fault FaultKind.undefined
                        else
                          match outerArgs with
                          | [(.ref .shared (.box pt), .ptr selfPtr)] =>
                            if !MirTy.beq pt pointee then
                              .fault .unsupported
                            else
                              match readBoxFromRef mem1 false pointee selfPtr with
                              | .error fk => .fault fk
                              | .ok b =>
                                match b.len with
                                | some _ => .fault .unsupported
                                | none =>
                                  let (mem2, newPtr) :=
                                    if Nat.beq lay.size 0 then
                                      (mem1, danglingAligned lay.alignLog2)
                                    else
                                      allocHeapBuffer mem1 lay.size lay.alignLog2
                                  match writePlaceV2 callerBody.locals locals1 mem2 dst
                                      (.box pointee) (.boxPtr newPtr none) with
                                  | .error fk => .fault fk
                                  | .ok (locals2, mem3) =>
                                    enterCalleeV2 frame callers callerMem callee c2
                                      [(.ref .shared pointee, .ptr b.ptr)]
                                      locals2 mem3 dst (some t)
                          | _ => .fault .unsupported) := by
                      cases (!refsValidInMemList mem1 (argTypes outerArgs) (argValues outerArgs) ||
                          !spansPairwiseDisjoint (refAccessSpansList (argTypes outerArgs) (argValues outerArgs))) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases outerArgs with
                        | nil => rfl
                        | cons hd tl =>
                          cases hd with
                          | mk argTy argVal =>
                            cases argTy with
                            | ref m inner =>
                              cases m with
                              | shared =>
                                cases inner with
                                | box pt =>
                                  cases argVal with
                                  | ptr selfPtr =>
                                    cases tl with
                                    | cons _ _ => rfl
                                    | nil =>
                                      dsimp
                                      cases (!MirTy.beq pt pointee) with
                                      | true => rfl
                                      | false =>
                                        dsimp
                                        cases readBoxFromRef mem1 false pointee selfPtr with
                                        | error _ => rfl
                                        | ok b =>
                                          dsimp
                                          cases b.len with
                                          | some _ => rfl
                                          | none =>
                                            dsimp
                                            cases writePlaceV2 callerBody.locals locals1
                                                (if Nat.beq lay.size 0 then (mem1, danglingAligned lay.alignLog2)
                                                 else allocHeapBuffer mem1 lay.size lay.alignLog2).1
                                                dst (.box pointee)
                                                (.boxPtr (if Nat.beq lay.size 0 then (mem1, danglingAligned lay.alignLog2)
                                                 else allocHeapBuffer mem1 lay.size lay.alignLog2).2 none) with
                                            | error _ => rfl
                                            | ok wp =>
                                              cases wp with
                                              | mk locals2 mem3 =>
                                                exact hent [(.ref .shared pointee, .ptr b.ptr)] locals2 mem3
                                  | _ => rfl
                                | _ => rfl
                              | _ => rfl
                            | _ => rfl
                    cases MirSemantics.getElem? locals1 dst.localId with
                    | none => rfl
                    | some slot =>
                      cases slot with
                      | dead => rfl
                      | immediate _ => exact hslot_done
                      | indirect _ => exact hslot_done
                      | partialTuple _ => exact hslot_done
        | partialOrd _ _ =>
          dsimp
          cases (!isOptionOrderingTyV2 retTy || !MirTy.beq dstTy .bool || !Nat.beq args.length 2) with
          | true => rfl
          | false =>
            dsimp
            cases evalArgOperandsV2 callerBody.locals frame.locals mem args with
            | error _ => rfl
            | ok triple =>
              cases triple with
              | mk typedArgs pair =>
                cases pair with
                | mk locals1 mem1 =>
                  dsimp
                  have hslot_done :
                      (match typedArgs with
                      | [(.ref .shared ty1, _), (.ref .shared ty2, _)] =>
                        if !MirTy.beq ty1 ty2 then
                          StepResult.fault FaultKind.unsupported
                        else
                          enterCalleeV2 frame callers callerMem callee
                            c1 typedArgs locals1 mem1 dst (some t)
                      | _ => .fault .unsupported) =
                      (match typedArgs with
                      | [(.ref .shared ty1, _), (.ref .shared ty2, _)] =>
                        if !MirTy.beq ty1 ty2 then
                          StepResult.fault FaultKind.unsupported
                        else
                          enterCalleeV2 frame callers callerMem callee
                            c2 typedArgs locals1 mem1 dst (some t)
                      | _ => .fault .unsupported) := by
                    cases typedArgs with
                    | nil => rfl
                    | cons p1 rest1 =>
                      cases p1 with
                      | mk ty1 v1 =>
                        cases ty1 with
                        | ref sm1 pt1 =>
                          cases sm1 with
                          | «mut» => rfl
                          | shared =>
                            cases rest1 with
                            | nil => rfl
                            | cons p2 rest2 =>
                              cases p2 with
                              | mk ty2 v2 =>
                                cases ty2 with
                                | ref sm2 pt2 =>
                                  cases sm2 with
                                  | «mut» => rfl
                                  | shared =>
                                    cases rest2 with
                                    | cons _ _ => rfl
                                    | nil =>
                                      dsimp
                                      cases (!MirTy.beq pt1 pt2) with
                                      | true => rfl
                                      | false =>
                                        dsimp
                                        exact hent [(.ref .shared pt1, v1), (.ref .shared pt2, v2)] locals1 mem1
                                | _ => rfl
                        | _ => rfl
                  cases MirSemantics.getElem? locals1 dst.localId with
                  | none => rfl
                  | some slot =>
                    cases slot with
                    | dead => rfl
                    | immediate _ => exact hslot_done
                    | indirect _ => exact hslot_done
                    | partialTuple _ => exact hslot_done
  dsimp [normalizeTupleMarkersProg]
  rw [hb]
  dsimp [evalCallViaV2]
  cases target with
  | none => rfl
  | some t =>
    have hdispatched :
        (if !(moveDefinitelyDisjoint args dst) then
          StepResult.fault FaultKind.unsupported
        else if callInPlaceArgsV2 frame.locals args then
          .fault .unsupported
        else if localIsIndirectV2 frame.locals dst.localId then
          .fault .unsupported
        else
          match MirSemantics.getElem? callerBody.locals dst.localId,
              MirSemantics.getElem?
                (replaceAt bIdx (normalizeTupleMarkersBody body k) p.bodies) callee with
          | some dstTy, some calleeBody =>
            if !bodyCallAdmittedV2 calleeBody then
              .fault .unsupported
            else
              match MirSemantics.getElem? calleeBody.locals 0 with
              | none => .fault .unsupported
              | some retTy =>
                match via with
                | .refPartialEq _ =>
                  if !MirTy.beq retTy .bool || !MirTy.beq dstTy .bool ||
                      !Nat.beq args.length 2 then
                    .fault .unsupported
                  else
                    match evalArgOperandsV2 callerBody.locals frame.locals mem args with
                    | .error fk => .fault fk
                    | .ok (outerArgs, locals1, mem1) =>
                      match MirSemantics.getElem? locals1 dst.localId with
                      | none => .fault .unsupported
                      | some .dead => .fault .undefined
                      | some _ =>
                        let outerTys := argTypes outerArgs
                        let outerVals := argValues outerArgs
                        if !refsValidInMemList mem1 outerTys outerVals ||
                            !spansPairwiseDisjoint
                              (refAccessSpansList outerTys outerVals) then
                          .fault .undefined
                        else
                          match derefSharedRefArgsV2 mem1 outerArgs with
                          | .error fk => .fault fk
                          | .ok typedArgs =>
                            enterCalleeV2 frame callers callerMem callee
                              calleeBody typedArgs locals1 mem1 dst (some t)
                | .boxClone pointee =>
                  if !MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
                      isUnsizedTy pointee || !isOwnedDataTyV2 pointee then
                    .fault .unsupported
                  else
                    match layoutOfTyV2 pointee,
                        evalArgOperandsV2 callerBody.locals frame.locals mem args with
                    | none, _ => .fault .unsupported
                    | _, .error fk => .fault fk
                    | some lay, .ok (outerArgs, locals1, mem1) =>
                      match MirSemantics.getElem? locals1 dst.localId with
                      | none => .fault .unsupported
                      | some .dead => .fault .undefined
                      | some _ =>
                        let outerTys := argTypes outerArgs
                        let outerVals := argValues outerArgs
                        if !refsValidInMemList mem1 outerTys outerVals ||
                            !spansPairwiseDisjoint
                              (refAccessSpansList outerTys outerVals) then
                          .fault .undefined
                        else
                          match outerArgs with
                          | [(.ref .shared (.box pt), .ptr selfPtr)] =>
                            if !MirTy.beq pt pointee then
                              .fault .unsupported
                            else
                              match readBoxFromRef mem1 false pointee selfPtr with
                              | .error fk => .fault fk
                              | .ok b =>
                                match b.len with
                                | some _ => .fault .unsupported
                                | none =>
                                  let (mem2, newPtr) :=
                                    if Nat.beq lay.size 0 then
                                      (mem1, danglingAligned lay.alignLog2)
                                    else
                                      allocHeapBuffer mem1 lay.size lay.alignLog2
                                  match writePlaceV2 callerBody.locals locals1 mem2 dst
                                      (.box pointee) (.boxPtr newPtr none) with
                                  | .error fk => .fault fk
                                  | .ok (locals2, mem3) =>
                                    enterCalleeV2 frame callers callerMem callee
                                      calleeBody
                                      [(.ref .shared pointee, .ptr b.ptr)]
                                      locals2 mem3 dst (some t)
                          | _ => .fault .unsupported
                | .partialOrd _ _ =>
                  if !isOptionOrderingTyV2 retTy || !MirTy.beq dstTy .bool ||
                      !Nat.beq args.length 2 then
                    .fault .unsupported
                  else
                    match evalArgOperandsV2 callerBody.locals frame.locals mem args with
                    | .error fk => .fault fk
                    | .ok (typedArgs, locals1, mem1) =>
                      match MirSemantics.getElem? locals1 dst.localId with
                      | none => .fault .unsupported
                      | some .dead => .fault .undefined
                      | some _ =>
                        match typedArgs with
                        | [(.ref .shared ty1, _), (.ref .shared ty2, _)] =>
                          if !MirTy.beq ty1 ty2 then
                            .fault .unsupported
                          else
                            enterCalleeV2 frame callers callerMem callee
                              calleeBody typedArgs locals1 mem1 dst (some t)
                        | _ => .fault .unsupported
          | _, _ => .fault .unsupported) =
        (if !(moveDefinitelyDisjoint args dst) then
          StepResult.fault FaultKind.unsupported
        else if callInPlaceArgsV2 frame.locals args then
          .fault .unsupported
        else if localIsIndirectV2 frame.locals dst.localId then
          .fault .unsupported
        else
          match MirSemantics.getElem? callerBody.locals dst.localId,
              MirSemantics.getElem? p.bodies callee with
          | some dstTy, some calleeBody =>
            if !bodyCallAdmittedV2 calleeBody then
              .fault .unsupported
            else
              match MirSemantics.getElem? calleeBody.locals 0 with
              | none => .fault .unsupported
              | some retTy =>
                match via with
                | .refPartialEq _ =>
                  if !MirTy.beq retTy .bool || !MirTy.beq dstTy .bool ||
                      !Nat.beq args.length 2 then
                    .fault .unsupported
                  else
                    match evalArgOperandsV2 callerBody.locals frame.locals mem args with
                    | .error fk => .fault fk
                    | .ok (outerArgs, locals1, mem1) =>
                      match MirSemantics.getElem? locals1 dst.localId with
                      | none => .fault .unsupported
                      | some .dead => .fault .undefined
                      | some _ =>
                        let outerTys := argTypes outerArgs
                        let outerVals := argValues outerArgs
                        if !refsValidInMemList mem1 outerTys outerVals ||
                            !spansPairwiseDisjoint
                              (refAccessSpansList outerTys outerVals) then
                          .fault .undefined
                        else
                          match derefSharedRefArgsV2 mem1 outerArgs with
                          | .error fk => .fault fk
                          | .ok typedArgs =>
                            enterCalleeV2 frame callers callerMem callee
                              calleeBody typedArgs locals1 mem1 dst (some t)
                | .boxClone pointee =>
                  if !MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
                      isUnsizedTy pointee || !isOwnedDataTyV2 pointee then
                    .fault .unsupported
                  else
                    match layoutOfTyV2 pointee,
                        evalArgOperandsV2 callerBody.locals frame.locals mem args with
                    | none, _ => .fault .unsupported
                    | _, .error fk => .fault fk
                    | some lay, .ok (outerArgs, locals1, mem1) =>
                      match MirSemantics.getElem? locals1 dst.localId with
                      | none => .fault .unsupported
                      | some .dead => .fault .undefined
                      | some _ =>
                        let outerTys := argTypes outerArgs
                        let outerVals := argValues outerArgs
                        if !refsValidInMemList mem1 outerTys outerVals ||
                            !spansPairwiseDisjoint
                              (refAccessSpansList outerTys outerVals) then
                          .fault .undefined
                        else
                          match outerArgs with
                          | [(.ref .shared (.box pt), .ptr selfPtr)] =>
                            if !MirTy.beq pt pointee then
                              .fault .unsupported
                            else
                              match readBoxFromRef mem1 false pointee selfPtr with
                              | .error fk => .fault fk
                              | .ok b =>
                                match b.len with
                                | some _ => .fault .unsupported
                                | none =>
                                  let (mem2, newPtr) :=
                                    if Nat.beq lay.size 0 then
                                      (mem1, danglingAligned lay.alignLog2)
                                    else
                                      allocHeapBuffer mem1 lay.size lay.alignLog2
                                  match writePlaceV2 callerBody.locals locals1 mem2 dst
                                      (.box pointee) (.boxPtr newPtr none) with
                                  | .error fk => .fault fk
                                  | .ok (locals2, mem3) =>
                                    enterCalleeV2 frame callers callerMem callee
                                      calleeBody
                                      [(.ref .shared pointee, .ptr b.ptr)]
                                      locals2 mem3 dst (some t)
                          | _ => .fault .unsupported
                | .partialOrd _ _ =>
                  if !isOptionOrderingTyV2 retTy || !MirTy.beq dstTy .bool ||
                      !Nat.beq args.length 2 then
                    .fault .unsupported
                  else
                    match evalArgOperandsV2 callerBody.locals frame.locals mem args with
                    | .error fk => .fault fk
                    | .ok (typedArgs, locals1, mem1) =>
                      match MirSemantics.getElem? locals1 dst.localId with
                      | none => .fault .unsupported
                      | some .dead => .fault .undefined
                      | some _ =>
                        match typedArgs with
                        | [(.ref .shared ty1, _), (.ref .shared ty2, _)] =>
                          if !MirTy.beq ty1 ty2 then
                            .fault .unsupported
                          else
                            enterCalleeV2 frame callers callerMem callee
                              calleeBody typedArgs locals1 mem1 dst (some t)
                        | _ => .fault .unsupported
          | _, _ => .fault .unsupported) := by
      cases (!moveDefinitelyDisjoint args dst) with
      | true => rfl
      | false =>
        dsimp
        cases (callInPlaceArgsV2 frame.locals args) with
        | true => rfl
        | false =>
          dsimp
          cases (localIsIndirectV2 frame.locals dst.localId) with
          | true => rfl
          | false =>
            dsimp
            cases MirSemantics.getElem? callerBody.locals dst.localId with
            | none => rfl
            | some dstTy =>
              cases hcmp : Nat.beq callee bIdx with
              | false =>
                have hne : callee ≠ bIdx := (nat_beq_false_iff _ _).mp hcmp
                rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]
              | true =>
                have heq : callee = bIdx := Nat.eq_of_beq_eq_true hcmp
                subst heq
                have hlt : callee < p.bodies.length := getElem?_lt_of_some hb
                rw [getElem?_replaceAt_eq p.bodies callee _ hlt, hb]
                exact hstep_callee t dstTy (normalizeTupleMarkersBody body k) body
                  (bodyCallAdmittedV2_normalize body k) rfl
                  (fun ta l1 m1 => enterCalleeV2_normalize frame callers callerMem
                    callee body k ta l1 m1 dst (some t))
    cases unwind with
    | cleanup _ => rfl
    | continue_ => exact hdispatched
    | unreachable => exact hdispatched
    | terminate => exact hdispatched

private theorem evalReturnToCallerV2_normalize_prog (p : Program) (bIdx : DefId)
    (body : Body) (k : LocalId)
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (curBody : Body) (bb : BasicBlock) (frame caller : FrameState)
    (rest : List FrameState) (mem : MemoryState) (callerMem : CallerMemory) :
    evalReturnToCallerV2 (normalizeTupleMarkersProg p bIdx k) curBody bb frame
        caller rest mem callerMem =
      evalReturnToCallerV2 p curBody bb frame caller rest mem callerMem := by
  have hcont : ∀ (retVal : Val) (mem1 : MemoryState) (dst : Place) (t : BasicBlockId),
      (match activeFrameBody (normalizeTupleMarkersProg p bIdx k) caller with
        | none => StepResult.fault FaultKind.unsupported
        | some callerBody =>
          match MirSemantics.getElem? callerBody.basicBlocks caller.blockIdx with
          | none => StepResult.fault FaultKind.unsupported
          | some callerBb =>
            match callerBb.terminator with
            | .callVia (.boxClone pt) _ _ _ _ _ =>
              storeBoxCloneResultV2 callerBb caller rest mem1 callerMem
                dst t pt retVal
            | _ =>
              let resRes : Except FaultKind Val :=
                match callerBb.terminator, retVal with
                | .call _ _ _ _ _, _ => .ok retVal
                | .callNe _ _ _ _ _, .bool b => .ok (.bool !b)
                | .callVia (.refPartialEq negate) _ _ _ _ _, .bool b =>
                  .ok (.bool (if negate then !b else b))
                | .callVia (.partialOrd greater orEqual) _ _ _ _ _, v =>
                  partialOrdResultV2 greater orEqual v
                | _, _ => .error .unsupported
              match resRes, MirSemantics.getElem? callerBody.locals dst.localId with
              | .error fk, _ => .fault fk
              | .ok _, none => .fault .unsupported
              | .ok resVal, some dstTy =>
                if !Nat.beq caller.stmtIdx callerBb.statements.length ||
                    !dst.projection.isEmpty then
                  .fault .unsupported
                else
                  match writePlaceV2 callerBody.locals caller.locals mem1
                      dst dstTy resVal with
                  | .error fk => .fault fk
                  | .ok (locals2, mem2) =>
                    .step {
                      frames := {
                        caller with
                        blockIdx := t
                        stmtIdx := 0
                        locals := locals2
                      } :: rest
                      callerMem
                      mem := mem2
                    }) =
      (match activeFrameBody p caller with
        | none => StepResult.fault FaultKind.unsupported
        | some callerBody =>
          match MirSemantics.getElem? callerBody.basicBlocks caller.blockIdx with
          | none => StepResult.fault FaultKind.unsupported
          | some callerBb =>
            match callerBb.terminator with
            | .callVia (.boxClone pt) _ _ _ _ _ =>
              storeBoxCloneResultV2 callerBb caller rest mem1 callerMem
                dst t pt retVal
            | _ =>
              let resRes : Except FaultKind Val :=
                match callerBb.terminator, retVal with
                | .call _ _ _ _ _, _ => .ok retVal
                | .callNe _ _ _ _ _, .bool b => .ok (.bool !b)
                | .callVia (.refPartialEq negate) _ _ _ _ _, .bool b =>
                  .ok (.bool (if negate then !b else b))
                | .callVia (.partialOrd greater orEqual) _ _ _ _ _, v =>
                  partialOrdResultV2 greater orEqual v
                | _, _ => .error .unsupported
              match resRes, MirSemantics.getElem? callerBody.locals dst.localId with
              | .error fk, _ => .fault fk
              | .ok _, none => .fault .unsupported
              | .ok resVal, some dstTy =>
                if !Nat.beq caller.stmtIdx callerBb.statements.length ||
                    !dst.projection.isEmpty then
                  .fault .unsupported
                else
                  match writePlaceV2 callerBody.locals caller.locals mem1
                      dst dstTy resVal with
                  | .error fk => .fault fk
                  | .ok (locals2, mem2) =>
                    .step {
                      frames := {
                        caller with
                        blockIdx := t
                        stmtIdx := 0
                        locals := locals2
                      } :: rest
                      callerMem
                      mem := mem2
                    }) := by
    intro retVal mem1 dst t
    cases hsr : caller.sysrootOp? with
    | some _ =>
      have hact := (activeFrameBody_normalize_eq p bIdx body k caller hb).2
        (Or.inl (by rw [hsr]; intro h; cases h))
      rw [hact]
    | none =>
      cases hcmp : Nat.beq caller.defId bIdx with
      | true =>
        have heq : caller.defId = bIdx := Nat.eq_of_beq_eq_true hcmp
        let ⟨hact1, hact2⟩ :=
          (activeFrameBody_normalize_eq p bIdx body k caller hb).1 hsr heq
        rw [hact1, hact2]
        dsimp [normalizeTupleMarkersBody]
        rw [getElem?_map_normalizeBlocks]
        cases MirSemantics.getElem? body.basicBlocks caller.blockIdx with
        | none => rfl
        | some callerBb =>
          dsimp [Option.map]
          cases callerBb.terminator with
          | callVia via _ _ _ _ _ =>
            cases via with
            | boxClone pt =>
              dsimp [storeBoxCloneResultV2]
              rw [normalizeTupleMarkersStmts_length]
            | refPartialEq _ =>
              dsimp
              rw [normalizeTupleMarkersStmts_length]
            | partialOrd _ _ =>
              dsimp
              rw [normalizeTupleMarkersStmts_length]
          | call _ _ _ _ _ =>
            dsimp
            rw [normalizeTupleMarkersStmts_length]
          | callNe _ _ _ _ _ =>
            dsimp
            rw [normalizeTupleMarkersStmts_length]
          | _ => rfl
      | false =>
        have hne : caller.defId ≠ bIdx := (nat_beq_false_iff _ _).mp hcmp
        have hact := (activeFrameBody_normalize_eq p bIdx body k caller hb).2
          (Or.inr hne)
        rw [hact]
  dsimp [evalReturnToCallerV2]
  cases bb.cleanup with
  | true => rfl
  | false =>
    dsimp
    cases MirSemantics.getElem? curBody.locals 0 with
    | none => rfl
    | some retTy =>
      dsimp
      have hfinish : ∀ (retVal : Val),
          (match deallocateFrameLocalsV2 mem frame.locals with
            | .error fk => StepResult.fault fk
            | .ok mem1 =>
              if !refsValidInMem mem1 retTy retVal ||
                  !spansPairwiseDisjoint (valueAccessSpans mem1 retTy retVal) then
                .fault .undefined
              else
                match frame.retDst?, frame.retTarget? with
                | some dst, some t =>
                  match activeFrameBody (normalizeTupleMarkersProg p bIdx k) caller with
                  | none => .fault .unsupported
                  | some callerBody =>
                    match MirSemantics.getElem? callerBody.basicBlocks caller.blockIdx with
                    | none => .fault .unsupported
                    | some callerBb =>
                      match callerBb.terminator with
                      | .callVia (.boxClone pt) _ _ _ _ _ =>
                        storeBoxCloneResultV2 callerBb caller rest mem1 callerMem
                          dst t pt retVal
                      | _ =>
                        let resRes : Except FaultKind Val :=
                          match callerBb.terminator, retVal with
                          | .call _ _ _ _ _, _ => .ok retVal
                          | .callNe _ _ _ _ _, .bool b => .ok (.bool !b)
                          | .callVia (.refPartialEq negate) _ _ _ _ _, .bool b =>
                            .ok (.bool (if negate then !b else b))
                          | .callVia (.partialOrd greater orEqual) _ _ _ _ _, v =>
                            partialOrdResultV2 greater orEqual v
                          | _, _ => .error .unsupported
                        match resRes, MirSemantics.getElem? callerBody.locals dst.localId with
                        | .error fk, _ => .fault fk
                        | .ok _, none => .fault .unsupported
                        | .ok resVal, some dstTy =>
                          if !Nat.beq caller.stmtIdx callerBb.statements.length ||
                              !dst.projection.isEmpty then
                            .fault .unsupported
                          else
                            match writePlaceV2 callerBody.locals caller.locals mem1
                                dst dstTy resVal with
                            | .error fk => .fault fk
                            | .ok (locals2, mem2) =>
                              .step {
                                frames := {
                                  caller with
                                  blockIdx := t
                                  stmtIdx := 0
                                  locals := locals2
                                } :: rest
                                callerMem
                                mem := mem2
                              }
                | _, _ => .fault .unsupported) =
          (match deallocateFrameLocalsV2 mem frame.locals with
            | .error fk => StepResult.fault fk
            | .ok mem1 =>
              if !refsValidInMem mem1 retTy retVal ||
                  !spansPairwiseDisjoint (valueAccessSpans mem1 retTy retVal) then
                .fault .undefined
              else
                match frame.retDst?, frame.retTarget? with
                | some dst, some t =>
                  match activeFrameBody p caller with
                  | none => .fault .unsupported
                  | some callerBody =>
                    match MirSemantics.getElem? callerBody.basicBlocks caller.blockIdx with
                    | none => .fault .unsupported
                    | some callerBb =>
                      match callerBb.terminator with
                      | .callVia (.boxClone pt) _ _ _ _ _ =>
                        storeBoxCloneResultV2 callerBb caller rest mem1 callerMem
                          dst t pt retVal
                      | _ =>
                        let resRes : Except FaultKind Val :=
                          match callerBb.terminator, retVal with
                          | .call _ _ _ _ _, _ => .ok retVal
                          | .callNe _ _ _ _ _, .bool b => .ok (.bool !b)
                          | .callVia (.refPartialEq negate) _ _ _ _ _, .bool b =>
                            .ok (.bool (if negate then !b else b))
                          | .callVia (.partialOrd greater orEqual) _ _ _ _ _, v =>
                            partialOrdResultV2 greater orEqual v
                          | _, _ => .error .unsupported
                        match resRes, MirSemantics.getElem? callerBody.locals dst.localId with
                        | .error fk, _ => .fault fk
                        | .ok _, none => .fault .unsupported
                        | .ok resVal, some dstTy =>
                          if !Nat.beq caller.stmtIdx callerBb.statements.length ||
                              !dst.projection.isEmpty then
                            .fault .unsupported
                          else
                            match writePlaceV2 callerBody.locals caller.locals mem1
                                dst dstTy resVal with
                            | .error fk => .fault fk
                            | .ok (locals2, mem2) =>
                              .step {
                                frames := {
                                  caller with
                                  blockIdx := t
                                  stmtIdx := 0
                                  locals := locals2
                                } :: rest
                                callerMem
                                mem := mem2
                              }
                | _, _ => .fault .unsupported) := by
        intro retVal
        cases deallocateFrameLocalsV2 mem frame.locals with
        | error _ => rfl
        | ok mem1 =>
          dsimp
          cases (!refsValidInMem mem1 retTy retVal ||
              !spansPairwiseDisjoint (valueAccessSpans mem1 retTy retVal)) with
          | true => rfl
          | false =>
            dsimp
            cases frame.retDst? with
            | none => rfl
            | some dst =>
              cases frame.retTarget? with
              | none => rfl
              | some t => exact hcont retVal mem1 dst t
      cases MirSemantics.getElem? frame.locals 0 with
      | none => rfl
      | some slot =>
        cases slot with
        | dead => rfl
        | partialTuple _ => rfl
        | immediate ov =>
          cases ov with
          | none => rfl
          | some retVal => exact hfinish retVal
        | indirect mplace =>
          dsimp
          cases loadIndirectV2 mem retTy mplace with
          | error _ => rfl
          | ok ov =>
            cases ov with
            | none => rfl
            | some retVal => exact hfinish retVal

private theorem evalStepV2_normalize (p : Program) (bIdx : DefId) (body : Body)
    (k : LocalId) (s : State)
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hty : MirSemantics.getElem? body.locals k = some .unit) :
    evalStepV2 (normalizeTupleMarkersProg p bIdx k) s = evalStepV2 p s := by
  dsimp [evalStepV2]
  cases s.frames with
  | nil => rfl
  | cons frame callers =>
    dsimp
    have hp_meta :
        (normalizeTupleMarkersProg p bIdx k).panicStrategy = p.panicStrategy ∧
        (normalizeTupleMarkersProg p bIdx k).hasLocalPanicHandler = p.hasLocalPanicHandler ∧
        (normalizeTupleMarkersProg p bIdx k).overflowChecks = p.overflowChecks := by
      dsimp [normalizeTupleMarkersProg]; rw [hb]; exact ⟨rfl, rfl, rfl⟩
    cases hsr : frame.sysrootOp? with
    | some _ =>
      have hact := (activeFrameBody_normalize_eq p bIdx body k frame hb).2
        (Or.inl (by rw [hsr]; intro h; cases h))
      rw [hact]
      cases activeFrameBody p frame with
      | none => rfl
      | some curBody =>
        dsimp
        cases MirSemantics.getElem? curBody.basicBlocks frame.blockIdx with
        | none => rfl
        | some bb =>
          dsimp
          cases MirSemantics.getElem? bb.statements frame.stmtIdx with
          | some stmt => rfl
          | none =>
            dsimp
            cases Nat.beq frame.stmtIdx bb.statements.length with
            | false => rfl
            | true =>
              dsimp
              cases bb.terminator with
              | call callee args dst target unwind =>
                exact evalCallV2_normalize_prog p bIdx body k hb curBody frame
                  callers s.mem s.callerMem callee args dst target unwind
              | callNe eqCallee args dst target unwind =>
                exact evalCallV2_normalize_prog p bIdx body k hb curBody frame
                  callers s.mem s.callerMem eqCallee args dst target unwind
              | callVia via callee args dst target unwind =>
                exact evalCallViaV2_normalize_prog p bIdx body k hb curBody frame
                  callers s.mem s.callerMem via callee args dst target unwind
              | return_ =>
                cases callers with
                | nil => rw [hp_meta.1, hp_meta.2.1, hp_meta.2.2]
                | cons caller rest =>
                  exact evalReturnToCallerV2_normalize_prog p bIdx body k hb
                    curBody bb frame caller rest s.mem s.callerMem
              | _ => rw [hp_meta.1, hp_meta.2.1, hp_meta.2.2]
    | none =>
      cases hcmp : Nat.beq frame.defId bIdx with
      | true =>
        have heq : frame.defId = bIdx := Nat.eq_of_beq_eq_true hcmp
        let ⟨hact1, hact2⟩ :=
          (activeFrameBody_normalize_eq p bIdx body k frame hb).1 hsr heq
        rw [hact1, hact2]
        have hget_bb :
            MirSemantics.getElem? (normalizeTupleMarkersBody body k).basicBlocks frame.blockIdx =
              (MirSemantics.getElem? body.basicBlocks frame.blockIdx).map (fun bb =>
                { bb with statements := normalizeTupleMarkersStmts k bb.statements }) := by
          dsimp [normalizeTupleMarkersBody]
          exact getElem?_map_normalizeBlocks k body.basicBlocks frame.blockIdx
        dsimp
        rw [hget_bb]
        cases MirSemantics.getElem? body.basicBlocks frame.blockIdx with
        | none => rfl
        | some bb =>
          cases bb with
          | mk bbStmts bbTerm bbClean =>
            dsimp [Option.map]
            have hst := normalizeTupleMarkersStmts_getElem? k bbStmts frame.stmtIdx
            cases hst with
            | inl hsame =>
              rw [hsame]
              cases MirSemantics.getElem? bbStmts frame.stmtIdx with
              | some stmt => rfl
              | none =>
                dsimp
                rw [normalizeTupleMarkersStmts_length]
                cases Nat.beq frame.stmtIdx bbStmts.length with
                | false => rfl
                | true =>
                  dsimp
                  have heq_call : ∀ callee args dst target unwind,
                      evalCallV2 (normalizeTupleMarkersProg p bIdx k)
                        (normalizeTupleMarkersBody body k)
                        frame callers s.mem s.callerMem callee args dst target unwind =
                      evalCallV2 (normalizeTupleMarkersProg p bIdx k) body
                        frame callers s.mem s.callerMem callee args dst target unwind :=
                    fun _ _ _ _ _ => rfl
                  have heq_via : ∀ via callee args dst target unwind,
                      evalCallViaV2 (normalizeTupleMarkersProg p bIdx k)
                        (normalizeTupleMarkersBody body k)
                        frame callers s.mem s.callerMem via callee args dst target unwind =
                      evalCallViaV2 (normalizeTupleMarkersProg p bIdx k) body
                        frame callers s.mem s.callerMem via callee args dst target unwind :=
                    fun _ _ _ _ _ _ => rfl
                  have heq_ret : ∀ (bb1 bb2 : BasicBlock) caller rest,
                      bb1.cleanup = bb2.cleanup →
                      evalReturnToCallerV2 (normalizeTupleMarkersProg p bIdx k)
                        (normalizeTupleMarkersBody body k) bb1
                        frame caller rest s.mem s.callerMem =
                      evalReturnToCallerV2 (normalizeTupleMarkersProg p bIdx k) body bb2
                        frame caller rest s.mem s.callerMem := by
                    intro bb1 bb2 caller rest hcl
                    cases bb1 with
                    | mk s1 t1 c1 =>
                      cases bb2 with
                      | mk s2 t2 c2 =>
                        dsimp at hcl
                        subst hcl
                        rfl
                  have heq_term : ∀ (bb1 bb2 : BasicBlock),
                      bb1.terminator = bb2.terminator →
                      bb1.cleanup = bb2.cleanup →
                      evalTerminatorV2 (normalizeTupleMarkersBody body k) bb1
                        frame s.mem s.callerMem
                        (normalizeTupleMarkersProg p bIdx k).panicStrategy
                        (normalizeTupleMarkersProg p bIdx k).hasLocalPanicHandler
                        (normalizeTupleMarkersProg p bIdx k).overflowChecks =
                      evalTerminatorV2 body bb2 frame s.mem s.callerMem
                        p.panicStrategy p.hasLocalPanicHandler p.overflowChecks := by
                    intro bb1 bb2 ht hc
                    cases bb1 with
                    | mk s1 t1 c1 =>
                      cases bb2 with
                      | mk s2 t2 c2 =>
                        dsimp at ht hc
                        subst ht
                        subst hc
                        rw [hp_meta.1, hp_meta.2.1, hp_meta.2.2]
                        cases t1 with
                        | coreCall op _ _ tgt _ =>
                          cases tgt with
                          | some _ => dsimp [evalTerminatorV2, normalizeTupleMarkersBody]
                          | none =>
                            cases op <;> dsimp [evalTerminatorV2, normalizeTupleMarkersBody]
                        | sysrootCall op args dst tgt unw =>
                          cases tgt with
                          | none => dsimp [evalTerminatorV2, normalizeTupleMarkersBody]
                          | some t =>
                            have hml :
                                (body.basicBlocks.map (fun bb =>
                                  { bb with statements := normalizeTupleMarkersStmts k bb.statements })).length =
                                body.basicBlocks.length := by
                              induction body.basicBlocks with
                              | nil => rfl
                              | cons _ _ ih => dsimp [List.map, List.length]; rw [ih]
                            have hcta :
                                callTargetAdmitted (normalizeTupleMarkersBody body k)
                                    ⟨s1, .sysrootCall op args dst (some t) unw, c1⟩
                                    (sysrootNumBody op) args dst (some t) unw =
                                  callTargetAdmitted body
                                    ⟨s2, .sysrootCall op args dst (some t) unw, c1⟩
                                    (sysrootNumBody op) args dst (some t) unw := by
                              dsimp [callTargetAdmitted, normalizeTupleMarkersBody]
                              rw [hml]
                            dsimp [evalTerminatorV2]
                            rw [hcta]
                            rfl
                        | _ => dsimp [evalTerminatorV2, normalizeTupleMarkersBody]
                  cases bbTerm with
                  | call callee args dst target unwind =>
                    dsimp
                    rw [heq_call]
                    exact evalCallV2_normalize_prog p bIdx body k hb body
                      frame callers s.mem s.callerMem callee args dst target unwind
                  | callNe eqCallee args dst target unwind =>
                    dsimp
                    rw [heq_call]
                    exact evalCallV2_normalize_prog p bIdx body k hb body
                      frame callers s.mem s.callerMem eqCallee args dst target unwind
                  | callVia via callee args dst target unwind =>
                    dsimp
                    rw [heq_via]
                    exact evalCallViaV2_normalize_prog p bIdx body k hb body
                      frame callers s.mem s.callerMem via callee args dst target unwind
                  | return_ =>
                    cases callers with
                    | nil =>
                      dsimp
                      exact heq_term ⟨normalizeTupleMarkersStmts k bbStmts, .return_, bbClean⟩
                        ⟨bbStmts, .return_, bbClean⟩ rfl rfl
                    | cons caller rest =>
                      dsimp
                      rw [heq_ret ⟨normalizeTupleMarkersStmts k bbStmts, .return_, bbClean⟩
                        ⟨bbStmts, .return_, bbClean⟩ caller rest rfl]
                      exact evalReturnToCallerV2_normalize_prog p bIdx body k hb
                        body ⟨bbStmts, .return_, bbClean⟩ frame caller rest s.mem s.callerMem
                  | _ =>
                    dsimp
                    rw [heq_term ⟨normalizeTupleMarkersStmts k bbStmts, _, bbClean⟩
                      ⟨bbStmts, _, bbClean⟩ rfl rfl]
            | inr pair =>
              rw [pair.1, pair.2]
              dsimp
              have hstmt_norm :
                  evalStatementV2 (normalizeTupleMarkersBody body k) frame s.mem s.callerMem
                      (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))) =
                    evalStatementV2 body frame s.mem s.callerMem
                      (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))) := rfl
              rw [hstmt_norm, ← evalStatementV2_unit_tuple_eq_const body frame s.mem s.callerMem k hty]
      | false =>
        have hne : frame.defId ≠ bIdx := (nat_beq_false_iff _ _).mp hcmp
        have hact := (activeFrameBody_normalize_eq p bIdx body k frame hb).2
          (Or.inr hne)
        rw [hact]
        cases activeFrameBody p frame with
        | none => rfl
        | some curBody =>
          dsimp
          cases MirSemantics.getElem? curBody.basicBlocks frame.blockIdx with
          | none => rfl
          | some bb =>
            dsimp
            cases MirSemantics.getElem? bb.statements frame.stmtIdx with
            | some stmt => rfl
            | none =>
              dsimp
              cases Nat.beq frame.stmtIdx bb.statements.length with
              | false => rfl
              | true =>
                dsimp
                cases bb.terminator with
                | call callee args dst target unwind =>
                  exact evalCallV2_normalize_prog p bIdx body k hb curBody frame
                    callers s.mem s.callerMem callee args dst target unwind
                | callNe eqCallee args dst target unwind =>
                  exact evalCallV2_normalize_prog p bIdx body k hb curBody frame
                    callers s.mem s.callerMem eqCallee args dst target unwind
                | callVia via callee args dst target unwind =>
                  exact evalCallViaV2_normalize_prog p bIdx body k hb curBody frame
                    callers s.mem s.callerMem via callee args dst target unwind
                | return_ =>
                  cases callers with
                  | nil => rw [hp_meta.1, hp_meta.2.1, hp_meta.2.2]
                  | cons caller rest =>
                    exact evalReturnToCallerV2_normalize_prog p bIdx body k hb
                      curBody bb frame caller rest s.mem s.callerMem
                | _ => rw [hp_meta.1, hp_meta.2.1, hp_meta.2.2]

theorem normalizeTupleMarkersProg_equiv_v2
    (p : Program) (bIdx : DefId) (body : Body) (k : LocalId) (q : Query)
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hty : MirSemantics.getElem? body.locals k = some .unit) :
    let pNorm := normalizeTupleMarkersProg p bIdx k
    (WellFormedV2 p q ↔ WellFormedV2 pNorm q) ∧
    (∀ out : TerminalOut, BehaviorV2 p q out ↔ BehaviorV2 pNorm q out) ∧
    (DivergesV2 p q ↔ DivergesV2 pNorm q) ∧
    (∀ fk : FaultKind,
      ReachesResultV2 p q (.fault fk) ↔
        ReachesResultV2 pNorm q (.fault fk)) ∧
    bodyHasNoTupleMarkerTriple (normalizeTupleMarkersBody body k) k = true ∧
    isIsolatedUnitMarkerLocal (normalizeTupleMarkersBody body k) k =
      isIsolatedUnitMarkerLocal body k ∧
    compactBodyUnitLocal (normalizeTupleMarkersBody body k) k =
      compactBodyUnitLocal body k := by
  have hstep : ∀ s res,
      StepV2 (normalizeTupleMarkersProg p bIdx k) s res ↔ StepV2 p s res := by
    intro s res
    dsimp [StepV2, ValidChoice, evalStepV2Choice]
    rw [evalStepV2_normalize p bIdx body k s hb hty]
  have hreach : ∀ s1 s2,
      ReachesV2 (normalizeTupleMarkersProg p bIdx k) s1 s2 ↔
        ReachesV2 p s1 s2 := by
    intro s1 s2
    constructor
    · intro h
      induction h with
      | refl => exact ReachesV2.refl _
      | tail _ hst ih => exact ReachesV2.tail ih ((hstep _ _).mp hst)
    · intro h
      induction h with
      | refl => exact ReachesV2.refl _
      | tail _ hst ih => exact ReachesV2.tail ih ((hstep _ _).mpr hst)
  have hres : ∀ res,
      ReachesResultV2 p q res ↔
        ReachesResultV2 (normalizeTupleMarkersProg p bIdx k) q res := by
    intro res
    dsimp [ReachesResultV2]
    rw [initStateV2_normalize p bIdx body k q hb]
    cases initStateV2 p q with
    | error _ => exact Iff.rfl
    | ok s0 =>
      constructor
      · intro ⟨s, hr, hst⟩
        exact ⟨s, (hreach s0 s).mpr hr, (hstep s res).mpr hst⟩
      · intro ⟨s, hr, hst⟩
        exact ⟨s, (hreach s0 s).mp hr, (hstep s res).mp hst⟩
  have hwf : WellFormedV2 p q ↔
      WellFormedV2 (normalizeTupleMarkersProg p bIdx k) q := by
    dsimp [WellFormedV2]
    rw [initStateV2_normalize p bIdx body k q hb]
    constructor
    · intro ⟨⟨s0, hi, hvc⟩, hnf⟩
      refine ⟨⟨s0, hi, fun s hr => hvc s ((hreach s0 s).mp hr)⟩,
        fun fk h => hnf fk ((hres (.fault fk)).mpr h)⟩
    · intro ⟨⟨s0, hi, hvc⟩, hnf⟩
      refine ⟨⟨s0, hi, fun s hr => hvc s ((hreach s0 s).mpr hr)⟩,
        fun fk h => hnf fk ((hres (.fault fk)).mp h)⟩
  have hdiv : DivergesV2 p q ↔
      DivergesV2 (normalizeTupleMarkersProg p bIdx k) q := by
    dsimp [DivergesV2]
    rw [initStateV2_normalize p bIdx body k q hb]
    constructor
    · intro ⟨s0, hi, tr, h0, htr⟩
      exact ⟨s0, hi, tr, h0, fun n => (hstep (tr n) (.step (tr (n + 1)))).mpr (htr n)⟩
    · intro ⟨s0, hi, tr, h0, htr⟩
      exact ⟨s0, hi, tr, h0, fun n => (hstep (tr n) (.step (tr (n + 1)))).mp (htr n)⟩
  exact ⟨hwf,
    fun out => hres (.done out),
    hdiv,
    fun fk => hres (.fault fk),
    bodyHasNoTupleMarkerTriple_normalize body k,
    isIsolatedUnitMarkerLocal_normalize body k,
    compactBodyUnitLocal_normalize body k⟩

/-! ## Section 7: Iterated Compaction, Canaries, and `hint_marker_compaction_claim_holds` -/

theorem single_local_compaction_equiv
    (p : Program) (bIdx : DefId) (body : Body) (k : LocalId) (q : Query)
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    let p' := compactProgUnitLocal p bIdx k
    (WellFormed p q ↔ WellFormed p' q) ∧
    (∀ out : TerminalOut, Behavior p q out ↔ Behavior p' q out) ∧
    (Diverges p q ↔ Diverges p' q) ∧
    (∀ fk : FaultKind,
      ReachesResult p q (.fault fk) ↔ ReachesResult p' q (.fault fk)) :=
  ⟨wellFormed_iff hb hiso hnt,
   behavior_iff hb hiso hnt,
   diverges_iff hb hiso hnt,
   fault_iff hb hiso hnt⟩

theorem iterated_locals_compaction_equiv
    (p : Program) (bIdx : DefId) (ks : List LocalId) (q : Query)
    (hall : allIsolatedUnitMarkerLocals p bIdx ks) :
    let p' := compactProgUnitLocals p bIdx ks
    (WellFormed p q ↔ WellFormed p' q) ∧
    (∀ out : TerminalOut, Behavior p q out ↔ Behavior p' q out) ∧
    (Diverges p q ↔ Diverges p' q) ∧
    (∀ fk : FaultKind,
      ReachesResult p q (.fault fk) ↔ ReachesResult p' q (.fault fk)) := by
  induction ks generalizing p with
  | nil =>
    exact ⟨Iff.rfl, fun _ => Iff.rfl, Iff.rfl, fun _ => Iff.rfl⟩
  | cons k rest ih =>
    let ⟨⟨body, hb, hiso, hnt⟩, hrest⟩ := hall
    have h1 := single_local_compaction_equiv p bIdx body k q hb hiso hnt
    have h2 := ih (compactProgUnitLocal p bIdx k) hrest
    exact ⟨Iff.trans h1.1 h2.1,
      fun out => Iff.trans (h1.2.1 out) (h2.2.1 out),
      Iff.trans h1.2.2.1 h2.2.2.1,
      fun fk => Iff.trans (h1.2.2.2 fk) (h2.2.2.2 fk)⟩

theorem hintMarkerCanary_holds :
    normalizeTupleMarkersBody hintMarkerCanaryBody 2 =
      hintMarkerUnitConstCanaryBody ∧
    isIsolatedUnitMarkerLocal hintMarkerCanaryBody 2 = true ∧
    compactBodyUnitLocal hintMarkerCanaryBody 2 =
      hintMarkerCanaryBaselineBody ∧
    isIsolatedUnitMarkerLocal hintMarkerUnitConstCanaryBody 2 = true ∧
    bodyHasNoTupleMarkerTriple hintMarkerUnitConstCanaryBody 2 = true ∧
    compactBodyUnitLocal hintMarkerUnitConstCanaryBody 2 =
      hintMarkerCanaryBaselineBody :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.MirCorrespondence.HintCompaction
