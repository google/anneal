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
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Init.Data.String.Bootstrap
public import Init.Data.ByteArray.Bootstrap

public section

/-!
# Four-Axis Assurance Algebra and Non-Laundering Laws (`Anneal.Interop.AssuranceAlgebra`)

Zero-TCB Pass-1 theory library formalizing the four assurance axes (`Coverage`,
`ComponentId` trust set, `SpecLink` with `RefinesScope`, and `TargetKind`),
`clausesUnchecked`, a two-axis non-vacuity gate (`NonVacuity`), and canonical
order-independent n-ary composition (`combineAll`) for external verification
tools:

1. **Coverage (`Coverage`) and canonical `BoundMap`:**
   `sampled kind bounds < exhaustiveWithin bounds < universal`, where
   `BoundMap := List (String × Nat)` requires strictly sorted unique UTF-8 keys
   with every bound value `≤ u64Max` (and non-empty bounds on
   `exhaustiveWithin`), merged by commutative, associative key-wise `Nat.min`.
   `SampledKind` is carried directly inside `Coverage.sampled` alongside
   `bounds` for 1:1 alignment with the Rust evidence algebra.
2. **Trusted components (`ComponentId := Nat`):** `leanKernelId := 0` denotes
   the Lean proof kernel; non-zero identifiers denote external solvers, model
   checkers, runtimes, or exporters. Combination takes the canonical sorted
   deduplicated union of effective trusted components.
3. **Target (`TargetKind`), `SpecLink`, and `RefinesScope`:** `modelOnly` vs.
   `implementation`. A `.refines implDigest protoDigest scope` link carries an
   explicit property scope (`.properties props` or `.allSafetyInvariants d`,
   the latter restricted to kernel-only trust) and remains undischarged
   (`isDischarged = false`) until bridged in `combineAll`.
4. **Canonical n-ary composition (`combineAll`):** Partitions inputs into
   `{modelParts, refinesParts, sameSpecParts}` and enforces
   `Coverage.bridgeCompatible` across every `(modelPart, implPart)` pair
   (covering both `refinesParts` and `sameSpecParts`). `combinePair` is defined
   directly as `combineAll targetProp [a, b] reqDisc`.
5. **Mandatory laws (baseline axioms only, zero `sorry`, zero `._unsafe_rec`):**
   - `combineAll_perm`: permutation invariance across arbitrary input orders;
   - `combinePair_eq_combineAll_two` and `combinePair_comm`;
   - `combineAll_bounded_model_preserves_nonSampled`: any accepted
     `implementation` composite containing a bounded `modelOnly` part stays
     non-sampled and never projects to `runtimeChecked` or `checkedFuzz`;
   - `combineAll_isKernelChecked_iff`: exact characterization of
     `isKernelChecked` on the composite output;
   - `projectExternalTier_never_proven`: no external record ever maps to
     `provenConditional` or `provenClosed`.
-/

namespace Anneal.Interop

/-- Numeric identifier for a trusted checker or exporter component. `0` is
reserved for the Lean kernel; non-zero IDs identify external components. -/
abbrev ComponentId := Nat

/-- Canonical identifier of the Lean proof kernel. -/
@[expose] def leanKernelId : ComponentId := 0

/-- Property identifier matching Rust statement labels. -/
abbrev PropId := String

/-- Maximum unsigned 64-bit integer bound (`2^64 - 1`), aligning Lean `Nat`
bounds with Rust `BTreeMap<String, u64>`. -/
@[expose] def u64Max : Nat := 18446744073709551615

/-- Canonical finite-bound map: strictly sorted unique `String` keys paired
with `Nat` values `≤ u64Max`. -/
abbrev BoundMap := List (String × Nat)

/-! ## Strict Total Orders and Canonical Sorted Lists -/

/-- Self-contained three-way comparison result. -/
inductive CmpOrd where
  | lt
  | eq
  | gt

@[expose] def CmpOrd.isLt : CmpOrd → Bool
  | .lt => true
  | _ => false

/-- Pure three-way strict total order without `Classical.choice`. -/
structure StrictOrder (α : Type) where
  cmp : α → α → CmpOrd
  eq_iff : ∀ a b, cmp a b = .eq ↔ a = b
  lt_gt : ∀ a b, cmp a b = .lt ↔ cmp b a = .gt
  lt_trans : ∀ a b c, cmp a b = .lt → cmp b c = .lt → cmp a c = .lt

theorem StrictOrder.cmp_refl {α : Type} (O : StrictOrder α) (a : α) :
    O.cmp a a = .eq :=
  (O.eq_iff a a).2 rfl

theorem StrictOrder.gt_lt {α : Type} (O : StrictOrder α) (a b : α) :
    O.cmp a b = .gt ↔ O.cmp b a = .lt :=
  (O.lt_gt b a).symm

theorem StrictOrder.gt_trans {α : Type} (O : StrictOrder α) {a b c : α}
    (h1 : O.cmp a b = .gt) (h2 : O.cmp b c = .gt) : O.cmp a c = .gt :=
  (O.lt_gt c a).1 (O.lt_trans c b a ((O.gt_lt b c).1 h2) ((O.gt_lt a b).1 h1))

/-- Three-way `Nat` comparator via `Nat.blt` (zero `if_pos`/`if_neg`). -/
@[expose] def natCmp (a b : Nat) : CmpOrd :=
  match Nat.blt a b, Nat.blt b a with
  | true, _ => .lt
  | false, true => .gt
  | false, false => .eq

theorem nat_blt_true_iff (a b : Nat) : Nat.blt a b = true ↔ a < b := by
  dsimp only [Nat.blt]
  rw [Nat.ble_eq]
  exact Iff.rfl

theorem nat_blt_false_iff (a b : Nat) : Nat.blt a b = false ↔ ¬ (a < b) := by
  constructor
  · intro hf hlt
    have ht := (nat_blt_true_iff a b).2 hlt
    rw [hf] at ht
    cases ht
  · intro hn
    cases h : Nat.blt a b with
    | false => rfl
    | true => exact absurd ((nat_blt_true_iff a b).1 h) hn

theorem natCmp_eq_iff (a b : Nat) : natCmp a b = .eq ↔ a = b := by
  dsimp only [natCmp]
  cases h1 : Nat.blt a b with
  | true =>
    have hlt : a < b := (nat_blt_true_iff a b).1 h1
    exact ⟨fun h => (by cases h), fun h => absurd (h ▸ hlt) (Nat.lt_irrefl a)⟩
  | false =>
    have hn1 : ¬ (a < b) := (nat_blt_false_iff a b).1 h1
    cases h2 : Nat.blt b a with
    | true =>
      have hgt : b < a := (nat_blt_true_iff b a).1 h2
      exact ⟨fun h => (by cases h), fun h => absurd (h ▸ hgt) (Nat.lt_irrefl b)⟩
    | false =>
      have hn2 : ¬ (b < a) := (nat_blt_false_iff b a).1 h2
      exact ⟨fun _ => Nat.le_antisymm (Nat.le_of_not_lt hn2) (Nat.le_of_not_lt hn1),
        fun _ => rfl⟩

theorem natCmp_lt_iff (a b : Nat) : natCmp a b = .lt ↔ a < b := by
  dsimp only [natCmp]
  cases h1 : Nat.blt a b with
  | true => exact ⟨fun _ => (nat_blt_true_iff a b).1 h1, fun _ => rfl⟩
  | false =>
    have hn1 : ¬ (a < b) := (nat_blt_false_iff a b).1 h1
    cases Nat.blt b a <;> exact ⟨fun h => (by cases h), fun h => absurd h hn1⟩

theorem natCmp_gt_iff (a b : Nat) : natCmp a b = .gt ↔ b < a := by
  dsimp only [natCmp]
  cases h1 : Nat.blt a b with
  | true =>
    have hlt : a < b := (nat_blt_true_iff a b).1 h1
    exact ⟨fun h => (by cases h), fun hgt => absurd (Nat.lt_trans hlt hgt) (Nat.lt_irrefl a)⟩
  | false =>
    cases h2 : Nat.blt b a with
    | true => exact ⟨fun _ => (nat_blt_true_iff b a).1 h2, fun _ => rfl⟩
    | false =>
      have hn2 : ¬ (b < a) := (nat_blt_false_iff b a).1 h2
      exact ⟨fun h => (by cases h), fun h => absurd h hn2⟩

@[expose] def natStrictOrder : StrictOrder Nat where
  cmp := natCmp
  eq_iff := natCmp_eq_iff
  lt_gt := fun a b => by rw [natCmp_lt_iff, natCmp_gt_iff]
  lt_trans := fun a b c h1 h2 =>
    (natCmp_lt_iff a c).2 (Nat.lt_trans ((natCmp_lt_iff a b).1 h1) ((natCmp_lt_iff b c).1 h2))

/-- Lexicographic comparator on lists given an element `StrictOrder`. -/
@[expose] def listCmp {α : Type} (O : StrictOrder α) (xs ys : List α) : CmpOrd :=
  (xs.foldr
    (fun a rec ys =>
      match ys with
      | [] => .gt
      | b :: ys' =>
        match O.cmp a b with
        | .lt => .lt
        | .gt => .gt
        | .eq => rec ys')
    (fun ys => match ys with | [] => .eq | _ :: _ => .lt)) ys

theorem listCmp_cons {α : Type} (O : StrictOrder α) (a b : α) (xs ys : List α) :
    listCmp O (a :: xs) (b :: ys) =
      match O.cmp a b with
      | .lt => .lt
      | .gt => .gt
      | .eq => listCmp O xs ys := rfl

theorem listCmp_eq_iff {α : Type} (O : StrictOrder α) :
    ∀ xs ys, listCmp O xs ys = .eq ↔ xs = ys
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | a :: xs, b :: ys => by
    rw [listCmp_cons]
    cases h : O.cmp a b with
    | lt =>
      refine ⟨fun hc => (by cases hc), fun heq => ?_⟩
      injection heq with hab _
      rw [hab, O.cmp_refl] at h
      cases h
    | gt =>
      refine ⟨fun hc => (by cases hc), fun heq => ?_⟩
      injection heq with hab _
      rw [hab, O.cmp_refl] at h
      cases h
    | eq =>
      have hab : a = b := (O.eq_iff a b).1 h
      rw [hab]
      have ih := listCmp_eq_iff O xs ys
      exact ⟨fun hc => congrArg (b :: ·) (ih.1 hc),
        fun heq => by injection heq with _ hxy; exact ih.2 hxy⟩

theorem listCmp_lt_gt {α : Type} (O : StrictOrder α) :
    ∀ xs ys, listCmp O xs ys = .lt ↔ listCmp O ys xs = .gt
  | [], [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | [], _ :: _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | a :: xs, b :: ys => by
    rw [listCmp_cons, listCmp_cons]
    cases h1 : O.cmp a b with
    | lt =>
      have h2 : O.cmp b a = .gt := (O.lt_gt a b).1 h1
      rw [h2]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    | gt =>
      have h2 : O.cmp b a = .lt := (O.gt_lt a b).1 h1
      rw [h2]
      exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | eq =>
      have hab : a = b := (O.eq_iff a b).1 h1
      rw [hab, O.cmp_refl]
      exact listCmp_lt_gt O xs ys

theorem listCmp_lt_trans {α : Type} (O : StrictOrder α) :
    ∀ xs ys zs, listCmp O xs ys = .lt → listCmp O ys zs = .lt →
      listCmp O xs zs = .lt
  | [], [], _, h1, _ => by cases h1
  | [], _ :: _, [], _, h2 => by cases h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, h2 => by cases h2
  | a :: xs, b :: ys, c :: zs, h1, h2 => by
    rw [listCmp_cons] at h1 h2
    rw [listCmp_cons]
    cases hab : O.cmp a b with
    | gt => rw [hab] at h1; cases h1
    | lt =>
      cases hbc : O.cmp b c with
      | gt => rw [hbc] at h2; cases h2
      | lt => rw [O.lt_trans a b c hab hbc]
      | eq =>
        have hEq : b = c := (O.eq_iff b c).1 hbc
        rw [← hEq, hab]
    | eq =>
      have hEq : a = b := (O.eq_iff a b).1 hab
      rw [hab] at h1
      cases hbc : O.cmp b c with
      | gt => rw [hbc] at h2; cases h2
      | lt => rw [hEq, hbc]
      | eq =>
        rw [hbc] at h2
        rw [hEq, hbc]
        exact listCmp_lt_trans O xs ys zs h1 h2

@[expose] def listStrictOrder {α : Type} (O : StrictOrder α) :
    StrictOrder (List α) where
  cmp := listCmp O
  eq_iff := listCmp_eq_iff O
  lt_gt := listCmp_lt_gt O
  lt_trans := listCmp_lt_trans O

/-- Strict total order lifted across an injective key function. -/
@[expose] def StrictOrder.comap {α β : Type} (O : StrictOrder β) (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) : StrictOrder α where
  cmp a b := O.cmp (f a) (f b)
  eq_iff a b := ⟨fun h => hinj a b ((O.eq_iff (f a) (f b)).1 h),
    fun h => h ▸ O.cmp_refl (f a)⟩
  lt_gt a b := O.lt_gt (f a) (f b)
  lt_trans a b c := O.lt_trans (f a) (f b) (f c)

/-- Lexicographic product of two strict total orders. -/
@[expose] def prodCmp {α β : Type} (O1 : StrictOrder α) (O2 : StrictOrder β)
    (a b : α × β) : CmpOrd :=
  match O1.cmp a.1 b.1 with
  | .lt => .lt
  | .gt => .gt
  | .eq => O2.cmp a.2 b.2

@[expose] def prodStrictOrder {α β : Type} (O1 : StrictOrder α)
    (O2 : StrictOrder β) : StrictOrder (α × β) where
  cmp := prodCmp O1 O2
  eq_iff a b := by
    cases a with
    | mk a1 a2 =>
      cases b with
      | mk b1 b2 =>
        dsimp only [prodCmp]
        cases h : O1.cmp a1 b1 with
        | lt =>
          refine ⟨fun hc => (by cases hc), fun heq => ?_⟩
          injection heq with h1 _
          rw [h1, O1.cmp_refl] at h
          cases h
        | gt =>
          refine ⟨fun hc => (by cases hc), fun heq => ?_⟩
          injection heq with h1 _
          rw [h1, O1.cmp_refl] at h
          cases h
        | eq =>
          have h1 : a1 = b1 := (O1.eq_iff a1 b1).1 h
          rw [h1]
          exact ⟨fun h2 => congrArg (b1, ·) ((O2.eq_iff a2 b2).1 h2),
            fun heq => by injection heq with _ h2; exact (O2.eq_iff a2 b2).2 h2⟩
  lt_gt a b := by
    cases a with
    | mk a1 a2 =>
      cases b with
      | mk b1 b2 =>
        dsimp only [prodCmp]
        cases h : O1.cmp a1 b1 with
        | lt => rw [(O1.lt_gt a1 b1).1 h]; exact ⟨fun _ => rfl, fun _ => rfl⟩
        | gt => rw [(O1.gt_lt a1 b1).1 h]; exact ⟨fun hc => (by cases hc), fun hc => (by cases hc)⟩
        | eq =>
          have h1 : a1 = b1 := (O1.eq_iff a1 b1).1 h
          rw [h1, O1.cmp_refl]
          exact O2.lt_gt a2 b2
  lt_trans a b c h1 h2 := by
    cases a with
    | mk a1 a2 =>
      cases b with
      | mk b1 b2 =>
        cases c with
        | mk c1 c2 =>
          dsimp only [prodCmp] at h1 h2
          dsimp only [prodCmp]
          cases hab : O1.cmp a1 b1 with
          | gt => rw [hab] at h1; cases h1
          | lt =>
            cases hbc : O1.cmp b1 c1 with
            | gt => rw [hbc] at h2; cases h2
            | lt => rw [O1.lt_trans a1 b1 c1 hab hbc]
            | eq => rw [← (O1.eq_iff b1 c1).1 hbc, hab]
          | eq =>
            have hEq : a1 = b1 := (O1.eq_iff a1 b1).1 hab
            rw [hab] at h1
            cases hbc : O1.cmp b1 c1 with
            | gt => rw [hbc] at h2; cases h2
            | lt => rw [hEq, hbc]
            | eq =>
              rw [hbc] at h2
              rw [hEq, hbc]
              exact O2.lt_trans a2 b2 c2 h1 h2

theorem uint8_toNat_inj (a b : UInt8) (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | ofBitVec av =>
    cases b with
    | ofBitVec bv =>
      cases av with
      | ofFin af =>
        cases bv with
        | ofFin bf =>
          cases af with
          | mk an ah =>
            cases bf with
            | mk bn bh =>
              dsimp only [UInt8.toNat, BitVec.toNat] at h
              cases h
              rfl

@[expose] def uint8StrictOrder : StrictOrder UInt8 :=
  StrictOrder.comap natStrictOrder UInt8.toNat uint8_toNat_inj

theorem string_utf8Bytes_inj (a b : String)
    (h : a.toByteArray.data.toList = b.toByteArray.data.toList) : a = b := by
  cases a with
  | ofByteArray ab av =>
    cases b with
    | ofByteArray bb bv =>
      cases ab with
      | mk ad =>
        cases bb with
        | mk bd =>
          cases ad with
          | mk al =>
            cases bd with
            | mk bl =>
              dsimp only at h
              cases h
              rfl

/-- Exact UTF-8 byte-lexicographic strict total order on `String`, matching
Rust `str::cmp` and `BTreeMap<String, u64>` ordering 1:1. -/
@[expose] def strStrictOrder : StrictOrder String :=
  StrictOrder.comap (listStrictOrder uint8StrictOrder)
    (fun s => s.toByteArray.data.toList) string_utf8Bytes_inj

@[expose] def strCmp (a b : String) : CmpOrd :=
  strStrictOrder.cmp a b

@[expose] def strPairStrictOrder : StrictOrder (String × String) :=
  prodStrictOrder strStrictOrder strStrictOrder

/-! ## Self-Contained List Permutation (`0` `Classical.choice`, `0` `Quot.sound`) -/

/-- Standard inductive list permutation relation, kept self-contained in
Pass-1 theory so proofs avoid heavy stdlib imports and `Quot.sound`. -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  | nil : ListPerm [] []
  | cons (x : α) {l1 l2 : List α} : ListPerm l1 l2 → ListPerm (x :: l1) (x :: l2)
  | swap (x y : α) (l : List α) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l1 l2 l3 : List α} : ListPerm l1 l2 → ListPerm l2 l3 → ListPerm l1 l3

theorem ListPerm.refl {α : Type} : ∀ (l : List α), ListPerm l l
  | [] => .nil
  | x :: xs => .cons x (ListPerm.refl xs)

theorem ListPerm.symm {α : Type} {l1 l2 : List α} (h : ListPerm l1 l2) :
    ListPerm l2 l1 := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap y x l
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

theorem ListPerm.mem_iff {α : Type} {l1 l2 : List α} (h : ListPerm l1 l2) (a : α) :
    a ∈ l1 ↔ a ∈ l2 := by
  induction h with
  | nil => exact Iff.rfl
  | cons x _ ih =>
    constructor
    · intro hm
      cases hm with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail x (ih.1 ht)
    · intro hm
      cases hm with
      | head => exact List.Mem.head _
      | tail _ ht => exact List.Mem.tail x (ih.2 ht)
  | swap x y l =>
    constructor
    · intro hm
      cases hm with
      | head => exact List.Mem.tail x (List.Mem.head _)
      | tail _ ht =>
        cases ht with
        | head => exact List.Mem.head _
        | tail _ ht2 => exact List.Mem.tail x (List.Mem.tail y ht2)
    · intro hm
      cases hm with
      | head => exact List.Mem.tail y (List.Mem.head _)
      | tail _ ht =>
        cases ht with
        | head => exact List.Mem.head _
        | tail _ ht2 => exact List.Mem.tail y (List.Mem.tail x ht2)
  | trans _ _ ih1 ih2 => exact Iff.trans ih1 ih2

theorem ListPerm.isEmpty_eq {α : Type} {l1 l2 : List α} (h : ListPerm l1 l2) :
    l1.isEmpty = l2.isEmpty := by
  induction h with
  | nil => rfl
  | cons _ _ _ => rfl
  | swap _ _ _ => rfl
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem ListPerm.foldr_eq {α β : Type} (f : α → β → β)
    (hcomm : ∀ a b acc, f a (f b acc) = f b (f a acc))
    (init : β) {l1 l2 : List α} (h : ListPerm l1 l2) :
    l1.foldr f init = l2.foldr f init := by
  induction h with
  | nil => rfl
  | cons x _ ih => dsimp only [List.foldr]; rw [ih]
  | swap x y l => dsimp only [List.foldr]; exact hcomm y x (l.foldr f init)
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem ListPerm.filter {α : Type} (p : α → Bool) {l1 l2 : List α}
    (h : ListPerm l1 l2) : ListPerm (l1.filter p) (l2.filter p) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih =>
    dsimp only [List.filter]
    cases p x with
    | true => exact .cons x ih
    | false => exact ih
  | swap x y l =>
    dsimp only [List.filter]
    cases p y <;> cases p x
    · exact ListPerm.refl _
    · exact ListPerm.refl _
    · exact ListPerm.refl _
    · exact .swap x y (l.filter p)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem listAll_eq_foldr {α : Type} (p : α → Bool) (l : List α) :
    l.all p = l.foldr (fun x acc => p x && acc) true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.all, List.foldr]
    rw [← ih]

theorem listAny_eq_foldr {α : Type} (p : α → Bool) (l : List α) :
    l.any p = l.foldr (fun x acc => p x || acc) false := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.any, List.foldr]
    rw [← ih]

theorem ListPerm.all_eq {α : Type} (p : α → Bool) {l1 l2 : List α}
    (h : ListPerm l1 l2) : l1.all p = l2.all p := by
  rw [listAll_eq_foldr, listAll_eq_foldr]
  refine ListPerm.foldr_eq (fun x acc => p x && acc) ?_ true h
  intro a b acc
  cases p a <;> cases p b <;> cases acc <;> rfl

theorem ListPerm.any_eq {α : Type} (p : α → Bool) {l1 l2 : List α}
    (h : ListPerm l1 l2) : l1.any p = l2.any p := by
  rw [listAny_eq_foldr, listAny_eq_foldr]
  refine ListPerm.foldr_eq (fun x acc => p x || acc) ?_ false h
  intro a b acc
  cases p a <;> cases p b <;> cases acc <;> rfl

theorem listAll_true_iff {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.all p = true ↔ ∀ x, x ∈ l → p x = true
  | [] => ⟨fun _ _ hx => (by cases hx), fun _ => rfl⟩
  | a :: xs => by
    dsimp only [List.all]
    cases ha : p a with
    | false =>
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      have := h a (List.Mem.head _)
      rw [ha] at this
      cases this
    | true =>
      have ih := listAll_true_iff p xs
      constructor
      · intro h x hx
        cases hx with
        | head => exact ha
        | tail _ ht => exact ih.1 h x ht
      · intro h
        exact ih.2 (fun x hx => h x (List.Mem.tail a hx))

theorem listAny_true_iff {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.any p = true ↔ ∃ x, x ∈ l ∧ p x = true
  | [] => ⟨fun h => (by cases h), fun ⟨_, hx, _⟩ => (by cases hx)⟩
  | a :: xs => by
    dsimp only [List.any]
    cases ha : p a with
    | true =>
      exact ⟨fun _ => ⟨a, List.Mem.head _, ha⟩, fun _ => rfl⟩
    | false =>
      have ih := listAny_true_iff p xs
      constructor
      · intro h
        cases ih.1 h with
        | intro x hx => exact ⟨x, List.Mem.tail a hx.1, hx.2⟩
      · intro ⟨x, hx, hp⟩
        cases hx with
        | head => rw [ha] at hp; cases hp
        | tail _ ht => exact ih.2 ⟨x, ht, hp⟩

theorem mem_filter_iff {α : Type} (p : α → Bool) (x : α) :
    ∀ (l : List α), x ∈ l.filter p ↔ x ∈ l ∧ p x = true
  | [] => ⟨fun h => (by cases h), fun ⟨h, _⟩ => (by cases h)⟩
  | a :: xs => by
    dsimp only [List.filter]
    cases ha : p a with
    | true =>
      have ih := mem_filter_iff p x xs
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.Mem.head _, ha⟩
        | tail _ ht =>
          have h' := ih.1 ht
          exact ⟨List.Mem.tail a h'.1, h'.2⟩
      · intro ⟨hm, hp⟩
        cases hm with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail a (ih.2 ⟨ht, hp⟩)
    | false =>
      have ih := mem_filter_iff p x xs
      constructor
      · intro h
        have h' := ih.1 h
        exact ⟨List.Mem.tail a h'.1, h'.2⟩
      · intro ⟨hm, hp⟩
        cases hm with
        | head => rw [ha] at hp; cases hp
        | tail _ ht => exact ih.2 ⟨ht, hp⟩

/-! ## Canonical Sorted Deduplicated Sets and Key-Wise `Nat.min` `BoundMap` -/

/-- Computable paramorphism helper for `insertSorted` (`0` `._unsafe_rec`). -/
@[expose] def insertSortedAux {α : Type} (O : StrictOrder α) (x : α)
    (l : List α) : List α × List α :=
  l.foldr
    (fun y acc =>
      (match O.cmp x y with
       | .lt => x :: y :: acc.2
       | .eq => y :: acc.2
       | .gt => y :: acc.1,
       y :: acc.2))
    ([x], [])

theorem insertSortedAux_snd {α : Type} (O : StrictOrder α) (x : α) :
    ∀ l, (insertSortedAux O x l).2 = l
  | [] => rfl
  | y :: ys => by
    dsimp only [insertSortedAux, List.foldr]
    exact congrArg (y :: ·) (insertSortedAux_snd O x ys)

/-- Insert `x` into a strictly sorted deduplicated list. -/
@[expose] def insertSorted {α : Type} (O : StrictOrder α) (x : α)
    (l : List α) : List α :=
  (insertSortedAux O x l).1

theorem insertSorted_nil {α : Type} (O : StrictOrder α) (x : α) :
    insertSorted O x [] = [x] := rfl

theorem insertSorted_cons {α : Type} (O : StrictOrder α) (x y : α)
    (ys : List α) :
    insertSorted O x (y :: ys) =
      match O.cmp x y with
      | .lt => x :: y :: ys
      | .eq => y :: ys
      | .gt => y :: insertSorted O x ys := by
  have hsnd := insertSortedAux_snd O x ys
  revert hsnd
  dsimp only [insertSorted, insertSortedAux, List.foldr]
  intro hsnd
  rw [hsnd]

theorem insertSorted_comm {α : Type} (O : StrictOrder α) (x y : α) :
    ∀ l, insertSorted O x (insertSorted O y l) =
      insertSorted O y (insertSorted O x l)
  | [] => by
    rw [insertSorted_nil, insertSorted_nil, insertSorted_cons, insertSorted_cons]
    cases h : O.cmp x y with
    | lt => rw [(O.lt_gt x y).1 h]; rfl
    | gt => rw [(O.gt_lt x y).1 h]; rfl
    | eq =>
      have hEq : x = y := (O.eq_iff x y).1 h
      rw [hEq, O.cmp_refl]
  | z :: zs => by
    simp only [insertSorted_cons]
    cases hxz : O.cmp x z with
    | lt =>
      cases hyz : O.cmp y z with
      | lt =>
        simp only [insertSorted_cons]
        cases hxy : O.cmp x y with
        | lt => simp only [(O.lt_gt x y).1 hxy, hyz]
        | gt => simp only [(O.gt_lt x y).1 hxy, hxz]
        | eq =>
          have hEq : x = y := (O.eq_iff x y).1 hxy
          subst hEq
          simp only [O.cmp_refl]
      | eq =>
        have hEq : y = z := (O.eq_iff y z).1 hyz
        subst hEq
        simp only [insertSorted_cons, hxz, (O.lt_gt x y).1 hxz, O.cmp_refl]
      | gt =>
        have hxy := O.lt_trans x z y hxz ((O.gt_lt y z).1 hyz)
        simp only [insertSorted_cons, hxz, hyz, (O.lt_gt x y).1 hxy]
    | eq =>
      have hEq : x = z := (O.eq_iff x z).1 hxz
      subst hEq
      cases hyz : O.cmp y x with
      | lt => simp only [insertSorted_cons, hyz, (O.lt_gt y x).1 hyz, O.cmp_refl]
      | eq =>
        have hEq2 : y = x := (O.eq_iff y x).1 hyz
        subst hEq2
        rfl
      | gt => simp only [insertSorted_cons, hyz, O.cmp_refl]
    | gt =>
      cases hyz : O.cmp y z with
      | lt =>
        have hyx := O.lt_trans y z x hyz ((O.gt_lt x z).1 hxz)
        simp only [insertSorted_cons, hyz, hxz, (O.lt_gt y x).1 hyx]
      | eq =>
        have hEq : y = z := (O.eq_iff y z).1 hyz
        subst hEq
        simp only [insertSorted_cons, hxz, O.cmp_refl]
      | gt =>
        simp only [insertSorted_cons, hxz, hyz, insertSorted_comm O x y zs]

/-- Canonical sorted deduplicated list. -/
@[expose] def canonList {α : Type} (O : StrictOrder α) (l : List α) : List α :=
  l.foldr (insertSorted O) []

theorem insertSorted_foldr_append {α : Type} (O : StrictOrder α)
    (xs ys acc : List α) :
    (xs ++ ys).foldr (insertSorted O) acc =
      xs.foldr (insertSorted O) (ys.foldr (insertSorted O) acc) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => dsimp only [List.cons_append, List.foldr]; rw [ih]

theorem insertSorted_foldr_comm_left {α : Type} (O : StrictOrder α)
    (x : α) (xs acc : List α) :
    insertSorted O x (xs.foldr (insertSorted O) acc) =
      xs.foldr (insertSorted O) (insertSorted O x acc) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    dsimp only [List.foldr]
    rw [insertSorted_comm O x y, ih]

theorem foldr_insertSorted_comm {α : Type} (O : StrictOrder α)
    (xs ys acc : List α) :
    xs.foldr (insertSorted O) (ys.foldr (insertSorted O) acc) =
      ys.foldr (insertSorted O) (xs.foldr (insertSorted O) acc) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    dsimp only [List.foldr]
    rw [ih, insertSorted_foldr_comm_left]

/-- Canonical sorted deduplicated union over a list of lists. -/
@[expose] def canonUnionMap {α β : Type} (O : StrictOrder β) (f : α → List β)
    (l : List α) : List β :=
  l.foldr (fun x acc => (f x).foldr (insertSorted O) acc) []

theorem canonUnionMap_perm {α β : Type} (O : StrictOrder β) (f : α → List β)
    {l1 l2 : List α} (h : ListPerm l1 l2) :
    canonUnionMap O f l1 = canonUnionMap O f l2 :=
  ListPerm.foldr_eq (fun x acc => (f x).foldr (insertSorted O) acc)
    (fun a b acc => foldr_insertSorted_comm O (f a) (f b) acc) [] h

theorem insertSorted_ne_nil {α : Type} (O : StrictOrder α) (x : α) (l : List α) :
    insertSorted O x l ≠ [] := by
  cases l with
  | nil => intro h; cases h
  | cons y ys =>
    rw [insertSorted_cons]
    cases O.cmp x y <;> (intro h; cases h)

theorem mem_insertSorted_iff {α : Type} (O : StrictOrder α) (a x : α) :
    ∀ l, a ∈ insertSorted O x l ↔ a = x ∨ a ∈ l
  | [] => by
    constructor
    · intro h
      cases h with
      | head => exact Or.inl rfl
      | tail _ ht => cases ht
    · intro h
      cases h with
      | inl e => rw [e]; exact List.Mem.head _
      | inr ht => cases ht
  | y :: ys => by
    rw [insertSorted_cons]
    cases hxy : O.cmp x y with
    | lt =>
      constructor
      · intro hm
        cases hm with
        | head => exact Or.inl rfl
        | tail _ ht => exact Or.inr ht
      · intro hm
        cases hm with
        | inl e => rw [e]; exact List.Mem.head _
        | inr ht => exact List.Mem.tail x ht
    | eq =>
      have hEq : x = y := (O.eq_iff x y).1 hxy
      rw [hEq]
      constructor
      · intro hm; exact Or.inr hm
      · intro hm
        cases hm with
        | inl e => rw [e]; exact List.Mem.head _
        | inr ht => exact ht
    | gt =>
      have ih := mem_insertSorted_iff O a x ys
      constructor
      · intro hm
        cases hm with
        | head => exact Or.inr (List.Mem.head _)
        | tail _ ht =>
          cases ih.1 ht with
          | inl e => exact Or.inl e
          | inr hr => exact Or.inr (List.Mem.tail y hr)
      · intro hm
        cases hm with
        | inl e => exact List.Mem.tail y (ih.2 (Or.inl e))
        | inr ht =>
          cases ht with
          | head => exact List.Mem.head _
          | tail _ hr => exact List.Mem.tail y (ih.2 (Or.inr hr))

theorem mem_foldr_insertSorted_iff {α : Type} (O : StrictOrder α) (a : α) :
    ∀ (xs acc : List α), a ∈ xs.foldr (insertSorted O) acc ↔ a ∈ xs ∨ a ∈ acc
  | [], acc => by
    constructor
    · intro h; exact Or.inr h
    · intro h
      cases h with
      | inl hm => cases hm
      | inr hm => exact hm
  | x :: xs, acc => by
    dsimp only [List.foldr]
    rw [mem_insertSorted_iff, mem_foldr_insertSorted_iff O a xs acc]
    constructor
    · intro h
      cases h with
      | inl e => rw [e]; exact Or.inl (List.Mem.head _)
      | inr hr =>
        cases hr with
        | inl hx => exact Or.inl (List.Mem.tail x hx)
        | inr ha => exact Or.inr ha
    · intro h
      cases h with
      | inl hx =>
        cases hx with
        | head => exact Or.inl rfl
        | tail _ ht => exact Or.inr (Or.inl ht)
      | inr ha => exact Or.inr (Or.inr ha)

theorem mem_canonUnionMap_iff {α β : Type} (O : StrictOrder β) (f : α → List β)
    (b : β) : ∀ (l : List α),
      b ∈ canonUnionMap O f l ↔ ∃ x, x ∈ l ∧ b ∈ f x
  | [] => ⟨fun h => (by cases h), fun ⟨_, hx, _⟩ => (by cases hx)⟩
  | a :: xs => by
    have ih := mem_canonUnionMap_iff O f b xs
    dsimp only [canonUnionMap] at ih
    dsimp only [canonUnionMap, List.foldr]
    rw [mem_foldr_insertSorted_iff, ih]
    constructor
    · intro h
      cases h with
      | inl hf => exact ⟨a, List.Mem.head _, hf⟩
      | inr hex =>
        cases hex with
        | intro x hx => exact ⟨x, List.Mem.tail a hx.1, hx.2⟩
    · intro hex
      cases hex with
      | intro x hx =>
        cases hx.1 with
        | head => exact Or.inl hx.2
        | tail _ ht => exact Or.inr ⟨x, ht, hx.2⟩

/-- Bound-range check (`≤ u64Max`) for every entry in a `BoundMap`. -/
@[expose] def boundEntriesValid (b : BoundMap) : Bool :=
  b.foldr (fun p rec => Nat.ble p.2 u64Max && rec) true

@[expose] def boundKeysStrictlySortedFrom (b : BoundMap) (prev : String) : Bool :=
  (b.foldr (fun p rec prev => (strCmp prev p.1).isLt && rec p.1) (fun _ => true)) prev

@[expose] def boundKeysStrictlySorted : BoundMap → Bool
  | [] => true
  | (k, _) :: rest => boundKeysStrictlySortedFrom rest k

theorem boundEntriesValid_cons (p : String × Nat) (rest : BoundMap) :
    boundEntriesValid (p :: rest) = (Nat.ble p.2 u64Max && boundEntriesValid rest) := rfl

theorem boundKeysStrictlySorted_cons2 (p1 p2 : String × Nat) (rest : BoundMap) :
    boundKeysStrictlySorted (p1 :: p2 :: rest) =
      ((strCmp p1.1 p2.1).isLt && boundKeysStrictlySorted (p2 :: rest)) := rfl

/-- Well-formedness check for a `BoundMap`: strictly sorted unique UTF-8 keys
and every bound value `≤ u64Max`. -/
@[expose] def boundMapWellFormed (b : BoundMap) : Bool :=
  boundEntriesValid b && boundKeysStrictlySorted b

/-- Pure Boolean-branched `Nat` minimum (zero `if`/`ite` lemmas). -/
@[expose] def natMin (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

theorem natMin_comm (a b : Nat) : natMin a b = natMin b a := by
  dsimp only [natMin]
  cases h1 : Nat.ble a b with
  | true =>
    have hab : a ≤ b := Nat.le_of_ble_eq_true h1
    cases h2 : Nat.ble b a with
    | true => exact Nat.le_antisymm hab (Nat.le_of_ble_eq_true h2)
    | false => rfl
  | false =>
    have hnab : ¬ (a ≤ b) := fun h => by rw [Nat.ble_eq_true_of_le h] at h1; cases h1
    have hba : b ≤ a := Nat.le_of_lt (Nat.gt_of_not_le hnab)
    rw [Nat.ble_eq_true_of_le hba]

theorem natMin_assoc (a b c : Nat) :
    natMin (natMin a b) c = natMin a (natMin b c) := by
  dsimp only [natMin]
  cases h1 : Nat.ble a b with
  | true =>
    have hab : a ≤ b := Nat.le_of_ble_eq_true h1
    cases h2 : Nat.ble b c with
    | true =>
      have hbc : b ≤ c := Nat.le_of_ble_eq_true h2
      rw [Nat.ble_eq_true_of_le (Nat.le_trans hab hbc), h1]
    | false => rfl
  | false =>
    have hnab : ¬ (a ≤ b) := fun h => by rw [Nat.ble_eq_true_of_le h] at h1; cases h1
    cases h2 : Nat.ble b c with
    | true => rw [h1]
    | false =>
      have hnbc : ¬ (b ≤ c) := fun h => by rw [Nat.ble_eq_true_of_le h] at h2; cases h2
      have hcb : c ≤ b := Nat.le_of_lt (Nat.gt_of_not_le hnbc)
      have hnac : Nat.ble a c = false := by
        cases hac : Nat.ble a c with
        | false => rfl
        | true => exact absurd (Nat.le_trans (Nat.le_of_ble_eq_true hac) hcb) hnab
      rw [hnac]

theorem natMin_left_comm (a b c : Nat) :
    natMin a (natMin b c) = natMin b (natMin a c) := by
  rw [← natMin_assoc, natMin_comm a b, natMin_assoc]

theorem natMin_le_left (a b : Nat) : natMin a b ≤ a := by
  dsimp only [natMin]
  cases h : Nat.ble a b with
  | true => exact Nat.le_refl a
  | false =>
    have hnab : ¬ (a ≤ b) := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h
    exact Nat.le_of_lt (Nat.gt_of_not_le hnab)

/-- Computable paramorphism helper for `insertBound` (`0` `._unsafe_rec`). -/
@[expose] def insertBoundAux (k : String) (v : Nat) (b : BoundMap) :
    BoundMap × BoundMap :=
  b.foldr
    (fun p acc =>
      (match strCmp k p.1 with
       | .lt => (k, v) :: p :: acc.2
       | .eq => (p.1, natMin v p.2) :: acc.2
       | .gt => p :: acc.1,
       p :: acc.2))
    ([(k, v)], [])

theorem insertBoundAux_snd (k : String) (v : Nat) :
    ∀ b, (insertBoundAux k v b).2 = b
  | [] => rfl
  | p :: rest => by
    dsimp only [insertBoundAux, List.foldr]
    exact congrArg (p :: ·) (insertBoundAux_snd k v rest)

/-- Insert `(k, v)` into a `BoundMap`, taking `natMin` on matching keys while
preserving strict key order. -/
@[expose] def insertBound (k : String) (v : Nat) (b : BoundMap) : BoundMap :=
  (insertBoundAux k v b).1

theorem insertBound_nil (k : String) (v : Nat) :
    insertBound k v [] = [(k, v)] := rfl

theorem insertBound_cons (k : String) (v : Nat) (p : String × Nat)
    (rest : BoundMap) :
    insertBound k v (p :: rest) =
      match strCmp k p.1 with
      | .lt => (k, v) :: p :: rest
      | .eq => (p.1, natMin v p.2) :: rest
      | .gt => p :: insertBound k v rest := by
  have hsnd := insertBoundAux_snd k v rest
  revert hsnd
  dsimp only [insertBound, insertBoundAux, List.foldr]
  intro hsnd
  rw [hsnd]

theorem insertBound_comm (k1 : String) (v1 : Nat) (k2 : String) (v2 : Nat) :
    ∀ m, insertBound k1 v1 (insertBound k2 v2 m) =
      insertBound k2 v2 (insertBound k1 v1 m)
  | [] => by
    rw [insertBound_nil, insertBound_nil, insertBound_cons, insertBound_cons]
    dsimp only [strCmp]
    cases h : strStrictOrder.cmp k1 k2 with
    | lt => rw [(strStrictOrder.lt_gt k1 k2).1 h]; rfl
    | gt => rw [(strStrictOrder.gt_lt k1 k2).1 h]; rfl
    | eq =>
      have hEq : k1 = k2 := (strStrictOrder.eq_iff k1 k2).1 h
      rw [hEq, strStrictOrder.cmp_refl, natMin_comm]
  | (k', v') :: rest => by
    simp only [insertBound_cons, strCmp]
    cases h1 : strStrictOrder.cmp k1 k' with
    | lt =>
      cases h2 : strStrictOrder.cmp k2 k' with
      | lt =>
        simp only [insertBound_cons, strCmp]
        cases h12 : strStrictOrder.cmp k1 k2 with
        | lt => simp only [(strStrictOrder.lt_gt k1 k2).1 h12, h2]
        | gt => simp only [(strStrictOrder.gt_lt k1 k2).1 h12, h1]
        | eq =>
          have hEq : k1 = k2 := (strStrictOrder.eq_iff k1 k2).1 h12
          subst hEq
          simp only [strStrictOrder.cmp_refl, natMin_comm]
      | eq =>
        have hEq : k2 = k' := (strStrictOrder.eq_iff k2 k').1 h2
        subst hEq
        simp only [insertBound_cons, strCmp, h1, (strStrictOrder.lt_gt k1 k2).1 h1,
          strStrictOrder.cmp_refl]
      | gt =>
        have h12 := strStrictOrder.lt_trans k1 k' k2 h1 ((strStrictOrder.gt_lt k2 k').1 h2)
        simp only [insertBound_cons, strCmp, h1, h2, (strStrictOrder.lt_gt k1 k2).1 h12]
    | eq =>
      have hEq : k1 = k' := (strStrictOrder.eq_iff k1 k').1 h1
      subst hEq
      cases h2 : strStrictOrder.cmp k2 k1 with
      | lt =>
        simp only [insertBound_cons, strCmp, h2, (strStrictOrder.lt_gt k2 k1).1 h2,
          strStrictOrder.cmp_refl]
      | eq =>
        have hEq2 : k2 = k1 := (strStrictOrder.eq_iff k2 k1).1 h2
        subst hEq2
        simp only [insertBound_cons, strCmp, strStrictOrder.cmp_refl, natMin_left_comm]
      | gt => simp only [insertBound_cons, strCmp, h2, strStrictOrder.cmp_refl]
    | gt =>
      cases h2 : strStrictOrder.cmp k2 k' with
      | lt =>
        have h21 := strStrictOrder.lt_trans k2 k' k1 h2 ((strStrictOrder.gt_lt k1 k').1 h1)
        simp only [insertBound_cons, strCmp, h2, h1, (strStrictOrder.lt_gt k2 k1).1 h21]
      | eq =>
        have hEq : k2 = k' := (strStrictOrder.eq_iff k2 k').1 h2
        subst hEq
        simp only [insertBound_cons, strCmp, h1, strStrictOrder.cmp_refl]
      | gt =>
        simp only [insertBound_cons, strCmp, h1, h2, insertBound_comm k1 v1 k2 v2 rest]

theorem insertBound_foldr_comm_left (k : String) (v : Nat) (b acc : BoundMap) :
    insertBound k v (b.foldr (fun kv m => insertBound kv.1 kv.2 m) acc) =
      b.foldr (fun kv m => insertBound kv.1 kv.2 m) (insertBound k v acc) := by
  induction b with
  | nil => rfl
  | cons kv rest ih =>
    dsimp only [List.foldr]
    rw [insertBound_comm k v kv.1 kv.2, ih]

theorem foldr_insertBound_comm (b1 b2 acc : BoundMap) :
    b1.foldr (fun kv m => insertBound kv.1 kv.2 m)
      (b2.foldr (fun kv m => insertBound kv.1 kv.2 m) acc) =
    b2.foldr (fun kv m => insertBound kv.1 kv.2 m)
      (b1.foldr (fun kv m => insertBound kv.1 kv.2 m) acc) := by
  induction b1 with
  | nil => rfl
  | cons kv rest ih =>
    dsimp only [List.foldr]
    rw [ih, insertBound_foldr_comm_left]

/-- Canonicalize a `BoundMap` by folding `insertBound` from `[]`. -/
@[expose] def canonBounds (b : BoundMap) : BoundMap :=
  b.foldr (fun kv m => insertBound kv.1 kv.2 m) []

/-- Commutative, associative key-wise `Nat.min` merge of two `BoundMap`s. -/
@[expose] def mergeBounds (b1 b2 : BoundMap) : BoundMap :=
  b1.foldr (fun kv m => insertBound kv.1 kv.2 m) (canonBounds b2)

theorem mergeBounds_comm (b1 b2 : BoundMap) :
    mergeBounds b1 b2 = mergeBounds b2 b1 :=
  foldr_insertBound_comm b1 b2 []

theorem insertBound_foldr_min_idem (k : String) (v1 v2 : Nat) :
    ∀ r, insertBound k (natMin v1 v2) r = insertBound k v1 (insertBound k v2 r)
  | [] => by
    rw [insertBound_nil, insertBound_nil, insertBound_cons]
    dsimp only [strCmp]
    rw [strStrictOrder.cmp_refl]
  | q :: qs => by
    rw [insertBound_cons, insertBound_cons]
    dsimp only [strCmp]
    cases hkq : strStrictOrder.cmp k q.1 with
    | lt =>
      dsimp only
      rw [insertBound_cons]
      dsimp only [strCmp]
      rw [strStrictOrder.cmp_refl]
    | eq =>
      dsimp only
      rw [insertBound_cons]
      dsimp only [strCmp]
      rw [hkq, natMin_assoc]
    | gt =>
      dsimp only
      rw [insertBound_cons]
      dsimp only [strCmp]
      rw [hkq, insertBound_foldr_min_idem k v1 v2 qs]

theorem insertBound_foldr_step (k : String) (v : Nat) :
    ∀ (m a : BoundMap),
      (insertBound k v m).foldr (fun p q => insertBound p.1 p.2 q) a =
        insertBound k v (m.foldr (fun p q => insertBound p.1 p.2 q) a)
  | [], _ => rfl
  | p :: ps, a => by
    rw [insertBound_cons]
    cases hcmp : strCmp k p.1 with
    | lt => rfl
    | eq =>
      have hEq : k = p.1 := (strStrictOrder.eq_iff k p.1).1 hcmp
      dsimp only [List.foldr]
      rw [← hEq]
      exact insertBound_foldr_min_idem k v p.2 (ps.foldr (fun q r => insertBound q.1 q.2 r) a)
    | gt =>
      dsimp only [List.foldr]
      rw [insertBound_foldr_step k v ps a, insertBound_comm p.1 p.2 k v]

theorem insertBound_foldr_canon (b acc : BoundMap) :
    (canonBounds b).foldr (fun kv m => insertBound kv.1 kv.2 m) acc =
      b.foldr (fun kv m => insertBound kv.1 kv.2 m) acc := by
  induction b with
  | nil => rfl
  | cons kv rest ih =>
    dsimp only [canonBounds, List.foldr] at ih
    dsimp only [canonBounds, List.foldr]
    rw [insertBound_foldr_step kv.1 kv.2, ih]

theorem foldr_insertBound_append (b1 b2 acc : BoundMap) :
    (b1 ++ b2).foldr (fun kv m => insertBound kv.1 kv.2 m) acc =
      b1.foldr (fun kv m => insertBound kv.1 kv.2 m)
        (b2.foldr (fun kv m => insertBound kv.1 kv.2 m) acc) := by
  induction b1 with
  | nil => rfl
  | cons kv rest ih =>
    dsimp only [List.cons_append, List.foldr]
    rw [ih]

theorem mergeBounds_eq_canon_append (b1 b2 : BoundMap) :
    mergeBounds b1 b2 = canonBounds (b1 ++ b2) := by
  dsimp only [mergeBounds, canonBounds]
  rw [foldr_insertBound_append]

theorem canonBounds_mergeBounds (b1 b2 : BoundMap) :
    canonBounds (mergeBounds b1 b2) = mergeBounds b1 b2 := by
  rw [mergeBounds_eq_canon_append]
  exact insertBound_foldr_canon (b1 ++ b2) []

theorem mergeBounds_assoc (b1 b2 b3 : BoundMap) :
    mergeBounds (mergeBounds b1 b2) b3 = mergeBounds b1 (mergeBounds b2 b3) := by
  have h1 : mergeBounds (mergeBounds b1 b2) b3 =
      b1.foldr (fun kv m => insertBound kv.1 kv.2 m)
        (b2.foldr (fun kv m => insertBound kv.1 kv.2 m) (canonBounds b3)) := by
    rw [mergeBounds_eq_canon_append b1 b2]
    dsimp only [mergeBounds]
    rw [insertBound_foldr_canon (b1 ++ b2), foldr_insertBound_append b1 b2]
  have h2 : mergeBounds b1 (mergeBounds b2 b3) =
      b1.foldr (fun kv m => insertBound kv.1 kv.2 m)
        (b2.foldr (fun kv m => insertBound kv.1 kv.2 m) (canonBounds b3)) := by
    rw [mergeBounds_eq_canon_append b2 b3]
    dsimp only [mergeBounds]
    have hIdem : canonBounds (canonBounds (b2 ++ b3)) = canonBounds (b2 ++ b3) :=
      insertBound_foldr_canon (b2 ++ b3) []
    rw [hIdem]
    dsimp only [canonBounds]
    rw [foldr_insertBound_append b2 b3]
  rw [h1, h2]

theorem mergeBounds_left_comm (b1 b2 b3 : BoundMap) :
    mergeBounds b1 (mergeBounds b2 b3) = mergeBounds b2 (mergeBounds b1 b3) := by
  rw [← mergeBounds_assoc, mergeBounds_comm b1 b2, mergeBounds_assoc]

theorem insertBound_ne_nil (k : String) (v : Nat) (m : BoundMap) :
    insertBound k v m ≠ [] := by
  cases m with
  | nil => intro h; cases h
  | cons p ps =>
    rw [insertBound_cons]
    cases strCmp k p.1 <;> (intro h; cases h)

theorem insertBound_preserves_valid (k : String) (v : Nat) (m : BoundMap)
    (hv : Nat.ble v u64Max = true) (hm : boundEntriesValid m = true) :
    boundEntriesValid (insertBound k v m) = true := by
  induction m with
  | nil =>
    rw [insertBound_nil, boundEntriesValid_cons]
    rw [hv]
    rfl
  | cons p ps ih =>
    rw [boundEntriesValid_cons] at hm
    cases hp : Nat.ble p.2 u64Max with
    | false => rw [hp] at hm; cases hm
    | true =>
      rw [hp, Bool.true_and] at hm
      rw [insertBound_cons]
      cases strCmp k p.1 with
      | lt =>
        dsimp only
        rw [boundEntriesValid_cons, boundEntriesValid_cons, hv, hp, hm]
        rfl
      | eq =>
        dsimp only
        rw [boundEntriesValid_cons]
        have hMinLe : natMin v p.2 ≤ u64Max :=
          Nat.le_trans (natMin_le_left v p.2) (Nat.le_of_ble_eq_true hv)
        rw [Nat.ble_eq_true_of_le hMinLe, hm]
        rfl
      | gt =>
        dsimp only
        rw [boundEntriesValid_cons, hp, Bool.true_and]
        exact ih hm

theorem insertBound_preserves_sorted (k : String) (v : Nat) :
    ∀ m, boundKeysStrictlySorted m = true →
      boundKeysStrictlySorted (insertBound k v m) = true
  | [], _ => rfl
  | [(k', v')], _ => by
    rw [insertBound_cons]
    cases h : strCmp k k' with
    | lt =>
      dsimp only
      rw [boundKeysStrictlySorted_cons2, h]
      rfl
    | eq => rfl
    | gt =>
      dsimp only
      rw [insertBound_nil, boundKeysStrictlySorted_cons2]
      have hlt : strCmp k' k = .lt := (strStrictOrder.gt_lt k k').1 h
      rw [hlt]
      rfl
  | (k1, v1) :: (k2, v2) :: rest, hS => by
    rw [boundKeysStrictlySorted_cons2] at hS
    cases h12 : (strCmp k1 k2).isLt with
    | false => rw [h12] at hS; cases hS
    | true =>
      rw [h12, Bool.true_and] at hS
      rw [insertBound_cons]
      cases hk1 : strCmp k k1 with
      | lt =>
        dsimp only
        rw [boundKeysStrictlySorted_cons2, boundKeysStrictlySorted_cons2, hk1, h12, hS]
        rfl
      | eq =>
        dsimp only
        rw [boundKeysStrictlySorted_cons2, h12, hS]
        rfl
      | gt =>
        dsimp only
        have hk1_lt : strCmp k1 k = .lt := (strStrictOrder.gt_lt k k1).1 hk1
        have ih := insertBound_preserves_sorted k v ((k2, v2) :: rest) hS
        rw [insertBound_cons] at ih
        rw [insertBound_cons]
        cases hk2 : strCmp k k2 with
        | lt =>
          rw [hk2] at ih
          dsimp only at ih
          dsimp only
          rw [boundKeysStrictlySorted_cons2, hk1_lt]
          exact ih
        | eq =>
          rw [hk2] at ih
          dsimp only at ih
          dsimp only
          rw [boundKeysStrictlySorted_cons2, h12]
          exact ih
        | gt =>
          rw [hk2] at ih
          dsimp only at ih
          dsimp only
          rw [boundKeysStrictlySorted_cons2, h12]
          exact ih

theorem insertBound_preserves_wf (k : String) (v : Nat) (m : BoundMap)
    (hv : Nat.ble v u64Max = true) (hm : boundMapWellFormed m = true) :
    boundMapWellFormed (insertBound k v m) = true := by
  dsimp only [boundMapWellFormed] at hm
  dsimp only [boundMapWellFormed]
  cases hV : boundEntriesValid m with
  | false => rw [hV] at hm; cases hm
  | true =>
    rw [hV, Bool.true_and] at hm
    rw [insertBound_preserves_valid k v m hv hV,
      insertBound_preserves_sorted k v m hm]
    rfl

theorem foldr_insertBound_preserves_wf (b acc : BoundMap)
    (hb : boundEntriesValid b = true) (hacc : boundMapWellFormed acc = true) :
    boundMapWellFormed (b.foldr (fun kv m => insertBound kv.1 kv.2 m) acc) = true := by
  induction b with
  | nil => exact hacc
  | cons kv rest ih =>
    rw [boundEntriesValid_cons] at hb
    cases hv : Nat.ble kv.2 u64Max with
    | false => rw [hv] at hb; cases hb
    | true =>
      rw [hv, Bool.true_and] at hb
      dsimp only [List.foldr]
      exact insertBound_preserves_wf kv.1 kv.2 _ hv (ih hb)

theorem mergeBounds_preserves_wf (b1 b2 : BoundMap)
    (h1 : boundMapWellFormed b1 = true) (h2 : boundMapWellFormed b2 = true) :
    boundMapWellFormed (mergeBounds b1 b2) = true := by
  dsimp only [boundMapWellFormed] at h1 h2
  cases hv1 : boundEntriesValid b1 with
  | false => rw [hv1] at h1; cases h1
  | true =>
    cases hv2 : boundEntriesValid b2 with
    | false => rw [hv2] at h2; cases h2
    | true =>
      dsimp only [mergeBounds, canonBounds]
      exact foldr_insertBound_preserves_wf b1 _ hv1
        (foldr_insertBound_preserves_wf b2 [] hv2 rfl)

theorem mergeBounds_ne_nil_left (b1 b2 : BoundMap) (hne : b1 ≠ []) :
    mergeBounds b1 b2 ≠ [] := by
  cases b1 with
  | nil => exact absurd rfl hne
  | cons kv rest =>
    dsimp only [mergeBounds, List.foldr]
    exact insertBound_ne_nil kv.1 kv.2 _

theorem mergeBounds_ne_nil_right (b1 b2 : BoundMap) (hne : b2 ≠ []) :
    mergeBounds b1 b2 ≠ [] := by
  rw [mergeBounds_comm]
  exact mergeBounds_ne_nil_left b2 b1 hne

/-! ## Four-Axis Assurance Algebra Core Types -/

/-- Classification of sampled execution evidence carried directly inside
`Coverage.sampled`. -/
inductive SampledKind where
  | fuzzOnly
  | runtimeCheck
  | runtimeCheckAndFuzz

@[expose] def SampledKind.rank : SampledKind → Nat
  | .fuzzOnly => 0
  | .runtimeCheck => 1
  | .runtimeCheckAndFuzz => 2

@[expose] def SampledKind.combine : SampledKind → SampledKind → SampledKind
  | .fuzzOnly, _ => .fuzzOnly
  | _, .fuzzOnly => .fuzzOnly
  | .runtimeCheck, _ => .runtimeCheck
  | _, .runtimeCheck => .runtimeCheck
  | .runtimeCheckAndFuzz, .runtimeCheckAndFuzz => .runtimeCheckAndFuzz

theorem sampledKind_combine_comm (a b : SampledKind) :
    SampledKind.combine a b = SampledKind.combine b a := by
  cases a <;> cases b <;> rfl

theorem sampledKind_combine_assoc (a b c : SampledKind) :
    SampledKind.combine (SampledKind.combine a b) c =
      SampledKind.combine a (SampledKind.combine b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem sampledKind_combine_rank_le_left (k1 k2 : SampledKind) :
    (SampledKind.combine k1 k2).rank ≤ k1.rank := by
  cases k1 with
  | fuzzOnly => cases k2 <;> exact Nat.le_refl 0
  | runtimeCheck =>
    cases k2 with
    | fuzzOnly => exact Nat.zero_le 1
    | runtimeCheck => exact Nat.le_refl 1
    | runtimeCheckAndFuzz => exact Nat.le_refl 1
  | runtimeCheckAndFuzz =>
    cases k2 with
    | fuzzOnly => exact Nat.zero_le 2
    | runtimeCheck => exact Nat.le_succ 1
    | runtimeCheckAndFuzz => exact Nat.le_refl 2

theorem sampledKind_combine_rank_le_right (k1 k2 : SampledKind) :
    (SampledKind.combine k1 k2).rank ≤ k2.rank := by
  rw [sampledKind_combine_comm]
  exact sampledKind_combine_rank_le_left k2 k1

/-- Domain coverage achieved by a verification or testing run. Both `sampled`
and `exhaustiveWithin` carry canonical `BoundMap`s to align 1:1 with Rust. -/
inductive Coverage where
  | sampled (kind : SampledKind) (bounds : BoundMap)
  | exhaustiveWithin (bounds : BoundMap)
  | universal

@[expose] def Coverage.rank : Coverage → Nat
  | .sampled _ _ => 0
  | .exhaustiveWithin _ => 1
  | .universal => 2

@[expose] def Coverage.bounds : Coverage → BoundMap
  | .sampled _ b => b
  | .exhaustiveWithin b => b
  | .universal => []

@[expose] def Coverage.isNonSampled : Coverage → Bool
  | .sampled _ _ => false
  | .exhaustiveWithin _ => true
  | .universal => true

/-- Structural well-formedness for `Coverage`: `BoundMap` must have strictly
sorted unique keys with values `≤ u64Max`, and `exhaustiveWithin` must carry
non-empty bounds. -/
@[expose] def Coverage.wellFormed : Coverage → Bool
  | .sampled _ b => boundMapWellFormed b
  | .exhaustiveWithin b => (!b.isEmpty) && boundMapWellFormed b
  | .universal => true

/-- Combine two coverage levels by keeping the weaker class, combining sampled
kinds when both are sampled, and merging finite bounds by commutative
key-wise `Nat.min` (`mergeBounds`). -/
@[expose] def Coverage.combine : Coverage → Coverage → Coverage
  | .sampled k1 b1, .sampled k2 b2 =>
      .sampled (SampledKind.combine k1 k2) (mergeBounds b1 b2)
  | .sampled k1 b1, .exhaustiveWithin b2 =>
      .sampled k1 (mergeBounds b1 b2)
  | .sampled k1 b1, .universal =>
      .sampled k1 (canonBounds b1)
  | .exhaustiveWithin b1, .sampled k2 b2 =>
      .sampled k2 (mergeBounds b1 b2)
  | .universal, .sampled k2 b2 =>
      .sampled k2 (canonBounds b2)
  | .exhaustiveWithin b1, .exhaustiveWithin b2 =>
      .exhaustiveWithin (mergeBounds b1 b2)
  | .exhaustiveWithin b1, .universal =>
      .exhaustiveWithin (canonBounds b1)
  | .universal, .exhaustiveWithin b2 =>
      .exhaustiveWithin (canonBounds b2)
  | .universal, .universal => .universal

theorem mergeBounds_nil_right (b : BoundMap) :
    mergeBounds b [] = canonBounds b := rfl

theorem mergeBounds_nil_left (b : BoundMap) :
    mergeBounds [] b = canonBounds b := rfl

theorem mergeBounds_canon_left (b1 b2 : BoundMap) :
    mergeBounds (canonBounds b1) b2 = mergeBounds b1 b2 :=
  insertBound_foldr_canon b1 (canonBounds b2)

theorem mergeBounds_canon_right (b1 b2 : BoundMap) :
    mergeBounds b1 (canonBounds b2) = mergeBounds b1 b2 := by
  rw [mergeBounds_comm, mergeBounds_canon_left, mergeBounds_comm]

theorem canonBounds_idem (b : BoundMap) :
    canonBounds (canonBounds b) = canonBounds b :=
  insertBound_foldr_canon b []

theorem coverage_combine_comm (c1 c2 : Coverage) :
    Coverage.combine c1 c2 = Coverage.combine c2 c1 := by
  cases c1 with
  | sampled k1 b1 =>
    cases c2 with
    | sampled k2 b2 =>
      dsimp only [Coverage.combine]
      rw [sampledKind_combine_comm, mergeBounds_comm]
    | exhaustiveWithin b2 =>
      dsimp only [Coverage.combine]
      rw [mergeBounds_comm]
    | universal => rfl
  | exhaustiveWithin b1 =>
    cases c2 with
    | sampled k2 b2 =>
      dsimp only [Coverage.combine]
      rw [mergeBounds_comm]
    | exhaustiveWithin b2 =>
      dsimp only [Coverage.combine]
      rw [mergeBounds_comm]
    | universal => rfl
  | universal =>
    cases c2 <;> rfl

theorem coverage_combine_assoc (c1 c2 c3 : Coverage) :
    Coverage.combine (Coverage.combine c1 c2) c3 =
      Coverage.combine c1 (Coverage.combine c2 c3) := by
  cases c1 with
  | sampled k1 b1 =>
    cases c2 with
    | sampled k2 b2 =>
      cases c3 with
      | sampled k3 b3 =>
        dsimp only [Coverage.combine]
        rw [sampledKind_combine_assoc, mergeBounds_assoc]
      | exhaustiveWithin b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_assoc]
      | universal =>
        dsimp only [Coverage.combine]
        rw [canonBounds_mergeBounds, mergeBounds_canon_right]
    | exhaustiveWithin b2 =>
      cases c3 with
      | sampled k3 b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_assoc]
      | exhaustiveWithin b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_assoc]
      | universal =>
        dsimp only [Coverage.combine]
        rw [canonBounds_mergeBounds, mergeBounds_canon_right]
    | universal =>
      cases c3 with
      | sampled k3 b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_canon_left, mergeBounds_canon_right]
      | exhaustiveWithin b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_canon_left, mergeBounds_canon_right]
      | universal =>
        dsimp only [Coverage.combine]
        rw [canonBounds_idem]
  | exhaustiveWithin b1 =>
    cases c2 with
    | sampled k2 b2 =>
      cases c3 with
      | sampled k3 b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_assoc]
      | exhaustiveWithin b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_assoc]
      | universal =>
        dsimp only [Coverage.combine]
        rw [canonBounds_mergeBounds, mergeBounds_canon_right]
    | exhaustiveWithin b2 =>
      cases c3 with
      | sampled k3 b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_assoc]
      | exhaustiveWithin b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_assoc]
      | universal =>
        dsimp only [Coverage.combine]
        rw [canonBounds_mergeBounds, mergeBounds_canon_right]
    | universal =>
      cases c3 with
      | sampled k3 b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_canon_left, mergeBounds_canon_right]
      | exhaustiveWithin b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_canon_left, mergeBounds_canon_right]
      | universal =>
        dsimp only [Coverage.combine]
        rw [canonBounds_idem]
  | universal =>
    cases c2 with
    | sampled k2 b2 =>
      cases c3 with
      | sampled k3 b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_canon_left, canonBounds_mergeBounds]
      | exhaustiveWithin b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_canon_left, canonBounds_mergeBounds]
      | universal =>
        dsimp only [Coverage.combine]
    | exhaustiveWithin b2 =>
      cases c3 with
      | sampled k3 b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_canon_left, canonBounds_mergeBounds]
      | exhaustiveWithin b3 =>
        dsimp only [Coverage.combine]
        rw [mergeBounds_canon_left, canonBounds_mergeBounds]
      | universal =>
        dsimp only [Coverage.combine]
    | universal =>
      cases c3 with
      | sampled k3 b3 => dsimp only [Coverage.combine]; rw [canonBounds_idem]
      | exhaustiveWithin b3 => dsimp only [Coverage.combine]; rw [canonBounds_idem]
      | universal => rfl

theorem coverage_combine_left_comm (c1 c2 c3 : Coverage) :
    Coverage.combine c1 (Coverage.combine c2 c3) =
      Coverage.combine c2 (Coverage.combine c1 c3) := by
  rw [← coverage_combine_assoc, coverage_combine_comm c1 c2, coverage_combine_assoc]

theorem coverage_combine_preserves_wf (c1 c2 : Coverage)
    (h1 : c1.wellFormed = true) (h2 : c2.wellFormed = true) :
    (Coverage.combine c1 c2).wellFormed = true := by
  cases c1 with
  | sampled k1 b1 =>
    cases c2 with
    | sampled k2 b2 => exact mergeBounds_preserves_wf b1 b2 h1 h2
    | exhaustiveWithin b2 =>
      dsimp only [Coverage.wellFormed] at h2
      cases hb2 : b2.isEmpty with
      | true => rw [hb2] at h2; cases h2
      | false =>
        rw [hb2] at h2
        exact mergeBounds_preserves_wf b1 b2 h1 h2
    | universal =>
      dsimp only [Coverage.combine, Coverage.wellFormed]
      rw [← mergeBounds_nil_right]
      exact mergeBounds_preserves_wf b1 [] h1 rfl
  | exhaustiveWithin b1 =>
    dsimp only [Coverage.wellFormed] at h1
    cases hb1 : b1.isEmpty with
    | true => rw [hb1] at h1; cases h1
    | false =>
      rw [hb1] at h1
      have hne1 : b1 ≠ [] := fun hnil => by rw [hnil] at hb1; cases hb1
      cases c2 with
      | sampled k2 b2 => exact mergeBounds_preserves_wf b1 b2 h1 h2
      | exhaustiveWithin b2 =>
        dsimp only [Coverage.wellFormed] at h2
        cases hb2 : b2.isEmpty with
        | true => rw [hb2] at h2; cases h2
        | false =>
          rw [hb2] at h2
          dsimp only [Coverage.combine, Coverage.wellFormed]
          have hne : mergeBounds b1 b2 ≠ [] := mergeBounds_ne_nil_left b1 b2 hne1
          have hneB : (mergeBounds b1 b2).isEmpty = false := by
            cases hM : mergeBounds b1 b2 with
            | nil => exact absurd hM hne
            | cons _ _ => rfl
          rw [hneB, mergeBounds_preserves_wf b1 b2 h1 h2]
          rfl
      | universal =>
        dsimp only [Coverage.combine, Coverage.wellFormed]
        rw [← mergeBounds_nil_right]
        have hne : mergeBounds b1 [] ≠ [] := mergeBounds_ne_nil_left b1 [] hne1
        have hneB : (mergeBounds b1 []).isEmpty = false := by
          cases hM : mergeBounds b1 [] with
          | nil => exact absurd hM hne
          | cons _ _ => rfl
        rw [hneB, mergeBounds_preserves_wf b1 [] h1 rfl]
        rfl
  | universal =>
    cases c2 with
    | sampled k2 b2 =>
      dsimp only [Coverage.combine, Coverage.wellFormed]
      rw [← mergeBounds_nil_left]
      exact mergeBounds_preserves_wf [] b2 rfl h2
    | exhaustiveWithin b2 =>
      dsimp only [Coverage.wellFormed] at h2
      cases hb2 : b2.isEmpty with
      | true => rw [hb2] at h2; cases h2
      | false =>
        rw [hb2] at h2
        have hne2 : b2 ≠ [] := fun hnil => by rw [hnil] at hb2; cases hb2
        dsimp only [Coverage.combine, Coverage.wellFormed]
        rw [← mergeBounds_nil_left]
        have hne : mergeBounds [] b2 ≠ [] := mergeBounds_ne_nil_right [] b2 hne2
        have hneB : (mergeBounds [] b2).isEmpty = false := by
          cases hM : mergeBounds [] b2 with
          | nil => exact absurd hM hne
          | cons _ _ => rfl
        rw [hneB, mergeBounds_preserves_wf [] b2 rfl h2]
        rfl
    | universal => rfl

theorem coverage_combine_rank_le_left (c1 c2 : Coverage) :
    (Coverage.combine c1 c2).rank ≤ c1.rank := by
  cases c1 with
  | sampled _ _ => cases c2 <;> exact Nat.le_refl 0
  | exhaustiveWithin _ =>
    cases c2 with
    | sampled _ _ => exact Nat.zero_le 1
    | exhaustiveWithin _ => exact Nat.le_refl 1
    | universal => exact Nat.le_refl 1
  | universal =>
    cases c2 with
    | sampled _ _ => exact Nat.zero_le 2
    | exhaustiveWithin _ => exact Nat.le_succ 1
    | universal => exact Nat.le_refl 2

theorem coverage_combine_rank_le_right (c1 c2 : Coverage) :
    (Coverage.combine c1 c2).rank ≤ c2.rank := by
  rw [coverage_combine_comm]
  exact coverage_combine_rank_le_left c2 c1

theorem coverage_combine_eq_universal_iff (c1 c2 : Coverage) :
    Coverage.combine c1 c2 = .universal ↔ c1 = .universal ∧ c2 = .universal := by
  cases c1 with
  | sampled _ _ =>
    cases c2 <;> exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | exhaustiveWithin _ =>
    cases c2 <;> exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩
  | universal =>
    cases c2 with
    | sampled _ _ => exact ⟨fun h => (by cases h), fun h => (by cases h.2)⟩
    | exhaustiveWithin _ => exact ⟨fun h => (by cases h), fun h => (by cases h.2)⟩
    | universal => exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem coverage_combine_isNonSampled (c1 c2 : Coverage)
    (h1 : c1.isNonSampled = true) (h2 : c2.isNonSampled = true) :
    (Coverage.combine c1 c2).isNonSampled = true := by
  cases c1 with
  | sampled _ _ => cases h1
  | exhaustiveWithin _ =>
    cases c2 with
    | sampled _ _ => cases h2
    | exhaustiveWithin _ => rfl
    | universal => rfl
  | universal =>
    cases c2 with
    | sampled _ _ => cases h2
    | exhaustiveWithin _ => rfl
    | universal => rfl

/-- Whether a check executes the real implementation or an exported model. -/
inductive TargetKind where
  | modelOnly
  | implementation

@[expose] def TargetKind.beq : TargetKind → TargetKind → Bool
  | .modelOnly, .modelOnly => true
  | .implementation, .implementation => true
  | _, _ => false

/-- Property scope discharged by a `SpecLink.refines` bridge.
`.allSafetyInvariants invDigest` is permitted exclusively on universal,
zero-unchecked, implementation-targeted kernel-checked Lean `Refines` receipts
(`refinesScopeWellFormed`). At this abstract algebra layer `EvidenceSummary D`
carries a single `specDigest` and `PropId` rather than a full protocol
invariant bundle, so `invDigest` is unauthenticated metadata here and is
checked against the protocol invariant bundle by the CLI/runtime layer. -/
inductive RefinesScope (D : Type) where
  | properties (props : List PropId)
  | allSafetyInvariants (invDigest : D)

/-- Whether `scope` covers `targetProp`. For `.allSafetyInvariants invDigest`,
`invDigest` is unauthenticated metadata at this layer (see `RefinesScope`). -/
@[expose] def RefinesScope.covers {D : Type} (targetProp : PropId) :
    RefinesScope D → Bool
  | .properties props => props.any (fun p => p == targetProp)
  | .allSafetyInvariants _ => true

/-- How a record's checked artifact relates to the authored specification. -/
inductive SpecLink (D : Type) where
  | sameSpec (digest : D)
  | exported (fromDigest toDigest : D) (exporter : ComponentId)
  | refines (implDigest protoDigest : D) (scope : RefinesScope D)

/-- Two-axis non-vacuity status: reachability (`habitation`) and sensitivity to
planted defects (`discrimination`). -/
structure NonVacuity where
  habitation : Bool
  discrimination : Bool

@[expose] def NonVacuity.combine (a b : NonVacuity) : NonVacuity where
  habitation := a.habitation && b.habitation
  discrimination := a.discrimination && b.discrimination

/-- True iff every component in `cs` equals `leanKernelId`. -/
@[expose] def allKernel (cs : List ComponentId) : Bool :=
  cs.foldr (fun c acc => (c == leanKernelId) && acc) true

theorem allKernel_true_iff :
    ∀ (cs : List ComponentId), allKernel cs = true ↔ ∀ c, c ∈ cs → c = leanKernelId
  | [] => ⟨fun _ _ hc => (by cases hc), fun _ => rfl⟩
  | c :: rest => by
    dsimp only [allKernel, List.foldr]
    have ih := allKernel_true_iff rest
    cases hEq : (c == leanKernelId) with
    | false =>
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      have hc := h c (List.Mem.head _)
      rw [hc] at hEq
      cases hEq
    | true =>
      have hc : c = leanKernelId := eq_of_beq hEq
      rw [Bool.true_and]
      constructor
      · intro h x hx
        cases hx with
        | head => exact hc
        | tail _ ht => exact ih.1 h x ht
      · intro h
        exact ih.2 (fun x hx => h x (List.Mem.tail c hx))

/-- True iff `cs` is non-empty and consists solely of `leanKernelId`. -/
@[expose] def isKernelOnlyTrust : List ComponentId → Bool
  | [] => false
  | c :: rest => (c == leanKernelId) && allKernel rest

theorem isKernelOnlyTrust_true_iff (cs : List ComponentId) :
    isKernelOnlyTrust cs = true ↔ cs ≠ [] ∧ ∀ c, c ∈ cs → c = leanKernelId := by
  cases cs with
  | nil => exact ⟨fun h => (by cases h), fun h => absurd rfl h.1⟩
  | cons c rest =>
    dsimp only [isKernelOnlyTrust]
    have hAll := allKernel_true_iff (c :: rest)
    dsimp only [allKernel, List.foldr] at hAll
    constructor
    · intro h
      exact ⟨fun hn => (by cases hn), hAll.1 h⟩
    · intro h
      exact hAll.2 h.2

/-- Whether a `SpecLink` introduces an unverified exporter into the chain. -/
@[expose] def SpecLink.usesExporter {D : Type} : SpecLink D → Bool
  | .exported _ _ _ => true
  | _ => false

/-- Whether a `SpecLink` is `.refines`. -/
@[expose] def SpecLink.isRefines {D : Type} : SpecLink D → Bool
  | .refines _ _ _ => true
  | _ => false

/-- Whether a `SpecLink` has no undischarged protocol dependency. -/
@[expose] def SpecLink.isDischarged {D : Type} : SpecLink D → Bool
  | .refines _ _ _ => false
  | _ => true

/-- Extra trusted components implied by a `SpecLink` (the exporter, if any). -/
@[expose] def SpecLink.extraTrusted {D : Type} : SpecLink D → List ComponentId
  | .exported _ _ exp => [exp]
  | _ => []

/-- Core summary of one evidence record or composite claim over digest type
`D`. -/
structure EvidenceSummary (D : Type) where
  specDigest : D
  property : PropId
  coverage : Coverage
  trustedComponents : List ComponentId
  target : TargetKind
  link : SpecLink D
  nonVacuity : NonVacuity
  clausesUnchecked : List (String × String)

/-- Effective trusted component list including any link exporter. -/
@[expose] def EvidenceSummary.effectiveTrust {D : Type}
    (e : EvidenceSummary D) : List ComponentId :=
  e.trustedComponents ++ e.link.extraTrusted

/-- Well-formedness check for a `SpecLink` against its owning `specDigest` and
trusted component set:
- `.sameSpec d`: `d == specDigest`;
- `.exported fromD _ exp`: `fromD == specDigest` and `exp != leanKernelId`;
- `.refines implD protoD scope`: `implD == specDigest`, `implD != protoD`, and
  `.properties props` requires `!props.isEmpty` while
  `.allSafetyInvariants _` requires kernel-only trust (`isKernelOnlyTrust`). -/
@[expose] def linkWellFormed {D : Type} [BEq D]
    (specDigest : D) (trust : List ComponentId) : SpecLink D → Bool
  | .sameSpec d => d == specDigest
  | .exported fromD _ exp =>
      (fromD == specDigest) && (!(exp == leanKernelId))
  | .refines implD protoD scope =>
      let scopeOk := match scope with
        | .properties props => !props.isEmpty
        | .allSafetyInvariants _ => isKernelOnlyTrust trust
      (implD == specDigest) && (!(implD == protoD)) && scopeOk

/-- Additional record-level gate on `RefinesScope.allSafetyInvariants`: a
wildcard all-safety-invariants refinement claim is valid ONLY on a
kernel-only, implementation-targeted, universal, zero-unchecked receipt. -/
@[expose] def refinesScopeWellFormed {D : Type} (e : EvidenceSummary D) : Bool :=
  match e.link with
  | .refines _ _ (.allSafetyInvariants _) =>
      isKernelOnlyTrust e.trustedComponents &&
      e.target.beq .implementation &&
      (match e.coverage with | .universal => true | _ => false) &&
      e.clausesUnchecked.isEmpty
  | _ => true

/-- Shared structural well-formedness check enforced before classification,
tier projection, or composition: non-empty trust, well-formed link,
`refinesScopeWellFormed`, and well-formed `Coverage` (`BoundMap` strictly
sorted unique keys `≤ u64Max`, non-empty on `exhaustiveWithin`). -/
@[expose] def recordWellFormed {D : Type} [BEq D]
    (e : EvidenceSummary D) : Bool :=
  (!e.trustedComponents.isEmpty) &&
    linkWellFormed e.specDigest e.trustedComponents e.link &&
    refinesScopeWellFormed e &&
    e.coverage.wellFormed

theorem effectiveTrust_ne_nil_of_wellFormed {D : Type} [BEq D]
    (e : EvidenceSummary D) (hWf : recordWellFormed e = true) :
    e.effectiveTrust ≠ [] := by
  dsimp only [recordWellFormed] at hWf
  dsimp only [EvidenceSummary.effectiveTrust]
  cases hT : e.trustedComponents with
  | nil => rw [hT] at hWf; cases hWf
  | cons _ _ => intro hNil; cases hNil

theorem effectiveTrust_nonKernel_of_wellFormed_exported {D : Type} [BEq D]
    (e : EvidenceSummary D)
    (hWf : recordWellFormed e = true)
    (hExp : e.link.usesExporter = true) :
    isKernelOnlyTrust e.effectiveTrust = false := by
  dsimp only [recordWellFormed] at hWf
  cases hLink : e.link with
  | sameSpec _ => rw [hLink] at hExp; cases hExp
  | refines _ _ _ => rw [hLink] at hExp; cases hExp
  | exported fromD toD exp =>
    rw [hLink] at hWf
    dsimp only [linkWellFormed, refinesScopeWellFormed] at hWf
    cases hEq : (exp == leanKernelId) with
    | true =>
      rw [hEq] at hWf
      cases hE : e.trustedComponents.isEmpty <;>
        cases hD : (fromD == e.specDigest) <;>
        cases hC : e.coverage.wellFormed <;>
        (rw [hE, hD, hC] at hWf; cases hWf)
    | false =>
      cases hK : isKernelOnlyTrust e.effectiveTrust with
      | false => rfl
      | true =>
        have hAll := (isKernelOnlyTrust_true_iff e.effectiveTrust).1 hK
        have hMemExp : exp ∈ e.effectiveTrust := by
          dsimp only [EvidenceSummary.effectiveTrust]
          rw [hLink]
          dsimp only [SpecLink.extraTrusted]
          induction e.trustedComponents with
          | nil => exact List.Mem.head _
          | cons t ts ih => exact List.Mem.tail t ih
        have hExpZero : exp = leanKernelId := hAll.2 exp hMemExp
        rw [hExpZero] at hEq
        cases hEq

/-- A summary is kernel-checked iff it is structurally well-formed, carries no
undischarged `.refines` dependency, is universal, targets the real
implementation, shows habitation, uses no exporter link, has zero unchecked
clauses, and trusts only the Lean kernel. -/
@[expose] def isKernelChecked {D : Type} [BEq D]
    (e : EvidenceSummary D) : Bool :=
  match recordWellFormed e, e.link.isDischarged, e.coverage, e.target with
  | true, true, .universal, .implementation =>
      e.nonVacuity.habitation &&
      (!e.link.usesExporter) &&
      e.clausesUnchecked.isEmpty &&
      isKernelOnlyTrust e.effectiveTrust
  | _, _, _, _ => false

theorem isKernelChecked_false_of_undischarged {D : Type} [BEq D]
    (e : EvidenceSummary D) (hUndisch : e.link.isDischarged = false) :
    isKernelChecked e = false := by
  dsimp only [isKernelChecked]
  rw [hUndisch]
  cases recordWellFormed e <;> rfl

theorem isKernelChecked_false_of_illFormed {D : Type} [BEq D]
    (e : EvidenceSummary D) (hIll : recordWellFormed e = false) :
    isKernelChecked e = false := by
  dsimp only [isKernelChecked]
  rw [hIll]

/-- Proposed obligations census tiers (weakest first). -/
inductive CensusTier where
  | uncontracted
  | deferred
  | assumed
  | runtimeChecked
  | checkedFuzz
  | externallyChecked
  | envelopeMinted
  | provenConditional
  | provenClosed

/-- Project an external evidence record to its obligations census tier.
Requires `recordWellFormed`, discharged link, `implementation` target,
`clausesUnchecked.isEmpty`, `habitation = true`, and `discrimination = true`
when `requireDiscrimination` is set. Never produces `provenConditional` or
`provenClosed`. -/
@[expose] def projectExternalTier {D : Type} [BEq D] (e : EvidenceSummary D)
    (requireDiscrimination : Bool) : Option CensusTier :=
  match recordWellFormed e,
        e.link.isDischarged,
        e.target,
        e.clausesUnchecked.isEmpty,
        e.nonVacuity.habitation,
        (requireDiscrimination && !e.nonVacuity.discrimination) with
  | true, true, .implementation, true, true, false =>
    match e.coverage with
    | .sampled .fuzzOnly _ => none
    | .sampled .runtimeCheck [] => some .runtimeChecked
    | .sampled .runtimeCheck (_ :: _) => none
    | .sampled .runtimeCheckAndFuzz [] => some .checkedFuzz
    | .sampled .runtimeCheckAndFuzz (_ :: _) => none
    | .exhaustiveWithin _ => some .externallyChecked
    | .universal => some .externallyChecked
  | _, _, _, _, _, _ => none

theorem projectExternalTier_none_of_unhabited {D : Type} [BEq D]
    (e : EvidenceSummary D) (reqDisc : Bool)
    (hUnhab : e.nonVacuity.habitation = false) :
    projectExternalTier e reqDisc = none := by
  dsimp only [projectExternalTier]
  rw [hUnhab]
  cases recordWellFormed e <;> cases e.link.isDischarged <;>
    cases e.target <;> cases e.clausesUnchecked.isEmpty <;> rfl

theorem projectExternalTier_none_of_modelOnly {D : Type} [BEq D]
    (e : EvidenceSummary D) (reqDisc : Bool)
    (hModel : e.target = .modelOnly) :
    projectExternalTier e reqDisc = none := by
  dsimp only [projectExternalTier]
  rw [hModel]
  cases recordWellFormed e <;> cases e.link.isDischarged <;> rfl

theorem projectExternalTier_none_of_undischarged {D : Type} [BEq D]
    (e : EvidenceSummary D) (reqDisc : Bool)
    (hUndisch : e.link.isDischarged = false) :
    projectExternalTier e reqDisc = none := by
  dsimp only [projectExternalTier]
  rw [hUndisch]
  cases recordWellFormed e <;> rfl

theorem projectExternalTier_none_of_unchecked {D : Type} [BEq D]
    (e : EvidenceSummary D) (reqDisc : Bool)
    (hUnc : e.clausesUnchecked.isEmpty = false) :
    projectExternalTier e reqDisc = none := by
  dsimp only [projectExternalTier]
  rw [hUnc]
  cases recordWellFormed e <;> cases e.link.isDischarged <;>
    cases e.target <;> rfl

theorem projectExternalTier_none_of_undiscriminated {D : Type} [BEq D]
    (e : EvidenceSummary D)
    (hUndisc : e.nonVacuity.discrimination = false) :
    projectExternalTier e true = none := by
  dsimp only [projectExternalTier]
  rw [hUndisc]
  cases recordWellFormed e <;> cases e.link.isDischarged <;>
    cases e.target <;> cases e.clausesUnchecked.isEmpty <;>
    cases e.nonVacuity.habitation <;> rfl

theorem projectExternalTier_never_proven {D : Type} [BEq D]
    (e : EvidenceSummary D) (reqDisc : Bool) :
    projectExternalTier e reqDisc ≠ some .provenConditional ∧
      projectExternalTier e reqDisc ≠ some .provenClosed := by
  dsimp only [projectExternalTier]
  cases recordWellFormed e with
  | false => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | true =>
    cases e.link.isDischarged with
    | false => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | true =>
      cases e.target with
      | modelOnly => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      | implementation =>
        cases e.clausesUnchecked.isEmpty with
        | false => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | true =>
          cases e.nonVacuity.habitation with
          | false => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
          | true =>
            cases (reqDisc && !e.nonVacuity.discrimination) with
            | true => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            | false =>
              cases e.coverage with
              | sampled sk bounds =>
                cases sk <;> cases bounds <;>
                  exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
              | exhaustiveWithin _ =>
                exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
              | universal =>
                exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem projectExternalTier_not_sampled_of_nonSampled {D : Type} [BEq D]
    (e : EvidenceSummary D) (reqDisc : Bool)
    (hNs : e.coverage.isNonSampled = true) :
    projectExternalTier e reqDisc ≠ some .runtimeChecked ∧
      projectExternalTier e reqDisc ≠ some .checkedFuzz := by
  dsimp only [projectExternalTier]
  cases recordWellFormed e with
  | false => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | true =>
    cases e.link.isDischarged with
    | false => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | true =>
      cases e.target with
      | modelOnly => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
      | implementation =>
        cases e.clausesUnchecked.isEmpty with
        | false => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | true =>
          cases e.nonVacuity.habitation with
          | false => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
          | true =>
            cases (reqDisc && !e.nonVacuity.discrimination) with
            | true => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
            | false =>
              cases hCov : e.coverage with
              | sampled _ _ => rw [hCov] at hNs; cases hNs
              | exhaustiveWithin _ =>
                exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
              | universal =>
                exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Coverage compatibility gate for cross-layer `refines` bridging:
- sampled `modelRec` is always rejected;
- bounded `modelRec` (`.exhaustiveWithin _`) requires non-sampled `implRec`
  (covering both `Refines` and `SameSpec` implementation parts in `combineAll`);
- universal `modelRec` accepts any `implRec` coverage. -/
@[expose] def Coverage.bridgeCompatible (modelCov implCov : Coverage) : Bool :=
  match modelCov, implCov with
  | .sampled _ _, _ => false
  | .exhaustiveWithin _, .sampled _ _ => false
  | .exhaustiveWithin _, .exhaustiveWithin _ => true
  | .exhaustiveWithin _, .universal => true
  | .universal, _ => true

theorem coverage_bridgeCompatible_model_nonSampled (modelCov implCov : Coverage)
    (hCompat : Coverage.bridgeCompatible modelCov implCov = true) :
    modelCov.isNonSampled = true := by
  cases modelCov with
  | sampled _ _ => cases hCompat
  | exhaustiveWithin _ => rfl
  | universal => rfl

theorem coverage_bridgeCompatible_bounded_impl_nonSampled
    (bounds : BoundMap) (implCov : Coverage)
    (hCompat : Coverage.bridgeCompatible (.exhaustiveWithin bounds) implCov = true) :
    implCov.isNonSampled = true := by
  cases implCov with
  | sampled _ _ => cases hCompat
  | exhaustiveWithin _ => rfl
  | universal => rfl

/-- Symmetric same-layer coverage compatibility: forbids mixing bounded
`.exhaustiveWithin _` with `.sampled _ _` (sealing sequential composition
against bypassing the 3-part bounded-model non-sampled guard). -/
@[expose] def Coverage.sameLayerCompatible (a b : Coverage) : Bool :=
  match a, b with
  | .exhaustiveWithin _, .sampled _ _ => false
  | .sampled _ _, .exhaustiveWithin _ => false
  | _, _ => true

/-- Check whether well-formed habited `implRec` (`target = .implementation`)
validly refines a well-formed habited discharged `modelRec`
(`target = .modelOnly`) on `targetProp` via a scoped
`SpecLink.refines implD protoD scope` link subject to
`Coverage.bridgeCompatible`. -/
@[expose] def refinesBridges {D : Type} [BEq D]
    (targetProp : PropId) (modelRec implRec : EvidenceSummary D) : Bool :=
  match recordWellFormed modelRec,
        recordWellFormed implRec,
        modelRec.target,
        implRec.target,
        modelRec.nonVacuity.habitation,
        implRec.nonVacuity.habitation,
        modelRec.link.isDischarged,
        Coverage.bridgeCompatible modelRec.coverage implRec.coverage,
        implRec.link with
  | true, true, .modelOnly, .implementation, true, true, true, true,
      .refines implD protoD scope =>
      (protoD == modelRec.specDigest) &&
      (implRec.specDigest == implD) &&
      (!(implD == protoD)) &&
      (modelRec.property == targetProp) &&
      scope.covers targetProp
  | _, _, _, _, _, _, _, _, _ => false

/-! ## Canonical Order-Independent N-Ary Composition (`combineAll`) -/

@[expose] def isModelPart {D : Type} (p : EvidenceSummary D) : Bool :=
  p.target.beq .modelOnly

@[expose] def isImplPart {D : Type} (p : EvidenceSummary D) : Bool :=
  p.target.beq .implementation

@[expose] def isRefinesImplPart {D : Type} (p : EvidenceSummary D) : Bool :=
  isImplPart p && p.link.isRefines

@[expose] def isSameSpecImplPart {D : Type} (p : EvidenceSummary D) : Bool :=
  isImplPart p && !p.link.isRefines

@[expose] def refinesTargetEq {D : Type} [BEq D]
    (r : EvidenceSummary D) (d : D) : Bool :=
  match r.link with
  | .refines _ protoD _ => protoD == d
  | _ => false

@[expose] def refinesCoversProp {D : Type}
    (targetProp : PropId) (r : EvidenceSummary D) : Bool :=
  match r.link with
  | .refines _ _ scope => scope.covers targetProp
  | _ => false

@[expose] def allSameDigest {D : Type} [BEq D]
    (xs : List (EvidenceSummary D)) : Bool :=
  xs.all (fun a => xs.all (fun b => a.specDigest == b.specDigest))

/-- Fold `Coverage.combine` from `.universal`. Because `Coverage.combine` is
commutative and associative, this reduction is permutation-invariant. -/
@[expose] def reduceCoverage {D : Type} (parts : List (EvidenceSummary D)) :
    Coverage :=
  parts.foldr (fun p acc => Coverage.combine p.coverage acc) .universal

theorem reduceCoverage_perm {D : Type} {l1 l2 : List (EvidenceSummary D)}
    (h : ListPerm l1 l2) : reduceCoverage l1 = reduceCoverage l2 := by
  dsimp only [reduceCoverage]
  exact ListPerm.foldr_eq (fun p acc => Coverage.combine p.coverage acc)
    (fun a b acc => coverage_combine_left_comm a.coverage b.coverage acc)
    .universal h

theorem reduceCoverage_eq_universal_iff {D : Type} :
    ∀ (parts : List (EvidenceSummary D)),
      reduceCoverage parts = .universal ↔
        ∀ p, p ∈ parts → p.coverage = .universal
  | [] => ⟨fun _ _ hp => (by cases hp), fun _ => rfl⟩
  | a :: xs => by
    have ih := reduceCoverage_eq_universal_iff xs
    dsimp only [reduceCoverage] at ih
    dsimp only [reduceCoverage, List.foldr]
    rw [coverage_combine_eq_universal_iff, ih]
    constructor
    · intro ⟨ha, hxs⟩ p hp
      cases hp with
      | head => exact ha
      | tail _ ht => exact hxs p ht
    · intro h
      exact ⟨h a (List.Mem.head _), fun p hp => h p (List.Mem.tail a hp)⟩

theorem reduceCoverage_isNonSampled {D : Type} :
    ∀ (parts : List (EvidenceSummary D)),
      (∀ p, p ∈ parts → p.coverage.isNonSampled = true) →
      (reduceCoverage parts).isNonSampled = true
  | [], _ => rfl
  | a :: xs, h => by
    dsimp only [reduceCoverage, List.foldr]
    exact coverage_combine_isNonSampled a.coverage (reduceCoverage xs)
      (h a (List.Mem.head _))
      (reduceCoverage_isNonSampled xs (fun p hp => h p (List.Mem.tail a hp)))

theorem reduceCoverage_preserves_wf {D : Type} :
    ∀ (parts : List (EvidenceSummary D)),
      (∀ p, p ∈ parts → p.coverage.wellFormed = true) →
      (reduceCoverage parts).wellFormed = true
  | [], _ => rfl
  | a :: xs, h => by
    dsimp only [reduceCoverage, List.foldr]
    exact coverage_combine_preserves_wf a.coverage (reduceCoverage xs)
      (h a (List.Mem.head _))
      (reduceCoverage_preserves_wf xs (fun p hp => h p (List.Mem.tail a hp)))

/-- Acceptance predicate for canonical n-ary `combineAll`:
1. `parts ≠ []`, every part is well-formed, habited, and (when
   `requireDiscrimination`) discriminated;
2. No `modelOnly` part carries `.refines`;
3. Pure `modelOnly`: single digest across `modelParts`, all establish
   `targetProp`;
4. Any `implementation`-bearing composite enforces pairwise
   `Coverage.sameLayerCompatible` across all `implParts` (forbidding
   bounded + sampled implementation mixes in both pure and mixed composites);
5. Pure `implementation`: `refinesParts` empty, single digest across
   `sameSpecParts`, all establish `targetProp`;
6. Mixed bridged composite: `refinesParts` non-empty, single digest across all
   `implParts`, exact set equality between `refines` targets and `modelOnly`
   digests, `targetProp` established by all `modelParts`/`sameSpecParts` and
   covered by every `refinesPart` scope, and `Coverage.bridgeCompatible m i`
   for EVERY `m ∈ modelParts` and EVERY `i ∈ implParts` (`refinesParts` and
   `sameSpecParts`). -/
@[expose] def combineAllAccepts {D : Type} [BEq D]
    (targetProp : PropId) (parts : List (EvidenceSummary D))
    (requireDiscrimination : Bool) : Bool :=
  let modelParts := parts.filter isModelPart
  let implParts := parts.filter isImplPart
  let refParts := parts.filter isRefinesImplPart
  let sameParts := parts.filter isSameSpecImplPart
  (!parts.isEmpty) &&
  parts.all (fun p =>
    recordWellFormed p && p.nonVacuity.habitation &&
      (!requireDiscrimination || p.nonVacuity.discrimination)) &&
  modelParts.all (fun m => m.link.isDischarged) &&
  match implParts.isEmpty with
  | true =>
    allSameDigest modelParts &&
    modelParts.all (fun m => m.property == targetProp)
  | false =>
    implParts.all (fun a =>
      implParts.all (fun b => Coverage.sameLayerCompatible a.coverage b.coverage)) &&
    match modelParts.isEmpty with
    | true =>
      refParts.isEmpty &&
      allSameDigest sameParts &&
      sameParts.all (fun s => s.property == targetProp)
    | false =>
      (!refParts.isEmpty) &&
      allSameDigest implParts &&
      refParts.all (fun r => modelParts.any (fun m => refinesTargetEq r m.specDigest)) &&
      modelParts.all (fun m => refParts.any (fun r => refinesTargetEq r m.specDigest)) &&
      modelParts.all (fun m => m.property == targetProp) &&
      sameParts.all (fun s => s.property == targetProp) &&
      refParts.all (fun r => refinesCoversProp targetProp r) &&
      modelParts.all (fun m =>
        implParts.all (fun i => Coverage.bridgeCompatible m.coverage i.coverage))

/-- Canonical order-independent n-ary composition over `parts`. -/
@[expose] def combineAll {D : Type} [BEq D]
    (targetProp : PropId) (parts : List (EvidenceSummary D))
    (requireDiscrimination : Bool) : Option (EvidenceSummary D) :=
  match combineAllAccepts targetProp parts requireDiscrimination with
  | false => none
  | true =>
    let implParts := parts.filter isImplPart
    let modelParts := parts.filter isModelPart
    let baseOpt :=
      match implParts.isEmpty with
      | true => modelParts.head?.map EvidenceSummary.specDigest
      | false => implParts.head?.map EvidenceSummary.specDigest
    match baseOpt with
    | none => none
    | some baseDigest =>
      some {
        specDigest := baseDigest
        property := targetProp
        coverage := reduceCoverage parts
        trustedComponents := canonUnionMap natStrictOrder EvidenceSummary.effectiveTrust parts
        target := match implParts.isEmpty with | true => .modelOnly | false => .implementation
        link := .sameSpec baseDigest
        nonVacuity := {
          habitation := true
          discrimination := parts.all (fun p => p.nonVacuity.discrimination)
        }
        clausesUnchecked := canonUnionMap strPairStrictOrder EvidenceSummary.clausesUnchecked parts
      }

/-- Binary composition defined directly as `combineAll targetProp [a, b]`,
guaranteeing exact commutativity and 1:1 equivalence with n-ary composition. -/
@[expose] def combinePair {D : Type} [BEq D]
    (targetProp : PropId) (a b : EvidenceSummary D)
    (requireDiscrimination : Bool) : Option (EvidenceSummary D) :=
  combineAll targetProp [a, b] requireDiscrimination

theorem combinePair_eq_combineAll_two {D : Type} [BEq D]
    (targetProp : PropId) (a b : EvidenceSummary D) (reqDisc : Bool) :
    combinePair targetProp a b reqDisc = combineAll targetProp [a, b] reqDisc :=
  rfl

/-! ## Mandatory Theorems (`combineAll_perm`, `combinePair_comm`,
`combineAll_bounded_model_preserves_nonSampled`,
`combineAll_isKernelChecked_iff`). -/

theorem allSameDigest_perm {D : Type} [BEq D]
    {xs ys : List (EvidenceSummary D)} (h : ListPerm xs ys) :
    allSameDigest xs = allSameDigest ys := by
  dsimp only [allSameDigest]
  have hInner : ∀ (a : EvidenceSummary D),
      xs.all (fun b => a.specDigest == b.specDigest) =
      ys.all (fun b => a.specDigest == b.specDigest) := fun a =>
    ListPerm.all_eq (fun b => a.specDigest == b.specDigest) h
  have hExt : ∀ (zs : List (EvidenceSummary D)),
      zs.all (fun a => xs.all (fun b => a.specDigest == b.specDigest)) =
      zs.all (fun a => ys.all (fun b => a.specDigest == b.specDigest)) := by
    intro zs
    induction zs with
    | nil => rfl
    | cons a rest ih =>
      dsimp only [List.all]
      rw [hInner a, ih]
  rw [hExt xs]
  exact ListPerm.all_eq (fun a => ys.all (fun b => a.specDigest == b.specDigest)) h

theorem all_any_perm {α β : Type} (f : α → β → Bool)
    {xs1 xs2 : List α} {ys1 ys2 : List β}
    (hx : ListPerm xs1 xs2) (hy : ListPerm ys1 ys2) :
    xs1.all (fun x => ys1.any (f x)) = xs2.all (fun x => ys2.any (f x)) := by
  have hExt : ∀ xs : List α,
      xs.all (fun x => ys1.any (f x)) = xs.all (fun x => ys2.any (f x)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      dsimp only [List.all]
      rw [ListPerm.any_eq (f a) hy, ih]
  rw [hExt xs1]
  exact ListPerm.all_eq (fun x => ys2.any (f x)) hx

theorem all_all_perm {α β : Type} (f : α → β → Bool)
    {xs1 xs2 : List α} {ys1 ys2 : List β}
    (hx : ListPerm xs1 xs2) (hy : ListPerm ys1 ys2) :
    xs1.all (fun x => ys1.all (f x)) = xs2.all (fun x => ys2.all (f x)) := by
  have hExt : ∀ xs : List α,
      xs.all (fun x => ys1.all (f x)) = xs.all (fun x => ys2.all (f x)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      dsimp only [List.all]
      rw [ListPerm.all_eq (f a) hy, ih]
  rw [hExt xs1]
  exact ListPerm.all_eq (fun x => ys2.all (f x)) hx

theorem combineAllAccepts_perm {D : Type} [BEq D]
    (targetProp : PropId) (reqDisc : Bool)
    {l1 l2 : List (EvidenceSummary D)} (h : ListPerm l1 l2) :
    combineAllAccepts targetProp l1 reqDisc =
      combineAllAccepts targetProp l2 reqDisc := by
  dsimp only [combineAllAccepts]
  have hm := ListPerm.filter isModelPart h
  have hi := ListPerm.filter isImplPart h
  have hr := ListPerm.filter isRefinesImplPart h
  have hs := ListPerm.filter isSameSpecImplPart h
  rw [ListPerm.isEmpty_eq h, ListPerm.all_eq _ h, ListPerm.all_eq _ hm,
    ListPerm.isEmpty_eq hi, ListPerm.isEmpty_eq hm, ListPerm.isEmpty_eq hr,
    allSameDigest_perm hm, allSameDigest_perm hs, allSameDigest_perm hi,
    ListPerm.all_eq (fun m => m.property == targetProp) hm,
    ListPerm.all_eq (fun s => s.property == targetProp) hs,
    ListPerm.all_eq (fun r => refinesCoversProp targetProp r) hr,
    all_any_perm (fun r m => refinesTargetEq r m.specDigest) hr hm,
    all_any_perm (fun m r => refinesTargetEq r m.specDigest) hm hr,
    all_all_perm (fun m i => Coverage.bridgeCompatible m.coverage i.coverage) hm hi,
    all_all_perm (fun a b => Coverage.sameLayerCompatible a.coverage b.coverage) hi hi]

theorem head_digest_eq_of_allSameDigest_perm {D : Type} [BEq D] [LawfulBEq D]
    {xs ys : List (EvidenceSummary D)} (h : ListPerm xs ys)
    (hSame : allSameDigest xs = true) :
    xs.head?.map EvidenceSummary.specDigest = ys.head?.map EvidenceSummary.specDigest := by
  cases xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ =>
      have he := ListPerm.isEmpty_eq h
      cases he
  | cons x xrest =>
    cases ys with
    | nil =>
      have he := ListPerm.isEmpty_eq h
      cases he
    | cons y yrest =>
      dsimp only [List.head?, Option.map]
      have hyMem : y ∈ x :: xrest := (ListPerm.mem_iff h y).2 (List.Mem.head _)
      have hOuter := (listAll_true_iff _ (x :: xrest)).1 hSame x (List.Mem.head _)
      have hEqB : (x.specDigest == y.specDigest) = true :=
        (listAll_true_iff _ (x :: xrest)).1 hOuter y hyMem
      rw [eq_of_beq hEqB]

theorem list_filter_same_eq_impl_when_ref_empty {D : Type} :
    ∀ (l : List (EvidenceSummary D)),
      (l.filter isRefinesImplPart).isEmpty = true →
      l.filter isSameSpecImplPart = l.filter isImplPart
  | [], _ => rfl
  | a :: xs, hRefEmpty => by
    dsimp only [List.filter, isRefinesImplPart, isSameSpecImplPart] at hRefEmpty
    dsimp only [List.filter, isRefinesImplPart, isSameSpecImplPart]
    cases hImp : isImplPart a with
    | false =>
      rw [hImp, Bool.false_and] at hRefEmpty
      exact list_filter_same_eq_impl_when_ref_empty xs hRefEmpty
    | true =>
      rw [hImp, Bool.true_and] at hRefEmpty
      cases hRef : a.link.isRefines with
      | true =>
        rw [hRef] at hRefEmpty
        cases hRefEmpty
      | false =>
        rw [hRef] at hRefEmpty
        exact congrArg (a :: ·) (list_filter_same_eq_impl_when_ref_empty xs hRefEmpty)

/-- Permutation invariance of canonical n-ary `combineAll` (`0` choice,
`0` `Quot.sound`). -/
theorem combineAll_perm {D : Type} [BEq D] [LawfulBEq D]
    (targetProp : PropId) (reqDisc : Bool)
    {l1 l2 : List (EvidenceSummary D)} (h : ListPerm l1 l2) :
    combineAll targetProp l1 reqDisc = combineAll targetProp l2 reqDisc := by
  dsimp only [combineAll]
  rw [← combineAllAccepts_perm targetProp reqDisc h]
  cases hAcc : combineAllAccepts targetProp l1 reqDisc with
  | false => rfl
  | true =>
    have hm := ListPerm.filter isModelPart h
    have hi := ListPerm.filter isImplPart h
    rw [← ListPerm.isEmpty_eq hi]
    dsimp only [combineAllAccepts] at hAcc
    have hSplit : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := by
      intro a b hab
      cases a with
      | false => cases hab
      | true => exact ⟨rfl, hab⟩
    have h0 := hSplit hAcc
    have hTail := h0.2
    cases hImpEmpty : (l1.filter isImplPart).isEmpty with
    | true =>
      rw [hImpEmpty] at hTail
      have hSameM := (hSplit hTail).1
      rw [head_digest_eq_of_allSameDigest_perm hm hSameM,
        reduceCoverage_perm h,
        canonUnionMap_perm natStrictOrder EvidenceSummary.effectiveTrust h,
        ListPerm.all_eq (fun p => p.nonVacuity.discrimination) h,
        canonUnionMap_perm strPairStrictOrder EvidenceSummary.clausesUnchecked h]
    | false =>
      rw [hImpEmpty] at hTail
      have hRest := (hSplit hTail).2
      have hSameI : allSameDigest (l1.filter isImplPart) = true := by
        cases hModEmpty : (l1.filter isModelPart).isEmpty with
        | true =>
          rw [hModEmpty] at hRest
          have hRefE := (hSplit (hSplit hRest).1).1
          have hSameS := (hSplit (hSplit hRest).1).2
          rw [← list_filter_same_eq_impl_when_ref_empty l1 hRefE]
          exact hSameS
        | false =>
          rw [hModEmpty] at hRest
          exact (hSplit (hSplit (hSplit (hSplit (hSplit (hSplit (hSplit hRest).1).1).1).1).1).1).2
      rw [head_digest_eq_of_allSameDigest_perm hi hSameI,
        reduceCoverage_perm h,
        canonUnionMap_perm natStrictOrder EvidenceSummary.effectiveTrust h,
        ListPerm.all_eq (fun p => p.nonVacuity.discrimination) h,
        canonUnionMap_perm strPairStrictOrder EvidenceSummary.clausesUnchecked h]

/-- Exact commutativity of binary `combinePair`, directly from
`combineAll_perm`. -/
theorem combinePair_comm {D : Type} [BEq D] [LawfulBEq D]
    (targetProp : PropId) (a b : EvidenceSummary D) (reqDisc : Bool) :
    combinePair targetProp a b reqDisc = combinePair targetProp b a reqDisc :=
  combineAll_perm targetProp reqDisc (ListPerm.swap b a [])

/-- Bound-preservation law: any accepted `implementation` composite containing
a bounded `modelOnly` part stays non-sampled and never projects to
`runtimeChecked` or `checkedFuzz` (closing the 3-part bypass). -/
theorem combineAll_bounded_model_preserves_nonSampled {D : Type} [BEq D]
    (targetProp : PropId) (parts : List (EvidenceSummary D)) (reqDisc : Bool)
    (c m : EvidenceSummary D) (bounds : BoundMap)
    (hComb : combineAll targetProp parts reqDisc = some c)
    (hImpl : c.target = .implementation)
    (hMem : m ∈ parts)
    (hModel : m.target = .modelOnly)
    (hCov : m.coverage = .exhaustiveWithin bounds) :
    c.coverage.isNonSampled = true ∧
      projectExternalTier c reqDisc ≠ some .runtimeChecked ∧
      projectExternalTier c reqDisc ≠ some .checkedFuzz := by
  dsimp only [combineAll] at hComb
  cases hAcc : combineAllAccepts targetProp parts reqDisc with
  | false => rw [hAcc] at hComb; cases hComb
  | true =>
    rw [hAcc] at hComb
    cases hImpEmpty : (parts.filter isImplPart).isEmpty with
    | true =>
      rw [hImpEmpty] at hComb
      cases hHead : (parts.filter isModelPart).head?.map (·.specDigest) with
      | none => rw [hHead] at hComb; cases hComb
      | some bd =>
        rw [hHead] at hComb
        injection hComb with hEq
        rw [← hEq] at hImpl
        cases hImpl
    | false =>
      rw [hImpEmpty] at hComb
      cases hHead : (parts.filter isImplPart).head?.map (·.specDigest) with
      | none => rw [hHead] at hComb; cases hComb
      | some bd =>
        rw [hHead] at hComb
        injection hComb with hEq
        have hSplit : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := by
          intro a b hab
          cases a with
          | false => cases hab
          | true => exact ⟨rfl, hab⟩
        dsimp only [combineAllAccepts] at hAcc
        have hTail := (hSplit hAcc).2
        rw [hImpEmpty] at hTail
        have hRest := (hSplit hTail).2
        have hMemModel : m ∈ parts.filter isModelPart :=
          (mem_filter_iff isModelPart m parts).2 ⟨hMem, by dsimp only [isModelPart]; rw [hModel]; rfl⟩
        have hModNonEmpty : (parts.filter isModelPart).isEmpty = false := by
          cases hM : parts.filter isModelPart with
          | nil => rw [hM] at hMemModel; cases hMemModel
          | cons _ _ => rfl
        rw [hModNonEmpty] at hRest
        have hBridgeAll := (hSplit hRest).2
        have hBridgeForM := (listAll_true_iff _ _).1 hBridgeAll m hMemModel
        -- Pick an implementation part `i0` from `parts.filter isImplPart`.
        have hExistsImpl : ∃ i0, i0 ∈ parts.filter isImplPart := by
          cases hI : parts.filter isImplPart with
          | nil => rw [hI] at hImpEmpty; cases hImpEmpty
          | cons i0 _ => exact ⟨i0, List.Mem.head _⟩
        cases hExistsImpl with
        | intro i0 hi0 =>
          have hAllNs : ∀ p, p ∈ parts → p.coverage.isNonSampled = true := by
            intro p hp
            cases hPt : p.target with
            | modelOnly =>
              have hpM : p ∈ parts.filter isModelPart :=
                (mem_filter_iff isModelPart p parts).2
                  ⟨hp, by dsimp only [isModelPart]; rw [hPt]; rfl⟩
              have hB := (listAll_true_iff _ _).1 ((listAll_true_iff _ _).1 hBridgeAll p hpM) i0 hi0
              exact coverage_bridgeCompatible_model_nonSampled p.coverage i0.coverage hB
            | implementation =>
              have hpI : p ∈ parts.filter isImplPart :=
                (mem_filter_iff isImplPart p parts).2
                  ⟨hp, by dsimp only [isImplPart]; rw [hPt]; rfl⟩
              have hB := (listAll_true_iff _ _).1 hBridgeForM p hpI
              rw [hCov] at hB
              exact coverage_bridgeCompatible_bounded_impl_nonSampled bounds p.coverage hB
          have hNsC : c.coverage.isNonSampled = true := by
            rw [← hEq]
            exact reduceCoverage_isNonSampled parts hAllNs
          have hNotS := projectExternalTier_not_sampled_of_nonSampled c reqDisc hNsC
          exact ⟨hNsC, hNotS.1, hNotS.2⟩

/-- General n-ary sequential composition closure: any `combineAll` over `parts`
containing both a bounded `.exhaustiveWithin` implementation summary `c` and
any `.sampled` summary `s` (whether `modelOnly` or `implementation`, in any
pure or mixed arity) always fails (`none`). -/
theorem combineAll_bounded_impl_rejects_sampled {D : Type} [BEq D]
    (targetProp : PropId) (parts : List (EvidenceSummary D)) (reqDisc : Bool)
    (c s : EvidenceSummary D) (cb : BoundMap) (sk : SampledKind) (sb : BoundMap)
    (hMemC : c ∈ parts)
    (hImplC : c.target = .implementation)
    (hCovC : c.coverage = .exhaustiveWithin cb)
    (hMemS : s ∈ parts)
    (hCovS : s.coverage = .sampled sk sb) :
    combineAll targetProp parts reqDisc = none := by
  dsimp only [combineAll]
  cases hAcc : combineAllAccepts targetProp parts reqDisc with
  | false => rfl
  | true =>
    have hSplit : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := by
      intro a b hab
      cases a with
      | false => cases hab
      | true => exact ⟨rfl, hab⟩
    dsimp only [combineAllAccepts] at hAcc
    have hTail := (hSplit hAcc).2
    have hMemCI : c ∈ parts.filter isImplPart :=
      (mem_filter_iff isImplPart c parts).2
        ⟨hMemC, by dsimp only [isImplPart]; rw [hImplC]; rfl⟩
    have hImpNe : (parts.filter isImplPart).isEmpty = false := by
      cases hI : parts.filter isImplPart with
      | nil => rw [hI] at hMemCI; cases hMemCI
      | cons _ _ => rfl
    rw [hImpNe] at hTail
    have hSameCompat := (hSplit hTail).1
    have hRest := (hSplit hTail).2
    cases hSt : s.target with
    | implementation =>
      have hMemSI : s ∈ parts.filter isImplPart :=
        (mem_filter_iff isImplPart s parts).2
          ⟨hMemS, by dsimp only [isImplPart]; rw [hSt]; rfl⟩
      have hRow := (listAll_true_iff _ _).1 hSameCompat c hMemCI
      have hCell := (listAll_true_iff _ _).1 hRow s hMemSI
      rw [hCovC, hCovS] at hCell
      cases hCell
    | modelOnly =>
      have hMemSM : s ∈ parts.filter isModelPart :=
        (mem_filter_iff isModelPart s parts).2
          ⟨hMemS, by dsimp only [isModelPart]; rw [hSt]; rfl⟩
      have hModNe : (parts.filter isModelPart).isEmpty = false := by
        cases hM : parts.filter isModelPart with
        | nil => rw [hM] at hMemSM; cases hMemSM
        | cons _ _ => rfl
      rw [hModNe] at hRest
      have hBrAll := (hSplit hRest).2
      have hRow := (listAll_true_iff _ _).1 hBrAll s hMemSM
      have hCell := (listAll_true_iff _ _).1 hRow c hMemCI
      rw [hCovS] at hCell
      cases hCell

/-- Binary specialization of `combineAll_bounded_impl_rejects_sampled`. -/
theorem combinePair_bounded_rejects_sampled {D : Type} [BEq D]
    (targetProp : PropId) (c s : EvidenceSummary D) (reqDisc : Bool)
    (cb : BoundMap) (sk : SampledKind) (sb : BoundMap)
    (hImplC : c.target = .implementation)
    (hCovC : c.coverage = .exhaustiveWithin cb)
    (hCovS : s.coverage = .sampled sk sb) :
    combinePair targetProp c s reqDisc = none :=
  combineAll_bounded_impl_rejects_sampled targetProp [c, s] reqDisc c s cb sk sb
    (List.Mem.head _) hImplC hCovC (List.Mem.tail _ (List.Mem.head _)) hCovS

/-- N-ary sequential composition closure directly from a bridged `combineAll`
composite containing a bounded `modelOnly` part: any subsequent `combineAll`
over `nextParts` containing both `c` and any sampled summary `s` fails
(`none`). -/
theorem combineAll_bounded_model_seq_rejects_sampled {D : Type} [BEq D]
    (targetProp : PropId) (parts nextParts : List (EvidenceSummary D)) (reqDisc : Bool)
    (c m s : EvidenceSummary D) (mb : BoundMap) (sk : SampledKind) (sb : BoundMap)
    (hComb : combineAll targetProp parts reqDisc = some c)
    (hImpl : c.target = .implementation)
    (hMem : m ∈ parts)
    (hModel : m.target = .modelOnly)
    (hCovM : m.coverage = .exhaustiveWithin mb)
    (hMemC : c ∈ nextParts)
    (hMemS : s ∈ nextParts)
    (hCovS : s.coverage = .sampled sk sb) :
    combineAll targetProp nextParts reqDisc = none := by
  have hNs := (combineAll_bounded_model_preserves_nonSampled
    targetProp parts reqDisc c m mb hComb hImpl hMem hModel hCovM).1
  cases hCovC : c.coverage with
  | sampled _ _ => rw [hCovC] at hNs; cases hNs
  | exhaustiveWithin cb =>
    exact combineAll_bounded_impl_rejects_sampled targetProp nextParts reqDisc c s cb sk sb
      hMemC hImpl hCovC hMemS hCovS
  | universal =>
    dsimp only [combineAll] at hComb
    cases hAcc : combineAllAccepts targetProp parts reqDisc with
    | false => rw [hAcc] at hComb; cases hComb
    | true =>
      rw [hAcc] at hComb
      cases hImpEmpty : (parts.filter isImplPart).isEmpty with
      | true =>
        rw [hImpEmpty] at hComb
        cases hHead : (parts.filter isModelPart).head?.map (·.specDigest) with
        | none => rw [hHead] at hComb; cases hComb
        | some bd =>
          rw [hHead] at hComb
          injection hComb with hEq
          rw [← hEq] at hImpl
          cases hImpl
      | false =>
        rw [hImpEmpty] at hComb
        cases hHead : (parts.filter isImplPart).head?.map (·.specDigest) with
        | none => rw [hHead] at hComb; cases hComb
        | some bd =>
          rw [hHead] at hComb
          injection hComb with hEq
          rw [← hEq] at hCovC
          have hAllU := (reduceCoverage_eq_universal_iff parts).1 hCovC
          have hmU := hAllU m hMem
          rw [hCovM] at hmU
          cases hmU

/-- Exact characterization of `isKernelChecked` evaluated on the composite
output of `combineAll` (covering both pure-implementation and
`Refines`-bridged kernel proofs). -/
theorem combineAll_isKernelChecked_iff {D : Type} [BEq D] [LawfulBEq D]
    (targetProp : PropId) (parts : List (EvidenceSummary D)) (reqDisc : Bool)
    (c : EvidenceSummary D)
    (hComb : combineAll targetProp parts reqDisc = some c) :
    isKernelChecked c = true ↔
      c.target = .implementation ∧
      ∀ p, p ∈ parts →
        p.coverage = .universal ∧
        p.nonVacuity.habitation = true ∧
        p.link.usesExporter = false ∧
        p.clausesUnchecked = [] ∧
        isKernelOnlyTrust p.effectiveTrust = true := by
  dsimp only [combineAll] at hComb
  cases hAcc : combineAllAccepts targetProp parts reqDisc with
  | false => rw [hAcc] at hComb; cases hComb
  | true =>
    rw [hAcc] at hComb
    have hSplit : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := by
      intro a b hab
      cases a with
      | false => cases hab
      | true => exact ⟨rfl, hab⟩
    dsimp only [combineAllAccepts] at hAcc
    have hPre := (hSplit (hSplit hAcc).1).1
    have hPartsNe : parts ≠ [] := by
      have hNeB := (hSplit hPre).1
      cases parts with
      | nil => cases hNeB
      | cons _ _ => intro hn; cases hn
    have hAllParts := (listAll_true_iff _ parts).1 (hSplit hPre).2
    have hPartWf : ∀ p, p ∈ parts → recordWellFormed p = true := fun p hp =>
      (hSplit (hSplit (hAllParts p hp)).1).1
    have hPartHab : ∀ p, p ∈ parts → p.nonVacuity.habitation = true := fun p hp =>
      (hSplit (hSplit (hAllParts p hp)).1).2
    cases hImpEmpty : (parts.filter isImplPart).isEmpty with
    | true =>
      rw [hImpEmpty] at hComb
      cases hHead : (parts.filter isModelPart).head?.map (·.specDigest) with
      | none => rw [hHead] at hComb; cases hComb
      | some bd =>
        rw [hHead] at hComb
        injection hComb with hEq
        rw [← hEq]
        constructor
        · intro hKc
          have hModelNotKc : ∀ (e : EvidenceSummary D), e.target = .modelOnly →
              isKernelChecked e = true → False := by
            intro e ht hk
            dsimp only [isKernelChecked] at hk
            rw [ht] at hk
            cases hWf : recordWellFormed e with
            | false => rw [hWf] at hk; cases hk
            | true =>
              rw [hWf] at hk
              cases hDis : e.link.isDischarged with
              | false => rw [hDis] at hk; cases hk
              | true =>
                rw [hDis] at hk
                cases hCov : e.coverage with
                | sampled _ _ => rw [hCov] at hk; cases hk
                | exhaustiveWithin _ => rw [hCov] at hk; cases hk
                | universal => rw [hCov] at hk; cases hk
          exact False.elim (hModelNotKc _ rfl hKc)
        · intro hRhs
          cases hRhs.1
    | false =>
      rw [hImpEmpty] at hComb
      cases hHead : (parts.filter isImplPart).head?.map (·.specDigest) with
      | none => rw [hHead] at hComb; cases hComb
      | some bd =>
        rw [hHead] at hComb
        injection hComb with hEq
        rw [← hEq]
        have hTrustNe :
            canonUnionMap natStrictOrder EvidenceSummary.effectiveTrust parts ≠ [] := by
          cases parts with
          | nil => exact absurd rfl hPartsNe
          | cons p0 ps =>
            have hEffNe := effectiveTrust_ne_nil_of_wellFormed p0 (hPartWf p0 (List.Mem.head _))
            cases hEff : p0.effectiveTrust with
            | nil => exact absurd hEff hEffNe
            | cons c0 cs =>
              intro hNil
              have hm : c0 ∈ canonUnionMap natStrictOrder EvidenceSummary.effectiveTrust (p0 :: ps) :=
                (mem_canonUnionMap_iff natStrictOrder EvidenceSummary.effectiveTrust c0 (p0 :: ps)).2
                  ⟨p0, List.Mem.head _, by rw [hEff]; exact List.Mem.head _⟩
              rw [hNil] at hm
              cases hm
        have hTrustNeB :
            (canonUnionMap natStrictOrder EvidenceSummary.effectiveTrust parts).isEmpty = false := by
          cases hT : canonUnionMap natStrictOrder EvidenceSummary.effectiveTrust parts with
          | nil => exact absurd hT hTrustNe
          | cons _ _ => rfl
        have hCovWf : (reduceCoverage parts).wellFormed = true :=
          reduceCoverage_preserves_wf parts (fun p hp => by
            have hw := hPartWf p hp
            dsimp only [recordWellFormed] at hw
            exact (hSplit hw).2)
        have hCompWf :
            recordWellFormed {
              specDigest := bd
              property := targetProp
              coverage := reduceCoverage parts
              trustedComponents := canonUnionMap natStrictOrder EvidenceSummary.effectiveTrust parts
              target := .implementation
              link := .sameSpec bd
              nonVacuity := { habitation := true, discrimination := parts.all (fun p => p.nonVacuity.discrimination) }
              clausesUnchecked := canonUnionMap strPairStrictOrder (·.clausesUnchecked) parts
            } = true := by
          dsimp only [recordWellFormed, linkWellFormed, refinesScopeWellFormed]
          rw [hTrustNeB, beq_self_eq_true bd, hCovWf]
          rfl
        constructor
        · intro hKc
          dsimp only [isKernelChecked] at hKc
          rw [hCompWf] at hKc
          cases hCov : reduceCoverage parts with
          | sampled _ _ => rw [hCov] at hKc; cases hKc
          | exhaustiveWithin _ => rw [hCov] at hKc; cases hKc
          | universal =>
            rw [hCov] at hKc
            dsimp only [SpecLink.isDischarged, SpecLink.usesExporter,
              EvidenceSummary.effectiveTrust, SpecLink.extraTrusted,
              Bool.not_false, Bool.true_and] at hKc
            rw [List.append_nil] at hKc
            have hUncEmptyB := (hSplit hKc).1
            have hTrustK := (hSplit hKc).2
            have hTrustAll := (isKernelOnlyTrust_true_iff _).1 hTrustK
            have hAllUniv := (reduceCoverage_eq_universal_iff parts).1 hCov
            refine ⟨rfl, fun p hp => ?_⟩
            have hPEff : isKernelOnlyTrust p.effectiveTrust = true := by
              refine (isKernelOnlyTrust_true_iff p.effectiveTrust).2
                ⟨effectiveTrust_ne_nil_of_wellFormed p (hPartWf p hp), fun cid hcid => ?_⟩
              have hMemU : cid ∈ canonUnionMap natStrictOrder EvidenceSummary.effectiveTrust parts :=
                (mem_canonUnionMap_iff natStrictOrder EvidenceSummary.effectiveTrust cid parts).2
                  ⟨p, hp, hcid⟩
              exact hTrustAll.2 cid hMemU
            have hNoExp : p.link.usesExporter = false := by
              cases hE : p.link.usesExporter with
              | false => rfl
              | true =>
                have hBad := effectiveTrust_nonKernel_of_wellFormed_exported p (hPartWf p hp) hE
                rw [hBad] at hPEff
                cases hPEff
            have hUncNil : p.clausesUnchecked = [] := by
              cases hU : p.clausesUnchecked with
              | nil => rfl
              | cons u us =>
                have hMemU : u ∈ canonUnionMap strPairStrictOrder EvidenceSummary.clausesUnchecked parts :=
                  (mem_canonUnionMap_iff strPairStrictOrder EvidenceSummary.clausesUnchecked u parts).2
                    ⟨p, hp, by rw [hU]; exact List.Mem.head _⟩
                cases hCU : canonUnionMap strPairStrictOrder EvidenceSummary.clausesUnchecked parts with
                | nil => rw [hCU] at hMemU; cases hMemU
                | cons _ _ => rw [hCU] at hUncEmptyB; cases hUncEmptyB
            exact ⟨hAllUniv p hp, hPartHab p hp, hNoExp, hUncNil, hPEff⟩
        · intro ⟨_, hAllP⟩
          dsimp only [isKernelChecked]
          rw [hCompWf]
          have hCovU : reduceCoverage parts = .universal :=
            (reduceCoverage_eq_universal_iff parts).2 (fun p hp => (hAllP p hp).1)
          rw [hCovU]
          dsimp only [SpecLink.isDischarged, SpecLink.usesExporter,
            EvidenceSummary.effectiveTrust, SpecLink.extraTrusted,
            Bool.not_false, Bool.true_and]
          rw [List.append_nil]
          have hUncNil : canonUnionMap strPairStrictOrder EvidenceSummary.clausesUnchecked parts = [] := by
            cases hCU : canonUnionMap strPairStrictOrder EvidenceSummary.clausesUnchecked parts with
            | nil => rfl
            | cons u us =>
              have hEx := (mem_canonUnionMap_iff strPairStrictOrder EvidenceSummary.clausesUnchecked u parts).1
                (by rw [hCU]; exact List.Mem.head _)
              cases hEx with
              | intro p hp =>
                have hNil := (hAllP p hp.1).2.2.2.1
                rw [hNil] at hp
                cases hp.2
          have hTrustK :
              isKernelOnlyTrust (canonUnionMap natStrictOrder EvidenceSummary.effectiveTrust parts) =
                true := by
            refine (isKernelOnlyTrust_true_iff _).2 ⟨hTrustNe, fun cid hcid => ?_⟩
            have hEx := (mem_canonUnionMap_iff natStrictOrder EvidenceSummary.effectiveTrust cid parts).1 hcid
            cases hEx with
            | intro p hp =>
              have hPK := (isKernelOnlyTrust_true_iff p.effectiveTrust).1 (hAllP p hp.1).2.2.2.2
              exact hPK.2 cid hp.2
          rw [hUncNil, hTrustK]
          rfl

end Anneal.Interop
