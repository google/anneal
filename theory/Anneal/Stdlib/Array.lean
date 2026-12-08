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

namespace Anneal.Stdlib.Array

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib

/-!
# Zero-TCB Verified `core::array` Contracts & MIR Models (`Anneal.Stdlib.Array`)

Pure value-level specifications and algebraic laws for fixed-size `[T; N]`
array operations (`tier1_candidate` `arrayEq` and core array combinators):
- length, emptiness, repeat (`[x; N]`), indexed element lookup, `first`,
  `last`, `map`, `zip_with`, `contains`, structural `PartialEq::{eq, ne}`

`CoreCallOp` / `CoreDispatchV2` characterizations connect
`CoreCallOp.arrayEq` and `CoreCallOp.partialEqNe` on `[T; N]` to
`valEqListWith` / `arrayValEqV2`, with `specArrayEq` / `specArrayNe` bridges
and `CoreCallOp.memSizeOf` (`len` bytes) proved for `[u8; len]`
(`len < isizeMaxBytes`).

Zero-`CoreCallOp` Profile v2 MIR models (`stdlibProg` / `PureStdlibResultV2`):
- `arrayRepeatU8Body len byte`: builds `[u8; len]` via `Rvalue.repeat_`
- `arrayFromPairU8Body`: builds `[u8; 2]` from `(a, b : u8)` via
  `Rvalue.aggregateArray`
- `arrayConstIndexU8Body len off`: projects element `off` from `[u8; len]` via
  `ProjectionElem.constantIndex`
- `arrayEqPairU8Body`: compares two `[u8; 2]` values elementwise via
  `constantIndex`, `BinOp.eq`, and `SwitchInt`, matching `specArrayEq`

Gap: operational MIR models target `anneal::stdlib_model::array::*`
identities and value-passed fixed arrays of `u8`; `&[T; N]` method ABIs,
runtime `[T; N]::as_slice` unsize coercions in arbitrary generic code, and
automated bridging from captured sysroot `core::array` MIR remain follow-up
work.
-/

/-! ## Pure Specifications & Algebraic Laws -/

/-- Pure specification of fixed-array length. -/
@[expose] def specArrayLen {α : Type} (xs : List α) : Nat :=
  xs.length

/-- Pure specification of `<[T; N]>::is_empty`. -/
@[expose] def specArrayIsEmpty (n : Nat) : Bool :=
  Nat.beq n 0

/-- Pure specification of array repeat `[x; n]`. -/
@[expose] def specArrayRepeat {α : Type} (n : Nat) (x : α) : List α :=
  List.replicate n x

/-- Pure specification of checked indexed lookup returning `Option α`. -/
@[expose] def specArrayGet {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => specArrayGet xs i

/-- Pure specification of `first` on a fixed array. -/
@[expose] def specArrayFirst {α : Type} : List α → Option α
  | [] => none
  | x :: _ => some x

/-- Pure specification of `last` on a fixed array. -/
@[expose] def specArrayLast {α : Type} : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: x :: xs => specArrayLast (x :: xs)

/-- Pure specification of `[T; N]::map`. -/
@[expose] def specArrayMap {α β : Type} (f : α → β) (xs : List α) : List β :=
  xs.map f

/-- Pure specification of elementwise combining two arrays (`zip_with`). -/
@[expose] def specArrayZipWith {α β γ : Type} (f : α → β → γ) :
    List α → List β → List γ
  | x :: xs, y :: ys => f x y :: specArrayZipWith f xs ys
  | _, _ => []

/-- Structural equality specification parameterized by `eq : α → α → Bool`. -/
@[expose] def specArrayEq {α : Type} (eq : α → α → Bool) :
    List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && specArrayEq eq xs ys
  | _, _ => false

/-- Structural inequality specification matching `PartialEq::ne`. -/
@[expose] def specArrayNe {α : Type} (eq : α → α → Bool)
    (xs ys : List α) : Bool :=
  !specArrayEq eq xs ys

/-- Pure specification of element containment checking. -/
@[expose] def specArrayContains {α : Type} (eq : α → α → Bool) :
    List α → α → Bool
  | [], _ => false
  | x :: xs, y => eq x y || specArrayContains eq xs y

/-- `specArrayIsEmpty n = true ↔ n = 0`. -/
theorem specArrayIsEmpty_iff_zero (n : Nat) :
    specArrayIsEmpty n = true ↔ n = 0 :=
  nat_beq_iff n 0

/-- `specArrayIsEmpty (n + 1) = false`. -/
theorem specArrayIsEmpty_succ_false (n : Nat) :
    specArrayIsEmpty (n + 1) = false :=
  rfl

/-- `specArrayRepeat n x` has exact length `n`. -/
theorem specArrayRepeat_length {α : Type} (n : Nat) (x : α) :
    (specArrayRepeat n x).length = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (specArrayRepeat k x).length + 1 = k + 1
    rw [ih]

/-- Indexing into `specArrayRepeat n x` below `n` always yields `some x`. -/
theorem specArrayRepeat_get_lt {α : Type} {n i : Nat} (x : α) (hLt : i < n) :
    specArrayGet (specArrayRepeat n x) i = some x := by
  induction n generalizing i with
  | zero => cases hLt
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ j =>
      exact ih (Nat.lt_of_succ_lt_succ hLt)

/-- Out-of-bounds indexing into `specArrayRepeat n x` yields `none`. -/
theorem specArrayRepeat_get_ge {α : Type} {n i : Nat} (x : α) (hGe : n ≤ i) :
    specArrayGet (specArrayRepeat n x) i = none := by
  induction n generalizing i with
  | zero => rfl
  | succ k ih =>
    cases i with
    | zero => cases hGe
    | succ j => exact ih (Nat.le_of_succ_le_succ hGe)

/-- Mapping `f` over `specArrayRepeat n x` yields `specArrayRepeat n (f x)`. -/
theorem specArrayMap_repeat {α β : Type} (f : α → β) (n : Nat) (x : α) :
    specArrayMap f (specArrayRepeat n x) = specArrayRepeat n (f x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change f x :: specArrayMap f (specArrayRepeat k x) =
      f x :: specArrayRepeat k (f x)
    rw [ih]

/-- `specArrayMap` preserves array length. -/
theorem specArrayMap_length {α β : Type} (f : α → β) :
    ∀ (xs : List α), (specArrayMap f xs).length = xs.length
  | [] => rfl
  | _ :: rest => by
    change (specArrayMap f rest).length + 1 = rest.length + 1
    rw [specArrayMap_length f rest]

/-- `specArrayGet` commutes with `specArrayMap`. -/
theorem specArrayGet_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat),
      specArrayGet (specArrayMap f xs) i = (specArrayGet xs i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, i + 1 => specArrayGet_map f rest i

/-- `specArrayMap` distributes over function composition. -/
theorem specArrayMap_comp {α β γ : Type} (g : β → γ) (f : α → β) :
    ∀ (xs : List α),
      specArrayMap g (specArrayMap f xs) = specArrayMap (fun x => g (f x)) xs
  | [] => rfl
  | x :: rest => by
    change g (f x) :: specArrayMap g (specArrayMap f rest) =
      g (f x) :: specArrayMap (fun a => g (f a)) rest
    rw [specArrayMap_comp g f rest]

/-- `specArrayMap id xs = xs`. -/
theorem specArrayMap_id {α : Type} :
    ∀ (xs : List α), specArrayMap (fun x => x) xs = xs
  | [] => rfl
  | x :: rest => by
    change x :: specArrayMap (fun y => y) rest = x :: rest
    rw [specArrayMap_id rest]

/-- `specArrayGet xs i` returns `some _` iff `i < xs.length`. -/
theorem specArrayGet_isSome_iff {α : Type} :
    ∀ (xs : List α) (i : Nat), (specArrayGet xs i).isSome = true ↔ i < xs.length
  | [], _ => by constructor <;> intro h <;> cases h
  | _ :: _, 0 => ⟨fun _ => Nat.zero_lt_succ _, fun _ => rfl⟩
  | _ :: rest, i + 1 => by
    constructor
    · intro h
      exact Nat.succ_lt_succ ((specArrayGet_isSome_iff rest i).mp h)
    · intro h
      exact (specArrayGet_isSome_iff rest i).mpr (Nat.lt_of_succ_lt_succ h)

/-- Out-of-bounds `specArrayGet` returns `none`. -/
theorem specArrayGet_none_of_ge {α : Type} :
    ∀ {xs : List α} {i : Nat}, xs.length ≤ i → specArrayGet xs i = none
  | [], _, _ => rfl
  | _ :: _, 0, h => by cases h
  | _ :: rest, i + 1, h =>
    specArrayGet_none_of_ge (xs := rest) (Nat.le_of_succ_le_succ h)

/-- `specArrayFirst xs` equals `specArrayGet xs 0`. -/
theorem specArrayFirst_eq_get_zero {α : Type} (xs : List α) :
    specArrayFirst xs = specArrayGet xs 0 := by
  cases xs <;> rfl

/-- `specArrayLast (x :: xs)` equals `specArrayGet (x :: xs) xs.length`. -/
theorem specArrayLast_eq_get_pred {α : Type} :
    ∀ (x : α) (xs : List α),
      specArrayLast (x :: xs) = specArrayGet (x :: xs) xs.length
  | _, [] => rfl
  | _, y :: ys => specArrayLast_eq_get_pred y ys

/-- `specArrayZipWith` has length `Nat.min xs.length ys.length`. -/
theorem specArrayZipWith_length {α β γ : Type} (f : α → β → γ) :
    ∀ (xs : List α) (ys : List β),
      (specArrayZipWith f xs ys).length = Nat.min xs.length ys.length
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    change (specArrayZipWith f xs ys).length + 1 =
      Nat.min (xs.length + 1) (ys.length + 1)
    rw [specArrayZipWith_length f xs ys]
    cases hBle : Nat.ble xs.length ys.length with
    | true =>
      have hLe : xs.length ≤ ys.length :=
        (nat_ble_iff xs.length ys.length).mp hBle
      have hLe' : xs.length + 1 ≤ ys.length + 1 := Nat.succ_le_succ hLe
      have h1 : Nat.min xs.length ys.length = xs.length := by
        change (if xs.length ≤ ys.length then xs.length else ys.length) = _
        rw [ite_true_of hLe]
      have h2 : Nat.min (xs.length + 1) (ys.length + 1) = xs.length + 1 := by
        change (if xs.length + 1 ≤ ys.length + 1 then xs.length + 1
          else ys.length + 1) = _
        rw [ite_true_of hLe']
      rw [h1, h2]
    | false =>
      have hNot : ¬ xs.length ≤ ys.length := by
        intro hLe
        have hb : Nat.ble xs.length ys.length = true :=
          Nat.ble_eq_true_of_le hLe
        rw [hBle] at hb
        cases hb
      have hNot' : ¬ xs.length + 1 ≤ ys.length + 1 := fun h =>
        hNot (Nat.le_of_succ_le_succ h)
      have h1 : Nat.min xs.length ys.length = ys.length := by
        change (if xs.length ≤ ys.length then xs.length else ys.length) = _
        rw [ite_false_of hNot]
      have h2 : Nat.min (xs.length + 1) (ys.length + 1) = ys.length + 1 := by
        change (if xs.length + 1 ≤ ys.length + 1 then xs.length + 1
          else ys.length + 1) = _
        rw [ite_false_of hNot']
      rw [h1, h2]

/-- `specArrayEq` is reflexive whenever `eq` is reflexive. -/
theorem specArrayEq_refl {α : Type} {eq : α → α → Bool}
    (hRefl : ∀ x, eq x x = true) :
    ∀ (xs : List α), specArrayEq eq xs xs = true
  | [] => rfl
  | x :: rest => by
    change eq x x && specArrayEq eq rest rest = true
    rw [hRefl x, specArrayEq_refl hRefl rest]
    rfl

/-- `specArrayEq` is symmetric whenever `eq` is symmetric. -/
theorem specArrayEq_symm {α : Type} {eq : α → α → Bool}
    (hSymm : ∀ x y, eq x y = eq y x) :
    ∀ (xs ys : List α), specArrayEq eq xs ys = specArrayEq eq ys xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by
    change (eq x y && specArrayEq eq xs ys) =
      (eq y x && specArrayEq eq ys xs)
    rw [hSymm x y, specArrayEq_symm hSymm xs ys]

/-- Arrays of unequal length cannot be `specArrayEq`. -/
theorem specArrayEq_length_ne_false {α : Type} (eq : α → α → Bool) :
    ∀ {xs ys : List α}, xs.length ≠ ys.length → specArrayEq eq xs ys = false
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    have hSub : xs.length ≠ ys.length := fun hEq =>
      h (congrArg Nat.succ hEq)
    change (eq _ _ && specArrayEq eq xs ys) = false
    rw [specArrayEq_length_ne_false eq hSub, Bool.and_false]

/-- Comparing `specArrayRepeat n x` against itself returns `true` when `eq` is
reflexive (`∀ a, eq a a = true`). -/
theorem specArrayEq_repeat_self {α : Type} {eq : α → α → Bool}
    (hRefl : ∀ a, eq a a = true) (n : Nat) (x : α) :
    specArrayEq eq (specArrayRepeat n x) (specArrayRepeat n x) = true :=
  specArrayEq_refl hRefl (specArrayRepeat n x)

/-- `specArrayNe` is exact boolean negation of `specArrayEq`. -/
theorem specArrayNe_eq_not_eq {α : Type} (eq : α → α → Bool)
    (xs ys : List α) :
    specArrayNe eq xs ys = !specArrayEq eq xs ys :=
  rfl

/-- Containment on `specArrayRepeat n x` holds when `0 < n` and `eq x y = true`.
-/
theorem specArrayContains_repeat_true {α : Type} {eq : α → α → Bool}
    {n : Nat} {x y : α} (hPos : 0 < n) (hEq : eq x y = true) :
    specArrayContains eq (specArrayRepeat n x) y = true := by
  cases n with
  | zero => cases hPos
  | succ k =>
    change (eq x y || specArrayContains eq (specArrayRepeat k x) y) = true
    rw [hEq]
    rfl

/-! ## Trusted `CoreContracts` & `CoreDispatchV2` Bridges -/

/-- `checkValUniformV2` holds on every element of `List.replicate n v` when it
holds on `v`. -/
theorem checkValUniformV2_replicate {check : Val → Bool} {v : Val}
    (hV : check v = true) :
    ∀ (n : Nat), checkValUniformV2 check (List.replicate n v) = true
  | 0 => rfl
  | k + 1 => by
    change (check v && checkValUniformV2 check (List.replicate k v)) = true
    rw [hV, checkValUniformV2_replicate hV k]
    rfl

/-- Helper converting a list of `UInt8` into Profile v2 `.scalar` values. -/
@[expose] noncomputable def u8ValsOfList (bs : List UInt8) : List Val :=
  bs.map (fun b => Val.scalar (mkUint .i8 b.toNat))

/-- Every element of `u8ValsOfList bs` passes `checkValUniformV2` at `u8`. -/
theorem checkValUniformV2_u8ValsOfList :
    ∀ (bs : List UInt8),
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
        (u8ValsOfList bs) = true
  | [] => rfl
  | b :: rest => by
    change (checkValV2 (.scalar (mkUint .i8 b.toNat)) (.int .i8 false) &&
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
        (u8ValsOfList rest)) = true
    rw [checkValV2_mkUint .i8 b.toNat, checkValUniformV2_u8ValsOfList rest]
    rfl

/-- `(u8ValsOfList bs).length = bs.length`. -/
theorem u8ValsOfList_length :
    ∀ (bs : List UInt8), (u8ValsOfList bs).length = bs.length
  | [] => rfl
  | _ :: rest => by
    change (u8ValsOfList rest).length + 1 = rest.length + 1
    rw [u8ValsOfList_length rest]

private theorem nat_beq_refl (n : Nat) : Nat.beq n n = true :=
  (nat_beq_iff n n).mpr rfl

/-- Well-formedness `checkValV2` on `.array (u8ValsOfList bs) bs.length`. -/
theorem checkValV2_array_u8ValsOfList (bs : List UInt8) (len : Nat)
    (hLen : bs.length = len) :
    checkValV2 (.array (u8ValsOfList bs)) (.array (.int .i8 false) len) = true := by
  unfold checkValV2
  rw [u8ValsOfList_length bs, hLen, nat_beq_refl len,
    checkValUniformV2_u8ValsOfList bs]
  rfl

/-- `Int.ofNat m == Int.ofNat n` equals `Nat.beq m n`. -/
private theorem int_ofNat_beq_eq_nat_beq (m n : Nat) :
    (Int.ofNat m == Int.ofNat n) = Nat.beq m n := by
  cases h : (Int.ofNat m == Int.ofNat n) with
  | true =>
    have hInt : Int.ofNat m = Int.ofNat n := eq_of_beq h
    injection hInt with hNat
    subst hNat
    rw [nat_beq_refl m]
  | false =>
    cases hNat : Nat.beq m n with
    | false => rfl
    | true =>
      have hEq : m = n := (nat_beq_iff m n).mp hNat
      subst hEq
      have hRefl : (Int.ofNat m == Int.ofNat m) = true := beq_self_eq_true _
      rw [hRefl] at h
      cases h

/-- `arrayValEqV2` on two `u8` scalar values reduces to `Nat.beq a.toNat
b.toNat`. -/
theorem arrayValEqV2_u8 (a b : UInt8) :
    arrayValEqV2 (.int .i8 false)
        (.scalar (mkUint .i8 a.toNat)) (.scalar (mkUint .i8 b.toNat)) =
      .ok (Nat.beq a.toNat b.toNat) := by
  have hModA : a.toNat < uintMod .i8 := a.toBitVec.isLt
  have hModB : b.toNat < uintMod .i8 := b.toBitVec.isLt
  have hDecA : decodeScalar (mkUint .i8 a.toNat) = Int.ofNat a.toNat := by
    rw [stdlib_decodeScalar_eq_uintVal rfl, uintVal_mkUint,
      nat_mod_eq_of_lt hModA]
  have hDecB : decodeScalar (mkUint .i8 b.toNat) = Int.ofNat b.toNat := by
    rw [stdlib_decodeScalar_eq_uintVal rfl, uintVal_mkUint,
      nat_mod_eq_of_lt hModB]
  have hEv : evalBinOp .eq (.scalar (mkUint .i8 a.toNat))
      (.scalar (mkUint .i8 b.toNat)) =
      .ok (.bool (decodeScalar (mkUint .i8 a.toNat) ==
        decodeScalar (mkUint .i8 b.toNat))) := rfl
  unfold arrayValEqV2
  rw [hEv, hDecA, hDecB, int_ofNat_beq_eq_nat_beq]

/-- Bridge `valEqListWith f (xs.map enc) (ys.map enc)` directly to
`specArrayEq eq xs ys` whenever `f` agrees elementwise with `eq` and
`xs.length = ys.length`. -/
theorem valEqListWith_eq_specArrayEq {α : Type}
    (f : Val → Val → Except FaultKind Bool)
    (eq : α → α → Bool) (enc : α → Val)
    (hElem : ∀ x y, f (enc x) (enc y) = .ok (eq x y)) :
    ∀ (xs ys : List α),
      xs.length = ys.length →
      valEqListWith f (xs.map enc) (ys.map enc) = .ok (specArrayEq eq xs ys)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, hLen => by
    have hRestLen : xs.length = ys.length := Nat.succ.inj hLen
    change (match f (enc x) (enc y) with
      | Except.ok true => valEqListWith f (xs.map enc) (ys.map enc)
      | Except.ok false => Except.ok false
      | Except.error k => Except.error k) =
      Except.ok (eq x y && specArrayEq eq xs ys)
    rw [hElem x y]
    cases eq x y with
    | true =>
      exact valEqListWith_eq_specArrayEq f eq enc hElem xs ys hRestLen
    | false => rfl

private theorem mirTy_array_beq_refl {elem : MirTy}
    (hElem : MirTy.beq elem elem = true) (len : Nat) :
    MirTy.beq (.array elem len) (.array elem len) = true := by
  unfold MirTy.beq
  rw [hElem, nat_beq_refl len]
  rfl

/-- General characterization of trusted `CoreCallOp.arrayEq`: given valid array
references whose loaded elements match `vs1`, `vs2` and whose structural
comparison returns `b`, `execCoreCallOp m (.arrayEq elem len)` returns
`.ok (.bool b)`. -/
theorem coreCall_arrayEq_eq_valEqListWith {m : MemoryState}
    {m1 m2 : Mutability} {elem : MirTy} {len : Nat} {p1 p2 : PtrVal}
    {vs1 vs2 : List Val} {b : Bool}
    (hSupp : isArrayEqElemSupported elem = true)
    (hElemEq : MirTy.beq elem elem = true)
    (hRef1 : refValidInMem m m1 (.array elem len) (.ptr p1) = .ok ())
    (hRef2 : refValidInMem m m2 (.array elem len) (.ptr p2) = .ok ())
    (hLoad1 : (match p1.allocId with
      | none =>
        match decodeValV2 profileV2TargetEndian (.array elem len) [] with
        | Except.ok (some (.array vs)) => Except.ok vs
        | Except.ok _ => Except.error FaultKind.unsupported
        | Except.error k => Except.error k
      | some aid =>
        match loadIndirectV2 m (.array elem len) ⟨aid, p1.offsetBytes.toNat⟩ with
        | Except.ok (some (.array vs)) => Except.ok vs
        | Except.ok none => Except.error FaultKind.undefined
        | Except.ok (some _) => Except.error FaultKind.unsupported
        | Except.error k => Except.error k) = .ok vs1)
    (hLoad2 : (match p2.allocId with
      | none =>
        match decodeValV2 profileV2TargetEndian (.array elem len) [] with
        | Except.ok (some (.array vs)) => Except.ok vs
        | Except.ok _ => Except.error FaultKind.unsupported
        | Except.error k => Except.error k
      | some aid =>
        match loadIndirectV2 m (.array elem len) ⟨aid, p2.offsetBytes.toNat⟩ with
        | Except.ok (some (.array vs)) => Except.ok vs
        | Except.ok none => Except.error FaultKind.undefined
        | Except.ok (some _) => Except.error FaultKind.unsupported
        | Except.error k => Except.error k) = .ok vs2)
    (hCmp : valEqListWith (arrayValEqV2 elem) vs1 vs2 = .ok b) :
    execCoreCallOp m (.arrayEq elem len)
        [(.ref m1 (.array elem len), .ptr p1),
         (.ref m2 (.array elem len), .ptr p2)] .bool =
      .ok (.bool b) := by
  unfold execCoreCallOp
  dsimp only
  rw [hElemEq, nat_beq_refl len, hSupp]
  change (if (!true || !true || !true || !true || !true || !true) = true then
      Except.error FaultKind.unsupported
    else match refValidInMem m m1 (.array elem len) (.ptr p1),
        refValidInMem m m2 (.array elem len) (.ptr p2) with
      | _, _ => _) = _
  rw [ite_false_of (fun hc => by cases hc)]
  rw [hRef1, hRef2]
  dsimp only
  cases hAid1 : p1.allocId with
  | none =>
    dsimp only
    rw [hAid1] at hLoad1
    dsimp only at hLoad1
    cases hDec1 : decodeValV2 profileV2TargetEndian (.array elem len) [] with
    | error k => rw [hDec1] at hLoad1; cases hLoad1
    | ok opt1 =>
      rw [hDec1] at hLoad1
      cases opt1 with
      | none => cases hLoad1
      | some v1 =>
        cases v1 with
        | array elems1 =>
          dsimp only
          dsimp only at hLoad1
          injection hLoad1 with hVs1
          subst hVs1
          cases hAid2 : p2.allocId with
          | none =>
            dsimp only
            rw [hAid2] at hLoad2
            dsimp only at hLoad2
            cases hDec2 : decodeValV2 profileV2TargetEndian (.array elem len) [] with
            | error k => rw [hDec2] at hLoad2; cases hLoad2
            | ok opt2 =>
              rw [hDec2] at hLoad2
              cases opt2 with
              | none => cases hLoad2
              | some v2 =>
                cases v2 with
                | array elems2 =>
                  dsimp only at hLoad2
                  injection hLoad2 with hVs2
                  subst hVs2
                  have hSame : Except.ok (some (Val.array elems2)) =
                      Except.ok (some (Val.array elems1)) :=
                    hDec2.symm.trans hDec1
                  injection hSame with hOpt
                  injection hOpt with hVal
                  injection hVal with hEl
                  subst hEl
                  rw [hCmp]
                | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
                | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _ | rangeTo _
                | rangeFrom _ | range _ _ | optionVal _ | tuple _
                | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hLoad2
          | some aid2 =>
            dsimp only
            rw [hAid2] at hLoad2
            dsimp only at hLoad2
            cases hLi2 : loadIndirectV2 m (.array elem len)
                ⟨aid2, p2.offsetBytes.toNat⟩ with
            | error k => rw [hLi2] at hLoad2; cases hLoad2
            | ok opt2 =>
              rw [hLi2] at hLoad2
              cases opt2 with
              | none => cases hLoad2
              | some v2 =>
                cases v2 with
                | array elems2 =>
                  dsimp only
                  dsimp only at hLoad2
                  injection hLoad2 with hVs2
                  subst hVs2
                  rw [hCmp]
                | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
                | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _ | rangeTo _
                | rangeFrom _ | range _ _ | optionVal _ | tuple _
                | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hLoad2
        | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
        | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _ | rangeTo _
        | rangeFrom _ | range _ _ | optionVal _ | tuple _
        | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hLoad1
  | some aid1 =>
    dsimp only
    rw [hAid1] at hLoad1
    dsimp only at hLoad1
    cases hLi1 : loadIndirectV2 m (.array elem len)
        ⟨aid1, p1.offsetBytes.toNat⟩ with
    | error k => rw [hLi1] at hLoad1; cases hLoad1
    | ok opt1 =>
      rw [hLi1] at hLoad1
      cases opt1 with
      | none => cases hLoad1
      | some v1 =>
        cases v1 with
        | array elems1 =>
          dsimp only
          dsimp only at hLoad1
          injection hLoad1 with hVs1
          subst hVs1
          cases hAid2 : p2.allocId with
          | none =>
            dsimp only
            rw [hAid2] at hLoad2
            dsimp only at hLoad2
            cases hDec2 : decodeValV2 profileV2TargetEndian (.array elem len) [] with
            | error k => rw [hDec2] at hLoad2; cases hLoad2
            | ok opt2 =>
              rw [hDec2] at hLoad2
              cases opt2 with
              | none => cases hLoad2
              | some v2 =>
                cases v2 with
                | array elems2 =>
                  dsimp only
                  dsimp only at hLoad2
                  injection hLoad2 with hVs2
                  subst hVs2
                  rw [hCmp]
                | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
                | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _ | rangeTo _
                | rangeFrom _ | range _ _ | optionVal _ | tuple _
                | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hLoad2
          | some aid2 =>
            dsimp only
            rw [hAid2] at hLoad2
            dsimp only at hLoad2
            cases hLi2 : loadIndirectV2 m (.array elem len)
                ⟨aid2, p2.offsetBytes.toNat⟩ with
            | error k => rw [hLi2] at hLoad2; cases hLoad2
            | ok opt2 =>
              rw [hLi2] at hLoad2
              cases opt2 with
              | none => cases hLoad2
              | some v2 =>
                cases v2 with
                | array elems2 =>
                  dsimp only
                  dsimp only at hLoad2
                  injection hLoad2 with hVs2
                  subst hVs2
                  rw [hCmp]
                | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
                | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _ | rangeTo _
                | rangeFrom _ | range _ _ | optionVal _ | tuple _
                | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hLoad2
        | scalar _ | bool _ | char _ | ordering _ | unit | enumVal _ _
        | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _ | rangeTo _
        | rangeFrom _ | range _ _ | optionVal _ | tuple _
        | adtVal _ _ | dynPtr _ _ | dynMeta _ | bytes _ => cases hLoad1

/-- Bridge connecting trusted `CoreCallOp.arrayEq` on `[u8; len]` pointers
loaded as `bs1, bs2 : List UInt8` directly to `specArrayEq`. -/
theorem coreCall_arrayEq_u8_eq_spec {m : MemoryState} {m1 m2 : Mutability}
    {len : Nat} {p1 p2 : PtrVal} {bs1 bs2 : List UInt8}
    (hLen1 : bs1.length = len) (hLen2 : bs2.length = len)
    (hRef1 : refValidInMem m m1 (.array (.int .i8 false) len) (.ptr p1) =
      .ok ())
    (hRef2 : refValidInMem m m2 (.array (.int .i8 false) len) (.ptr p2) =
      .ok ())
    (hLoad1 : (match p1.allocId with
      | none =>
        match decodeValV2 profileV2TargetEndian (.array (.int .i8 false) len)
            [] with
        | Except.ok (some (.array vs)) => Except.ok vs
        | Except.ok _ => Except.error FaultKind.unsupported
        | Except.error k => Except.error k
      | some aid =>
        match loadIndirectV2 m (.array (.int .i8 false) len)
            ⟨aid, p1.offsetBytes.toNat⟩ with
        | Except.ok (some (.array vs)) => Except.ok vs
        | Except.ok none => Except.error FaultKind.undefined
        | Except.ok (some _) => Except.error FaultKind.unsupported
        | Except.error k => Except.error k) = .ok (u8ValsOfList bs1))
    (hLoad2 : (match p2.allocId with
      | none =>
        match decodeValV2 profileV2TargetEndian (.array (.int .i8 false) len)
            [] with
        | Except.ok (some (.array vs)) => Except.ok vs
        | Except.ok _ => Except.error FaultKind.unsupported
        | Except.error k => Except.error k
      | some aid =>
        match loadIndirectV2 m (.array (.int .i8 false) len)
            ⟨aid, p2.offsetBytes.toNat⟩ with
        | Except.ok (some (.array vs)) => Except.ok vs
        | Except.ok none => Except.error FaultKind.undefined
        | Except.ok (some _) => Except.error FaultKind.unsupported
        | Except.error k => Except.error k) = .ok (u8ValsOfList bs2)) :
    execCoreCallOp m (.arrayEq (.int .i8 false) len)
        [(.ref m1 (.array (.int .i8 false) len), .ptr p1),
         (.ref m2 (.array (.int .i8 false) len), .ptr p2)] .bool =
      .ok (.bool (specArrayEq (fun a b => Nat.beq a.toNat b.toNat) bs1 bs2)) := by
  have hCmp := valEqListWith_eq_specArrayEq
    (α := UInt8)
    (arrayValEqV2 (.int .i8 false)) (fun a b => Nat.beq a.toNat b.toNat)
    (fun b => Val.scalar (mkUint .i8 b.toNat)) arrayValEqV2_u8 bs1 bs2
    (hLen1.trans hLen2.symm)
  exact coreCall_arrayEq_eq_valEqListWith rfl rfl hRef1 hRef2 hLoad1 hLoad2 hCmp

/-- General characterization of trusted `CoreCallOp.partialEqNe` on
`[elem; len]` returning `!b` when `arrayValEqV2 (.array elem len)` returns `b`.
-/
theorem coreCall_partialEqNe_array_eq_not {m : MemoryState}
    {m1 m2 : Mutability} {elem : MirTy} {len : Nat} {p1 p2 : PtrVal}
    {v1 v2 : Val} {b : Bool}
    (hSupp : isArrayEqElemSupported elem = true)
    (hElemEq : MirTy.beq elem elem = true)
    (hRef1 : refValidInMem m m1 (.array elem len) (.ptr p1) = .ok ())
    (hRef2 : refValidInMem m m2 (.array elem len) (.ptr p2) = .ok ())
    (hLoad1 : loadRefPointeeV2 m (.array elem len) p1 = .ok v1)
    (hLoad2 : loadRefPointeeV2 m (.array elem len) p2 = .ok v2)
    (hCmp : arrayValEqV2 (.array elem len) v1 v2 = .ok b) :
    execCoreCallOp m (.partialEqNe (.array elem len))
        [(.ref m1 (.array elem len), .ptr p1),
         (.ref m2 (.array elem len), .ptr p2)] .bool =
      .ok (.bool (!b)) := by
  have hArrEq := mirTy_array_beq_refl hElemEq len
  unfold execCoreCallOp
  dsimp only
  rw [hArrEq]
  change (if (!true || !true || !true ||
        !isArrayEqElemSupported (.array elem len)) = true then
      Except.error FaultKind.unsupported
    else match refValidInMem m m1 (.array elem len) (.ptr p1),
        refValidInMem m m2 (.array elem len) (.ptr p2) with
      | _, _ => _) = _
  have hArrSupp : isArrayEqElemSupported (.array elem len) = true := hSupp
  rw [hArrSupp]
  rw [ite_false_of (fun hc => by cases hc)]
  rw [hRef1, hRef2]
  dsimp only
  rw [hLoad1, hLoad2]
  dsimp only
  rw [hCmp]

/-- Bridge connecting `CoreCallOp.partialEqNe` on `[u8; len]` pointers loaded
as `bs1, bs2 : List UInt8` directly to `specArrayNe`. -/
theorem coreCall_partialEqNe_u8_array_eq_spec {m : MemoryState}
    {m1 m2 : Mutability} {len : Nat} {p1 p2 : PtrVal} {bs1 bs2 : List UInt8}
    (hLen1 : bs1.length = len) (hLen2 : bs2.length = len)
    (hRef1 : refValidInMem m m1 (.array (.int .i8 false) len) (.ptr p1) =
      .ok ())
    (hRef2 : refValidInMem m m2 (.array (.int .i8 false) len) (.ptr p2) =
      .ok ())
    (hLoad1 : loadRefPointeeV2 m (.array (.int .i8 false) len) p1 =
      .ok (.array (u8ValsOfList bs1)))
    (hLoad2 : loadRefPointeeV2 m (.array (.int .i8 false) len) p2 =
      .ok (.array (u8ValsOfList bs2))) :
    execCoreCallOp m (.partialEqNe (.array (.int .i8 false) len))
        [(.ref m1 (.array (.int .i8 false) len), .ptr p1),
         (.ref m2 (.array (.int .i8 false) len), .ptr p2)] .bool =
      .ok (.bool (specArrayNe (fun a b => Nat.beq a.toNat b.toNat) bs1 bs2)) := by
  have hCmp : arrayValEqV2 (.array (.int .i8 false) len)
      (.array (u8ValsOfList bs1)) (.array (u8ValsOfList bs2)) =
      .ok (specArrayEq (fun a b => Nat.beq a.toNat b.toNat) bs1 bs2) :=
    valEqListWith_eq_specArrayEq (α := UInt8)
      (arrayValEqV2 (.int .i8 false))
      (fun a b => Nat.beq a.toNat b.toNat)
      (fun b => Val.scalar (mkUint .i8 b.toNat)) arrayValEqV2_u8 bs1 bs2
      (hLen1.trans hLen2.symm)
  exact coreCall_partialEqNe_array_eq_not rfl rfl hRef1 hRef2 hLoad1 hLoad2 hCmp

/-- Characterization of trusted `CoreCallOp.memSizeOf` on `[u8; len]`: returns
`len : usize` whenever `len < isizeMaxBytes`. -/
theorem coreCall_memSizeOf_array_u8 {m : MemoryState} (len : Nat)
    (hFit : len < isizeMaxBytes) :
    execCoreCallOp m (.memSizeOf (.array (.int .i8 false) len)) []
        (.int .isize false) =
      .ok (.scalar (mkUint .isize len)) := by
  change (if (!Nat.blt (len * 1) isizeMaxBytes) = true then
      Except.error FaultKind.unsupported
    else Except.ok (Val.scalar ⟨.isize, false,
      truncateBits .isize (BitVec.ofNat 128 (len * 1))⟩)) = _
  rw [Nat.mul_one, (nat_blt_iff len isizeMaxBytes).mpr hFit]
  rfl

/-! ## Zero-`CoreCallOp` Profile v2 Operational MIR Models -/

private theorem refsValidInMemArray_u8 (m : MemoryState) :
    ∀ (vs : List Val),
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false)) vs = true →
      refsValidInMemArray m (.int .i8 false) vs = true
  | [], _ => rfl
  | v :: vs, h => by
    change (checkValV2 v (.int .i8 false) &&
      checkValUniformV2 (fun x => checkValV2 x (.int .i8 false)) vs) = true at h
    have hV : checkValV2 v (.int .i8 false) = true := by
      cases hc : checkValV2 v (.int .i8 false) with
      | true => rfl
      | false => rw [hc] at h; cases h
    have hVs : checkValUniformV2 (fun x => checkValV2 x (.int .i8 false)) vs =
        true := by
      rw [hV] at h; exact h
    let ⟨sv, hEq, _⟩ := checkValV2_int_is_scalar hV
    subst hEq
    change (true && refsValidInMemArray m (.int .i8 false) vs) = true
    exact refsValidInMemArray_u8 m vs hVs

private theorem refAllocIdsArray_u8 :
    ∀ (vs : List Val),
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false)) vs = true →
      refAllocIdsArray (.int .i8 false) vs = []
  | [], _ => rfl
  | v :: vs, h => by
    change (checkValV2 v (.int .i8 false) &&
      checkValUniformV2 (fun x => checkValV2 x (.int .i8 false)) vs) = true at h
    have hV : checkValV2 v (.int .i8 false) = true := by
      cases hc : checkValV2 v (.int .i8 false) with
      | true => rfl
      | false => rw [hc] at h; cases h
    have hVs : checkValUniformV2 (fun x => checkValV2 x (.int .i8 false)) vs =
        true := by
      rw [hV] at h; exact h
    let ⟨sv, hEq, _⟩ := checkValV2_int_is_scalar hV
    subst hEq
    change [] ++ refAllocIdsArray (.int .i8 false) vs = []
    exact refAllocIdsArray_u8 vs hVs

private theorem refAccessSpansArray_u8 :
    ∀ (vs : List Val),
      checkValUniformV2 (fun v => checkValV2 v (.int .i8 false)) vs = true →
      refAccessSpansArray (.int .i8 false) vs = []
  | [], _ => rfl
  | v :: vs, h => by
    change (checkValV2 v (.int .i8 false) &&
      checkValUniformV2 (fun x => checkValV2 x (.int .i8 false)) vs) = true at h
    have hV : checkValV2 v (.int .i8 false) = true := by
      cases hc : checkValV2 v (.int .i8 false) with
      | true => rfl
      | false => rw [hc] at h; cases h
    have hVs : checkValUniformV2 (fun x => checkValV2 x (.int .i8 false)) vs =
        true := by
      rw [hV] at h; exact h
    let ⟨sv, hEq, _⟩ := checkValV2_int_is_scalar hV
    subst hEq
    change [] ++ refAccessSpansArray (.int .i8 false) vs = []
    exact refAccessSpansArray_u8 vs hVs

/-- Profile v2 operational MIR model for `[byte; len]` (`Rvalue.repeat_`). -/
@[expose] noncomputable def arrayRepeatU8Body (len : Nat) (byte : UInt8) :
    Body := {
  identity := "anneal::stdlib_model::array::repeat_u8"
  argumentCount := 0
  locals := [.array (.int .i8 false) len]
  basicBlocks := [{
    statements := [
      .assign ⟨0, []⟩
        (.repeat_
          (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 byte.toNat)⟩)
          (.int .i8 false) len)
    ]
    terminator := .return_
  }]
}

/-- `arrayRepeatU8Body len byte` executes cleanly in Profile v2, returning
`.array (specArrayRepeat len (.scalar (mkUint .i8 byte.toNat)))`. -/
theorem arrayRepeatU8_exec (cm : CallerMemory) (len : Nat) (byte : UInt8)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 (arrayRepeatU8Body len byte)
      { args := [], callerMem := cm }
      (.array (specArrayRepeat len (.scalar (mkUint .i8 byte.toNat)))) := by
  have hInit : initStateV2 (stdlibProg (arrayRepeatU8Body len byte))
      { args := [], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let u8v : Val := .scalar (mkUint .i8 byte.toNat)
  have hU8Chk : checkValV2 u8v (.int .i8 false) = true :=
    checkValV2_mkUint .i8 byte.toNat
  have hUnif : checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
      (specArrayRepeat len u8v) = true :=
    checkValUniformV2_replicate hU8Chk len
  have hRepChk : checkValV2 (.array (specArrayRepeat len u8v))
      (.array (.int .i8 false) len) = true := by
    unfold checkValV2
    rw [specArrayRepeat_length len u8v, nat_beq_refl len, hUnif]
    rfl
  have hTr : truncateBits .i8 (BitVec.ofNat 128 byte.toNat) =
      BitVec.ofNat 128 byte.toNat :=
    stdlib_truncateBits_ofNat_of_lt byte.toBitVec.isLt
  have hBne : (truncateBits .i8 (BitVec.ofNat 128 byte.toNat) !=
      BitVec.ofNat 128 byte.toNat) = false := by
    rw [hTr]; unfold bne; rw [beq_self_eq_true]; rfl
  have hOp : evalOperandToSlotV2 [.array (.int .i8 false) len]
      [.immediate none] (entryMemoryWithCaller cm)
      (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 byte.toNat)⟩) =
      .ok (.int .i8 false, some u8v, [.immediate none],
        entryMemoryWithCaller cm) := by
    unfold evalOperandToSlotV2 evalConstLit
    dsimp only
    rw [hBne, ite_false_of (fun hc => by cases hc)]
    unfold u8v mkUint
    rw [hTr]
  have hRv : evalRvalueV2 [.array (.int .i8 false) len]
      [.immediate none] (entryMemoryWithCaller cm)
      (.array (.int .i8 false) len)
      (.repeat_
        (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 byte.toNat)⟩)
        (.int .i8 false) len) =
      .ok (.array (specArrayRepeat len u8v), [.immediate none],
        entryMemoryWithCaller cm) := by
    unfold evalRvalueV2
    dsimp only
    rw [mirTy_int_beq_refl .i8 false, nat_beq_refl len,
      ite_false_of (fun hc => by cases hc)]
    dsimp only [specArrayRepeat]
    rw [hOp]
    dsimp only
    rw [mirTy_int_beq_refl .i8 false, hU8Chk]
    rfl
  have hHaz : checkAssignCopyHazardV2 [.array (.int .i8 false) len]
      [.immediate none] (entryMemoryWithCaller cm) (.local 0)
      (.array (.int .i8 false) len)
      (.repeat_
        (.constant ⟨.int .i8 false, .scalar (BitVec.ofNat 128 byte.toNat)⟩)
        (.int .i8 false) len) = .ok () := by
    unfold checkAssignCopyHazardV2
    dsimp only
    rw [show (!isMemoryCopyReprTyV2 (.int .i8 false)) = true from rfl, Bool.or_true]
    rfl
  have hStay : refsStayInCallerMem cm (.array (.int .i8 false) len)
      (.array (specArrayRepeat len u8v)) = true := by
    unfold refsStayInCallerMem refAllocIds
    rw [refAllocIdsArray_u8 _ hUnif]
    rfl
  have hValid : refsValidInMem (entryMemoryWithCaller cm)
      (.array (.int .i8 false) len)
      (.array (specArrayRepeat len u8v)) = true := by
    unfold refsValidInMem
    exact refsValidInMemArray_u8 _ _ hUnif
  have hDisj : spansPairwiseDisjoint (valueAccessSpans (entryMemoryWithCaller cm)
      (.array (.int .i8 false) len)
      (.array (specArrayRepeat len u8v))) = true := by
    change spansPairwiseDisjoint
      (refAccessSpans (.array (.int .i8 false) len)
        (.array (specArrayRepeat len u8v))) = true
    unfold refAccessSpans
    rw [refAccessSpansArray_u8 _ hUnif]
    rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step
      (s' := stdlibState cm 0 1 [.immediate (some (.array (specArrayRepeat len u8v)))])
  · exact stdlib_assign_local_ok rfl rfl rfl hRv
      (stdlib_writePlaceDestV2_local_imm hRepChk rfl rfl) hHaz
  apply runsV2_done
      (out := .returned ⟨.array (specArrayRepeat len u8v), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl hStay hValid hDisj
      rfl
  · rfl

/-- Profile v2 operational MIR model building `[u8; 2]` from `(a, b : u8)` via
`Rvalue.aggregateArray`. -/
@[expose] noncomputable def arrayFromPairU8Body : Body := {
  identity := "anneal::stdlib_model::array::from_pair_u8"
  argumentCount := 2
  locals := [.array (.int .i8 false) 2, .int .i8 false, .int .i8 false]
  basicBlocks := [{
    statements := [
      .assign ⟨0, []⟩
        (.aggregateArray (.int .i8 false) [.copy ⟨1, []⟩, .copy ⟨2, []⟩])
    ]
    terminator := .return_
  }]
}

/-- `arrayFromPairU8Body` executes cleanly in Profile v2, returning `[a, b]`. -/
theorem arrayFromPairU8_exec (cm : CallerMemory) (a b : ScalarVal)
    (hCM : validCallerMemory cm = true)
    (hA : checkVal (.scalar a) (.int .i8 false) = true)
    (hB : checkVal (.scalar b) (.int .i8 false) = true) :
    PureStdlibResultV2 arrayFromPairU8Body
      { args := [.scalar a, .scalar b], callerMem := cm }
      (.array [.scalar a, .scalar b]) := by
  have hArgs : checkArgsMatchV2 [.scalar a, .scalar b]
      [.int .i8 false, .int .i8 false] = true := by
    change (checkVal (.scalar a) (.int .i8 false) &&
      (checkVal (.scalar b) (.int .i8 false) && true)) = true
    rw [hA, hB]
    rfl
  have hInit : initStateV2 (stdlibProg arrayFromPairU8Body)
      { args := [.scalar a, .scalar b], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hArgs rfl rfl rfl rfl rfl
  have hArrChk : checkValV2 (.array [.scalar a, .scalar b])
      (.array (.int .i8 false) 2) = true := by
    change (Nat.beq 2 2 && (checkVal (.scalar a) (.int .i8 false) &&
      (checkVal (.scalar b) (.int .i8 false) && true))) = true
    rw [hA, hB]
    rfl
  have hRv : evalRvalueV2
      [.array (.int .i8 false) 2, .int .i8 false, .int .i8 false]
      [.immediate none, .immediate (some (.scalar a)),
       .immediate (some (.scalar b))]
      (entryMemoryWithCaller cm)
      (.array (.int .i8 false) 2)
      (.aggregateArray (.int .i8 false) [.copy ⟨1, []⟩, .copy ⟨2, []⟩]) =
      .ok (.array [.scalar a, .scalar b],
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))],
        entryMemoryWithCaller cm) := by
    have hOps : evalArgOperandsV2
        [.array (.int .i8 false) 2, .int .i8 false, .int .i8 false]
        [.immediate none, .immediate (some (.scalar a)),
         .immediate (some (.scalar b))]
        (entryMemoryWithCaller cm) [.copy ⟨1, []⟩, .copy ⟨2, []⟩] =
        .ok ([(.int .i8 false, .scalar a), (.int .i8 false, .scalar b)],
          [.immediate none, .immediate (some (.scalar a)),
           .immediate (some (.scalar b))],
          entryMemoryWithCaller cm) := rfl
    unfold evalRvalueV2
    dsimp only
    rw [mirTy_int_beq_refl .i8 false, ite_false_of (fun hc => by cases hc),
      hOps]
    dsimp only
    have hChkFalse : (!checkValUniformV2
        (fun v => checkValV2 v (.int .i8 false))
        (argValues [(.int .i8 false, .scalar a),
          (.int .i8 false, .scalar b)])) = false := by
      change (!(checkVal (.scalar a) (.int .i8 false) &&
        (checkVal (.scalar b) (.int .i8 false) && true))) = false
      rw [hA, hB]
      rfl
    rw [ite_false_of (fun hc => by rw [hChkFalse] at hc; cases hc)]
    rfl
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step
      (s' := stdlibState cm 0 1
        [.immediate (some (.array [.scalar a, .scalar b])),
         .immediate (some (.scalar a)),
         .immediate (some (.scalar b))])
  · exact stdlib_assign_local_ok rfl rfl rfl hRv
      (stdlib_writePlaceDestV2_local_imm hArrChk rfl rfl) rfl
  apply runsV2_done
      (out := .returned ⟨.array [.scalar a, .scalar b], cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Profile v2 operational MIR model reading fixed index `off` of `[u8; len]`
via `ProjectionElem.constantIndex`. -/
@[expose] noncomputable def arrayConstIndexU8Body (len off : Nat) : Body := {
  identity := "anneal::stdlib_model::array::const_index_u8"
  argumentCount := 1
  locals := [.int .i8 false, .array (.int .i8 false) len]
  basicBlocks := [{
    statements := [
      .assign ⟨0, []⟩ (.use (.copy ⟨1, [.constantIndex off len false]⟩))
    ]
    terminator := .return_
  }]
}

/-- `arrayConstIndexU8Body len off` executes cleanly on any valid `[u8; len]`
when `off < len`, returning the element `x` at index `off`. -/
theorem arrayConstIndexU8_exec (cm : CallerMemory) (len off : Nat)
    (xs : List Val) (x : Val)
    (hCM : validCallerMemory cm = true)
    (hLen : xs.length = len)
    (hUnif : checkValUniformV2 (fun v => checkValV2 v (.int .i8 false)) xs =
      true)
    (hOff : off < len)
    (hElem : Trusted.MirSemantics.getElem? xs off = some x) :
    PureStdlibResultV2 (arrayConstIndexU8Body len off)
      { args := [.array xs], callerMem := cm } x := by
  have hChkArr : checkValV2 (.array xs) (.array (.int .i8 false) len) = true := by
    unfold checkValV2
    rw [hLen, nat_beq_refl len, hUnif]
    rfl
  have hArgs : checkArgsMatchV2 [.array xs] [.array (.int .i8 false) len] =
      true := by
    unfold checkArgsMatchV2
    rw [hChkArr]
    rfl
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.array (.int .i8 false) len] [.array xs] = true := by
    unfold refsValidInMemList refsValidInMem
    rw [show tyHasHeapHandleV2 (.int .i8 false) = false from rfl,
      ite_bool_false rfl]
    dsimp only
    rw [refsValidInMemArray_u8 _ xs hUnif]
    rfl
  have hDisj : spansPairwiseDisjoint (valueAccessSpansList
      (entryMemoryWithCaller cm) [.array (.int .i8 false) len]
      [.array xs]) = true := by
    change spansPairwiseDisjoint (refAccessSpansList
      [.array (.int .i8 false) len] [.array xs]) = true
    unfold refAccessSpansList refAccessSpans
    rw [refAccessSpansArray_u8 xs hUnif]
    rfl
  have hInit : initStateV2 (stdlibProg (arrayConstIndexU8Body len off))
      { args := [.array xs], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.array xs))]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hArgs hRefs hDisj rfl rfl
      rfl
  have hCIdx : constantIndexOffset len off len false = .ok off := by
    unfold constantIndexOffset
    rw [Nat.ble_eq_true_of_le (Nat.le_refl len),
      (nat_blt_iff off len).mpr hOff]
    rfl
  have hProj : projectValFieldV2 (.array (.int .i8 false) len) (.array xs)
      [.constantIndex off len false] = .ok (.int .i8 false, x) := by
    unfold projectValFieldV2 projectOneElemV2
    dsimp only
    rw [hLen, nat_beq_refl len, ite_false_of (fun hc => by cases hc),
      hCIdx]
    dsimp only
    rw [hElem]
    rfl
  have hOp : evalOperandToSlotV2
      [.int .i8 false, .array (.int .i8 false) len]
      [.immediate none, .immediate (some (.array xs))]
      (entryMemoryWithCaller cm)
      (.copy ⟨1, [.constantIndex off len false]⟩) =
      .ok (.int .i8 false, some x,
        [.immediate none, .immediate (some (.array xs))],
        entryMemoryWithCaller cm) := by
    unfold evalOperandToSlotV2 readPlaceV2
    dsimp only
    change (match resolveIndexProjsV2
        [.int .i8 false, .array (.int .i8 false) len]
        [.immediate none, .immediate (some (.array xs))]
        (entryMemoryWithCaller cm) [.constantIndex off len false] with
      | Except.ok projs' => _
      | Except.error k => Except.error k) = _
    dsimp only [resolveIndexProjsV2, consResolvedProjV2]
    rw [hProj]
    rfl
  have hRv : evalRvalueV2
      [.int .i8 false, .array (.int .i8 false) len]
      [.immediate none, .immediate (some (.array xs))]
      (entryMemoryWithCaller cm)
      (.int .i8 false) (.use (.copy ⟨1, [.constantIndex off len false]⟩)) =
      .ok (x, [.immediate none, .immediate (some (.array xs))],
        entryMemoryWithCaller cm) :=
    stdlib_evalRvalueV2_use_ok hOp rfl
  have hChkX : checkValV2 x (.int .i8 false) = true := by
    have hGo : ∀ (l : List Val) (k : Nat),
        checkValUniformV2 (fun v => checkValV2 v (.int .i8 false)) l = true →
        Trusted.MirSemantics.getElem? l k = some x →
        checkValV2 x (.int .i8 false) = true := by
      intro l k hU hG
      induction l generalizing k with
      | nil => cases k <;> cases hG
      | cons hd tl ih =>
        change (checkValV2 hd (.int .i8 false) &&
          checkValUniformV2 (fun v => checkValV2 v (.int .i8 false)) tl) =
          true at hU
        have hHd : checkValV2 hd (.int .i8 false) = true := by
          cases hc : checkValV2 hd (.int .i8 false) with
          | true => rfl
          | false => rw [hc] at hU; cases hU
        cases k with
        | zero =>
          injection hG with hEq
          subst hEq
          exact hHd
        | succ m =>
          rw [hHd] at hU
          exact ih m hU hG
    exact hGo xs off hUnif hElem
  let ⟨sv, hSvEq, _⟩ := checkValV2_int_is_scalar hChkX
  subst hSvEq
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step
      (s' := stdlibState cm 0 1
        [.immediate (some (.scalar sv)), .immediate (some (.array xs))])
  · exact stdlib_assign_local_ok rfl rfl rfl hRv
      (stdlib_writePlaceDestV2_local_imm hChkX rfl rfl) rfl
  apply runsV2_done
      (out := .returned ⟨.scalar sv, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-- Zero-`CoreCallOp` Profile v2 operational MIR model for `<[u8; 2] as
PartialEq>::eq` using `ProjectionElem.constantIndex`, `BinOp.eq`, and
`SwitchInt`. -/
@[expose] noncomputable def arrayEqPairU8Body : Body := {
  identity := "anneal::stdlib_model::array::eq_pair_u8"
  argumentCount := 2
  locals := [
    .bool,
    .array (.int .i8 false) 2,
    .array (.int .i8 false) 2,
    .int .i8 false,
    .int .i8 false,
    .bool,
    .int .i8 false,
    .int .i8 false
  ]
  basicBlocks := [
    { statements := [
        .assign ⟨3, []⟩ (.use (.copy ⟨1, [.constantIndex 0 2 false]⟩)),
        .assign ⟨4, []⟩ (.use (.copy ⟨2, [.constantIndex 0 2 false]⟩)),
        .assign ⟨5, []⟩ (.binaryOp .eq (.move ⟨3, []⟩) (.move ⟨4, []⟩))
      ]
      terminator := .switchInt (.move ⟨5, []⟩)
        { branches := [(1, 1)], otherwise := 2 } },
    { statements := [
        .assign ⟨6, []⟩ (.use (.copy ⟨1, [.constantIndex 1 2 false]⟩)),
        .assign ⟨7, []⟩ (.use (.copy ⟨2, [.constantIndex 1 2 false]⟩)),
        .assign ⟨0, []⟩ (.binaryOp .eq (.move ⟨6, []⟩) (.move ⟨7, []⟩))
      ]
      terminator := .return_ },
    { statements := [
        .assign ⟨0, []⟩ (.use (.constant ⟨.bool, .scalar 0⟩))
      ]
      terminator := .return_ }
  ]
}

private theorem arrayEqPair_evalBinEq_u8 {a b : UInt8} :
    evalBinOp .eq (.scalar (mkUint .i8 a.toNat))
        (.scalar (mkUint .i8 b.toNat)) =
      .ok (.bool (Nat.beq a.toNat b.toNat)) := by
  have hModA : a.toNat < uintMod .i8 := a.toBitVec.isLt
  have hModB : b.toNat < uintMod .i8 := b.toBitVec.isLt
  have hDecA : decodeScalar (mkUint .i8 a.toNat) = Int.ofNat a.toNat := by
    rw [stdlib_decodeScalar_eq_uintVal rfl, uintVal_mkUint,
      nat_mod_eq_of_lt hModA]
  have hDecB : decodeScalar (mkUint .i8 b.toNat) = Int.ofNat b.toNat := by
    rw [stdlib_decodeScalar_eq_uintVal rfl, uintVal_mkUint,
      nat_mod_eq_of_lt hModB]
  have hEv : evalBinOp .eq (.scalar (mkUint .i8 a.toNat))
      (.scalar (mkUint .i8 b.toNat)) =
      .ok (.bool (decodeScalar (mkUint .i8 a.toNat) ==
        decodeScalar (mkUint .i8 b.toNat))) := rfl
  rw [hEv, hDecA, hDecB, int_ofNat_beq_eq_nat_beq]

/-- `arrayEqPairU8Body` executes cleanly in Profile v2 for any `(a0, a1)` and
`(b0, b1)` `[u8; 2]` arrays and returns `specArrayEq`! -/
theorem arrayEqPairU8_exec (cm : CallerMemory) (a0 a1 b0 b1 : UInt8)
    (hCM : validCallerMemory cm = true) :
    PureStdlibResultV2 arrayEqPairU8Body
      { args := [
          .array [.scalar (mkUint .i8 a0.toNat), .scalar (mkUint .i8 a1.toNat)],
          .array [.scalar (mkUint .i8 b0.toNat), .scalar (mkUint .i8 b1.toNat)]
        ],
        callerMem := cm }
      (.bool (specArrayEq (fun x y => Nat.beq x.toNat y.toNat)
        [a0, a1] [b0, b1])) := by
  let va0 : Val := .scalar (mkUint .i8 a0.toNat)
  let va1 : Val := .scalar (mkUint .i8 a1.toNat)
  let vb0 : Val := .scalar (mkUint .i8 b0.toNat)
  let vb1 : Val := .scalar (mkUint .i8 b1.toNat)
  let arrA : Val := .array [va0, va1]
  let arrB : Val := .array [vb0, vb1]
  have ha0 : checkValV2 va0 (.int .i8 false) = true :=
    checkValV2_mkUint .i8 a0.toNat
  have ha1 : checkValV2 va1 (.int .i8 false) = true :=
    checkValV2_mkUint .i8 a1.toNat
  have hb0 : checkValV2 vb0 (.int .i8 false) = true :=
    checkValV2_mkUint .i8 b0.toNat
  have hb1 : checkValV2 vb1 (.int .i8 false) = true :=
    checkValV2_mkUint .i8 b1.toNat
  have hUnifA : checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
      [va0, va1] = true := by
    change (checkValV2 va0 (.int .i8 false) &&
      (checkValV2 va1 (.int .i8 false) && true)) = true
    rw [ha0, ha1]; rfl
  have hUnifB : checkValUniformV2 (fun v => checkValV2 v (.int .i8 false))
      [vb0, vb1] = true := by
    change (checkValV2 vb0 (.int .i8 false) &&
      (checkValV2 vb1 (.int .i8 false) && true)) = true
    rw [hb0, hb1]; rfl
  have hArgs : checkArgsMatchV2 [arrA, arrB]
      [.array (.int .i8 false) 2, .array (.int .i8 false) 2] = true := by
    change checkValV2 arrA (.array (.int .i8 false) 2) &&
      (checkValV2 arrB (.array (.int .i8 false) 2) && true) = true
    unfold checkValV2
    rw [hUnifA, hUnifB]
    rfl
  have hRefA : refsValidInMem (entryMemoryWithCaller cm)
      (.array (.int .i8 false) 2) arrA = true := by
    unfold refsValidInMem
    rw [show tyHasHeapHandleV2 (.int .i8 false) = false from rfl,
      ite_bool_false rfl]
    dsimp only [arrA]
    exact refsValidInMemArray_u8 _ [va0, va1] hUnifA
  have hRefB : refsValidInMem (entryMemoryWithCaller cm)
      (.array (.int .i8 false) 2) arrB = true := by
    unfold refsValidInMem
    rw [show tyHasHeapHandleV2 (.int .i8 false) = false from rfl,
      ite_bool_false rfl]
    dsimp only [arrB]
    exact refsValidInMemArray_u8 _ [vb0, vb1] hUnifB
  have hRefs : refsValidInMemList (entryMemoryWithCaller cm)
      [.array (.int .i8 false) 2, .array (.int .i8 false) 2]
      [arrA, arrB] = true := by
    change refsValidInMem (entryMemoryWithCaller cm) (.array (.int .i8 false) 2) arrA &&
      (refsValidInMem (entryMemoryWithCaller cm) (.array (.int .i8 false) 2) arrB && true) = true
    rw [hRefA, hRefB]
    rfl
  have hInit : initStateV2 (stdlibProg arrayEqPairU8Body)
      { args := [arrA, arrB], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some arrA), .immediate (some arrB),
         .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl rfl hArgs hRefs rfl rfl rfl rfl
  have hOpA0 : evalOperandToSlotV2 arrayEqPairU8Body.locals
      [.immediate none, .immediate (some arrA), .immediate (some arrB),
       .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none]
      (entryMemoryWithCaller cm) (.copy ⟨1, [.constantIndex 0 2 false]⟩) =
      .ok (.int .i8 false, some va0,
        [.immediate none, .immediate (some arrA), .immediate (some arrB),
         .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none],
        entryMemoryWithCaller cm) := rfl
  have hOpB0 : evalOperandToSlotV2 arrayEqPairU8Body.locals
      [.immediate none, .immediate (some arrA), .immediate (some arrB),
       .immediate (some va0), .immediate none, .immediate none,
       .immediate none, .immediate none]
      (entryMemoryWithCaller cm) (.copy ⟨2, [.constantIndex 0 2 false]⟩) =
      .ok (.int .i8 false, some vb0,
        [.immediate none, .immediate (some arrA), .immediate (some arrB),
         .immediate (some va0), .immediate none, .immediate none,
         .immediate none, .immediate none],
        entryMemoryWithCaller cm) := rfl
  have hPrimA0 : evalPrimitiveOperandV2 arrayEqPairU8Body.locals
      [.immediate none, .immediate (some arrA), .immediate (some arrB),
       .immediate (some va0), .immediate (some vb0), .immediate none,
       .immediate none, .immediate none]
      (entryMemoryWithCaller cm) (.move ⟨3, []⟩) =
      .ok (va0,
        [.immediate none, .immediate (some arrA), .immediate (some arrB),
         .immediate none, .immediate (some vb0), .immediate none,
         .immediate none, .immediate none],
        entryMemoryWithCaller cm) := rfl
  have hPrimB0 : evalPrimitiveOperandV2 arrayEqPairU8Body.locals
      [.immediate none, .immediate (some arrA), .immediate (some arrB),
       .immediate none, .immediate (some vb0), .immediate none,
       .immediate none, .immediate none]
      (entryMemoryWithCaller cm) (.move ⟨4, []⟩) =
      .ok (vb0,
        [.immediate none, .immediate (some arrA), .immediate (some arrB),
         .immediate none, .immediate none, .immediate none,
         .immediate none, .immediate none],
        entryMemoryWithCaller cm) := rfl
  let eq0 := Nat.beq a0.toNat b0.toNat
  let eq1 := Nat.beq a1.toNat b1.toNat
  have hSpecEq : specArrayEq (fun x y => Nat.beq x.toNat y.toNat)
      [a0, a1] [b0, b1] = (eq0 && eq1) := by
    change (eq0 && (eq1 && true)) = (eq0 && eq1)
    rw [Bool.and_true]
  rw [hSpecEq]
  apply pureStdlibResultV2_of_runs hInit
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some arrA), .immediate (some arrB),
     .immediate (some va0), .immediate none, .immediate none,
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok hOpA0 rfl)
      (stdlib_writePlaceDestV2_local_imm ha0 rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate none, .immediate (some arrA), .immediate (some arrB),
     .immediate (some va0), .immediate (some vb0), .immediate none,
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_use_ok hOpB0 rfl)
      (stdlib_writePlaceDestV2_local_imm hb0 rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 0 3
    [.immediate none, .immediate (some arrA), .immediate (some arrB),
     .immediate none, .immediate none, .immediate (some (.bool eq0)),
     .immediate none, .immediate none])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h) hPrimA0 hPrimB0
        arrayEqPair_evalBinEq_u8) rfl rfl
  cases hEq0 : eq0 with
  | true =>
    change RunsV2 (stdlibProg arrayEqPairU8Body)
        (fun o => o = .returned ⟨.bool eq1, cm⟩)
        (stdlibState cm 0 3
          [.immediate none, .immediate (some arrA), .immediate (some arrB),
           .immediate none, .immediate none, .immediate (some (.bool true)),
           .immediate none, .immediate none])
    apply runsV2_step (s' := stdlibState cm 1 0
      [.immediate none, .immediate (some arrA), .immediate (some arrB),
       .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 1 1
      [.immediate none, .immediate (some arrA), .immediate (some arrB),
       .immediate none, .immediate none, .immediate none,
       .immediate (some va1), .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok rfl rfl)
        (stdlib_writePlaceDestV2_local_imm ha1 rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 2
      [.immediate none, .immediate (some arrA), .immediate (some arrB),
       .immediate none, .immediate none, .immediate none,
       .immediate (some va1), .immediate (some vb1)])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_use_ok rfl rfl)
        (stdlib_writePlaceDestV2_local_imm hb1 rfl rfl) rfl
    apply runsV2_step (s' := stdlibState cm 1 3
      [.immediate (some (.bool eq1)), .immediate (some arrA),
       .immediate (some arrB), .immediate none, .immediate none,
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl
        (stdlib_evalRvalueV2_binaryOp_ok (fun h => by cases h) rfl rfl
          arrayEqPair_evalBinEq_u8) rfl rfl
    apply runsV2_done (out := .returned ⟨.bool eq1, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl
  | false =>
    change RunsV2 (stdlibProg arrayEqPairU8Body)
        (fun o => o = .returned ⟨.bool false, cm⟩)
        (stdlibState cm 0 3
          [.immediate none, .immediate (some arrA), .immediate (some arrB),
           .immediate none, .immediate none, .immediate (some (.bool false)),
           .immediate none, .immediate none])
    apply runsV2_step (s' := stdlibState cm 2 0
      [.immediate none, .immediate (some arrA), .immediate (some arrB),
       .immediate none, .immediate none, .immediate none,
       .immediate none, .immediate none])
    · exact stdlib_switchInt_bool_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_step (s' := stdlibState cm 2 1
      [.immediate (some (.bool false)), .immediate (some arrA),
       .immediate (some arrB), .immediate none, .immediate none,
       .immediate none, .immediate none, .immediate none])
    · exact stdlib_assign_local_ok rfl rfl rfl rfl rfl rfl
    apply runsV2_done (out := .returned ⟨.bool false, cm⟩)
    · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · rfl

end Anneal.Stdlib.Array

end
