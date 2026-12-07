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
public import Anneal.Stdlib.Slice
public import Anneal.Stdlib.Mem

public section

namespace Anneal.Stdlib.Alloc

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.Stdlib Anneal.Stdlib.Slice Anneal.Stdlib.Mem

/-!
# Zero-TCB Verified `Vec` & `Box` Models (`Anneal.Stdlib.Alloc`)

Pure specifications, algebraic laws, zero-`CoreCallOp` no-drop Profile v2 MIR
models (`CastKind.boxAsRef` + dereference), and `AllocContracts` / `CoreCallOp`
bridges for `alloc::vec::Vec<T>` and `alloc::boxed::Box<T>`:
- `Vec::new`, `Vec::with_capacity`, `Vec::len`, `Vec::is_empty`,
  `Vec::capacity`, `Vec::as_slice`, `Vec::push`, `Vec::pop`, `Vec::clear`,
  `Vec::truncate`, `Vec::split_at`, `Vec::extend_from_slice` length, bounds,
  and frame laws
- `Box::new`, `Box::deref`, `Box::into_inner` value-identity laws, no-drop
  `CastKind.boxAsRef` MIR models, and `AllocContracts` bridges (`evalBoxNew`,
  `evalBoxDeref`, `evalBoxFromVec`)

Gap: `boxAsRefNoDropBody` and `boxReadU8NoDropBody` take `Box` by value and
omit `Box`'s `Drop` terminator (leaving the caller-owned heap allocation
`live = true`, modeling `Box::leak` / raw borrow-and-read semantics rather than
`Box::as_ref(&self)` or deallocating `Box::into_inner`; use
`CoreCallOp.boxDeref` via `allocCall_boxDeref_{sized,slice}_ok` for `&Box<T>`).
`AllocContracts` models `Vec::new`, `Vec::with_capacity`, `Vec::len`,
`Vec::push`, `Vec::resize`, `Vec::extend_from_slice`, `Vec::index`,
`Vec::index_mut`, `Vec::deref`, `Vec::deref_mut`, `Vec::reserve`, and
`Box::{new, deref, deref_mut, clone, from}` as `CoreCallOp`s (`pop`, `clear`,
and `truncate` reduce to `Vec::resize` / tail-slice specs, and `Vec::split_at`
composes `CoreCallOp.vecDeref` with `CoreCallOp.sliceSplitAt`). Automated
bridging from arbitrary captured `alloc` MIR generics remains follow-up work.
-/

/-! ## Pure Logical `Vec` and `Box` Specifications & Algebraic Laws -/

/-- Pure logical `Vec` model carrying elements `elems` and capacity `cap`
with the invariant `elems.length ≤ cap`. -/
structure SpecVec (α : Type) where
  elems : List α
  cap : Nat
  inv : elems.length ≤ cap

/-- Empty `SpecVec` (`Vec::new()`). -/
@[expose] def SpecVec.empty {α : Type} : SpecVec α :=
  ⟨[], 0, Nat.le_refl 0⟩

/-- `SpecVec` preallocated with `cap` capacity (`Vec::with_capacity(cap)`). -/
@[expose] def SpecVec.withCapacity {α : Type} (cap : Nat) : SpecVec α :=
  ⟨[], cap, Nat.zero_le cap⟩

/-- List-level `Vec::new()` specification. -/
@[expose] def specVecNew {α : Type} : List α := []

/-- List-level `Vec::len` specification. -/
@[expose] def specVecLen {α : Type} (xs : List α) : Nat := xs.length

/-- List-level `Vec::is_empty` specification, reusing `specSliceIsEmpty`. -/
@[expose] def specVecIsEmpty {α : Type} (xs : List α) : Bool :=
  specSliceIsEmpty xs

/-- Capacity of a `SpecVec`. -/
@[expose] def specVecCapacity {α : Type} (v : SpecVec α) : Nat := v.cap

/-- `Vec::as_slice` returns the logical element list. -/
@[expose] def specVecAsSlice {α : Type} (xs : List α) : List α := xs

/-- List-level `Vec::push(x)` specification. -/
@[expose] def specVecPush {α : Type} (xs : List α) (x : α) : List α :=
  xs ++ [x]

/-- List-level `Vec::pop()` specification returning `(Option α, remaining)`.
-/
@[expose] def specVecPop {α : Type} (xs : List α) : Option α × List α :=
  match specSliceSplitLast xs with
  | none => (none, [])
  | some (last, init) => (some last, init)

/-- List-level `Vec::clear()` specification. -/
@[expose] def specVecClear {α : Type} (_xs : List α) : List α := []

/-- List-level `Vec::truncate(new_len)` specification. -/
@[expose] def specVecTruncate {α : Type} (xs : List α) (newLen : Nat) :
    List α :=
  xs.take newLen

/-- Checked `Vec::split_at(mid)` specification, reusing `specSliceSplitAt`. -/
@[expose] def specVecSplitAt {α : Type} (xs : List α) (mid : Nat) :
    Option (List α × List α) :=
  specSliceSplitAt xs mid

/-- List-level `Vec::extend_from_slice(other)` specification. -/
@[expose] def specVecExtendFromSlice {α : Type} (xs ys : List α) : List α :=
  xs ++ ys

/-- Pure `Box::new(x)` value specification. -/
@[expose] def specBoxNew {α : Type} (x : α) : α := x

/-- Pure `Box::deref(b)` value specification. -/
@[expose] def specBoxDeref {α : Type} (b : α) : α := b

/-- Pure `Box::into_inner(b)` value specification. -/
@[expose] def specBoxIntoInner {α : Type} (b : α) : α := b

/-- `SpecVec.clear` empties elements while preserving `cap`. -/
@[expose] def SpecVec.clear {α : Type} (v : SpecVec α) : SpecVec α :=
  ⟨[], v.cap, Nat.zero_le v.cap⟩

/-- Truncating a list to `n` elements never increases its length. -/
theorem list_length_take_le {α : Type} :
    ∀ (n : Nat) (xs : List α), (xs.take n).length ≤ xs.length
  | 0, _ => Nat.zero_le _
  | _ + 1, [] => Nat.le_refl 0
  | n + 1, _ :: xs => Nat.succ_le_succ (list_length_take_le n xs)

/-- `SpecVec.truncate` truncates elements to `newLen` while preserving `cap`. -/
@[expose] def SpecVec.truncate {α : Type} (v : SpecVec α) (newLen : Nat) :
    SpecVec α :=
  ⟨specVecTruncate v.elems newLen, v.cap,
    Nat.le_trans (list_length_take_le newLen v.elems) v.inv⟩

/-- `SpecVec.push` appends `x` and grows `cap` minimally to `elems.length + 1`
when `elems.length = cap` (abstracting away `vecGrowCap`'s amortized growth). -/
@[expose] def SpecVec.push {α : Type} (v : SpecVec α) (x : α) : SpecVec α :=
  ⟨specVecPush v.elems x,
   if Nat.ble v.cap (v.elems.length + 1) then v.elems.length + 1 else v.cap,
   by
     unfold specVecPush
     rw [List.length_append]
     cases hBle : Nat.ble v.cap (v.elems.length + 1) with
     | true => exact Nat.le_refl _
     | false =>
       exact Nat.le_of_lt ((nat_ble_false_iff _ _).mp hBle)⟩

/-- `Vec::new` has length `0` and is empty. -/
theorem specVecNew_len_and_isEmpty {α : Type} :
    specVecLen (@specVecNew α) = 0 ∧ specVecIsEmpty (@specVecNew α) = true :=
  ⟨rfl, rfl⟩

/-- `specVecIsEmpty xs = true ↔ specVecLen xs = 0`. -/
theorem specVecIsEmpty_iff_len_zero {α : Type} (xs : List α) :
    specVecIsEmpty xs = true ↔ specVecLen xs = 0 :=
  specSliceIsEmpty_iff_length_zero xs

/-- Every `SpecVec` satisfies `len ≤ capacity`. -/
theorem specVecLen_le_cap {α : Type} (v : SpecVec α) :
    specVecLen v.elems ≤ specVecCapacity v :=
  v.inv

/-- `as_slice` preserves length and emptiness. -/
theorem specVecAsSlice_len_and_isEmpty {α : Type} (xs : List α) :
    (specVecAsSlice xs).length = specVecLen xs ∧
    specSliceIsEmpty (specVecAsSlice xs) = specVecIsEmpty xs :=
  ⟨rfl, rfl⟩

/-- `push` increments length by `1` and yields a non-empty `Vec`. -/
theorem specVecPush_len {α : Type} (xs : List α) (x : α) :
    specVecLen (specVecPush xs x) = specVecLen xs + 1 := by
  unfold specVecLen specVecPush
  rw [List.length_append]
  rfl

/-- `push` always produces a non-empty vector. -/
theorem specVecPush_nonempty {α : Type} (xs : List α) (x : α) :
    specVecIsEmpty (specVecPush xs x) = false := by
  cases h : specVecIsEmpty (specVecPush xs x) with
  | false => rfl
  | true =>
    have hZ := (specVecIsEmpty_iff_len_zero (specVecPush xs x)).mp h
    rw [specVecPush_len] at hZ
    cases hZ

/-- `push` sets the last element to `x` (`specSliceLast`). -/
theorem specVecPush_last {α : Type} (xs : List α) (x : α) :
    specSliceLast (specVecPush xs x) = some x :=
  specSliceLast_append_singleton xs x

/-- Frame law for `push`: every existing index `i < xs.length` keeps its
element unchanged. -/
theorem specVecPush_get_old {α : Type} :
    ∀ {xs : List α} {i : Nat} (x : α),
      i < xs.length → specSliceGet (specVecPush xs x) i = specSliceGet xs i
  | [], _, _, h => by cases h
  | y :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, x, h =>
    specVecPush_get_old (xs := xs) (i := i) x (Nat.lt_of_succ_lt_succ (n := i) h)

/-- `push` places `x` at index `xs.length`. -/
theorem specVecPush_get_new {α : Type} :
    ∀ (xs : List α) (x : α),
      specSliceGet (specVecPush xs x) xs.length = some x
  | [], _ => rfl
  | _ :: xs, x => specVecPush_get_new xs x

/-- `SpecVec.push` preserves existing capacity when `len < cap`. -/
theorem specVecPushModel_cap_of_lt {α : Type} {v : SpecVec α} {x : α}
    (hLt : v.elems.length < v.cap) :
    (v.push x).cap = v.cap := by
  unfold SpecVec.push
  dsimp only
  cases hBle : Nat.ble v.cap (v.elems.length + 1) with
  | false => rfl
  | true =>
    have hCapLe := (nat_ble_iff _ _).mp hBle
    exact Nat.le_antisymm hLt hCapLe

/-- `pop` on an empty `Vec` returns `(none, [])`. -/
theorem specVecPop_empty {α : Type} :
    specVecPop ([] : List α) = (none, []) := rfl

private theorem specSliceSplitLast_append_singleton {α : Type} :
    ∀ (xs : List α) (x : α), specSliceSplitLast (xs ++ [x]) = some (x, xs)
  | [], _ => rfl
  | [y], x => by
    unfold specSliceSplitLast
    change (match some (x, []) with
      | none => none
      | some (last, init) => some (last, y :: init)) = some (x, [y])
    rfl
  | y :: z :: zs, x => by
    have hIH := specSliceSplitLast_append_singleton (z :: zs) x
    change (match specSliceSplitLast ((z :: zs) ++ [x]) with
      | none => none
      | some (last, init) => some (last, y :: init)) = some (x, y :: z :: zs)
    rw [hIH]

/-- `pop (push xs x) = (some x, xs)` round-trip law. -/
theorem specVecPop_push {α : Type} (xs : List α) (x : α) :
    specVecPop (specVecPush xs x) = (some x, xs) := by
  unfold specVecPop specVecPush
  rw [specSliceSplitLast_append_singleton]

/-- Non-empty `pop` reconstructs `init ++ [last] = xs` and
`init.length + 1 = xs.length`. -/
theorem specVecPop_reconstruct_and_len {α : Type} {xs init : List α} {last : α}
    (h : specVecPop xs = (some last, init)) :
    init ++ [last] = xs ∧ init.length + 1 = xs.length := by
  unfold specVecPop at h
  cases hSl : specSliceSplitLast xs with
  | none => rw [hSl] at h; cases h
  | some p =>
    cases p with
    | mk l i =>
      rw [hSl] at h
      injection h with h1 h2
      injection h1 with hl
      subst hl; subst h2
      exact ⟨specSliceSplitLast_reconstruct hSl,
        specSliceSplitLast_init_len hSl⟩

/-- `clear` sets length to `0` and `is_empty = true`. -/
theorem specVecClear_len_and_isEmpty {α : Type} (xs : List α) :
    specVecLen (specVecClear xs) = 0 ∧ specVecIsEmpty (specVecClear xs) = true :=
  ⟨rfl, rfl⟩

/-- `SpecVec.clear` preserves capacity. -/
theorem specVecClearModel_preserves_cap {α : Type} (v : SpecVec α) :
    v.clear.cap = v.cap := rfl

/-- `truncate n` bounds length by `min n xs.length` (when `n ≤ xs.length`,
exact length `n`; when `xs.length ≤ n`, identity). -/
theorem specVecTruncate_len_of_le {α : Type} {xs : List α} {n : Nat}
    (h : n ≤ xs.length) :
    specVecLen (specVecTruncate xs n) = n := by
  unfold specVecLen specVecTruncate
  exact list_take_length_of_le xs n h

/-- `truncate` with `n ≥ xs.length` is a no-op. -/
theorem specVecTruncate_of_ge {α : Type} :
    ∀ {xs : List α} {n : Nat}, xs.length ≤ n → specVecTruncate xs n = xs
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => by cases h
  | x :: xs, n + 1, h =>
    congrArg (x :: ·) (specVecTruncate_of_ge (Nat.le_of_succ_le_succ h))

/-- `truncate 0` equals `clear`. -/
theorem specVecTruncate_zero {α : Type} (xs : List α) :
    specVecTruncate xs 0 = specVecClear xs := rfl

/-- Frame law for `truncate`: every surviving index `i < newLen` keeps its
element unchanged. -/
theorem specVecTruncate_get_lt {α : Type} :
    ∀ {xs : List α} {i newLen : Nat},
      i < newLen → specSliceGet (specVecTruncate xs newLen) i = specSliceGet xs i
  | [], _, 0, _ => rfl
  | [], _, _ + 1, _ => rfl
  | _ :: _, _, 0, h => by cases h
  | _ :: _, 0, _ + 1, _ => rfl
  | _ :: xs, i + 1, n + 1, h =>
    specVecTruncate_get_lt (xs := xs) (i := i) (newLen := n)
      (Nat.lt_of_succ_lt_succ (n := i) h)

/-- `SpecVec.truncate` preserves capacity. -/
theorem specVecTruncateModel_preserves_cap {α : Type} (v : SpecVec α)
    (n : Nat) :
    (v.truncate n).cap = v.cap := rfl

/-- `extend_from_slice` adds lengths (`xs.length + ys.length`). -/
theorem specVecExtendFromSlice_len {α : Type} (xs ys : List α) :
    specVecLen (specVecExtendFromSlice xs ys) =
      specVecLen xs + specVecLen ys :=
  List.length_append

/-- `extend_from_slice` with `[]` is a no-op. -/
theorem specVecExtendFromSlice_nil {α : Type} (xs : List α) :
    specVecExtendFromSlice xs [] = xs :=
  List.append_nil xs

/-- `extend_from_slice` with `[y]` equals `specVecPush xs y`. -/
theorem specVecExtendFromSlice_singleton {α : Type} (xs : List α) (y : α) :
    specVecExtendFromSlice xs [y] = specVecPush xs y := rfl

/-- Frame law for `extend_from_slice`: indices `< xs.length` retain their
original values. -/
theorem specVecExtendFromSlice_get_prefix {α : Type} :
    ∀ {xs ys : List α} {i : Nat},
      i < xs.length →
      specSliceGet (specVecExtendFromSlice xs ys) i = specSliceGet xs i
  | [], _, _, h => by cases h
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, h =>
    specVecExtendFromSlice_get_prefix (xs := xs) (ys := ys) (i := i)
      (Nat.lt_of_succ_lt_succ (n := i) h)

/-- `specVecSplitAt` delegates cleanly to `specSliceSplitAt` (`some` iff
`mid ≤ xs.length`). -/
theorem specVecSplitAt_some_iff {α : Type} (xs : List α) (mid : Nat) :
    specVecSplitAt xs mid = some (xs.take mid, xs.drop mid) ↔
      mid ≤ xs.length :=
  specSliceSplitAt_some_iff xs mid

/-- `specBoxDeref (specBoxNew x) = x`, `specBoxIntoInner (specBoxNew x) = x`,
and `specBoxIntoInner b = specBoxDeref b`. -/
theorem specBox_value_identities {α : Type} (x : α) :
    specBoxDeref (specBoxNew x) = x ∧
    specBoxIntoInner (specBoxNew x) = x ∧
    specBoxIntoInner x = specBoxDeref x :=
  ⟨rfl, rfl, rfl⟩

/-! ## Pure-MIR No-Drop `Box` Bodies (Zero `CoreCallOp`) -/

/-- Pure-MIR `Body` exercising `CastKind.boxAsRef` (`_0 = _1 as &pointee`) on a
by-value `Box<pointee>` without a `Drop` terminator (leaving the caller-owned
heap allocation `live = true`, modeling `Box::leak`-style reference extraction;
use `CoreCallOp.boxDeref` for `&Box<pointee>`).
Locals: `_0 : &pointee`, `_1 : Box<pointee>`. -/
@[expose] noncomputable def boxAsRefNoDropBody (pointee : MirTy) : Body :=
  { identity := "anneal::stdlib_model::alloc::box_as_ref_no_drop"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.ref .shared pointee, .box pointee]
    basicBlocks := [
      { statements := [
          .assign ⟨0, []⟩
            (.cast .boxAsRef (.copy ⟨1, []⟩) (.ref .shared pointee))
        ]
        terminator := .return_ }
    ] }

/-- Pure-MIR `Body` reading the byte inside a by-value `Box<u8>` via
`CastKind.boxAsRef` and `.deref` (`_2 = _1 as &u8; _0 = *_2`) without a `Drop`
terminator (leaving the caller-owned heap allocation `live = true` rather than
retiring it via `dropBoxV2`).
Locals: `_0 : u8`, `_1 : Box<u8>`, `_2 : &u8`. -/
@[expose] noncomputable def boxReadU8NoDropBody : Body :=
  { identity := "anneal::stdlib_model::alloc::box_read_u8_no_drop"
    argumentCount := 1
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.int .i8 false, .box (.int .i8 false),
      .ref .shared (.int .i8 false)]
    basicBlocks := [
      { statements := [
          .assign ⟨2, []⟩
            (.cast .boxAsRef (.copy ⟨1, []⟩) (.ref .shared (.int .i8 false))),
          .assign ⟨0, []⟩ (.use (.copy ⟨2, [.deref]⟩))
        ]
        terminator := .return_ }
    ] }

private theorem mirTy_box_beq_refl (pt : MirTy) :
    MirTy.beq (.box pt) (.box pt) = true := by
  unfold MirTy.beq
  exact mirTy_beq_refl pt

private theorem mirTy_ref_beq_refl (m : Mutability) (pt : MirTy) :
    MirTy.beq (.ref m pt) (.ref m pt) = true := by
  unfold MirTy.beq
  have hm : Mutability.beq m m = true := by cases m <;> rfl
  rw [hm, mirTy_beq_refl pt]
  rfl

private theorem box_castTypesValid (pt : MirTy) :
    castTypesValid (boxAsRefNoDropBody pt) = true := rfl

private theorem isSupportedV2LocalTy_box_of_owned {pt : MirTy}
    (hUnsized : isUnsizedTy pt = false)
    (hOwned : isOwnedDataTyV2 pt = true) :
    isSupportedV2LocalTy (.box pt) = true := by
  cases pt with
  | slice _ => cases hUnsized
  | bool | int _ _ | nonZero _ _ | float _ | unit | never | char | str | ordering | enum _
  | array _ _ | rawPtr _ _ | ref _ _ | box _ | vec _ | option _
  | rangeTo _ | rangeFrom _ | range _ | tuple _ | struct_ _ _
  | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported =>
    exact hOwned

private theorem evalCastKindV2_boxAsRef_sized {mem : MemoryState} {pt : MirTy}
    {p : PtrVal}
    (hUnsized : isUnsizedTy pt = false)
    (hRef : refValidInMem mem .shared pt (.ptr p) = .ok ()) :
    evalCastKindV2 mem (.ref .shared pt) (.box pt) (.boxPtr p none)
        (.ref .shared pt) =
      .ok (.ptr p) := by
  unfold evalCastKindV2
  have hNotDst : (!MirTy.beq (.ref .shared pt) (.ref .shared pt)) = false := by
    rw [mirTy_ref_beq_refl .shared pt]; rfl
  have hNotPt : (!MirTy.beq pt pt) = false := by
    rw [mirTy_beq_refl pt]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  dsimp only
  rw [hNotPt, ite_false_of (fun hc => by cases hc)]
  cases pt with
  | slice _ | str => cases hUnsized
  | bool | int _ _ | nonZero _ _ | float _ | unit | never | char | ordering | enum _
  | array _ _ | rawPtr _ _ | ref _ _ | box _ | vec _ | option _
  | rangeTo _ | rangeFrom _ | range _ | tuple _ | struct_ _ _
  | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported =>
    dsimp only
    rw [hUnsized, ite_false_of (fun hc => by cases hc)]
    dsimp only
    rw [hRef]

private theorem evalCastKindV2_boxAsRef_slice {mem : MemoryState}
    {elem : MirTy} {p : PtrVal} {len : UInt64}
    (hRef : refValidInMem mem .shared (.slice elem) (.slicePtr p len) = .ok ()) :
    evalCastKindV2 mem (.ref .shared (.slice elem)) (.box (.slice elem))
        (.boxPtr p (some len)) (.ref .shared (.slice elem)) =
      .ok (.slicePtr p len) := by
  unfold evalCastKindV2
  have hNotDst : (!MirTy.beq (.ref .shared (.slice elem))
      (.ref .shared (.slice elem))) = false := by
    rw [mirTy_ref_beq_refl .shared (.slice elem)]; rfl
  have hNotPt : (!MirTy.beq (.slice elem) (.slice elem)) = false := by
    rw [mirTy_beq_refl (.slice elem)]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  dsimp only
  rw [hNotPt, ite_false_of (fun hc => by cases hc)]
  rw [hRef]

/-- `boxAsRefNoDropBody pt` on a sized `Box<pt>` (`pt` owned data) executes
cleanly in Profile v2, returning `.ptr p` without running `Drop` (leaving the
caller-owned heap allocation `live = true`). -/
theorem boxAsRefNoDrop_exec_sized (cm : CallerMemory) (pt : MirTy) (p : PtrVal)
    (hCM : validCallerMemory cm = true)
    (hUnsized : isUnsizedTy pt = false)
    (hOwned : isOwnedDataTyV2 pt = true)
    (hSuppRef : isSupportedV2LocalTy (.ref .shared pt) = true)
    (hNoRaw : tyHasRawPtrV2 pt = false)
    (hPtrW : p.width = .isize)
    (hBoxRef : refsValidInMem (entryMemoryWithCaller cm) (.box pt)
      (.boxPtr p none) = true)
    (hBoxDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm) [.box pt]
        [.boxPtr p none]) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared pt (.ptr p) = .ok ())
    (hStay : refsStayInCallerMem cm (.ref .shared pt) (.ptr p) = true)
    (hRetRef : refsValidInMem (entryMemoryWithCaller cm) (.ref .shared pt)
      (.ptr p) = true)
    (hRetDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) (.ref .shared pt)
        (.ptr p)) = true) :
    PureStdlibResultV2 (boxAsRefNoDropBody pt)
      { args := [.boxPtr p none], callerMem := cm } (.ptr p) := by
  have hSuppBox : isSupportedV2LocalTy (.box pt) = true :=
    isSupportedV2LocalTy_box_of_owned hUnsized hOwned
  have hLocs : (boxAsRefNoDropBody pt).locals.all isSupportedV2LocalTy = true := by
    unfold boxAsRefNoDropBody
    dsimp only [List.all]
    rw [hSuppRef, hSuppBox]; rfl
  have hChkBox : checkValV2 (.boxPtr p none) (.box pt) = true := by
    change !isUnsizedTy pt && IntWidth.beq p.width .isize = true
    rw [hUnsized, hPtrW]; rfl
  have hChkArgs : checkArgsMatchV2 [.boxPtr p none] [.box pt] = true := by
    unfold checkArgsMatchV2
    change checkValV2 (.boxPtr p none) (.box pt) && true = true
    rw [hChkBox]; rfl
  have hRefsList : refsValidInMemList (entryMemoryWithCaller cm) [.box pt]
      [.boxPtr p none] = true := by
    unfold refsValidInMemList
    rw [hBoxRef]; rfl
  have hNoRawList : tyListHasRawPtrV2 [.box pt] = false := by
    unfold tyListHasRawPtrV2 tyHasRawPtrV2
    rw [hNoRaw]; rfl
  have hInit : initStateV2 (stdlibProg (boxAsRefNoDropBody pt))
      { args := [.boxPtr p none], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.boxPtr p none))]) :=
    stdlib_init_ok hCM
      rfl rfl rfl rfl (box_castTypesValid pt) rfl
      hLocs hChkArgs hRefsList hBoxDisj hNoRawList rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hRv : evalRvalueV2 (boxAsRefNoDropBody pt).locals
      [.immediate none, .immediate (some (.boxPtr p none))]
      (entryMemoryWithCaller cm) (.ref .shared pt)
      (.cast .boxAsRef (.copy ⟨1, []⟩) (.ref .shared pt)) =
      .ok (.ptr p, [.immediate none, .immediate (some (.boxPtr p none))],
        entryMemoryWithCaller cm) := by
    have hOp : evalOperandToSlotV2 (boxAsRefNoDropBody pt).locals
        [.immediate none, .immediate (some (.boxPtr p none))]
        (entryMemoryWithCaller cm) (.copy ⟨1, []⟩) =
        .ok (.box pt, some (.boxPtr p none),
          [.immediate none, .immediate (some (.boxPtr p none))],
          entryMemoryWithCaller cm) := by
      have hTy : Trusted.MirSemantics.getElem? (boxAsRefNoDropBody pt).locals 1 =
          some (.box pt) := rfl
      have hSl : Trusted.MirSemantics.getElem?
          [LocalSlot.immediate none,
           LocalSlot.immediate (some (.boxPtr p none))] 1 =
          some (LocalSlot.immediate (some (.boxPtr p none))) := rfl
      unfold evalOperandToSlotV2 readPlaceV2
      dsimp only
      rw [hTy, hSl]
      dsimp only
      have hNotSupp : (!isSupportedV2LocalTy (.box pt)) = false := by
        rw [hSuppBox]; rfl
      rw [hNotSupp]; rfl
    unfold evalRvalueV2
    dsimp only
    rw [hOp]
    dsimp only
    rw [evalCastKindV2_boxAsRef_sized hUnsized hRef]
  have hChkRet : checkValV2 (.ptr p) (.ref .shared pt) = true := by
    change !isUnsizedTy pt && IntWidth.beq p.width .isize = true
    rw [hUnsized, hPtrW]; rfl
  have hHaz : checkAssignCopyHazardV2 (boxAsRefNoDropBody pt).locals
      [.immediate none, .immediate (some (.boxPtr p none))]
      (entryMemoryWithCaller cm) (.local 0) (.ref .shared pt)
      (.cast .boxAsRef (.copy ⟨1, []⟩) (.ref .shared pt)) = .ok () := rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.ptr p)), .immediate (some (.boxPtr p none))])
  · exact stdlib_assign_local_ok rfl rfl rfl hRv
      (stdlib_writePlaceDestV2_local_imm hChkRet rfl rfl) hHaz
  apply runsV2_done (out := .returned ⟨.ptr p, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      hStay hRetRef hRetDisj rfl
  · rfl

/-- `boxAsRefNoDropBody (.slice elem)` on `Box<[elem]>` (`hElem` required by
`&[elem]` local admission and `hOwned` by `Box<[elem]>`) executes cleanly in
Profile v2, returning `.slicePtr p len` without running `Drop` (leaving the
caller-owned heap allocation `live = true`). -/
theorem boxAsRefNoDrop_exec_slice (cm : CallerMemory) (elem : MirTy) (p : PtrVal)
    (len : UInt64)
    (hCM : validCallerMemory cm = true)
    (hElem : isSizedNoRefV2Ty elem = true)
    (hOwned : isOwnedDataTyV2 elem = true)
    (hPtrW : p.width = .isize)
    (hBoxRef : refsValidInMem (entryMemoryWithCaller cm) (.box (.slice elem))
      (.boxPtr p (some len)) = true)
    (hBoxDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm) [.box (.slice elem)]
        [.boxPtr p (some len)]) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.slice elem)
      (.slicePtr p len) = .ok ())
    (hStay : refsStayInCallerMem cm (.ref .shared (.slice elem))
      (.slicePtr p len) = true)
    (hRetRef : refsValidInMem (entryMemoryWithCaller cm)
      (.ref .shared (.slice elem)) (.slicePtr p len) = true)
    (hRetDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller cm) (.ref .shared (.slice elem))
        (.slicePtr p len)) = true) :
    PureStdlibResultV2 (boxAsRefNoDropBody (.slice elem))
      { args := [.boxPtr p (some len)], callerMem := cm }
      (.slicePtr p len) := by
  have hSuppRef : isSupportedV2LocalTy (.ref .shared (.slice elem)) = true := by
    unfold isSupportedV2LocalTy
    rw [hElem]; rfl
  have hSuppBox : isSupportedV2LocalTy (.box (.slice elem)) = true := by
    unfold isSupportedV2LocalTy
    exact hOwned
  have hLocs : (boxAsRefNoDropBody (.slice elem)).locals.all
      isSupportedV2LocalTy = true := by
    unfold boxAsRefNoDropBody
    dsimp only [List.all]
    rw [hSuppRef, hSuppBox]; rfl
  have hChkBox : checkValV2 (.boxPtr p (some len)) (.box (.slice elem)) =
      true := by
    change IntWidth.beq p.width .isize = true
    rw [hPtrW]; rfl
  have hChkArgs : checkArgsMatchV2 [.boxPtr p (some len)]
      [.box (.slice elem)] = true := by
    unfold checkArgsMatchV2
    change checkValV2 (.boxPtr p (some len)) (.box (.slice elem)) && true = true
    rw [hChkBox]; rfl
  have hRefsList : refsValidInMemList (entryMemoryWithCaller cm)
      [.box (.slice elem)] [.boxPtr p (some len)] = true := by
    unfold refsValidInMemList
    rw [hBoxRef]; rfl
  have hNoRawList : tyListHasRawPtrV2 [.box (.slice elem)] = false := by
    unfold tyListHasRawPtrV2 tyHasRawPtrV2
    rfl
  have hInit : initStateV2 (stdlibProg (boxAsRefNoDropBody (.slice elem)))
      { args := [.boxPtr p (some len)], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.boxPtr p (some len)))]) :=
    stdlib_init_ok hCM
      rfl rfl rfl rfl (box_castTypesValid (.slice elem)) rfl
      hLocs hChkArgs hRefsList hBoxDisj hNoRawList rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hRv : evalRvalueV2 (boxAsRefNoDropBody (.slice elem)).locals
      [.immediate none, .immediate (some (.boxPtr p (some len)))]
      (entryMemoryWithCaller cm) (.ref .shared (.slice elem))
      (.cast .boxAsRef (.copy ⟨1, []⟩) (.ref .shared (.slice elem))) =
      .ok (.slicePtr p len,
        [.immediate none, .immediate (some (.boxPtr p (some len)))],
        entryMemoryWithCaller cm) := by
    have hOp : evalOperandToSlotV2 (boxAsRefNoDropBody (.slice elem)).locals
        [.immediate none, .immediate (some (.boxPtr p (some len)))]
        (entryMemoryWithCaller cm) (.copy ⟨1, []⟩) =
        .ok (.box (.slice elem), some (.boxPtr p (some len)),
          [.immediate none, .immediate (some (.boxPtr p (some len)))],
          entryMemoryWithCaller cm) := by
      have hTy : Trusted.MirSemantics.getElem?
          (boxAsRefNoDropBody (.slice elem)).locals 1 =
          some (.box (.slice elem)) := rfl
      have hSl : Trusted.MirSemantics.getElem?
          [LocalSlot.immediate none,
           LocalSlot.immediate (some (.boxPtr p (some len)))] 1 =
          some (LocalSlot.immediate (some (.boxPtr p (some len)))) := rfl
      unfold evalOperandToSlotV2 readPlaceV2
      dsimp only
      rw [hTy, hSl]
      dsimp only
      have hNotSupp : (!isSupportedV2LocalTy (.box (.slice elem))) = false := by
        rw [hSuppBox]; rfl
      rw [hNotSupp]; rfl
    unfold evalRvalueV2
    dsimp only
    rw [hOp]
    dsimp only
    rw [evalCastKindV2_boxAsRef_slice hRef]
  have hChkRet : checkValV2 (.slicePtr p len) (.ref .shared (.slice elem)) =
      true := by
    change IntWidth.beq p.width .isize = true
    rw [hPtrW]; rfl
  have hHaz : checkAssignCopyHazardV2 (boxAsRefNoDropBody (.slice elem)).locals
      [.immediate none, .immediate (some (.boxPtr p (some len)))]
      (entryMemoryWithCaller cm) (.local 0) (.ref .shared (.slice elem))
      (.cast .boxAsRef (.copy ⟨1, []⟩) (.ref .shared (.slice elem))) = .ok () :=
    rfl
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate (some (.slicePtr p len)),
     .immediate (some (.boxPtr p (some len)))])
  · exact stdlib_assign_local_ok rfl rfl rfl hRv
      (stdlib_writePlaceDestV2_local_imm hChkRet rfl rfl) hHaz
  apply runsV2_done (out := .returned ⟨.slicePtr p len, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl
      hStay hRetRef hRetDisj rfl
  · rfl

private theorem evalRvalueV2_deref_ref_u8 {bodyLocals : List MirTy}
    {locals : List LocalSlot} {mem : MemoryState} {p : PtrVal} {aid : AllocId}
    {a : Allocation} {b : UInt8}
    (hTy : Trusted.MirSemantics.getElem? bodyLocals 2 =
      some (.ref .shared (.int .i8 false)))
    (hSlot : Trusted.MirSemantics.getElem? locals 2 =
      some (.immediate (some (.ptr p))))
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid mem.allocations = some a)
    (hLive : a.live = true)
    (hInB : isInBounds a p.offsetBytes.toNat 1 = true)
    (hByte : Trusted.MirSemantics.getElem? a.bytes p.offsetBytes.toNat =
      some (.init b)) :
    evalRvalueV2 bodyLocals locals mem (.int .i8 false)
        (.use (.copy ⟨2, [.deref]⟩)) =
      .ok (.scalar (mkUint .i8 b.toNat), locals, mem) := by
  have hDropTake : ((a.bytes.drop p.offsetBytes.toNat).take 1) = [.init b] := by
    have hGo : ∀ (xs : List AllocByte) (n : Nat),
        Trusted.MirSemantics.getElem? xs n = some (.init b) →
        (xs.drop n).take 1 = [.init b] := by
      intro xs n
      induction xs generalizing n with
      | nil => intro hg; cases n <;> cases hg
      | cons _ rest ih =>
        cases n with
        | zero => intro hg; injection hg with hEq; subst hEq; rfl
        | succ k => intro hg; exact ih k hg
    exact hGo a.bytes p.offsetBytes.toNat hByte
  have hRead : readBytes mem ⟨aid, p.offsetBytes.toNat⟩ 1 0 = .ok [.init b] := by
    unfold readBytes
    rw [hFind]
    dsimp only
    have hAl : isAligned a p.offsetBytes.toNat 0 = true := by
      unfold isAligned
      rw [Nat.ble_eq_true_of_le (Nat.zero_le a.alignLog2),
        (rfl : Nat.pow 2 0 = 1),
        Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ
          (nat_mod_lt p.offsetBytes.toNat (Nat.zero_lt_succ 0)))]
      rfl
    rw [hLive, hInB, hAl, hDropTake]
    rfl
  have hDec : decodeValV2 profileV2TargetEndian (.int .i8 false) [.init b] =
      .ok (some (.scalar (mkUint .i8 b.toNat))) := by
    have hBLt : b.toNat < uintMod .i8 := by
      change b.toNat < 256; exact b.toBitVec.isLt
    have hTr : truncateBits .i8 (BitVec.ofNat 128 b.toNat) =
        BitVec.ofNat 128 b.toNat := stdlib_truncateBits_ofNat_of_lt hBLt
    have hBne : (truncateBits .i8 (BitVec.ofNat 128 b.toNat) !=
        BitVec.ofNat 128 b.toNat) = false := by
      rw [hTr]; unfold bne; rw [beq_self_eq_true]; rfl
    have hDecU : decodeUInt .little [b] = b.toNat := by
      change b.toNat + 256 * 0 = b.toNat
      rw [Nat.mul_zero, Nat.add_zero]
    change (match evalConstLit (.int .i8 false)
        (.scalar (BitVec.ofNat 128 (decodeUInt .little [b]))) with
      | Except.ok v => Except.ok (some v)
      | Except.error k => Except.error k) = _
    rw [hDecU]
    change (match (if (truncateBits .i8 (BitVec.ofNat 128 b.toNat) !=
          BitVec.ofNat 128 b.toNat) = true then Except.error FaultKind.unsupported
        else Except.ok (Val.scalar ⟨.i8, false,
          truncateBits .i8 (BitVec.ofNat 128 b.toNat)⟩)) with
      | Except.ok v => Except.ok (some v)
      | Except.error k => Except.error k) = _
    rw [hBne, ite_false_of (fun hc => by cases hc)]
    rfl
  have hLoad : loadIndirectV2 mem (.int .i8 false)
      ⟨aid, p.offsetBytes.toNat⟩ =
      .ok (some (.scalar (mkUint .i8 b.toNat))) := by
    change (match readBytes mem ⟨aid, p.offsetBytes.toNat⟩ 1 0 with
      | Except.error k => Except.error k
      | Except.ok bytes =>
        decodeValV2 profileV2TargetEndian (.int .i8 false) bytes) = _
    rw [hRead]; dsimp only; rw [hDec]
  have hReadPlace : readPlaceV2 bodyLocals locals mem false ⟨2, [.deref]⟩ =
      .ok (.int .i8 false, some (.scalar (mkUint .i8 b.toNat)), locals, mem) := by
    unfold readPlaceV2
    rw [hTy, hSlot]
    change (match p.allocId with
      | none =>
        if Nat.beq p.offsetBytes.toNat 0 || Nat.blt 0 1 ||
            !Nat.beq (Nat.mod p.offsetBytes.toNat (Nat.pow 2 0)) 0 then
          Except.error FaultKind.undefined
        else
          match decodeValV2 profileV2TargetEndian (.int .i8 false) [] with
          | Except.error k => Except.error k
          | Except.ok optVal =>
            Except.ok (MirTy.int IntWidth.i8 false, optVal, locals, mem)
      | some aid =>
        match loadIndirectV2 mem (.int .i8 false)
            ⟨aid, p.offsetBytes.toNat⟩ with
        | Except.error k => Except.error k
        | Except.ok optVal =>
          Except.ok (MirTy.int IntWidth.i8 false, optVal, locals, mem)) = _
    rw [hAid]
    dsimp only
    rw [hLoad]
  unfold evalRvalueV2 evalOperandToSlotV2
  dsimp only
  rw [hReadPlace]
  rfl

/-- `boxReadU8NoDropBody` executes cleanly in Profile v2 on a valid `Box<u8>`
carrying byte `b`, returning `specBoxIntoInner (.scalar (mkUint .i8 b.toNat))`
without running `Drop` (leaving the caller-owned heap allocation `live = true`
rather than retiring it via `dropBoxV2`). -/
theorem boxReadU8NoDrop_exec (cm : CallerMemory) (p : PtrVal) (aid : AllocId)
    (a : Allocation) (b : UInt8)
    (hCM : validCallerMemory cm = true) (hPtrW : p.width = .isize)
    (hBoxRef : refsValidInMem (entryMemoryWithCaller cm) (.box (.int .i8 false))
      (.boxPtr p none) = true)
    (hBoxDisj : spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller cm) [.box (.int .i8 false)]
        [.boxPtr p none]) = true)
    (hRef : refValidInMem (entryMemoryWithCaller cm) .shared (.int .i8 false)
      (.ptr p) = .ok ())
    (hAid : p.allocId = some aid)
    (hFind : findAllocation aid (entryMemoryWithCaller cm).allocations = some a)
    (hLive : a.live = true)
    (hInB : isInBounds a p.offsetBytes.toNat 1 = true)
    (hByte : Trusted.MirSemantics.getElem? a.bytes p.offsetBytes.toNat =
      some (.init b)) :
    PureStdlibResultV2 boxReadU8NoDropBody
      { args := [.boxPtr p none], callerMem := cm }
      (specBoxIntoInner (.scalar (mkUint .i8 b.toNat))) := by
  have hChkBox : checkValV2 (.boxPtr p none) (.box (.int .i8 false)) = true := by
    change IntWidth.beq p.width .isize = true
    rw [hPtrW]; rfl
  have hChkArgs : checkArgsMatchV2 [.boxPtr p none]
      [.box (.int .i8 false)] = true := by
    unfold checkArgsMatchV2
    change checkValV2 (.boxPtr p none) (.box (.int .i8 false)) && true = true
    rw [hChkBox]; rfl
  have hRefsList : refsValidInMemList (entryMemoryWithCaller cm)
      [.box (.int .i8 false)] [.boxPtr p none] = true := by
    unfold refsValidInMemList; rw [hBoxRef]; rfl
  have hInit : initStateV2 (stdlibProg boxReadU8NoDropBody)
      { args := [.boxPtr p none], callerMem := cm } =
      .ok (stdlibState cm 0 0
        [.immediate none, .immediate (some (.boxPtr p none)),
         .immediate none]) :=
    stdlib_init_ok hCM
      rfl rfl rfl rfl rfl rfl rfl hChkArgs hRefsList hBoxDisj rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hCastRv : evalRvalueV2 boxReadU8NoDropBody.locals
      [.immediate none, .immediate (some (.boxPtr p none)), .immediate none]
      (entryMemoryWithCaller cm) (.ref .shared (.int .i8 false))
      (.cast .boxAsRef (.copy ⟨1, []⟩) (.ref .shared (.int .i8 false))) =
      .ok (.ptr p,
        [.immediate none, .immediate (some (.boxPtr p none)), .immediate none],
        entryMemoryWithCaller cm) := by
    have hOp : evalOperandToSlotV2 boxReadU8NoDropBody.locals
        [.immediate none, .immediate (some (.boxPtr p none)), .immediate none]
        (entryMemoryWithCaller cm) (.copy ⟨1, []⟩) =
        .ok (.box (.int .i8 false), some (.boxPtr p none),
          [.immediate none, .immediate (some (.boxPtr p none)), .immediate none],
          entryMemoryWithCaller cm) := rfl
    unfold evalRvalueV2
    dsimp only
    rw [hOp]
    dsimp only
    rw [evalCastKindV2_boxAsRef_sized rfl hRef]
  apply runsV2_step (s' := stdlibState cm 0 1
    [.immediate none, .immediate (some (.boxPtr p none)),
     .immediate (some (.ptr p))])
  · exact stdlib_assign_local_ok rfl rfl rfl hCastRv
      (stdlib_writePlaceDestV2_local_imm hChkBox rfl rfl) rfl
  apply runsV2_step (s' := stdlibState cm 0 2
    [.immediate (some (.scalar (mkUint .i8 b.toNat))),
     .immediate (some (.boxPtr p none)),
     .immediate (some (.ptr p))])
  · exact stdlib_assign_local_ok rfl rfl rfl
      (evalRvalueV2_deref_ref_u8 rfl rfl hAid hFind hLive hInB hByte)
      (stdlib_writePlaceDestV2_local_imm (checkValV2_mkUint .i8 b.toNat)
        rfl rfl)
      rfl
  apply runsV2_done
      (out := .returned ⟨.scalar (mkUint .i8 b.toNat), cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · rfl

/-! ## `AllocContracts` Characterizations & Profile v2 Spec Bridges -/

/-- Characterization of trusted `CoreCallOp.vecNew`: constructs an empty `Vec`
with `len = 0 = specVecLen specVecNew`, `cap = 0`, dangling aligned pointer,
and unchanged memory. -/
theorem allocCall_vecNew_ok {m : MemoryState} {elem : MirTy} {lay : LayoutData}
    (hOwned : isOwnedDataTyV2 elem = true)
    (hLay : layoutOfTyV2 elem = some lay) :
    execAllocCoreCallInfallible m (.vecNew elem) [] (.vec elem) =
      some (.ok (.vec (danglingAligned lay.alignLog2) 0 0, m)) := by
  unfold execAllocCoreCallInfallible evalVecNew
  dsimp only
  have hNotDst : (!MirTy.beq (.vec elem) (.vec elem)) = false := by
    unfold MirTy.beq; rw [mirTy_beq_refl elem]; rfl
  have hNotOwned : (!isOwnedDataTyV2 elem) = false := by
    rw [hOwned]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc),
    hNotOwned, ite_false_of (fun hc => by cases hc), hLay]

/-- Characterization of trusted `CoreCallOp.vecWithCapacity` when
`cap * elemSize ≥ isizeMaxBytes`: panics cleanly (`CoreCallOutcome.panicked`).
-/
theorem allocCall_vecWithCapacity_panics_of_overflow {m : MemoryState}
    {elem : MirTy} {lay : LayoutData} {capSv : ScalarVal}
    (hOwned : isOwnedDataTyV2 elem = true)
    (hLay : layoutOfTyV2 elem = some lay)
    (hOvf : isizeMaxBytes ≤ (UInt64.ofNat capSv.bits.toNat).toNat * lay.size) :
    execAllocCoreCallOutcome m (.vecWithCapacity elem)
        [(.int .isize false, .scalar capSv)] (.vec elem) =
      some .panicked := by
  unfold execAllocCoreCallOutcome evalVecWithCapacityOutcome
  dsimp only
  have hNotDst : (!MirTy.beq (.vec elem) (.vec elem)) = false := by
    unfold MirTy.beq; rw [mirTy_beq_refl elem]; rfl
  have hNotOwned : (!isOwnedDataTyV2 elem) = false := by
    rw [hOwned]; rfl
  have hNotBlt : (!Nat.blt ((UInt64.ofNat capSv.bits.toNat).toNat * lay.size)
      isizeMaxBytes) = true := by
    rw [(nat_blt_false_iff _ _).mpr hOvf]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  rw [hNotOwned, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  rw [hNotBlt]
  rfl

/-- Characterization of trusted `CoreCallOp.vecWithCapacity` when `cap = 0` or
`lay.size = 0`: succeeds with empty `(0, 0)` handle and unchanged memory. -/
theorem allocCall_vecWithCapacity_zero_ok {m : MemoryState} {elem : MirTy}
    {lay : LayoutData} {capSv : ScalarVal}
    (hOwned : isOwnedDataTyV2 elem = true)
    (hLay : layoutOfTyV2 elem = some lay)
    (hZero : (UInt64.ofNat capSv.bits.toNat).toNat * lay.size = 0) :
    execAllocCoreCallOutcome m (.vecWithCapacity elem)
        [(.int .isize false, .scalar capSv)] (.vec elem) =
      some (.ok (.vec (danglingAligned lay.alignLog2) 0 0) m) := by
  unfold execAllocCoreCallOutcome evalVecWithCapacityOutcome
  dsimp only
  have hNotDst : (!MirTy.beq (.vec elem) (.vec elem)) = false := by
    unfold MirTy.beq; rw [mirTy_beq_refl elem]; rfl
  have hNotOwned : (!isOwnedDataTyV2 elem) = false := by
    rw [hOwned]; rfl
  have hLt : (UInt64.ofNat capSv.bits.toNat).toNat * lay.size <
      isizeMaxBytes := by
    rw [hZero]; exact (nat_blt_iff _ _).mp rfl
  have hNotBlt : (!Nat.blt ((UInt64.ofNat capSv.bits.toNat).toNat * lay.size)
      isizeMaxBytes) = false := by
    rw [(nat_blt_iff _ _).mpr hLt]; rfl
  have hBeq0 : Nat.beq ((UInt64.ofNat capSv.bits.toNat).toNat * lay.size) 0 =
      true := (nat_beq_iff _ 0).mpr hZero
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  rw [hNotOwned, ite_false_of (fun hc => by cases hc), hLay]
  dsimp only
  rw [hNotBlt, ite_false_of (fun hc => by cases hc), hBeq0]
  rfl

/-- Bridge between trusted `CoreCallOp.vecLen` and `specVecLen`: returns
`usizeScalarVal v.len.toNat` (`= usizeScalarVal (specVecLen xs)` when
`xs.length = v.len.toNat`) with memory unchanged. -/
theorem allocCall_vecLen_eq_spec {α : Type} {m : MemoryState}
    {reqMut : Mutability} {elem : MirTy} {selfPtr : PtrVal}
    {v : VecModel} {xs : List α}
    (hRead : readVecFromRef m false elem selfPtr = .ok v)
    (hLen : xs.length = v.len.toNat) :
    execAllocCoreCallInfallible m .vecLen
        [(.ref reqMut (.vec elem), .ptr selfPtr)] (.int .isize false) =
      some (.ok (usizeScalarVal (specVecLen xs), m)) := by
  unfold execAllocCoreCallInfallible evalVecLen specVecLen
  dsimp only
  have hNotDst : (!MirTy.beq (.int .isize false) (.int .isize false)) =
      false := by
    rw [mirTy_int_beq_refl .isize false]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc), hRead, hLen]

/-- Bridge between trusted `CoreCallOp.vecDeref` (`Vec::as_slice`) and slice
representation: returns `.slicePtr v.ptr v.len` with unchanged memory,
preserving length `v.len.toNat`. -/
theorem allocCall_vecDeref_eq_asSlice {m : MemoryState} {reqMut : Mutability}
    {elem : MirTy} {selfPtr : PtrVal} {v : VecModel}
    (hRead : readVecFromRef m false elem selfPtr = .ok v)
    (hSlice : refValidInMem m .shared (.slice elem)
      (.slicePtr v.ptr v.len) = .ok ()) :
    execAllocCoreCallInfallible m .vecDeref
        [(.ref reqMut (.vec elem), .ptr selfPtr)] (.ref .shared (.slice elem)) =
      some (.ok (.slicePtr v.ptr v.len, m)) := by
  unfold execAllocCoreCallInfallible evalVecDeref
  dsimp only
  have hNotDst : (!MirTy.beq (.ref .shared (.slice elem))
      (.ref .shared (.slice elem))) = false := by
    rw [mirTy_ref_beq_refl .shared (.slice elem)]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  have hMutF : Mutability.beq .shared .mut = false := rfl
  rw [hMutF, hRead]
  dsimp only
  rw [hSlice]

/-- In-bounds composition bridge for shared `Vec::split_at`
(`(&*vec).split_at(mid)`): dereferencing a valid `&Vec` via
`CoreCallOp.vecDeref` yields shared `.slicePtr v.ptr v.len`, and invoking
`CoreCallOp.sliceSplitAt` on that shared slice yields prefix/suffix slice
pointers matching `specVecSplitAt xs mid = some (pre, suf)` (see
`allocCall_vecDeref_splitAt_panics_bridge` for the `none` / `.panicked` case).
-/
theorem allocCall_vecDeref_splitAt_bridge {α : Type} {m : MemoryState}
    {elem : MirTy} {lay : LayoutData}
    {selfPtr p' : PtrVal} {v : VecModel} {mid : Nat} {xs pre suf : List α}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hRead : readVecFromRef m false elem selfPtr = .ok v)
    (hSlice : refValidInMem m .shared (.slice elem)
      (.slicePtr v.ptr v.len) = .ok ())
    (hLen : xs.length = v.len.toNat)
    (hSome : specVecSplitAt xs mid = some (pre, suf))
    (hLay : layoutOfTyV2 elem = some lay)
    (hAdd : ptrAddInMem m lay.size v.ptr mid = .ok p') :
    execAllocCoreCallInfallible m .vecDeref
        [(.ref .shared (.vec elem), .ptr selfPtr)]
        (.ref .shared (.slice elem)) =
      some (.ok (.slicePtr v.ptr v.len, m)) ∧
    execSliceSplitAtOutcome m .shared .shared elem v.ptr v.len mid =
      .ok (.tuple [.slicePtr v.ptr (UInt64.ofNat pre.length),
        .slicePtr p' (UInt64.ofNat suf.length)]) m :=
  ⟨allocCall_vecDeref_eq_asSlice hRead hSlice,
   coreCall_sliceSplitAt_ok_of_spec_some hElem rfl hSlice hLen hSome
     hLay hAdd⟩

/-- Out-of-bounds panic bridge for shared `Vec::split_at`
(`(&*vec).split_at(mid)`): when `specVecSplitAt xs mid = none`, dereferencing
via `CoreCallOp.vecDeref` yields shared `.slicePtr v.ptr v.len` and invoking
`CoreCallOp.sliceSplitAt` panics cleanly (`.panicked`). -/
theorem allocCall_vecDeref_splitAt_panics_bridge {α : Type} {m : MemoryState}
    {elem : MirTy} {selfPtr : PtrVal} {v : VecModel} {mid : Nat} {xs : List α}
    (hElem : isSizedNoRefV2Ty elem = true)
    (hRead : readVecFromRef m false elem selfPtr = .ok v)
    (hSlice : refValidInMem m .shared (.slice elem)
      (.slicePtr v.ptr v.len) = .ok ())
    (hLen : xs.length = v.len.toNat)
    (hNone : specVecSplitAt xs mid = none) :
    execAllocCoreCallInfallible m .vecDeref
        [(.ref .shared (.vec elem), .ptr selfPtr)]
        (.ref .shared (.slice elem)) =
      some (.ok (.slicePtr v.ptr v.len, m)) ∧
    execSliceSplitAtOutcome m .shared .shared elem v.ptr v.len mid =
      .panicked :=
  ⟨allocCall_vecDeref_eq_asSlice hRead hSlice,
   coreCall_sliceSplitAt_panics_of_spec_none hElem rfl hSlice hLen hNone⟩

private theorem readVecFromRef_elem {m : MemoryState} {reqMut : Bool}
    {elem : MirTy} {selfPtr : PtrVal} {v : VecModel}
    (hRead : readVecFromRef m reqMut elem selfPtr = .ok v) :
    v.elem = elem := by
  unfold readVecFromRef at hRead
  cases hOwn : isOwnedDataTyV2 elem with
  | false =>
    rw [hOwn, ite_true_of (by decide)] at hRead
    cases hRead
  | true =>
    rw [hOwn, ite_false_of (fun hc => by cases hc)] at hRead
    dsimp only at hRead
    cases hRef : refValidInMem m
        (if reqMut then Mutability.mut else Mutability.shared)
        (.vec elem) (.ptr selfPtr) with
    | error _ => rw [hRef] at hRead; cases hRead
    | ok u =>
      cases u
      rw [hRef] at hRead
      cases hAid : selfPtr.allocId with
      | none => rw [hAid] at hRead; cases hRead
      | some aid =>
        rw [hAid] at hRead
        dsimp only at hRead
        cases hLd : loadIndirectV2 m (.vec elem)
            ⟨aid, selfPtr.offsetBytes.toNat⟩ with
        | error _ => rw [hLd] at hRead; cases hRead
        | ok opt =>
          rw [hLd] at hRead
          cases opt with
          | none => cases hRead
          | some val =>
            cases val with
            | vec bufPtr cap len =>
              dsimp only at hRead
              cases hV : vecValidInMem m reqMut ⟨elem, bufPtr, cap, len⟩ with
              | error _ => rw [hV] at hRead; cases hRead
              | ok u2 =>
                cases u2
                rw [hV] at hRead
                injection hRead with hEq
                rw [← hEq]
            | scalar _ | ptr _ | slicePtr _ _ | boxPtr _ _ | rangeTo _
            | rangeFrom _ | range _ _ | optionVal _ | bool _ | char _
            | ordering _ | unit | enumVal _ _ | adtVal _ _ | tuple _
            | array _ | bytes _ => cases hRead

/-- In-capacity fast-path law for `CoreCallOp.vecPush`: when
`v.len.toNat + 1 ≤ v.cap.toNat` and `0 < lay.size`, `evalVecPushOutcome` does
not reallocate (`ptr` and `cap` unchanged), writes `val` at offset
`v.ptr.offsetBytes + v.len * lay.size`, increments `len` to `v.len.toNat + 1`,
and frames every allocation distinct from `bufAid` and `selfAid`. -/
theorem allocCall_vecPush_inCap_ok {m m1 m2 : MemoryState} {elem : MirTy}
    {lay : LayoutData} {selfPtr : PtrVal} {selfAid bufAid id : AllocId}
    {value : Val} {valBytes : List AllocByte} {v : VecModel}
    (hChk : checkValV2 value elem = true)
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian elem value = .ok valBytes)
    (hInCap : v.len.toNat + 1 ≤ v.cap.toNat)
    (hPosSz : 0 < lay.size)
    (hBufAid : v.ptr.allocId = some bufAid)
    (hSelfAid : selfPtr.allocId = some selfAid)
    (hWrBuf : writeBytes m ⟨bufAid, v.ptr.offsetBytes.toNat +
      v.len.toNat * lay.size⟩ lay.alignLog2 valBytes = .ok m1)
    (hWrSelf : storeIndirectV2 m1 (.vec elem)
      ⟨selfAid, selfPtr.offsetBytes.toNat⟩
      (VecModel.toVal { v with len := UInt64.ofNat (v.len.toNat + 1) }) =
      .ok m2)
    (hNeBuf : bufAid ≠ id) (hNeSelf : selfAid ≠ id) :
    execAllocCoreCallOutcome m .vecPush
        [(.ref .mut (.vec elem), .ptr selfPtr), (elem, value)] .unit =
      some (.ok .unit m2) ∧
    m2.nextAllocId = m.nextAllocId ∧
    findAllocation id m2.allocations = findAllocation id m.allocations := by
  have hNotDst : (!MirTy.beq .unit .unit) = false := rfl
  have hNotVal : (!MirTy.beq elem elem) = false := by
    rw [mirTy_beq_refl elem]; rfl
  have hNotChk : (!checkValV2 value elem) = false := by
    rw [hChk]; rfl
  have hNotSz0 : Nat.beq lay.size 0 = false := by
    cases h : Nat.beq lay.size 0 with
    | false => rfl
    | true =>
      have h0 := (nat_beq_iff lay.size 0).mp h
      rw [h0] at hPosSz; cases hPosSz
  have hEns : ensureVecCapacityOutcome m lay v (v.len.toNat + 1) =
      some (.ok (m, v)) := by
    unfold ensureVecCapacityOutcome
    have hLeLen : Nat.ble v.len.toNat (v.len.toNat + 1) = true :=
      Nat.ble_eq_true_of_le (Nat.le_succ v.len.toNat)
    have hNotBleLen : (!Nat.ble v.len.toNat (v.len.toNat + 1)) = false := by
      rw [hLeLen]; rfl
    have hBleCap : Nat.ble (v.len.toNat + 1) v.cap.toNat = true :=
      Nat.ble_eq_true_of_le hInCap
    rw [hNotBleLen, ite_false_of (fun hc => by cases hc), hNotSz0]
    dsimp only
    rw [hBleCap]
    rfl
  have hExec : execAllocCoreCallOutcome m .vecPush
      [(.ref .mut (.vec elem), .ptr selfPtr), (elem, value)] .unit =
      some (.ok .unit m2) := by
    unfold execAllocCoreCallOutcome evalVecPushOutcome
    dsimp only
    rw [hNotDst, hNotVal, ite_false_of (fun hc => by cases hc)]
    rw [hNotChk, ite_false_of (fun hc => by cases hc)]
    rw [hRead, hLay, hEnc]
    dsimp only
    rw [hEns]
    dsimp only
    rw [hNotSz0, ite_false_of (fun hc => by cases hc), hBufAid]
    dsimp only
    rw [hWrBuf]
    dsimp only
    unfold unitOutcomeOfExcept writeVecToRef
    rw [hSelfAid]
    dsimp only
    have hVElem := readVecFromRef_elem hRead
    rw [hVElem]
    rw [hVElem] at hWrSelf
    rw [hWrSelf]
  have ⟨hNext1, hFind1⟩ := writeBytes_frame hWrBuf hNeBuf
  have ⟨hNext2, hFind2⟩ := storeIndirectV2_frame hWrSelf hNeSelf
  exact ⟨hExec, by rw [hNext2, hNext1], by rw [hFind2, hFind1]⟩

/-- Bounds/panic law for `CoreCallOp.vecPush` when capacity is exhausted and
`vecGrowCap` overflows (`none`): returns `.panicked`. -/
theorem allocCall_vecPush_panics_of_overflow {m : MemoryState} {elem : MirTy}
    {lay : LayoutData} {selfPtr : PtrVal} {value : Val}
    {valBytes : List AllocByte} {v : VecModel}
    (hChk : checkValV2 value elem = true)
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian elem value = .ok valBytes)
    (hPosSz : 0 < lay.size)
    (hCapFull : v.cap.toNat < v.len.toNat + 1)
    (hGrowNone : vecGrowCap lay.size v.cap.toNat (v.len.toNat + 1) = none) :
    execAllocCoreCallOutcome m .vecPush
        [(.ref .mut (.vec elem), .ptr selfPtr), (elem, value)] .unit =
      some .panicked := by
  have hNotDst : (!MirTy.beq .unit .unit) = false := rfl
  have hNotVal : (!MirTy.beq elem elem) = false := by
    rw [mirTy_beq_refl elem]; rfl
  have hNotChk : (!checkValV2 value elem) = false := by
    rw [hChk]; rfl
  have hNotSz0 : Nat.beq lay.size 0 = false := by
    cases h : Nat.beq lay.size 0 with
    | false => rfl
    | true =>
      have h0 := (nat_beq_iff lay.size 0).mp h
      rw [h0] at hPosSz; cases hPosSz
  have hEns : ensureVecCapacityOutcome m lay v (v.len.toNat + 1) = none := by
    unfold ensureVecCapacityOutcome
    have hLeLen : Nat.ble v.len.toNat (v.len.toNat + 1) = true :=
      Nat.ble_eq_true_of_le (Nat.le_succ v.len.toNat)
    have hNotBleLen : (!Nat.ble v.len.toNat (v.len.toNat + 1)) = false := by
      rw [hLeLen]; rfl
    have hNotCap : Nat.ble (v.len.toNat + 1) v.cap.toNat = false :=
      (nat_ble_false_iff (v.len.toNat + 1) v.cap.toNat).mpr hCapFull
    rw [hNotBleLen, ite_false_of (fun hc => by cases hc), hNotSz0]
    dsimp only
    rw [hNotCap]
    rw [hGrowNone]
    rfl
  unfold execAllocCoreCallOutcome evalVecPushOutcome
  dsimp only
  rw [hNotDst, hNotVal, hNotChk]
  rw [hRead, hLay, hEnc]
  dsimp only
  rw [hEns]
  rfl

/-- Truncation / `clear` law via `CoreCallOp.vecResize`: when
`newLen ≤ v.len` (including `newLen = 0` for `Vec::clear`), `vecResize`
performs zero reallocation, preserves `v.ptr` and `v.cap`, updates `len` to
`newLen` (`specVecTruncate`), and frames all other allocations `id ≠ selfAid`.
-/
theorem allocCall_vecResize_truncate_ok {m m1 : MemoryState} {elem : MirTy}
    {lay : LayoutData} {selfPtr : PtrVal} {selfAid id : AllocId}
    {lenSv : ScalarVal} {fillVal : Val} {valBytes : List AllocByte}
    {v : VecModel}
    (hData : isSupportedV2DataTy elem = true)
    (hChk : checkValV2 fillVal elem = true)
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian elem fillVal = .ok valBytes)
    (hTrunc : (UInt64.ofNat lenSv.bits.toNat).toNat ≤ v.len.toNat)
    (hSelfAid : selfPtr.allocId = some selfAid)
    (hWrSelf : storeIndirectV2 m (.vec elem)
      ⟨selfAid, selfPtr.offsetBytes.toNat⟩
      (VecModel.toVal { v with len := UInt64.ofNat lenSv.bits.toNat }) =
      .ok m1)
    (hNeSelf : selfAid ≠ id) :
    execAllocCoreCallOutcome m .vecResize
        [(.ref .mut (.vec elem), .ptr selfPtr),
         (.int .isize false, .scalar lenSv),
         (elem, fillVal)] .unit =
      some (.ok .unit m1) ∧
    m1.nextAllocId = m.nextAllocId ∧
    findAllocation id m1.allocations = findAllocation id m.allocations := by
  have hNotGuard : (!isSupportedV2DataTy elem || !checkValV2 fillVal elem) =
      false := by
    rw [hData, hChk]; rfl
  have hNotDst : (!MirTy.beq .unit .unit || !MirTy.beq elem elem) = false := by
    rw [mirTy_beq_refl elem]; rfl
  have hBle : Nat.ble (UInt64.ofNat lenSv.bits.toNat).toNat v.len.toNat =
      true := Nat.ble_eq_true_of_le hTrunc
  have hExec : execAllocCoreCallOutcome m .vecResize
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.int .isize false, .scalar lenSv),
       (elem, fillVal)] .unit =
      some (.ok .unit m1) := by
    unfold execAllocCoreCallOutcome evalVecResizeOutcome
    dsimp only
    rw [hNotDst, ite_false_of (fun hc => by cases hc)]
    rw [hNotGuard, ite_false_of (fun hc => by cases hc), hRead, hLay, hEnc]
    dsimp only
    rw [hBle, ite_true_of rfl]
    unfold unitOutcomeOfExcept writeVecToRef
    rw [hSelfAid]
    dsimp only
    have hVElem := readVecFromRef_elem hRead
    rw [hVElem]
    rw [hVElem] at hWrSelf
    rw [hWrSelf]
  have ⟨hNext, hFind⟩ := storeIndirectV2_frame hWrSelf hNeSelf
  exact ⟨hExec, hNext, hFind⟩

/-- Frame / no-op law for `CoreCallOp.vecExtendFromSlice` on an empty source
slice (`srcLen = 0`): preserves `v.len` (`specVecExtendFromSlice xs [] = xs`),
writes only the `Vec` header, and frames other allocations. -/
theorem allocCall_vecExtendFromSlice_nil_ok {m m1 : MemoryState} {elem : MirTy}
    {lay : LayoutData} {selfPtr srcPtr : PtrVal} {selfAid id : AllocId}
    {v : VecModel} {srcLen : UInt64}
    (hData : isSupportedV2DataTy elem = true)
    (hRead : readVecFromRef m true elem selfPtr = .ok v)
    (hSrc : heapBufValidInMem m false elem srcPtr srcLen srcLen = .ok ())
    (hLay : layoutOfTyV2 elem = some lay)
    (hSrcZero : srcLen.toNat = 0)
    (hSelfAid : selfPtr.allocId = some selfAid)
    (hWrSelf : storeIndirectV2 m (.vec elem)
      ⟨selfAid, selfPtr.offsetBytes.toNat⟩
      (VecModel.toVal { v with len := UInt64.ofNat v.len.toNat }) =
      .ok m1)
    (hNeSelf : selfAid ≠ id) :
    execAllocCoreCallOutcome m .vecExtendFromSlice
        [(.ref .mut (.vec elem), .ptr selfPtr),
         (.ref .shared (.slice elem), .slicePtr srcPtr srcLen)] .unit =
      some (.ok .unit m1) ∧
    m1.nextAllocId = m.nextAllocId ∧
    findAllocation id m1.allocations = findAllocation id m.allocations := by
  have hNotDst : (!MirTy.beq .unit .unit || !MirTy.beq elem elem) = false := by
    rw [mirTy_beq_refl elem]; rfl
  have hNotData : (!isSupportedV2DataTy elem) = false := by
    rw [hData]; rfl
  have hNewEq : v.len.toNat + srcLen.toNat = v.len.toNat := by
    rw [hSrcZero, Nat.add_zero]
  have hBlt64 : Nat.blt v.len.toNat (Nat.pow 2 64) = true :=
    (nat_blt_iff _ _).mpr (u64_toNat_lt v.len)
  have hNotBlt64 : (!Nat.blt (v.len.toNat + srcLen.toNat) (Nat.pow 2 64)) =
      false := by
    rw [hNewEq, hBlt64]; rfl
  have hEns : ensureVecCapacityOutcome m lay v v.len.toNat =
      some (.ok (m, v)) := by
    unfold ensureVecCapacityOutcome
    have hNotBle : (!Nat.ble v.len.toNat v.len.toNat) = false := by
      rw [Nat.ble_eq_true_of_le (Nat.le_refl v.len.toNat)]; rfl
    rw [hNotBle, ite_false_of (fun hc => by cases hc)]
    cases hSz : Nat.beq lay.size 0 with
    | true =>
      dsimp only
      rw [hBlt64]; rfl
    | false =>
      dsimp only
      have hInv : Nat.ble v.len.toNat v.cap.toNat = true := by
        unfold readVecFromRef at hRead
        cases hO : !isOwnedDataTyV2 elem with
        | true => rw [hO] at hRead; cases hRead
        | false =>
          rw [hO, ite_false_of (fun hc => by cases hc)] at hRead
          dsimp only at hRead
          rw [ite_true_of rfl] at hRead
          cases hRef : refValidInMem m .mut (.vec elem) (.ptr selfPtr) with
          | error _ => rw [hRef] at hRead; cases hRead
          | ok _ =>
            rw [hRef] at hRead; dsimp only at hRead
            cases hA : selfPtr.allocId with
            | none => rw [hA] at hRead; cases hRead
            | some aid =>
              rw [hA] at hRead; dsimp only at hRead
              cases hLd : loadIndirectV2 m (.vec elem)
                  ⟨aid, selfPtr.offsetBytes.toNat⟩ with
              | error _ => rw [hLd] at hRead; cases hRead
              | ok ov =>
                cases ov with
                | none => rw [hLd] at hRead; cases hRead
                | some val =>
                  cases val with
                  | vec bp bc bl =>
                    rw [hLd] at hRead; dsimp only at hRead
                    cases hV : vecValidInMem m true ⟨elem, bp, bc, bl⟩ with
                    | error _ => rw [hV] at hRead; cases hRead
                    | ok _ =>
                      rw [hV] at hRead
                      injection hRead with hEq
                      subst hEq
                      dsimp only
                      unfold vecValidInMem at hV
                      rw [hO, ite_false_of (fun hc => by cases hc)] at hV
                      cases hCap : !Nat.blt bc.toNat isizeMaxBytes with
                      | true => rw [hCap] at hV; cases hV
                      | false =>
                        rw [hCap, ite_false_of (fun hc => by cases hc)] at hV
                        unfold ownedHeapBufValidInMem at hV
                        cases hHB : heapBufValidInMem m true elem bp bc bl with
                        | error _ => rw [hHB] at hV; cases hV
                        | ok _ =>
                          unfold heapBufValidInMem at hHB
                          cases hPW : !IntWidth.beq bp.width .isize with
                          | true => rw [hPW] at hHB; cases hHB
                          | false =>
                            rw [hPW, ite_false_of (fun hc => by cases hc)] at hHB
                            rw [hLay] at hHB; dsimp only at hHB
                            cases hBad : (!Nat.beq lay.size 0 &&
                                !Nat.ble bl.toNat bc.toNat) with
                            | true => rw [hBad] at hHB; cases hHB
                            | false =>
                              have hNotSz : (!Nat.beq lay.size 0) = true := by
                                rw [hSz]; rfl
                              rw [hNotSz] at hBad
                              exact bool_not_false_eq_true hBad
                  | _ => rw [hLd] at hRead; cases hRead
      rw [hInv]; rfl
  have hSrcByte0 : Nat.beq (srcLen.toNat * lay.size) 0 = true := by
    rw [hSrcZero, Nat.zero_mul]; rfl
  have hExec : execAllocCoreCallOutcome m .vecExtendFromSlice
      [(.ref .mut (.vec elem), .ptr selfPtr),
       (.ref .shared (.slice elem), .slicePtr srcPtr srcLen)] .unit =
      some (.ok .unit m1) := by
    unfold execAllocCoreCallOutcome evalVecExtendFromSliceOutcome
    dsimp only
    rw [hNotDst, ite_false_of (fun hc => by cases hc)]
    rw [hNotData, ite_false_of (fun hc => by cases hc), hRead, hSrc, hLay]
    dsimp only
    rw [hNotBlt64, ite_false_of (fun hc => by cases hc)]
    rw [hNewEq, hEns]
    dsimp only
    rw [hSrcByte0, ite_true_of rfl]
    dsimp only
    rw [ite_true_of rfl]
    dsimp only
    unfold unitOutcomeOfExcept writeVecToRef
    rw [hSelfAid]
    dsimp only
    have hVElem := readVecFromRef_elem hRead
    rw [hVElem]
    rw [hVElem] at hWrSelf
    rw [hWrSelf]
  have ⟨hNext, hFind⟩ := storeIndirectV2_frame hWrSelf hNeSelf
  exact ⟨hExec, hNext, hFind⟩

/-- Bounds/panic law for `CoreCallOp.vecIndex`: out-of-bounds index
`v.len.toNat ≤ idx.toNat` panics cleanly (`some .panicked`). -/
theorem allocCall_vecIndex_panics_of_ge {m : MemoryState} {reqMut : Mutability}
    {elem : MirTy} {lay : LayoutData} {selfPtr : PtrVal} {idxSv : ScalarVal}
    {v : VecModel}
    (hRead : readVecFromRef m false elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hGe : v.len.toNat ≤ (UInt64.ofNat idxSv.bits.toNat).toNat) :
    execAllocCoreCallOutcome m .vecIndex
        [(.ref reqMut (.vec elem), .ptr selfPtr),
         (.int .isize false, .scalar idxSv)] (.ref .shared elem) =
      some .panicked := by
  unfold execAllocCoreCallOutcome evalVecIndexOutcome
  dsimp only
  have hNotDst : (!MirTy.beq (.ref .shared elem) (.ref .shared elem)) =
      false := by
    rw [mirTy_ref_beq_refl .shared elem]; rfl
  have hNotBlt : (!Nat.blt (UInt64.ofNat idxSv.bits.toNat).toNat v.len.toNat) =
      true := by
    rw [(nat_blt_false_iff _ _).mpr hGe]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  have hMutF : Mutability.beq .shared .mut = false := rfl
  rw [hMutF, hRead, hLay]
  dsimp only
  rw [hNotBlt]
  rfl

/-- In-bounds law for `CoreCallOp.vecIndex`: when `idx < v.len`, returns the
checked element reference `.ptr elemPtr` with unchanged memory. -/
theorem allocCall_vecIndex_ok {m : MemoryState} {reqMut : Mutability}
    {elem : MirTy} {lay : LayoutData} {selfPtr elemPtr : PtrVal}
    {idxSv : ScalarVal} {v : VecModel}
    (hRead : readVecFromRef m false elem selfPtr = .ok v)
    (hLay : layoutOfTyV2 elem = some lay)
    (hLt : (UInt64.ofNat idxSv.bits.toNat).toNat < v.len.toNat)
    (hAdv : ptrAdvanceElem m lay.size v.ptr
      (UInt64.ofNat idxSv.bits.toNat).toNat = .ok elemPtr)
    (hElemRef : refValidInMem m .shared elem (.ptr elemPtr) = .ok ()) :
    execAllocCoreCallOutcome m .vecIndex
        [(.ref reqMut (.vec elem), .ptr selfPtr),
         (.int .isize false, .scalar idxSv)] (.ref .shared elem) =
      some (.ok (.ptr elemPtr) m) := by
  unfold execAllocCoreCallOutcome evalVecIndexOutcome
  dsimp only
  have hNotDst : (!MirTy.beq (.ref .shared elem) (.ref .shared elem)) =
      false := by
    rw [mirTy_ref_beq_refl .shared elem]; rfl
  have hNotBlt : (!Nat.blt (UInt64.ofNat idxSv.bits.toNat).toNat v.len.toNat) =
      false := by
    rw [(nat_blt_iff _ _).mpr hLt]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  have hMutF : Mutability.beq .shared .mut = false := rfl
  rw [hMutF, hRead, hLay]
  dsimp only
  rw [hNotBlt, ite_false_of (fun hc => by cases hc), hAdv]
  dsimp only
  rw [hElemRef]

/-- Characterization of trusted `CoreCallOp.boxNew` for a zero-sized pointee
(`lay.size = 0`): returns dangling aligned `.boxPtr` with unchanged memory. -/
theorem allocCall_boxNew_zst_ok {m : MemoryState} {pointee : MirTy}
    {lay : LayoutData} {value : Val} {valBytes : List AllocByte}
    (hSized : isUnsizedTy pointee = false)
    (hOwned : isOwnedDataTyV2 pointee = true)
    (hChk : checkValV2 value pointee = true)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian pointee value = .ok valBytes)
    (hZero : lay.size = 0) :
    execAllocCoreCallInfallible m (.boxNew pointee) [(pointee, value)]
        (.box pointee) =
      some (.ok (.boxPtr (danglingAligned lay.alignLog2) none, m)) := by
  unfold execAllocCoreCallInfallible evalBoxNew
  dsimp only
  have hNotHead : (!MirTy.beq pointee pointee ||
      !MirTy.beq (.box pointee) (.box pointee)) = false := by
    rw [mirTy_beq_refl pointee, mirTy_box_beq_refl pointee]; rfl
  have hNotGuard : (isUnsizedTy pointee || !isOwnedDataTyV2 pointee ||
      !checkValV2 value pointee) = false := by
    rw [hSized, hOwned, hChk]; rfl
  have hBeq0 : Nat.beq lay.size 0 = true := (nat_beq_iff _ 0).mpr hZero
  rw [hNotHead, ite_false_of (fun hc => by cases hc),
    hNotGuard, ite_false_of (fun hc => by cases hc), hLay, hEnc]
  dsimp only
  rw [hBeq0]
  rfl

private theorem findAllocation_append_singleton_ne {id : AllocId}
    {a : Allocation} (hNe : a.allocId ≠ id) :
    ∀ (xs : List Allocation),
      findAllocation id (xs ++ [a]) = findAllocation id xs
  | [] => by
    change (if Nat.beq a.allocId id then some a else none) = none
    cases hEq : Nat.beq a.allocId id with
    | false => rfl
    | true => exact False.elim (hNe ((nat_beq_iff _ _).mp hEq))
  | x :: xs => by
    change (if Nat.beq x.allocId id then some x
        else findAllocation id (xs ++ [a])) =
      (if Nat.beq x.allocId id then some x else findAllocation id xs)
    cases Nat.beq x.allocId id with
    | true => rfl
    | false => exact findAllocation_append_singleton_ne hNe xs

/-- Characterization and frame law for trusted `CoreCallOp.boxNew` on a
non-zero-sized pointee (`0 < lay.size`): allocates `m.nextAllocId`, encodes
`value`, advances `nextAllocId` by `1`, and preserves `findAllocation id` for
every `id ≠ m.nextAllocId`. -/
theorem allocCall_boxNew_alloc_ok {m m2 : MemoryState} {pointee : MirTy}
    {lay : LayoutData} {value : Val} {valBytes : List AllocByte}
    {id : AllocId}
    (hSized : isUnsizedTy pointee = false)
    (hOwned : isOwnedDataTyV2 pointee = true)
    (hChk : checkValV2 value pointee = true)
    (hLay : layoutOfTyV2 pointee = some lay)
    (hEnc : encodeValV2 profileV2TargetEndian pointee value = .ok valBytes)
    (hPos : 0 < lay.size)
    (hWr : writeBytes (allocHeapBuffer m lay.size lay.alignLog2).1
      ⟨m.nextAllocId, 0⟩ lay.alignLog2 valBytes = .ok m2)
    (hNe : m.nextAllocId ≠ id) :
    execAllocCoreCallInfallible m (.boxNew pointee) [(pointee, value)]
        (.box pointee) =
      some (.ok (.boxPtr ⟨some m.nextAllocId, 0, .isize⟩ none, m2)) ∧
    m2.nextAllocId = m.nextAllocId + 1 ∧
    findAllocation id m2.allocations = findAllocation id m.allocations := by
  have hExec : execAllocCoreCallInfallible m (.boxNew pointee)
      [(pointee, value)] (.box pointee) =
      some (.ok (.boxPtr ⟨some m.nextAllocId, 0, .isize⟩ none, m2)) := by
    unfold execAllocCoreCallInfallible evalBoxNew
    dsimp only
    have hNotHead : (!MirTy.beq pointee pointee ||
        !MirTy.beq (.box pointee) (.box pointee)) = false := by
      rw [mirTy_beq_refl pointee, mirTy_box_beq_refl pointee]; rfl
    have hNotGuard : (isUnsizedTy pointee || !isOwnedDataTyV2 pointee ||
        !checkValV2 value pointee) = false := by
      rw [hSized, hOwned, hChk]; rfl
    have hNot0 : Nat.beq lay.size 0 = false := by
      cases h : Nat.beq lay.size 0 with
      | false => rfl
      | true =>
        have h0 := (nat_beq_iff lay.size 0).mp h
        rw [h0] at hPos; cases hPos
    rw [hNotHead, ite_false_of (fun hc => by cases hc),
      hNotGuard, ite_false_of (fun hc => by cases hc), hLay, hEnc]
    dsimp only
    rw [hNot0, ite_false_of (fun hc => by cases hc)]
    unfold allocHeapBuffer MemoryState.reserveAllocId
    unfold allocHeapBuffer MemoryState.reserveAllocId at hWr
    dsimp only
    dsimp only at hWr
    rw [hWr]
  have ⟨hNext, hFind⟩ := writeBytes_frame hWr hNe
  have hNext1 : (allocHeapBuffer m lay.size lay.alignLog2).1.nextAllocId =
      m.nextAllocId + 1 := rfl
  have hFind1 : findAllocation id
      (allocHeapBuffer m lay.size lay.alignLog2).1.allocations =
      findAllocation id m.allocations :=
    findAllocation_append_singleton_ne hNe m.allocations
  exact ⟨hExec, by rw [hNext, hNext1], by rw [hFind, hFind1]⟩

/-- Characterization of trusted `CoreCallOp.boxDeref` on a sized `Box<pt>`:
returns `.ptr b.ptr` with memory unchanged. -/
theorem allocCall_boxDeref_sized_ok {m : MemoryState} {reqMut : Mutability}
    {pointee : MirTy} {selfPtr : PtrVal} {b : BoxModel}
    (hRead : readBoxFromRef m false pointee selfPtr = .ok b)
    (hBpt : b.pointee = pointee) (hBLen : b.len = none)
    (hSized : isUnsizedTy pointee = false)
    (hRef : refValidInMem m .shared pointee (.ptr b.ptr) = .ok ()) :
    execAllocCoreCallInfallible m .boxDeref
        [(.ref reqMut (.box pointee), .ptr selfPtr)] (.ref .shared pointee) =
      some (.ok (.ptr b.ptr, m)) := by
  unfold execAllocCoreCallInfallible evalBoxDeref
  dsimp only
  have hNotDst : (!MirTy.beq (.ref .shared pointee) (.ref .shared pointee)) =
      false := by
    rw [mirTy_ref_beq_refl .shared pointee]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  have hMutF : Mutability.beq .shared .mut = false := rfl
  rw [hMutF, hRead]
  dsimp only
  rw [hBpt, hBLen]
  cases hMatch : pointee with
  | slice _ | str => rw [hMatch] at hSized; cases hSized
  | bool | int _ _ | nonZero _ _ | float _ | unit | never | char | ordering | enum _
  | array _ _ | rawPtr _ _ | ref _ _ | box _ | vec _ | option _
  | rangeTo _ | rangeFrom _ | range _ | tuple _ | struct_ _ _
  | adtEnum _ _ | recAdt _ _ | recSelf _ | unsupported =>
    dsimp only
    rw [← hMatch, hSized, ite_false_of (fun hc => by cases hc)]
    rw [hRef]

/-- Characterization of trusted `CoreCallOp.boxDeref` on `Box<[elem]>`:
returns `.slicePtr b.ptr len` with memory unchanged. -/
theorem allocCall_boxDeref_slice_ok {m : MemoryState} {reqMut : Mutability}
    {elem : MirTy} {selfPtr : PtrVal} {b : BoxModel} {len : UInt64}
    (hRead : readBoxFromRef m false (.slice elem) selfPtr = .ok b)
    (hBpt : b.pointee = .slice elem) (hBLen : b.len = some len)
    (hRef : refValidInMem m .shared (.slice elem) (.slicePtr b.ptr len) = .ok ()) :
    execAllocCoreCallInfallible m .boxDeref
        [(.ref reqMut (.box (.slice elem)), .ptr selfPtr)]
        (.ref .shared (.slice elem)) =
      some (.ok (.slicePtr b.ptr len, m)) := by
  unfold execAllocCoreCallInfallible evalBoxDeref
  dsimp only
  have hNotDst : (!MirTy.beq (.ref .shared (.slice elem))
      (.ref .shared (.slice elem))) = false := by
    rw [mirTy_ref_beq_refl .shared (.slice elem)]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  have hMutF : Mutability.beq .shared .mut = false := rfl
  rw [hMutF, hRead]
  dsimp only
  rw [hBpt, hBLen]
  dsimp only
  rw [hRef]

/-- Characterization of trusted `CoreCallOp.boxFromVec` when `cap = len` (or
`lay.size = 0`): converts `Vec<elem>` into `Box<[elem]>` without reallocation,
preserving `ptr`, `len`, and `m`. -/
theorem allocCall_boxFromVec_noShrink_ok {m : MemoryState} {elem : MirTy}
    {lay : LayoutData} {ptr : PtrVal} {cap len : UInt64}
    (hValid : vecValidInMem m true ⟨elem, ptr, cap, len⟩ = .ok ())
    (hLay : layoutOfTyV2 elem = some lay)
    (hNoShrink : (Nat.beq lay.size 0 || Nat.beq cap.toNat len.toNat) = true) :
    execAllocCoreCallInfallible m .boxFromVec
        [(.vec elem, .vec ptr cap len)] (.box (.slice elem)) =
      some (.ok (.boxPtr ptr (some len), m)) := by
  unfold execAllocCoreCallInfallible evalBoxFromVec
  dsimp only
  have hNotDst : (!MirTy.beq (.box (.slice elem)) (.box (.slice elem))) =
      false := by
    rw [mirTy_box_beq_refl (.slice elem)]; rfl
  rw [hNotDst, ite_false_of (fun hc => by cases hc)]
  rw [hValid, hLay]
  dsimp only
  rw [hNoShrink]
  rfl

/-- Profile v2 `Body` calling `CoreCallOp.vecNew elem` and returning the empty
`Vec<elem>`. Locals: `_0 : Vec<elem>`. -/
@[expose] noncomputable def vecNewCallBody (elem : MirTy) : Body :=
  { identity := "anneal::stdlib_model::alloc::vec_new_call"
    argumentCount := 0
    isUnsafe := false
    isExternal := false
    abi := .rust
    locals := [.vec elem]
    basicBlocks := [
      { statements := []
        terminator := .coreCall (.vecNew elem) [] ⟨0, []⟩ (some 1) .continue_ },
      { statements := []
        terminator := .return_ }
    ] }

/-- Executing `vecNewCallBody elem` in Profile v2 terminates cleanly with an
empty `Vec` (`cap = 0`, `len = 0 = specVecLen specVecNew`) and unchanged
caller memory. -/
theorem vecNewCall_exec (cm : CallerMemory) (elem : MirTy) (lay : LayoutData)
    (hCM : validCallerMemory cm = true)
    (hOwned : isOwnedDataTyV2 elem = true)
    (hNoRaw : tyHasRawPtrV2 elem = false)
    (hClosed : recTyWfV2 none elem = true)
    (hNoHeap : tyHasHeapHandleV2 elem = false)
    (hLay : layoutOfTyV2 elem = some lay)
    (hAlBound : lay.alignLog2 ≤ 29) :
    PureStdlibResultV2 (vecNewCallBody elem)
      { args := [], callerMem := cm }
      (.vec (danglingAligned lay.alignLog2) 0 0) := by
  have hSupp : isSupportedV2LocalTy (.vec elem) = true := hOwned
  have hLocs : (vecNewCallBody elem).locals.all isSupportedV2LocalTy = true := by
    unfold vecNewCallBody
    dsimp only [List.all]
    rw [hSupp]; rfl
  have hInit : initStateV2 (stdlibProg (vecNewCallBody elem))
      { args := [], callerMem := cm } =
      .ok (stdlibState cm 0 0 [.immediate none]) :=
    stdlib_init_ok hCM rfl rfl rfl rfl rfl rfl hLocs rfl rfl rfl rfl rfl rfl
  apply pureStdlibResultV2_of_runs hInit
  have hCall : execCoreCallOpWithMemOutcome (entryMemoryWithCaller cm)
      (.vecNew elem) [] (.vec elem) =
      .ok (.vec (danglingAligned lay.alignLog2) 0 0)
        (entryMemoryWithCaller cm) := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
    dsimp only
    rw [allocCall_vecNew_ok hOwned hLay]
    rfl
  have hChk : checkValV2 (.vec (danglingAligned lay.alignLog2) 0 0)
      (.vec elem) = true := by
    change IntWidth.beq (danglingAligned lay.alignLog2).width .isize &&
      Nat.blt (0 : UInt64).toNat isizeMaxBytes = true
    exact (nat_blt_iff _ _).mpr (by decide)
  have hWr : writePlaceV2 (vecNewCallBody elem).locals [.immediate none]
      (entryMemoryWithCaller cm) ⟨0, []⟩ (.vec elem)
      (.vec (danglingAligned lay.alignLog2) 0 0) =
      .ok ([.immediate (some (.vec (danglingAligned lay.alignLog2) 0 0))],
        entryMemoryWithCaller cm) := by
    unfold writePlaceV2 writePlaceDestV2
    have hNotChk : (!checkValV2 (.vec (danglingAligned lay.alignLog2) 0 0)
        (.vec elem)) = false := by
      rw [hChk]; rfl
    rw [hNotChk]; rfl
  have hPowPos : 0 < Nat.pow 2 lay.alignLog2 := nat_two_pow_pos lay.alignLog2
  have hPowLt64 : Nat.pow 2 lay.alignLog2 < Nat.pow 2 64 :=
    nat_two_pow_lt_of_lt (Nat.lt_of_le_of_lt hAlBound (by decide))
  have hOffEq : (danglingAligned lay.alignLog2).offsetBytes.toNat =
      Nat.pow 2 lay.alignLog2 := by
    change Nat.mod (Nat.pow 2 lay.alignLog2) (Nat.pow 2 64) =
      Nat.pow 2 lay.alignLog2
    exact nat_mod_eq_of_lt hPowLt64
  have hOffNe0 : Nat.beq (danglingAligned lay.alignLog2).offsetBytes.toNat 0 =
      false := by
    rw [hOffEq]
    cases h : Nat.beq (Nat.pow 2 lay.alignLog2) 0 with
    | false => rfl
    | true =>
      have h0 := (nat_beq_iff _ 0).mp h
      rw [h0] at hPowPos; cases hPowPos
  have hOffMod : Nat.beq (Nat.mod (danglingAligned lay.alignLog2).offsetBytes.toNat
      (Nat.pow 2 lay.alignLog2)) 0 = true := by
    rw [hOffEq, nat_mod_self]; rfl
  have hZeroCap : zeroCapPtrValidInMem (entryMemoryWithCaller cm) lay.alignLog2
      (danglingAligned lay.alignLog2) = .ok () := by
    unfold zeroCapPtrValidInMem
    dsimp only
    rw [hOffNe0, hOffMod]
    rfl
  have hZeroMul : (0 : UInt64).toNat * lay.size = 0 := Nat.zero_mul lay.size
  have hBlt0 : Nat.blt 0 isizeMaxBytes = true :=
    (nat_blt_iff 0 isizeMaxBytes).mpr (by decide)
  have hDAlloc : (danglingAligned lay.alignLog2).allocId = none := rfl
  have hDWidth : (danglingAligned lay.alignLog2).width = .isize := rfl
  have hValidRet : refsValidInMem (entryMemoryWithCaller cm) (.vec elem)
      (.vec (danglingAligned lay.alignLog2) 0 0) = true := by
    unfold refsValidInMem ownedValidInMem recOwnedValidV2
      recOwnedValidAtV2 recOwnedWalkV2 recResolveV2
    dsimp only
    rw [hClosed, ite_true_of rfl]
    dsimp only
    unfold recEnterBufV2 ownedHeapBufValidInMem heapBufValidInMem
    rw [hDAlloc, hDWidth]
    dsimp only
    rw [hLay]
    dsimp only
    cases hSz : Nat.beq lay.size 0 with
    | true =>
      rw [hZeroMul, hBlt0, hZeroCap, hNoHeap]
      rfl
    | false =>
      rw [hZeroMul, hBlt0, hZeroCap, hNoHeap]
      rfl
  have hDisjRet : spansPairwiseDisjoint (valueAccessSpans
      (entryMemoryWithCaller cm) (.vec elem)
      (.vec (danglingAligned lay.alignLog2) 0 0)) = true := by
    unfold valueAccessSpans nestedOwnedAccessSpans tyHasNestedHeapHandleV2
    rw [hNoHeap]
    change spansPairwiseDisjoint (refAccessSpans (.vec elem)
      (.vec (danglingAligned lay.alignLog2) 0 0)) = true
    unfold refAccessSpans ownedHandleAccessSpans ownedBufAccessSpans
      ownedBufAccessSpansWithMut
    dsimp only
    rw [hLay]
    rfl
  apply runsV2_step (s' := stdlibState cm 1 0
    [.immediate (some (.vec (danglingAligned lay.alignLog2) 0 0))])
  · exact evalStepV2_coreCall_ok (p := stdlibProg (vecNewCallBody elem))
      (body := vecNewCallBody elem) (callers := []) rfl rfl rfl rfl rfl rfl
      rfl rfl hCall hWr rfl
  apply runsV2_done
      (out := .returned ⟨.vec (danglingAligned lay.alignLog2) 0 0, cm⟩)
  · exact stdlib_return_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl
      hValidRet hDisjRet (by unfold tyHasRawPtrV2; exact hNoRaw)
  · rfl

end Anneal.Stdlib.Alloc

end
