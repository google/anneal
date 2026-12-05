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
public import Init.Data.Int.Basic
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Trusted.Framework
public import Anneal.InitLemmas

public section

/-!
# Linear Native Handle Lifecycle, Finalizer Gap, and Failure-Atomic
Cross-TU Global Handle Registration (`Anneal.Ffi.HandleLifecycle`)

Zero-TCB Pass-1 proof library formalizing three reusable cross-language
handle-safety models shared across C/C++, Rust, and managed-runtime FFI
boundaries:

1. **Linear native handle state machine (`NativeHandleEntry`, `HandleOp`,
   `stepHandleOp`):** Tracks opaque foreign-held native handles (such as
   Rust `Box::into_raw`/`Box::from_raw`, C++ `new`/`delete`, or `jlong`
   handles) with allocation provenance, nominal type tags, liveness, exclusive
   mutable borrows, and optional owning wrapper identity. Fails closed (`none`)
   on zero-handle mints, previously registered handles (live or freed, enforcing
   fresh unused handle keys), null frees when disallowed, use-after-free,
   double-free, aliased mutable borrows, frees during active mutable borrows,
   and cross-type casts.
2. **Wrapper and GC-finalizer concurrency gap (`WrapperFinalizerConfig`,
   `finalizerConcurrencyGaps`):** Models the conservative sequential-profile
   disclosure rule when an owning managed wrapper overrides a finalizer or
   registers a cleaner: emits
   `.unverifiedDownstream "unmodeled_finalizer_concurrency"` unless discharged
   either by a thread guard rejecting the finalizer thread or by a concurrent
   DRF model paired with reachability-fence happens-before semantics.
3. **Initialization-checked cross-TU global handle registration (`MethodIdMeta`,
   `RegHandleState`, `regHandleAdmitted`, `stepRegVariant`):** Models runtime
   registration of cached `(classRef, methodId)` global pairs across four
   synchronization patterns (`nonAtomicClassOnly`, `atomicPairOnly`,
   `failureAtomicPair`, `lockedOnceGuard`), checking `epoch ≠ 0` and
   `classRefId ≠ 0` for initialization and separating static external witnesses
   (`failureAtomic`, `hasOnceGuard`) from dynamic once-initialization state
   (`onceFired`). Proves that concurrency witnesses default fail-closed
   (`failureAtomic = false ∧ hasOnceGuard = false`) and are never forged by
   `stepRegVariant` (`stepRegVariant_never_forges_witness`), that
   `methodId = none`, uninitialized `epoch = 0` or `classRefId = 0`,
   declaring-class mismatches, or reloaded `classRefId` tears are always
   rejected, that `failureAtomicPair` (`failureAtomic_preserves_admitted`) and
   `lockedOnceGuard` (`lockedOnce_preserves_admitted`,
   `lockedOnce_ignores_after_fired`) preserve handle validity across arbitrary
   failed re-registrations, while `atomicPairOnly` fails on null
   re-registration (`atomicPairOnly_fails_on_null_reregistration`) and
   `nonAtomicClassOnly` breaks validity whenever `classRefId` changes
   (`nonAtomicClassOnly_fails_on_classRef_change`).

Every recursive helper uses `List.foldr` (`0` `._unsafe_rec`), exhaustive
constructor matching (`0` `_sparseCasesOn`), and `axioms ⊆ [propext]`.
-/

namespace Anneal.Ffi.HandleLifecycle

open Trusted.Framework Anneal.InitLemmas

/-! ## 1. Linear Native Handle State Machine -/

/-- State of one opaque native handle exported across an FFI boundary. -/
structure NativeHandleEntry where
  allocId      : Nat
  typeTag      : String
  alive        : Bool
  borrowedMut  : Bool
  ownerObjId   : Option Nat
  hasFinalizer : Bool

/-- Foreign handle table mapping raw integer handles to linear metadata. -/
abbrev HandleTable := List (Int × NativeHandleEntry)

/-- Handle-lifecycle operations across C/C++, Rust, and managed boundaries. -/
inductive HandleOp where
  | mint         (handle : Int) (allocId : Nat) (typeTag : String)
                 (ownerObjId : Option Nat) (hasFinalizer : Bool)
  | borrowMut    (handle : Int) (expectedTag : String)
  | endBorrowMut (handle : Int)
  | free         (handle : Int) (expectedTag : String) (allowNullNoop : Bool)

/-- Exhaustive constructive `Int` equality avoiding `Quot.sound` (`0`
`_sparseCasesOn`). -/
@[expose] def intEq : Int → Int → Bool
  | .ofNat m,   .ofNat n   => Nat.beq m n
  | .negSucc m, .negSucc n => Nat.beq m n
  | .ofNat _,   .negSucc _ => false
  | .negSucc _, .ofNat _   => false

/-- Look up the most recent entry for `h` in `tbl` (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] def lookupHandle (tbl : HandleTable) (h : Int) :
    Option NativeHandleEntry :=
  List.foldr
    (fun pair acc =>
      match intEq pair.1 h with
      | true => some pair.2
      | false => acc)
    none tbl

/-- Replace entries matching `h` with `entry` (`List.foldr`, `0`
`._unsafe_rec`). -/
@[expose] def updateHandle (tbl : HandleTable) (h : Int)
    (entry : NativeHandleEntry) : HandleTable :=
  List.foldr
    (fun pair acc =>
      match intEq pair.1 h with
      | true => (pair.1, entry) :: acc
      | false => pair :: acc)
    [] tbl

/-- Return `true` iff any entry in `tbl` (live or dead) already carries
allocation provenance `aid` (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def hasAllocId (tbl : HandleTable) (aid : Nat) : Bool :=
  List.foldr (fun pair acc => Nat.beq pair.2.allocId aid || acc) false tbl

/-- Fail-closed transition semantics for `HandleOp`. Returns `none` on any
linear-ownership, allocation-provenance aliasing, or type-tag violation. -/
@[expose] def stepHandleOp (tbl : HandleTable) (op : HandleOp) :
    Option HandleTable :=
  match op with
  | .mint h allocId tag ownerObj hasFin =>
    match intEq h 0 || Nat.beq allocId 0 || hasAllocId tbl allocId with
    | true => none
    | false =>
      match lookupHandle tbl h with
      | some _ => none
      | none =>
        some ((h, {
          allocId      := allocId
          typeTag      := tag
          alive        := true
          borrowedMut  := false
          ownerObjId   := ownerObj
          hasFinalizer := hasFin
        }) :: tbl)
  | .borrowMut h expectedTag =>
    match intEq h 0 with
    | true => none
    | false =>
      match lookupHandle tbl h with
      | none => none
      | some e =>
        match e.alive && !e.borrowedMut && (e.typeTag == expectedTag) with
        | false => none
        | true =>
          some (updateHandle tbl h {
            allocId      := e.allocId
            typeTag      := e.typeTag
            alive        := true
            borrowedMut  := true
            ownerObjId   := e.ownerObjId
            hasFinalizer := e.hasFinalizer
          })
  | .endBorrowMut h =>
    match intEq h 0 with
    | true => none
    | false =>
      match lookupHandle tbl h with
      | none => none
      | some e =>
        match e.alive && e.borrowedMut with
        | false => none
        | true =>
          some (updateHandle tbl h {
            allocId      := e.allocId
            typeTag      := e.typeTag
            alive        := true
            borrowedMut  := false
            ownerObjId   := e.ownerObjId
            hasFinalizer := e.hasFinalizer
          })
  | .free h expectedTag allowNullNoop =>
    match intEq h 0 with
    | true =>
      match allowNullNoop with
      | true => some tbl
      | false => none
    | false =>
      match lookupHandle tbl h with
      | none => none
      | some e =>
        match e.alive && !e.borrowedMut && (e.typeTag == expectedTag) with
        | false => none
        | true =>
          some (updateHandle tbl h {
            allocId      := e.allocId
            typeTag      := e.typeTag
            alive        := false
            borrowedMut  := false
            ownerObjId   := e.ownerObjId
            hasFinalizer := e.hasFinalizer
          })

theorem lookupHandle_updateHandle_self {h : Int}
    {entry : NativeHandleEntry} :
    ∀ {tbl : HandleTable} {old : NativeHandleEntry},
      lookupHandle tbl h = some old →
      lookupHandle (updateHandle tbl h entry) h = some entry
  | [], _, hLook => by cases hLook
  | pair :: rest, old, hLook => by
    dsimp only [lookupHandle, updateHandle, List.foldr] at hLook
    dsimp only [lookupHandle, updateHandle, List.foldr]
    cases hEq : intEq pair.1 h with
    | true =>
      dsimp only [lookupHandle, List.foldr]
      rw [hEq]
    | false =>
      rw [hEq] at hLook
      dsimp only [lookupHandle, List.foldr]
      rw [hEq]
      exact lookupHandle_updateHandle_self hLook

private theorem int_eq_of_intEq {a b : Int} (h : intEq a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      exact congrArg Int.ofNat ((nat_beq_iff m n).1 h)
    | negSucc _ =>
      cases h
  | negSucc m =>
    cases b with
    | ofNat _ =>
      cases h
    | negSucc n =>
      exact congrArg Int.negSucc ((nat_beq_iff m n).1 h)

theorem lookupHandle_updateHandle_other {h1 h2 : Int}
    {entry : NativeHandleEntry} (hNe : h1 ≠ h2) :
    ∀ (tbl : HandleTable),
      lookupHandle (updateHandle tbl h1 entry) h2 = lookupHandle tbl h2
  | [] => rfl
  | pair :: rest => by
    dsimp only [lookupHandle, updateHandle, List.foldr]
    cases hEq1 : intEq pair.1 h1 with
    | true =>
      dsimp only [lookupHandle, List.foldr]
      have hP : pair.1 = h1 := int_eq_of_intEq hEq1
      cases hEq2 : intEq pair.1 h2 with
      | true =>
        have hP2 : pair.1 = h2 := int_eq_of_intEq hEq2
        rw [hP] at hP2
        exact False.elim (hNe hP2)
      | false =>
        exact lookupHandle_updateHandle_other hNe rest
    | false =>
      dsimp only [lookupHandle, List.foldr]
      cases hEq2 : intEq pair.1 h2 with
      | true => rfl
      | false => exact lookupHandle_updateHandle_other hNe rest

/-- Minting handle `0` always fails closed (`none`). -/
theorem stepHandleOp_mint_zero_fails_closed (tbl : HandleTable)
    (allocId : Nat) (tag : String) (ownerObj : Option Nat)
    (hasFin : Bool) :
    stepHandleOp tbl (.mint 0 allocId tag ownerObj hasFin) = none :=
  rfl

/-- Minting with zero allocation provenance (`allocId = 0`) always fails closed
(`none`). -/
theorem stepHandleOp_mint_zero_allocId_fails_closed (tbl : HandleTable)
    (h : Int) (tag : String) (ownerObj : Option Nat) (hasFin : Bool) :
    stepHandleOp tbl (.mint h 0 tag ownerObj hasFin) = none := by
  dsimp only [stepHandleOp]
  cases intEq h 0 <;> rfl

/-- Minting a handle with an `allocId` already tracked in `tbl` fails closed
(`none`), preventing aliased handles to the same underlying allocation. -/
theorem stepHandleOp_mint_duplicate_allocId_fails_closed (tbl : HandleTable)
    (h : Int) (aid : Nat) (tag : String) (ownerObj : Option Nat)
    (hasFin : Bool) (hHas : hasAllocId tbl aid = true) :
    stepHandleOp tbl (.mint h aid tag ownerObj hasFin) = none := by
  dsimp only [stepHandleOp]
  rw [hHas]
  cases intEq h 0 <;> cases Nat.beq aid 0 <;> rfl

/-- Freeing handle `0` with `allowNullNoop = false` (Rust `Box::from_raw`)
always fails closed (`none`). -/
theorem stepHandleOp_free_null_fails_closed (tbl : HandleTable)
    (tag : String) :
    stepHandleOp tbl (.free 0 tag false) = none :=
  rfl

/-- Freeing handle `0` with `allowNullNoop = true` (C++ `delete nullptr`) is a
defined no-op preserving `tbl`. -/
theorem stepHandleOp_free_null_cpp_noop (tbl : HandleTable) (tag : String) :
    stepHandleOp tbl (.free 0 tag true) = some tbl :=
  rfl

/-- Borrowing handle `0` always fails closed (`none`). -/
theorem stepHandleOp_borrowMut_zero_fails_closed (tbl : HandleTable)
    (tag : String) :
    stepHandleOp tbl (.borrowMut 0 tag) = none :=
  rfl

/-- Ending a mutable borrow on handle `0` always fails closed (`none`), even
when an adversarial table contains a key `0` entry. -/
theorem stepHandleOp_endBorrowMut_zero_fails_closed (tbl : HandleTable) :
    stepHandleOp tbl (.endBorrowMut 0) = none :=
  rfl

/-- After `free` succeeds on a handle `h ≠ 0`, `h` is recorded dead
(`alive = false`) in the resulting table. -/
theorem stepHandleOp_free_marks_dead {tbl tbl' : HandleTable} {h : Int}
    {tag : String} {allowNull : Bool} (hNz : intEq h 0 = false)
    (hStep : stepHandleOp tbl (.free h tag allowNull) = some tbl') :
    ∃ e, lookupHandle tbl' h = some e ∧ e.alive = false := by
  dsimp only [stepHandleOp] at hStep
  rw [hNz] at hStep
  dsimp only at hStep
  cases hLook : lookupHandle tbl h with
  | none =>
    rw [hLook] at hStep
    cases hStep
  | some e =>
    rw [hLook] at hStep
    dsimp only at hStep
    cases hOk : (e.alive && !e.borrowedMut && (e.typeTag == tag)) with
    | false =>
      rw [hOk] at hStep
      cases hStep
    | true =>
      rw [hOk] at hStep
      dsimp only at hStep
      injection hStep with hEq
      rw [← hEq]
      refine ⟨{
        allocId := e.allocId
        typeTag := e.typeTag
        alive := false
        borrowedMut := false
        ownerObjId := e.ownerObjId
        hasFinalizer := e.hasFinalizer
      }, lookupHandle_updateHandle_self hLook, rfl⟩

/-- Double-free fails closed: once `free` succeeds on `h ≠ 0`, a second `free`
on `h` returns `none`. -/
theorem stepHandleOp_double_free_fails_closed {tbl tbl' : HandleTable}
    {h : Int} {tag1 tag2 : String} {allow1 allow2 : Bool}
    (hNz : intEq h 0 = false)
    (hStep : stepHandleOp tbl (.free h tag1 allow1) = some tbl') :
    stepHandleOp tbl' (.free h tag2 allow2) = none := by
  have ⟨e, hLook, hDead⟩ := stepHandleOp_free_marks_dead hNz hStep
  dsimp only [stepHandleOp]
  rw [hNz]
  dsimp only
  rw [hLook]
  dsimp only
  rw [hDead]
  rfl

/-- Use-after-free fails closed: once `free` succeeds on `h ≠ 0`, a subsequent
`borrowMut` on `h` returns `none`. -/
theorem stepHandleOp_uaf_borrowMut_fails_closed {tbl tbl' : HandleTable}
    {h : Int} {tag1 tag2 : String} {allow1 : Bool}
    (hNz : intEq h 0 = false)
    (hStep : stepHandleOp tbl (.free h tag1 allow1) = some tbl') :
    stepHandleOp tbl' (.borrowMut h tag2) = none := by
  have ⟨e, hLook, hDead⟩ := stepHandleOp_free_marks_dead hNz hStep
  dsimp only [stepHandleOp]
  rw [hNz]
  dsimp only
  rw [hLook]
  dsimp only
  rw [hDead]
  rfl

/-- Aliased mutable borrow fails closed: while `h` is mutably borrowed, a
second `borrowMut` on `h` returns `none`. -/
theorem stepHandleOp_aliased_borrowMut_fails_closed {tbl tbl' : HandleTable}
    {h : Int} {tag1 tag2 : String}
    (hStep : stepHandleOp tbl (.borrowMut h tag1) = some tbl') :
    stepHandleOp tbl' (.borrowMut h tag2) = none := by
  dsimp only [stepHandleOp] at hStep
  cases hNz : intEq h 0 with
  | true =>
    rw [hNz] at hStep
    cases hStep
  | false =>
    rw [hNz] at hStep
    dsimp only at hStep
    cases hLook : lookupHandle tbl h with
    | none =>
      rw [hLook] at hStep
      cases hStep
    | some e =>
      rw [hLook] at hStep
      dsimp only at hStep
      cases hOk : (e.alive && !e.borrowedMut && (e.typeTag == tag1)) with
      | false =>
        rw [hOk] at hStep
        cases hStep
      | true =>
        rw [hOk] at hStep
        dsimp only at hStep
        injection hStep with hEq
        rw [← hEq]
        dsimp only [stepHandleOp]
        rw [hNz]
        dsimp only
        rw [lookupHandle_updateHandle_self hLook]
        rfl

/-- Freeing a handle while it is mutably borrowed fails closed (`none`). -/
theorem stepHandleOp_free_while_borrowed_fails_closed {tbl tbl' : HandleTable}
    {h : Int} {tag1 tag2 : String} {allowNull : Bool}
    (hStep : stepHandleOp tbl (.borrowMut h tag1) = some tbl') :
    stepHandleOp tbl' (.free h tag2 allowNull) = none := by
  dsimp only [stepHandleOp] at hStep
  cases hNz : intEq h 0 with
  | true =>
    rw [hNz] at hStep
    cases hStep
  | false =>
    rw [hNz] at hStep
    dsimp only at hStep
    cases hLook : lookupHandle tbl h with
    | none =>
      rw [hLook] at hStep
      cases hStep
    | some e =>
      rw [hLook] at hStep
      dsimp only at hStep
      cases hOk : (e.alive && !e.borrowedMut && (e.typeTag == tag1)) with
      | false =>
        rw [hOk] at hStep
        cases hStep
      | true =>
        rw [hOk] at hStep
        dsimp only at hStep
        injection hStep with hEq
        rw [← hEq]
        dsimp only [stepHandleOp]
        rw [hNz]
        dsimp only
        rw [lookupHandle_updateHandle_self hLook]
        rfl

/-- Cross-type cast fails closed: `borrowMut` with a mismatched type tag
returns `none`. -/
theorem stepHandleOp_wrong_typeTag_fails_closed {tbl : HandleTable} {h : Int}
    {e : NativeHandleEntry} {expectedTag : String}
    (hLook : lookupHandle tbl h = some e)
    (hMismatch : (e.typeTag == expectedTag) = false) :
    stepHandleOp tbl (.borrowMut h expectedTag) = none := by
  dsimp only [stepHandleOp]
  cases intEq h 0 with
  | true => rfl
  | false =>
    dsimp only
    rw [hLook]
    dsimp only
    rw [hMismatch]
    cases e.alive <;> cases e.borrowedMut <;> rfl

/-! ## 2. Wrapper and GC-Finalizer Concurrency Gap -/

/-- Configuration describing whether an owning managed wrapper invokes native
teardown from a GC finalizer/cleaner and which concurrency discharge mechanism
(if any) guards handle accesses. -/
structure WrapperFinalizerConfig where
  hasFinalizer              : Bool
  hasReachabilityFence      : Bool
  hasThreadGuardOnFinalizer : Bool
  concurrentDrfModel        : Bool

/-- Conservative `DisclosedGap` list emitted for an owning wrapper's finalizer
lifecycle. When `hasFinalizer = true`, a sequential model cannot rule out
concurrent GC finalization after the last reachability use of `this` unless a
thread-identity guard blocks teardown on the finalizer thread; discharging via
reachability fences requires a concurrent DRF model. -/
@[expose] def finalizerConcurrencyGaps
    (cfg : WrapperFinalizerConfig) : List DisclosedGap :=
  match cfg.hasFinalizer with
  | false => []
  | true =>
    match cfg.hasThreadGuardOnFinalizer ||
          (cfg.concurrentDrfModel && cfg.hasReachabilityFence) with
    | true => []
    | false => [.unverifiedDownstream "unmodeled_finalizer_concurrency"]

/-- A wrapper without a finalizer/cleaner incurs no finalizer concurrency gap.
-/
theorem no_finalizer_no_gap (cfg : WrapperFinalizerConfig)
    (hNoFin : cfg.hasFinalizer = false) :
    finalizerConcurrencyGaps cfg = [] := by
  dsimp only [finalizerConcurrencyGaps]
  rw [hNoFin]

/-- In a sequential model (`concurrentDrfModel = false`) without a finalizer
thread guard, a wrapper with a finalizer always discloses
`unmodeled_finalizer_concurrency`, even if `hasReachabilityFence = true`. -/
theorem finalizer_in_seq_model_discloses_gap (cfg : WrapperFinalizerConfig)
    (hFin : cfg.hasFinalizer = true)
    (hSeq : cfg.concurrentDrfModel = false)
    (hNoGuard : cfg.hasThreadGuardOnFinalizer = false) :
    finalizerConcurrencyGaps cfg =
      [.unverifiedDownstream "unmodeled_finalizer_concurrency"] := by
  dsimp only [finalizerConcurrencyGaps]
  rw [hFin, hSeq, hNoGuard]
  rfl

/-- A concurrent DRF model paired with reachability fences discharges the
finalizer concurrency gap. -/
theorem finalizer_discharged_by_drf_and_fence (cfg : WrapperFinalizerConfig)
    (hDrf : cfg.concurrentDrfModel = true)
    (hFence : cfg.hasReachabilityFence = true) :
    finalizerConcurrencyGaps cfg = [] := by
  dsimp only [finalizerConcurrencyGaps]
  rw [hDrf, hFence]
  cases cfg.hasFinalizer with
  | false => rfl
  | true =>
    cases cfg.hasThreadGuardOnFinalizer <;> rfl

/-- A thread-identity guard rejecting the finalizer thread discharges the
finalizer concurrency gap. -/
theorem finalizer_discharged_by_thread_guard (cfg : WrapperFinalizerConfig)
    (hGuard : cfg.hasThreadGuardOnFinalizer = true) :
    finalizerConcurrencyGaps cfg = [] := by
  dsimp only [finalizerConcurrencyGaps]
  rw [hGuard]
  cases cfg.hasFinalizer <;> rfl

/-! ## 3. Epoch-Tracked Failure-Atomic Cross-TU Global Handle Registration -/

/-- Nominal and class-reference metadata pinning a resolved foreign method
identifier (distinguishing same-name reloaded classes via
`declaringClassRefId`). -/
structure MethodIdMeta where
  declaringClassRefId : Nat
  declaringClass      : String
  methodName          : String
  descriptor          : String
  isStatic            : Bool

/-- Lookup table mapping numeric method IDs to declaring-class metadata. -/
abbrev MethodIdTable := List (Nat × MethodIdMeta)

/-- Look up `mid` in `tbl` (`List.foldr`, `0` `._unsafe_rec`). -/
@[expose] def lookupMethodId (tbl : MethodIdTable) (mid : Nat) :
    Option MethodIdMeta :=
  List.foldr
    (fun pair acc =>
      match Nat.beq pair.1 mid with
      | true => some pair.2
      | false => acc)
    none tbl

/-- Runtime-registered cross-TU `(classRef, methodId)` global handle record.
`failureAtomic` and `hasOnceGuard` represent static external
concurrency/host-adapter witnesses (defaulting fail-closed `false`), while
`onceFired` tracks dynamic once-initialization state (defaulting `false`, set
to `true` when `RegVariant.lockedOnceGuard` publishes its first valid pair). -/
structure RegHandleState where
  epoch         : Nat
  classRefId    : Nat
  runtimeClass  : String
  methodId      : Option Nat
  methodMeta    : MethodIdMeta
  failureAtomic : Bool := false
  hasOnceGuard  : Bool := false
  onceFired     : Bool := false

/-- Check exact metadata equality (`0` `_sparseCasesOn`). -/
@[expose] def methodIdMetaEq (a b : MethodIdMeta) : Bool :=
  Nat.beq a.declaringClassRefId b.declaringClassRefId &&
  (a.declaringClass == b.declaringClass) &&
  (a.methodName == b.methodName) &&
  (a.descriptor == b.descriptor) &&
  (a.isStatic == b.isStatic)

/-- Check that `st` has a non-zero initialized `epoch` and `classRefId`, that
`st.methodId` is present (`some mid`) and resolves in `tbl`, and that the
resolved entry matches `st.classRefId`, `st.runtimeClass`, and `st.methodMeta`.
-/
@[expose] def regHandlePairValid (tbl : MethodIdTable)
    (st : RegHandleState) : Bool :=
  match Nat.beq st.epoch 0 || Nat.beq st.classRefId 0 with
  | true => false
  | false =>
    match st.methodId with
    | none => false
    | some mid =>
      match lookupMethodId tbl mid with
      | none => false
      | some resolved =>
        Nat.beq resolved.declaringClassRefId st.classRefId &&
        (resolved.declaringClass == st.runtimeClass) &&
        methodIdMetaEq resolved st.methodMeta

/-- Complete fail-closed admission predicate for a cross-TU registered global
handle: requires BOTH an external concurrency/atomicity witness
(`failureAtomic ∨ (hasOnceGuard ∧ onceFired)`) AND a valid non-null resolved
method ID matching `runtimeClass` and `methodMeta`. -/
@[expose] def regHandleAdmitted (tbl : MethodIdTable)
    (st : RegHandleState) : Bool :=
  (st.failureAtomic || (st.hasOnceGuard && st.onceFired)) &&
    regHandlePairValid tbl st

/-- Synchronization/publication strategy for updating a `RegHandleState`. -/
inductive RegVariant where
  | nonAtomicClassOnly
  | atomicPairOnly
  | failureAtomicPair
  | lockedOnceGuard

/-- Single re-registration transition under `variant` for a candidate
`(newClassRefId, newClass, resolvedMidOpt)` pair. -/
@[expose] def stepRegVariant (tbl : MethodIdTable) (variant : RegVariant)
    (st : RegHandleState) (newClassRefId : Nat) (newClass : String)
    (newMidOpt : Option Nat) (newMeta : MethodIdMeta) : RegHandleState :=
  match variant with
  | .nonAtomicClassOnly =>
    -- Torn intermediate state: classRef updated before methodId is updated.
    { epoch         := st.epoch + 1
      classRefId    := newClassRefId
      runtimeClass  := newClass
      methodId      := st.methodId
      methodMeta    := st.methodMeta
      failureAtomic := false
      hasOnceGuard  := false
      onceFired     := false }
  | .atomicPairOnly =>
    -- Atomically publishes the pair even on failed lookup (`newMidOpt = none`).
    { epoch         := st.epoch + 1
      classRefId    := newClassRefId
      runtimeClass  := newClass
      methodId      := newMidOpt
      methodMeta    := newMeta
      failureAtomic := false
      hasOnceGuard  := false
      onceFired     := false }
  | .failureAtomicPair =>
    -- Publishes the updated pair strictly when `newMidOpt` resolves validly,
    -- preserving the external concurrency witnesses unchanged.
    let cand : RegHandleState :=
      { epoch         := st.epoch + 1
        classRefId    := newClassRefId
        runtimeClass  := newClass
        methodId      := newMidOpt
        methodMeta    := newMeta
        failureAtomic := st.failureAtomic
        hasOnceGuard  := st.hasOnceGuard
        onceFired     := st.onceFired }
    match regHandlePairValid tbl cand with
    | true => cand
    | false => st
  | .lockedOnceGuard =>
    -- Once initialized (`onceFired = true`), subsequent re-registrations are
    -- ignored; on first valid publication sets `onceFired := true` while
    -- preserving external concurrency witnesses unchanged.
    match st.onceFired with
    | true => st
    | false =>
      let cand : RegHandleState :=
        { epoch         := st.epoch + 1
          classRefId    := newClassRefId
          runtimeClass  := newClass
          methodId      := newMidOpt
          methodMeta    := newMeta
          failureAtomic := st.failureAtomic
          hasOnceGuard  := st.hasOnceGuard
          onceFired     := true }
      match regHandlePairValid tbl cand with
      | true => cand
      | false => st

/-- Default concurrency-free profiles (`failureAtomic = false`,
`hasOnceGuard = false`) fail closed on `regHandleAdmitted`. -/
theorem regHandleAdmitted_false_of_default_unwitnessed (tbl : MethodIdTable)
    (st : RegHandleState)
    (hNoFailAtom : st.failureAtomic = false)
    (hNoOnceGuard : st.hasOnceGuard = false) :
    regHandleAdmitted tbl st = false := by
  dsimp only [regHandleAdmitted]
  rw [hNoFailAtom, hNoOnceGuard]
  rfl

/-- A failed method lookup (`methodId = none`) is always rejected by
`regHandleAdmitted`, regardless of concurrency flags. -/
theorem regHandleAdmitted_false_of_none_methodId (tbl : MethodIdTable)
    (st : RegHandleState) (hNone : st.methodId = none) :
    regHandleAdmitted tbl st = false := by
  dsimp only [regHandleAdmitted, regHandlePairValid]
  rw [hNone]
  cases (Nat.beq st.epoch 0 || Nat.beq st.classRefId 0) <;>
    cases st.failureAtomic <;> cases st.hasOnceGuard <;>
    cases st.onceFired <;> rfl

/-- An uninitialized registration (`epoch = 0`) is always rejected by
`regHandlePairValid`. -/
theorem regHandlePairValid_false_of_zero_epoch (tbl : MethodIdTable)
    (st : RegHandleState) (hZero : st.epoch = 0) :
    regHandlePairValid tbl st = false := by
  dsimp only [regHandlePairValid]
  rw [hZero]
  rfl

/-- An uninitialized registration (`epoch = 0`) is always rejected by
`regHandleAdmitted`, regardless of concurrency flags. -/
theorem regHandleAdmitted_false_of_zero_epoch (tbl : MethodIdTable)
    (st : RegHandleState) (hZero : st.epoch = 0) :
    regHandleAdmitted tbl st = false := by
  dsimp only [regHandleAdmitted]
  rw [regHandlePairValid_false_of_zero_epoch tbl st hZero]
  cases st.failureAtomic <;> cases st.hasOnceGuard <;>
    cases st.onceFired <;> rfl

/-- A null/uninitialized class reference (`classRefId = 0`) is always rejected
by `regHandlePairValid`. -/
theorem regHandlePairValid_false_of_zero_classRefId (tbl : MethodIdTable)
    (st : RegHandleState) (hZero : st.classRefId = 0) :
    regHandlePairValid tbl st = false := by
  dsimp only [regHandlePairValid]
  rw [hZero]
  cases Nat.beq st.epoch 0 <;> rfl

/-- A null/uninitialized class reference (`classRefId = 0`) is always rejected
by `regHandleAdmitted`, regardless of concurrency flags. -/
theorem regHandleAdmitted_false_of_zero_classRefId (tbl : MethodIdTable)
    (st : RegHandleState) (hZero : st.classRefId = 0) :
    regHandleAdmitted tbl st = false := by
  dsimp only [regHandleAdmitted]
  rw [regHandlePairValid_false_of_zero_classRefId tbl st hZero]
  cases st.failureAtomic <;> cases st.hasOnceGuard <;>
    cases st.onceFired <;> rfl

/-- A declaring-class mismatch on the resolved `methodId` is always rejected by
`regHandleAdmitted`. -/
theorem regHandleAdmitted_false_of_class_mismatch (tbl : MethodIdTable)
    (st : RegHandleState) (mid : Nat) (resolved : MethodIdMeta)
    (hSome : st.methodId = some mid)
    (hLook : lookupMethodId tbl mid = some resolved)
    (hMismatch : (resolved.declaringClass == st.runtimeClass) = false) :
    regHandleAdmitted tbl st = false := by
  dsimp only [regHandleAdmitted, regHandlePairValid]
  rw [hSome]
  cases (Nat.beq st.epoch 0 || Nat.beq st.classRefId 0) with
  | true =>
    cases st.failureAtomic <;> cases st.hasOnceGuard <;>
      cases st.onceFired <;> rfl
  | false =>
    dsimp only
    rw [hLook]
    dsimp only
    rw [hMismatch]
    cases Nat.beq resolved.declaringClassRefId st.classRefId <;>
      cases st.failureAtomic <;> cases st.hasOnceGuard <;>
      cases st.onceFired <;> rfl

/-- A reloaded `classRefId` mismatch (even when `runtimeClass` name matches) is
always rejected by `regHandleAdmitted`. -/
theorem regHandleAdmitted_false_of_classRef_mismatch (tbl : MethodIdTable)
    (st : RegHandleState) (mid : Nat) (resolved : MethodIdMeta)
    (hSome : st.methodId = some mid)
    (hLook : lookupMethodId tbl mid = some resolved)
    (hMismatch : Nat.beq resolved.declaringClassRefId st.classRefId = false) :
    regHandleAdmitted tbl st = false := by
  dsimp only [regHandleAdmitted, regHandlePairValid]
  rw [hSome]
  cases (Nat.beq st.epoch 0 || Nat.beq st.classRefId 0) with
  | true =>
    cases st.failureAtomic <;> cases st.hasOnceGuard <;>
      cases st.onceFired <;> rfl
  | false =>
    dsimp only
    rw [hLook]
    dsimp only
    rw [hMismatch]
    cases st.failureAtomic <;> cases st.hasOnceGuard <;>
      cases st.onceFired <;> rfl

/-- Failure-atomic publication preserves `regHandlePairValid` across arbitrary
re-registration attempts, including failed lookups (`newMidOpt = none`) and
mismatched classes. -/
theorem failureAtomic_preserves_valid (tbl : MethodIdTable)
    (st : RegHandleState) (newClassRefId : Nat) (newClass : String)
    (newMidOpt : Option Nat) (newMeta : MethodIdMeta)
    (hValid : regHandlePairValid tbl st = true) :
    regHandlePairValid tbl
      (stepRegVariant tbl .failureAtomicPair st newClassRefId newClass
        newMidOpt newMeta) = true := by
  dsimp only [stepRegVariant]
  cases hCand : regHandlePairValid tbl {
      epoch         := st.epoch + 1
      classRefId    := newClassRefId
      runtimeClass  := newClass
      methodId      := newMidOpt
      methodMeta    := newMeta
      failureAtomic := st.failureAtomic
      hasOnceGuard  := st.hasOnceGuard
      onceFired     := st.onceFired
    } with
  | true => exact hCand
  | false => exact hValid

/-- Failure-atomic publication preserves full `regHandleAdmitted` across
arbitrary re-registration attempts. -/
theorem failureAtomic_preserves_admitted (tbl : MethodIdTable)
    (st : RegHandleState) (newClassRefId : Nat) (newClass : String)
    (newMidOpt : Option Nat) (newMeta : MethodIdMeta)
    (hAdm : regHandleAdmitted tbl st = true) :
    regHandleAdmitted tbl
      (stepRegVariant tbl .failureAtomicPair st newClassRefId newClass
        newMidOpt newMeta) = true := by
  have hWit : (st.failureAtomic || (st.hasOnceGuard && st.onceFired)) = true := by
    dsimp only [regHandleAdmitted] at hAdm
    cases hW : (st.failureAtomic || (st.hasOnceGuard && st.onceFired)) with
    | true => rfl
    | false => rw [hW] at hAdm; cases hAdm
  dsimp only [stepRegVariant]
  cases hCand : regHandlePairValid tbl {
      epoch         := st.epoch + 1
      classRefId    := newClassRefId
      runtimeClass  := newClass
      methodId      := newMidOpt
      methodMeta    := newMeta
      failureAtomic := st.failureAtomic
      hasOnceGuard  := st.hasOnceGuard
      onceFired     := st.onceFired
    } with
  | true =>
    dsimp only [regHandleAdmitted]
    rw [hWit, hCand]
    rfl
  | false =>
    exact hAdm

/-- `stepRegVariant` never forges external concurrency witnesses: starting from
an unwitnessed state (`failureAtomic = false ∧ hasOnceGuard = false`), EVERY
synchronization variant leaves `regHandleAdmitted = false`. -/
theorem stepRegVariant_never_forges_witness (tbl : MethodIdTable)
    (variant : RegVariant) (st : RegHandleState)
    (newClassRefId : Nat) (newClass : String)
    (newMidOpt : Option Nat) (newMeta : MethodIdMeta)
    (hNoFailAtom : st.failureAtomic = false)
    (hNoOnceGuard : st.hasOnceGuard = false) :
    regHandleAdmitted tbl
      (stepRegVariant tbl variant st newClassRefId newClass
        newMidOpt newMeta) = false := by
  cases variant with
  | nonAtomicClassOnly => rfl
  | atomicPairOnly => rfl
  | failureAtomicPair =>
    dsimp only [stepRegVariant]
    cases regHandlePairValid tbl {
        epoch         := st.epoch + 1
        classRefId    := newClassRefId
        runtimeClass  := newClass
        methodId      := newMidOpt
        methodMeta    := newMeta
        failureAtomic := st.failureAtomic
        hasOnceGuard  := st.hasOnceGuard
        onceFired     := st.onceFired
      } with
    | true =>
      dsimp only [regHandleAdmitted]
      rw [hNoFailAtom, hNoOnceGuard]
      rfl
    | false =>
      dsimp only [regHandleAdmitted]
      rw [hNoFailAtom, hNoOnceGuard]
      rfl
  | lockedOnceGuard =>
    dsimp only [stepRegVariant]
    cases st.onceFired with
    | true =>
      dsimp only [regHandleAdmitted]
      rw [hNoFailAtom, hNoOnceGuard]
      rfl
    | false =>
      dsimp only
      cases regHandlePairValid tbl {
          epoch         := st.epoch + 1
          classRefId    := newClassRefId
          runtimeClass  := newClass
          methodId      := newMidOpt
          methodMeta    := newMeta
          failureAtomic := st.failureAtomic
          hasOnceGuard  := st.hasOnceGuard
          onceFired     := true
        } with
      | true =>
        dsimp only [regHandleAdmitted]
        rw [hNoFailAtom, hNoOnceGuard]
        rfl
      | false =>
        dsimp only [regHandleAdmitted]
        rw [hNoFailAtom, hNoOnceGuard]
        rfl

/-- Once initialized (`onceFired = true`), `lockedOnceGuard` leaves the state
completely unchanged on every subsequent re-registration attempt. -/
theorem lockedOnce_ignores_after_fired (tbl : MethodIdTable)
    (st : RegHandleState) (newClassRefId : Nat) (newClass : String)
    (newMidOpt : Option Nat) (newMeta : MethodIdMeta)
    (hFired : st.onceFired = true) :
    stepRegVariant tbl .lockedOnceGuard st newClassRefId newClass
      newMidOpt newMeta = st := by
  dsimp only [stepRegVariant]
  rw [hFired]

/-- `lockedOnceGuard` preserves `regHandleAdmitted` across arbitrary
re-registration attempts (whether already fired or not). -/
theorem lockedOnce_preserves_admitted (tbl : MethodIdTable)
    (st : RegHandleState) (newClassRefId : Nat) (newClass : String)
    (newMidOpt : Option Nat) (newMeta : MethodIdMeta)
    (hAdm : regHandleAdmitted tbl st = true) :
    regHandleAdmitted tbl
      (stepRegVariant tbl .lockedOnceGuard st newClassRefId newClass
        newMidOpt newMeta) = true := by
  cases hFired : st.onceFired with
  | true =>
    rw [lockedOnce_ignores_after_fired tbl st newClassRefId newClass
      newMidOpt newMeta hFired]
    exact hAdm
  | false =>
    have hFailAtom : st.failureAtomic = true := by
      dsimp only [regHandleAdmitted] at hAdm
      rw [hFired] at hAdm
      cases hF : st.failureAtomic with
      | true => rfl
      | false =>
        rw [hF] at hAdm
        cases hG : st.hasOnceGuard with
        | false => rw [hG] at hAdm; cases hAdm
        | true => rw [hG] at hAdm; cases hAdm
    dsimp only [stepRegVariant]
    rw [hFired]
    dsimp only
    cases hCand : regHandlePairValid tbl {
        epoch         := st.epoch + 1
        classRefId    := newClassRefId
        runtimeClass  := newClass
        methodId      := newMidOpt
        methodMeta    := newMeta
        failureAtomic := st.failureAtomic
        hasOnceGuard  := st.hasOnceGuard
        onceFired     := true
      } with
    | true =>
      dsimp only [regHandleAdmitted]
      rw [hCand, hFailAtom]
      rfl
    | false =>
      exact hAdm

/-- Plain atomic-pair publication without failure-atomicity (`atomicPairOnly`)
breaks validity whenever a re-registration's lookup fails (`newMidOpt = none`).
-/
theorem atomicPairOnly_fails_on_null_reregistration (tbl : MethodIdTable)
    (st : RegHandleState) (newClassRefId : Nat) (newClass : String)
    (newMeta : MethodIdMeta) :
    regHandlePairValid tbl
      (stepRegVariant tbl .atomicPairOnly st newClassRefId newClass
        none newMeta) = false := by
  dsimp only [stepRegVariant, regHandlePairValid]
  cases Nat.beq newClassRefId 0 <;> rfl

/-- Non-atomic class-only update (`nonAtomicClassOnly`) breaks validity
whenever `newClassRefId` differs from the retained `methodId`'s
`declaringClassRefId`. -/
theorem nonAtomicClassOnly_fails_on_classRef_change (tbl : MethodIdTable)
    (st : RegHandleState) (newClassRefId : Nat) (newClass : String)
    (newMidOpt : Option Nat) (newMeta : MethodIdMeta)
    (mid : Nat) (resolved : MethodIdMeta)
    (hSome : st.methodId = some mid)
    (hLook : lookupMethodId tbl mid = some resolved)
    (hMismatch : Nat.beq resolved.declaringClassRefId newClassRefId = false) :
    regHandlePairValid tbl
      (stepRegVariant tbl .nonAtomicClassOnly st newClassRefId newClass
        newMidOpt newMeta) = false := by
  dsimp only [stepRegVariant, regHandlePairValid]
  rw [hSome]
  cases Nat.beq newClassRefId 0 with
  | true => rfl
  | false =>
    dsimp only
    rw [hLook]
    dsimp only
    rw [hMismatch]
    cases (resolved.declaringClass == newClass) <;> rfl

end Anneal.Ffi.HandleLifecycle

end
