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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Init.Control.Except
public import Trusted.MirAst
public import Trusted.MirModel
public import Trusted.MirSemantics
public import Trusted.Concurrency

public section

namespace Anneal.WeakMem.TlsPanickingProof

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency

/-!
# Per-Thread TLS and `std::thread::panicking()` Proofs (`T3c`)

Standalone kernel-checked positive witnesses, parametric isolation theorems,
and fail-closed negative-mutant proofs for `Trusted.Concurrency`'s Wave 3
`T3c` per-thread Thread-Local Storage (`LocalKey`) and
`std::thread::panicking()` unwind-poisoning operational semantics.

Zero `sorry`, zero banned tactics, zero `._unsafe_rec`, and standard axioms
only.
-/

/-! ## 1. Parametric Per-Thread Isolation and Destruction Lemmas -/

private theorem if_bool_true {α : Type} (a b : α) :
    (if true = true then a else b) = a := rfl

private theorem if_bool_false {α : Type} (a b : α) :
    (if false = true then a else b) = b := rfl

/-- Updating `(tid, kid)` in `slots` makes `lookupLocalKeySlot tid kid`
return the newly written state. -/
theorem lookupLocalKeySlot_set_same (tid : ThreadId) (kid : LocalKeyId)
    (st : LocalKeySlotState)
    (slots : List (ThreadId × LocalKeyId × LocalKeySlotState)) :
    lookupLocalKeySlot tid kid (setLocalKeySlot tid kid st slots) = st := by
  induction slots with
  | nil =>
    dsimp only [setLocalKeySlot, lookupLocalKeySlot]
    rw [Nat.beq_refl, Nat.beq_refl]
    rfl
  | cons entry rest ih =>
    cases entry with
    | mk t p =>
      cases p with
      | mk k old =>
        dsimp only [setLocalKeySlot]
        cases hEq : (Nat.beq t tid && Nat.beq k kid) with
        | true =>
          rw [if_bool_true]
          dsimp only [lookupLocalKeySlot]
          rw [Nat.beq_refl, Nat.beq_refl]
          rfl
        | false =>
          rw [if_bool_false]
          dsimp only [lookupLocalKeySlot]
          rw [hEq, if_bool_false]
          exact ih

/-- Updating `(tid1, kid1)` in `slots` leaves any distinct thread `tid2`'s
slot untouched. -/
theorem lookupLocalKeySlot_set_other_thread
    (tid1 tid2 : ThreadId) (kid1 kid2 : LocalKeyId)
    (st : LocalKeySlotState)
    (slots : List (ThreadId × LocalKeyId × LocalKeySlotState))
    (hne : Nat.beq tid1 tid2 = false) :
    lookupLocalKeySlot tid2 kid2 (setLocalKeySlot tid1 kid1 st slots) =
      lookupLocalKeySlot tid2 kid2 slots := by
  induction slots with
  | nil =>
    dsimp only [setLocalKeySlot, lookupLocalKeySlot]
    rw [hne]
    rfl
  | cons entry rest ih =>
    cases entry with
    | mk t p =>
      cases p with
      | mk k old =>
        dsimp only [setLocalKeySlot]
        cases h1 : (Nat.beq t tid1 && Nat.beq k kid1) with
        | true =>
          rw [if_bool_true]
          dsimp only [lookupLocalKeySlot]
          rw [hne]
          cases h2 : Nat.beq t tid2 with
          | false => rfl
          | true =>
            have ht1 : t = tid1 := by
              cases hta : Nat.beq t tid1 with
              | true => exact Nat.eq_of_beq_eq_true hta
              | false =>
                rw [hta] at h1
                nomatch h1
            have ht2 : t = tid2 := Nat.eq_of_beq_eq_true h2
            subst ht1
            subst ht2
            rw [Nat.beq_refl] at hne
            nomatch hne
        | false =>
          rw [if_bool_false]
          dsimp only [lookupLocalKeySlot]
          cases h2 : (Nat.beq t tid2 && Nat.beq k kid2) with
          | true => rfl
          | false =>
            rw [if_bool_false]
            exact ih

/-- Destroying thread `tid1`'s TLS slots preserves every slot lookup for
any distinct thread `tid2`. -/
theorem lookupLocalKeySlot_destroy_other_thread
    (tid1 tid2 : ThreadId) (kid : LocalKeyId)
    (slots : List (ThreadId × LocalKeyId × LocalKeySlotState))
    (hne : Nat.beq tid2 tid1 = false) :
    lookupLocalKeySlot tid2 kid (tlsDestroyThreadSlots tid1 slots) =
      lookupLocalKeySlot tid2 kid slots := by
  induction slots with
  | nil => rfl
  | cons entry rest ih =>
    cases entry with
    | mk t p =>
      cases p with
      | mk k old =>
        dsimp only [tlsDestroyThreadSlots, lookupLocalKeySlot]
        cases hMatch : (Nat.beq t tid2 && Nat.beq k kid) with
        | true =>
          have ht2 : t = tid2 := by
            cases hta : Nat.beq t tid2 with
            | true => exact Nat.eq_of_beq_eq_true hta
            | false =>
              rw [hta] at hMatch
              nomatch hMatch
          subst ht2
          rw [hne]
          rfl
        | false =>
          exact ih

/-- Updating `tid1`'s unwind state leaves any distinct thread `tid2`'s
unwind state untouched. -/
theorem lookupThreadUnwind_set_other
    (tid1 tid2 : ThreadId) (u : ThreadUnwindState)
    (unwind : List (ThreadId × ThreadUnwindState))
    (hne : Nat.beq tid1 tid2 = false) :
    lookupThreadUnwind tid2 (setThreadUnwind tid1 u unwind) =
      lookupThreadUnwind tid2 unwind := by
  induction unwind with
  | nil =>
    dsimp only [setThreadUnwind, lookupThreadUnwind]
    rw [hne]
    rfl
  | cons entry rest ih =>
    cases entry with
    | mk t old =>
      dsimp only [setThreadUnwind]
      cases h1 : Nat.beq t tid1 with
      | true =>
        rw [if_bool_true]
        dsimp only [lookupThreadUnwind]
        rw [hne]
        have ht1 : t = tid1 := Nat.eq_of_beq_eq_true h1
        subst ht1
        rw [hne]
        rfl
      | false =>
        rw [if_bool_false]
        dsimp only [lookupThreadUnwind]
        cases h2 : Nat.beq t tid2 with
        | true => rfl
        | false =>
          rw [if_bool_false]
          exact ih

/-! ## 2. Shared Concrete Fixtures -/

/-- Seed modification-order timestamp matching `ensureSeededPool` from `.bot`.
-/
noncomputable def tInit : DenseTime := .pos .mid

/-- First store timestamp strictly after `tInit`. -/
noncomputable def tStep1 : DenseTime := .pos (.right .mid)

/-- Live mutable 1-byte poison-flag allocation (`allocId = 1`, value `0`). -/
noncomputable def poisonFlagAlloc : Allocation :=
  { allocId := 1
    alignLog2 := 0
    mutability := .mut
    bytes := [.init 0 none]
    live := true }

/-- Initial 2-thread `ConcurrentState` with unpoisoned flag (`0`) at
`(1, 0)`. -/
noncomputable def twoThreadPoisonState : ConcurrentState :=
  let mem0 : MemoryState :=
    { nextAllocId := 2, allocations := [poisonFlagAlloc] }
  { mem := mem0
    callerMem := { allocations := [poisonFlagAlloc] }
    concExtras := syncExtrasWithMem mem0 []
    threads := [initConcThreadState 0 [], initConcThreadState 1 []]
    sGlobalSc := []
    futexTable := [] }

/-- Initial 2-thread `ConcurrentStateTb` with unpoisoned flag (`0`) at
`(1, 0)`. -/
noncomputable def twoThreadPoisonStateTb : ConcurrentStateTb :=
  let mem0 : MemoryState :=
    { nextAllocId := 2, allocations := [poisonFlagAlloc] }
  { mem := mem0
    callerMem := { allocations := [poisonFlagAlloc] }
    tbState := { frames := [], allocTrees := [] }
    nextFrameId := 0
    nextTag := 0
    memTags := []
    allocRootTags := []
    exposedTags := []
    concExtras := syncExtrasWithMem mem0 []
    threads := [initConcThreadStateTb 0 [], initConcThreadStateTb 1 []]
    sGlobalSc := []
    futexTable := [] }

/-- Helper `TlsRuntimeState` after Thread 0 begins initializing `kid = 0`. -/
noncomputable def tlsT0Initing : TlsRuntimeState :=
  { slots := [(0, 0, .initializing)], unwind := [] }

/-- Helper `TlsRuntimeState` with Thread 0 `kid = 0 -> aid = 10`. -/
noncomputable def tlsT0Init : TlsRuntimeState :=
  { slots := [(0, 0, .initialized 10)], unwind := [] }

/-- Helper `TlsRuntimeState` with Thread 0 `aid = 10` and Thread 1 `aid = 20`
on the same `LocalKeyId = 0`. -/
noncomputable def tlsBothInit : TlsRuntimeState :=
  { slots := [(0, 0, .initialized 10), (1, 0, .initialized 20)], unwind := [] }

/-- Helper `TlsRuntimeState` after Thread 0 enters panic unwind. -/
noncomputable def tlsT0Panicking : TlsRuntimeState :=
  { slots := [], unwind := [(0, { panicDepth := 1, caughtCount := 0 })] }

/-- Helper `TlsRuntimeState` after Thread 0 catches its unwind. -/
noncomputable def tlsT0Caught : TlsRuntimeState :=
  { slots := [], unwind := [(0, { panicDepth := 0, caughtCount := 1 })] }

/-- Helper `TlsRuntimeState` after Thread 0 destroys its TLS slots while
Thread 1 remains initialized at `aid = 20`. -/
noncomputable def tlsT0Destroyed : TlsRuntimeState :=
  { slots := [(0, 0, .destroyed), (1, 0, .initialized 20)], unwind := [] }

/-! ## 3. Positive Witnesses -/

/-- Thread 0 initializing `kid = 0` to `aid = 10` leaves Thread 1's `kid = 0`
`.uninitialized`; Thread 1 then initializing `kid = 0` to `aid = 20`
preserves Thread 0's `aid = 10`. -/
theorem tls_slot_isolated_across_threads :
    tlsBeginInit emptyTlsRuntimeState 0 0 = .ok tlsT0Initing ∧
    tlsFinishInit tlsT0Initing 0 0 10 = .ok tlsT0Init ∧
    lookupLocalKeySlot 1 0 tlsT0Init.slots = .uninitialized ∧
    tlsGetAlloc tlsT0Init 1 0 = .ok none ∧
    tlsGetAlloc tlsT0Init 0 0 = .ok (some 10) ∧
    (match tlsBeginInit tlsT0Init 1 0 with
     | .ok tls1a => tlsFinishInit tls1a 1 0 20
     | .error k => .error k) = .ok tlsBothInit ∧
    tlsGetAlloc tlsBothInit 0 0 = .ok (some 10) ∧
    tlsGetAlloc tlsBothInit 1 0 = .ok (some 20) :=
  And.intro rfl
    (And.intro rfl
      (And.intro rfl
        (And.intro rfl
          (And.intro rfl
            (And.intro rfl (And.intro rfl rfl))))))

/-- Thread 0 calling `evalEnterPanicUnwind` makes
`threadIsPanicking tls 0 = true` while `threadIsPanicking tls 1 = false`. -/
theorem panicking_isolated_across_threads :
    evalEnterPanicUnwind emptyTlsRuntimeState 0 = .ok tlsT0Panicking ∧
    threadIsPanicking tlsT0Panicking 0 = true ∧
    threadIsPanicking tlsT0Panicking 1 = false ∧
    evalReadPanicking tlsT0Panicking 0 = true ∧
    evalReadPanicking tlsT0Panicking 1 = false :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))

/-- `evalCatchUnwind` after `evalEnterPanicUnwind` resets
`threadIsPanicking` to `false` and increments `caughtCount` to `1`. -/
theorem catch_unwind_resets_panicking :
    evalEnterPanicUnwind emptyTlsRuntimeState 0 = .ok tlsT0Panicking ∧
    evalCatchUnwind tlsT0Panicking 0 = .ok tlsT0Caught ∧
    threadIsPanicking tlsT0Caught 0 = false ∧
    (lookupThreadUnwind 0 tlsT0Caught.unwind).panicDepth = 0 ∧
    (lookupThreadUnwind 0 tlsT0Caught.unwind).caughtCount = 1 :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))

/-- `finishThreadWithTlsDestructors` on Thread 0 transitions Thread 0 to
`.finished` and marks Thread 0's slots `.destroyed` while preserving
Thread 1's initialized slot (`aid = 20`). -/
theorem tls_destroy_thread_preserves_other_threads :
    ∃ s1 tls1,
      evalTlsActionV2 twoThreadPoisonState tlsBothInit 0
        (.finishThreadWithTlsDestructors (.returned { ret := .unit })) =
        some (.step (s1, tls1, none, false)) ∧
      (match listGet? s1.threads 0 with
       | some th0 =>
         match th0.status with
         | .finished (.returned _) => true
         | _ => false
       | none => false) = true ∧
      lookupLocalKeySlot 0 0 tls1.slots = .destroyed ∧
      lookupLocalKeySlot 1 0 tls1.slots = .initialized 20 ∧
      tlsGetAlloc tls1 1 0 = .ok (some 20) := by
  cases h : evalTlsActionV2 twoThreadPoisonState tlsBothInit 0
      (.finishThreadWithTlsDestructors (.returned { ret := .unit })) with
  | none => nomatch h
  | some res =>
    cases res with
    | fault _ => nomatch h
    | done _ => nomatch h
    | step payload =>
      cases payload with
      | mk s1 r1 =>
        cases r1 with
        | mk tls1 r2 =>
          cases r2 with
          | mk optAid isPan =>
            refine ⟨s1, tls1, ?_, ?_, ?_, ?_, ?_⟩
            · dsimp only [evalTlsActionV2, evalFinishThreadWithTlsV2,
                twoThreadPoisonState, tlsBothInit, listGet?,
                initConcThreadState, listSet, tickThreadHb,
                tlsDestroyThread, tlsDestroyThreadSlots, threadIsPanicking,
                lookupThreadUnwind] at h
              injection h with hEq
              injection hEq with hPair
              injection hPair with hs1 hr1
              injection hr1 with htls1 hr2
              injection hr2 with hOpt hPan
              subst hs1
              subst htls1
              subst hOpt
              subst hPan
              rfl
            · dsimp only [evalTlsActionV2, evalFinishThreadWithTlsV2,
                twoThreadPoisonState, tlsBothInit, listGet?,
                initConcThreadState, listSet, tickThreadHb,
                tlsDestroyThread, tlsDestroyThreadSlots, threadIsPanicking,
                lookupThreadUnwind] at h
              injection h with hEq
              injection hEq with hPair
              injection hPair with hs1 _
              subst hs1
              rfl
            · dsimp only [evalTlsActionV2, evalFinishThreadWithTlsV2,
                twoThreadPoisonState, tlsBothInit, listGet?,
                initConcThreadState, listSet, tickThreadHb,
                tlsDestroyThread, tlsDestroyThreadSlots, threadIsPanicking,
                lookupThreadUnwind] at h
              injection h with hEq
              injection hEq with hPair
              injection hPair with _ hr1
              injection hr1 with htls1 _
              subst htls1
              rfl
            · dsimp only [evalTlsActionV2, evalFinishThreadWithTlsV2,
                twoThreadPoisonState, tlsBothInit, listGet?,
                initConcThreadState, listSet, tickThreadHb,
                tlsDestroyThread, tlsDestroyThreadSlots, threadIsPanicking,
                lookupThreadUnwind] at h
              injection h with hEq
              injection hEq with hPair
              injection hPair with _ hr1
              injection hr1 with htls1 _
              subst htls1
              rfl
            · dsimp only [evalTlsActionV2, evalFinishThreadWithTlsV2,
                twoThreadPoisonState, tlsBothInit, listGet?,
                initConcThreadState, listSet, tickThreadHb,
                tlsDestroyThread, tlsDestroyThreadSlots, threadIsPanicking,
                lookupThreadUnwind] at h
              injection h with hEq
              injection hEq with hPair
              injection hPair with _ hr1
              injection hr1 with htls1 _
              subst htls1
              rfl

/-- Tree Borrows (`ConcurrentStateTb`) mirror of
`tls_destroy_thread_preserves_other_threads`. -/
theorem tls_destroy_thread_preserves_other_threads_v3tb :
    match evalTlsActionV3Tb twoThreadPoisonStateTb tlsBothInit 0
        (.finishThreadWithTlsDestructors (.returned { ret := .unit })) with
    | some (.step (_, tls1, none, false)) =>
      lookupLocalKeySlot 0 0 tls1.slots = .destroyed ∧
      tlsGetAlloc tls1 1 0 = .ok (some 20)
    | _ => False :=
  And.intro rfl rfl

/-- Two-thread witness: Thread 0 enters panic unwind (`panicking() = true`),
executes `evalPoisonOnDropV2` (`Ordering::Release` store of `1` to the
poison flag), and Thread 1 executes `applyAtomicLoadGated`
(`Ordering::Acquire`) observing byte `1` with zero UB and acquiring Thread
0's happens-before clock. -/
theorem unwind_guard_drop_poisons_and_acquire_observes :
    match evalTlsActionV2 twoThreadPoisonState emptyTlsRuntimeState 0
        .enterPanicUnwind with
    | some (.step (s1, tls1, none, true)) =>
      threadIsPanicking tls1 0 = true ∧
      threadIsPanicking tls1 1 = false ∧
      match evalPoisonOnDropV2 s1 tls1 0 1 0 tInit tStep1 with
      | some (.step (s2, _, true)) =>
        match listGet? s2.threads 1, listGet? s1.threads 0 with
        | some th1, some th0Pre =>
          match applyAtomicLoadGated 1 .acquire 1 0 1 1 s2 th1 with
          | some (.ok (bs, _, th1', _)) =>
            bs = [.init 1 none] ∧
            hbLe th0Pre.hbClocks.hbCur th1'.hbClocks.hbCur = true
          | _ => False
        | _, _ => False
      | _ => False
    | _ => False :=
  And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- Tree Borrows (`ConcurrentStateTb`) witness that `evalPoisonOnDropV3Tb`
sets the poison flag to `1` when Thread 0 is unwinding. -/
theorem unwind_guard_drop_poisons_v3tb :
    match evalTlsActionV3Tb twoThreadPoisonStateTb emptyTlsRuntimeState 0
        .enterPanicUnwind with
    | some (.step (s1, tls1, none, true)) =>
      match evalPoisonOnDropV3Tb s1 tls1 0 1 0 tInit tStep1 with
      | some (.step (s2, _, true)) =>
        match findAllocation 1 s2.mem.allocations with
        | some alloc => alloc.bytes = [.init 1 none]
        | none => False
      | _ => False
    | _ => False := by
  exact Eq.refl _

/-- When `panicking() = false`, `evalPoisonOnDropV2` leaves the poison flag
and concurrent state completely unchanged (`0`), and Thread 1's
`Ordering::Acquire` load observes byte `0` with zero UB. -/
theorem normal_guard_drop_leaves_unpoisoned :
    evalPoisonOnDropV2 twoThreadPoisonState emptyTlsRuntimeState 0 1 0
      tInit tStep1 =
      some (.step (twoThreadPoisonState, emptyTlsRuntimeState, false)) ∧
    match listGet? twoThreadPoisonState.threads 1 with
    | some th1 =>
      match applyAtomicLoadGated 1 .acquire 1 0 1 0
          twoThreadPoisonState th1 with
      | some (.ok (bs, _, _, _)) => bs = [.init 0 none]
      | _ => False
    | none => False :=
  And.intro rfl rfl

/-! ## 4. Negative Mutant Witnesses (Fail-Closed Soundness) -/

/-- Double-panic during an active unwind (`panicDepth = 1`) fails closed
with `Except.error` (`.error .unsupported` in `evalEnterPanicUnwind` and
`some (.fault .unsupported)` in `evalTlsActionV2`). -/
theorem double_panic_during_unwind_faults :
    evalEnterPanicUnwind tlsT0Panicking 0 = .error .unsupported ∧
    evalTlsActionV2 twoThreadPoisonState tlsT0Panicking 0
      .enterPanicUnwind = some (.fault .unsupported) :=
  And.intro rfl rfl

/-- Re-entrant `tlsBeginInit` on an already `.initializing` slot (without an
intervening `tlsFinishInit`) fails closed with `.error .undefined`, as does
reading that slot mid-initialization. -/
theorem tls_reentrant_init_faults :
    tlsBeginInit tlsT0Initing 0 0 = .error .undefined ∧
    tlsGetAlloc tlsT0Initing 0 0 = .error .undefined ∧
    evalTlsActionV2 twoThreadPoisonState tlsT0Initing 0
      (.tlsBeginInit 0) = some (.fault .undefined) :=
  And.intro rfl (And.intro rfl rfl)

/-- Reading, re-initializing, or finishing a Thread 0 TLS slot after
`tlsDestroyThread` fails closed with `.error .undefined`. -/
theorem tls_access_after_destroy_faults :
    tlsDestroyThread tlsBothInit 0 = tlsT0Destroyed ∧
    tlsGetAlloc tlsT0Destroyed 0 0 = .error .undefined ∧
    tlsBeginInit tlsT0Destroyed 0 0 = .error .undefined ∧
    tlsFinishInit tlsT0Destroyed 0 0 99 = .error .undefined :=
  And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- Calling `evalCatchUnwind` when `panicDepth = 0` fails closed with
`.error .undefined` (and `some (.fault .undefined)` in `evalTlsActionV2`).
-/
theorem catch_unwind_without_panic_faults :
    evalCatchUnwind emptyTlsRuntimeState 0 = .error .undefined ∧
    evalTlsActionV2 twoThreadPoisonState emptyTlsRuntimeState 0
      .catchUnwind = some (.fault .undefined) :=
  And.intro rfl rfl

end Anneal.WeakMem.TlsPanickingProof

end
