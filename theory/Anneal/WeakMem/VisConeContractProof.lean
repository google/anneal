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

namespace Anneal.WeakMem.VisConeContractProof

open Trusted.MirAst
open Trusted.MirSemantics
open Trusted.Concurrency

/-!
# `VisCone`, `ConcurrentFnContract`, and `WM-D2` Proof Suite (`T3d`)

Standalone kernel-checked proof and negative-mutant suite (complete proofs,
Pass-1-safe syntax, standard axioms `⊆ [propext, Quot.sound]`) over
`Trusted.Concurrency`'s Ring-0 definition-only spec vocabulary:

1. **`WM-D2` Ghost Non-Interference (`waitEpisodeDepth`):**
   - `waitEpisodeDepth_settle_preserves_views`: `settleWaitEpisode` preserves
     all 12 operational fields of `ConcThreadState`.
   - `waitEpisodeDepth_non_interference_applyMemAccesses`: non-atomic memory
     access and race checking never reads `waitEpisodeDepth`.
   - `waitEpisodeDepth_non_interference`: operational stepping via
     `evalNonAtomicConcStepV2` produces identical observable post-states and
     faults modulo `waitEpisodeDepth` erasure for all programs, states,
     threads, and ghost depths.
2. **`VisCone` Encapsulated Type Invariants (Positive & Negative):**
   - `visCone_owner_module_access_allowed`: owner-module accesses are
     universally permitted by `accessRespectsVisCone`.
   - `visCone_external_disjoint_access_allowed`: external clients may access
     disjoint offsets and allocations.
   - `visCone_external_private_access_blocked` (negative mutant): external
     direct accesses overlapping encapsulated `Mutex` lock or poison fields
     return `false`.
   - `visCone_forget_guard_broken_inv_rejected` (negative mutant): leaking a
     guard via `mem::forget(guard)` (`lock = 1, data = 0`) and exposing
     `get_mut` into `(lock = 0, data = 0)` refutes `VisConePreservedByStep`.
3. **Open-World `ConcurrentFnContract` Composition & Unwind Poisoning:**
   - `openWorldModularSound_symm`, `openWorld_rely_guar_preserves_conjunction`,
     `openWorld_rely_guar_multi_step`,
     `openWorld_visCones_preserved_multi_step`, and
     `concurrentLibClaim_rely_preserves_and_no_fault`.
   - `openWorld_incompatible_guar_fails` (negative mutant): buggy client
     mutating an encapsulated lock byte falsifies `OpenWorldModularSound`.
   - `concurrentFnContract_unwind_poison_witness`: positive `-Cpanic=unwind`
     poisoning contract instantiating both `postNormal` (unlocked, unpoisoned)
     and `postUnwind` (unlocked, poisoned) linked to `T3c`'s
     `evalEnterPanicUnwind` and `threadIsPanicking`.
-/

/-! ## 1. `WM-D2` Ghost Non-Interference (`waitEpisodeDepth`) -/

/-- Erase the definition-only `waitEpisodeDepth` ghost field from `th`. -/
@[expose] def eraseWaitDepth (th : ConcThreadState) : ConcThreadState :=
  { th with waitEpisodeDepth := none }

/-- Erase `waitEpisodeDepth` from every thread in `s`. -/
@[expose] def eraseStateWaitDepth (s : ConcurrentState) : ConcurrentState :=
  { s with threads := s.threads.map eraseWaitDepth }

/-- Erase `waitEpisodeDepth` from the post-state of a `StepResult`. -/
@[expose] def eraseStepResultWaitDepth :
    StepResult ConcurrentState TerminalOut →
    StepResult ConcurrentState TerminalOut
  | .step s => .step (eraseStateWaitDepth s)
  | .done out => .done out
  | .fault k => .fault k

private theorem listSet_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat) (v : α),
      (listSet xs i v).map f = listSet (xs.map f) i (f v)
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | x :: xs, n + 1, v =>
    congrArg (fun rest => f x :: rest) (listSet_map f xs n v)

private theorem eraseWaitDepth_settle_aux (th : ConcThreadState) :
    ∀ b : Bool,
      eraseWaitDepth
        (if b then { th with waitEpisodeDepth := none } else th) =
      eraseWaitDepth th
  | true => rfl
  | false => rfl

/-- `settleWaitEpisode` never alters any field other than `waitEpisodeDepth`. -/
theorem eraseWaitDepth_settleWaitEpisode (th : ConcThreadState) :
    eraseWaitDepth (settleWaitEpisode th) = eraseWaitDepth th :=
  match th with
  | ⟨_, _, _, _, _, _, _, _, _, _, _, _, none⟩ => rfl
  | ⟨tid, frames, moCur, moAcq, moRel, sHbCur, sHbAcq, sHbRel, hbClocks,
     status, scMixed, scFenced, some d⟩ =>
    eraseWaitDepth_settle_aux
      ⟨tid, frames, moCur, moAcq, moRel, sHbCur, sHbAcq, sHbRel, hbClocks,
       status, scMixed, scFenced, some d⟩
      (Nat.blt frames.length d)

private theorem proj_eq_of_erase_eq {α : Type}
    (proj : ConcThreadState → α) {a b : ConcThreadState}
    (h : eraseWaitDepth a = eraseWaitDepth b) :
    proj (eraseWaitDepth a) = proj (eraseWaitDepth b) :=
  congrArg proj h

/-- `settleWaitEpisode` preserves all 12 operational fields of every
`ConcThreadState`. -/
theorem waitEpisodeDepth_settle_preserves_views (th : ConcThreadState) :
    (settleWaitEpisode th).tid = th.tid ∧
    (settleWaitEpisode th).frames = th.frames ∧
    (settleWaitEpisode th).moCur = th.moCur ∧
    (settleWaitEpisode th).moAcq = th.moAcq ∧
    (settleWaitEpisode th).moRel = th.moRel ∧
    (settleWaitEpisode th).sHbCur = th.sHbCur ∧
    (settleWaitEpisode th).sHbAcq = th.sHbAcq ∧
    (settleWaitEpisode th).sHbRel = th.sHbRel ∧
    (settleWaitEpisode th).hbClocks = th.hbClocks ∧
    (settleWaitEpisode th).status = th.status ∧
    (settleWaitEpisode th).scMixed = th.scMixed ∧
    (settleWaitEpisode th).scFenced = th.scFenced :=
  let h := eraseWaitDepth_settleWaitEpisode th
  ⟨proj_eq_of_erase_eq ConcThreadState.tid h,
   proj_eq_of_erase_eq ConcThreadState.frames h,
   proj_eq_of_erase_eq ConcThreadState.moCur h,
   proj_eq_of_erase_eq ConcThreadState.moAcq h,
   proj_eq_of_erase_eq ConcThreadState.moRel h,
   proj_eq_of_erase_eq ConcThreadState.sHbCur h,
   proj_eq_of_erase_eq ConcThreadState.sHbAcq h,
   proj_eq_of_erase_eq ConcThreadState.sHbRel h,
   proj_eq_of_erase_eq ConcThreadState.hbClocks h,
   proj_eq_of_erase_eq ConcThreadState.status h,
   proj_eq_of_erase_eq ConcThreadState.scMixed h,
   proj_eq_of_erase_eq ConcThreadState.scFenced h⟩

/-- Operational non-atomic memory access and data-race checks depend only on
`tid`, `hbClocks.hbCur`, `accs`, and `extras`, never on `waitEpisodeDepth`. -/
theorem waitEpisodeDepth_non_interference_applyMemAccesses
    (th : ConcThreadState) (d : Option Nat)
    (accs : List MemAccess) (extras : List AllocConcExtra) :
    applyMemAccesses ({ th with waitEpisodeDepth := d }).tid
      ({ th with waitEpisodeDepth := d }).hbClocks.hbCur accs extras =
    applyMemAccesses th.tid th.hbClocks.hbCur accs extras :=
  rfl

private theorem eraseWaitDepth_tick_settle_with_depth (th : ConcThreadState)
    (d : Option Nat) :
    eraseWaitDepth
      (tickThreadHb (settleWaitEpisode { th with waitEpisodeDepth := d })) =
    eraseWaitDepth (tickThreadHb (settleWaitEpisode th)) :=
  Eq.trans
    (congrArg tickThreadHb
      (eraseWaitDepth_settleWaitEpisode { th with waitEpisodeDepth := d }))
    (Eq.symm (congrArg tickThreadHb (eraseWaitDepth_settleWaitEpisode th)))

private theorem nonAtomicTail_erase_eq (tid : ThreadId)
    (s : ConcurrentState) (ex1 : List AllocConcExtra)
    (th : ConcThreadState) (d : Option Nat) :
    ∀ seqRes : StepResult State TerminalOut,
      eraseStepResultWaitDepth
        (match seqRes with
         | .fault k => .fault k
         | .done out =>
           let thDone := tickThreadHb (settleWaitEpisode
             { { th with waitEpisodeDepth := d } with
               frames := [], status := .finished out })
           .step { s with
             concExtras := syncExtrasWithMem s.mem ex1
             threads := listSet s.threads tid thDone }
         | .step seqNext =>
           let thNext := tickThreadHb (settleWaitEpisode
             { { th with waitEpisodeDepth := d } with
               frames := seqNext.frames })
           .step { s with
             mem := seqNext.mem
             callerMem := seqNext.callerMem
             concExtras := syncExtrasWithMem seqNext.mem ex1
             threads := listSet s.threads tid thNext }) =
      eraseStepResultWaitDepth
        (match seqRes with
         | .fault k => .fault k
         | .done out =>
           let thDone := tickThreadHb (settleWaitEpisode
             { th with frames := [], status := .finished out })
           .step { s with
             concExtras := syncExtrasWithMem s.mem ex1
             threads := listSet s.threads tid thDone }
         | .step seqNext =>
           let thNext := tickThreadHb (settleWaitEpisode
             { th with frames := seqNext.frames })
           .step { s with
             mem := seqNext.mem
             callerMem := seqNext.callerMem
             concExtras := syncExtrasWithMem seqNext.mem ex1
             threads := listSet s.threads tid thNext })
  | .fault _ => rfl
  | .done out => by
    dsimp only [eraseStepResultWaitDepth, eraseStateWaitDepth]
    rw [listSet_map, listSet_map]
    have hTh := eraseWaitDepth_tick_settle_with_depth
      { th with frames := [], status := .finished out } d
    rw [hTh]
  | .step seqNext => by
    dsimp only [eraseStepResultWaitDepth, eraseStateWaitDepth]
    rw [listSet_map, listSet_map]
    have hTh := eraseWaitDepth_tick_settle_with_depth
      { th with frames := seqNext.frames } d
    rw [hTh]

/-- `WM-D2` ghost non-interference theorem: mutating `th.waitEpisodeDepth` to
any `d : Option Nat` produces the exact same observable step result (modulo
erasing `waitEpisodeDepth` in post-states) under `evalNonAtomicConcStepV2`,
so operational transitions and UB checks never branch on `waitEpisodeDepth`. -/
theorem waitEpisodeDepth_non_interference (p : Program) (tid : ThreadId)
    (s : ConcurrentState) (th : ConcThreadState) (d : Option Nat) :
    eraseStepResultWaitDepth
      (evalNonAtomicConcStepV2 p tid s { th with waitEpisodeDepth := d }) =
    eraseStepResultWaitDepth (evalNonAtomicConcStepV2 p tid s th) := by
  cases th with
  | mk thTid frames moCur moAcq moRel sHbCur sHbAcq sHbRel hbClocks
       status scMixed scFenced wd =>
    unfold evalNonAtomicConcStepV2
    dsimp only []
    cases frames with
    | nil => rfl
    | cons frame restFrames =>
      dsimp only []
      cases Trusted.MirSemantics.getElem? p.bodies frame.defId with
      | none => rfl
      | some body =>
        dsimp only []
        cases stepAccessesV2 p body frame restFrames s.mem with
        | error _ => rfl
        | ok accs =>
          dsimp only []
          cases applyMemAccesses tid hbClocks.hbCur accs s.concExtras with
          | error _ => rfl
          | ok ex1 =>
            dsimp only []
            exact nonAtomicTail_erase_eq tid s ex1
              ⟨thTid, frame :: restFrames, moCur, moAcq, moRel, sHbCur,
               sHbAcq, sHbRel, hbClocks, status, scMixed, scFenced, wd⟩
              d _

/-! ## 2. `VisCone` Positive & Negative Witnesses -/

private theorem natBeq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => natBeq_refl n

/-- Defining module ID for the concrete `Mutex` fixture. -/
@[expose] def mutexModId : VisModuleId := 10

/-- External safe client module ID distinct from `mutexModId`. -/
@[expose] def clientModId : VisModuleId := 20

/-- Allocation ID backing the concrete `Mutex` fixture (`9` bytes). -/
@[expose] def mutexAllocId : AllocId := 1

/-- Disjoint allocation ID accessible by external safe clients. -/
@[expose] def otherAllocId : AllocId := 2

/-- Encapsulated 4-byte lock word at `(mutexAllocId, [0, 4))`. -/
@[expose] def mutexLockRange : VisFieldRange :=
  { allocId := mutexAllocId, offset := 0, size := 4, ownerModule := mutexModId }

/-- Encapsulated 1-byte poison flag at `(mutexAllocId, [4, 5))`. -/
@[expose] def mutexPoisonRange : VisFieldRange :=
  { allocId := mutexAllocId, offset := 4, size := 1, ownerModule := mutexModId }

/-- Read one initialized byte from `(aid, off)` in `s.mem`. -/
@[expose] noncomputable def readAllocByte (s : ConcurrentState)
    (aid : AllocId) (off : Nat) : Option UInt8 :=
  match findAllocation aid s.mem.allocations with
  | none => none
  | some alloc =>
    match listGet? alloc.bytes off with
    | some (.init b _) => some b
    | _ => none

/-- Construct a concrete 1-thread `ConcurrentState` holding one `Mutex`
allocation (`[0, 4)` lock word, `[4, 5)` poison flag, `[8, 9)` data byte). -/
@[expose] noncomputable def mkMutexState (lockVal poisonVal dataVal : UInt8)
    (thStatus : ConcThreadStatus := .active) : ConcurrentState :=
  let alloc : Allocation :=
    { allocId := mutexAllocId
      alignLog2 := 2
      mutability := .mut
      bytes :=
        [.init lockVal none, .init 0 none, .init 0 none, .init 0 none,
         .init poisonVal none, .init 0 none, .init 0 none, .init 0 none,
         .init dataVal none]
      live := true }
  let th0 : ConcThreadState :=
    { initConcThreadState 0 [] with status := thStatus }
  { mem := { nextAllocId := 2, allocations := [alloc], exposedAllocs := [] }
    callerMem := ⟨[]⟩
    concExtras := []
    threads := [th0]
    sGlobalSc := []
    futexTable := [] }

/-- Concrete `VisCone` encapsulating `Mutex` lock and poison fields with
invariant `lock_word = 0 → data = 42`. -/
@[expose] def mutexVisCone : VisCone :=
  { ownerModule := mutexModId
    encapsulated := [mutexLockRange, mutexPoisonRange]
    inv := fun s =>
      readAllocByte s mutexAllocId 0 = some 0 →
      readAllocByte s mutexAllocId 8 = some 42 }

/-- Owner-module access to the encapsulated lock word. -/
@[expose] def lockWriteAcc : MemAccess :=
  { kind := .write, allocId := mutexAllocId, offset := 0, size := 4 }

/-- Access to the encapsulated poison flag. -/
@[expose] def poisonReadAcc : MemAccess :=
  { kind := .read, allocId := mutexAllocId, offset := 4, size := 1 }

/-- Disjoint access to the payload data byte at `[8, 9)`. -/
@[expose] def payloadReadAcc : MemAccess :=
  { kind := .read, allocId := mutexAllocId, offset := 8, size := 1 }

/-- Access to a separate allocation (`otherAllocId`). -/
@[expose] def otherAllocWriteAcc : MemAccess :=
  { kind := .write, allocId := otherAllocId, offset := 0, size := 4 }

/-- Positive universal witness: inside `cone.ownerModule`, every access is
permitted by `accessRespectsVisCone` (subject to API-boundary invariant
preservation). -/
theorem visCone_owner_module_access_allowed (cone : VisCone)
    (acc : MemAccess) :
    accessRespectsVisCone cone.ownerModule cone acc = true := by
  unfold accessRespectsVisCone
  rw [natBeq_refl]
  rfl

/-- Concrete positive witness: `mutexModId` may access both its lock word and
poison flag. -/
theorem visCone_owner_module_mutex_fields_allowed :
    accessesRespectVisCone mutexModId mutexVisCone
      [lockWriteAcc, poisonReadAcc] = true :=
  rfl

/-- Positive witness: external safe clients (`clientModId ≠ mutexModId`) may
access disjoint payload offsets and distinct allocations. -/
theorem visCone_external_disjoint_access_allowed :
    accessRespectsVisCone clientModId mutexVisCone payloadReadAcc = true ∧
    accessRespectsVisCone clientModId mutexVisCone otherAllocWriteAcc = true ∧
    accessesRespectVisCone clientModId mutexVisCone
      [payloadReadAcc, otherAllocWriteAcc] = true :=
  ⟨rfl, rfl, rfl⟩

/-- Negative mutant: external safe clients directly touching the encapsulated
`Mutex` lock word or poison flag are rejected (`false`). -/
theorem visCone_external_private_access_blocked :
    accessRespectsVisCone clientModId mutexVisCone lockWriteAcc = false ∧
    accessRespectsVisCone clientModId mutexVisCone poisonReadAcc = false ∧
    accessesRespectVisCone clientModId mutexVisCone
      [payloadReadAcc, lockWriteAcc] = false :=
  ⟨rfl, rfl, rfl⟩

/-- State left behind after `mem::forget(guard)`: lock word remains `1` while
the payload data byte was left in a transiently broken state (`0 ≠ 42`). -/
@[expose] noncomputable def sForgottenGuard : ConcurrentState :=
  mkMutexState 1 0 0

/-- Corrupt unlocked state produced by a buggy `get_mut` that resets the lock
word to `0` despite the forgotten guard, exposing broken data `0`. -/
@[expose] noncomputable def sCorruptUnlocked : ConcurrentState :=
  mkMutexState 0 0 0

/-- Buggy `get_mut` step relation transitioning `sForgottenGuard` to
`sCorruptUnlocked`. -/
@[expose] def buggyGetMutStep (s s' : ConcurrentState) : Prop :=
  s = sForgottenGuard ∧ s' = sCorruptUnlocked

/-- Negative mutant: `sForgottenGuard` satisfies `mutexVisCone.inv` (since the
lock is held), yet `buggyGetMutStep` breaks `mutexVisCone.inv` upon exposing
`lock_word = 0` with invalid data `0`, refuting `VisConePreservedByStep`. -/
theorem visCone_forget_guard_broken_inv_rejected :
    mutexVisCone.inv sForgottenGuard ∧
    ¬ VisConePreservedByStep buggyGetMutStep mutexVisCone :=
  let hForgotten : mutexVisCone.inv sForgottenGuard :=
    fun hLock => nomatch hLock
  let hNotPreserved : ¬ VisConePreservedByStep buggyGetMutStep mutexVisCone :=
    fun hPres =>
      let hPost : mutexVisCone.inv sCorruptUnlocked :=
        hPres sForgottenGuard sCorruptUnlocked hForgotten ⟨rfl, rfl⟩
      let hBad : readAllocByte sCorruptUnlocked mutexAllocId 8 = some 42 :=
        hPost rfl
      nomatch hBad
  ⟨hForgotten, hNotPreserved⟩

/-! ## 3. Open-World `ConcurrentFnContract` Composition & Unwind Poisoning -/

/-- Symmetry of mutual rely-guarantee compatibility (`OpenWorldModularSound`).
-/
theorem openWorldModularSound_symm
    (c1 c2 : ConcurrentFnContract) (tid1 tid2 : ThreadId)
    (h : OpenWorldModularSound c1 c2 tid1 tid2) :
    OpenWorldModularSound c2 c1 tid2 tid1 :=
  ⟨h.2, h.1⟩

/-- Single-step open-world composition: if `c1` (on `tid1`) and `c2` (on
`tid2`) are mutually rely/guarantee-compatible, `P1`/`P2` are closed under
their respective relies, and each contract's guarantee preserves its own
predicate, then any interleaved step preserves `P1 s ∧ P2 s`. -/
theorem openWorld_rely_guar_preserves_conjunction
    (c1 c2 : ConcurrentFnContract) (tid1 tid2 : ThreadId)
    (P1 P2 : ConcurrentState → Prop)
    (hCompat : OpenWorldModularSound c1 c2 tid1 tid2)
    (hP1Rely : RelyClosed (c1.rely tid1) P1)
    (hP2Rely : RelyClosed (c2.rely tid2) P2)
    (hP1Guar : ∀ s s', P1 s → c1.guar tid1 s s' → P1 s')
    (hP2Guar : ∀ s s', P2 s → c2.guar tid2 s s' → P2 s')
    {s s' : ConcurrentState}
    (hBoth : P1 s ∧ P2 s)
    (hStep : c1.guar tid1 s s' ∨ c2.guar tid2 s s') :
    P1 s' ∧ P2 s' :=
  Or.elim hStep
    (fun h1 =>
      ⟨hP1Guar s s' hBoth.1 h1,
       hP2Rely s s' hBoth.2 (hCompat.1 s s' h1)⟩)
    (fun h2 =>
      ⟨hP1Rely s s' hBoth.1 (hCompat.2 s s' h2),
       hP2Guar s s' hBoth.2 h2⟩)

/-- Reflexive-transitive closure of arbitrary finite interleaved steps taken
under `c1.guar tid1` and `c2.guar tid2`. -/
inductive InterleavedGuarReaches
    (c1 c2 : ConcurrentFnContract) (tid1 tid2 : ThreadId) :
    ConcurrentState → ConcurrentState → Prop where
  | refl (s : ConcurrentState) :
      InterleavedGuarReaches c1 c2 tid1 tid2 s s
  | step1 {s₁ s₂ s₃ : ConcurrentState} :
      InterleavedGuarReaches c1 c2 tid1 tid2 s₁ s₂ →
      c1.guar tid1 s₂ s₃ →
      InterleavedGuarReaches c1 c2 tid1 tid2 s₁ s₃
  | step2 {s₁ s₂ s₃ : ConcurrentState} :
      InterleavedGuarReaches c1 c2 tid1 tid2 s₁ s₂ →
      c2.guar tid2 s₂ s₃ →
      InterleavedGuarReaches c1 c2 tid1 tid2 s₁ s₃

/-- Inductive multi-step closure: arbitrary finite interleavings of mutually
compatible open-world contracts `c1` and `c2` preserve `P1 s ∧ P2 s`. -/
theorem openWorld_rely_guar_multi_step
    (c1 c2 : ConcurrentFnContract) (tid1 tid2 : ThreadId)
    (P1 P2 : ConcurrentState → Prop)
    (hCompat : OpenWorldModularSound c1 c2 tid1 tid2)
    (hP1Rely : RelyClosed (c1.rely tid1) P1)
    (hP2Rely : RelyClosed (c2.rely tid2) P2)
    (hP1Guar : ∀ s s', P1 s → c1.guar tid1 s s' → P1 s')
    (hP2Guar : ∀ s s', P2 s → c2.guar tid2 s s' → P2 s')
    {s₀ s : ConcurrentState}
    (hInit : P1 s₀ ∧ P2 s₀)
    (hReach : InterleavedGuarReaches c1 c2 tid1 tid2 s₀ s) :
    P1 s ∧ P2 s :=
  match hReach with
  | .refl _ => hInit
  | .step1 hPrev h1 =>
    openWorld_rely_guar_preserves_conjunction c1 c2 tid1 tid2 P1 P2
      hCompat hP1Rely hP2Rely hP1Guar hP2Guar
      (openWorld_rely_guar_multi_step c1 c2 tid1 tid2 P1 P2
        hCompat hP1Rely hP2Rely hP1Guar hP2Guar hInit hPrev)
      (Or.inl h1)
  | .step2 hPrev h2 =>
    openWorld_rely_guar_preserves_conjunction c1 c2 tid1 tid2 P1 P2
      hCompat hP1Rely hP2Rely hP1Guar hP2Guar
      (openWorld_rely_guar_multi_step c1 c2 tid1 tid2 P1 P2
        hCompat hP1Rely hP2Rely hP1Guar hP2Guar hInit hPrev)
      (Or.inr h2)

/-- Open-world `VisCone` framing across arbitrary finite interleavings: two
well-formed, mutually compatible contracts whose guarantees preserve their own
encapsulated cones preserve all cones of both contracts together. -/
theorem openWorld_visCones_preserved_multi_step
    (c1 c2 : ConcurrentFnContract) (tid1 tid2 : ThreadId)
    (hWf1 : ContractWellFormed c1 tid1)
    (hWf2 : ContractWellFormed c2 tid2)
    (hCompat : OpenWorldModularSound c1 c2 tid1 tid2)
    (hGuar1 : ∀ cone, cone ∈ c1.cones →
      VisConePreservedByStep (c1.guar tid1) cone)
    (hGuar2 : ∀ cone, cone ∈ c2.cones →
      VisConePreservedByStep (c2.guar tid2) cone)
    {s₀ s : ConcurrentState}
    (hInit : AllVisConesHold c1.cones s₀ ∧ AllVisConesHold c2.cones s₀)
    (hReach : InterleavedGuarReaches c1 c2 tid1 tid2 s₀ s) :
    AllVisConesHold c1.cones s ∧ AllVisConesHold c2.cones s :=
  openWorld_rely_guar_multi_step c1 c2 tid1 tid2
    (AllVisConesHold c1.cones) (AllVisConesHold c2.cones)
    hCompat
    (fun s1 s2 hAll hR cone hMem =>
      hWf1.2.2.2.2.2 cone hMem s1 s2 (hAll cone hMem) hR)
    (fun s1 s2 hAll hR cone hMem =>
      hWf2.2.2.2.2.2 cone hMem s1 s2 (hAll cone hMem) hR)
    (fun s1 s2 hAll hG cone hMem =>
      hGuar1 cone hMem s1 s2 (hAll cone hMem) hG)
    (fun s1 s2 hAll hG cone hMem =>
      hGuar2 cone hMem s1 s2 (hAll cone hMem) hG)
    hInit hReach

/-- Open-world `ConcurrentLibClaim` soundness under arbitrary rely steps: any
environment transition admitted by `c.rely tid` preserves `c.pre`, preserves
all encapsulated `VisCone` invariants, and prevents `ConcStepV2ForTid p tid`
from faulting. -/
theorem concurrentLibClaim_rely_preserves_and_no_fault
    (p : Program) (c : ConcurrentFnContract) (tid : ThreadId)
    (hClaim : ConcurrentLibClaim p c tid)
    {s s' : ConcurrentState}
    (hPre : c.pre s tid)
    (hCones : AllVisConesHold c.cones s)
    (hRely : c.rely tid s s') :
    c.pre s' tid ∧
    AllVisConesHold c.cones s' ∧
    (∀ k : FaultKind, ¬ ConcStepV2ForTid p tid s' (.fault k)) :=
  let hPre' : c.pre s' tid := hClaim.1.2.2.1 s s' hPre hRely
  let hCones' : AllVisConesHold c.cones s' :=
    fun cone hMem => hClaim.1.2.2.2.2.2 cone hMem s s' (hCones cone hMem) hRely
  let hNoFault : ∀ k : FaultKind, ¬ ConcStepV2ForTid p tid s' (.fault k) :=
    fun k hStep => hClaim.2 s' hPre' hCones' (.fault k) hStep
  ⟨hPre', hCones', hNoFault⟩

/-- Clean unlocked `Mutex` state (`lock = 0, poison = 0, data = 42`). -/
@[expose] noncomputable def sUnlockedClean : ConcurrentState :=
  mkMutexState 0 0 42 (.finished (.returned ⟨.unit, ⟨[]⟩⟩))

/-- Clean locked `Mutex` state (`lock = 1, poison = 0, data = 42`). -/
@[expose] noncomputable def sLockedClean : ConcurrentState :=
  mkMutexState 1 0 42 .active

/-- Unlocked poisoned `Mutex` state after `-Cpanic=unwind` guard drop
(`lock = 0, poison = 1, data = 0`). -/
@[expose] noncomputable def sUnlockedPoisoned : ConcurrentState :=
  mkMutexState 0 1 0 (.finished (.unwound ⟨[]⟩))

/-- Library contract relying on external threads not mutating the encapsulated
lock byte. -/
@[expose] def mutexLibContract : ConcurrentFnContract :=
  { ownerModule := mutexModId
    cones := [mutexVisCone]
    pre := fun _ _ => True
    rely := fun _ s s' =>
      readAllocByte s mutexAllocId 0 = readAllocByte s' mutexAllocId 0
    guar := fun _ s s' => s' = s
    postNormal := fun _ _ => True
    postUnwind := fun _ _ => True }

/-- Buggy external client contract whose guarantee mutates the encapsulated
lock byte directly (`0 → 1`), violating `mutexLibContract.rely`. -/
@[expose] def buggyClientContract : ConcurrentFnContract :=
  { ownerModule := clientModId
    cones := []
    pre := fun _ _ => True
    rely := fun _ _ _ => True
    guar := fun _ s s' => s = sUnlockedClean ∧ s' = sLockedClean
    postNormal := fun _ _ => True
    postUnwind := fun _ _ => True }

/-- Negative mutant: a buggy client whose guarantee writes an encapsulated
`Mutex` lock byte directly falsifies `OpenWorldModularSound`. -/
theorem openWorld_incompatible_guar_fails :
    ¬ OpenWorldModularSound buggyClientContract mutexLibContract 0 1 :=
  fun hCompat =>
    let hEq :
        readAllocByte sUnlockedClean mutexAllocId 0 =
        readAllocByte sLockedClean mutexAllocId 0 :=
      hCompat.1 sUnlockedClean sLockedClean ⟨rfl, rfl⟩
    nomatch hEq

/-- Poison-aware `Mutex` `VisCone`: whenever unlocked AND unpoisoned, the
protected payload holds valid data (`42`); if poisoned during unwind, the
payload may hold torn data. -/
@[expose] def mutexPoisonVisCone : VisCone :=
  { ownerModule := mutexModId
    encapsulated := [mutexLockRange, mutexPoisonRange]
    inv := fun s =>
      readAllocByte s mutexAllocId 0 = some 0 →
      readAllocByte s mutexAllocId 4 = some 0 →
      readAllocByte s mutexAllocId 8 = some 42 }

/-- Open-world `MutexGuard::drop` contract distinguishing normal drop
(`postNormal`: unlocked, unpoisoned, valid data) from `-Cpanic=unwind` drop
(`postUnwind`: unlocked, poisoned). -/
@[expose] def mutexPoisonContract : ConcurrentFnContract :=
  { ownerModule := mutexModId
    cones := [mutexPoisonVisCone]
    pre := fun s tid =>
      tid = 0 ∧
      readAllocByte s mutexAllocId 0 = some 1 ∧
      readAllocByte s mutexAllocId 4 = some 0
    rely := fun _ s s' =>
      readAllocByte s mutexAllocId 0 = readAllocByte s' mutexAllocId 0 ∧
      readAllocByte s mutexAllocId 4 = readAllocByte s' mutexAllocId 4 ∧
      readAllocByte s mutexAllocId 8 = readAllocByte s' mutexAllocId 8
    guar := fun _ s s' =>
      s' = s ∨
      (readAllocByte s mutexAllocId 0 = some 1 ∧
       readAllocByte s' mutexAllocId 0 = some 0)
    postNormal := fun s tid =>
      tid = 0 ∧
      readAllocByte s mutexAllocId 0 = some 0 ∧
      readAllocByte s mutexAllocId 4 = some 0 ∧
      readAllocByte s mutexAllocId 8 = some 42
    postUnwind := fun s tid =>
      tid = 0 ∧
      readAllocByte s mutexAllocId 0 = some 0 ∧
      readAllocByte s mutexAllocId 4 = some 1 }

/-- Normal TLS runtime state (`threadIsPanicking = false`). -/
@[expose] noncomputable def tlsNormal : TlsRuntimeState :=
  emptyTlsRuntimeState

/-- Unwinding TLS runtime state reached via `evalEnterPanicUnwind tlsNormal 0`
(`threadIsPanicking = true`). -/
@[expose] def tlsUnwinding : TlsRuntimeState :=
  { slots := [], unwind := [(0, { panicDepth := 1, caughtCount := 0 })] }

/-- Guard-drop step relation driven by `T3c`'s `threadIsPanicking tls tid`:
normal drops unlock without poisoning (`sUnlockedClean`), whereas unwind drops
unlock and set the poison byte (`sUnlockedPoisoned`). -/
@[expose] def mutexDropStep (tls : TlsRuntimeState) (tid : ThreadId)
    (s : ConcurrentState) (res : StepResult ConcurrentState TerminalOut) :
    Prop :=
  tid = 0 ∧ s = sLockedClean ∧
  res = .step (if threadIsPanicking tls tid then sUnlockedPoisoned
               else sUnlockedClean)

private theorem mutexPoisonContract_wellFormed :
    ContractWellFormed mutexPoisonContract 0 :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩,
   fun _ _ _ h12 h23 =>
     ⟨Eq.trans h12.1 h23.1, Eq.trans h12.2.1 h23.2.1,
      Eq.trans h12.2.2 h23.2.2⟩,
   fun _ _ hPre hR =>
     ⟨hPre.1, Eq.trans (Eq.symm hR.1) hPre.2.1,
      Eq.trans (Eq.symm hR.2.1) hPre.2.2⟩,
   fun _ _ hPost hR =>
     ⟨hPost.1, Eq.trans (Eq.symm hR.1) hPost.2.1,
      Eq.trans (Eq.symm hR.2.1) hPost.2.2.1,
      Eq.trans (Eq.symm hR.2.2) hPost.2.2.2⟩,
   fun _ _ hPost hR =>
     ⟨hPost.1, Eq.trans (Eq.symm hR.1) hPost.2.1,
      Eq.trans (Eq.symm hR.2.1) hPost.2.2⟩,
   fun cone hMem => by
     cases hMem with
     | head =>
       intro s1 s2 hInv hR hLock2 hPois2
       exact Eq.trans (Eq.symm hR.2.2)
         (hInv (Eq.trans hR.1 hLock2) (Eq.trans hR.2.1 hPois2))
     | tail _ hEmpty => nomatch hEmpty⟩

/-- Positive `-Cpanic=unwind` poisoning witness: instantiates
`mutexPoisonContract` with both `postNormal` (unlocked, unpoisoned, valid data)
and `postUnwind` (unlocked, poisoned), verifies `ContractWellFormed`, links
directly to `T3c`'s `evalEnterPanicUnwind` and `threadIsPanicking`, and checks
`ConcurrentStepSafeUnderContract` on both normal and unwinding drops. -/
theorem concurrentFnContract_unwind_poison_witness :
    ContractWellFormed mutexPoisonContract 0 ∧
    threadIsPanicking tlsNormal 0 = false ∧
    evalEnterPanicUnwind tlsNormal 0 = .ok tlsUnwinding ∧
    threadIsPanicking tlsUnwinding 0 = true ∧
    ConcurrentStepSafeUnderContract (mutexDropStep tlsNormal)
      mutexPoisonContract 0 sLockedClean ∧
    ConcurrentStepSafeUnderContract (mutexDropStep tlsUnwinding)
      mutexPoisonContract 0 sLockedClean ∧
    (mutexPoisonContract.postNormal sUnlockedClean 0 ∧
     ¬ mutexPoisonContract.postUnwind sUnlockedClean 0) ∧
    (mutexPoisonContract.postUnwind sUnlockedPoisoned 0 ∧
     ¬ mutexPoisonContract.postNormal sUnlockedPoisoned 0) :=
  let hSafeNormal :
      ConcurrentStepSafeUnderContract (mutexDropStep tlsNormal)
        mutexPoisonContract 0 sLockedClean := by
    intro res hStep
    cases hStep.2.2
    refine ⟨Or.inr ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
    intro cone hMem
    cases hMem with
    | head => intro _ _; rfl
    | tail _ hEmpty => nomatch hEmpty
  let hSafeUnwind :
      ConcurrentStepSafeUnderContract (mutexDropStep tlsUnwinding)
        mutexPoisonContract 0 sLockedClean := by
    intro res hStep
    cases hStep.2.2
    refine ⟨Or.inr ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl, rfl⟩⟩
    intro cone hMem
    cases hMem with
    | head => intro _ hPois; nomatch hPois
    | tail _ hEmpty => nomatch hEmpty
  let hNormDisj :
      mutexPoisonContract.postNormal sUnlockedClean 0 ∧
      ¬ mutexPoisonContract.postUnwind sUnlockedClean 0 :=
    ⟨⟨rfl, rfl, rfl, rfl⟩, fun h => nomatch h.2.2⟩
  let hUnwDisj :
      mutexPoisonContract.postUnwind sUnlockedPoisoned 0 ∧
      ¬ mutexPoisonContract.postNormal sUnlockedPoisoned 0 :=
    ⟨⟨rfl, rfl, rfl⟩, fun h => nomatch h.2.2.1⟩
  ⟨mutexPoisonContract_wellFormed, rfl, rfl, rfl,
   hSafeNormal, hSafeUnwind, hNormDisj, hUnwDisj⟩

end Anneal.WeakMem.VisConeContractProof

end
