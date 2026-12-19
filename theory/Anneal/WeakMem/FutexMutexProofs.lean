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

namespace Anneal.WeakMem.FutexMutexProofs

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency

/-!
# Futex Mutex Witnesses (`Anneal.WeakMem.FutexMutexProofs`)

Step 1 of 2 for the three-state futex mutex of
`tests/corpora/weakmem/futex_mutex.rs` and its two mutants
(`futex_mutant_relaxed.rs`, `futex_mutant_lost_wake.rs`). Every execution
fact below is a replayed schedule on the real machine (`tryConcStepV2`,
`ConcStepV2`, `ConcReachesV2`), not on a model of it.

## What this module proves

1. **`futex_mutant_relaxed_reaches_dataRace`.** With the contended
   `swap(CONTENDED, Acquire)` weakened to `Relaxed`, a schedule reaches a
   faulting step. `relaxed_prefix_trace` pins the fault to thread `1`'s
   payload write. The machine reports a data race as
   `FaultKind.undefined`; it has no separate data-race fault kind.
   `futex_mutex_same_schedule_ok` replays the same schedule on the correct
   mutex to completion.
2. **`futex_mutant_lost_wake_reaches_deadlock`.** With the contended
   `swap(CONTENDED, Acquire)` replaced by
   `compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed)` and the wait on
   `LOCKED`, a three-thread schedule reaches a state in which threads `1`
   and `2` satisfy `IsDeadlockedSubsystemProgress`: thread `0` has unlocked
   without a wake and returned, so no step of a thread outside `[1, 2]`
   exists. `futex_mutant_lost_wake_not_deadlockFree` concludes
   `¬ DeadlockFreeV2`.
3. **`futex_mutant_lost_wake_not_waitEpisode_deadlock`.** The same state is
   *not* an `IsDeadlockedSubsystemWaitEpisode` for any thread set: a waiter
   that wakes spuriously reloads `UNLOCKED`, takes the lock, and returns.
   The lost wake is therefore a progress deadlock only. It refutes
   `DeadlockFreeProgress`, not `DeadlockFreeWaitEpisode`.
4. **`futex_mutex_contended_handoff_ok`.** On the correct mutex, thread `1`
   blocks in `futex_wait` (`contended_blocks_trace`), thread `0` writes the
   payload, unlocks, and wakes it, and both threads return.
   `futex_mutex_wake_hands_off_views`
   checks that the wake joins the waker's `(moCur, hbCur)` into the woken
   thread.
5. **`futex_mutex_spurious_wakeup_retry_ok`.** The same schedule with a
   spurious wakeup of thread `1` while the lock is held: it reloads
   `CONTENDED`, blocks again (`spurious_blocks_again_trace`), and the
   schedule completes.
   `futex_mutex_spurious_wakeup_no_sync` checks that the spurious wakeup
   gives thread `1` no happens-before edge from thread `0`.

## What this module does not prove

- **No all-interleavings result for the correct mutex.** Items 4 and 5 are
  single schedules. Fault freedom and deadlock freedom of `futexProg` over
  every interleaving, timestamp choice, and spurious wakeup need an
  invariant and are left to Step 2.
- **The models are hand-written, not captured.** Each program is one body
  that inlines `lock`, `lock_contended`, `unlock`, and `wake` into
  `GuardedFutexMutex::lock_write_unlock`. Relative to the fixtures:
  - `spin` is a single `load(Relaxed)` (spin budget `0` instead of `100`);
  - the retry `compare_exchange` that `lock_contended` runs before its loop
    when `spin` returns `UNLOCKED` is omitted, so that case goes to the
    loop's own acquisition;
  - the atomic word and the payload cell are two reference arguments
    instead of one `&self`;
  - the `None` timeout of `futex_wait` is an argument local, because the
    machine has no constant of type `Option<u64>` (it never reads it).
- The initial states are built by `initConcStateCore` from fixed frames;
  no entry-argument validity predicate is involved.
-/

/-! ## 1. Trace Replay -/

theorem reaches_trans
    {step : ConcurrentState → StepResult ConcurrentState TerminalOut → Prop}
    {s₁ s₂ s₃ : ConcurrentState}
    (h12 : ConcReachesCore step s₁ s₂)
    (h23 : ConcReachesCore step s₂ s₃) :
    ConcReachesCore step s₁ s₃ := by
  induction h23 with
  | refl => exact h12
  | tail _ hSt ih => exact ConcReachesCore.tail ih hSt

/-- A choice that `tryConcStepV2` accepts is a `ConcStepV2` step. -/
theorem concStepV2_of_try {p : Program} {s : ConcurrentState}
    {c : ConcChoice} {r : StepResult ConcurrentState TerminalOut}
    (h : tryConcStepV2 p s c = some r) : ConcStepV2 p s r := by
  refine ⟨c, Or.inl ?_, ?_⟩
  · rw [h]; rfl
  · change evalConcChoiceCore (tryConcStepV2 p) c s = r
    dsimp only [evalConcChoiceCore]
    rw [h]

/-- A choice that `tryConcStepV2` rejects evaluates to the fail-closed
fault, never to a `.step`. -/
theorem eval_of_try_none {p : Program} {s : ConcurrentState}
    {c : ConcChoice} (h : tryConcStepV2 p s c = none) :
    evalConcChoiceCore (tryConcStepV2 p) c s = .fault .unsupported := by
  dsimp only [evalConcChoiceCore]
  rw [h]

/-- One replay step of `traceFault`: continue on `.step`, report `.fault`,
and give up on `.done` or a choice that is not enabled. -/
@[expose] noncomputable def traceFaultStep
    (next : ConcurrentState → Option FaultKind) :
    Option (StepResult ConcurrentState TerminalOut) → Option FaultKind
  | some (.step s') => next s'
  | some (.fault k) => some k
  | some (.done _) => none
  | none => none

/-- Replay the scheduler choices `tr` from `s` on `tryConcStepV2` and return
the fault kind of the first faulting step, or `none` if a choice is not
enabled or the trace ends without a fault. -/
@[expose] noncomputable def traceFault (p : Program) :
    List ConcChoice → ConcurrentState → Option FaultKind
  | [], _ => none
  | c :: rest, s => traceFaultStep (traceFault p rest) (tryConcStepV2 p s c)

/-- Replay the scheduler choices `tr` from `s` and return the state they
reach, or `none` if any choice is not enabled, faults, or finishes. -/
@[expose] noncomputable def traceEnd (p : Program) :
    List ConcChoice → ConcurrentState → Option ConcurrentState
  | [], s => some s
  | c :: rest, s =>
    match tryConcStepV2 p s c with
    | some (.step s') => traceEnd p rest s'
    | some (.fault _) => none
    | some (.done _) => none
    | none => none

/-- A trace that `traceFault` replays to `some k` is a real execution: its
prefix is a `ConcReachesV2` path and its last choice is a `ConcStepV2` step
to `.fault k`. -/
theorem traceFault_sound (p : Program) (k : FaultKind) :
    ∀ (tr : List ConcChoice) (s : ConcurrentState),
      traceFault p tr s = some k →
      ∃ s', ConcReachesV2 p s s' ∧ ConcStepV2 p s' (.fault k)
  | [], _, h => nomatch h
  | c :: rest, s, h => by
    have h' : traceFaultStep (traceFault p rest) (tryConcStepV2 p s c) =
        some k := h
    cases hTry : tryConcStepV2 p s c with
    | none => rw [hTry] at h'; nomatch h'
    | some r =>
      rw [hTry] at h'
      cases r with
      | step s' =>
        let ⟨s'', hReach, hFault⟩ := traceFault_sound p k rest s' h'
        exact ⟨s'', reaches_trans
          (.tail (.refl s) (concStepV2_of_try hTry)) hReach, hFault⟩
      | done o => nomatch h'
      | fault k' =>
        have hk : k' = k := Option.some.inj h'
        exact ⟨s, .refl s, hk ▸ concStepV2_of_try hTry⟩

/-- A trace that `traceEnd` replays to `some s'` is a `ConcReachesV2`
path. -/
theorem traceEnd_sound (p : Program) :
    ∀ (tr : List ConcChoice) (s s' : ConcurrentState),
      traceEnd p tr s = some s' → ConcReachesV2 p s s'
  | [], s, s', h => Option.some.inj h ▸ .refl s
  | c :: rest, s, s', h => by
    cases hTry : tryConcStepV2 p s c with
    | none => simp only [traceEnd, hTry] at h; nomatch h
    | some r =>
      cases r with
      | step s₁ =>
        simp only [traceEnd, hTry] at h
        exact reaches_trans
          (.tail (.refl s) (concStepV2_of_try hTry))
          (traceEnd_sound p rest s₁ s' h)
      | done o => simp only [traceEnd, hTry] at h; nomatch h
      | fault k' => simp only [traceEnd, hTry] at h; nomatch h

/-- Whether replaying `tr` from `s` takes every step without a fault and
ends in a state satisfying `f`. -/
@[expose] noncomputable def traceCheck (p : Program) (tr : List ConcChoice)
    (s : ConcurrentState) (f : ConcurrentState → Bool) : Bool :=
  match traceEnd p tr s with
  | some s' => f s'
  | none => false

/-- A schedule that passes `traceCheck` is a fault-free `ConcReachesV2` path
to a state satisfying `f`. -/
theorem traceCheck_sound {p : Program} {tr : List ConcChoice}
    {s : ConcurrentState} {f : ConcurrentState → Bool}
    (h : traceCheck p tr s f = true) :
    ∃ s', ConcReachesV2 p s s' ∧ f s' = true := by
  unfold traceCheck at h
  cases hEnd : traceEnd p tr s with
  | none => rw [hEnd] at h; nomatch h
  | some s' =>
    rw [hEnd] at h
    exact ⟨s', traceEnd_sound p tr s s' hEnd, h⟩

/-- State that replaying `tr` from `s` reaches, or `s` itself when the
replay does not take every step. -/
@[expose] noncomputable def traceEndOr (p : Program) (tr : List ConcChoice)
    (s : ConcurrentState) : ConcurrentState :=
  match traceEnd p tr s with
  | some s' => s'
  | none => s

theorem traceEndOr_reaches {p : Program} {tr : List ConcChoice}
    {s : ConcurrentState} (h : (traceEnd p tr s).isSome = true) :
    ConcReachesV2 p s (traceEndOr p tr s) := by
  unfold traceEndOr
  cases hEnd : traceEnd p tr s with
  | none => rw [hEnd] at h; nomatch h
  | some s' => exact traceEnd_sound p tr s s' hEnd

/-! ## 2. State Observations -/

/-- Whether every thread of `s` is `.finished`. -/
@[expose] noncomputable def allFinishedB (s : ConcurrentState) : Bool :=
  s.threads.all (fun th =>
    match th.status with
    | .finished _ => true
    | .active => false
    | .waiting _ => false)

/-- Whether thread `tid` of `s` exists and is `.waiting`. -/
@[expose] noncomputable def waitingB (s : ConcurrentState)
    (tid : ThreadId) : Bool :=
  match listGet? s.threads tid with
  | some th =>
    (match th.status with
     | .waiting _ => true
     | .active => false
     | .finished _ => false)
  | none => false

theorem isFutexWaiting_of_waitingB {s : ConcurrentState} {tid : ThreadId}
    (h : waitingB s tid = true) : IsFutexWaiting s tid := by
  unfold waitingB at h
  cases hget : listGet? s.threads tid with
  | none => rw [hget] at h; nomatch h
  | some th =>
    rw [hget] at h
    dsimp only at h
    cases hst : th.status with
    | active => rw [hst] at h; nomatch h
    | finished o => rw [hst] at h; nomatch h
    | waiting addr => exact ⟨th, addr, hget, hst⟩

/-- Whether thread `tid` of `s` is outside a wait episode (or absent). -/
@[expose] noncomputable def noEpisodeB (s : ConcurrentState)
    (tid : ThreadId) : Bool :=
  match listGet? s.threads tid with
  | some th =>
    (match th.waitEpisodeDepth with
     | none => true
     | some _ => false)
  | none => true

theorem not_inWaitEpisode_of_noEpisodeB {s : ConcurrentState}
    {tid : ThreadId} (h : noEpisodeB s tid = true) :
    ¬ InWaitEpisode s tid := by
  intro hin
  let ⟨th, d, hget, hd⟩ := hin
  unfold noEpisodeB at h
  rw [hget] at h
  dsimp only at h
  rw [hd] at h
  nomatch h

/-- Whether the top frame of thread `tid` of `s` is at statement `stmt` of
block `blk`. -/
@[expose] noncomputable def atB (s : ConcurrentState)
    (tid blk stmt : Nat) : Bool :=
  match listGet? s.threads tid with
  | some th =>
    (match th.frames with
     | f :: _ => Nat.beq f.blockIdx blk && Nat.beq f.stmtIdx stmt
     | [] => false)
  | none => false

/-- If no thread outside `tids` has an accepted choice at `s`, the only
state reachable from `s` by steps of threads outside `tids` is `s`. -/
theorem outside_frozen {p : Program} {tids : List ThreadId}
    {s s' : ConcurrentState}
    (h : ConcReachesCore (ConcStepOutside (tryConcStepV2 p) tids) s s') :
    (∀ c : ConcChoice, ¬ c.tid ∈ tids → tryConcStepV2 p s c = none) →
      s' = s := by
  induction h with
  | refl => intro _; rfl
  | tail _ hSt ih =>
    intro hstuck
    have h2 := ih hstuck
    subst h2
    let ⟨c, hc, _, he⟩ := hSt
    exact nomatch (eval_of_try_none (hstuck c hc)).symm.trans he

/-! ## 3. Shared Fixtures -/

/-- `u32`, the type of a futex word (`futexWordTyV2`). -/
@[expose] noncomputable def wordTy : MirTy := .int .i32 false
/-- `u64`, the type of the guarded payload. -/
@[expose] noncomputable def payloadTy : MirTy := .int .i64 false
/-- `&Atomic<u32>`. -/
@[expose] noncomputable def atomTy : MirTy := .ref .shared (.atomic wordTy)
/-- `&UnsafeCell<u64>`. -/
@[expose] noncomputable def cellTy : MirTy :=
  .ref .shared (.unsafeCell payloadTy)
/-- `*mut u64`. -/
@[expose] noncomputable def rawTy : MirTy := .rawPtr .mut payloadTy
/-- `Option<u64>`, the type of the `futex_wait` timeout. -/
@[expose] noncomputable def timeoutTy : MirTy := .option payloadTy

/-- `Result<u32, u32>` with a direct `u32` tag at offset `0` and the payload
at offset `4`. -/
@[expose] noncomputable def resultWordTy : MirTy :=
  .adtEnum
    { id := 7001, size := 8, alignLog2 := 2, discrWidth := .isize
      discrSigned := true, discriminants := [0, 1], tagOffset := 0
      tagWidth := .i32, tagSigned := false, tagValidStart := 0
      tagValidEnd := 1, encoding := .direct }
    [.struct_
       { id := 7002, size := 8, alignLog2 := 2, fieldOffsets := [4] }
       [wordTy],
     .struct_
       { id := 7003, size := 8, alignLog2 := 2, fieldOffsets := [4] }
       [wordTy]]

/-- `core::sync::atomic::Ordering` as a five-variant fieldless enum. -/
@[expose] noncomputable def ordTy : EnumTy :=
  { id := 900, discrWidth := .isize, discrSigned := true
    tagRepr := .scalar .i8 false, discriminants := [0, 1, 2, 3, 4] }

@[expose] noncomputable def ordOp (d : Nat) : Operand :=
  .constant ⟨.enum ordTy, .scalar (BitVec.ofNat 128 d)⟩

@[expose] noncomputable def ordRelaxed : Operand := ordOp 0
@[expose] noncomputable def ordRelease : Operand := ordOp 1
@[expose] noncomputable def ordAcquire : Operand := ordOp 2

/-- `const n_u32`. `0`, `1`, and `2` are `UNLOCKED`, `LOCKED`, and
`CONTENDED`. -/
@[expose] noncomputable def wordOp (n : Nat) : Operand :=
  .constant ⟨wordTy, .scalar (BitVec.ofNat 128 n)⟩

/-- `const n_u64`. -/
@[expose] noncomputable def payloadOp (n : Nat) : Operand :=
  .constant ⟨payloadTy, .scalar (BitVec.ofNat 128 n)⟩

@[expose] noncomputable def mkProg (bodies : List Body) : Program where
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := bodies

/-- Caller memory of a `GuardedFutexMutex`: allocation `1` is the `u64`
payload and allocation `2` is the futex word, both initially `0`. -/
@[expose] noncomputable def futexCm : CallerMemory :=
  ⟨[{ allocId := 1, alignLog2 := 3, mutability := .mut
      bytes := [.init 0 none, .init 0 none, .init 0 none, .init 0 none,
        .init 0 none, .init 0 none, .init 0 none, .init 0 none] },
    { allocId := 2, alignLog2 := 2, mutability := .mut
      bytes := [.init 0 none, .init 0 none, .init 0 none, .init 0 none] }]⟩

/-- Pointer to offset `0` of allocation `a`. -/
@[expose] noncomputable def ptrTo (a : Nat) : Val :=
  .ptr ⟨some a, 0, .isize⟩

/-- Address of the futex word. -/
@[expose] def futexAddr : AllocAddr := (2, 0)

/-- Locals shared by the three models:
`_1: &Atomic<u32>`, `_2: &UnsafeCell<u64>`, `_3: Option<u64>` (timeout),
`_4: Result<u32, u32>`, `_5: isize`, `_6: u32` (`state`), `_7: u32`,
`_8: bool`, `_9: *mut u64`, `_10: u32`, `_11: bool`. -/
@[expose] noncomputable def mutexLocals : List MirTy :=
  [.unit, atomTy, cellTy, timeoutTy, resultWordTy, .int .isize true,
    wordTy, wordTy, .bool, rawTy, wordTy, .bool]

/-- Model of `GuardedFutexMutex::lock_write_unlock` with `lock`,
`lock_contended`, `unlock`, and `wake` inlined. `acquire` and `check` are
the contended acquisition (`bb4`, `bb5`) and `waitOn` is the value that
`futex_wait` expects.

```text
fn lock_write_unlock(_1: &Atomic<u32>, _2: &UnsafeCell<u64>,
                     _3: Option<u64>) {
  bb0:  _4 = Atomic::compare_exchange(copy _1, const 0_u32, const 1_u32,
               Acquire, Relaxed) -> bb1
  bb1:  _5 = discriminant(_4);
        switchInt(copy _5) -> [0: bb7, otherwise: bb2]
  bb2:  _6 = Atomic::load(copy _1, Relaxed) -> bb3
  bb3:  switchInt(copy _6) -> [2: bb6, otherwise: bb4]
  bb4:  acquire
  bb5:  check                    // acquired: bb7, otherwise: bb6
  bb6:  _8 = futex_wait(copy _1, const waitOn_u32, copy _3) -> bb2
  bb7:  _9 = UnsafeCell::get(copy _2) -> bb8
  bb8:  (*_9) = const 7_u64;
        _10 = Atomic::swap(copy _1, const 0_u32, Release) -> bb9
  bb9:  switchInt(copy _10) -> [2: bb10, otherwise: bb11]
  bb10: _11 = futex_wake(copy _1) -> bb11
  bb11: return
}
``` -/
@[expose] noncomputable def mutexBody (acquire check : BasicBlock)
    (waitOn : Nat) : Body where
  argumentCount := 3
  locals := mutexLocals
  basicBlocks := [
    { statements := []
      terminator := .coreCall (.atomicCompareExchange wordTy)
        [.copy ⟨1, []⟩, wordOp 0, wordOp 1, ordAcquire, ordRelaxed]
        ⟨4, []⟩ (some 1) .continue_ },
    { statements := [.assign ⟨5, []⟩ (.discriminant ⟨4, []⟩)]
      terminator := .switchInt (.copy ⟨5, []⟩)
        ⟨[(BitVec.ofNat 128 0, 7)], 2⟩ },
    { statements := []
      terminator := .coreCall (.atomicLoad wordTy)
        [.copy ⟨1, []⟩, ordRelaxed] ⟨6, []⟩ (some 3) .continue_ },
    { statements := []
      terminator := .switchInt (.copy ⟨6, []⟩)
        ⟨[(BitVec.ofNat 128 2, 6)], 4⟩ },
    acquire,
    check,
    { statements := []
      terminator := .osSync .futexWait
        [.copy ⟨1, []⟩, wordOp waitOn, .copy ⟨3, []⟩] ⟨8, []⟩
        (some 2) .continue_ },
    { statements := []
      terminator := .coreCall (.unsafeCellGet payloadTy) [.copy ⟨2, []⟩]
        ⟨9, []⟩ (some 8) .continue_ },
    { statements := [.assign ⟨9, [.deref]⟩ (.use (payloadOp 7))]
      terminator := .coreCall (.atomicSwap wordTy)
        [.copy ⟨1, []⟩, wordOp 0, ordRelease] ⟨10, []⟩ (some 9)
        .continue_ },
    { statements := []
      terminator := .switchInt (.copy ⟨10, []⟩)
        ⟨[(BitVec.ofNat 128 2, 10)], 11⟩ },
    { statements := []
      terminator := .osSync .futexWake [.copy ⟨1, []⟩] ⟨11, []⟩
        (some 11) .continue_ },
    { statements := [], terminator := .return_ }]
  identity := "futex_mutex::lock_write_unlock"

/-- `bb4` of `futex_mutex.rs`:
`_7 = Atomic::swap(copy _1, const 2_u32, acq) -> bb5`. -/
@[expose] noncomputable def swapAcquire (acq : Operand) : BasicBlock :=
  { statements := []
    terminator := .coreCall (.atomicSwap wordTy)
      [.copy ⟨1, []⟩, wordOp 2, acq] ⟨7, []⟩ (some 5) .continue_ }

/-- `bb5` of `futex_mutex.rs`:
`switchInt(copy _7) -> [0: bb7, otherwise: bb6]`. -/
@[expose] noncomputable def swapCheck : BasicBlock :=
  { statements := []
    terminator := .switchInt (.copy ⟨7, []⟩)
      ⟨[(BitVec.ofNat 128 0, 7)], 6⟩ }

/-- `bb4` of `futex_mutant_lost_wake.rs`: the fast-path
`compare_exchange` of `bb0` again, with result `_4` and target `bb5`. -/
@[expose] noncomputable def casAcquire : BasicBlock :=
  { statements := []
    terminator := .coreCall (.atomicCompareExchange wordTy)
      [.copy ⟨1, []⟩, wordOp 0, wordOp 1, ordAcquire, ordRelaxed]
      ⟨4, []⟩ (some 5) .continue_ }

/-- `bb5` of `futex_mutant_lost_wake.rs`: `_5 = discriminant(_4)`, then
`switchInt(copy _5) -> [0: bb7, otherwise: bb6]`. -/
@[expose] noncomputable def casCheck : BasicBlock :=
  { statements := [.assign ⟨5, []⟩ (.discriminant ⟨4, []⟩)]
    terminator := .switchInt (.copy ⟨5, []⟩)
      ⟨[(BitVec.ofNat 128 0, 7)], 6⟩ }

/-- `futex_mutex.rs`: contended `swap(CONTENDED, Acquire)`, wait on
`CONTENDED`. -/
@[expose] noncomputable def futexProg : Program :=
  mkProg [mutexBody (swapAcquire ordAcquire) swapCheck 2]

/-- `futex_mutant_relaxed.rs`: contended `swap(CONTENDED, Relaxed)`. -/
@[expose] noncomputable def relaxedProg : Program :=
  mkProg [mutexBody (swapAcquire ordRelaxed) swapCheck 2]

/-- `futex_mutant_lost_wake.rs`: contended
`compare_exchange(UNLOCKED, LOCKED, Acquire, Relaxed)`, wait on `LOCKED`. -/
@[expose] noncomputable def lostWakeProg : Program :=
  mkProg [mutexBody casAcquire casCheck 1]

/-- Entry frame of `mutexBody` on `(&futex, &payload, None)`. -/
@[expose] noncomputable def entryFrame : FrameState :=
  { defId := 0, blockIdx := 0, stmtIdx := 0
    locals := initLocalsLoop (mutexBody casAcquire casCheck 1)
      [ptrTo 2, ptrTo 1, .optionVal none] 0 mutexLocals }

/-- A state with no memory and no threads (the `initState` fallback). -/
@[expose] noncomputable def emptyConcState : ConcurrentState :=
  { mem := entryMemoryWithCaller ⟨[]⟩, callerMem := ⟨[]⟩
    concExtras := [], threads := [], sGlobalSc := [], futexTable := [] }

/-- Initial state over `futexCm` with one `entryFrame` per thread. -/
@[expose] noncomputable def initState (threads : List (List FrameState)) :
    ConcurrentState :=
  match initConcStateCore futexCm threads with
  | .ok s => s
  | .error _ => emptyConcState

/-- Two threads sharing one mutex. -/
@[expose] noncomputable def s2 : ConcurrentState :=
  initState [[entryFrame], [entryFrame]]

/-- Three threads sharing one mutex. -/
@[expose] noncomputable def s3 : ConcurrentState :=
  initState [[entryFrame], [entryFrame], [entryFrame]]

theorem s2_init :
    initConcStateCore futexCm [[entryFrame], [entryFrame]] = .ok s2 := rfl

theorem s3_init :
    initConcStateCore futexCm [[entryFrame], [entryFrame], [entryFrame]] =
      .ok s3 := rfl

/-- Timestamp of the seeded initial message of the futex word, followed by
five later timestamps. -/
@[expose] def tsA : DenseTime := .pos .mid
@[expose] def tsB : DenseTime := .pos (.right .mid)
@[expose] def tsC : DenseTime := .pos (.right (.right .mid))
@[expose] def tsD : DenseTime := .pos (.right (.right (.right .mid)))
@[expose] def tsE : DenseTime :=
  .pos (.right (.right (.right (.right .mid))))
@[expose] def tsF : DenseTime :=
  .pos (.right (.right (.right (.right (.right .mid)))))

/-- `.stepNormal` choice of thread `tid`. -/
@[expose] def stp (tid : Nat) : ConcChoice := ⟨tid, .stepNormal⟩

/-- Atomic choice of thread `tid`: read message `m` of the futex word and,
for a write, append the interval `(_, t]`; no spurious failure. -/
@[expose] def sel (tid m : Nat) (t : DenseTime) : ConcChoice :=
  ⟨tid, .atomicSelect m .bot t false⟩

/-! ## 4. Negative Control: `swap(CONTENDED, Relaxed)` Data Race -/

/-- Thread `0` locks on the fast path, writes, and unlocks. Thread `1`'s
fast path and `spin` read the stale `LOCKED` message, and its contended
`swap` reads thread `0`'s unlock message and takes the lock. Thread `1`
then takes the payload pointer. -/
@[expose] def racePrefix : List ConcChoice :=
  [sel 0 0 tsB, stp 0, stp 0, stp 0, stp 0, sel 0 1 tsC,
    sel 1 1 tsB, stp 1, stp 1, sel 1 1 tsA, stp 1, sel 1 2 tsD,
    stp 1, stp 1]

/-- `racePrefix` followed by thread `1`'s payload write. -/
@[expose] def raceTrace : List ConcChoice := racePrefix ++ [stp 1]

/-- `racePrefix` takes every step without a fault and leaves thread `1` at
its payload write (`bb8`, statement `0`), so the fault of `raceTrace` is
that write. -/
theorem relaxed_prefix_trace :
    traceCheck relaxedProg racePrefix s2 (fun s => atB s 1 8 0) = true :=
  rfl

theorem relaxed_fault_trace :
    traceFault relaxedProg raceTrace s2 = some .undefined := rfl

/-- Negative control 1: the `Acquire -> Relaxed` mutant reaches a faulting
step. Thread `1`'s `Relaxed` swap does not acquire the clock that thread
`0`'s `Release` unlock published, so its payload write races with thread
`0`'s. The machine reports the race as `FaultKind.undefined`. -/
theorem futex_mutant_relaxed_reaches_dataRace :
    ∃ s, ConcReachesV2 relaxedProg s2 s ∧
      ConcStepV2 relaxedProg s (.fault .undefined) :=
  traceFault_sound _ .undefined raceTrace _ relaxed_fault_trace

/-- `raceTrace` followed by thread `1`'s unlock and return and thread `0`'s
return. -/
@[expose] def raceFullTrace : List ConcChoice :=
  raceTrace ++ [sel 1 3 tsE, stp 1, stp 1, stp 1, stp 0, stp 0]

theorem futex_same_schedule_trace :
    traceCheck futexProg raceFullTrace s2 allFinishedB = true := rfl

/-- Paired control: with the `Acquire` swap the same schedule takes every
step without a fault and finishes both threads. One schedule only. -/
theorem futex_mutex_same_schedule_ok :
    ∃ s, ConcReachesV2 futexProg s2 s ∧ allFinishedB s = true :=
  traceCheck_sound futex_same_schedule_trace

/-! ## 5. Negative Control: Lost Wake -/

/-- Thread `tid` fails the fast path, `spin` reads `LOCKED`, the contended
`compare_exchange` fails, and `futex_wait(LOCKED)` blocks. The word stays
`LOCKED`: nothing records that a thread waits. -/
@[expose] def lostWait (tid : Nat) : List ConcChoice :=
  [sel tid 1 tsB, stp tid, stp tid, sel tid 1 tsA, stp tid,
    sel tid 1 tsB, stp tid, stp tid, sel tid 1 tsA]

/-- Thread `0` locks; threads `1` and `2` block; thread `0` writes,
unlocks by swapping `LOCKED` out (so it skips `futex_wake`), and returns. -/
@[expose] def lostTrace : List ConcChoice :=
  [sel 0 0 tsB, stp 0, stp 0] ++ lostWait 1 ++ lostWait 2 ++
    [stp 0, stp 0, sel 0 1 tsC, stp 0, stp 0]

/-- State at the end of `lostTrace`. -/
@[expose] noncomputable def lostDead : ConcurrentState :=
  traceEndOr lostWakeProg lostTrace s3

theorem lostTrace_replays :
    (traceEnd lostWakeProg lostTrace s3).isSome = true := rfl

theorem lostDead_reachable : ConcReachesV2 lostWakeProg s3 lostDead :=
  traceEndOr_reaches lostTrace_replays

/-- In `lostDead` no thread outside `[1, 2]` has an accepted choice: thread
`0` is `.finished` and there is no thread `3` or above. -/
theorem lostDead_outside_stuck :
    ∀ c : ConcChoice, ¬ c.tid ∈ [1, 2] →
      tryConcStepV2 lostWakeProg lostDead c = none
  | ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, h => False.elim (h (List.Mem.head _))
  | ⟨2, _⟩, h => False.elim (h (List.Mem.tail _ (List.Mem.head _)))
  | ⟨_ + 3, _⟩, _ => rfl

theorem lostDead_waiting1 : waitingB lostDead 1 = true := rfl
theorem lostDead_waiting2 : waitingB lostDead 2 = true := rfl

/-- Threads `1` and `2` are a progress-deadlocked subsystem of `lostDead`:
only a spurious wakeup can resume either of them. -/
theorem lostDead_progress_deadlock :
    IsDeadlockedSubsystemProgress (tryConcStepV2 lostWakeProg) lostDead
      [1, 2] :=
  ⟨(fun h => nomatch h), fun s' hreach tid htid => by
    have hs : s' = lostDead := outside_frozen hreach lostDead_outside_stuck
    subst hs
    cases htid with
    | head => exact isFutexWaiting_of_waitingB lostDead_waiting1
    | tail _ h2 =>
      cases h2 with
      | head => exact isFutexWaiting_of_waitingB lostDead_waiting2
      | tail _ h3 => nomatch h3⟩

/-- Negative control 2: the lost-wake mutant reaches a state with a
progress-deadlocked subsystem. -/
theorem futex_mutant_lost_wake_reaches_deadlock :
    ∃ s, ConcReachesV2 lostWakeProg s3 s ∧
      IsDeadlockedSubsystemProgress (tryConcStepV2 lostWakeProg) s [1, 2] :=
  ⟨lostDead, lostDead_reachable, lostDead_progress_deadlock⟩

/-- The lost-wake mutant is not `DeadlockFreeV2`. -/
theorem futex_mutant_lost_wake_not_deadlockFree :
    ¬ DeadlockFreeV2 lostWakeProg s3 :=
  fun h => h lostDead [1, 2] lostDead_reachable
    (Or.inl lostDead_progress_deadlock)

/-- Waiter `tid` of `lostDead` wakes spuriously, `spin` reads thread `0`'s
`UNLOCKED` message, the contended `compare_exchange` takes the lock, and
the thread writes, unlocks, and returns. -/
@[expose] def lostRetry (tid : Nat) : List ConcChoice :=
  [stp tid, sel tid 2 tsA, stp tid, sel tid 2 tsD, stp tid, stp tid,
    stp tid, stp tid, sel tid 3 tsE, stp tid, stp tid]

theorem lostRetry1_trace :
    traceCheck lostWakeProg (lostRetry 1) lostDead
      (fun s => noEpisodeB s 1) = true := rfl

theorem lostRetry2_trace :
    traceCheck lostWakeProg (lostRetry 2) lostDead
      (fun s => noEpisodeB s 2) = true := rfl

/-- From `lostDead`, every thread id has a reachable state in which that
thread is outside a wait episode. -/
theorem lostDead_episode_ends :
    ∀ tid : ThreadId, ∃ s', ConcReachesV2 lostWakeProg lostDead s' ∧
      noEpisodeB s' tid = true
  | 0 => ⟨lostDead, ConcReachesCore.refl _, rfl⟩
  | 1 => traceCheck_sound lostRetry1_trace
  | 2 => traceCheck_sound lostRetry2_trace
  | _ + 3 => ⟨lostDead, ConcReachesCore.refl _, rfl⟩

/-- The lost wake is a progress deadlock only: no thread set is a
wait-episode-deadlocked subsystem of `lostDead`, because a spuriously woken
waiter completes its logical wait. -/
theorem futex_mutant_lost_wake_not_waitEpisode_deadlock
    (tids : List ThreadId) :
    ¬ IsDeadlockedSubsystemWaitEpisode (tryConcStepV2 lostWakeProg)
      lostDead tids := by
  intro h
  cases tids with
  | nil => exact h.1 rfl
  | cons tid rest =>
    let ⟨s', hreach, hno⟩ := lostDead_episode_ends tid
    exact not_inWaitEpisode_of_noEpisodeB hno
      (h.2 s' hreach tid (List.Mem.head _))

/-! ## 6. Positive Witnesses on `futex_mutex.rs` -/

/-- Thread `0` locks on the fast path and takes the payload pointer. -/
@[expose] def lockHold : List ConcChoice :=
  [sel 0 0 tsB, stp 0, stp 0, stp 0]

/-- Thread `1` fails the fast path, `spin` reads `LOCKED`, the contended
`swap` stores `CONTENDED` and returns `LOCKED`, and `futex_wait(CONTENDED)`
blocks. -/
@[expose] def contendWait : List ConcChoice :=
  [sel 1 1 tsB, stp 1, stp 1, sel 1 1 tsA, stp 1, sel 1 1 tsC, stp 1,
    sel 1 2 tsA]

/-- Thread `0` writes the payload, unlocks by swapping `CONTENDED` out, and
calls `futex_wake`, which resumes thread `1`. -/
@[expose] def unlockWake : List ConcChoice :=
  [stp 0, sel 0 2 tsD, stp 0, stp 0]

/-- Thread `1` resumes: `spin` reads `UNLOCKED`, the contended `swap` takes
the lock, and the thread writes, unlocks, calls `futex_wake` with no
waiter, and returns. -/
@[expose] def resumeFinish : List ConcChoice :=
  [sel 1 3 tsA, stp 1, sel 1 3 tsE, stp 1, stp 1, stp 1, sel 1 4 tsF,
    stp 1, stp 1, stp 1]

/-- Contended handoff: thread `1` blocks while thread `0` holds the lock,
thread `0` unlocks, wakes it, and returns, and thread `1` finishes. -/
@[expose] def handoffTrace : List ConcChoice :=
  lockHold ++ contendWait ++ unlockWake ++ [stp 0] ++ resumeFinish

theorem handoff_trace :
    traceCheck futexProg handoffTrace s2 allFinishedB = true := rfl

/-- After `lockHold ++ contendWait`, thread `1` is `.waiting`. -/
theorem contended_blocks_trace :
    traceCheck futexProg (lockHold ++ contendWait) s2
      (fun s => waitingB s 1) = true := rfl

/-- Positive witness (a): the contended `futex_wait` / `futex_wake` handoff
schedule takes every step without a fault, both threads write the payload,
and both return. One schedule only. -/
theorem futex_mutex_contended_handoff_ok :
    ∃ s, ConcReachesV2 futexProg s2 s ∧ allFinishedB s = true :=
  traceCheck_sound handoff_trace

/-- Whether thread `1` is `.active` with views that include the views
published in the futex slot, and the slot's clock has a non-zero entry for
thread `0`. -/
@[expose] noncomputable def handoffB (s : ConcurrentState) : Bool :=
  match listGet? s.threads 1 with
  | some th =>
    (match th.status with
     | .active => true
     | .waiting _ => false
     | .finished _ => false) &&
      Nat.blt 0 (hbGet (getFutexSlot s.futexTable futexAddr).hbClock 0) &&
      hbLe (getFutexSlot s.futexTable futexAddr).hbClock
        th.hbClocks.hbCur &&
      moViewLe (getFutexSlot s.futexTable futexAddr).moView th.moCur
  | none => false

theorem handoff_views_trace :
    traceCheck futexProg (lockHold ++ contendWait ++ unlockWake) s2
      handoffB = true := rfl

/-- Right after thread `0`'s `futex_wake`, thread `1` is `.active` and its
`(moCur, hbCur)` include the `(moCur, hbCur)` that thread `0` published in
the futex slot. -/
theorem futex_mutex_wake_hands_off_views :
    ∃ s, ConcReachesV2 futexProg s2 s ∧ handoffB s = true :=
  traceCheck_sound handoff_views_trace

/-- Thread `1` wakes spuriously while thread `0` still holds the lock:
`spin` reads `CONTENDED` and `futex_wait(CONTENDED)` blocks again. -/
@[expose] def spuriousRetry : List ConcChoice :=
  [stp 1, sel 1 2 tsA, stp 1, sel 1 2 tsA]

/-- `handoffTrace` with a spurious wakeup of thread `1` before thread `0`
unlocks. -/
@[expose] def spuriousTrace : List ConcChoice :=
  lockHold ++ contendWait ++ spuriousRetry ++ unlockWake ++ [stp 0] ++
    resumeFinish

theorem spurious_trace :
    traceCheck futexProg spuriousTrace s2 allFinishedB = true := rfl

/-- After the spurious wakeup and retry, thread `1` is `.waiting` again. -/
theorem spurious_blocks_again_trace :
    traceCheck futexProg (lockHold ++ contendWait ++ spuriousRetry) s2
      (fun s => waitingB s 1) = true := rfl

/-- Positive witness (b): a demonic spurious wakeup (`.stepNormal` of a
`.waiting` thread) makes thread `1` retry and block again, and the
schedule still takes every step without a fault and finishes both
threads. One schedule only. -/
theorem futex_mutex_spurious_wakeup_retry_ok :
    ∃ s, ConcReachesV2 futexProg s2 s ∧ allFinishedB s = true :=
  traceCheck_sound spurious_trace

/-- Whether thread `1` is `.active` and its `hbCur` has entry `0` for
thread `0`. -/
@[expose] noncomputable def noSyncB (s : ConcurrentState) : Bool :=
  match listGet? s.threads 1 with
  | some th =>
    (match th.status with
     | .active => true
     | .waiting _ => false
     | .finished _ => false) &&
      Nat.beq (hbGet th.hbClocks.hbCur 0) 0
  | none => false

theorem spurious_no_sync_trace :
    traceCheck futexProg (lockHold ++ contendWait ++ [stp 0, stp 1]) s2
      noSyncB = true := rfl

/-- A spurious wakeup after thread `0`'s payload write resumes thread `1`
with no happens-before edge from thread `0`: its `hbCur` entry for thread
`0` is still `0`. -/
theorem futex_mutex_spurious_wakeup_no_sync :
    ∃ s, ConcReachesV2 futexProg s2 s ∧ noSyncB s = true :=
  traceCheck_sound spurious_no_sync_trace

end Anneal.WeakMem.FutexMutexProofs

end
