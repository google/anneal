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
public import Anneal.WeakMem.FutexMutexProofs

public section

namespace Anneal.WeakMem.FutexMutexFullProof

open Trusted.MirAst Trusted.MirSemantics Trusted.Concurrency
open Anneal.WeakMem.FutexMutexProofs

/-!
# Futex Step Lemmas and a Slot-View Check (`Anneal.WeakMem.FutexMutexFullProof`)

Step 2 for `futex_mutex.rs` is to prove, for the two-thread model `futexProg`
of `Anneal.WeakMem.FutexMutexProofs`, fault freedom and progress-deadlock
freedom over every interleaving, timestamp choice, and spurious wakeup.
**This module does not prove either.** It holds the component-wise step lemmas
and slot-view schedule checks that Step 2b-2 builds its invariant proof on.

## What this module proves

1. **Step lemmas for the `.osSync` transitions (Section 1).** Each lemma
   rewrites one layer of `tryConcStepV2` under hypotheses that are lookups on
   the current thread, frame, memory, and futex table, so a caller can
   discharge them on closed terms and never reduces a whole open
   `ConcurrentState`.
   - `try_osSync_at`: an `.active` thread at an `.osSync` terminator steps by
     `evalOsSyncConcV2`.
   - `osSync_wait_mismatch_at`: the load of `futex_wait` reads a value other
     than the expected one, and the call returns `false`.
   - `osSync_wait_block_at`: the load reads the expected value, and the
     thread blocks (`blockFutexWaitV2`).
   - `try_spurious_at` and `spurious_wake_at`: `.stepNormal` of a `.waiting`
     thread is its spurious wakeup, which leaves the waiter queue and
     returns `false`.
   - `osSync_wake_at`, `futexWake_no_waiter_at`, and `futexWake_head_at`:
     `futex_wake` publishes the waker's views in the slot and either returns
     `false` or resumes the head waiter with those views.
2. **Slot-view schedule checks (Section 2).**
   - `futex_mutex_stale_wait_disabled`: a single schedule where thread `0`
     locks, thread `1` stores `CONTENDED` and stops before `futex_wait`, and
     thread `0` unlocks, calls `futex_wake` with no waiter, and returns. In
     `staleReady`, the choice making thread `1`'s `futex_wait` read its own
     `CONTENDED` message is disabled.
   - `futex_mutex_fresh_wait_ok`: the same schedule with `futex_wait` reading
     the `UNLOCKED` message finishes both threads. One schedule only.
   - `futex_mutex_stale_wait_before_wake_ok`: paired control where the stale
     read precedes `futex_wake`, blocks (`stale_wait_before_wake_blocks`),
     and is then resumed by thread `0`'s wake. One schedule only.
3. **Component-wise step, outcome, and state-update lemmas for non-`.osSync`
   transitions of `futexProg` (Section 3).**
   - `tryConcStepV2` dispatch and action-rejection lemmas:
     `try_none_tid`, `try_finished_none`, `try_waiting_atomicSelect_none`,
     `try_stmt_at`, `try_stmt_atomicSelect_none`, `try_switchInt_at`,
     `try_switchInt_atomicSelect_none`, `try_call_at`,
     `try_call_atomicSelect_none`, `try_return_at`,
     `try_return_atomicSelect_none`, `try_atomic_at`,
     `osSync_wait_stepNormal_none`, and `osSync_wake_atomicSelect_none`.
   - Non-atomic step reductions (`evalNonAtomicConcStepV2`):
     `evalNonAtomic_stmt_at`, `assign_discriminant_imm_at` (`bb1`),
     `assign_deref_const_at` (`bb8` payload write),
     `evalNonAtomic_switchInt_at` (`bb1`/`bb3`/`bb5`/`bb9`),
     `evalNonAtomic_unsafeCellGet_at` (`bb7`),
     `evalNonAtomic_return_unit_at` (`bb11`), plus immediate-slot access
     helpers (`operandReadAccesses_copy_imm`, `deallocateFrameAccesses_imm`).
   - `scGate` elimination for non-`SeqCst` unfenced executions
     (`scGate_same_unfenced`, `applyAtomicLoadGated_nonSc_eq`,
     `applyAtomicRmwGated_nonSc_eq`, `applyAtomicCasGated_nonSc_eq`) and
     `evalAtomicConcCallV2` outcome and rejection lemmas for the three atomic
     operations of `futexProg`: `atomic_cas_ok_at`, `atomic_cas_fail_at`,
     `atomic_cas_none_at`, `atomic_cas_stepNormal_none` (`bb0`),
     `atomic_load_at`, `atomic_load_none_at`, `atomic_load_stepNormal_none`
     (`bb2`), `atomic_swap_at`, `atomic_swap_none_at`, and
     `atomic_swap_stepNormal_none` (`bb4`/`bb8`).
   - Post-step, thread-list, futex-table, and clock-update helpers:
     `writeCallResultV2_local_imm_at`, `finishAtomicConcStepV2_at`,
     `finishAtomicConcStepV2_empty_accs_at`, `blockFutexWaitV2_at`,
     `blockFutexWaitV2_empty_accs_at`, `resumeFutexWaitV2_at`,
     `listGet?`/`listSet` general and 2-thread preservation lemmas,
     `getFutexSlot`/`setFutexSlot` and `getExtra`/`setExtra`/
     `syncExtrasWithMem` lemmas, `HbClock` monotonicity lemmas, and
     `applyNaWriteRange_ok_of_no_race` for the `bb8` payload store.

## What this module does not prove

- **No reachable-state invariant yet (Step 2b-2).** There is no `FutexInv`,
  and neither `futex_mutex_all_interleavings_no_fault` nor
  `futex_mutex_all_interleavings_deadlock_free` exists yet; both are left to
  Step 2b-2 on top of Sections 1 and 3. Section 2 rules out one stale choice
  in one state and does not establish `DeadlockFreeProgress` or fault freedom
  over all interleavings.
- The model simplifications of `Anneal.WeakMem.FutexMutexProofs` apply
  unchanged: one inlined body, spin budget `0`, no retry
  `compare_exchange` before the loop, two reference arguments instead of
  `&self`, and the `futex_wait` timeout passed as an argument local.
-/

/-! ## 1. Step Lemmas for `.osSync` -/

private theorem ite_bool_true {α : Type} {c : Bool} (h : c = true)
    (a b : α) : (if c = true then a else b) = a := by
  cases c with
  | true => rfl
  | false => nomatch h

private theorem ite_bool_false {α : Type} {c : Bool} (h : c = false)
    (a b : α) : (if c = true then a else b) = b := by
  cases c with
  | false => rfl
  | true => nomatch h

/-- An `.active` thread whose top frame is at an `.osSync` terminator steps
by `evalOsSyncConcV2`, whatever the action. -/
theorem try_osSync_at {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {act} {th : ConcThreadState} {frame : FrameState}
    {rest : List FrameState} {body : Body} {bb : BasicBlock} {eff}
    {args : List Operand} {dst : Place} {target} {uw}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active)
    (hfr : th.frames = frame :: rest)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .osSync eff args dst target uw) :
    tryConcStepV2 p s ⟨tid, act⟩ =
      evalOsSyncConcV2 p tid body frame s th act eff args dst target := by
  unfold tryConcStepV2
  simp only [hth, hst, hfr, hbody, hbb, hterm]
  rw [ite_bool_true hidx]

/-- `.stepNormal` of a `.waiting` thread is its spurious wakeup. -/
theorem try_spurious_at {p : Program} {s : ConcurrentState}
    {tid : ThreadId} {th : ConcThreadState} {addr : AllocAddr}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .waiting addr) :
    tryConcStepV2 p s ⟨tid, .stepNormal⟩ =
      some (futexSpuriousWakeV2 p tid s th addr) := by
  unfold tryConcStepV2
  simp only [hth, hst]

/-- Spurious wakeup: when the blocked `futex_wait` resumes with `false`,
the thread leaves the waiter queue of `addr`. The slot's views are neither
read nor written. -/
theorem spurious_wake_at {p : Program} {tid : ThreadId}
    {s : ConcurrentState} {th : ConcThreadState} {addr : AllocAddr}
    {th'} {mem'} {extras'}
    (hres : resumeFutexWaitV2 p th false s.mem s.concExtras =
      .ok (th', mem', extras')) :
    futexSpuriousWakeV2 p tid s th addr =
      .step { s with
        mem := mem'
        concExtras := syncExtrasWithMem mem' extras'
        threads := listSet s.threads tid th'
        futexTable := setFutexSlot s.futexTable addr
          { getFutexSlot s.futexTable addr with
            waiters := (getFutexSlot s.futexTable addr).waiters.filter
              (fun w => !Nat.beq w tid) } } := by
  unfold futexSpuriousWakeV2
  simp only [hres]

/-- `futex_wait` mismatch: the `Relaxed` load, taken from the thread's view
raised to the slot's view of the word, reads a value other than the
expected one. The call returns `false` and the thread stays `.active`. -/
theorem osSync_wait_mismatch_at {p : Program} {tid : ThreadId}
    {body : Body} {frame : FrameState} {s : ConcurrentState}
    {th : ConcThreadState} {args : List Operand} {dst : Place} {target}
    {msgIdx} {lo} {t} {f} {inner} {expTy} {dstTy} {ptr} {expVal} {curVal}
    {x} {locals1} {mem1} {aid} {lay} {bs} {ex2} {th'} {sc'}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic inner), .ptr ptr), (expTy, expVal), x],
        locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!MirTy.beq inner futexWordTyV2 || !MirTy.beq expTy inner ||
      !MirTy.beq dstTy .bool) = false)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (hload : applyAtomicLoadGated tid .relaxed aid ptr.offsetBytes.toNat
      lay.size msgIdx { s with mem := mem1 }
      { th with
        moCur := moViewSet th.moCur (aid, ptr.offsetBytes.toNat)
          (DenseTime.max
            (moViewGet th.moCur (aid, ptr.offsetBytes.toNat))
            (moViewGet
              (getFutexSlot s.futexTable
                (aid, ptr.offsetBytes.toNat)).moView
              (aid, ptr.offsetBytes.toNat))) } =
      some (.ok (bs, ex2, th', sc')))
    (hdec : decodeValV2 profileV2TargetEndian inner bs = .ok (some curVal))
    (heq : atomicValsEqual curVal expVal = some false) :
    evalOsSyncConcV2 p tid body frame s th (.atomicSelect msgIdx lo t f)
        .futexWait args dst target =
      some (finishAtomicConcStepV2 tid body frame s th locals1
        (operandsReadAccesses body.locals frame.locals s.mem args) dst
        target (.bool false) mem1 ex2 th' sc') := by
  unfold evalOsSyncConcV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [href, haid, hlay, hload, hdec, heq]

/-- `futex_wait` block: the `Relaxed` load, taken from the thread's view
raised to the slot's view of the word, reads the expected value. The thread
joins the waiter queue and becomes `.waiting` (`blockFutexWaitV2`). -/
theorem osSync_wait_block_at {p : Program} {tid : ThreadId}
    {body : Body} {frame : FrameState} {s : ConcurrentState}
    {th : ConcThreadState} {args : List Operand} {dst : Place} {target}
    {msgIdx} {lo} {t} {f} {inner} {expTy} {dstTy} {ptr} {expVal} {curVal}
    {x} {locals1} {mem1} {aid} {lay} {bs} {ex2} {th'} {sc'}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic inner), .ptr ptr), (expTy, expVal), x],
        locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!MirTy.beq inner futexWordTyV2 || !MirTy.beq expTy inner ||
      !MirTy.beq dstTy .bool) = false)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (hload : applyAtomicLoadGated tid .relaxed aid ptr.offsetBytes.toNat
      lay.size msgIdx { s with mem := mem1 }
      { th with
        moCur := moViewSet th.moCur (aid, ptr.offsetBytes.toNat)
          (DenseTime.max
            (moViewGet th.moCur (aid, ptr.offsetBytes.toNat))
            (moViewGet
              (getFutexSlot s.futexTable
                (aid, ptr.offsetBytes.toNat)).moView
              (aid, ptr.offsetBytes.toNat))) } =
      some (.ok (bs, ex2, th', sc')))
    (hdec : decodeValV2 profileV2TargetEndian inner bs = .ok (some curVal))
    (heq : atomicValsEqual curVal expVal = some true) :
    evalOsSyncConcV2 p tid body frame s th (.atomicSelect msgIdx lo t f)
        .futexWait args dst target =
      some (blockFutexWaitV2 tid frame s th locals1
        (operandsReadAccesses body.locals frame.locals s.mem args)
        (aid, ptr.offsetBytes.toNat) mem1 ex2 th' sc') := by
  unfold evalOsSyncConcV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [href, haid, hlay, hload, hdec, heq]

/-- `futex_wake` on a live futex word steps by `evalFutexWakeV2`. -/
theorem osSync_wake_at {p : Program} {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {args : List Operand} {dst : Place} {target} {inner} {dstTy} {ptr}
    {locals1} {mem1} {aid} {lay} {r}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic inner), .ptr ptr)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!MirTy.beq inner futexWordTyV2 || !MirTy.beq dstTy .bool) =
      false)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (hlive : lookupLiveAllocRange mem1 aid ptr.offsetBytes.toNat lay.size =
      some r) :
    evalOsSyncConcV2 p tid body frame s th .stepNormal .futexWake args dst
        target =
      some (evalFutexWakeV2 p tid body frame s th locals1
        (operandsReadAccesses body.locals frame.locals s.mem args) dst
        target mem1 (aid, ptr.offsetBytes.toNat)) := by
  unfold evalOsSyncConcV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [href, haid, hlay, hlive]

/-- `futex_wake` with no waiter: the slot takes the waker's
`(moCur, hbCur)` and the call returns `false`. -/
theorem futexWake_no_waiter_at {p : Program} {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {locals1} {accs} {dst : Place} {target} {mem1} {addr : AllocAddr}
    (hw : (getFutexSlot s.futexTable addr).waiters = []) :
    evalFutexWakeV2 p tid body frame s th locals1 accs dst target mem1
        addr =
      finishAtomicConcStepV2 tid body frame
        { s with
          futexTable := setFutexSlot s.futexTable addr
            { moView :=
                moViewJoin (getFutexSlot s.futexTable addr).moView th.moCur
              hbClock := th.hbClocks.hbCur
              waiters := [] } }
        th locals1 accs dst target (.bool false) mem1 s.concExtras th
        s.sGlobalSc := by
  unfold evalFutexWakeV2
  simp only [hw]

/-- `futex_wake` with head waiter `w`: the slot takes the waker's
`(moCur, hbCur)`, `w` joins the slot's views, resumes with `true`, and
leaves the queue, and the call returns `true`. -/
theorem futexWake_head_at {p : Program} {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {locals1} {accs} {dst : Place} {target} {mem1} {addr : AllocAddr}
    {w : ThreadId} {rest : List ThreadId} {wth} {wth'} {mem2} {ex2}
    (hw : (getFutexSlot s.futexTable addr).waiters = w :: rest)
    (hne : Nat.beq w tid = false)
    (hwth : listGet? s.threads w = some wth)
    (hres : resumeFutexWaitV2 p
      (futexAcquireSlot
        { moView :=
            moViewJoin (getFutexSlot s.futexTable addr).moView th.moCur
          hbClock := th.hbClocks.hbCur
          waiters := w :: rest } wth)
      true mem1 s.concExtras = .ok (wth', mem2, ex2)) :
    evalFutexWakeV2 p tid body frame s th locals1 accs dst target mem1
        addr =
      finishAtomicConcStepV2 tid body frame
        { s with
          threads := listSet s.threads w wth'
          futexTable := setFutexSlot s.futexTable addr
            { moView :=
                moViewJoin (getFutexSlot s.futexTable addr).moView th.moCur
              hbClock := th.hbClocks.hbCur
              waiters := rest } }
        th locals1 accs dst target (.bool true) mem2 ex2 th
        s.sGlobalSc := by
  unfold evalFutexWakeV2
  simp only [hw, hne, hwth, hres]

/-! ## 2. The Slot View Disables the Stale `futex_wait` Read -/

/-- Thread `1` fails the fast path, `spin` reads `LOCKED`, and the
contended `swap` stores `CONTENDED` (message `2`) and returns `LOCKED`.
Thread `1` is then at `futex_wait(CONTENDED)` (`bb6`) and has not called
it. -/
@[expose] def contendNoWait : List ConcChoice :=
  [sel 1 1 tsB, stp 1, stp 1, sel 1 1 tsA, stp 1, sel 1 1 tsC, stp 1]

/-- Thread `0` locks and thread `1` reaches `futex_wait`. Thread `0` then
writes the payload, unlocks by swapping `CONTENDED` out (message `3`),
calls `futex_wake` while no thread waits, and returns. -/
@[expose] def staleSetup : List ConcChoice :=
  lockHold ++ contendNoWait ++ unlockWake ++ [stp 0]

/-- After `staleSetup`, thread `1` is at the `futex_wait` terminator
(`bb6`, statement `0`). -/
theorem staleSetup_trace :
    traceCheck futexProg staleSetup s2 (fun s => atB s 1 6 0) = true :=
  rfl

/-- State at the end of `staleSetup`. -/
@[expose] noncomputable def staleReady : ConcurrentState :=
  traceEndOr futexProg staleSetup s2

theorem staleSetup_replays :
    (traceEnd futexProg staleSetup s2).isSome = true := rfl

theorem staleReady_reachable : ConcReachesV2 futexProg s2 staleReady :=
  traceEndOr_reaches staleSetup_replays

/-- In `staleReady`, thread `1`'s `futex_wait` cannot read message `2`, its
own `CONTENDED` store: the choice is not enabled. Thread `0`'s `futex_wake`
left the slot's view of the word at message `3` (`UNLOCKED`), and
`futex_wait` raises thread `1`'s view to it before the load. One state and
one choice only. -/
theorem futex_mutex_stale_wait_disabled :
    tryConcStepV2 futexProg staleReady (sel 1 2 tsA) = none := rfl

/-- `staleSetup` followed by a `futex_wait` whose load reads message `3`
(`UNLOCKED`) and returns `false`; thread `1` then finishes as in
`resumeFinish`. -/
@[expose] def freshTrace : List ConcChoice :=
  staleSetup ++ [sel 1 3 tsA] ++ resumeFinish

theorem fresh_trace :
    traceCheck futexProg freshTrace s2 allFinishedB = true := rfl

/-- With the `futex_wait` load reading message `3`, the schedule of
`staleSetup` takes every step without a fault and finishes both threads.
One schedule only. -/
theorem futex_mutex_fresh_wait_ok :
    ∃ s, ConcReachesV2 futexProg s2 s ∧ allFinishedB s = true :=
  traceCheck_sound fresh_trace

/-- `staleSetup` without thread `0`'s `futex_wake` and return: thread `0`
has unlocked (message `3`) and is at `futex_wake` (`bb10`). -/
@[expose] def unlockedNoWake : List ConcChoice :=
  lockHold ++ contendNoWait ++ [stp 0, sel 0 2 tsD, stp 0]

/-- Before thread `0`'s `futex_wake`, thread `1`'s `futex_wait` may read
message `2` although message `3` exists, and it blocks. -/
theorem stale_wait_before_wake_blocks :
    traceCheck futexProg (unlockedNoWake ++ [sel 1 2 tsA]) s2
      (fun s => waitingB s 1) = true := rfl

/-- `unlockedNoWake`, the stale `futex_wait` of thread `1`, thread `0`'s
`futex_wake` and return, and thread `1` finishing as in `resumeFinish`. -/
@[expose] def staleBeforeWakeTrace : List ConcChoice :=
  unlockedNoWake ++ [sel 1 2 tsA, stp 0, stp 0] ++ resumeFinish

theorem stale_before_wake_trace :
    traceCheck futexProg staleBeforeWakeTrace s2 allFinishedB = true :=
  rfl

/-- Paired control for `futex_mutex_stale_wait_disabled`: a stale
`futex_wait` read that precedes the `futex_wake` blocks, the wake resumes
the waiter, and both threads finish. One schedule only. -/
theorem futex_mutex_stale_wait_before_wake_ok :
    ∃ s, ConcReachesV2 futexProg s2 s ∧ allFinishedB s = true :=
  traceCheck_sound stale_before_wake_trace

/-! ## 3. Component-Wise Step and Classification Lemmas for `futexProg` -/

/-! ### 3.1 Non-`.osSync` `tryConcStepV2` Dispatch and Action-Rejection -/

/-- A nonexistent thread rejects every `ConcChoice`. -/
theorem try_none_tid {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {act : ConcThreadAction} (hth : listGet? s.threads tid = none) :
    tryConcStepV2 p s ⟨tid, act⟩ = none := by
  unfold tryConcStepV2
  simp only [hth]

/-- A `.finished` thread rejects every `ConcChoice`. -/
theorem try_finished_none {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {act : ConcThreadAction} {th : ConcThreadState} {out : TerminalOut}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .finished out) :
    tryConcStepV2 p s ⟨tid, act⟩ = none := by
  unfold tryConcStepV2
  simp only [hth, hst]

/-- A `.waiting` thread rejects every `.atomicSelect` action. -/
theorem try_waiting_atomicSelect_none {p : Program} {s : ConcurrentState}
    {tid : ThreadId} {th : ConcThreadState} {addr : AllocAddr}
    {msgIdx : Nat} {lo hi : DenseTime} {sp : Bool}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .waiting addr) :
    tryConcStepV2 p s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none := by
  unfold tryConcStepV2
  simp only [hth, hst]

/-- An `.active` thread at a statement (`stmtIdx ≠ statements.length`) steps
via `evalNonAtomicConcStepV2` on `.stepNormal`. -/
theorem try_stmt_at {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active)
    (hfr : th.frames = frame :: rest)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = false) :
    tryConcStepV2 p s ⟨tid, .stepNormal⟩ =
      some (evalNonAtomicConcStepV2 p tid s th) := by
  unfold tryConcStepV2
  simp only [hth, hst, hfr, hbody, hbb]
  rw [ite_bool_false hidx]

/-- An `.active` thread positioned at a statement rejects `.atomicSelect`. -/
theorem try_stmt_atomicSelect_none {p : Program} {s : ConcurrentState}
    {tid : ThreadId} {th : ConcThreadState} {frame : FrameState}
    {rest : List FrameState} {body : Body} {bb : BasicBlock}
    {msgIdx : Nat} {lo hi : DenseTime} {sp : Bool}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active)
    (hfr : th.frames = frame :: rest)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = false) :
    tryConcStepV2 p s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none := by
  unfold tryConcStepV2
  simp only [hth, hst, hfr, hbody, hbb]
  rw [ite_bool_false hidx]

/-- An `.active` thread at a `.switchInt` terminator steps via
`evalNonAtomicConcStepV2` on `.stepNormal`. -/
theorem try_switchInt_at {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {discr : Operand}
    {targets : SwitchTargets}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active)
    (hfr : th.frames = frame :: rest)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .switchInt discr targets) :
    tryConcStepV2 p s ⟨tid, .stepNormal⟩ =
      some (evalNonAtomicConcStepV2 p tid s th) := by
  unfold tryConcStepV2
  simp only [hth, hst, hfr, hbody, hbb, hterm]
  rw [ite_bool_true hidx]

/-- An `.active` thread at a `.switchInt` terminator rejects `.atomicSelect`.
-/
theorem try_switchInt_atomicSelect_none {p : Program} {s : ConcurrentState}
    {tid : ThreadId} {th : ConcThreadState} {frame : FrameState}
    {rest : List FrameState} {body : Body} {bb : BasicBlock}
    {discr : Operand} {targets : SwitchTargets}
    {msgIdx : Nat} {lo hi : DenseTime} {sp : Bool}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active)
    (hfr : th.frames = frame :: rest)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .switchInt discr targets) :
    tryConcStepV2 p s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none := by
  unfold tryConcStepV2
  simp only [hth, hst, hfr, hbody, hbb, hterm]
  rw [ite_bool_true hidx]

/-- An `.active` thread at a non-atomic `.coreCall` terminator (such as
`UnsafeCell::get` at `bb7`) steps via `evalNonAtomicConcStepV2` on
`.stepNormal`. -/
theorem try_call_at {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {op : CoreCallOp} {args : List Operand}
    {dst : Place} {target : Option BasicBlockId} {uw : UnwindAction}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active)
    (hfr : th.frames = frame :: rest)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .coreCall op args dst target uw)
    (hna : isAtomicCoreOp op = false) :
    tryConcStepV2 p s ⟨tid, .stepNormal⟩ =
      some (evalNonAtomicConcStepV2 p tid s th) := by
  unfold tryConcStepV2
  simp only [hth, hst, hfr, hbody, hbb, hterm]
  rw [ite_bool_true hidx, ite_bool_false hna]

/-- An `.active` thread at a non-atomic `.coreCall` terminator rejects
`.atomicSelect`. -/
theorem try_call_atomicSelect_none {p : Program} {s : ConcurrentState}
    {tid : ThreadId} {th : ConcThreadState} {frame : FrameState}
    {rest : List FrameState} {body : Body} {bb : BasicBlock}
    {op : CoreCallOp} {args : List Operand} {dst : Place}
    {target : Option BasicBlockId} {uw : UnwindAction}
    {msgIdx : Nat} {lo hi : DenseTime} {sp : Bool}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active)
    (hfr : th.frames = frame :: rest)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .coreCall op args dst target uw)
    (hna : isAtomicCoreOp op = false) :
    tryConcStepV2 p s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none := by
  unfold tryConcStepV2
  simp only [hth, hst, hfr, hbody, hbb, hterm]
  rw [ite_bool_true hidx, ite_bool_false hna]

/-- An `.active` thread at a `.return_` terminator steps via
`evalNonAtomicConcStepV2` on `.stepNormal`. -/
theorem try_return_at {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {th : ConcThreadState} {frame : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active)
    (hfr : th.frames = frame :: rest)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .return_) :
    tryConcStepV2 p s ⟨tid, .stepNormal⟩ =
      some (evalNonAtomicConcStepV2 p tid s th) := by
  unfold tryConcStepV2
  simp only [hth, hst, hfr, hbody, hbb, hterm]
  rw [ite_bool_true hidx]

/-- An `.active` thread at a `.return_` terminator rejects `.atomicSelect`. -/
theorem try_return_atomicSelect_none {p : Program} {s : ConcurrentState}
    {tid : ThreadId} {th : ConcThreadState} {frame : FrameState}
    {rest : List FrameState} {body : Body} {bb : BasicBlock}
    {msgIdx : Nat} {lo hi : DenseTime} {sp : Bool}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active)
    (hfr : th.frames = frame :: rest)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .return_) :
    tryConcStepV2 p s ⟨tid, .atomicSelect msgIdx lo hi sp⟩ = none := by
  unfold tryConcStepV2
  simp only [hth, hst, hfr, hbody, hbb, hterm]
  rw [ite_bool_true hidx]

/-- An `.active` thread at an atomic `.coreCall` terminator steps via
`evalAtomicConcCallV2`, whatever the action. -/
theorem try_atomic_at {p : Program} {s : ConcurrentState} {tid : ThreadId}
    {act : ConcThreadAction} {th : ConcThreadState} {frame : FrameState}
    {rest : List FrameState} {body : Body} {bb : BasicBlock}
    {op : CoreCallOp} {args : List Operand} {dst : Place}
    {target : Option BasicBlockId} {uw : UnwindAction}
    (hth : listGet? s.threads tid = some th)
    (hst : th.status = .active)
    (hfr : th.frames = frame :: rest)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .coreCall op args dst target uw)
    (ha : isAtomicCoreOp op = true) :
    tryConcStepV2 p s ⟨tid, act⟩ =
      evalAtomicConcCallV2 tid body frame s th act op args dst target := by
  unfold tryConcStepV2
  simp only [hth, hst, hfr, hbody, hbb, hterm]
  rw [ite_bool_true hidx, ite_bool_true ha]

/-- `futex_wait` rejects `.stepNormal` once arguments, types, and reference
validity succeed. -/
theorem osSync_wait_stepNormal_none {p : Program} {tid : ThreadId}
    {body : Body} {frame : FrameState} {s : ConcurrentState}
    {th : ConcThreadState} {args : List Operand} {dst : Place}
    {target : Option BasicBlockId} {inner expTy dstTy : MirTy}
    {ptr : PtrVal} {expVal : Val} {x : MirTy × Val}
    {locals1 : List LocalSlot} {mem1 : MemoryState} {aid : AllocId}
    {lay : LayoutData}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic inner), .ptr ptr), (expTy, expVal), x],
        locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!MirTy.beq inner futexWordTyV2 || !MirTy.beq expTy inner ||
      !MirTy.beq dstTy .bool) = false)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay) :
    evalOsSyncConcV2 p tid body frame s th .stepNormal .futexWait args dst
        target = none := by
  unfold evalOsSyncConcV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [href, haid, hlay]

/-- `futex_wake` rejects `.atomicSelect` once arguments, types, and reference
validity succeed. -/
theorem osSync_wake_atomicSelect_none {p : Program} {tid : ThreadId}
    {body : Body} {frame : FrameState} {s : ConcurrentState}
    {th : ConcThreadState} {args : List Operand} {dst : Place}
    {target : Option BasicBlockId} {msgIdx : Nat} {lo hi : DenseTime}
    {sp : Bool} {inner dstTy : MirTy} {ptr : PtrVal}
    {locals1 : List LocalSlot} {mem1 : MemoryState} {aid : AllocId}
    {lay : LayoutData}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic inner), .ptr ptr)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!MirTy.beq inner futexWordTyV2 || !MirTy.beq dstTy .bool) =
      false)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay) :
    evalOsSyncConcV2 p tid body frame s th (.atomicSelect msgIdx lo hi sp)
        .futexWake args dst target = none := by
  unfold evalOsSyncConcV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [href, haid, hlay]

/-! ### 3.2 Component-Wise Non-Atomic Step Reductions -/

/-- Reading an `.immediate` local with empty projection produces no memory
access. -/
theorem localSlotReadAccess_imm {bodyLocals : List MirTy}
    {slots : List LocalSlot} {id : LocalId} {ty : MirTy} {opt : Option Val}
    (hty : Trusted.MirSemantics.getElem? bodyLocals id = some ty)
    (hslot : Trusted.MirSemantics.getElem? slots id = some (.immediate opt)) :
    localSlotReadAccess bodyLocals slots id = [] := by
  unfold localSlotReadAccess
  simp only [hty, hslot]

/-- Copying an `.immediate` local with empty projection produces no memory
access. -/
theorem operandReadAccesses_copy_imm {bodyLocals : List MirTy}
    {slots : List LocalSlot} {mem : MemoryState} {id : LocalId} {ty : MirTy}
    {opt : Option Val}
    (hty : Trusted.MirSemantics.getElem? bodyLocals id = some ty)
    (hslot : Trusted.MirSemantics.getElem? slots id = some (.immediate opt)) :
    operandReadAccesses bodyLocals slots mem (.copy ⟨id, []⟩) = [] := by
  unfold operandReadAccesses placeReadAccesses
  simp only [indexProjReadAccesses, hty, hslot,
    localSlotReadAccess_imm hty hslot]
  rfl

/-- A frame whose slots are all `.immediate` produces no deallocation memory
accesses on return. -/
theorem deallocateFrameAccesses_imm {mem : MemoryState} :
    ∀ {slots : List LocalSlot},
      (∀ sl, sl ∈ slots → ∃ opt, sl = .immediate opt) →
      deallocateFrameAccesses mem slots = []
  | [], _ => rfl
  | sl :: rest, hall => by
    let ⟨opt, hsl⟩ := hall sl (List.Mem.head _)
    subst hsl
    unfold deallocateFrameAccesses deallocateLocalAccess
    exact deallocateFrameAccesses_imm
      (fun sl' hmem => hall sl' (List.Mem.tail _ hmem))

/-- Single-frame statement step of `evalNonAtomicConcStepV2`: decouples
`stepAccessesV2`, `applyMemAccesses`, and `evalStatementV2`. -/
theorem evalNonAtomic_stmt_at {p : Program} {tid : ThreadId}
    {s : ConcurrentState} {th : ConcThreadState} {frame : FrameState}
    {body : Body} {bb : BasicBlock} {stmt : StatementKind}
    {accs : List MemAccess} {ex1 : List AllocConcExtra} {seqNext : State}
    (hfr : th.frames = [frame])
    (hsys : frame.sysrootOp? = none)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = false)
    (hstmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some stmt)
    (hsa : stepAccessesV2 p body frame [] s.mem = .ok accs)
    (hacc : applyMemAccesses tid th.hbClocks.hbCur accs s.concExtras =
      .ok ex1)
    (heval : evalStatementV2 body frame s.mem s.callerMem stmt =
      .step seqNext) :
    evalNonAtomicConcStepV2 p tid s th =
      .step { s with
        mem := seqNext.mem
        callerMem := seqNext.callerMem
        concExtras := syncExtrasWithMem seqNext.mem ex1
        threads := listSet s.threads tid
          (tickThreadHb (settleWaitEpisode
            { th with frames := seqNext.frames })) } := by
  unfold evalNonAtomicConcStepV2
  simp only [hfr, hbody, hbb, hsa, hacc]
  rw [ite_bool_false hidx]
  dsimp only
  unfold evalStepV2 activeFrameBody
  simp only [hsys, hbody, hbb, hstmt, attachCallers, heval]

/-- Non-atomic `bb1`-style discriminant assignment `_dst = discriminant(_src)`
between `.immediate` locals: zero memory accesses, `mem` unchanged, and
`stmtIdx` increments by `1`. -/
theorem assign_discriminant_imm_at {p : Program} {tid : ThreadId}
    {s : ConcurrentState} {th : ConcThreadState} {frame : FrameState}
    {body : Body} {bb : BasicBlock} {dstId srcId : LocalId}
    {dstTy srcTy : MirTy} {dstOpt srcOpt : Option Val} {val : Val}
    {locals2 : List LocalSlot}
    (hfr : th.frames = [frame])
    (hsys : frame.sysrootOp? = none)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = false)
    (hstmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨dstId, []⟩ (.discriminant ⟨srcId, []⟩)))
    (hdstTy : Trusted.MirSemantics.getElem? body.locals dstId = some dstTy)
    (hsrcTy : Trusted.MirSemantics.getElem? body.locals srcId = some srcTy)
    (hdstSl : Trusted.MirSemantics.getElem? frame.locals dstId =
      some (.immediate dstOpt))
    (hsrcSl : Trusted.MirSemantics.getElem? frame.locals srcId =
      some (.immediate srcOpt))
    (hrv : evalRvalueV2 body.locals frame.locals s.mem dstTy
      (.discriminant ⟨srcId, []⟩) body.vtables =
      .ok (val, frame.locals, s.mem))
    (hchk : checkValV2 val dstTy = true)
    (hset : setElem? frame.locals dstId (.immediate (some val)) =
      some locals2) :
    evalNonAtomicConcStepV2 p tid s th =
      .step { s with
        concExtras := syncExtrasWithMem s.mem s.concExtras
        threads := listSet s.threads tid
          (tickThreadHb (settleWaitEpisode
            { th with
              frames := [{ frame with
                stmtIdx := frame.stmtIdx + 1
                locals := locals2 }] })) } := by
  have hsa : stepAccessesV2 p body frame [] s.mem = .ok [] := by
    unfold stepAccessesV2 placeStaticTyV2 rvalueReadAccesses
      destReadAndWriteAccesses placeReadAccesses resolvePlaceDestV2
    simp only [hbb, hstmt, hdstTy, hsrcTy, hdstSl, hsrcSl,
      indexProjReadAccesses, localSlotReadAccess_imm hsrcTy hsrcSl]
    rfl
  have heval : evalStatementV2 body frame s.mem s.callerMem
      (.assign ⟨dstId, []⟩ (.discriminant ⟨srcId, []⟩)) =
      .step {
        frames := [{ frame with
          stmtIdx := frame.stmtIdx + 1
          locals := locals2 }]
        callerMem := s.callerMem
        mem := s.mem } := by
    unfold evalStatementV2 placeStaticTyV2 resolvePlaceDestV2
      writePlaceDestV2 checkAssignCopyHazardV2
    simp only [hdstTy, hrv, hdstSl, hset]
    rw [ite_bool_false (by rw [hchk]; rfl)]
  exact evalNonAtomic_stmt_at hfr hsys hbody hbb hidx hstmt hsa rfl heval

/-- Non-atomic `bb8`-style dereferenced constant store `(*_ptr) = const c`
through an `.immediate` pointer local: emits the single `.write` access for
`applyNaWriteRange`, updates `concExtras` at `aid`, writes `mem`, and
increments `stmtIdx` by `1`. -/
theorem assign_deref_const_at {p : Program} {tid : ThreadId}
    {s : ConcurrentState} {th : ConcThreadState} {frame : FrameState}
    {body : Body} {bb : BasicBlock} {ptrId : LocalId} {c : ConstOperand}
    {ptrTy dstTy pt : MirTy} {ptrOpt : Option Val} {lay : LayoutData}
    {pv : PtrVal} {aid : AllocId} {val : Val}
    {ex' : AllocConcExtra} {locals2 : List LocalSlot} {mem2 : MemoryState}
    (hfr : th.frames = [frame])
    (hsys : frame.sysrootOp? = none)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = false)
    (hstmt : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      some (.assign ⟨ptrId, [.deref]⟩ (.use (.constant c))))
    (hptrTy : Trusted.MirSemantics.getElem? body.locals ptrId = some ptrTy)
    (hptrSl : Trusted.MirSemantics.getElem? frame.locals ptrId =
      some (.immediate ptrOpt))
    (hdstTy : placeStaticTyV2 body.locals ⟨ptrId, [.deref]⟩ = some dstTy)
    (hdest : resolvePlaceDestV2 body.locals frame.locals s.mem
      ⟨ptrId, [.deref]⟩ dstTy = .ok (.deref pt lay pv))
    (haid : pv.allocId = some aid)
    (hwr : applyNaWriteRange tid th.hbClocks.hbCur pv.offsetBytes.toNat
      lay.size (getExtra s.concExtras aid) = .ok ex')
    (hrv : evalRvalueV2 body.locals frame.locals s.mem dstTy
      (.use (.constant c)) body.vtables = .ok (val, frame.locals, s.mem))
    (hwp : writePlaceDestV2 frame.locals s.mem (.deref pt lay pv) dstTy val =
      .ok (locals2, mem2)) :
    evalNonAtomicConcStepV2 p tid s th =
      .step { s with
        mem := mem2
        concExtras := syncExtrasWithMem mem2 (setExtra s.concExtras ex')
        threads := listSet s.threads tid
          (tickThreadHb (settleWaitEpisode
            { th with
              frames := [{ frame with
                stmtIdx := frame.stmtIdx + 1
                locals := locals2 }] })) } := by
  have hsa : stepAccessesV2 p body frame [] s.mem =
      .ok [{ kind := .write, allocId := aid,
             offset := pv.offsetBytes.toNat, size := lay.size }] := by
    unfold stepAccessesV2 rvalueReadAccesses operandReadAccesses
      destReadAndWriteAccesses
    simp only [hbb, hstmt, hdstTy, indexProjReadAccesses,
      localSlotReadAccess_imm hptrTy hptrSl, hdest, haid]
    rfl
  have hacc : applyMemAccesses tid th.hbClocks.hbCur
      [{ kind := .write, allocId := aid,
         offset := pv.offsetBytes.toNat, size := lay.size }]
      s.concExtras = .ok (setExtra s.concExtras ex') := by
    unfold applyMemAccesses
    simp only [hwr]
    rfl
  have heval : evalStatementV2 body frame s.mem s.callerMem
      (.assign ⟨ptrId, [.deref]⟩ (.use (.constant c))) =
      .step {
        frames := [{ frame with
          stmtIdx := frame.stmtIdx + 1
          locals := locals2 }]
        callerMem := s.callerMem
        mem := mem2 } := by
    unfold evalStatementV2 checkAssignCopyHazardV2
    simp only [hdstTy, hdest, hrv, hwp]
  exact evalNonAtomic_stmt_at hfr hsys hbody hbb hidx hstmt hsa hacc heval

/-- Single-frame `.switchInt` step of `evalNonAtomicConcStepV2` on a scalar
discriminant (`bb1`, `bb3`, `bb5`, `bb9`). -/
theorem evalNonAtomic_switchInt_at {p : Program} {tid : ThreadId}
    {s : ConcurrentState} {th : ConcThreadState} {frame : FrameState}
    {body : Body} {bb : BasicBlock} {discr : Operand}
    {targets : SwitchTargets} {ex1 : List AllocConcExtra} {sv : ScalarVal}
    {locals1 : List LocalSlot} {mem1 : MemoryState} {nextBb : BasicBlockId}
    (hfr : th.frames = [frame])
    (hsys : frame.sysrootOp? = none)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hstmtNone : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hterm : bb.terminator = .switchInt discr targets)
    (hacc : applyMemAccesses tid th.hbClocks.hbCur
      (operandReadAccesses body.locals frame.locals s.mem discr)
      s.concExtras = .ok ex1)
    (hprim : evalPrimitiveOperandV2 body.locals frame.locals s.mem discr =
      .ok (.scalar sv, locals1, mem1))
    (htgt : evalSwitchBranches sv.width sv.bits targets.otherwise
      targets.branches = .ok nextBb) :
    evalNonAtomicConcStepV2 p tid s th =
      .step { s with
        mem := mem1
        concExtras := syncExtrasWithMem mem1 ex1
        threads := listSet s.threads tid
          (tickThreadHb (settleWaitEpisode
            { th with
              frames := [{ frame with
                blockIdx := nextBb
                stmtIdx := 0
                locals := locals1 }] })) } := by
  have hsa : stepAccessesV2 p body frame [] s.mem =
      .ok (operandReadAccesses body.locals frame.locals s.mem discr) := by
    unfold stepAccessesV2
    simp only [hbb, hstmtNone]
    rw [ite_bool_true hidx]
    simp only [hterm]
  unfold evalNonAtomicConcStepV2
  simp only [hfr, hbody, hbb, hsa, hacc]
  rw [ite_bool_true hidx]
  simp only [hterm]
  unfold evalStepV2 activeFrameBody
  simp only [hsys, hbody, hbb, hstmtNone]
  rw [ite_bool_true hidx]
  simp only [hterm, attachCallers]
  unfold evalTerminatorV2
  simp only [hterm, hprim, htgt, jumpToBlock, hsys]

/-- Single-frame `UnsafeCell::get` step (`bb7`) of `evalNonAtomicConcStepV2`
writing to an `.immediate` local destination. -/
theorem evalNonAtomic_unsafeCellGet_at {p : Program} {tid : ThreadId}
    {s : ConcurrentState} {th : ConcThreadState} {frame : FrameState}
    {body : Body} {bb : BasicBlock} {inner argInner dstTy : MirTy}
    {args : List Operand} {dstId : LocalId} {target : BasicBlockId}
    {uw : UnwindAction} {ptr : PtrVal} {dstOpt dstOpt1 : Option Val}
    {locals1 locals2 : List LocalSlot} {mem1 mem2 : MemoryState}
    {ex1 : List AllocConcExtra}
    (hfr : th.frames = [frame])
    (hsys : frame.sysrootOp? = none)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hstmtNone : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hterm : bb.terminator = .coreCall (.unsafeCellGet inner) args
      ⟨dstId, []⟩ (some target) uw)
    (hadm : coreCallOperandsAdmittedV2 frame.locals (.unsafeCellGet inner)
      args ⟨dstId, []⟩ = true)
    (hdstTy : Trusted.MirSemantics.getElem? body.locals dstId = some dstTy)
    (hdstSl0 : Trusted.MirSemantics.getElem? frame.locals dstId =
      some (.immediate dstOpt))
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.unsafeCell argInner), .ptr ptr)],
        locals1, mem1))
    (hacc : applyMemAccesses tid th.hbClocks.hbCur
      (operandsReadAccesses body.locals frame.locals s.mem args)
      s.concExtras = .ok ex1)
    (hdstSl1 : Trusted.MirSemantics.getElem? locals1 dstId =
      some (.immediate dstOpt1))
    (hty : (!MirTy.beq inner argInner ||
      !MirTy.beq dstTy (.rawPtr .mut inner)) = false)
    (href : refValidInMem mem1 .shared (.unsafeCell inner) (.ptr ptr) =
      .ok ())
    (hwp : writePlaceV2 body.locals locals1 mem1 ⟨dstId, []⟩ dstTy
      (.ptr ptr) = .ok (locals2, mem2)) :
    evalNonAtomicConcStepV2 p tid s th =
      .step { s with
        mem := mem2
        concExtras := syncExtrasWithMem mem2 ex1
        threads := listSet s.threads tid
          (tickThreadHb (settleWaitEpisode
            { th with
              frames := [{ frame with
                blockIdx := target
                stmtIdx := 0
                locals := locals2 }] })) } := by
  have hsa : stepAccessesV2 p body frame [] s.mem =
      .ok (operandsReadAccesses body.locals frame.locals s.mem args) := by
    unfold stepAccessesV2
    simp only [hbb, hstmtNone]
    rw [ite_bool_true hidx]
    simp only [hterm, hargs, nonAtomicCoreOpAccesses]
    unfold placeStaticTyV2 destReadAndWriteAccesses resolvePlaceDestV2
    simp only [hdstTy, indexProjReadAccesses, hdstSl0, List.append_nil]
  unfold evalNonAtomicConcStepV2
  simp only [hfr, hbody, hbb, hsa, hacc]
  rw [ite_bool_true hidx]
  simp only [hterm]
  unfold evalStepV2 activeFrameBody
  simp only [hsys, hbody, hbb, hstmtNone]
  rw [ite_bool_true hidx]
  simp only [hterm]
  unfold evalTerminatorV2
  simp only [hterm, List.isEmpty, hadm, Bool.not_true, Bool.false_or,
    hdstTy, hargs, hdstSl1]
  rw [ite_bool_false rfl]
  dsimp only [execCoreCallOpWithMemOutcome, execAllocCoreCallOutcome,
    execAllocCoreCallInfallible, execCoreCallWithMemOutcome,
    execCoreContractOpOutcome, execCoreContractOpInfallible,
    CoreCallOutcome.ofExcept]
  rw [ite_bool_false hty]
  simp only [href, hwp, jumpToBlock, hsys]

/-- Single-frame unit `.return_` step (`bb11`) of `evalNonAtomicConcStepV2`:
transitions an `.active` thread to `.finished (.returned ...)` with empty
frame stack. -/
theorem evalNonAtomic_return_unit_at {p : Program} {tid : ThreadId}
    {s : ConcurrentState} {th : ConcThreadState} {frame : FrameState}
    {body : Body} {bb : BasicBlock}
    (hfr : th.frames = [frame])
    (hsys : frame.sysrootOp? = none)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hstmtNone : Trusted.MirSemantics.getElem? bb.statements frame.stmtIdx =
      none)
    (hterm : bb.terminator = .return_)
    (hclean : bb.cleanup = false)
    (hretTy : Trusted.MirSemantics.getElem? body.locals 0 = some .unit)
    (hretSl : Trusted.MirSemantics.getElem? frame.locals 0 =
      some (.immediate (some .unit)))
    (hdealloc : deallocateFrameAccesses s.mem frame.locals = []) :
    evalNonAtomicConcStepV2 p tid s th =
      .step { s with
        concExtras := syncExtrasWithMem s.mem s.concExtras
        threads := listSet s.threads tid
          (tickThreadHb (settleWaitEpisode
            { th with
              frames := []
              status := .finished (.returned
                ⟨.unit, extractReturnMemoryV2 s.callerMem s.mem
                  frame.locals⟩) })) } := by
  have hsa : stepAccessesV2 p body frame [] s.mem = .ok [] := by
    unfold stepAccessesV2
    simp only [hbb, hstmtNone]
    rw [ite_bool_true hidx]
    simp only [hterm, localSlotReadAccess_imm hretTy hretSl, hretTy, hretSl,
      loadSlotPtrVal, refValAccesses, hdealloc]
    rfl
  unfold evalNonAtomicConcStepV2
  simp only [hfr, hbody, hbb, hsa]
  rw [ite_bool_true hidx]
  simp only [hterm, applyMemAccesses]
  unfold evalStepV2 activeFrameBody
  simp only [hsys, hbody, hbb, hstmtNone]
  rw [ite_bool_true hidx]
  simp only [hterm]
  unfold evalTerminatorV2
  simp only [hterm, hclean, hretTy, hretSl]
  rfl

/-! ### 3.3 Component-Wise `evalAtomicConcCallV2` Outcome Lemmas -/

/-- When no thread is `scFenced` and `core = demoted`, `scGate` is the
identity regardless of `mixed`. -/
theorem scGate_same_unfenced {α : Type} (mixed : Bool)
    (core : Option (Except FaultKind α)) :
    scGate mixed false core core = core := by
  unfold scGate
  cases core with
  | none =>
    cases mixed with
    | false => rfl
    | true => rfl
  | some r =>
    cases mixed with
    | false => rfl
    | true => rfl

/-- In an unfenced state, `applyAtomicLoadGated` at any non-`SeqCst` ordering
equals `applyAtomicLoadOrc11`. -/
theorem applyAtomicLoadGated_nonSc_eq {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz msgIdx : Nat} {s : ConcurrentState}
    {th : ConcThreadState}
    (hf1 : scAnyFenced s.threads = false) (hf2 : th.scFenced = false)
    (hord : scDemoteLoadOrd ord = ord) :
    applyAtomicLoadGated tid ord aid off sz msgIdx s th =
      applyAtomicLoadOrc11 tid ord aid off sz msgIdx s th := by
  unfold applyAtomicLoadGated
  rw [hf1, hf2, hord]
  exact scGate_same_unfenced _ _

/-- In an unfenced state, `applyAtomicRmwGated` at any non-`SeqCst` ordering
equals `applyAtomicRmwOrc11`. -/
theorem applyAtomicRmwGated_nonSc_eq {tid : ThreadId} {ord : AtomicOrdering}
    {aid : AllocId} {off sz msgIdx : Nat} {toTs : DenseTime}
    {computeNext : List AllocByte → Except FaultKind (List AllocByte)}
    {s : ConcurrentState} {th : ConcThreadState}
    (hf1 : scAnyFenced s.threads = false) (hf2 : th.scFenced = false)
    (hord : scDemoteRmwOrd ord = ord) :
    applyAtomicRmwGated tid ord aid off sz msgIdx toTs computeNext s th =
      applyAtomicRmwOrc11 tid ord aid off sz msgIdx toTs computeNext s th := by
  unfold applyAtomicRmwGated
  rw [hf1, hf2, hord]
  exact scGate_same_unfenced _ _

/-- In an unfenced state, `applyAtomicCasGated` with non-`SeqCst` orderings
equals `applyAtomicCasOrc11`. -/
theorem applyAtomicCasGated_nonSc_eq {isWeak : Bool} {tid : ThreadId}
    {succOrd failOrd : AtomicOrdering} {aid : AllocId}
    {off sz msgIdx : Nat} {toTs : DenseTime} {spuriousFail : Bool}
    {bytesMatch : List AllocByte → Except FaultKind Bool}
    {newBytes : List AllocByte} {s : ConcurrentState} {th : ConcThreadState}
    (hf1 : scAnyFenced s.threads = false) (hf2 : th.scFenced = false)
    (hsucc : scDemoteRmwOrd succOrd = succOrd)
    (hfail : scDemoteLoadOrd failOrd = failOrd) :
    applyAtomicCasGated isWeak tid succOrd failOrd aid off sz msgIdx toTs
        spuriousFail bytesMatch newBytes s th =
      applyAtomicCasOrc11 isWeak tid succOrd failOrd aid off sz msgIdx toTs
        spuriousFail bytesMatch newBytes s th := by
  unfold applyAtomicCasGated
  rw [hf1, hf2, hsucc, hfail]
  exact scGate_same_unfenced _ _

/-- Byte-matching predicate used by `evalAtomicConcCallV2` for strong and
weak compare-exchange. -/
@[expose] noncomputable def casBytesMatch (inner : MirTy) (expVal : Val)
    (bs : List AllocByte) : Except FaultKind Bool :=
  match decodeValV2 profileV2TargetEndian inner bs with
  | .error k => .error k
  | .ok none => .error .undefined
  | .ok (some curVal) =>
    match atomicValsEqual curVal expVal with
    | none => .error .unsupported
    | some matched => .ok matched

private noncomputable def evalCasOutcome (tid : ThreadId) (body : Body)
    (frame : FrameState) (s : ConcurrentState) (th : ConcThreadState)
    (locals1 : List LocalSlot) (argReadAccs : List MemAccess)
    (dst : Place) (target : Option BasicBlockId) (inner : MirTy) :
    Option (Except FaultKind
      (Bool × List AllocByte × MemoryState × List AllocConcExtra ×
        ConcThreadState × MoView)) →
    Option (StepResult ConcurrentState TerminalOut)
  | none => none
  | some (.error k) => some (.fault k)
  | some (.ok (succeeded, oldBs, mem2, ex2, th', sGlobalSc')) =>
    match decodeValV2 profileV2TargetEndian inner oldBs with
    | .error k => some (.fault k)
    | .ok none => some (.fault .undefined)
    | .ok (some curVal) =>
      let retVal : Val :=
        if succeeded then .adtVal 0 (.tuple [curVal])
        else .adtVal 1 (.tuple [curVal])
      some (finishAtomicConcStepV2 tid body frame s th locals1 argReadAccs
        dst target retVal mem2 ex2 th' sGlobalSc')

/-- Strong `compare_exchange` success (`bb0`): returns `Ok(curVal)`
(`.adtVal 0 (.tuple [curVal])`) through `finishAtomicConcStepV2`. -/
theorem atomic_cas_ok_at {tid : ThreadId} {body : Body} {frame : FrameState}
    {s : ConcurrentState} {th : ConcThreadState} {args : List Operand}
    {dst : Place} {target : Option BasicBlockId} {msgIdx : Nat}
    {lo toTs : DenseTime} {sp : Bool} {inner argInner expTy newTy : MirTy}
    {ordTy1 ordTy2 : EnumTy} {enumInfo : AdtEnumLayout} {vs : List MirTy}
    {ptr : PtrVal} {expVal newVal succVal failVal curVal : Val}
    {succOrd failOrd : AtomicOrdering} {locals1 : List LocalSlot}
    {mem1 mem2 : MemoryState} {aid : AllocId} {lay : LayoutData}
    {newBytes oldBs : List AllocByte} {ex2 : List AllocConcExtra}
    {th' : ConcThreadState} {sc' : MoView}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (expTy, expVal),
            (newTy, newVal), (.enum ordTy1, succVal),
            (.enum ordTy2, failVal)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some (.adtEnum enumInfo vs))
    (hty : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq expTy inner || !MirTy.beq newTy inner ||
      !adtResultShapeV2 inner inner vs) = false)
    (hsucc : decodeAtomicOrdV2 succVal = .ok succOrd)
    (hfail : decodeAtomicOrdV2 failVal = .ok failOrd)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (henc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes)
    (hcas : applyAtomicCasGated false tid succOrd failOrd aid
      ptr.offsetBytes.toNat lay.size msgIdx toTs sp
      (casBytesMatch inner expVal) newBytes { s with mem := mem1 } th =
      some (.ok (true, oldBs, mem2, ex2, th', sc')))
    (hdec : decodeValV2 profileV2TargetEndian inner oldBs =
      .ok (some curVal)) :
    evalAtomicConcCallV2 tid body frame s th (.atomicSelect msgIdx lo toTs sp)
        (.atomicCompareExchange inner) args dst target =
      some (finishAtomicConcStepV2 tid body frame s th locals1
        (operandsReadAccesses body.locals frame.locals s.mem args) dst target
        (.adtVal 0 (.tuple [curVal])) mem2 ex2 th' sc') := by
  unfold evalAtomicConcCallV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [hsucc, hfail, href, haid, hlay, henc]
  refine Eq.trans
    (congrArg (evalCasOutcome tid body frame s th locals1
      (operandsReadAccesses body.locals frame.locals s.mem args) dst target
      inner) hcas) ?_
  unfold evalCasOutcome
  simp only [hdec]
  rfl

/-- Strong `compare_exchange` failure (`bb0`): returns `Err(curVal)`
(`.adtVal 1 (.tuple [curVal])`) through `finishAtomicConcStepV2`. -/
theorem atomic_cas_fail_at {tid : ThreadId} {body : Body} {frame : FrameState}
    {s : ConcurrentState} {th : ConcThreadState} {args : List Operand}
    {dst : Place} {target : Option BasicBlockId} {msgIdx : Nat}
    {lo toTs : DenseTime} {sp : Bool} {inner argInner expTy newTy : MirTy}
    {ordTy1 ordTy2 : EnumTy} {enumInfo : AdtEnumLayout} {vs : List MirTy}
    {ptr : PtrVal} {expVal newVal succVal failVal curVal : Val}
    {succOrd failOrd : AtomicOrdering} {locals1 : List LocalSlot}
    {mem1 mem2 : MemoryState} {aid : AllocId} {lay : LayoutData}
    {newBytes oldBs : List AllocByte} {ex2 : List AllocConcExtra}
    {th' : ConcThreadState} {sc' : MoView}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (expTy, expVal),
            (newTy, newVal), (.enum ordTy1, succVal),
            (.enum ordTy2, failVal)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some (.adtEnum enumInfo vs))
    (hty : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq expTy inner || !MirTy.beq newTy inner ||
      !adtResultShapeV2 inner inner vs) = false)
    (hsucc : decodeAtomicOrdV2 succVal = .ok succOrd)
    (hfail : decodeAtomicOrdV2 failVal = .ok failOrd)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (henc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes)
    (hcas : applyAtomicCasGated false tid succOrd failOrd aid
      ptr.offsetBytes.toNat lay.size msgIdx toTs sp
      (casBytesMatch inner expVal) newBytes { s with mem := mem1 } th =
      some (.ok (false, oldBs, mem2, ex2, th', sc')))
    (hdec : decodeValV2 profileV2TargetEndian inner oldBs =
      .ok (some curVal)) :
    evalAtomicConcCallV2 tid body frame s th (.atomicSelect msgIdx lo toTs sp)
        (.atomicCompareExchange inner) args dst target =
      some (finishAtomicConcStepV2 tid body frame s th locals1
        (operandsReadAccesses body.locals frame.locals s.mem args) dst target
        (.adtVal 1 (.tuple [curVal])) mem2 ex2 th' sc') := by
  unfold evalAtomicConcCallV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [hsucc, hfail, href, haid, hlay, henc]
  refine Eq.trans
    (congrArg (evalCasOutcome tid body frame s th locals1
      (operandsReadAccesses body.locals frame.locals s.mem args) dst target
      inner) hcas) ?_
  unfold evalCasOutcome
  simp only [hdec]
  rfl

/-- Strong `compare_exchange` rejects a choice when `applyAtomicCasGated`
returns `none`. -/
theorem atomic_cas_none_at {tid : ThreadId} {body : Body} {frame : FrameState}
    {s : ConcurrentState} {th : ConcThreadState} {args : List Operand}
    {dst : Place} {target : Option BasicBlockId} {msgIdx : Nat}
    {lo toTs : DenseTime} {sp : Bool} {inner argInner expTy newTy : MirTy}
    {ordTy1 ordTy2 : EnumTy} {enumInfo : AdtEnumLayout} {vs : List MirTy}
    {ptr : PtrVal} {expVal newVal succVal failVal : Val}
    {succOrd failOrd : AtomicOrdering} {locals1 : List LocalSlot}
    {mem1 : MemoryState} {aid : AllocId} {lay : LayoutData}
    {newBytes : List AllocByte}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (expTy, expVal),
            (newTy, newVal), (.enum ordTy1, succVal),
            (.enum ordTy2, failVal)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some (.adtEnum enumInfo vs))
    (hty : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq expTy inner || !MirTy.beq newTy inner ||
      !adtResultShapeV2 inner inner vs) = false)
    (hsucc : decodeAtomicOrdV2 succVal = .ok succOrd)
    (hfail : decodeAtomicOrdV2 failVal = .ok failOrd)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (henc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes)
    (hcas : applyAtomicCasGated false tid succOrd failOrd aid
      ptr.offsetBytes.toNat lay.size msgIdx toTs sp
      (casBytesMatch inner expVal) newBytes { s with mem := mem1 } th =
      none) :
    evalAtomicConcCallV2 tid body frame s th (.atomicSelect msgIdx lo toTs sp)
        (.atomicCompareExchange inner) args dst target = none := by
  unfold evalAtomicConcCallV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [hsucc, hfail, href, haid, hlay, henc]
  exact congrArg (evalCasOutcome tid body frame s th locals1
    (operandsReadAccesses body.locals frame.locals s.mem args) dst target
    inner) hcas

/-- Strong `compare_exchange` rejects `.stepNormal`. -/
theorem atomic_cas_stepNormal_none {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId}
    {inner argInner expTy newTy : MirTy} {ordTy1 ordTy2 : EnumTy}
    {enumInfo : AdtEnumLayout} {vs : List MirTy} {ptr : PtrVal}
    {expVal newVal succVal failVal : Val} {succOrd failOrd : AtomicOrdering}
    {locals1 : List LocalSlot} {mem1 : MemoryState} {aid : AllocId}
    {lay : LayoutData} {newBytes : List AllocByte}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (expTy, expVal),
            (newTy, newVal), (.enum ordTy1, succVal),
            (.enum ordTy2, failVal)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some (.adtEnum enumInfo vs))
    (hty : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq expTy inner || !MirTy.beq newTy inner ||
      !adtResultShapeV2 inner inner vs) = false)
    (hsucc : decodeAtomicOrdV2 succVal = .ok succOrd)
    (hfail : decodeAtomicOrdV2 failVal = .ok failOrd)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (henc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes) :
    evalAtomicConcCallV2 tid body frame s th .stepNormal
        (.atomicCompareExchange inner) args dst target = none := by
  unfold evalAtomicConcCallV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [hsucc, hfail, href, haid, hlay, henc]

/-- Atomic `load` (`bb2`) returning `curVal` through
`finishAtomicConcStepV2`. -/
theorem atomic_load_at {tid : ThreadId} {body : Body} {frame : FrameState}
    {s : ConcurrentState} {th : ConcThreadState} {args : List Operand}
    {dst : Place} {target : Option BasicBlockId} {msgIdx : Nat}
    {lo hi : DenseTime} {sp : Bool} {inner argInner dstTy : MirTy}
    {ordTy1 : EnumTy} {ptr : PtrVal} {ordVal curVal : Val}
    {ord : AtomicOrdering} {locals1 : List LocalSlot} {mem1 : MemoryState}
    {aid : AllocId} {lay : LayoutData} {bs : List AllocByte}
    {ex2 : List AllocConcExtra} {th' : ConcThreadState} {sc' : MoView}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr),
            (.enum ordTy1, ordVal)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq dstTy inner) = false)
    (hord : decodeAtomicOrdV2 ordVal = .ok ord)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (hload : applyAtomicLoadGated tid ord aid ptr.offsetBytes.toNat lay.size
      msgIdx { s with mem := mem1 } th = some (.ok (bs, ex2, th', sc')))
    (hdec : decodeValV2 profileV2TargetEndian inner bs = .ok (some curVal)) :
    evalAtomicConcCallV2 tid body frame s th (.atomicSelect msgIdx lo hi sp)
        (.atomicLoad inner) args dst target =
      some (finishAtomicConcStepV2 tid body frame s th locals1
        (operandsReadAccesses body.locals frame.locals s.mem args) dst target
        curVal mem1 ex2 th' sc') := by
  unfold evalAtomicConcCallV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [hord, href, haid, hlay, hload, hdec]

/-- Atomic `load` rejects a choice when `applyAtomicLoadGated` returns `none`.
-/
theorem atomic_load_none_at {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId}
    {msgIdx : Nat} {lo hi : DenseTime} {sp : Bool}
    {inner argInner dstTy : MirTy} {ordTy1 : EnumTy} {ptr : PtrVal}
    {ordVal : Val} {ord : AtomicOrdering} {locals1 : List LocalSlot}
    {mem1 : MemoryState} {aid : AllocId} {lay : LayoutData}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr),
            (.enum ordTy1, ordVal)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq dstTy inner) = false)
    (hord : decodeAtomicOrdV2 ordVal = .ok ord)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (hload : applyAtomicLoadGated tid ord aid ptr.offsetBytes.toNat lay.size
      msgIdx { s with mem := mem1 } th = none) :
    evalAtomicConcCallV2 tid body frame s th (.atomicSelect msgIdx lo hi sp)
        (.atomicLoad inner) args dst target = none := by
  unfold evalAtomicConcCallV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [hord, href, haid, hlay, hload]

/-- Atomic `load` rejects `.stepNormal`. -/
theorem atomic_load_stepNormal_none {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId}
    {inner argInner dstTy : MirTy} {ordTy1 : EnumTy} {ptr : PtrVal}
    {ordVal : Val} {ord : AtomicOrdering} {locals1 : List LocalSlot}
    {mem1 : MemoryState} {aid : AllocId} {lay : LayoutData}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr),
            (.enum ordTy1, ordVal)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq dstTy inner) = false)
    (hord : decodeAtomicOrdV2 ordVal = .ok ord)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay) :
    evalAtomicConcCallV2 tid body frame s th .stepNormal
        (.atomicLoad inner) args dst target = none := by
  unfold evalAtomicConcCallV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [hord, href, haid, hlay]

/-- Atomic `swap` (`bb4` contended `swap(2, Acquire)` and `bb8` unlock
`swap(0, Release)`) returning the previous value `curVal` through
`finishAtomicConcStepV2`. -/
theorem atomic_swap_at {tid : ThreadId} {body : Body} {frame : FrameState}
    {s : ConcurrentState} {th : ConcThreadState} {args : List Operand}
    {dst : Place} {target : Option BasicBlockId} {msgIdx : Nat}
    {lo toTs : DenseTime} {sp : Bool} {inner argInner valTy dstTy : MirTy}
    {ordTy1 : EnumTy} {ptr : PtrVal} {newVal ordVal curVal : Val}
    {ord : AtomicOrdering} {locals1 : List LocalSlot}
    {mem1 mem2 : MemoryState} {aid : AllocId} {lay : LayoutData}
    {newBytes oldBs : List AllocByte} {ex2 : List AllocConcExtra}
    {th' : ConcThreadState} {sc' : MoView}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (valTy, newVal),
            (.enum ordTy1, ordVal)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq valTy inner || !MirTy.beq dstTy inner) = false)
    (hord : decodeAtomicOrdV2 ordVal = .ok ord)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (henc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes)
    (hrmw : applyAtomicRmwGated tid ord aid ptr.offsetBytes.toNat lay.size
      msgIdx toTs (fun _ => .ok newBytes) { s with mem := mem1 } th =
      some (.ok (oldBs, mem2, ex2, th', sc')))
    (hdec : decodeValV2 profileV2TargetEndian inner oldBs =
      .ok (some curVal)) :
    evalAtomicConcCallV2 tid body frame s th (.atomicSelect msgIdx lo toTs sp)
        (.atomicSwap inner) args dst target =
      some (finishAtomicConcStepV2 tid body frame s th locals1
        (operandsReadAccesses body.locals frame.locals s.mem args) dst target
        curVal mem2 ex2 th' sc') := by
  unfold evalAtomicConcCallV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [hord, href, haid, hlay, henc, hrmw, hdec]

/-- Atomic `swap` rejects a choice when `applyAtomicRmwGated` returns `none`.
-/
theorem atomic_swap_none_at {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId}
    {msgIdx : Nat} {lo toTs : DenseTime} {sp : Bool}
    {inner argInner valTy dstTy : MirTy} {ordTy1 : EnumTy} {ptr : PtrVal}
    {newVal ordVal : Val} {ord : AtomicOrdering} {locals1 : List LocalSlot}
    {mem1 : MemoryState} {aid : AllocId} {lay : LayoutData}
    {newBytes : List AllocByte}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (valTy, newVal),
            (.enum ordTy1, ordVal)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq valTy inner || !MirTy.beq dstTy inner) = false)
    (hord : decodeAtomicOrdV2 ordVal = .ok ord)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (henc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes)
    (hrmw : applyAtomicRmwGated tid ord aid ptr.offsetBytes.toNat lay.size
      msgIdx toTs (fun _ => .ok newBytes) { s with mem := mem1 } th = none) :
    evalAtomicConcCallV2 tid body frame s th (.atomicSelect msgIdx lo toTs sp)
        (.atomicSwap inner) args dst target = none := by
  unfold evalAtomicConcCallV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [hord, href, haid, hlay, henc, hrmw]

/-- Atomic `swap` rejects `.stepNormal`. -/
theorem atomic_swap_stepNormal_none {tid : ThreadId} {body : Body}
    {frame : FrameState} {s : ConcurrentState} {th : ConcThreadState}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId}
    {inner argInner valTy dstTy : MirTy} {ordTy1 : EnumTy} {ptr : PtrVal}
    {newVal ordVal : Val} {ord : AtomicOrdering} {locals1 : List LocalSlot}
    {mem1 : MemoryState} {aid : AllocId} {lay : LayoutData}
    {newBytes : List AllocByte}
    (hargs : evalArgOperandsV2 body.locals frame.locals s.mem args =
      .ok ([(.ref .shared (.atomic argInner), .ptr ptr), (valTy, newVal),
            (.enum ordTy1, ordVal)], locals1, mem1))
    (hdst : placeStaticTyV2 body.locals dst = some dstTy)
    (hty : (!isAtomicElemTyV2 inner || !MirTy.beq inner argInner ||
      !MirTy.beq valTy inner || !MirTy.beq dstTy inner) = false)
    (hord : decodeAtomicOrdV2 ordVal = .ok ord)
    (href : refValidInMem mem1 .shared (.atomic inner) (.ptr ptr) = .ok ())
    (haid : ptr.allocId = some aid)
    (hlay : layoutOfTyV2 inner = some lay)
    (henc : encodeValV2 profileV2TargetEndian inner newVal = .ok newBytes) :
    evalAtomicConcCallV2 tid body frame s th .stepNormal
        (.atomicSwap inner) args dst target = none := by
  unfold evalAtomicConcCallV2
  simp only [hargs, hdst]
  rw [ite_bool_false hty]
  simp only [hord, href, haid, hlay, henc]

/-! ### 3.4 Post-Step, Thread-List, Futex-Table, and Clock-Update Helpers -/

/-- `writeCallResultV2` into an `.immediate` local writes `val`, advances to
`(bbNext, 0)`, preserves `mem`, and emits zero destination memory accesses. -/
theorem writeCallResultV2_local_imm_at {body : Body} {frame : FrameState}
    {mem : MemoryState} {locals1 locals2 : List LocalSlot} {dstId : LocalId}
    {dstTy : MirTy} {dstOpt : Option Val} {val : Val}
    {bbNext : BasicBlockId}
    (hdstTy : Trusted.MirSemantics.getElem? body.locals dstId = some dstTy)
    (hbb : Nat.blt bbNext body.basicBlocks.length = true)
    (hchk : checkValV2 val dstTy = true)
    (hdstSl : Trusted.MirSemantics.getElem? locals1 dstId =
      some (.immediate dstOpt))
    (hset : setElem? locals1 dstId (.immediate (some val)) = some locals2) :
    writeCallResultV2 body frame mem locals1 ⟨dstId, []⟩ val (some bbNext) =
      .ok ({ frame with blockIdx := bbNext, stmtIdx := 0, locals := locals2 },
        mem, []) := by
  unfold writeCallResultV2 placeStaticTyV2 destReadAndWriteAccesses
    resolvePlaceDestV2 writePlaceDestV2
  simp only [hdstTy, hbb, Bool.not_true, indexProjReadAccesses, hdstSl,
    hchk, hset]
  rfl

/-- Component-wise reduction of `finishAtomicConcStepV2`. Notice `futexTable`
is unchanged. -/
theorem finishAtomicConcStepV2_at {tid : ThreadId} {body : Body}
    {frame frame' : FrameState} {s : ConcurrentState}
    {th thPost : ConcThreadState} {locals1 : List LocalSlot}
    {argReadAccs dstAccs : List MemAccess} {dst : Place}
    {target : Option BasicBlockId} {retVal : Val}
    {memPost memFinal : MemoryState}
    {extrasPost ex1 ex2 : List AllocConcExtra} {sGlobalScPost : MoView}
    (hargAcc : applyMemAccesses tid th.hbClocks.hbCur argReadAccs extrasPost =
      .ok ex1)
    (hwrite : writeCallResultV2 body frame memPost locals1 dst retVal target =
      .ok (frame', memFinal, dstAccs))
    (hdstAcc : applyMemAccesses tid thPost.hbClocks.hbCur dstAccs ex1 =
      .ok ex2) :
    finishAtomicConcStepV2 tid body frame s th locals1 argReadAccs dst target
        retVal memPost extrasPost thPost sGlobalScPost =
      .step { s with
        mem := memFinal
        concExtras := syncExtrasWithMem memFinal ex2
        threads := listSet s.threads tid
          (tickThreadHb { thPost with frames := frame' :: th.frames.drop 1 })
        sGlobalSc := sGlobalScPost } := by
  unfold finishAtomicConcStepV2
  simp only [hargAcc, hwrite, hdstAcc]

/-- Specialization of `finishAtomicConcStepV2_at` when both argument and
destination access lists are empty (all locals `.immediate`). -/
theorem finishAtomicConcStepV2_empty_accs_at {tid : ThreadId} {body : Body}
    {frame frame' : FrameState} {s : ConcurrentState}
    {th thPost : ConcThreadState} {locals1 : List LocalSlot}
    {dst : Place} {target : Option BasicBlockId} {retVal : Val}
    {memPost memFinal : MemoryState} {extrasPost : List AllocConcExtra}
    {sGlobalScPost : MoView}
    (hwrite : writeCallResultV2 body frame memPost locals1 dst retVal target =
      .ok (frame', memFinal, [])) :
    finishAtomicConcStepV2 tid body frame s th locals1 [] dst target retVal
        memPost extrasPost thPost sGlobalScPost =
      .step { s with
        mem := memFinal
        concExtras := syncExtrasWithMem memFinal extrasPost
        threads := listSet s.threads tid
          (tickThreadHb { thPost with frames := frame' :: th.frames.drop 1 })
        sGlobalSc := sGlobalScPost } :=
  finishAtomicConcStepV2_at rfl hwrite rfl

/-- Component-wise reduction of `blockFutexWaitV2`. -/
theorem blockFutexWaitV2_at {tid : ThreadId} {frame : FrameState}
    {s : ConcurrentState} {th thPost : ConcThreadState}
    {locals1 : List LocalSlot} {argReadAccs : List MemAccess}
    {addr : AllocAddr} {memPost : MemoryState}
    {extrasPost ex1 : List AllocConcExtra} {sGlobalScPost : MoView}
    (hargAcc : applyMemAccesses tid th.hbClocks.hbCur argReadAccs extrasPost =
      .ok ex1) :
    blockFutexWaitV2 tid frame s th locals1 argReadAccs addr memPost
        extrasPost thPost sGlobalScPost =
      .step { s with
        mem := memPost
        concExtras := syncExtrasWithMem memPost ex1
        threads := listSet s.threads tid
          (tickThreadHb { thPost with
            frames := { frame with locals := locals1 } :: th.frames.drop 1
            status := .waiting addr
            waitEpisodeDepth := some
              (match thPost.waitEpisodeDepth with
               | some d => d
               | none => th.frames.length) })
        sGlobalSc := sGlobalScPost
        futexTable := setFutexSlot s.futexTable addr
          { getFutexSlot s.futexTable addr with
            waiters := (getFutexSlot s.futexTable addr).waiters ++ [tid] } }
    := by
  unfold blockFutexWaitV2
  simp only [hargAcc]
  rfl

/-- Specialization of `blockFutexWaitV2_at` for empty argument accesses. -/
theorem blockFutexWaitV2_empty_accs_at {tid : ThreadId} {frame : FrameState}
    {s : ConcurrentState} {th thPost : ConcThreadState}
    {locals1 : List LocalSlot} {addr : AllocAddr} {memPost : MemoryState}
    {extrasPost : List AllocConcExtra} {sGlobalScPost : MoView} :
    blockFutexWaitV2 tid frame s th locals1 [] addr memPost extrasPost
        thPost sGlobalScPost =
      .step { s with
        mem := memPost
        concExtras := syncExtrasWithMem memPost extrasPost
        threads := listSet s.threads tid
          (tickThreadHb { thPost with
            frames := { frame with locals := locals1 } :: th.frames.drop 1
            status := .waiting addr
            waitEpisodeDepth := some
              (match thPost.waitEpisodeDepth with
               | some d => d
               | none => th.frames.length) })
        sGlobalSc := sGlobalScPost
        futexTable := setFutexSlot s.futexTable addr
          { getFutexSlot s.futexTable addr with
            waiters := (getFutexSlot s.futexTable addr).waiters ++ [tid] } }
    :=
  blockFutexWaitV2_at rfl

/-- Component-wise reduction of `resumeFutexWaitV2`. -/
theorem resumeFutexWaitV2_at {p : Program} {wth : ConcThreadState}
    {addr : AllocAddr} {frame frame' : FrameState} {rest : List FrameState}
    {body : Body} {bb : BasicBlock} {args : List Operand} {dst : Place}
    {target : Option BasicBlockId} {uw : UnwindAction} {ret : Bool}
    {mem mem' : MemoryState} {accs : List MemAccess}
    {extras extras' : List AllocConcExtra}
    (hst : wth.status = .waiting addr)
    (hfr : wth.frames = frame :: rest)
    (hbody : Trusted.MirSemantics.getElem? p.bodies frame.defId =
      some body)
    (hbb : Trusted.MirSemantics.getElem? body.basicBlocks frame.blockIdx =
      some bb)
    (hidx : Nat.beq frame.stmtIdx bb.statements.length = true)
    (hterm : bb.terminator = .osSync .futexWait args dst target uw)
    (hwrite : writeCallResultV2 body frame mem frame.locals dst (.bool ret)
      target = .ok (frame', mem', accs))
    (hacc : applyMemAccesses wth.tid wth.hbClocks.hbCur accs extras =
      .ok extras') :
    resumeFutexWaitV2 p wth ret mem extras =
      .ok (tickThreadHb
        { wth with frames := frame' :: rest, status := .active },
        mem', extras') := by
  unfold resumeFutexWaitV2
  simp only [hst, hfr, hbody, hbb, hidx, Bool.not_true, hterm, hwrite, hacc]
  rfl

private theorem nat_beq_refl : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => nat_beq_refl n

private theorem nat_beq_eq : ∀ a b : Nat, Nat.beq a b = true → a = b
  | 0, 0, _ => rfl
  | _ + 1, 0, h => nomatch h
  | 0, _ + 1, h => nomatch h
  | a + 1, b + 1, h => congrArg Nat.succ (nat_beq_eq a b h)

private theorem nat_beq_ne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false
  | 0, 0, h => False.elim (h rfl)
  | _ + 1, 0, _ => rfl
  | 0, _ + 1, _ => rfl
  | a + 1, b + 1, h => nat_beq_ne a b (fun heq => h (congrArg Nat.succ heq))

private theorem nat_ble_succ_right :
    ∀ a b : Nat, Nat.ble a b = true → Nat.ble a (b + 1) = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => nat_ble_succ_right a b h

private theorem nat_ble_trans :
    ∀ a b c : Nat, Nat.ble a b = true → Nat.ble b c = true →
      Nat.ble a c = true
  | 0, _, _, _, _ => rfl
  | _ + 1, 0, _, h1, _ => nomatch h1
  | _ + 1, _ + 1, 0, _, h2 => nomatch h2
  | a + 1, b + 1, c + 1, h1, h2 => nat_ble_trans a b c h1 h2

private theorem nat_ble_of_le : ∀ a b : Nat, a ≤ b → Nat.ble a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => nat_ble_of_le a b (Nat.le_of_succ_le_succ h)

private theorem ite_prop_pos {α : Type} {c : Prop} [inst : Decidable c]
    (h : c) (a b : α) : (if c then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_prop_neg {α : Type} {c : Prop} [inst : Decidable c]
    (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  cases inst with
  | isTrue hp => exact False.elim (h hp)
  | isFalse _ => rfl

private theorem nat_max_zero_left (y : Nat) : Nat.max 0 y = y :=
  ite_prop_pos (Nat.zero_le y) y 0

private theorem nat_max_zero_right : ∀ x : Nat, Nat.max x 0 = x
  | 0 => rfl
  | n + 1 => ite_prop_neg (fun h => nomatch h) 0 (n + 1)

private theorem nat_le_max_left (a b : Nat) : a ≤ Nat.max a b := by
  change a ≤ (if a ≤ b then b else a)
  cases h : @decide (a ≤ b) (Nat.decLe a b) with
  | true =>
    have hle : a ≤ b := of_decide_eq_true h
    rw [ite_prop_pos hle]
    exact hle
  | false =>
    have hgt : ¬ (a ≤ b) := of_decide_eq_false h
    rw [ite_prop_neg hgt]
    exact Nat.le_refl a

private theorem nat_le_max_right (a b : Nat) : b ≤ Nat.max a b := by
  change b ≤ (if a ≤ b then b else a)
  cases h : @decide (a ≤ b) (Nat.decLe a b) with
  | true =>
    have hle : a ≤ b := of_decide_eq_true h
    rw [ite_prop_pos hle]
    exact Nat.le_refl b
  | false =>
    have hgt : ¬ (a ≤ b) := of_decide_eq_false h
    rw [ite_prop_neg hgt]
    exact Nat.le_of_lt (Nat.lt_of_not_ge hgt)

/-- Looking up index `i` after `listSet xs i v` returns `some v` whenever `i`
was in bounds. -/
theorem listGet?_listSet_same {α : Type} {xs : List α} {i : Nat} {old v : α}
    (h : listGet? xs i = some old) :
    listGet? (listSet xs i v) i = some v := by
  induction xs generalizing i with
  | nil => nomatch h
  | cons _ rest ih =>
    cases i with
    | zero => rfl
    | succ n => exact ih h

/-- Updating index `i` preserves `listGet?` at every distinct index `j`. -/
theorem listGet?_listSet_ne {α : Type} {xs : List α} {i j : Nat} {v : α}
    (h : i ≠ j) :
    listGet? (listSet xs i v) j = listGet? xs j := by
  induction xs generalizing i j with
  | nil => rfl
  | cons _ rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (h rfl)
      | succ _ => rfl
    | succ n =>
      cases j with
      | zero => rfl
      | succ m => exact ih (fun heq => h (congrArg Nat.succ heq))

/-- `listSet` preserves list length. -/
theorem listSet_length {α : Type} :
    ∀ (xs : List α) (i : Nat) (v : α), (listSet xs i v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, n + 1, v => congrArg Nat.succ (listSet_length xs n v)

theorem listGet?_two_0 {α : Type} (t0 t1 : α) :
    listGet? [t0, t1] 0 = some t0 := rfl

theorem listGet?_two_1 {α : Type} (t0 t1 : α) :
    listGet? [t0, t1] 1 = some t1 := rfl

theorem listGet?_two_ge2 {α : Type} (t0 t1 : α) (n : Nat) :
    listGet? [t0, t1] (n + 2) = none := rfl

theorem listSet_two_0 {α : Type} (t0 t1 t0' : α) :
    listSet [t0, t1] 0 t0' = [t0', t1] := rfl

theorem listSet_two_1 {α : Type} (t0 t1 t1' : α) :
    listSet [t0, t1] 1 t1' = [t0, t1'] := rfl

theorem listSet_two_ge2 {α : Type} (t0 t1 v : α) (n : Nat) :
    listSet [t0, t1] (n + 2) v = [t0, t1] := rfl

/-- Reflexivity of `allocAddrBeq`. -/
theorem allocAddrBeq_self (a : AllocAddr) : allocAddrBeq a a = true := by
  unfold allocAddrBeq
  rw [nat_beq_refl a.1, nat_beq_refl a.2]
  rfl

/-- Reading back the same address from `setFutexSlot` yields the written slot.
-/
theorem getFutexSlot_setFutexSlot_same :
    ∀ (tbl : List (AllocAddr × FutexSlot)) (addr : AllocAddr)
      (slot : FutexSlot),
      getFutexSlot (setFutexSlot tbl addr slot) addr = slot
  | [], addr, slot => by
    unfold setFutexSlot getFutexSlot
    rw [ite_bool_true (allocAddrBeq_self addr)]
  | (k, old) :: rest, addr, slot => by
    unfold setFutexSlot
    cases hk : allocAddrBeq k addr with
    | true =>
      rw [ite_bool_true rfl]
      unfold getFutexSlot
      rw [ite_bool_true (allocAddrBeq_self addr)]
    | false =>
      rw [ite_bool_false rfl]
      unfold getFutexSlot
      rw [ite_bool_false hk]
      exact getFutexSlot_setFutexSlot_same rest addr slot

/-- Updating `addr1` in `futexTable` preserves every other address `addr2`. -/
theorem getFutexSlot_setFutexSlot_ne :
    ∀ (tbl : List (AllocAddr × FutexSlot)) {addr1 addr2 : AllocAddr}
      (slot : FutexSlot),
      allocAddrBeq addr1 addr2 = false →
      getFutexSlot (setFutexSlot tbl addr1 slot) addr2 =
        getFutexSlot tbl addr2
  | [], _, _, _, hne => by
    unfold setFutexSlot getFutexSlot
    rw [ite_bool_false hne]
    rfl
  | (k, old) :: rest, addr1, addr2, slot, hne => by
    unfold setFutexSlot
    cases hk1 : allocAddrBeq k addr1 with
    | true =>
      have hk1eq : k = addr1 := by
        unfold allocAddrBeq at hk1
        cases h1 : Nat.beq k.1 addr1.1 with
        | false => rw [h1] at hk1; nomatch hk1
        | true =>
          rw [h1] at hk1
          cases k with
          | mk k1 k2 =>
            cases addr1 with
            | mk a1 a2 =>
              have e1 : k1 = a1 := nat_beq_eq k1 a1 h1
              have e2 : k2 = a2 := nat_beq_eq k2 a2 hk1
              subst e1; subst e2; rfl
      subst hk1eq
      rw [ite_bool_true rfl]
      unfold getFutexSlot
      rw [ite_bool_false hne]
      rw [ite_bool_false hne]
    | false =>
      rw [ite_bool_false rfl]
      unfold getFutexSlot
      cases hk2 : allocAddrBeq k addr2 with
      | true => rw [ite_bool_true rfl, ite_bool_true rfl]
      | false =>
        rw [ite_bool_false rfl, ite_bool_false rfl]
        exact getFutexSlot_setFutexSlot_ne rest slot hne

/-- Reading back `ex.allocId` after `setExtra` returns `ex`. -/
theorem getExtra_setExtra_same (extras : List AllocConcExtra)
    (ex : AllocConcExtra) :
    getExtra (setExtra extras ex) ex.allocId = ex := by
  unfold getExtra setExtra List.find?
  rw [nat_beq_refl ex.allocId]

/-- Updating `ex` in `concExtras` preserves `getExtra` at any other
allocation id. -/
theorem getExtra_setExtra_ne (extras : List AllocConcExtra)
    (ex : AllocConcExtra) {aid : AllocId}
    (hne : Nat.beq ex.allocId aid = false) :
    getExtra (setExtra extras ex) aid = getExtra extras aid := by
  unfold getExtra setExtra
  dsimp only [List.find?]
  rw [hne]
  have hfilt :
      (extras.filter (fun e => !Nat.beq e.allocId ex.allocId)).find?
        (fun e => Nat.beq e.allocId aid) =
      extras.find? (fun e => Nat.beq e.allocId aid) := by
    induction extras with
    | nil => rfl
    | cons e rest ih =>
      dsimp only [List.filter]
      cases hsame : Nat.beq e.allocId ex.allocId with
      | true =>
        have heq : e.allocId = ex.allocId := nat_beq_eq _ _ hsame
        simp only [Bool.not_true, List.find?, heq, hne]
        exact ih
      | false =>
        simp only [Bool.not_false, List.find?]
        cases ha : Nat.beq e.allocId aid with
        | true => rfl
        | false => exact ih
  rw [hfilt]

/-- `syncExtrasWithMem` over a two-allocation memory `[a1, a2]`. -/
theorem syncExtrasWithMem_two {m : MemoryState} {a1 a2 : Allocation}
    {extras : List AllocConcExtra} (hm : m.allocations = [a1, a2]) :
    syncExtrasWithMem m extras =
      [getExtra extras a1.allocId, getExtra extras a2.allocId] := by
  unfold syncExtrasWithMem
  rw [hm]
  rfl

/-- `getExtra` on the first element of a two-allocation extras list. -/
theorem getExtra_two_0 {e1 e2 : AllocConcExtra} :
    getExtra [e1, e2] e1.allocId = e1 := by
  unfold getExtra List.find?
  rw [nat_beq_refl e1.allocId]

/-- `getExtra` on the second element of a two-allocation extras list with
distinct allocation ids. -/
theorem getExtra_two_1 {e1 e2 : AllocConcExtra}
    (hne : Nat.beq e1.allocId e2.allocId = false) :
    getExtra [e1, e2] e2.allocId = e2 := by
  unfold getExtra List.find?
  rw [hne]
  dsimp only [List.find?]
  rw [nat_beq_refl e2.allocId]

/-- Reading back byte `b` after `setCellClock ex b c` returns `c`. -/
theorem getCellClock_setCellClock_same (ex : AllocConcExtra) (b : Nat)
    (c : MemoryCellClocks) :
    getCellClock (setCellClock ex b c) b = c := by
  unfold getCellClock setCellClock List.find?
  rw [nat_beq_refl b]

/-- Updating byte `b1` preserves `getCellClock` at any other byte `b2`. -/
theorem getCellClock_setCellClock_ne (ex : AllocConcExtra) {b1 b2 : Nat}
    (c : MemoryCellClocks) (hne : Nat.beq b1 b2 = false) :
    getCellClock (setCellClock ex b1 c) b2 = getCellClock ex b2 := by
  unfold getCellClock setCellClock
  dsimp only [List.find?]
  rw [hne]
  have hfilt :
      (ex.cellClocks.filter (fun p => !Nat.beq p.1 b1)).find?
        (fun p => Nat.beq p.1 b2) =
      ex.cellClocks.find? (fun p => Nat.beq p.1 b2) := by
    induction ex.cellClocks with
    | nil => rfl
    | cons entry rest ih =>
      dsimp only [List.filter]
      cases hsame : Nat.beq entry.1 b1 with
      | true =>
        have heq : entry.1 = b1 := nat_beq_eq _ _ hsame
        simp only [Bool.not_true, List.find?, heq, hne]
        exact ih
      | false =>
        simp only [Bool.not_false, List.find?]
        cases hb : Nat.beq entry.1 b2 with
        | true => rfl
        | false => exact ih
  rw [hfilt]

/-- Reading back `tid` after `hbSet clk tid val` yields `val`. -/
theorem hbGet_hbSet_same :
    ∀ (clk : HbClock) (tid val : Nat), hbGet (hbSet clk tid val) tid = val
  | [], 0, _ => rfl
  | _ :: _, 0, _ => rfl
  | [], n + 1, val => hbGet_hbSet_same [] n val
  | _ :: xs, n + 1, val => hbGet_hbSet_same xs n val

/-- Updating `tid1` in a vector clock preserves every other entry `tid2`. -/
theorem hbGet_hbSet_ne (clk : HbClock) {tid1 tid2 : Nat} (val : Nat)
    (h : tid1 ≠ tid2) :
    hbGet (hbSet clk tid1 val) tid2 = hbGet clk tid2 := by
  induction tid1 generalizing clk tid2 with
  | zero =>
    cases tid2 with
    | zero => exact False.elim (h rfl)
    | succ _ =>
      cases clk with
      | nil => rfl
      | cons _ _ => rfl
  | succ n ih =>
    cases tid2 with
    | zero =>
      cases clk with
      | nil => rfl
      | cons _ _ => rfl
    | succ m =>
      cases clk with
      | nil => exact ih [] (fun heq => h (congrArg Nat.succ heq))
      | cons _ xs => exact ih xs (fun heq => h (congrArg Nat.succ heq))

/-- `hbTick clk tid` increments entry `tid` by `1`. -/
theorem hbGet_hbTick_same (clk : HbClock) (tid : ThreadId) :
    hbGet (hbTick clk tid) tid = hbGet clk tid + 1 :=
  hbGet_hbSet_same clk tid (hbGet clk tid + 1)

/-- `hbTick clk tid1` preserves every other thread's entry `tid2`. -/
theorem hbGet_hbTick_ne (clk : HbClock) {tid1 tid2 : ThreadId}
    (hne : tid1 ≠ tid2) :
    hbGet (hbTick clk tid1) tid2 = hbGet clk tid2 :=
  hbGet_hbSet_ne clk (hbGet clk tid1 + 1) hne

/-- Pointwise characterization of `hbJoin`. -/
theorem hbGet_hbJoin :
    ∀ (c1 c2 : HbClock) (tid : ThreadId),
      hbGet (hbJoin c1 c2) tid = Nat.max (hbGet c1 tid) (hbGet c2 tid)
  | [], [], _ => rfl
  | [], y :: _, 0 => (nat_max_zero_left y).symm
  | [], _ :: ys, n + 1 => (nat_max_zero_left (hbGet ys n)).symm
  | x :: _, [], 0 => (nat_max_zero_right x).symm
  | _ :: xs, [], n + 1 => (nat_max_zero_right (hbGet xs n)).symm
  | _ :: _, _ :: _, 0 => rfl
  | _ :: xs, _ :: ys, n + 1 => hbGet_hbJoin xs ys n

/-- Empty reader/writer clock is dominated by every vector clock. -/
theorem hbLe_nil (clk : HbClock) : hbLe [] clk = true := rfl

/-- `hbPairLe` is monotone in the clock entry at `pair.1`. -/
theorem hbPairLe_mono {pair : ThreadId × Nat} {c1 c2 : HbClock}
    (h1 : hbPairLe pair c1 = true)
    (h12 : Nat.ble (hbGet c1 pair.1) (hbGet c2 pair.1) = true) :
    hbPairLe pair c2 = true :=
  nat_ble_trans _ _ _ h1 h12

/-- Ticking any thread preserves `hbPairLe`. -/
theorem hbPairLe_hbTick {pair : ThreadId × Nat} {clk : HbClock}
    {tid : ThreadId} (h : hbPairLe pair clk = true) :
    hbPairLe pair (hbTick clk tid) = true := by
  cases heq : Nat.beq tid pair.1 with
  | true =>
    have htid : tid = pair.1 := nat_beq_eq _ _ heq
    rw [htid]
    unfold hbPairLe at h
    unfold hbPairLe
    rw [hbGet_hbTick_same clk pair.1]
    exact nat_ble_succ_right _ _ h
  | false =>
    have hne : tid ≠ pair.1 := fun hsame => by
      rw [hsame, nat_beq_refl] at heq
      nomatch heq
    unfold hbPairLe at h
    unfold hbPairLe
    rw [hbGet_hbTick_ne clk hne]
    exact h

/-- Joining a second clock on the right preserves `hbPairLe`. -/
theorem hbPairLe_hbJoin_left {pair : ThreadId × Nat} {c1 c2 : HbClock}
    (h : hbPairLe pair c1 = true) :
    hbPairLe pair (hbJoin c1 c2) = true := by
  apply hbPairLe_mono h
  rw [hbGet_hbJoin]
  exact nat_ble_of_le _ _ (nat_le_max_left _ _)

/-- Joining a second clock on the left preserves `hbPairLe`. -/
theorem hbPairLe_hbJoin_right {pair : ThreadId × Nat} {c1 c2 : HbClock}
    (h : hbPairLe pair c2 = true) :
    hbPairLe pair (hbJoin c1 c2) = true := by
  apply hbPairLe_mono h
  rw [hbGet_hbJoin]
  exact nat_ble_of_le _ _ (nat_le_max_right _ _)

/-- Single non-atomic write access reduction for `applyMemAccesses`. -/
theorem applyMemAccesses_single_write {tid : ThreadId} {hbCur : HbClock}
    {aid : AllocId} {off sz : Nat} {extras : List AllocConcExtra}
    {ex' : AllocConcExtra}
    (hwr : applyNaWriteRange tid hbCur off sz (getExtra extras aid) =
      .ok ex') :
    applyMemAccesses tid hbCur
        [{ kind := .write, allocId := aid, offset := off, size := sz }]
        extras = .ok (setExtra extras ex') := by
  unfold applyMemAccesses
  simp only [hwr]
  rfl

private noncomputable def naWriteByteStep (tid : ThreadId) (hbCur : HbClock)
    (b : Nat) (ex : AllocConcExtra) : Except FaultKind AllocConcExtra :=
  let cell := getCellClock ex b
  let atomicOk := match cell.atomicOps with
    | none => true
    | some ao => hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur
  if !hbPairLe cell.naWrite hbCur || !hbLe cell.naRead hbCur || !atomicOk then
    .error .undefined
  else .ok (setCellClock ex b
    { naWrite := (tid, hbGet hbCur tid), naRead := [], atomicOps := none })

private theorem natLoop_naWrite_ok (tid : ThreadId) (hbCur : HbClock) :
    ∀ (sz off : Nat) (extra : AllocConcExtra),
      (∀ k, k < sz →
        let cell := getCellClock extra (off + k)
        hbPairLe cell.naWrite hbCur = true ∧
        hbLe cell.naRead hbCur = true ∧
        (match cell.atomicOps with
         | none => true
         | some ao => hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur) =
          true) →
      ∃ ex',
        natLoop (naWriteByteStep tid hbCur) off sz extra = .ok ex' ∧
        ex'.allocId = extra.allocId ∧
        (∀ b, off ≤ b → b < off + sz →
          getCellClock ex' b =
            { naWrite := (tid, hbGet hbCur tid)
              naRead := []
              atomicOps := none }) ∧
        (∀ b, b < off ∨ off + sz ≤ b →
          getCellClock ex' b = getCellClock extra b)
  | 0, off, extra, _ =>
    ⟨extra, rfl, rfl,
      fun b hge hlt =>
        False.elim (Nat.lt_irrefl b (Nat.lt_of_lt_of_le hlt hge)),
      fun _ _ => rfl⟩
  | n + 1, off, extra, hok => by
    have h0 := hok 0 (Nat.zero_lt_succ n)
    have hnw : hbPairLe (getCellClock extra off).naWrite hbCur = true := h0.1
    have hnr : hbLe (getCellClock extra off).naRead hbCur = true := h0.2.1
    have hat :
        (match (getCellClock extra off).atomicOps with
         | none => true
         | some ao => hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur) =
          true := h0.2.2
    let newCell : MemoryCellClocks :=
      { naWrite := (tid, hbGet hbCur tid)
        naRead := []
        atomicOps := none }
    let ex1 : AllocConcExtra := setCellClock extra off newCell
    have hne_step : ∀ k, off ≠ off + 1 + k := fun k heq => by
      have hle : off + 1 ≤ off + 1 + k := Nat.le_add_right (off + 1) k
      have hlt : off < off + 1 + k :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self off) hle
      rw [← heq] at hlt
      exact Nat.lt_irrefl off hlt
    have hrest : ∀ k, k < n →
        let cell := getCellClock ex1 (off + 1 + k)
        hbPairLe cell.naWrite hbCur = true ∧
        hbLe cell.naRead hbCur = true ∧
        (match cell.atomicOps with
         | none => true
         | some ao => hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur) =
          true := by
      intro k hk
      have hsame : getCellClock ex1 (off + 1 + k) =
          getCellClock extra (off + (k + 1)) := by
        have h1 : getCellClock ex1 (off + 1 + k) =
            getCellClock extra (off + 1 + k) :=
          getCellClock_setCellClock_ne extra newCell
            (nat_beq_ne _ _ (hne_step k))
        have hidx : off + 1 + k = off + (k + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 k]
        rw [h1, hidx]
      dsimp only
      rw [hsame]
      exact hok (k + 1) (Nat.succ_lt_succ hk)
    let ⟨ex', hloop, haid, hin, hout⟩ :=
      natLoop_naWrite_ok tid hbCur n (off + 1) ex1 hrest
    refine ⟨ex', ?_, haid, ?_, ?_⟩
    · unfold natLoop naWriteByteStep
      dsimp only
      rw [hnw, hnr, hat]
      exact hloop
    · intro b hge hlt
      cases Nat.eq_or_lt_of_le hge with
      | inl heq =>
        rw [← heq]
        have h1 := hout off (Or.inl (Nat.lt_succ_self off))
        rw [h1]
        exact getCellClock_setCellClock_same extra off newCell
      | inr hgt =>
        have hlt' : b < off + 1 + n := by
          rw [Nat.add_assoc, Nat.add_comm 1 n]
          exact hlt
        exact hin b hgt hlt'
    · intro b hdisj
      have hdisj' : b < off + 1 ∨ off + 1 + n ≤ b := by
        cases hdisj with
        | inl hlt =>
          exact Or.inl (Nat.lt_trans hlt (Nat.lt_succ_self off))
        | inr hge =>
          refine Or.inr ?_
          rw [Nat.add_assoc, Nat.add_comm 1 n]
          exact hge
      have hne : off ≠ b := by
        cases hdisj with
        | inl hlt =>
          intro heq
          rw [heq] at hlt
          exact Nat.lt_irrefl b hlt
        | inr hge =>
          intro heq
          rw [← heq] at hge
          have hlt : off < off + (n + 1) :=
            Nat.lt_of_lt_of_le (Nat.lt_succ_self off)
              (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) off)
          exact Nat.lt_irrefl off (Nat.lt_of_lt_of_le hlt hge)
      rw [hout b hdisj']
      exact getCellClock_setCellClock_ne extra newCell (nat_beq_ne _ _ hne)

/-- Race-freedom and clock-update summary for `applyNaWriteRange` (used for the
`bb8` non-atomic payload store `(*_9) = const 7_u64`): if `hbCur` dominates
every byte's prior non-atomic and atomic clocks across `[off, off + sz)`,
`applyNaWriteRange` succeeds, sets every byte in `[off, off + sz)` to
`naWrite := (tid, hbGet hbCur tid)` with empty `naRead` and `atomicOps := none`,
and leaves every byte outside `[off, off + sz)` unchanged. -/
theorem applyNaWriteRange_ok_of_no_race {tid : ThreadId} {hbCur : HbClock}
    {off sz : Nat} {extra : AllocConcExtra}
    (hok : ∀ k, k < sz →
      let cell := getCellClock extra (off + k)
      hbPairLe cell.naWrite hbCur = true ∧
      hbLe cell.naRead hbCur = true ∧
      (match cell.atomicOps with
       | none => true
       | some ao => hbLe ao.writeVec hbCur && hbLe ao.readVec hbCur) = true) :
    ∃ ex',
      applyNaWriteRange tid hbCur off sz extra = .ok ex' ∧
      ex'.allocId = extra.allocId ∧
      (∀ b, off ≤ b → b < off + sz →
        getCellClock ex' b =
          { naWrite := (tid, hbGet hbCur tid)
            naRead := []
            atomicOps := none }) ∧
      (∀ b, b < off ∨ off + sz ≤ b →
        getCellClock ex' b = getCellClock extra b) := by
  let ⟨ex', hloop, haid, hin, hout⟩ :=
    natLoop_naWrite_ok tid hbCur sz off extra hok
  refine ⟨removeOverlappingPools ex' off sz, ?_, haid, hin, hout⟩
  change (match natLoop (naWriteByteStep tid hbCur) off sz extra with
    | Except.error k => Except.error k
    | Except.ok ex' => Except.ok (removeOverlappingPools ex' off sz)) = _
  rw [hloop]

end Anneal.WeakMem.FutexMutexFullProof

end
