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
**This module does not prove either.** It holds two pieces of groundwork.

## What this module proves

1. **Step lemmas for the futex transitions.** Each lemma rewrites one layer
   of `tryConcStepV2` under hypotheses that are lookups on the current
   thread, frame, memory, and futex table, so a caller can discharge them on
   closed terms and never reduces a whole open `ConcurrentState`.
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

   The lemmas stop at `finishAtomicConcStepV2`, `blockFutexWaitV2`, and
   `resumeFutexWaitV2`. None of them is yet applied to `futexProg`.
2. **`futex_mutex_stale_wait_disabled`.** A single schedule. Thread `0`
   locks. Thread `1` stores `CONTENDED` and stops before `futex_wait`.
   Thread `0` unlocks, calls `futex_wake` while no thread waits, and
   returns. In that state (`staleReady`) the choice that makes thread `1`'s
   `futex_wait` read its own `CONTENDED` message is not enabled. Had the
   machine accepted it, thread `1` would block with thread `0` finished.
   `evalOsSyncConcV2` raises the thread's view of the word to the slot's
   before the load, and the wake left the slot's view at the `UNLOCKED`
   message; the theorem checks the outcome, not that this is the cause.
3. **`futex_mutex_fresh_wait_ok`.** The same schedule with `futex_wait`
   reading the `UNLOCKED` message finishes both threads. One schedule only.
4. **`futex_mutex_stale_wait_before_wake_ok`.** Paired control for item 2.
   When thread `0` has unlocked but not yet called `futex_wake`, the same
   stale read is enabled and blocks thread `1`
   (`stale_wait_before_wake_blocks`); thread `0`'s wake then resumes it and
   both threads finish. One schedule only.

## What this module does not prove

- **No reachable-state invariant.** There is no `FutexInv`, and neither
  `futex_mutex_all_interleavings_no_fault` nor
  `futex_mutex_all_interleavings_deadlock_free` exists. Item 2 rules out
  one stale choice in one state. It does not establish that `futexProg` is
  `DeadlockFreeProgress`, and no result here bounds faults over all
  interleavings.
- The step lemmas cover the `.osSync` terminator only. The atomic
  `compare_exchange`, `load`, and `swap` steps and the non-atomic steps of
  `futexProg` have no symbolic step lemma here.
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

end Anneal.WeakMem.FutexMutexFullProof

end
