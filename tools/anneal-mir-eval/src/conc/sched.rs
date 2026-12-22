// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Scheduler step, totalization, and deterministic schedule replay,
//! mirroring `tryConcStepV2`, `evalConcChoiceCore`,
//! `finishAtomicConcStepV2`, and the post-processing of
//! `evalNonAtomicConcStepV2` in `Trusted.Concurrency`, plus the replay
//! helpers `traceFault`, `traceEnd`, and `traceCompletes` of
//! `Anneal.WeakMem.ConcurrentClientCanaries`.
//!
//! Everything that depends on the shape of a thread's frames (evaluating MIR
//! statements, writing a call's destination place) is behind
//! [`ConcSemantics`].

use alloc::vec::Vec;
use core::fmt::Debug;

use serde::{Deserialize, Serialize};

use super::{
    clocks::{ConcExtras, MemAccess, MoView, ThreadId, apply_mem_accesses, sync_extras_with_mem},
    futex::{futex_spurious_wake, settle_wait_episode},
    state::{
        ConcChoice, ConcThreadAction, ConcThreadState, ConcThreadStatus, ConcurrentState,
        StepResult,
    },
};
use crate::{
    memory::{CallerMemory, MemoryState},
    value::FaultKind,
};

/// Step result of the concurrent machine.
pub type ConcStepResult<S> = StepResult<
    ConcurrentState<<S as ConcSemantics>::Frame, <S as ConcSemantics>::Out>,
    <S as ConcSemantics>::Out,
>;

/// The frame-dependent half of the concurrent machine.
pub trait ConcSemantics {
    /// Call-stack frame of one thread.
    type Frame: Clone + Debug;
    /// Terminal output of one thread.
    type Out: Clone + Debug;

    /// The `.active` branch of `tryConcStepV2`: the step thread `tid` (whose
    /// status is `Active`) takes under `action`, or `None` when `action` is
    /// not enabled.
    fn try_active_step(
        &self,
        s: &ConcurrentState<Self::Frame, Self::Out>,
        tid: ThreadId,
        th: &ConcThreadState<Self::Frame, Self::Out>,
        action: &ConcThreadAction,
    ) -> Option<ConcStepResult<Self>>;

    /// `resumeFutexWaitV2`: write `ret` to the destination of the blocked
    /// `futex_wait` of `wth`, jump to its target, and make it `Active`.
    #[allow(clippy::type_complexity)]
    fn resume_futex_wait(
        &self,
        wth: &ConcThreadState<Self::Frame, Self::Out>,
        ret: bool,
        mem: &MemoryState,
        extras: &ConcExtras,
    ) -> Result<(ConcThreadState<Self::Frame, Self::Out>, MemoryState, ConcExtras), FaultKind>;
}

/// `tryConcStepV2`: the raw step of choice `c` (`None` iff `c.action` is not
/// enabled for `c.tid`). A `Waiting` thread enables exactly `StepNormal`,
/// which is its spurious wakeup or timeout.
pub fn try_conc_step<S: ConcSemantics>(
    sem: &S,
    s: &ConcurrentState<S::Frame, S::Out>,
    c: &ConcChoice,
) -> Option<ConcStepResult<S>> {
    let th = s.thread(c.tid)?;
    match &th.status {
        ConcThreadStatus::Finished(_) => None,
        ConcThreadStatus::Waiting(addr) => match c.action {
            ConcThreadAction::StepNormal => Some(futex_spurious_wake(sem, c.tid, s, th, *addr)),
            ConcThreadAction::AtomicSelect { .. } => None,
        },
        ConcThreadStatus::Active => sem.try_active_step(s, c.tid, th, &c.action),
    }
}

/// `evalConcChoiceCore` (`evalConcStepV2`): a choice that is not enabled
/// faults with `Unsupported`. This is how the machine fails closed on a
/// runnable thread that has no enabled transition.
pub fn eval_conc_step<S: ConcSemantics>(
    sem: &S,
    c: &ConcChoice,
    s: &ConcurrentState<S::Frame, S::Out>,
) -> ConcStepResult<S> {
    try_conc_step(sem, s, c).unwrap_or(StepResult::Fault(FaultKind::Unsupported))
}

/// `finishAtomicConcStepV2`: race-check the argument reads, write the call
/// result (`write_result`, which returns the new top frame, the memory, and
/// the destination accesses), race-check those accesses under the
/// post-transition clock, and advance the thread's clock.
#[allow(clippy::too_many_arguments)]
pub fn finish_atomic_step<F: Clone, O: Clone>(
    tid: ThreadId,
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
    arg_read_accs: &[MemAccess],
    write_result: impl FnOnce(&MemoryState) -> Result<(F, MemoryState, Vec<MemAccess>), FaultKind>,
    mem_post: &MemoryState,
    extras_post: &ConcExtras,
    th_post: ConcThreadState<F, O>,
    s_global_sc_post: MoView,
) -> StepResult<ConcurrentState<F, O>, O> {
    let ex1 = match apply_mem_accesses(tid, &th.hb_clocks.hb_cur, arg_read_accs, extras_post) {
        Ok(ex) => ex,
        Err(k) => return StepResult::Fault(k),
    };
    let (frame, mem_final, dst_accs) = match write_result(mem_post) {
        Ok(r) => r,
        Err(k) => return StepResult::Fault(k),
    };
    let ex2 = match apply_mem_accesses(tid, &th_post.hb_clocks.hb_cur, &dst_accs, &ex1) {
        Ok(ex) => ex,
        Err(k) => return StepResult::Fault(k),
    };
    let mut frames = Vec::with_capacity(th.frames.len().max(1));
    frames.push(frame);
    frames.extend(th.frames.iter().skip(1).cloned());
    let th_final = ConcThreadState { frames, ..th_post }.tick_hb();
    let mut next = s.clone();
    next.conc_extras = sync_extras_with_mem(&mem_final, &ex2);
    next.mem = mem_final;
    next.set_thread(tid, th_final);
    next.s_global_sc = s_global_sc_post;
    StepResult::Step(next)
}

/// Result of one sequential (single-thread) step, as `evalStepV2` returns it.
#[derive(Clone, Debug)]
pub enum SeqStep<F, O> {
    Step { frames: Vec<F>, mem: MemoryState, caller_mem: CallerMemory },
    Done(O),
    Fault(FaultKind),
}

/// The post-processing of `evalNonAtomicConcStepV2`: race-check the step's
/// non-atomic accesses `accs` (from `stepAccessesV2`), then run the
/// sequential step `seq` and install its result in thread `tid`.
pub fn finish_non_atomic_step<F: Clone, O: Clone>(
    tid: ThreadId,
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
    accs: Result<Vec<MemAccess>, FaultKind>,
    seq: impl FnOnce() -> SeqStep<F, O>,
) -> StepResult<ConcurrentState<F, O>, O> {
    let accs = match accs {
        Ok(a) => a,
        Err(k) => return StepResult::Fault(k),
    };
    let ex1 = match apply_mem_accesses(tid, &th.hb_clocks.hb_cur, &accs, &s.conc_extras) {
        Ok(ex) => ex,
        Err(k) => return StepResult::Fault(k),
    };
    match seq() {
        SeqStep::Fault(k) => StepResult::Fault(k),
        SeqStep::Done(out) => {
            let th_done = settle_wait_episode(ConcThreadState {
                frames: Vec::new(),
                status: ConcThreadStatus::Finished(out),
                ..th.clone()
            })
            .tick_hb();
            let mut next = s.clone();
            next.conc_extras = sync_extras_with_mem(&s.mem, &ex1);
            next.set_thread(tid, th_done);
            StepResult::Step(next)
        }
        SeqStep::Step { frames, mem, caller_mem } => {
            let th_next = settle_wait_episode(ConcThreadState { frames, ..th.clone() }).tick_hb();
            let mut next = s.clone();
            next.conc_extras = sync_extras_with_mem(&mem, &ex1);
            next.mem = mem;
            next.caller_mem = caller_mem;
            next.set_thread(tid, th_next);
            StepResult::Step(next)
        }
    }
}

/// `traceFault`: replay `trace` from `s` and return the fault kind of the
/// first faulting step; `None` if a choice is not enabled, a step finishes
/// the machine, or the trace ends without a fault.
pub fn trace_fault<S: ConcSemantics>(
    sem: &S,
    trace: &[ConcChoice],
    s: &ConcurrentState<S::Frame, S::Out>,
) -> Option<FaultKind> {
    match replay(sem, trace, s).outcome {
        ReplayOutcome::Fault { kind, .. } => Some(kind),
        _ => None,
    }
}

/// `traceEnd`: the state `trace` reaches from `s`, or `None` if any choice is
/// not enabled, faults, or finishes.
pub fn trace_end<S: ConcSemantics>(
    sem: &S,
    trace: &[ConcChoice],
    s: &ConcurrentState<S::Frame, S::Out>,
) -> Option<ConcurrentState<S::Frame, S::Out>> {
    let report = replay(sem, trace, s);
    match report.outcome {
        ReplayOutcome::Completed => Some(report.state),
        _ => None,
    }
}

/// `traceCompletes`: `trace` takes every step without a fault and ends with
/// every thread finished.
pub fn trace_completes<S: ConcSemantics>(
    sem: &S,
    trace: &[ConcChoice],
    s: &ConcurrentState<S::Frame, S::Out>,
) -> bool {
    trace_end(sem, trace, s).is_some_and(|end| end.all_finished())
}

/// How a replay ended.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum ReplayOutcome<O> {
    /// Every choice was enabled and stepped.
    Completed,
    /// Choice `index` faulted.
    Fault { index: usize, kind: FaultKind },
    /// Choice `index` was not enabled.
    NotEnabled { index: usize },
    /// Choice `index` returned a terminal output for the whole machine.
    Done { index: usize, out: O },
}

/// Result of [`replay`]: the outcome and the last state reached before it.
#[derive(Clone, Debug)]
pub struct ReplayReport<F, O> {
    pub outcome: ReplayOutcome<O>,
    /// Number of choices that stepped.
    pub steps: usize,
    pub state: ConcurrentState<F, O>,
}

/// Deterministically replay `trace` from `s` with `tryConcStepV2`, stopping
/// at the first choice that faults, finishes, or is not enabled.
pub fn replay<S: ConcSemantics>(
    sem: &S,
    trace: &[ConcChoice],
    s: &ConcurrentState<S::Frame, S::Out>,
) -> ReplayReport<S::Frame, S::Out> {
    let mut state = s.clone();
    for (index, c) in trace.iter().enumerate() {
        let outcome = match try_conc_step(sem, &state, c) {
            Some(StepResult::Step(next)) => {
                state = next;
                continue;
            }
            Some(StepResult::Fault(kind)) => ReplayOutcome::Fault { index, kind },
            Some(StepResult::Done(out)) => ReplayOutcome::Done { index, out },
            None => ReplayOutcome::NotEnabled { index },
        };
        return ReplayReport { outcome, steps: index, state };
    }
    ReplayReport { outcome: ReplayOutcome::Completed, steps: trace.len(), state }
}

#[cfg(test)]
mod tests;
