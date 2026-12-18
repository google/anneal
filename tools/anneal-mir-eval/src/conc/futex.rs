// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Frame-independent parts of the futex transitions, mirroring section 7a of
//! `Trusted.Concurrency` (`settleWaitEpisode`, `futexAcquireSlot`,
//! `blockFutexWaitV2`, `futexSpuriousWakeV2`, `evalFutexWakeV2`).
//!
//! The parts that write a MIR destination place (`resumeFutexWaitV2` and
//! `finishAtomicConcStepV2`) are supplied by the caller: the resume step via
//! [`ConcSemantics::resume_futex_wait`], the waker's own completion via a
//! closure.

use alloc::vec::Vec;

use super::{
    clocks::{
        AllocAddr, ConcExtras, MemAccess, MoView, ThreadId, apply_mem_accesses, hb_join,
        mo_view_join, sync_extras_with_mem,
    },
    sched::ConcSemantics,
    state::{
        ConcThreadState, ConcThreadStatus, ConcurrentState, FutexSlot, StepResult, get_futex_slot,
        set_futex_slot,
    },
};
use crate::{memory::MemoryState, value::FaultKind};

/// `settleWaitEpisode`: end the wait episode once the call stack is
/// shallower than when it began.
pub fn settle_wait_episode<F, O>(mut th: ConcThreadState<F, O>) -> ConcThreadState<F, O> {
    if matches!(th.wait_episode_depth, Some(d) if th.frames.len() < d) {
        th.wait_episode_depth = None;
    }
    th
}

/// `futexAcquireSlot`: join the views a `futex_wake` published into `th`.
pub fn futex_acquire_slot<F: Clone, O: Clone>(
    slot: &FutexSlot,
    th: &ConcThreadState<F, O>,
) -> ConcThreadState<F, O> {
    let mut t = th.clone();
    t.mo_cur = mo_view_join(&th.mo_cur, &slot.mo_view);
    t.mo_acq = mo_view_join(&th.mo_acq, &slot.mo_view);
    t.hb_clocks.hb_cur = hb_join(&th.hb_clocks.hb_cur, &slot.hb_clock);
    t.hb_clocks.hb_fence_acq = hb_join(&th.hb_clocks.hb_fence_acq, &slot.hb_clock);
    t
}

/// `blockFutexWaitV2`: commit the `Relaxed` load that observed the expected
/// value, replace the top frame with `new_top_frame` (the frame with its
/// evaluated argument locals), and append `tid` to the waiter queue.
#[allow(clippy::too_many_arguments)]
pub fn block_futex_wait<F: Clone, O: Clone>(
    tid: ThreadId,
    new_top_frame: F,
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
    arg_read_accs: &[MemAccess],
    addr: AllocAddr,
    mem_post: MemoryState,
    extras_post: &ConcExtras,
    th_post: ConcThreadState<F, O>,
    s_global_sc_post: MoView,
) -> StepResult<ConcurrentState<F, O>, O> {
    let ex1 = match apply_mem_accesses(tid, &th.hb_clocks.hb_cur, arg_read_accs, extras_post) {
        Ok(ex) => ex,
        Err(k) => return StepResult::Fault(k),
    };
    let mut slot = get_futex_slot(&s.futex_table, addr);
    let depth = th_post.wait_episode_depth.unwrap_or(th.frames.len());
    let mut frames = Vec::with_capacity(th.frames.len().max(1));
    frames.push(new_top_frame);
    frames.extend(th.frames.iter().skip(1).cloned());
    let th_wait = ConcThreadState {
        frames,
        status: ConcThreadStatus::Waiting(addr),
        wait_episode_depth: Some(depth),
        ..th_post
    }
    .tick_hb();
    slot.waiters.push(tid);
    let mut next = s.clone();
    next.conc_extras = sync_extras_with_mem(&mem_post, &ex1);
    next.mem = mem_post;
    next.set_thread(tid, th_wait);
    next.s_global_sc = s_global_sc_post;
    next.futex_table = set_futex_slot(&s.futex_table, addr, slot);
    StepResult::Step(next)
}

/// `futexSpuriousWakeV2`: thread `tid`, blocked on `addr`, leaves the queue
/// and returns `false` without synchronizing with any waker.
pub fn futex_spurious_wake<S: ConcSemantics>(
    sem: &S,
    tid: ThreadId,
    s: &ConcurrentState<S::Frame, S::Out>,
    th: &ConcThreadState<S::Frame, S::Out>,
    addr: AllocAddr,
) -> StepResult<ConcurrentState<S::Frame, S::Out>, S::Out> {
    let (th2, mem2, extras2) = match sem.resume_futex_wait(th, false, &s.mem, &s.conc_extras) {
        Ok(r) => r,
        Err(k) => return StepResult::Fault(k),
    };
    let mut slot = get_futex_slot(&s.futex_table, addr);
    slot.waiters.retain(|w| *w != tid);
    let mut next = s.clone();
    next.conc_extras = sync_extras_with_mem(&mem2, &extras2);
    next.mem = mem2;
    next.set_thread(tid, th2);
    next.futex_table = set_futex_slot(&s.futex_table, addr, slot);
    StepResult::Step(next)
}

/// `evalFutexWakeV2` by thread `tid` on `addr`.
///
/// The slot's views are first overwritten with the waker's `(mo_cur, hb_cur)`
/// even when no thread waits. Then the longest-waiting thread, if any, joins
/// those views, returns `true` from its `futex_wait`, and leaves the queue.
/// `finish(state, woke, mem, extras)` completes the waker's own step
/// (`finishAtomicConcStepV2` with return value `woke`).
pub fn futex_wake<S: ConcSemantics>(
    sem: &S,
    tid: ThreadId,
    s: &ConcurrentState<S::Frame, S::Out>,
    th: &ConcThreadState<S::Frame, S::Out>,
    mem1: &MemoryState,
    addr: AllocAddr,
    finish: impl FnOnce(
        ConcurrentState<S::Frame, S::Out>,
        bool,
        MemoryState,
        ConcExtras,
    ) -> StepResult<ConcurrentState<S::Frame, S::Out>, S::Out>,
) -> StepResult<ConcurrentState<S::Frame, S::Out>, S::Out> {
    let slot0 = get_futex_slot(&s.futex_table, addr);
    let slot_rel = FutexSlot {
        mo_view: mo_view_join(&slot0.mo_view, &th.mo_cur),
        hb_clock: th.hb_clocks.hb_cur.clone(),
        waiters: slot0.waiters,
    };
    let Some((&w, rest)) = slot_rel.waiters.split_first() else {
        let mut next = s.clone();
        next.futex_table = set_futex_slot(&s.futex_table, addr, slot_rel);
        return finish(next, false, mem1.clone(), s.conc_extras.clone());
    };
    let Some(wth) = s.thread(w).filter(|_| w != tid) else {
        return StepResult::Fault(FaultKind::Unsupported);
    };
    let acquired = futex_acquire_slot(&slot_rel, wth);
    let (wth2, mem2, ex2) = match sem.resume_futex_wait(&acquired, true, mem1, &s.conc_extras) {
        Ok(r) => r,
        Err(k) => return StepResult::Fault(k),
    };
    let rest = rest.to_vec();
    let mut next = s.clone();
    next.set_thread(w, wth2);
    next.futex_table =
        set_futex_slot(&s.futex_table, addr, FutexSlot { waiters: rest, ..slot_rel });
    finish(next, true, mem2, ex2)
}
