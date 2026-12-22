// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Scheduler, futex, and replay tests on a small synthetic instruction set.
//!
//! `Toy` is not a mirror of any Lean definition. It only drives the
//! frame-independent code ([`try_conc_step`], [`eval_conc_step`],
//! [`finish_atomic_step`], [`finish_non_atomic_step`], the futex
//! transitions, and [`replay`]) through realistic sequences, in the way
//! `tryConcStepV2` drives them for MIR terminators.

use alloc::{vec, vec::Vec};

use super::*;
use crate::{
    conc::{
        clocks::{AllocId, MemAccessKind},
        futex::{block_futex_wait, futex_wake},
        litmus::b_val,
        orc11::{AtomicOrdering, apply_atomic_load_gated},
        state::ConcThreadStatus,
    },
    ir::Mutability,
    memory::Allocation,
    value::AllocByte,
};

#[derive(Clone, Copy, Debug)]
enum ToyOp {
    /// Non-atomic one-byte write.
    NaWrite(AllocId),
    /// `futex_wait(word, expected)`.
    FutexWait(AllocId, u8),
    /// `futex_wake(word)`.
    FutexWake(AllocId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ToyFrame {
    pc: usize,
}

struct Toy {
    progs: Vec<Vec<ToyOp>>,
}

type ToyState = ConcurrentState<ToyFrame, ()>;

impl Toy {
    fn advanced(th: &ConcThreadState<ToyFrame, ()>) -> ToyFrame {
        ToyFrame { pc: th.frames[0].pc + 1 }
    }
}

impl ConcSemantics for Toy {
    type Frame = ToyFrame;
    type Out = ();

    fn try_active_step(
        &self,
        s: &ToyState,
        tid: ThreadId,
        th: &ConcThreadState<ToyFrame, ()>,
        action: &ConcThreadAction,
    ) -> Option<ConcStepResult<Self>> {
        let Some(frame) = th.frames.first() else {
            return Some(StepResult::Fault(FaultKind::Unsupported));
        };
        let next = Self::advanced(th);
        match self.progs[tid].get(frame.pc) {
            None => match action {
                ConcThreadAction::StepNormal => {
                    Some(finish_non_atomic_step(tid, s, th, Ok(Vec::new()), || SeqStep::Done(())))
                }
                ConcThreadAction::AtomicSelect { .. } => None,
            },
            Some(ToyOp::NaWrite(aid)) => match action {
                ConcThreadAction::StepNormal => {
                    let acc = MemAccess {
                        kind: MemAccessKind::Write,
                        alloc_id: *aid,
                        offset: 0,
                        size: 1,
                    };
                    Some(finish_non_atomic_step(tid, s, th, Ok(vec![acc]), || SeqStep::Step {
                        frames: vec![next],
                        mem: s.mem.clone(),
                        caller_mem: s.caller_mem.clone(),
                    }))
                }
                ConcThreadAction::AtomicSelect { .. } => None,
            },
            Some(ToyOp::FutexWait(aid, expected)) => {
                let ConcThreadAction::AtomicSelect { msg_idx, .. } = action else {
                    return None;
                };
                let addr = (*aid, 0);
                let slot = crate::conc::state::get_futex_slot(&s.futex_table, addr);
                let mut th_view = th.clone();
                let raised = mo_view_get_max(&th.mo_cur, &slot.mo_view, addr);
                th_view.mo_cur.insert(addr, raised);
                let ld = match apply_atomic_load_gated(
                    tid,
                    AtomicOrdering::Relaxed,
                    *aid,
                    0,
                    1,
                    *msg_idx,
                    s,
                    &th_view,
                )? {
                    Ok(ld) => ld,
                    Err(k) => return Some(StepResult::Fault(k)),
                };
                if ld.bytes != b_val(*expected) {
                    return Some(finish_atomic_step(
                        tid,
                        s,
                        th,
                        &[],
                        |m| Ok((next, m.clone(), Vec::new())),
                        &s.mem,
                        &ld.extras,
                        ld.thread,
                        ld.s_global_sc,
                    ));
                }
                Some(block_futex_wait(
                    tid,
                    *frame,
                    s,
                    th,
                    &[],
                    addr,
                    s.mem.clone(),
                    &ld.extras,
                    ld.thread,
                    ld.s_global_sc,
                ))
            }
            Some(ToyOp::FutexWake(aid)) => match action {
                ConcThreadAction::StepNormal => {
                    Some(futex_wake(self, tid, s, th, &s.mem, (*aid, 0), |s2, _woke, mem, ex| {
                        finish_atomic_step(
                            tid,
                            &s2,
                            th,
                            &[],
                            |m| Ok((next, m.clone(), Vec::new())),
                            &mem,
                            &ex,
                            th.clone(),
                            s2.s_global_sc.clone(),
                        )
                    }))
                }
                ConcThreadAction::AtomicSelect { .. } => None,
            },
        }
    }

    fn resume_futex_wait(
        &self,
        wth: &ConcThreadState<ToyFrame, ()>,
        _ret: bool,
        mem: &MemoryState,
        extras: &ConcExtras,
    ) -> Result<(ConcThreadState<ToyFrame, ()>, MemoryState, ConcExtras), FaultKind> {
        if !matches!(wth.status, ConcThreadStatus::Waiting(_)) || wth.frames.is_empty() {
            return Err(FaultKind::Unsupported);
        }
        let mut th = wth.clone();
        th.frames[0].pc += 1;
        th.status = ConcThreadStatus::Active;
        Ok((th.tick_hb(), mem.clone(), extras.clone()))
    }
}

fn mo_view_get_max(
    a: &crate::conc::clocks::MoView,
    b: &crate::conc::clocks::MoView,
    addr: crate::conc::clocks::AllocAddr,
) -> crate::conc::time::DenseTime {
    crate::conc::clocks::mo_view_get(a, addr).max(&crate::conc::clocks::mo_view_get(b, addr))
}

const WORD: AllocId = 1;
const DATA: AllocId = 2;

fn init(progs: &[Vec<ToyOp>]) -> ToyState {
    let alloc = |alloc_id| Allocation {
        alloc_id,
        align_log2: 0,
        mutability: Mutability::Mut,
        bytes: vec![AllocByte::Init { byte: 0, prov: None }],
        live: true,
    };
    let cm = CallerMemory { allocations: vec![alloc(WORD), alloc(DATA)] };
    ConcurrentState::init_core(&cm, progs.iter().map(|_| vec![ToyFrame { pc: 0 }]).collect())
        .unwrap()
}

fn step(tid: usize) -> ConcChoice {
    ConcChoice { tid, action: ConcThreadAction::StepNormal }
}

fn read(tid: usize, msg_idx: usize) -> ConcChoice {
    use crate::conc::time::DenseTime;
    ConcChoice {
        tid,
        action: ConcThreadAction::AtomicSelect {
            msg_idx,
            from_ts: DenseTime::Bot,
            to_ts: DenseTime::Bot,
            spurious_fail: false,
        },
    }
}

/// `T0` publishes `data` and wakes; `T1` waits for the wake, then writes.
fn handoff() -> Vec<Vec<ToyOp>> {
    vec![
        vec![ToyOp::NaWrite(DATA), ToyOp::FutexWake(WORD)],
        vec![ToyOp::FutexWait(WORD, 0), ToyOp::NaWrite(DATA)],
    ]
}

#[test]
fn init_core_fails_closed_on_zero_threads() {
    let cm = CallerMemory { allocations: Vec::new() };
    assert_eq!(
        ConcurrentState::<ToyFrame, ()>::init_core(&cm, Vec::new()).err(),
        Some(FaultKind::Unsupported)
    );
}

#[test]
fn futex_wake_synchronizes_waiter() {
    let toy = Toy { progs: handoff() };
    let s0 = init(&toy.progs);
    let trace = [read(1, 0), step(0), step(0), step(1), step(0), step(1)];
    let report = replay(&toy, &trace, &s0);
    assert_eq!(report.outcome, ReplayOutcome::Completed);
    assert!(trace_completes(&toy, &trace, &s0));
    // The wake removed `T1` from the queue and published `T0`'s clock.
    let slot = crate::conc::state::get_futex_slot(&report.state.futex_table, (WORD, 0));
    assert!(slot.waiters.is_empty());
    assert_eq!(slot.hb_clock, vec![2]);
}

#[test]
fn waiting_thread_enables_only_spurious_wakeup() {
    let toy = Toy { progs: handoff() };
    let s0 = init(&toy.progs);
    let s1 = trace_end(&toy, &[read(1, 0)], &s0).unwrap();
    assert_eq!(s1.threads[1].status, ConcThreadStatus::Waiting((WORD, 0)));
    assert_eq!(s1.threads[1].wait_episode_depth, Some(1));
    let slot = crate::conc::state::get_futex_slot(&s1.futex_table, (WORD, 0));
    assert_eq!(slot.waiters, vec![1]);
    assert!(try_conc_step(&toy, &s1, &read(1, 0)).is_none());
    assert!(matches!(
        eval_conc_step(&toy, &read(1, 0), &s1),
        StepResult::Fault(FaultKind::Unsupported)
    ));
    let StepResult::Step(s2) = eval_conc_step(&toy, &step(1), &s1) else {
        panic!("spurious wakeup steps");
    };
    assert_eq!(s2.threads[1].status, ConcThreadStatus::Active);
    let slot = crate::conc::state::get_futex_slot(&s2.futex_table, (WORD, 0));
    assert!(slot.waiters.is_empty());
}

/// A spurious wakeup gains no synchronization, so `T1`'s write races with
/// `T0`'s.
#[test]
fn spurious_wakeup_does_not_synchronize() {
    let toy = Toy { progs: handoff() };
    let s0 = init(&toy.progs);
    let trace = [step(0), read(1, 0), step(1), step(1)];
    assert_eq!(trace_fault(&toy, &trace, &s0), Some(FaultKind::Undefined));
    let report = replay(&toy, &trace, &s0);
    assert_eq!(report.outcome, ReplayOutcome::Fault { index: 3, kind: FaultKind::Undefined });
    assert_eq!(report.steps, 3);
}

#[test]
fn finished_thread_has_no_enabled_choice() {
    let toy = Toy { progs: vec![vec![], vec![]] };
    let s0 = init(&toy.progs);
    let s1 = trace_end(&toy, &[step(0)], &s0).unwrap();
    assert_eq!(s1.threads[0].status, ConcThreadStatus::Finished(()));
    assert!(try_conc_step(&toy, &s1, &step(0)).is_none());
    assert!(matches!(
        eval_conc_step(&toy, &step(0), &s1),
        StepResult::Fault(FaultKind::Unsupported)
    ));
    let report = replay(&toy, &[step(0), step(0)], &s0);
    assert_eq!(report.outcome, ReplayOutcome::NotEnabled { index: 1 });
    assert!(trace_completes(&toy, &[step(0), step(1)], &s0));
    assert!(!trace_completes(&toy, &[step(0)], &s0));
    // Out-of-range thread ids are not enabled either.
    assert!(try_conc_step(&toy, &s0, &step(7)).is_none());
}

/// A wake with no waiter still overwrites the slot's views.
#[test]
fn wake_without_waiters_publishes_views() {
    let toy = Toy { progs: vec![vec![ToyOp::FutexWake(WORD)]] };
    let s0 = init(&toy.progs);
    let s1 = trace_end(&toy, &[step(0)], &s0).unwrap();
    let slot = crate::conc::state::get_futex_slot(&s1.futex_table, (WORD, 0));
    assert_eq!(slot.hb_clock, vec![1]);
    assert!(slot.waiters.is_empty());
    assert_eq!(s1.threads[0].hb_clocks.hb_cur, vec![2]);
}

/// A wait whose load sees a value other than `expected` returns at once.
#[test]
fn wait_on_changed_value_returns_immediately() {
    let toy = Toy { progs: vec![vec![ToyOp::FutexWait(WORD, 5)]] };
    let s0 = init(&toy.progs);
    let s1 = trace_end(&toy, &[read(0, 0)], &s0).unwrap();
    assert_eq!(s1.threads[0].status, ConcThreadStatus::Active);
    assert_eq!(s1.threads[0].frames, vec![ToyFrame { pc: 1 }]);
    // Selecting a message that does not exist is not enabled.
    assert!(try_conc_step(&toy, &s0, &read(0, 1)).is_none());
}
