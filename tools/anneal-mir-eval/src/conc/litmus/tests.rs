// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Replay parity with the concrete witnesses of
//! `theory/Anneal/WeakMem/OpSc2Litmus.lean`.
//!
//! Each `lean_*` test replays a program and trace that the Lean module
//! evaluates by `rfl` on `Trusted.Concurrency`, and asserts the same result.
//! The test names follow the Lean theorem names. The `bounded_*` tests run
//! [`explore`] over a finite set of timestamps and check the outcomes the
//! Lean module proves forbidden (over all timestamps) are not reached, and
//! that the matching allowed outcomes are.

use alloc::{vec, vec::Vec};

use AtomicOrdering::{AcqRel, Acquire, Relaxed, Release, SeqCst};

use super::*;
use crate::conc::{
    clocks::{apply_na_read_range, apply_na_write_range, set_extra, update_alloc_bytes},
    orc11::{apply_atomic_load_orc11, apply_atomic_store_orc11},
    state::lookup_live_alloc_range,
    time::PosDyadic,
};

const LOC_X: AllocId = 1;
const LOC_Y: AllocId = 2;
const LOC_Z: AllocId = 3;

fn t(path: &str) -> DenseTime {
    DenseTime::parse_path(path).unwrap()
}

/// `tInit`, `tStep1`, `tStep2`, `tStepMid1` of the Lean module.
fn t_step1() -> DenseTime {
    t("RM")
}
fn t_step2() -> DenseTime {
    t("RRM")
}
fn t_step_mid1() -> DenseTime {
    t("RLM")
}

#[test]
fn timestamp_constants_match_lean() {
    assert_eq!(t_init(), DenseTime::Pos(PosDyadic::Mid));
    assert_eq!(t_step1(), DenseTime::Pos(PosDyadic::right(PosDyadic::Mid)));
    assert_eq!(t_step2(), DenseTime::Pos(PosDyadic::right(PosDyadic::right(PosDyadic::Mid))));
    assert_eq!(t_step_mid1(), DenseTime::Pos(PosDyadic::right(PosDyadic::left(PosDyadic::Mid))));
}

fn sel(msg_idx: usize, from_ts: DenseTime, to_ts: DenseTime) -> ConcThreadAction {
    ConcThreadAction::AtomicSelect { msg_idx, from_ts, to_ts, spurious_fail: false }
}

/// A read of message `i` (timestamps unused).
fn rd(i: usize) -> ConcThreadAction {
    sel(i, DenseTime::Bot, DenseTime::Bot)
}

/// A write at `(tInit, tStep1]`.
fn wr1() -> ConcThreadAction {
    sel(0, t_init(), t_step1())
}

fn load(ord: AtomicOrdering, aid: AllocId, reg: usize) -> LitmusInstr {
    LitmusInstr::Load { ord, aid, reg }
}
fn store(ord: AtomicOrdering, aid: AllocId, val: u8) -> LitmusInstr {
    LitmusInstr::Store { ord, aid, val }
}
fn swap(ord: AtomicOrdering, aid: AllocId, val: u8, reg: usize) -> LitmusInstr {
    LitmusInstr::RmwSwap { ord, aid, val, reg }
}
fn fence(ord: AtomicOrdering) -> LitmusInstr {
    LitmusInstr::Fence { ord }
}

fn run(
    prog: &[Vec<LitmusInstr>],
    threads: usize,
    locs: u64,
    trace: &[(usize, ConcThreadAction)],
) -> LitmusState {
    let s0 = LitmusState::init(threads, locs).unwrap();
    run_litmus_trace(prog, &s0, trace).expect("trace replays on the litmus machine")
}

fn regs(s: &LitmusState, want: &[((usize, usize), u8)]) {
    for ((tid, r), v) in want {
        assert_eq!(s.reg(*tid, *r), Some(*v), "register {r} of thread {tid}");
    }
}

fn gated_load(
    s: &LitmusState,
    tid: usize,
    ord: AtomicOrdering,
    aid: AllocId,
    msg_idx: usize,
) -> Option<Result<(), FaultKind>> {
    let th = &s.conc.threads[tid];
    apply_atomic_load_gated(tid, ord, aid, 0, 1, msg_idx, &s.conc, th).map(|r| r.map(|_| ()))
}

fn core_load(
    s: &LitmusState,
    tid: usize,
    ord: AtomicOrdering,
    aid: AllocId,
    msg_idx: usize,
) -> Option<Result<(), FaultKind>> {
    let th = &s.conc.threads[tid];
    apply_atomic_load_orc11(tid, ord, aid, 0, 1, msg_idx, &s.conc, th).map(|r| r.map(|_| ()))
}

// ---- Section 4: positive reachability witnesses ----

fn prog_rwc_sc_acq() -> Vec<Vec<LitmusInstr>> {
    vec![
        vec![store(SeqCst, LOC_X, 1)],
        vec![load(SeqCst, LOC_X, 0), load(SeqCst, LOC_Y, 1)],
        vec![store(SeqCst, LOC_Y, 1), load(Acquire, LOC_X, 0)],
    ]
}

#[test]
fn lean_rwc_sc_acq_allowed() {
    let s = run(
        &prog_rwc_sc_acq(),
        3,
        2,
        &[(0, wr1()), (1, rd(1)), (1, rd(0)), (2, wr1()), (2, rd(0))],
    );
    regs(&s, &[((1, 0), 1), ((1, 1), 0), ((2, 0), 0)]);
}

fn prog_p4_acqrel_fence_iriw() -> Vec<Vec<LitmusInstr>> {
    vec![
        vec![store(SeqCst, LOC_X, 1)],
        vec![store(SeqCst, LOC_Y, 1)],
        vec![load(Relaxed, LOC_X, 0), fence(AcqRel), load(Relaxed, LOC_Y, 1)],
        vec![load(Relaxed, LOC_Y, 0), fence(AcqRel), load(Relaxed, LOC_X, 1)],
    ]
}

#[test]
fn lean_p4_acqrel_fence_iriw_allowed() {
    let step = ConcThreadAction::StepNormal;
    let s = run(
        &prog_p4_acqrel_fence_iriw(),
        4,
        2,
        &[
            (0, wr1()),
            (1, wr1()),
            (2, rd(1)),
            (2, step.clone()),
            (2, rd(0)),
            (3, rd(1)),
            (3, step),
            (3, rd(0)),
        ],
    );
    regs(&s, &[((2, 0), 1), ((2, 1), 0), ((3, 0), 1), ((3, 1), 0)]);
}

/// `runP4AcqRelSyncChain`, transcribed step by step.
fn run_p4_acqrel_sync_chain() -> Result<(u8, u8, u8, u8), FaultKind> {
    const DATA: AllocId = 4;
    let s0 = LitmusState::init(4, 4)?.conc;
    let th = |s: &LitmusConc, i: usize| s.threads[i].clone();
    let unsup = FaultKind::Unsupported;
    // T0: non-atomic write `data := 42`.
    let ex_d0 = apply_na_write_range(
        0,
        &s0.threads[0].hb_clocks.hb_cur,
        0,
        1,
        &get_extra(&s0.conc_extras, DATA),
    )?;
    let mut s = s0.clone();
    s.mem = update_alloc_bytes(&s0.mem, DATA, 0, &b_val(42));
    s.conc_extras = set_extra(&s0.conc_extras, ex_d0);
    // T0: fence(AcqRel); store(x, 1, Relaxed).
    let (th0f, g) = apply_fence_orc11(AcqRel, &s.s_global_sc, &th(&s0, 0))?;
    s.s_global_sc = g;
    let st = apply_atomic_store_orc11(
        0,
        Relaxed,
        LOC_X,
        0,
        1,
        &t_init(),
        &t_step1(),
        &b_val(1),
        &s,
        &th0f,
    )
    .ok_or(unsup)??;
    (s.mem, s.conc_extras, s.s_global_sc) = (st.mem, st.extras, st.s_global_sc);
    // T1, T2: load(prev, Relaxed) = 1; fence(AcqRel); store(next, 1, Relaxed).
    let mut vals = Vec::new();
    for (tid, prev, next) in [(1, LOC_X, LOC_Y), (2, LOC_Y, LOC_Z)] {
        let ld = apply_atomic_load_orc11(tid, Relaxed, prev, 0, 1, 1, &s, &th(&s0, tid))
            .ok_or(unsup)??;
        vals.push(single_byte(&ld.bytes).ok_or(unsup)?);
        (s.conc_extras, s.s_global_sc) = (ld.extras, ld.s_global_sc);
        let (thf, g) = apply_fence_orc11(AcqRel, &s.s_global_sc, &ld.thread)?;
        s.s_global_sc = g;
        let st = apply_atomic_store_orc11(
            tid,
            Relaxed,
            next,
            0,
            1,
            &t_init(),
            &t_step1(),
            &b_val(1),
            &s,
            &thf,
        )
        .ok_or(unsup)??;
        (s.mem, s.conc_extras, s.s_global_sc) = (st.mem, st.extras, st.s_global_sc);
    }
    // T3: load(z, Relaxed) = 1; fence(AcqRel); non-atomic read of `data`.
    let ld =
        apply_atomic_load_orc11(3, Relaxed, LOC_Z, 0, 1, 1, &s, &th(&s0, 3)).ok_or(unsup)??;
    vals.push(single_byte(&ld.bytes).ok_or(unsup)?);
    (s.conc_extras, s.s_global_sc) = (ld.extras, ld.s_global_sc);
    let (th3f, _) = apply_fence_orc11(AcqRel, &s.s_global_sc, &ld.thread)?;
    apply_na_read_range(3, &th3f.hb_clocks.hb_cur, 0, 1, &get_extra(&s.conc_extras, DATA))?;
    let alloc = lookup_live_alloc_range(&s.mem, DATA, 0, 1).ok_or(FaultKind::Undefined)?;
    let d = single_byte(&alloc.bytes).ok_or(FaultKind::Undefined)?;
    Ok((vals[0], vals[1], vals[2], d))
}

#[test]
fn lean_p4_acqrel_fence_sync_chain_allowed() {
    assert_eq!(run_p4_acqrel_sync_chain(), Ok((1, 1, 1, 42)));
}

/// Negative control for the sync chain: without the fences, `T3`'s read of
/// `data` races with `T0`'s write.
#[test]
fn sync_chain_without_fences_races() {
    let s0 = LitmusState::init(4, 4).unwrap().conc;
    let ex = apply_na_write_range(
        0,
        &s0.threads[0].hb_clocks.hb_cur,
        0,
        1,
        &get_extra(&s0.conc_extras, 4),
    )
    .unwrap();
    assert_eq!(
        apply_na_read_range(3, &s0.threads[3].hb_clocks.hb_cur, 0, 1, &ex),
        Err(FaultKind::Undefined)
    );
}

fn prog_2plus2w_rmw_rlx() -> Vec<Vec<LitmusInstr>> {
    vec![
        vec![store(Relaxed, LOC_X, 1), swap(Relaxed, LOC_Y, 2, 0), load(Relaxed, LOC_X, 1)],
        vec![store(Relaxed, LOC_Y, 1), swap(Relaxed, LOC_X, 2, 0), load(Relaxed, LOC_Y, 1)],
    ]
}

#[test]
fn lean_two_plus_two_w_rmw_rlx_interior_allowed() {
    let s = run(
        &prog_2plus2w_rmw_rlx(),
        2,
        2,
        &[
            (0, sel(0, t_step1(), t_step2())),
            (1, sel(0, t_step1(), t_step2())),
            (1, sel(0, DenseTime::Bot, t_step_mid1())),
            (0, sel(0, DenseTime::Bot, t_step_mid1())),
            (0, rd(1)),
            (1, rd(1)),
        ],
    );
    regs(&s, &[((0, 0), 0), ((0, 1), 1), ((1, 0), 0), ((1, 1), 1)]);
}

fn prog_sb(ord: AtomicOrdering) -> Vec<Vec<LitmusInstr>> {
    vec![
        vec![store(ord, LOC_X, 1), load(ord, LOC_Y, 0)],
        vec![store(ord, LOC_Y, 1), load(ord, LOC_X, 0)],
    ]
}

#[test]
fn lean_sb_rlx_allowed() {
    let s = run(&prog_sb(Relaxed), 2, 2, &[(0, wr1()), (1, wr1()), (0, rd(0)), (1, rd(0))]);
    regs(&s, &[((0, 0), 0), ((1, 0), 0)]);
}

fn prog_mp(ord_w: AtomicOrdering, ord_r: AtomicOrdering) -> Vec<Vec<LitmusInstr>> {
    vec![
        vec![store(Relaxed, LOC_X, 1), store(ord_w, LOC_Y, 1)],
        vec![load(ord_r, LOC_Y, 0), load(Relaxed, LOC_X, 1)],
    ]
}

#[test]
fn lean_mp_rlx_allowed() {
    let s =
        run(&prog_mp(Relaxed, Relaxed), 2, 2, &[(0, wr1()), (0, wr1()), (1, rd(1)), (1, rd(0))]);
    regs(&s, &[((1, 0), 1), ((1, 1), 0)]);
}

/// Under `Release`/`Acquire` the same trace stops where the stale read of
/// `x` is rejected (no successor), matching `mp_rel_acq_forbidden`.
#[test]
fn mp_rel_acq_stale_read_has_no_successor() {
    let prog = prog_mp(Release, Acquire);
    let s0 = LitmusState::init(2, 2).unwrap();
    let s = run_litmus_trace(&prog, &s0, &[(0, wr1()), (0, wr1()), (1, rd(1))]).unwrap();
    assert!(litmus_step(&prog, &s, 1, &rd(0)).is_none());
    assert!(litmus_step(&prog, &s, 1, &rd(1)).is_some());
}

// ---- Section 6: fail-closed `SeqCst` gate canaries ----

fn prog_mp_sc_data_rlx_flag() -> Vec<Vec<LitmusInstr>> {
    vec![
        vec![store(SeqCst, LOC_X, 1), store(Relaxed, LOC_Y, 1)],
        vec![load(Relaxed, LOC_Y, 0), load(SeqCst, LOC_X, 1)],
    ]
}

#[test]
fn lean_mp_sc_data_rlx_flag_stale_sc_load_faults() {
    let s = run(&prog_mp_sc_data_rlx_flag(), 2, 2, &[(0, wr1()), (0, wr1()), (1, rd(1))]);
    regs(&s, &[((1, 0), 1)]);
    assert_eq!(core_load(&s, 1, SeqCst, LOC_X, 0), None);
    assert_eq!(gated_load(&s, 1, SeqCst, LOC_X, 0), Some(Err(FaultKind::Unsupported)));
}

#[test]
fn lean_mp_sc_data_rlx_flag_fresh_allowed() {
    let s =
        run(&prog_mp_sc_data_rlx_flag(), 2, 2, &[(0, wr1()), (0, wr1()), (1, rd(1)), (1, rd(1))]);
    regs(&s, &[((1, 0), 1), ((1, 1), 1)]);
}

fn prog_iriw(ord_w: AtomicOrdering) -> Vec<Vec<LitmusInstr>> {
    vec![
        vec![store(ord_w, LOC_X, 1)],
        vec![store(ord_w, LOC_Y, 1)],
        vec![load(SeqCst, LOC_X, 0), load(SeqCst, LOC_Y, 1)],
        vec![load(SeqCst, LOC_Y, 0), load(SeqCst, LOC_X, 1)],
    ]
}

#[test]
fn lean_iriw_rlx_writes_sc_reads_stale_sc_load_faults() {
    let s = run(
        &prog_iriw(Relaxed),
        4,
        2,
        &[(0, wr1()), (1, wr1()), (2, rd(1)), (2, rd(0)), (3, rd(1))],
    );
    regs(&s, &[((2, 0), 1), ((2, 1), 0), ((3, 0), 1)]);
    assert_eq!(core_load(&s, 3, SeqCst, LOC_X, 0), None);
    assert_eq!(gated_load(&s, 3, SeqCst, LOC_X, 0), Some(Err(FaultKind::Unsupported)));
}

#[test]
fn lean_sb_sc_stale_sc_load_rejects_without_fault() {
    let s = run(&prog_sb(SeqCst), 2, 2, &[(0, wr1()), (1, wr1())]);
    assert_eq!(gated_load(&s, 0, SeqCst, LOC_Y, 0), None);
}

#[test]
fn lean_sb_rlx_sc_fence_raised_view_faults() {
    let prog = vec![
        vec![store(Relaxed, LOC_X, 1), fence(SeqCst), load(Relaxed, LOC_Y, 0)],
        vec![store(Relaxed, LOC_Y, 1), fence(SeqCst), load(Relaxed, LOC_X, 0)],
    ];
    let step = ConcThreadAction::StepNormal;
    let s = run(&prog, 2, 2, &[(0, wr1()), (0, step.clone()), (1, wr1()), (1, step)]);
    assert!(s.conc.threads[1].sc_fenced);
    assert_eq!(gated_load(&s, 1, Relaxed, LOC_X, 0), Some(Err(FaultKind::Unsupported)));
    assert_eq!(gated_load(&s, 1, Relaxed, LOC_X, 1), Some(Err(FaultKind::Unsupported)));
}

#[test]
fn lean_rlx_chain_sc_fence_stale_load_faults() {
    let prog = vec![
        vec![store(Relaxed, LOC_Z, 1), fence(SeqCst), store(Relaxed, LOC_X, 1)],
        vec![load(Relaxed, LOC_X, 0), store(Relaxed, LOC_Y, 1)],
        vec![load(Relaxed, LOC_Y, 0), fence(SeqCst), load(Relaxed, LOC_Z, 1)],
    ];
    let step = ConcThreadAction::StepNormal;
    let s = run(
        &prog,
        3,
        3,
        &[(0, wr1()), (0, step.clone()), (0, wr1()), (1, rd(1)), (1, wr1()), (2, rd(1)), (2, step)],
    );
    regs(&s, &[((1, 0), 1), ((2, 0), 1)]);
    assert_eq!(core_load(&s, 2, Relaxed, LOC_Z, 0), None);
    assert_eq!(gated_load(&s, 2, Relaxed, LOC_Z, 0), Some(Err(FaultKind::Unsupported)));
}

/// The gate is the identity on all-`SeqCst` programs: after both `SeqCst`
/// stores of `SB+sc`, every enabled load succeeds and none faults.
#[test]
fn gate_is_identity_without_mixed_accesses() {
    let s = run(&prog_sb(SeqCst), 2, 2, &[(0, wr1()), (1, wr1())]);
    assert!(!s.conc.threads.iter().any(|th| th.sc_mixed || th.sc_fenced));
    for tid in 0..2 {
        for aid in [LOC_X, LOC_Y] {
            for i in 0..3 {
                assert!(!matches!(gated_load(&s, tid, SeqCst, aid, i), Some(Err(_))));
            }
        }
    }
}

// ---- Bounded exploration of section 5's forbidden outcomes ----

/// Whether some reachable state (under the bounded choices) satisfies `p`.
fn reachable(
    prog: &[Vec<LitmusInstr>],
    threads: usize,
    locs: u64,
    p: impl Fn(&LitmusState) -> bool,
) -> bool {
    let s0 = LitmusState::init(threads, locs).unwrap();
    !explore(prog, &s0, &mut |s| !p(s))
}

fn has_regs(s: &LitmusState, want: &[((usize, usize), u8)]) -> bool {
    want.iter().all(|((tid, r), v)| s.reg(*tid, *r) == Some(*v))
}

#[test]
fn bounded_sb() {
    let weak = |s: &LitmusState| has_regs(s, &[((0, 0), 0), ((1, 0), 0)]);
    assert!(reachable(&prog_sb(Relaxed), 2, 2, weak));
    assert!(!reachable(&prog_sb(SeqCst), 2, 2, weak));
}

#[test]
fn bounded_mp() {
    let weak = |s: &LitmusState| has_regs(s, &[((1, 0), 1), ((1, 1), 0)]);
    assert!(reachable(&prog_mp(Relaxed, Relaxed), 2, 2, weak));
    assert!(!reachable(&prog_mp(Release, Acquire), 2, 2, weak));
    assert!(!reachable(&prog_mp(SeqCst, SeqCst), 2, 2, weak));
}

#[test]
fn bounded_wrc() {
    let prog = |w, r| {
        vec![
            vec![store(Relaxed, LOC_X, 1)],
            vec![load(r, LOC_X, 0), store(w, LOC_Y, 1)],
            vec![load(r, LOC_Y, 0), load(Relaxed, LOC_X, 1)],
        ]
    };
    let weak = |s: &LitmusState| has_regs(s, &[((1, 0), 1), ((2, 0), 1), ((2, 1), 0)]);
    assert!(reachable(&prog(Relaxed, Relaxed), 3, 2, weak));
    assert!(!reachable(&prog(Release, Acquire), 3, 2, weak));
    assert!(!reachable(&prog(SeqCst, SeqCst), 3, 2, weak));
}

#[test]
fn bounded_lb_rlx() {
    let prog = vec![
        vec![load(Relaxed, LOC_X, 0), store(Relaxed, LOC_Y, 1)],
        vec![load(Relaxed, LOC_Y, 0), store(Relaxed, LOC_X, 1)],
    ];
    assert!(!reachable(&prog, 2, 2, |s| has_regs(s, &[((0, 0), 1), ((1, 0), 1)])));
    // Each load alone can still read the other thread's store.
    assert!(reachable(&prog, 2, 2, |s| has_regs(s, &[((0, 0), 1)])));
}

#[test]
fn bounded_rwc() {
    let weak = |s: &LitmusState| has_regs(s, &[((1, 0), 1), ((1, 1), 0), ((2, 0), 0)]);
    assert!(reachable(&prog_rwc_sc_acq(), 3, 2, weak));
    let prog_rwc_sc = vec![
        vec![store(SeqCst, LOC_X, 1)],
        vec![load(SeqCst, LOC_X, 0), load(SeqCst, LOC_Y, 1)],
        vec![store(SeqCst, LOC_Y, 1), load(SeqCst, LOC_X, 0)],
    ];
    assert!(!reachable(&prog_rwc_sc, 3, 2, weak));
}

#[test]
fn bounded_iriw() {
    let weak = |s: &LitmusState| has_regs(s, &[((2, 0), 1), ((2, 1), 0), ((3, 0), 1), ((3, 1), 0)]);
    assert!(!reachable(&prog_iriw(SeqCst), 4, 2, weak));
    assert!(!reachable(&prog_iriw(Relaxed), 4, 2, weak));
    assert!(reachable(&prog_p4_acqrel_fence_iriw(), 4, 2, weak));
    let prog_iriw_sc_fence = vec![
        vec![store(Relaxed, LOC_X, 1)],
        vec![store(Relaxed, LOC_Y, 1)],
        vec![load(Relaxed, LOC_X, 0), fence(SeqCst), load(Relaxed, LOC_Y, 1)],
        vec![load(Relaxed, LOC_Y, 0), fence(SeqCst), load(Relaxed, LOC_X, 1)],
    ];
    assert!(!reachable(&prog_iriw_sc_fence, 4, 2, weak));
}

#[test]
fn bounded_2plus2w() {
    let prog = |rmw: bool| {
        let second = |aid| if rmw { swap(SeqCst, aid, 2, 0) } else { store(SeqCst, aid, 2) };
        vec![
            vec![store(SeqCst, LOC_X, 1), second(LOC_Y)],
            vec![store(SeqCst, LOC_Y, 1), second(LOC_X)],
        ]
    };
    // `2 <mo 1` on location `aid`.
    let two_before_one = |s: &LitmusState, aid| {
        let msgs = s.pool_msgs(aid);
        msgs.iter().any(|m1| {
            msg_val(m1) == Some(1)
                && msgs.iter().any(|m2| msg_val(m2) == Some(2) && m2.to_ts.lt(&m1.to_ts))
        })
    };
    let cyclic = |s: &LitmusState| two_before_one(s, LOC_X) && two_before_one(s, LOC_Y);
    assert!(!reachable(&prog(false), 2, 2, cyclic));
    assert!(!reachable(&prog(true), 2, 2, cyclic));
    // Each half of the cycle alone is reachable for plain stores.
    assert!(reachable(&prog(false), 2, 2, |s| two_before_one(s, LOC_X)));
}
