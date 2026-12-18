// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Direct litmus machine over the gated `ORC11` + `Op-SC2'` transitions,
//! mirroring `Anneal.WeakMem.OpSc2Litmus` (`LitmusInstr`, `LitmusState`,
//! `initLitmusState`, `litmusStep`, `runLitmusTrace`).
//!
//! Each location is a live one-byte allocation initialized to `0`, and each
//! instruction accesses offset `0` with size `1`. A transition that faults or
//! is not enabled has no successor, as in Lean; the gate canaries call the
//! gated transitions directly on the reached state to observe the fault.
//!
//! This module also offers [`explore`], a bounded enumeration of schedules,
//! messages, and a finite set of candidate timestamps, used to test that the
//! outcomes the Lean module proves forbidden (over all timestamps) are not
//! reached and that allowed outcomes are.

use alloc::{collections::BTreeMap, vec, vec::Vec};

use super::{
    clocks::{AllocId, AtomicMsgInterval, MoView, ThreadId, get_extra, sync_extras_with_mem},
    orc11::{
        AtomicOrdering, LoadOk, RmwOk, StoreOk, apply_atomic_load_gated, apply_atomic_rmw_gated,
        apply_atomic_store_gated, apply_fence_orc11,
    },
    state::{ConcThreadAction, ConcThreadState, ConcurrentState, FutexTable},
    time::DenseTime,
};
use crate::{
    ir::Mutability,
    memory::{Allocation, CallerMemory, MemoryState},
    value::{AllocByte, FaultKind},
};

/// One litmus instruction (`LitmusInstr`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LitmusInstr {
    /// `r[reg] := load(aid, ord)`.
    Load { ord: AtomicOrdering, aid: AllocId, reg: usize },
    /// `store(aid, val, ord)`.
    Store { ord: AtomicOrdering, aid: AllocId, val: u8 },
    /// `r[reg] := swap(aid, val, ord)`.
    RmwSwap { ord: AtomicOrdering, aid: AllocId, val: u8, reg: usize },
    /// `fence(ord)`.
    Fence { ord: AtomicOrdering },
}

/// Concurrent state of a litmus run: frame-less threads.
pub type LitmusConc = ConcurrentState<(), ()>;

/// Litmus execution state (`LitmusState`).
#[derive(Clone, Debug)]
pub struct LitmusState {
    pub conc: LitmusConc,
    pub pcs: Vec<usize>,
    /// Per-thread registers. Lean's `regSet` keeps keys unique, so a map is
    /// equivalent to its association list.
    pub regs: Vec<BTreeMap<usize, u8>>,
}

/// `bVal n`: one initialized byte without provenance.
pub fn b_val(n: u8) -> Vec<AllocByte> {
    vec![AllocByte::Init { byte: n, prov: None }]
}

impl LitmusState {
    /// `initLitmusState`: locations `1 ..= n_locs`, `n_threads` threads.
    pub fn init(n_threads: usize, n_locs: u64) -> Result<Self, FaultKind> {
        let allocations = (1..=n_locs)
            .map(|alloc_id| Allocation {
                alloc_id,
                align_log2: 0,
                mutability: Mutability::Mut,
                bytes: b_val(0),
                live: true,
            })
            .collect();
        let cm = CallerMemory { allocations };
        let mem = MemoryState::entry_memory_with_caller(&cm).map_err(|_| FaultKind::Unsupported)?;
        let conc_extras = sync_extras_with_mem(&mem, &BTreeMap::new());
        Ok(Self {
            conc: ConcurrentState {
                mem,
                caller_mem: cm,
                conc_extras,
                threads: (0..n_threads).map(|tid| ConcThreadState::init(tid, Vec::new())).collect(),
                s_global_sc: MoView::new(),
                futex_table: FutexTable::new(),
            },
            pcs: vec![0; n_threads],
            regs: vec![BTreeMap::new(); n_threads],
        })
    }

    /// `getPc`.
    pub fn pc(&self, tid: ThreadId) -> usize {
        self.pcs.get(tid).copied().unwrap_or(0)
    }

    /// `getReg`.
    pub fn reg(&self, tid: ThreadId, r: usize) -> Option<u8> {
        self.regs.get(tid)?.get(&r).copied()
    }

    /// `poolMsgsOf`: the message pool of location `aid`, or the initial
    /// message when no pool has been created yet.
    pub fn pool_msgs(&self, aid: AllocId) -> Vec<AtomicMsgInterval> {
        match get_extra(&self.conc.conc_extras, aid).find_pool(0, 1) {
            Some(p) => p.msgs.clone(),
            None => vec![init_zero_msg()],
        }
    }

    fn advance(
        &self,
        tid: ThreadId,
        conc: LitmusConc,
        reg_write: Option<(usize, u8)>,
    ) -> LitmusState {
        let mut next = LitmusState { conc, pcs: self.pcs.clone(), regs: self.regs.clone() };
        next.pcs[tid] += 1;
        if let Some((r, v)) = reg_write {
            next.regs[tid].insert(r, v);
        }
        next
    }
}

/// `initZeroMsg`: `(bot, tInit]` holding `0`.
pub fn init_zero_msg() -> AtomicMsgInterval {
    AtomicMsgInterval {
        from_ts: DenseTime::Bot,
        to_ts: t_init(),
        bytes: b_val(0),
        rel_mo_view: MoView::new(),
        rel_hb_clock: Vec::new(),
        s_rel: MoView::new(),
    }
}

/// `tInit` (`.pos .mid`), the timestamp of every seeded initial message.
pub fn t_init() -> DenseTime {
    DenseTime::Pos(super::time::PosDyadic::Mid)
}

/// `msgVal`: the value of a one-byte message.
pub fn msg_val(m: &AtomicMsgInterval) -> Option<u8> {
    match m.bytes.as_slice() {
        [AllocByte::Init { byte, .. }] => Some(*byte),
        _ => None,
    }
}

fn single_byte(bytes: &[AllocByte]) -> Option<u8> {
    match bytes {
        [AllocByte::Init { byte, .. }] => Some(*byte),
        _ => None,
    }
}

/// `litmusStep`: one step of thread `tid` under `act`, or `None` when the
/// instruction is not enabled under `act`, faults, or the thread is done.
pub fn litmus_step(
    prog: &[Vec<LitmusInstr>],
    s: &LitmusState,
    tid: ThreadId,
    act: &ConcThreadAction,
) -> Option<LitmusState> {
    let instrs = prog.get(tid)?;
    let pc = *s.pcs.get(tid)?;
    let th = s.conc.threads.get(tid)?;
    s.regs.get(tid)?;
    let instr = instrs.get(pc)?;
    let mut conc = s.conc.clone();
    match (*instr, act) {
        (LitmusInstr::Load { ord, aid, reg }, ConcThreadAction::AtomicSelect { msg_idx, .. }) => {
            let LoadOk { bytes, extras, thread, s_global_sc } =
                apply_atomic_load_gated(tid, ord, aid, 0, 1, *msg_idx, &s.conc, th)?.ok()?;
            let v = single_byte(&bytes)?;
            conc.conc_extras = extras;
            conc.threads[tid] = thread.tick_hb();
            conc.s_global_sc = s_global_sc;
            Some(s.advance(tid, conc, Some((reg, v))))
        }
        (
            LitmusInstr::Store { ord, aid, val },
            ConcThreadAction::AtomicSelect { from_ts, to_ts, .. },
        ) => {
            let StoreOk { mem, extras, thread, s_global_sc } = apply_atomic_store_gated(
                tid,
                ord,
                aid,
                0,
                1,
                from_ts,
                to_ts,
                &b_val(val),
                &s.conc,
                th,
            )?
            .ok()?;
            conc.mem = mem;
            conc.conc_extras = extras;
            conc.threads[tid] = thread.tick_hb();
            conc.s_global_sc = s_global_sc;
            Some(s.advance(tid, conc, None))
        }
        (
            LitmusInstr::RmwSwap { ord, aid, val, reg },
            ConcThreadAction::AtomicSelect { msg_idx, to_ts, .. },
        ) => {
            let next = b_val(val);
            let RmwOk { old_bytes, mem, extras, thread, s_global_sc } = apply_atomic_rmw_gated(
                tid,
                ord,
                aid,
                0,
                1,
                *msg_idx,
                to_ts,
                &|_| Ok(next.clone()),
                &s.conc,
                th,
            )?
            .ok()?;
            let old = single_byte(&old_bytes)?;
            conc.mem = mem;
            conc.conc_extras = extras;
            conc.threads[tid] = thread.tick_hb();
            conc.s_global_sc = s_global_sc;
            Some(s.advance(tid, conc, Some((reg, old))))
        }
        (LitmusInstr::Fence { ord }, ConcThreadAction::StepNormal) => {
            let (thread, s_global_sc) = apply_fence_orc11(ord, &s.conc.s_global_sc, th).ok()?;
            conc.threads[tid] = thread.tick_hb();
            conc.s_global_sc = s_global_sc;
            Some(s.advance(tid, conc, None))
        }
        _ => None,
    }
}

/// `runLitmusTrace`.
pub fn run_litmus_trace(
    prog: &[Vec<LitmusInstr>],
    s: &LitmusState,
    trace: &[(ThreadId, ConcThreadAction)],
) -> Option<LitmusState> {
    let mut cur = s.clone();
    for (tid, act) in trace {
        cur = litmus_step(prog, &cur, *tid, act)?;
    }
    Some(cur)
}

/// Candidate `(from_ts, to_ts]` intervals for a store into `msgs`: in each
/// gap above a message (and above the maximal message), one interval adjacent
/// to the message below and one that leaves room on both sides.
fn store_candidates(msgs: &[AtomicMsgInterval]) -> Vec<(DenseTime, DenseTime)> {
    let mut out = Vec::new();
    for m in msgs {
        let lo = &m.to_ts;
        // The lowest `from_ts` above `lo` among the other messages.
        let hi = msgs.iter().map(|n| &n.from_ts).filter(|f| lo.le(f)).fold(
            None::<&DenseTime>,
            |acc, f| match acc {
                Some(a) if a.lt(f) => Some(a),
                _ => Some(f),
            },
        );
        let (x, y) = match hi {
            Some(hi) if lo.lt(hi) => {
                let x = lo.between(hi);
                let y = x.between(hi);
                (x, y)
            }
            Some(_) => continue,
            None => {
                let x = lo.step_right();
                let y = x.step_right();
                (x, y)
            }
        };
        out.push((lo.clone(), x.clone()));
        out.push((x, y));
    }
    out
}

/// Candidate actions for the next instruction of `tid`.
fn candidate_actions(s: &LitmusState, instr: &LitmusInstr) -> Vec<ConcThreadAction> {
    let select = |msg_idx, from_ts, to_ts| ConcThreadAction::AtomicSelect {
        msg_idx,
        from_ts,
        to_ts,
        spurious_fail: false,
    };
    match *instr {
        LitmusInstr::Load { aid, .. } => {
            (0..s.pool_msgs(aid).len()).map(|i| select(i, DenseTime::Bot, DenseTime::Bot)).collect()
        }
        LitmusInstr::Store { aid, .. } => store_candidates(&s.pool_msgs(aid))
            .into_iter()
            .map(|(from, to)| select(0, from, to))
            .collect(),
        LitmusInstr::RmwSwap { aid, .. } => {
            let msgs = s.pool_msgs(aid);
            let mut out = Vec::new();
            for (i, m) in msgs.iter().enumerate() {
                for (from, to) in store_candidates(&msgs) {
                    if from == m.to_ts {
                        let inner = from.between(&to);
                        out.push(select(i, DenseTime::Bot, inner));
                        out.push(select(i, DenseTime::Bot, to));
                    }
                }
            }
            out
        }
        LitmusInstr::Fence { .. } => vec![ConcThreadAction::StepNormal],
    }
}

/// Bounded exploration: run every schedule of `prog` from `s0`, choosing for
/// each atomic access every message and the candidate timestamps of
/// `store_candidates`, and call `visit` on every reached state (including
/// `s0`). Stops early and returns `false` as soon as `visit` returns `false`.
///
/// This enumerates a finite subset of the machine's choices (timestamps are
/// a dense order), so it is a bounded search, not a proof.
pub fn explore(
    prog: &[Vec<LitmusInstr>],
    s0: &LitmusState,
    visit: &mut dyn FnMut(&LitmusState) -> bool,
) -> bool {
    if !visit(s0) {
        return false;
    }
    for (tid, instrs) in prog.iter().enumerate() {
        let Some(instr) = instrs.get(s0.pc(tid)) else { continue };
        for act in candidate_actions(s0, instr) {
            let Some(next) = litmus_step(prog, s0, tid, &act) else { continue };
            if !explore(prog, &next, visit) {
                return false;
            }
        }
    }
    true
}

#[cfg(test)]
mod tests;
