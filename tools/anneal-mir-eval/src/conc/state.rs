// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Concurrent machine state and scheduler choices, mirroring section 4 of
//! `Trusted.Concurrency` (`FutexSlot`, `ConcThreadStatus`, `ConcThreadState`,
//! `ConcurrentState`, `ConcThreadAction`, `ConcChoice`).
//!
//! The state is generic over the per-thread frame type `F` and the terminal
//! output type `O`, so the same machine runs MIR frames and the frame-less
//! litmus programs of [`super::litmus`].

use alloc::{collections::BTreeMap, vec::Vec};

use serde::{Deserialize, Serialize};

use super::{
    clocks::{
        AllocAddr, AllocId, ConcExtras, HbClock, MoView, ThreadClockSet, ThreadId, hb_tick,
        sync_extras_with_mem,
    },
    time::DenseTime,
};
use crate::{
    memory::{Allocation, CallerMemory, MemoryState, valid_caller_memory},
    value::FaultKind,
};

/// Per-futex synchronization slot (`FutexSlot`): the views published by the
/// most recent `futex_wake` on its address, and the FIFO waiter queue.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct FutexSlot {
    pub mo_view: MoView,
    pub hb_clock: HbClock,
    pub waiters: Vec<ThreadId>,
}

/// Futex slots keyed by futex word address. Lean's association list keeps
/// keys unique (`setFutexSlot` replaces in place), so a map is equivalent.
pub type FutexTable = BTreeMap<AllocAddr, FutexSlot>;

/// `getFutexSlot` (absent entries are empty).
pub fn get_futex_slot(table: &FutexTable, addr: AllocAddr) -> FutexSlot {
    table.get(&addr).cloned().unwrap_or_default()
}

/// `setFutexSlot`.
pub fn set_futex_slot(table: &FutexTable, addr: AllocAddr, slot: FutexSlot) -> FutexTable {
    let mut out = table.clone();
    out.insert(addr, slot);
    out
}

/// Thread status (`ConcThreadStatus`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConcThreadStatus<O> {
    Active,
    /// Blocked in `futex_wait` on the futex word at this address.
    Waiting(AllocAddr),
    Finished(O),
}

/// Per-thread machine state (`ConcThreadState`).
///
/// `sc_mixed` and `sc_fenced` are the monotone flags read by the fail-closed
/// `SeqCst` gate ([`super::orc11::sc_gate`]). `wait_episode_depth` is ghost
/// bookkeeping that no transition or fault depends on.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ConcThreadState<F, O> {
    pub tid: ThreadId,
    pub frames: Vec<F>,
    pub mo_cur: MoView,
    pub mo_acq: MoView,
    pub mo_rel: MoView,
    pub s_hb_cur: MoView,
    pub s_hb_acq: MoView,
    pub s_hb_rel: MoView,
    pub hb_clocks: ThreadClockSet,
    pub status: ConcThreadStatus<O>,
    pub sc_mixed: bool,
    pub sc_fenced: bool,
    pub wait_episode_depth: Option<usize>,
}

impl<F, O> ConcThreadState<F, O> {
    /// `initConcThreadState`.
    pub fn init(tid: ThreadId, frames: Vec<F>) -> Self {
        Self {
            tid,
            frames,
            mo_cur: MoView::new(),
            mo_acq: MoView::new(),
            mo_rel: MoView::new(),
            s_hb_cur: MoView::new(),
            s_hb_acq: MoView::new(),
            s_hb_rel: MoView::new(),
            hb_clocks: ThreadClockSet::init(tid),
            status: ConcThreadStatus::Active,
            sc_mixed: false,
            sc_fenced: false,
            wait_episode_depth: None,
        }
    }

    /// `tickThreadHb`: advance this thread's own clock entry.
    pub fn tick_hb(mut self) -> Self {
        self.hb_clocks.hb_cur = hb_tick(&self.hb_clocks.hb_cur, self.tid);
        self
    }
}

/// Multi-thread weak-memory state (`ConcurrentState`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ConcurrentState<F, O> {
    pub mem: MemoryState,
    pub caller_mem: CallerMemory,
    pub conc_extras: ConcExtras,
    pub threads: Vec<ConcThreadState<F, O>>,
    pub s_global_sc: MoView,
    pub futex_table: FutexTable,
}

impl<F, O> ConcurrentState<F, O> {
    /// `initConcStateCore`: shared caller memory plus one frame stack per
    /// thread. Fails with `Unsupported` on invalid caller memory or zero
    /// threads (as Lean does), and also when an allocation id would overflow
    /// the host `next_alloc_id` (where Lean's `Nat` cannot overflow).
    pub fn init_core(cm: &CallerMemory, thread_frames: Vec<Vec<F>>) -> Result<Self, FaultKind> {
        if !valid_caller_memory(cm) || thread_frames.is_empty() {
            return Err(FaultKind::Unsupported);
        }
        let mem = MemoryState::entry_memory_with_caller(cm).map_err(|_| FaultKind::Unsupported)?;
        let conc_extras = sync_extras_with_mem(&mem, &ConcExtras::new());
        let threads = thread_frames
            .into_iter()
            .enumerate()
            .map(|(tid, frames)| ConcThreadState::init(tid, frames))
            .collect();
        Ok(Self {
            mem,
            caller_mem: cm.clone(),
            conc_extras,
            threads,
            s_global_sc: MoView::new(),
            futex_table: FutexTable::new(),
        })
    }

    /// Thread `tid` (`listGet? s.threads tid`).
    pub fn thread(&self, tid: ThreadId) -> Option<&ConcThreadState<F, O>> {
        self.threads.get(tid)
    }

    /// `listSet s.threads tid th` (a no-op when out of bounds).
    pub fn set_thread(&mut self, tid: ThreadId, th: ConcThreadState<F, O>) {
        if let Some(slot) = self.threads.get_mut(tid) {
            *slot = th;
        }
    }

    /// Whether every thread is `Finished` (`allFinishedB`).
    pub fn all_finished(&self) -> bool {
        self.threads.iter().all(|th| matches!(th.status, ConcThreadStatus::Finished(_)))
    }
}

/// `lookupLiveAllocRange`: the first allocation with id `aid`, if it is live
/// and `[off, off + sz)` is in bounds.
pub fn lookup_live_alloc_range(
    m: &MemoryState,
    aid: AllocId,
    off: u64,
    sz: u64,
) -> Option<&Allocation> {
    let alloc = m.allocations.iter().find(|a| a.alloc_id == aid)?;
    (alloc.live && MemoryState::is_in_bounds(alloc, off, sz)).then_some(alloc)
}

/// Nondeterministic thread action (`ConcThreadAction`).
///
/// `AtomicSelect` carries every choice an atomic access can make: the index
/// of the message a read selects, the timestamp interval a write occupies,
/// and whether a weak compare-exchange fails spuriously. Each transition
/// reads only the fields it needs.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConcThreadAction {
    StepNormal,
    AtomicSelect { msg_idx: usize, from_ts: DenseTime, to_ts: DenseTime, spurious_fail: bool },
}

/// Scheduler choice (`ConcChoice`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ConcChoice {
    pub tid: ThreadId,
    pub action: ConcThreadAction,
}

/// Result of one step (`Trusted.MirModel.StepResult`).
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum StepResult<S, O> {
    Step(S),
    Done(O),
    Fault(FaultKind),
}
