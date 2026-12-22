// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `ORC11` + `Op-SC2'` atomic transitions and the fail-closed `SeqCst` gate,
//! mirroring section 4 of `Trusted.Concurrency` (`applyFenceOrc11` through
//! `applyAtomicCasGated`).
//!
//! Every transition returns `Option<Result<_, FaultKind>>` exactly as Lean
//! returns `Option (Except FaultKind _)`: `None` means the selected message or
//! timestamp is not an enabled choice, `Some(Err(_))` is a fault, and
//! `Some(Ok(_))` is a successful transition.
//!
//! The gate ([`sc_gate`]) is the current fail-closed rule: once any thread has
//! executed a non-`SeqCst` atomic access, a rejection that only a `SeqCst`
//! bound causes, or any atomic access after a view-raising `SeqCst` fence,
//! faults with `Unsupported` instead of being dropped. This module encodes
//! no replacement for that rule.

use alloc::vec::Vec;

use serde::{Deserialize, Serialize};

use super::{
    clocks::{
        AllocAddr, AllocConcExtra, AllocId, AtomicMsgInterval, AtomicPoolEntry, ConcExtras, MoView,
        ThreadId, apply_atomic_read_range, apply_atomic_write_range, disjoint_from_pool, get_extra,
        hb_join, max_pool_to_ts, mo_view_get, mo_view_join, mo_view_le, mo_view_set,
        prepare_atomic_pool, set_extra, update_alloc_bytes,
    },
    state::{ConcThreadState, ConcurrentState, lookup_live_alloc_range},
    time::DenseTime,
};
use crate::{
    memory::MemoryState,
    value::{AllocByte, FaultKind},
};

/// Memory ordering (`Trusted.MirAst.AtomicOrdering`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AtomicOrdering {
    Relaxed,
    Release,
    Acquire,
    AcqRel,
    SeqCst,
}

impl AtomicOrdering {
    fn is_sc(self) -> bool {
        self == Self::SeqCst
    }
}

/// Successful atomic load: the bytes read and the post-state pieces.
#[derive(Clone, Debug)]
pub struct LoadOk<F, O> {
    pub bytes: Vec<AllocByte>,
    pub extras: ConcExtras,
    pub thread: ConcThreadState<F, O>,
    pub s_global_sc: MoView,
}

/// Successful atomic store.
#[derive(Clone, Debug)]
pub struct StoreOk<F, O> {
    pub mem: MemoryState,
    pub extras: ConcExtras,
    pub thread: ConcThreadState<F, O>,
    pub s_global_sc: MoView,
}

/// Successful atomic RMW: the old bytes and the post-state pieces.
#[derive(Clone, Debug)]
pub struct RmwOk<F, O> {
    pub old_bytes: Vec<AllocByte>,
    pub mem: MemoryState,
    pub extras: ConcExtras,
    pub thread: ConcThreadState<F, O>,
    pub s_global_sc: MoView,
}

/// Successful compare-exchange (`succeeded` is whether it wrote).
#[derive(Clone, Debug)]
pub struct CasOk<F, O> {
    pub succeeded: bool,
    pub old_bytes: Vec<AllocByte>,
    pub mem: MemoryState,
    pub extras: ConcExtras,
    pub thread: ConcThreadState<F, O>,
    pub s_global_sc: MoView,
}

/// Transition result: `None` = not enabled, `Some(Err)` = fault.
pub type Transition<T> = Option<Result<T, FaultKind>>;

/// `applyFenceOrc11`: hardware fence; `Relaxed` is UB.
pub fn apply_fence_orc11<F: Clone, O: Clone>(
    ord: AtomicOrdering,
    s_global_sc: &MoView,
    th: &ConcThreadState<F, O>,
) -> Result<(ConcThreadState<F, O>, MoView), FaultKind> {
    let mut t = th.clone();
    match ord {
        AtomicOrdering::Relaxed => Err(FaultKind::Undefined),
        AtomicOrdering::Acquire => {
            t.mo_cur = mo_view_join(&th.mo_cur, &th.mo_acq);
            t.s_hb_cur = mo_view_join(&th.s_hb_cur, &th.s_hb_acq);
            t.hb_clocks.hb_cur = hb_join(&th.hb_clocks.hb_cur, &th.hb_clocks.hb_fence_acq);
            Ok((t, s_global_sc.clone()))
        }
        AtomicOrdering::Release => {
            t.mo_rel = th.mo_cur.clone();
            t.s_hb_rel = th.s_hb_cur.clone();
            t.hb_clocks.hb_fence_rel = th.hb_clocks.hb_cur.clone();
            Ok((t, s_global_sc.clone()))
        }
        AtomicOrdering::AcqRel => {
            let mc = mo_view_join(&th.mo_cur, &th.mo_acq);
            let sc = mo_view_join(&th.s_hb_cur, &th.s_hb_acq);
            let hc = hb_join(&th.hb_clocks.hb_cur, &th.hb_clocks.hb_fence_acq);
            t.mo_cur = mc.clone();
            t.mo_rel = mc;
            t.s_hb_cur = sc.clone();
            t.s_hb_rel = sc;
            t.hb_clocks.hb_cur = hc.clone();
            t.hb_clocks.hb_fence_rel = hc;
            Ok((t, s_global_sc.clone()))
        }
        AtomicOrdering::SeqCst => {
            let mc = mo_view_join(&th.mo_cur, &th.mo_acq);
            let g = mo_view_join(s_global_sc, &mc);
            let sc = mo_view_join(&mo_view_join(&th.s_hb_cur, &th.s_hb_acq), &g);
            let hc = hb_join(&th.hb_clocks.hb_cur, &th.hb_clocks.hb_fence_acq);
            t.mo_cur = g.clone();
            t.mo_rel = g.clone();
            t.s_hb_cur = sc.clone();
            t.s_hb_rel = sc;
            t.hb_clocks.hb_cur = hc.clone();
            t.hb_clocks.hb_fence_rel = hc;
            t.sc_fenced = th.sc_fenced || !mo_view_le(s_global_sc, &mc);
            Ok((t, g))
        }
    }
}

/// `applyCompilerFenceOrc11`: validates the ordering only.
pub fn apply_compiler_fence_orc11<F: Clone, O: Clone>(
    ord: AtomicOrdering,
    th: &ConcThreadState<F, O>,
) -> Result<ConcThreadState<F, O>, FaultKind> {
    match ord {
        AtomicOrdering::Relaxed => Err(FaultKind::Undefined),
        _ => Ok(th.clone()),
    }
}

/// `applyLoadViewUpdate`: view, clock, and `sGlobalSc` update after reading
/// `msg` at `addr`.
pub fn apply_load_view_update<F: Clone, O: Clone>(
    ord: AtomicOrdering,
    addr: AllocAddr,
    msg: &AtomicMsgInterval,
    s_global_sc: &MoView,
    th: &ConcThreadState<F, O>,
) -> (ConcThreadState<F, O>, MoView) {
    let is_sc = ord.is_sc();
    let reads_acq = ord == AtomicOrdering::Acquire || is_sc;
    let mo_cur0 = mo_view_set(&th.mo_cur, addr, &msg.to_ts);
    let mo_acq = mo_view_join(&th.mo_acq, &msg.rel_mo_view);
    let hb_acq = hb_join(&th.hb_clocks.hb_fence_acq, &msg.rel_hb_clock);
    let s_hb_acq = mo_view_join(&th.s_hb_acq, &msg.s_rel);
    let (mo_cur, hb_cur, s_hb_cur0) = if reads_acq {
        (
            mo_view_join(&mo_cur0, &msg.rel_mo_view),
            hb_join(&th.hb_clocks.hb_cur, &msg.rel_hb_clock),
            mo_view_join(&th.s_hb_cur, &msg.s_rel),
        )
    } else {
        (mo_cur0, th.hb_clocks.hb_cur.clone(), th.s_hb_cur.clone())
    };
    let s_hb_cur = if is_sc {
        mo_view_set(&mo_view_join(&s_hb_cur0, s_global_sc), addr, &msg.to_ts)
    } else {
        s_hb_cur0
    };
    let g = if is_sc { mo_view_set(s_global_sc, addr, &msg.to_ts) } else { s_global_sc.clone() };
    let mut t = th.clone();
    t.mo_cur = mo_cur;
    t.mo_acq = mo_acq;
    t.s_hb_cur = s_hb_cur;
    t.s_hb_acq = s_hb_acq;
    t.hb_clocks.hb_cur = hb_cur;
    t.hb_clocks.hb_fence_acq = hb_acq;
    t.sc_mixed = th.sc_mixed || !is_sc;
    (t, g)
}

/// `appendAtomicMsg`: append `new_msg` to `pool`, update the flat bytes when
/// it is modification-order maximal, and bump the high-water mark.
pub fn append_atomic_msg(
    aid: AllocId,
    off: u64,
    sz: u64,
    new_msg: AtomicMsgInterval,
    mem: &MemoryState,
    ex: &AllocConcExtra,
    pool: &AtomicPoolEntry,
) -> (MemoryState, AllocConcExtra) {
    let mem2 = if max_pool_to_ts(&pool.msgs).lt(&new_msg.to_ts) {
        update_alloc_bytes(mem, aid, off, &new_msg.bytes)
    } else {
        mem.clone()
    };
    let to_ts = new_msg.to_ts.clone();
    let mut pool2 = pool.clone();
    pool2.msgs.push(new_msg);
    let mut ex2 = ex.clone();
    ex2.set_pool(pool2);
    ex2.bump_high_water_range(off, sz, &to_ts);
    (mem2, ex2)
}

/// `commitAtomicStoreMsg`.
#[allow(clippy::too_many_arguments)]
pub fn commit_atomic_store_msg<F: Clone, O: Clone>(
    ord: AtomicOrdering,
    aid: AllocId,
    off: u64,
    sz: u64,
    from_ts: &DenseTime,
    to_ts: &DenseTime,
    new_bytes: &[AllocByte],
    mem: &MemoryState,
    ex: &AllocConcExtra,
    pool: &AtomicPoolEntry,
    s_global_sc: &MoView,
    th: &ConcThreadState<F, O>,
) -> (MemoryState, AllocConcExtra, ConcThreadState<F, O>, MoView) {
    let is_sc = ord.is_sc();
    let writes_rel = ord == AtomicOrdering::Release || is_sc;
    let mo_cur = mo_view_set(&th.mo_cur, (aid, off), to_ts);
    let g = if is_sc { mo_view_set(s_global_sc, (aid, off), to_ts) } else { s_global_sc.clone() };
    let s_hb_cur = if is_sc {
        mo_view_set(&mo_view_join(&th.s_hb_cur, &g), (aid, off), to_ts)
    } else {
        th.s_hb_cur.clone()
    };
    let (pub_mo, pub_hb, pub_s_rel) = if writes_rel {
        (mo_cur.clone(), th.hb_clocks.hb_cur.clone(), s_hb_cur.clone())
    } else {
        (th.mo_rel.clone(), th.hb_clocks.hb_fence_rel.clone(), th.s_hb_rel.clone())
    };
    let new_msg = AtomicMsgInterval {
        from_ts: from_ts.clone(),
        to_ts: to_ts.clone(),
        bytes: new_bytes.to_vec(),
        rel_mo_view: pub_mo,
        rel_hb_clock: pub_hb,
        s_rel: pub_s_rel,
    };
    let (mem2, ex2) = append_atomic_msg(aid, off, sz, new_msg, mem, ex, pool);
    let mut t = th.clone();
    t.mo_cur = mo_cur;
    t.s_hb_cur = s_hb_cur;
    t.sc_mixed = th.sc_mixed || !is_sc;
    (mem2, ex2, t, g)
}

/// `commitAtomicRmwMsg`: extend `msg` at `(msg.to_ts, to_ts]`, preserving the
/// release sequence.
#[allow(clippy::too_many_arguments)]
pub fn commit_atomic_rmw_msg<F: Clone, O: Clone>(
    ord: AtomicOrdering,
    aid: AllocId,
    off: u64,
    sz: u64,
    to_ts: &DenseTime,
    msg: &AtomicMsgInterval,
    new_bytes: &[AllocByte],
    mem: &MemoryState,
    ex: &AllocConcExtra,
    pool: &AtomicPoolEntry,
    s_global_sc: &MoView,
    th: &ConcThreadState<F, O>,
) -> (MemoryState, AllocConcExtra, ConcThreadState<F, O>, MoView) {
    let is_sc = ord.is_sc();
    let reads_acq = matches!(ord, AtomicOrdering::Acquire | AtomicOrdering::AcqRel) || is_sc;
    let writes_rel = matches!(ord, AtomicOrdering::Release | AtomicOrdering::AcqRel) || is_sc;
    let mo_acq = mo_view_join(&th.mo_acq, &msg.rel_mo_view);
    let hb_acq = hb_join(&th.hb_clocks.hb_fence_acq, &msg.rel_hb_clock);
    let s_hb_acq = mo_view_join(&th.s_hb_acq, &msg.s_rel);
    let mo_cur_read =
        if reads_acq { mo_view_join(&th.mo_cur, &msg.rel_mo_view) } else { th.mo_cur.clone() };
    let hb_cur_read = if reads_acq {
        hb_join(&th.hb_clocks.hb_cur, &msg.rel_hb_clock)
    } else {
        th.hb_clocks.hb_cur.clone()
    };
    let s_hb_cur_read =
        if reads_acq { mo_view_join(&th.s_hb_cur, &msg.s_rel) } else { th.s_hb_cur.clone() };
    let mo_cur = mo_view_set(&mo_cur_read, (aid, off), to_ts);
    let g = if is_sc { mo_view_set(s_global_sc, (aid, off), to_ts) } else { s_global_sc.clone() };
    let s_hb_cur = if is_sc {
        mo_view_set(&mo_view_join(&s_hb_cur_read, &g), (aid, off), to_ts)
    } else {
        s_hb_cur_read
    };
    let rel_mo = mo_view_join(&msg.rel_mo_view, if writes_rel { &mo_cur } else { &th.mo_rel });
    let rel_hb = hb_join(
        &msg.rel_hb_clock,
        if writes_rel { &hb_cur_read } else { &th.hb_clocks.hb_fence_rel },
    );
    let s_rel = mo_view_join(&msg.s_rel, if writes_rel { &s_hb_cur } else { &th.s_hb_rel });
    let new_msg = AtomicMsgInterval {
        from_ts: msg.to_ts.clone(),
        to_ts: to_ts.clone(),
        bytes: new_bytes.to_vec(),
        rel_mo_view: rel_mo,
        rel_hb_clock: rel_hb,
        s_rel,
    };
    let (mem2, ex2) = append_atomic_msg(aid, off, sz, new_msg, mem, ex, pool);
    let mut t = th.clone();
    t.mo_cur = mo_cur;
    t.mo_acq = mo_acq;
    t.s_hb_cur = s_hb_cur;
    t.s_hb_acq = s_hb_acq;
    t.hb_clocks.hb_cur = hb_cur_read;
    t.hb_clocks.hb_fence_acq = hb_acq;
    t.sc_mixed = th.sc_mixed || !is_sc;
    (mem2, ex2, t, g)
}

/// `applyAtomicLoadOrc11`: load of `[aid, off .. off + sz)` selecting
/// message `msg_idx`.
#[allow(clippy::too_many_arguments)]
pub fn apply_atomic_load_orc11<F: Clone, O: Clone>(
    tid: ThreadId,
    ord: AtomicOrdering,
    aid: AllocId,
    off: u64,
    sz: u64,
    msg_idx: usize,
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
) -> Transition<LoadOk<F, O>> {
    if matches!(ord, AtomicOrdering::Release | AtomicOrdering::AcqRel) {
        return Some(Err(FaultKind::Undefined));
    }
    let Some(alloc) = lookup_live_alloc_range(&s.mem, aid, off, sz) else {
        return Some(Err(FaultKind::Undefined));
    };
    let (ex1, reframed) = match apply_atomic_read_range(
        tid,
        &th.hb_clocks.hb_cur,
        off,
        sz,
        &get_extra(&s.conc_extras, aid),
    ) {
        Ok(r) => r,
        Err(k) => return Some(Err(k)),
    };
    let (mut ex2, pool) = prepare_atomic_pool(alloc, &ex1, reframed, off, sz);
    let msg = pool.msgs.get(msg_idx)?;
    let sc_ok = !ord.is_sc()
        || (mo_view_get(&s.s_global_sc, (aid, off)).le(&msg.to_ts)
            && mo_view_get(&th.s_hb_cur, (aid, off)).le(&msg.to_ts));
    if !mo_view_get(&th.mo_cur, (aid, off)).le(&msg.to_ts) || !sc_ok {
        return None;
    }
    let (thread, s_global_sc) = apply_load_view_update(ord, (aid, off), msg, &s.s_global_sc, th);
    ex2.bump_high_water_range(off, sz, &msg.to_ts);
    Some(Ok(LoadOk {
        bytes: msg.bytes.clone(),
        extras: set_extra(&s.conc_extras, ex2),
        thread,
        s_global_sc,
    }))
}

/// `applyAtomicStoreOrc11`: store occupying `(from_ts, to_ts]`.
#[allow(clippy::too_many_arguments)]
pub fn apply_atomic_store_orc11<F: Clone, O: Clone>(
    tid: ThreadId,
    ord: AtomicOrdering,
    aid: AllocId,
    off: u64,
    sz: u64,
    from_ts: &DenseTime,
    to_ts: &DenseTime,
    new_bytes: &[AllocByte],
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
) -> Transition<StoreOk<F, O>> {
    if matches!(ord, AtomicOrdering::Acquire | AtomicOrdering::AcqRel) {
        return Some(Err(FaultKind::Undefined));
    }
    if new_bytes.len() as u64 != sz {
        return Some(Err(FaultKind::Unsupported));
    }
    let Some(alloc) = lookup_live_alloc_range(&s.mem, aid, off, sz) else {
        return Some(Err(FaultKind::Undefined));
    };
    let (ex1, reframed) = match apply_atomic_write_range(
        tid,
        false,
        &th.hb_clocks.hb_cur,
        off,
        sz,
        &get_extra(&s.conc_extras, aid),
    ) {
        Ok(r) => r,
        Err(k) => return Some(Err(k)),
    };
    let (ex2, pool) = prepare_atomic_pool(alloc, &ex1, reframed, off, sz);
    let sc_ok = !ord.is_sc() || mo_view_get(&s.s_global_sc, (aid, off)).lt(to_ts);
    if !from_ts.lt(to_ts)
        || !mo_view_get(&th.mo_cur, (aid, off)).lt(to_ts)
        || !disjoint_from_pool(from_ts, to_ts, &pool.msgs)
        || !sc_ok
    {
        return None;
    }
    let (mem, ex3, thread, s_global_sc) = commit_atomic_store_msg(
        ord,
        aid,
        off,
        sz,
        from_ts,
        to_ts,
        new_bytes,
        &s.mem,
        &ex2,
        &pool,
        &s.s_global_sc,
        th,
    );
    Some(Ok(StoreOk { mem, extras: set_extra(&s.conc_extras, ex3), thread, s_global_sc }))
}

/// Computes the bytes an RMW writes from the bytes it reads.
pub type ComputeNext<'a> = &'a dyn Fn(&[AllocByte]) -> Result<Vec<AllocByte>, FaultKind>;

/// `applyAtomicRmwOrc11`: RMW extending message `msg_idx` up to `to_ts`.
#[allow(clippy::too_many_arguments)]
pub fn apply_atomic_rmw_orc11<F: Clone, O: Clone>(
    tid: ThreadId,
    ord: AtomicOrdering,
    aid: AllocId,
    off: u64,
    sz: u64,
    msg_idx: usize,
    to_ts: &DenseTime,
    compute_next: ComputeNext<'_>,
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
) -> Transition<RmwOk<F, O>> {
    let Some(alloc) = lookup_live_alloc_range(&s.mem, aid, off, sz) else {
        return Some(Err(FaultKind::Undefined));
    };
    let (ex1, reframed) = match apply_atomic_write_range(
        tid,
        true,
        &th.hb_clocks.hb_cur,
        off,
        sz,
        &get_extra(&s.conc_extras, aid),
    ) {
        Ok(r) => r,
        Err(k) => return Some(Err(k)),
    };
    let (ex2, pool) = prepare_atomic_pool(alloc, &ex1, reframed, off, sz);
    let msg = pool.msgs.get(msg_idx)?;
    let g_at = mo_view_get(&s.s_global_sc, (aid, off));
    let sc_ok = !ord.is_sc()
        || (g_at.le(&msg.to_ts)
            && mo_view_get(&th.s_hb_cur, (aid, off)).le(&msg.to_ts)
            && g_at.lt(to_ts));
    if !mo_view_get(&th.mo_cur, (aid, off)).le(&msg.to_ts)
        || !msg.to_ts.lt(to_ts)
        || !disjoint_from_pool(&msg.to_ts, to_ts, &pool.msgs)
        || !sc_ok
    {
        return None;
    }
    let new_bytes = match compute_next(&msg.bytes) {
        Ok(b) => b,
        Err(k) => return Some(Err(k)),
    };
    if new_bytes.len() as u64 != sz {
        return Some(Err(FaultKind::Unsupported));
    }
    let (mem, ex3, thread, s_global_sc) = commit_atomic_rmw_msg(
        ord,
        aid,
        off,
        sz,
        to_ts,
        msg,
        &new_bytes,
        &s.mem,
        &ex2,
        &pool,
        &s.s_global_sc,
        th,
    );
    Some(Ok(RmwOk {
        old_bytes: msg.bytes.clone(),
        mem,
        extras: set_extra(&s.conc_extras, ex3),
        thread,
        s_global_sc,
    }))
}

/// Decides whether the bytes a compare-exchange reads equal the expected
/// value.
pub type BytesMatch<'a> = &'a dyn Fn(&[AllocByte]) -> Result<bool, FaultKind>;

/// `applyAtomicCasOrc11`: compare-exchange (strong when `!is_weak`).
#[allow(clippy::too_many_arguments)]
pub fn apply_atomic_cas_orc11<F: Clone, O: Clone>(
    is_weak: bool,
    tid: ThreadId,
    succ_ord: AtomicOrdering,
    fail_ord: AtomicOrdering,
    aid: AllocId,
    off: u64,
    sz: u64,
    msg_idx: usize,
    to_ts: &DenseTime,
    spurious_fail: bool,
    bytes_match: BytesMatch<'_>,
    new_bytes: &[AllocByte],
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
) -> Transition<CasOk<F, O>> {
    if matches!(fail_ord, AtomicOrdering::Release | AtomicOrdering::AcqRel) {
        return Some(Err(FaultKind::Undefined));
    }
    if new_bytes.len() as u64 != sz {
        return Some(Err(FaultKind::Unsupported));
    }
    if !is_weak && spurious_fail {
        return None;
    }
    let Some(alloc) = lookup_live_alloc_range(&s.mem, aid, off, sz) else {
        return Some(Err(FaultKind::Undefined));
    };
    let ex0 = get_extra(&s.conc_extras, aid);
    let (ex1r, reframed_r) = match apply_atomic_read_range(tid, &th.hb_clocks.hb_cur, off, sz, &ex0)
    {
        Ok(r) => r,
        Err(k) => return Some(Err(k)),
    };
    let (mut ex2r, pool) = prepare_atomic_pool(alloc, &ex1r, reframed_r, off, sz);
    let msg = pool.msgs.get(msg_idx)?;
    if !mo_view_get(&th.mo_cur, (aid, off)).le(&msg.to_ts) {
        return None;
    }
    let matched = match bytes_match(&msg.bytes) {
        Ok(m) => m,
        Err(k) => return Some(Err(k)),
    };
    let g_at = mo_view_get(&s.s_global_sc, (aid, off));
    if matched && !spurious_fail {
        let sc_succ_ok = !succ_ord.is_sc()
            || (g_at.le(&msg.to_ts)
                && mo_view_get(&th.s_hb_cur, (aid, off)).le(&msg.to_ts)
                && g_at.lt(to_ts));
        if !sc_succ_ok {
            return None;
        }
        let (ex1w, reframed_w) =
            match apply_atomic_write_range(tid, true, &th.hb_clocks.hb_cur, off, sz, &ex2r) {
                Ok(r) => r,
                Err(k) => return Some(Err(k)),
            };
        let (ex2w, pool_w) = prepare_atomic_pool(alloc, &ex1w, reframed_w, off, sz);
        if !msg.to_ts.lt(to_ts) || !disjoint_from_pool(&msg.to_ts, to_ts, &pool_w.msgs) {
            return None;
        }
        let (mem, ex3, thread, s_global_sc) = commit_atomic_rmw_msg(
            succ_ord,
            aid,
            off,
            sz,
            to_ts,
            msg,
            new_bytes,
            &s.mem,
            &ex2w,
            &pool_w,
            &s.s_global_sc,
            th,
        );
        Some(Ok(CasOk {
            succeeded: true,
            old_bytes: msg.bytes.clone(),
            mem,
            extras: set_extra(&s.conc_extras, ex3),
            thread,
            s_global_sc,
        }))
    } else {
        let sc_fail_ok = !fail_ord.is_sc()
            || (g_at.le(&msg.to_ts) && mo_view_get(&th.s_hb_cur, (aid, off)).le(&msg.to_ts));
        if !sc_fail_ok {
            return None;
        }
        let (thread, s_global_sc) =
            apply_load_view_update(fail_ord, (aid, off), msg, &s.s_global_sc, th);
        ex2r.bump_high_water_range(off, sz, &msg.to_ts);
        Some(Ok(CasOk {
            succeeded: false,
            old_bytes: msg.bytes.clone(),
            mem: s.mem.clone(),
            extras: set_extra(&s.conc_extras, ex2r),
            thread,
            s_global_sc,
        }))
    }
}

/// `scAnyMixed`: some thread has executed a non-`SeqCst` atomic access.
pub fn sc_any_mixed<F, O>(threads: &[ConcThreadState<F, O>]) -> bool {
    threads.iter().any(|t| t.sc_mixed)
}

/// `scAnyFenced`: some thread has executed a view-raising `SeqCst` fence.
pub fn sc_any_fenced<F, O>(threads: &[ConcThreadState<F, O>]) -> bool {
    threads.iter().any(|t| t.sc_fenced)
}

/// `scDemoteLoadOrd`: `SeqCst` demoted to `Acquire`.
pub fn sc_demote_load_ord(ord: AtomicOrdering) -> AtomicOrdering {
    if ord.is_sc() { AtomicOrdering::Acquire } else { ord }
}

/// `scDemoteStoreOrd`: `SeqCst` demoted to `Release`.
pub fn sc_demote_store_ord(ord: AtomicOrdering) -> AtomicOrdering {
    if ord.is_sc() { AtomicOrdering::Release } else { ord }
}

/// `scDemoteRmwOrd`: `SeqCst` demoted to `AcqRel`.
pub fn sc_demote_rmw_ord(ord: AtomicOrdering) -> AtomicOrdering {
    if ord.is_sc() { AtomicOrdering::AcqRel } else { ord }
}

/// `scGate`: fail-closed `SeqCst` gate over a core transition result and the
/// result of the same transition with `SeqCst` demoted.
///
/// The demoted transition is only consulted when the core one rejects, so it
/// is passed lazily; Lean evaluates it eagerly, but it is pure, so the result
/// is the same.
pub fn sc_gate<T>(
    mixed: bool,
    fenced: bool,
    core: Transition<T>,
    demoted: impl FnOnce() -> Transition<T>,
) -> Transition<T> {
    if mixed && fenced {
        return Some(Err(FaultKind::Unsupported));
    }
    match core {
        Some(r) => Some(r),
        None => {
            if mixed && demoted().is_some() {
                Some(Err(FaultKind::Unsupported))
            } else {
                None
            }
        }
    }
}

fn gate_flags<F, O>(
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
    all_sc: bool,
) -> (bool, bool) {
    (sc_any_mixed(&s.threads) || th.sc_mixed || !all_sc, sc_any_fenced(&s.threads) || th.sc_fenced)
}

/// `applyAtomicLoadGated`.
#[allow(clippy::too_many_arguments)]
pub fn apply_atomic_load_gated<F: Clone, O: Clone>(
    tid: ThreadId,
    ord: AtomicOrdering,
    aid: AllocId,
    off: u64,
    sz: u64,
    msg_idx: usize,
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
) -> Transition<LoadOk<F, O>> {
    let (mixed, fenced) = gate_flags(s, th, ord.is_sc());
    sc_gate(mixed, fenced, apply_atomic_load_orc11(tid, ord, aid, off, sz, msg_idx, s, th), || {
        apply_atomic_load_orc11(tid, sc_demote_load_ord(ord), aid, off, sz, msg_idx, s, th)
    })
}

/// `applyAtomicStoreGated`.
#[allow(clippy::too_many_arguments)]
pub fn apply_atomic_store_gated<F: Clone, O: Clone>(
    tid: ThreadId,
    ord: AtomicOrdering,
    aid: AllocId,
    off: u64,
    sz: u64,
    from_ts: &DenseTime,
    to_ts: &DenseTime,
    new_bytes: &[AllocByte],
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
) -> Transition<StoreOk<F, O>> {
    let (mixed, fenced) = gate_flags(s, th, ord.is_sc());
    sc_gate(
        mixed,
        fenced,
        apply_atomic_store_orc11(tid, ord, aid, off, sz, from_ts, to_ts, new_bytes, s, th),
        || {
            apply_atomic_store_orc11(
                tid,
                sc_demote_store_ord(ord),
                aid,
                off,
                sz,
                from_ts,
                to_ts,
                new_bytes,
                s,
                th,
            )
        },
    )
}

/// `applyAtomicRmwGated`.
#[allow(clippy::too_many_arguments)]
pub fn apply_atomic_rmw_gated<F: Clone, O: Clone>(
    tid: ThreadId,
    ord: AtomicOrdering,
    aid: AllocId,
    off: u64,
    sz: u64,
    msg_idx: usize,
    to_ts: &DenseTime,
    compute_next: ComputeNext<'_>,
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
) -> Transition<RmwOk<F, O>> {
    let (mixed, fenced) = gate_flags(s, th, ord.is_sc());
    sc_gate(
        mixed,
        fenced,
        apply_atomic_rmw_orc11(tid, ord, aid, off, sz, msg_idx, to_ts, compute_next, s, th),
        || {
            apply_atomic_rmw_orc11(
                tid,
                sc_demote_rmw_ord(ord),
                aid,
                off,
                sz,
                msg_idx,
                to_ts,
                compute_next,
                s,
                th,
            )
        },
    )
}

/// `applyAtomicCasGated`. The gate treats the access as `SeqCst` only when
/// both orderings are `SeqCst`.
#[allow(clippy::too_many_arguments)]
pub fn apply_atomic_cas_gated<F: Clone, O: Clone>(
    is_weak: bool,
    tid: ThreadId,
    succ_ord: AtomicOrdering,
    fail_ord: AtomicOrdering,
    aid: AllocId,
    off: u64,
    sz: u64,
    msg_idx: usize,
    to_ts: &DenseTime,
    spurious_fail: bool,
    bytes_match: BytesMatch<'_>,
    new_bytes: &[AllocByte],
    s: &ConcurrentState<F, O>,
    th: &ConcThreadState<F, O>,
) -> Transition<CasOk<F, O>> {
    let (mixed, fenced) = gate_flags(s, th, succ_ord.is_sc() && fail_ord.is_sc());
    sc_gate(
        mixed,
        fenced,
        apply_atomic_cas_orc11(
            is_weak,
            tid,
            succ_ord,
            fail_ord,
            aid,
            off,
            sz,
            msg_idx,
            to_ts,
            spurious_fail,
            bytes_match,
            new_bytes,
            s,
            th,
        ),
        || {
            apply_atomic_cas_orc11(
                is_weak,
                tid,
                sc_demote_rmw_ord(succ_ord),
                sc_demote_load_ord(fail_ord),
                aid,
                off,
                sz,
                msg_idx,
                to_ts,
                spurious_fail,
                bytes_match,
                new_bytes,
                s,
                th,
            )
        },
    )
}
