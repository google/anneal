// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Views, vector clocks, per-byte race clocks, and atomic message pools,
//! mirroring sections 2-3 of `Trusted.Concurrency`.
//!
//! # Representation
//!
//! Lean stores every keyed table as an association list. Where the order of
//! that list cannot be observed, this module uses a `BTreeMap` instead:
//!
//! - `MoView`: `moViewGet` returns the maximum over all entries with the key,
//!   `moViewSet` raises every matching entry and appends one more, and
//!   `moViewJoin`/`moViewLe` only use `moViewGet`. A map holding the
//!   per-key maximum answers every query identically.
//! - `AllocConcExtra.cellClocks`, `.moHighWater`, and the per-allocation
//!   extras list: every setter (`setCellClock`, `bumpHighWaterByte`,
//!   `setExtra`) removes the old entry for its key before inserting, so keys
//!   stay unique and lookups (`find?` by key) do not depend on order.
//!
//! Order is observable, and is kept, for `HbClock` (indexed by thread),
//! `AtomicPoolEntry.msgs` (a scheduler choice selects a message by index),
//! and futex waiter queues.

use alloc::{collections::BTreeMap, vec::Vec};

use serde::{Deserialize, Serialize};

use super::time::DenseTime;
use crate::{
    memory::{Allocation, MemoryState},
    value::{AllocByte, FaultKind},
};

/// Thread identifier: index into `ConcurrentState::threads`.
pub type ThreadId = usize;
/// Allocation identifier (`Trusted.MirSemantics.AllocId`).
pub type AllocId = u64;
/// Physical byte address `(alloc_id, byte_offset)` (`AllocAddr`).
pub type AllocAddr = (AllocId, u64);

/// Coherence view (`MoView`): per-address timestamp, absent entries `Bot`.
pub type MoView = BTreeMap<AllocAddr, DenseTime>;

/// `moViewGet`.
pub fn mo_view_get(v: &MoView, addr: AllocAddr) -> DenseTime {
    v.get(&addr).cloned().unwrap_or(DenseTime::Bot)
}

/// `moViewSet`: raise the entry for `addr` to at least `t`.
pub fn mo_view_set(v: &MoView, addr: AllocAddr, t: &DenseTime) -> MoView {
    let mut out = v.clone();
    mo_view_set_in_place(&mut out, addr, t);
    out
}

fn mo_view_set_in_place(v: &mut MoView, addr: AllocAddr, t: &DenseTime) {
    match v.get_mut(&addr) {
        Some(old) => *old = old.max(t),
        None => {
            v.insert(addr, t.clone());
        }
    }
}

/// `moViewJoin v1 v2`: pointwise maximum.
pub fn mo_view_join(v1: &MoView, v2: &MoView) -> MoView {
    let mut out = v2.clone();
    for (k, t) in v1 {
        mo_view_set_in_place(&mut out, *k, t);
    }
    out
}

/// `moViewLe v1 v2`.
pub fn mo_view_le(v1: &MoView, v2: &MoView) -> bool {
    v1.iter().all(|(k, t)| t.le(&mo_view_get(v2, *k)))
}

/// Thread-indexed happens-before vector clock (`HbClock`); absent entries
/// are `0`.
pub type HbClock = Vec<u64>;

/// `hbGet`.
pub fn hb_get(clk: &[u64], tid: ThreadId) -> u64 {
    clk.get(tid).copied().unwrap_or(0)
}

/// `hbSet`: set entry `tid`, padding with zeros.
pub fn hb_set(clk: &[u64], tid: ThreadId, val: u64) -> HbClock {
    let mut out = clk.to_vec();
    if out.len() <= tid {
        out.resize(tid + 1, 0);
    }
    out[tid] = val;
    out
}

/// `hbJoin`: pointwise maximum.
pub fn hb_join(a: &[u64], b: &[u64]) -> HbClock {
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let mut out = long.to_vec();
    for (o, s) in out.iter_mut().zip(short) {
        *o = (*o).max(*s);
    }
    out
}

/// `hbLe`.
pub fn hb_le(a: &[u64], b: &[u64]) -> bool {
    a.iter().enumerate().all(|(i, x)| *x <= hb_get(b, i))
}

/// `hbTick`. Saturates instead of overflowing; reaching `u64::MAX` steps of
/// one thread is not a practical concern.
pub fn hb_tick(clk: &[u64], tid: ThreadId) -> HbClock {
    hb_set(clk, tid, hb_get(clk, tid).saturating_add(1))
}

/// `hbPairLe`.
pub fn hb_pair_le(pair: (ThreadId, u64), cur: &[u64]) -> bool {
    pair.1 <= hb_get(cur, pair.0)
}

/// Per-thread happens-before clocks (`ThreadClockSet`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ThreadClockSet {
    pub hb_cur: HbClock,
    pub hb_fence_acq: HbClock,
    pub hb_fence_rel: HbClock,
}

impl ThreadClockSet {
    /// `initThreadClockSet` (`hbCur[tid] := 1`).
    pub fn init(tid: ThreadId) -> Self {
        Self { hb_cur: hb_set(&[], tid, 1), hb_fence_acq: Vec::new(), hb_fence_rel: Vec::new() }
    }
}

/// Per-byte atomic race metadata (`AtomicOpsMeta`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct AtomicOpsMeta {
    pub read_vec: HbClock,
    pub write_vec: HbClock,
    pub byte_size: Option<u64>,
    pub word_base: u64,
}

/// Symmetric per-byte race clock (`MemoryCellClocks`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MemoryCellClocks {
    pub na_write: (ThreadId, u64),
    pub na_read: HbClock,
    pub atomic_ops: Option<AtomicOpsMeta>,
}

impl MemoryCellClocks {
    /// `MemoryCellClocks.empty`.
    pub fn empty() -> Self {
        Self { na_write: (0, 0), na_read: Vec::new(), atomic_ops: None }
    }
}

/// Half-open modification-order message interval `(from_ts, to_ts]`
/// (`AtomicMsgInterval`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct AtomicMsgInterval {
    pub from_ts: DenseTime,
    pub to_ts: DenseTime,
    pub bytes: Vec<AllocByte>,
    pub rel_mo_view: MoView,
    pub rel_hb_clock: HbClock,
    pub s_rel: MoView,
}

/// Message pool for the atomic word `[off, off + size)` (`AtomicPoolEntry`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct AtomicPoolEntry {
    pub off: u64,
    pub size: u64,
    pub msgs: Vec<AtomicMsgInterval>,
}

/// Per-allocation concurrency shadow state (`AllocConcExtra`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct AllocConcExtra {
    pub alloc_id: AllocId,
    pub init_cell: MemoryCellClocks,
    pub cell_clocks: BTreeMap<u64, MemoryCellClocks>,
    pub atomic_pools: Vec<AtomicPoolEntry>,
    pub mo_high_water: BTreeMap<u64, DenseTime>,
}

/// All per-allocation shadow states, keyed by allocation id.
pub type ConcExtras = BTreeMap<AllocId, AllocConcExtra>;

impl AllocConcExtra {
    /// `AllocConcExtra.emptyFor`.
    pub fn empty_for(alloc_id: AllocId) -> Self {
        Self {
            alloc_id,
            init_cell: MemoryCellClocks::empty(),
            cell_clocks: BTreeMap::new(),
            atomic_pools: Vec::new(),
            mo_high_water: BTreeMap::new(),
        }
    }

    /// `getCellClock`.
    pub fn cell_clock(&self, b: u64) -> MemoryCellClocks {
        self.cell_clocks.get(&b).cloned().unwrap_or_else(|| self.init_cell.clone())
    }

    /// `setCellClock` (in place).
    pub fn set_cell_clock(&mut self, b: u64, c: MemoryCellClocks) {
        self.cell_clocks.insert(b, c);
    }

    /// `getHighWater`.
    pub fn high_water(&self, b: u64) -> DenseTime {
        self.mo_high_water.get(&b).cloned().unwrap_or(DenseTime::Bot)
    }

    /// `bumpHighWaterByte` (in place).
    pub fn bump_high_water_byte(&mut self, b: u64, ts: &DenseTime) {
        let next = self.high_water(b).max(ts);
        self.mo_high_water.insert(b, next);
    }

    /// `removeOverlappingPools` (in place).
    pub fn remove_overlapping_pools(&mut self, off: u64, sz: u64) {
        self.atomic_pools.retain(|p| !range_overlaps(p.off, p.size, off, sz));
    }

    /// `maxHighWaterRange`.
    pub fn max_high_water_range(&self, off: u64, sz: u64) -> DenseTime {
        let mut acc = DenseTime::Bot;
        for b in byte_range(off, sz) {
            acc = acc.max(&self.high_water(b));
        }
        acc
    }

    /// `bumpHighWaterRange` (in place).
    pub fn bump_high_water_range(&mut self, off: u64, sz: u64, ts: &DenseTime) {
        for b in byte_range(off, sz) {
            self.bump_high_water_byte(b, ts);
        }
    }

    /// `findPool`.
    pub fn find_pool(&self, off: u64, sz: u64) -> Option<&AtomicPoolEntry> {
        self.atomic_pools.iter().find(|p| p.off == off && p.size == sz)
    }

    /// `setPool` (in place): replace the pool with the same `(off, size)`.
    pub fn set_pool(&mut self, entry: AtomicPoolEntry) {
        self.atomic_pools.retain(|p| !(p.off == entry.off && p.size == entry.size));
        self.atomic_pools.insert(0, entry);
    }
}

/// `[off, off + sz)`, saturating at `u64::MAX`. Every caller first checks the
/// range against a live allocation or a `checked_add`, so saturation never
/// truncates a range in practice.
fn byte_range(off: u64, sz: u64) -> core::ops::Range<u64> {
    off..off.saturating_add(sz)
}

/// `[off, off + sz)` for the fallible race-range folds, failing closed with
/// `Unsupported` where Lean's unbounded `Nat` range would exceed `u64`.
fn checked_byte_range(off: u64, sz: u64) -> Result<core::ops::Range<u64>, FaultKind> {
    off.checked_add(sz).map(|end| off..end).ok_or(FaultKind::Unsupported)
}

/// `rangeOverlaps`.
pub fn range_overlaps(off1: u64, sz1: u64, off2: u64, sz2: u64) -> bool {
    0 < sz1
        && 0 < sz2
        && u128::from(off1) < u128::from(off2) + u128::from(sz2)
        && u128::from(off2) < u128::from(off1) + u128::from(sz1)
}

/// `sameAtomicFrame`.
pub fn same_atomic_frame(ao: &AtomicOpsMeta, off: u64, sz: u64) -> bool {
    ao.byte_size == Some(sz) && ao.word_base == off
}

/// `applyNaReadRange`.
pub fn apply_na_read_range(
    tid: ThreadId,
    hb_cur: &[u64],
    off: u64,
    sz: u64,
    extra: &AllocConcExtra,
) -> Result<AllocConcExtra, FaultKind> {
    let mut ex = extra.clone();
    for b in checked_byte_range(off, sz)? {
        let cell = ex.cell_clock(b);
        let atomic_write_ok = match &cell.atomic_ops {
            None => true,
            Some(ao) => hb_le(&ao.write_vec, hb_cur),
        };
        if !hb_pair_le(cell.na_write, hb_cur) || !atomic_write_ok {
            return Err(FaultKind::Undefined);
        }
        let na_read = hb_set(&cell.na_read, tid, hb_get(hb_cur, tid));
        ex.set_cell_clock(b, MemoryCellClocks { na_read, ..cell });
    }
    Ok(ex)
}

/// `applyNaWriteRange`: also used for deallocation.
pub fn apply_na_write_range(
    tid: ThreadId,
    hb_cur: &[u64],
    off: u64,
    sz: u64,
    extra: &AllocConcExtra,
) -> Result<AllocConcExtra, FaultKind> {
    let mut ex = extra.clone();
    for b in checked_byte_range(off, sz)? {
        let cell = ex.cell_clock(b);
        let atomic_ok = match &cell.atomic_ops {
            None => true,
            Some(ao) => hb_le(&ao.write_vec, hb_cur) && hb_le(&ao.read_vec, hb_cur),
        };
        if !hb_pair_le(cell.na_write, hb_cur) || !hb_le(&cell.na_read, hb_cur) || !atomic_ok {
            return Err(FaultKind::Undefined);
        }
        ex.set_cell_clock(
            b,
            MemoryCellClocks {
                na_write: (tid, hb_get(hb_cur, tid)),
                na_read: Vec::new(),
                atomic_ops: None,
            },
        );
    }
    ex.remove_overlapping_pools(off, sz);
    Ok(ex)
}

/// `applyAtomicReadRange`: returns the updated extra and whether a
/// mixed-size reframing happened.
pub fn apply_atomic_read_range(
    tid: ThreadId,
    hb_cur: &[u64],
    off: u64,
    sz: u64,
    extra: &AllocConcExtra,
) -> Result<(AllocConcExtra, bool), FaultKind> {
    let mut ex = extra.clone();
    let mut reframed = false;
    for b in checked_byte_range(off, sz)? {
        let cell = ex.cell_clock(b);
        if !hb_pair_le(cell.na_write, hb_cur) {
            return Err(FaultKind::Undefined);
        }
        let self_vec = hb_set(&[], tid, hb_get(hb_cur, tid));
        let fresh = AtomicOpsMeta {
            read_vec: self_vec,
            write_vec: Vec::new(),
            byte_size: Some(sz),
            word_base: off,
        };
        let next_ao = match &cell.atomic_ops {
            None => fresh,
            Some(ao) if same_atomic_frame(ao, off, sz) => AtomicOpsMeta {
                read_vec: hb_set(&ao.read_vec, tid, hb_get(hb_cur, tid)),
                ..ao.clone()
            },
            Some(ao) if hb_le(&ao.write_vec, hb_cur) && hb_le(&ao.read_vec, hb_cur) => {
                reframed = true;
                fresh
            }
            Some(ao) if hb_le(&ao.write_vec, hb_cur) => AtomicOpsMeta {
                read_vec: hb_set(&ao.read_vec, tid, hb_get(hb_cur, tid)),
                byte_size: None,
                ..ao.clone()
            },
            Some(_) => return Err(FaultKind::Undefined),
        };
        ex.set_cell_clock(b, MemoryCellClocks { atomic_ops: Some(next_ao), ..cell });
    }
    Ok((ex, reframed))
}

/// `applyAtomicWriteRange`.
pub fn apply_atomic_write_range(
    tid: ThreadId,
    is_rmw: bool,
    hb_cur: &[u64],
    off: u64,
    sz: u64,
    extra: &AllocConcExtra,
) -> Result<(AllocConcExtra, bool), FaultKind> {
    let mut ex = extra.clone();
    let mut reframed = false;
    for b in checked_byte_range(off, sz)? {
        let cell = ex.cell_clock(b);
        if !hb_pair_le(cell.na_write, hb_cur) || !hb_le(&cell.na_read, hb_cur) {
            return Err(FaultKind::Undefined);
        }
        let self_vec = hb_set(&[], tid, hb_get(hb_cur, tid));
        let fresh = AtomicOpsMeta {
            read_vec: if is_rmw { self_vec.clone() } else { Vec::new() },
            write_vec: self_vec,
            byte_size: Some(sz),
            word_base: off,
        };
        let next_ao = match &cell.atomic_ops {
            None => fresh,
            Some(ao) if same_atomic_frame(ao, off, sz) => AtomicOpsMeta {
                read_vec: if is_rmw {
                    hb_set(&ao.read_vec, tid, hb_get(hb_cur, tid))
                } else {
                    ao.read_vec.clone()
                },
                write_vec: hb_set(&ao.write_vec, tid, hb_get(hb_cur, tid)),
                ..ao.clone()
            },
            Some(ao) if hb_le(&ao.write_vec, hb_cur) && hb_le(&ao.read_vec, hb_cur) => {
                reframed = true;
                fresh
            }
            Some(_) => return Err(FaultKind::Undefined),
        };
        ex.set_cell_clock(b, MemoryCellClocks { atomic_ops: Some(next_ao), ..cell });
    }
    Ok((ex, reframed))
}

/// `ensureSeededPool`: find the pool for `[off, off + sz)` or seed one from
/// `alloc.bytes` at `(hw, stepRight hw]`, strictly above all prior history.
pub fn ensure_seeded_pool(
    alloc: &Allocation,
    extra: &AllocConcExtra,
    off: u64,
    sz: u64,
) -> (AllocConcExtra, AtomicPoolEntry) {
    if let Some(p) = extra.find_pool(off, sz) {
        return (extra.clone(), p.clone());
    }
    let hw = extra.max_high_water_range(off, sz);
    let seed_to = hw.step_right();
    let msg = AtomicMsgInterval {
        from_ts: hw,
        to_ts: seed_to.clone(),
        bytes: take_drop(&alloc.bytes, off, sz),
        rel_mo_view: MoView::new(),
        rel_hb_clock: Vec::new(),
        s_rel: MoView::new(),
    };
    let pool = AtomicPoolEntry { off, size: sz, msgs: alloc::vec![msg] };
    let mut ex = extra.clone();
    ex.set_pool(pool.clone());
    ex.bump_high_water_range(off, sz, &seed_to);
    (ex, pool)
}

/// `(bytes.drop off).take sz`.
fn take_drop(bytes: &[AllocByte], off: u64, sz: u64) -> Vec<AllocByte> {
    let start = usize::try_from(off).unwrap_or(usize::MAX).min(bytes.len());
    let len = usize::try_from(sz).unwrap_or(usize::MAX);
    bytes[start..].iter().take(len).cloned().collect()
}

/// `prepareAtomicPool`.
pub fn prepare_atomic_pool(
    alloc: &Allocation,
    extra: &AllocConcExtra,
    reframed: bool,
    off: u64,
    sz: u64,
) -> (AllocConcExtra, AtomicPoolEntry) {
    if reframed {
        let mut ex = extra.clone();
        ex.remove_overlapping_pools(off, sz);
        ensure_seeded_pool(alloc, &ex, off, sz)
    } else {
        ensure_seeded_pool(alloc, extra, off, sz)
    }
}

/// `intervalsOverlap`.
pub fn intervals_overlap(a1: &DenseTime, b1: &DenseTime, a2: &DenseTime, b2: &DenseTime) -> bool {
    a1.lt(b2) && a2.lt(b1)
}

/// `disjointFromPool`.
pub fn disjoint_from_pool(from: &DenseTime, to: &DenseTime, msgs: &[AtomicMsgInterval]) -> bool {
    msgs.iter().all(|m| !intervals_overlap(from, to, &m.from_ts, &m.to_ts))
}

/// `maxPoolToTs`.
pub fn max_pool_to_ts(msgs: &[AtomicMsgInterval]) -> DenseTime {
    msgs.iter().rev().fold(DenseTime::Bot, |acc, m| m.to_ts.max(&acc))
}

/// `spliceBytes orig off rep`:
/// `orig.take off ++ rep ++ orig.drop (off + rep.length)`.
pub fn splice_bytes(orig: &[AllocByte], off: u64, rep: &[AllocByte]) -> Vec<AllocByte> {
    let off = usize::try_from(off).unwrap_or(usize::MAX);
    let head = off.min(orig.len());
    let tail = off.saturating_add(rep.len()).min(orig.len());
    let mut out = Vec::with_capacity(orig.len().max(head + rep.len()));
    out.extend_from_slice(&orig[..head]);
    out.extend_from_slice(rep);
    out.extend_from_slice(&orig[tail..]);
    out
}

/// `updateAllocBytes`.
pub fn update_alloc_bytes(
    m: &MemoryState,
    aid: AllocId,
    off: u64,
    rep: &[AllocByte],
) -> MemoryState {
    let mut out = m.clone();
    for a in out.allocations.iter_mut().filter(|a| a.alloc_id == aid) {
        a.bytes = splice_bytes(&a.bytes, off, rep);
    }
    out
}

/// `getExtra`.
pub fn get_extra(extras: &ConcExtras, aid: AllocId) -> AllocConcExtra {
    extras.get(&aid).cloned().unwrap_or_else(|| AllocConcExtra::empty_for(aid))
}

/// `setExtra`.
pub fn set_extra(extras: &ConcExtras, ex: AllocConcExtra) -> ConcExtras {
    let mut out = extras.clone();
    out.insert(ex.alloc_id, ex);
    out
}

/// `syncExtrasWithMem`: exactly one extra per allocation of `m`.
pub fn sync_extras_with_mem(m: &MemoryState, extras: &ConcExtras) -> ConcExtras {
    m.allocations.iter().map(|a| (a.alloc_id, get_extra(extras, a.alloc_id))).collect()
}

/// Kind of a non-atomic memory access (`MemAccessKind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MemAccessKind {
    Read,
    Write,
    Dealloc,
}

/// Non-atomic memory access (`MemAccess`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct MemAccess {
    pub kind: MemAccessKind,
    pub alloc_id: AllocId,
    pub offset: u64,
    pub size: u64,
}

/// `applyMemAccesses`: race-check and record `accs` in order.
pub fn apply_mem_accesses(
    tid: ThreadId,
    hb_cur: &[u64],
    accs: &[MemAccess],
    extras: &ConcExtras,
) -> Result<ConcExtras, FaultKind> {
    let mut out = extras.clone();
    for acc in accs {
        let ex = get_extra(&out, acc.alloc_id);
        let ex2 = match acc.kind {
            MemAccessKind::Read => apply_na_read_range(tid, hb_cur, acc.offset, acc.size, &ex)?,
            MemAccessKind::Write | MemAccessKind::Dealloc => {
                apply_na_write_range(tid, hb_cur, acc.offset, acc.size, &ex)?
            }
        };
        out.insert(ex2.alloc_id, ex2);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::*;

    #[test]
    fn hb_clock_ops_match_lean_definitions() {
        assert_eq!(hb_set(&[], 2, 7), vec![0, 0, 7]);
        assert_eq!(hb_set(&[1, 2, 3], 1, 9), vec![1, 9, 3]);
        assert_eq!(hb_join(&[1, 5], &[3, 2, 4]), vec![3, 5, 4]);
        assert!(hb_le(&[1, 0, 0], &[1]));
        assert!(!hb_le(&[1, 0, 1], &[1]));
        assert_eq!(hb_tick(&[1], 1), vec![1, 1]);
        assert!(hb_pair_le((3, 0), &[]));
        assert!(!hb_pair_le((3, 1), &[]));
    }

    #[test]
    fn mo_view_keeps_per_key_maximum() {
        let lo = DenseTime::parse_path("M").unwrap();
        let hi = DenseTime::parse_path("RM").unwrap();
        let v = mo_view_set(&MoView::new(), (1, 0), &hi);
        let v = mo_view_set(&v, (1, 0), &lo);
        assert_eq!(mo_view_get(&v, (1, 0)), hi);
        assert_eq!(mo_view_get(&v, (2, 0)), DenseTime::Bot);
        let w = mo_view_set(&MoView::new(), (2, 0), &lo);
        let j = mo_view_join(&v, &w);
        assert!(mo_view_le(&v, &j) && mo_view_le(&w, &j));
        assert!(!mo_view_le(&j, &w));
    }

    #[test]
    fn na_write_after_unsynchronized_write_is_ub() {
        let ex = AllocConcExtra::empty_for(1);
        let t0 = ThreadClockSet::init(0);
        let t1 = ThreadClockSet::init(1);
        let ex = apply_na_write_range(0, &t0.hb_cur, 0, 1, &ex).unwrap();
        assert_eq!(apply_na_write_range(1, &t1.hb_cur, 0, 1, &ex), Err(FaultKind::Undefined));
        assert_eq!(apply_na_read_range(1, &t1.hb_cur, 0, 1, &ex), Err(FaultKind::Undefined));
        // A disjoint byte does not race.
        assert!(apply_na_write_range(1, &t1.hb_cur, 1, 1, &ex).is_ok());
        // After joining thread 0's clock, thread 1 may write.
        let joined = hb_join(&t1.hb_cur, &t0.hb_cur);
        assert!(apply_na_write_range(1, &joined, 0, 1, &ex).is_ok());
    }

    #[test]
    fn splice_matches_take_append_drop() {
        let b = |n: u8| AllocByte::Init { byte: n, prov: None };
        let orig = vec![b(0), b(1), b(2)];
        assert_eq!(splice_bytes(&orig, 1, &[b(9)]), vec![b(0), b(9), b(2)]);
        assert_eq!(splice_bytes(&orig, 2, &[b(8), b(9)]), vec![b(0), b(1), b(8), b(9)]);
        assert_eq!(splice_bytes(&orig, 5, &[b(9)]), vec![b(0), b(1), b(2), b(9)]);
    }
}
