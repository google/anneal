// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-circularity programmatic `TbTrace.v1` recorder model, uniform freeze-
//! map gate, and `no_std`-compatible runtime helper crate template.

use std::fmt::Write as _;

use crate::json_mini::json_str;

/// Uniformity-checked byte subrange `[rel_off, rel_off + len)` freeze status.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FreezeRange {
    pub rel_off: usize,
    pub len: usize,
    pub is_frozen: bool,
}

/// Reference kind matching `Anneal.MiriTreeBorrows.MiriRefKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefKind {
    Shared,
    Mutable,
}

impl RefKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Shared => "shared",
            Self::Mutable => "mutable",
        }
    }
}

/// Access kind matching `Anneal.MiriTreeBorrows.MiriAccessKind`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AccessKind {
    Read,
    Write,
}

impl AccessKind {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Read => "read",
            Self::Write => "write",
        }
    }
}

/// Shadow replay scope recorded explicitly in telemetry (`no_silent_skip`).
/// `UnsupportedMultiRoot` enforces single concurrent live-allocation scope
/// (`live_allocs.len() > 1` rejects >1 concurrently live allocation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShadowTbScope {
    FullBodyInstrumented,
    BoundaryOnlyOpaqueCallee,
    UnsupportedMixedFreezeMap,
    UnsupportedMultiRoot,
}

impl ShadowTbScope {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::FullBodyInstrumented => "full_body_instrumented",
            Self::BoundaryOnlyOpaqueCallee => "boundary_only_opaque_callee",
            Self::UnsupportedMixedFreezeMap => "unsupported_mixed_freeze_map",
            Self::UnsupportedMultiRoot => "unsupported_multi_root",
        }
    }
}

/// Typed `TbTrace.v1` event mirroring `ShadowTbEvent`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TbEvent {
    Alloc {
        alloc_id: usize,
        size: usize,
        is_shared: bool,
        root_tag: usize,
    },
    BeginFrame {
        frame_id: usize,
    },
    FnEntry {
        frame_id: usize,
        alloc_id: usize,
        new_tag: usize,
        parent_tag: usize,
        ref_kind: RefKind,
        freeze_ranges: Vec<FreezeRange>,
        implicit_writes: bool,
        off: usize,
        size: usize,
    },
    Reborrow {
        alloc_id: usize,
        new_tag: usize,
        parent_tag: usize,
        ref_kind: RefKind,
        freeze_ranges: Vec<FreezeRange>,
        two_phase: bool,
        off: usize,
        size: usize,
    },
    /// Raw-pointer derivation inherits `parent_tag` directly (`rawInherit`):
    /// allocates zero fresh child tag in normal mode (`new_tag` is populated
    /// strictly to exercise the planted `raw_new_tag` negative-control mutant).
    RawInherit {
        alloc_id: usize,
        raw_handle_id: usize,
        new_tag: usize,
        parent_tag: usize,
        off: usize,
        size: usize,
    },
    Access {
        alloc_id: usize,
        tag: usize,
        raw_handle_id: Option<usize>,
        kind: AccessKind,
        off: usize,
        size: usize,
    },
    ExitFrame {
        frame_id: usize,
    },
    Dealloc {
        alloc_id: usize,
        tag: usize,
    },
}

fn format_freeze_ranges(ranges: &[FreezeRange]) -> String {
    let mut out = String::from("[");
    for (idx, r) in ranges.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let _ = write!(
            out,
            "{{\"rel_off\":{},\"len\":{},\"is_frozen\":{}}}",
            r.rel_off, r.len, r.is_frozen
        );
    }
    out.push(']');
    out
}

/// Validate contiguous `[0, size)` coverage and uniform `is_frozen` status.
pub fn check_uniform_freeze_ranges(
    ranges: &[FreezeRange],
    size: usize,
) -> Result<bool, &'static str> {
    if size == 0 {
        return Ok(ranges.first().map(|r| r.is_frozen).unwrap_or(true));
    }
    let Some(first) = ranges.first() else {
        return Err("unsupported_mixed_freeze_map");
    };
    let mut sorted = ranges.to_vec();
    sorted.sort_by_key(|r| r.rel_off);
    if sorted.iter().any(|r| r.is_frozen != first.is_frozen) {
        return Err("unsupported_mixed_freeze_map");
    }
    let mut cursor = 0usize;
    for r in &sorted {
        if r.rel_off > cursor {
            return Err("unsupported_mixed_freeze_map");
        }
        cursor = cursor.max(r.rel_off.saturating_add(r.len));
    }
    if cursor < size {
        return Err("unsupported_mixed_freeze_map");
    }
    Ok(first.is_frozen)
}

/// Pre-replay validator for uniform `freezeRanges` and single live-alloc
/// scope on access/reborrow/fn_entry/raw_inherit/dealloc (`ShadowTbRunner`).
pub fn validate_tb_trace_for_shadow_tb(events: &[TbEvent]) -> Result<(), &'static str> {
    let mut live_allocs = std::collections::BTreeSet::new();
    for ev in events {
        match ev {
            TbEvent::Alloc { alloc_id, .. } => {
                live_allocs.insert(*alloc_id);
            }
            TbEvent::Dealloc { alloc_id, .. } => {
                if live_allocs.len() > 1 {
                    return Err("unsupported_multi_root");
                }
                live_allocs.remove(alloc_id);
            }
            TbEvent::FnEntry { freeze_ranges, size, .. }
            | TbEvent::Reborrow { freeze_ranges, size, .. } => {
                let _ = check_uniform_freeze_ranges(freeze_ranges, *size)?;
                if live_allocs.len() > 1 {
                    return Err("unsupported_multi_root");
                }
            }
            TbEvent::RawInherit { .. } | TbEvent::Access { .. } if live_allocs.len() > 1 => {
                return Err("unsupported_multi_root");
            }
            _ => {}
        }
    }
    Ok(())
}

/// Serialize `events` as deterministic `TbTrace.v1` JSONL.
pub fn encode_tb_trace_jsonl(events: &[TbEvent]) -> String {
    let mut out = String::new();
    let v = json_str("TbTrace.v1");
    for ev in events {
        let _ = match ev {
            TbEvent::Alloc { alloc_id, size, is_shared, root_tag } => writeln!(
                out,
                "{{\"v\":{v},\"op\":\"alloc\",\"alloc_id\":{alloc_id},\"size\":{size},\"is_shared\":{is_shared},\"root_tag\":{root_tag}}}",
            ),
            TbEvent::BeginFrame { frame_id } => {
                writeln!(out, "{{\"v\":{v},\"op\":\"begin_frame\",\"frame_id\":{frame_id}}}")
            }
            TbEvent::FnEntry {
                frame_id,
                alloc_id,
                new_tag,
                parent_tag,
                ref_kind,
                freeze_ranges,
                implicit_writes,
                off,
                size,
            } => writeln!(
                out,
                "{{\"v\":{v},\"op\":\"fn_entry\",\"frame_id\":{frame_id},\"alloc_id\":{alloc_id},\"new_tag\":{new_tag},\"parent_tag\":{parent_tag},\"ref_kind\":{},\"freeze_ranges\":{},\"implicit_writes\":{implicit_writes},\"off\":{off},\"size\":{size}}}",
                json_str(ref_kind.as_str()),
                format_freeze_ranges(freeze_ranges),
            ),
            TbEvent::Reborrow {
                alloc_id,
                new_tag,
                parent_tag,
                ref_kind,
                freeze_ranges,
                two_phase,
                off,
                size,
            } => writeln!(
                out,
                "{{\"v\":{v},\"op\":\"reborrow\",\"alloc_id\":{alloc_id},\"new_tag\":{new_tag},\"parent_tag\":{parent_tag},\"ref_kind\":{},\"freeze_ranges\":{},\"two_phase\":{two_phase},\"off\":{off},\"size\":{size}}}",
                json_str(ref_kind.as_str()),
                format_freeze_ranges(freeze_ranges),
            ),
            TbEvent::RawInherit { alloc_id, raw_handle_id, new_tag, parent_tag, off, size } => {
                writeln!(
                    out,
                    "{{\"v\":{v},\"op\":\"raw_inherit\",\"alloc_id\":{alloc_id},\"raw_handle_id\":{raw_handle_id},\"new_tag\":{new_tag},\"parent_tag\":{parent_tag},\"off\":{off},\"size\":{size}}}",
                )
            }
            TbEvent::Access { alloc_id, tag, raw_handle_id: Some(hid), kind, off, size } => {
                writeln!(
                    out,
                    "{{\"v\":{v},\"op\":\"access\",\"alloc_id\":{alloc_id},\"tag\":{tag},\"raw_handle_id\":{hid},\"access_kind\":{},\"off\":{off},\"size\":{size}}}",
                    json_str(kind.as_str()),
                )
            }
            TbEvent::Access { alloc_id, tag, raw_handle_id: None, kind, off, size } => writeln!(
                out,
                "{{\"v\":{v},\"op\":\"access\",\"alloc_id\":{alloc_id},\"tag\":{tag},\"access_kind\":{},\"off\":{off},\"size\":{size}}}",
                json_str(kind.as_str()),
            ),
            TbEvent::ExitFrame { frame_id } => {
                writeln!(out, "{{\"v\":{v},\"op\":\"exit_frame\",\"frame_id\":{frame_id}}}")
            }
            TbEvent::Dealloc { alloc_id, tag } => {
                writeln!(
                    out,
                    "{{\"v\":{v},\"op\":\"dealloc\",\"alloc_id\":{alloc_id},\"tag\":{tag}}}"
                )
            }
        };
    }
    out
}

/// Programmatic `#![no_std]` runtime `anneal_rt` crate source compiled
/// alongside instrumented drivers (`rustc -O0`) to emit deterministic
/// `TbTrace.v1` JSONL completely independent of Miri.
pub const ANNEAL_RT_CRATE_SRC: &str = r#"#![no_std]
use core::cell::UnsafeCell;
use core::fmt::{self, Write as _};
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
const BUF_CAP: usize = 32768;
struct RingBuf { lock: AtomicBool, truncated: AtomicBool, len: AtomicUsize, data: UnsafeCell<[u8; BUF_CAP]> }
unsafe impl Sync for RingBuf {}
static TRACE_BUF: RingBuf = RingBuf { lock: AtomicBool::new(false), truncated: AtomicBool::new(false), len: AtomicUsize::new(0), data: UnsafeCell::new([0u8; BUF_CAP]) };
static NEXT_ID: AtomicUsize = AtomicUsize::new(1);
struct BufWriter<'a> { buf: &'a mut [u8], pos: usize, overflow: bool }
impl<'a> fmt::Write for BufWriter<'a> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let (b, avail) = (s.as_bytes(), self.buf.len().saturating_sub(self.pos));
        if b.len() > avail { self.overflow = true; return Err(fmt::Error); }
        self.buf[self.pos..self.pos + b.len()].copy_from_slice(b);
        self.pos += b.len();
        Ok(())
    }
}
fn with_buf(f: impl FnOnce(&mut BufWriter<'_>) -> fmt::Result) {
    while TRACE_BUF.lock.swap(true, Ordering::Acquire) {}
    if !TRACE_BUF.truncated.load(Ordering::Relaxed) {
        let cur = TRACE_BUF.len.load(Ordering::Relaxed);
        let slice = unsafe { core::slice::from_raw_parts_mut(TRACE_BUF.data.get().cast::<u8>(), BUF_CAP) };
        let mut w = BufWriter { buf: &mut slice[..BUF_CAP - 64], pos: cur, overflow: false };
        if f(&mut w).is_err() || w.overflow {
            TRACE_BUF.truncated.store(true, Ordering::Release);
            let marker = b"{\"v\":\"TbTrace.v1\",\"op\":\"truncated\"}\n";
            slice[cur..cur + marker.len()].copy_from_slice(marker);
            TRACE_BUF.len.store(cur + marker.len(), Ordering::Release);
        } else { TRACE_BUF.len.store(w.pos, Ordering::Release); }
    }
    TRACE_BUF.lock.store(false, Ordering::Release);
}
pub fn fresh_id() -> usize { NEXT_ID.fetch_add(1, Ordering::Relaxed) }
pub fn tb_alloc(alloc_id: usize, size: usize, is_shared: bool) -> usize {
    let root = fresh_id();
    with_buf(|w| writeln!(w, "{{\"v\":\"TbTrace.v1\",\"op\":\"alloc\",\"alloc_id\":{alloc_id},\"size\":{size},\"is_shared\":{is_shared},\"root_tag\":{root}}}"));
    root
}
pub fn tb_begin_frame() -> usize {
    let fid = fresh_id();
    with_buf(|w| writeln!(w, "{{\"v\":\"TbTrace.v1\",\"op\":\"begin_frame\",\"frame_id\":{fid}}}"));
    fid
}
pub fn tb_fn_entry(frame_id: usize, alloc_id: usize, parent_tag: usize, is_mut: bool, frozen: bool, implicit_writes: bool, off: usize, size: usize) -> usize {
    let (nt, rk) = (fresh_id(), if is_mut { "mutable" } else { "shared" });
    with_buf(|w| writeln!(w, "{{\"v\":\"TbTrace.v1\",\"op\":\"fn_entry\",\"frame_id\":{frame_id},\"alloc_id\":{alloc_id},\"new_tag\":{nt},\"parent_tag\":{parent_tag},\"ref_kind\":\"{rk}\",\"freeze_ranges\":[{{\"rel_off\":0,\"len\":{size},\"is_frozen\":{frozen}}}],\"implicit_writes\":{implicit_writes},\"off\":{off},\"size\":{size}}}"));
    nt
}
pub fn tb_reborrow(alloc_id: usize, parent_tag: usize, is_mut: bool, frozen: bool, two_phase: bool, off: usize, size: usize) -> usize {
    let (nt, rk) = (fresh_id(), if is_mut { "mutable" } else { "shared" });
    with_buf(|w| writeln!(w, "{{\"v\":\"TbTrace.v1\",\"op\":\"reborrow\",\"alloc_id\":{alloc_id},\"new_tag\":{nt},\"parent_tag\":{parent_tag},\"ref_kind\":\"{rk}\",\"freeze_ranges\":[{{\"rel_off\":0,\"len\":{size},\"is_frozen\":{frozen}}}],\"two_phase\":{two_phase},\"off\":{off},\"size\":{size}}}"));
    nt
}
pub fn tb_raw_inherit(alloc_id: usize, parent_tag: usize, off: usize, size: usize) -> usize {
    let hid = fresh_id();
    with_buf(|w| writeln!(w, "{{\"v\":\"TbTrace.v1\",\"op\":\"raw_inherit\",\"alloc_id\":{alloc_id},\"raw_handle_id\":{hid},\"new_tag\":{hid},\"parent_tag\":{parent_tag},\"off\":{off},\"size\":{size}}}"));
    hid
}
pub fn tb_access(alloc_id: usize, tag: usize, is_write: bool, off: usize, size: usize) {
    let ak = if is_write { "write" } else { "read" };
    with_buf(|w| writeln!(w, "{{\"v\":\"TbTrace.v1\",\"op\":\"access\",\"alloc_id\":{alloc_id},\"tag\":{tag},\"access_kind\":\"{ak}\",\"off\":{off},\"size\":{size}}}"));
}
pub fn tb_access_raw(alloc_id: usize, parent_tag: usize, raw_handle_id: usize, is_write: bool, off: usize, size: usize) {
    let ak = if is_write { "write" } else { "read" };
    with_buf(|w| writeln!(w, "{{\"v\":\"TbTrace.v1\",\"op\":\"access\",\"alloc_id\":{alloc_id},\"tag\":{parent_tag},\"raw_handle_id\":{raw_handle_id},\"access_kind\":\"{ak}\",\"off\":{off},\"size\":{size}}}"));
}
pub fn tb_exit_frame(frame_id: usize) { with_buf(|w| writeln!(w, "{{\"v\":\"TbTrace.v1\",\"op\":\"exit_frame\",\"frame_id\":{frame_id}}}")); }
pub fn tb_dealloc(alloc_id: usize, tag: usize) { with_buf(|w| writeln!(w, "{{\"v\":\"TbTrace.v1\",\"op\":\"dealloc\",\"alloc_id\":{alloc_id},\"tag\":{tag}}}")); }
pub fn snapshot_bytes<F: FnMut(&[u8], bool)>(mut sink: F) {
    while TRACE_BUF.lock.swap(true, Ordering::Acquire) {}
    let (len, truncated) = (TRACE_BUF.len.load(Ordering::Relaxed), TRACE_BUF.truncated.load(Ordering::Relaxed));
    sink(unsafe { core::slice::from_raw_parts(TRACE_BUF.data.get().cast::<u8>(), len) }, truncated);
    TRACE_BUF.lock.store(false, Ordering::Release);
}
"#;
