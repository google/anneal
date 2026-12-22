// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 (`v2_alloc_adt`) hole-directed Rust program generators.
//!
//! Generates deterministic `#![no_std]`/`alloc`-compatible `CapturedRust`
//! differential cases targeting:
//! - `CoreContracts` bitops, endian codecs, `NonZero`, checked/overflowing
//!   arithmetic
//! - `Option`/`Result`/`?` (`TryBranch`/`FromResidual`), niche/overaligned
//!   `AdtEnum`, and `StatementKind::SetDiscriminant`
//! - `Box`/`Vec`/recursive ADTs, `Drop` glue,
//!   `mem::{replace, size_of, align_of_val}`
//! - Slices, `&str`, `&mut str`, `Range*`, fixed arrays, and packed `[i32; 4]`
//!   SIMD shapes
//! - Raw pointers (`unaligned`/`copy_nonoverlapping`), `NonNull`, indirect
//!   `FnPtr` calls, `extern "C"` ABI boundaries, `f32` bit-level floats, and
//!   safe bounds checks
//!
//! Every template currently expects the Lean authority to refuse the case
//! conservatively (`ExpectedCaseClass::ConservativeOverApprox` with an
//! `unsupported` marker), because the Lean trace driver does not yet step
//! these Profile v2 constructs. A passing run therefore establishes `rustc`
//! `-O0`/`-O2` agreement, absence of undefined behavior under Miri, and that
//! Lean (and `anneal-mir-eval`, when available) refuse rather than accept a
//! wrong result; it does not yet compare Lean return values on these
//! programs. Once the driver gains Profile v2 support, a template whose Lean
//! run starts returning a value surfaces as an expectation mismatch and must be
//! promoted to a value-agreement expectation.

use crate::{
    fuzzer::{FuzzProgram, FuzzStep, generate_fuzz_batch},
    hole_ledger::{HoleTargetFamily, LoadedHoleLedger},
    outcome::{ConservativeRefKind, ExpectedConservativeSpec, IntKind, SpineCompareMode, TraceVal},
    spec::{CaseCategory, ExpectedCaseClass, LeanProgramSpec, ReturnShape, TraceTestCase},
    trace_observer::EnvSchedule,
};

/// Focus mode for Profile v2 fuzz generation.
///
/// Without a hole ledger, `Standard` rotates evenly through every
/// [`HoleTargetFamily`] and `AllocAndAdt` uses a rotation weighted toward
/// allocation and ADT families. With a ledger, ledger weights replace both
/// rotations. `ArraysOnly` always pins the slices/strings/arrays family and
/// ignores ledger weights.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum V2FuzzMode {
    Standard,
    ArraysOnly,
    AllocAndAdt,
}

/// Generated Profile v2 fuzz program paired with its targeted hole metadata.
#[derive(Clone, Debug)]
pub struct V2FuzzProgram {
    pub trace_case: TraceTestCase,
    pub family: HoleTargetFamily,
    pub construct_key: String,
    pub seed: u64,
    pub index: usize,
}

fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9E37_79B9_7F4A_7C15);
    x = (x ^ (x >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    x ^ (x >> 31)
}

fn pick_default_family(
    seed: u64,
    idx: usize,
    mode: V2FuzzMode,
) -> (HoleTargetFamily, &'static str) {
    const ALLOC_ADT_CYCLE: [HoleTargetFamily; 8] = [
        HoleTargetFamily::AllocBoxVecDropUnwind,
        HoleTargetFamily::AdtEnumOptionResultTry,
        HoleTargetFamily::BitopsEndianChecked,
        HoleTargetFamily::AllocBoxVecDropUnwind,
        HoleTargetFamily::AdtEnumOptionResultTry,
        HoleTargetFamily::SlicesStringsRangesSimd,
        HoleTargetFamily::PointersUnionsIndirectFfi,
        HoleTargetFamily::ScalarFloatConcurrency,
    ];
    match mode {
        V2FuzzMode::ArraysOnly => (HoleTargetFamily::SlicesStringsRangesSimd, "MirTy::slice"),
        V2FuzzMode::AllocAndAdt => {
            let slot = idx.wrapping_add((seed % (ALLOC_ADT_CYCLE.len() as u64)) as usize)
                % ALLOC_ADT_CYCLE.len();
            let fam = ALLOC_ADT_CYCLE[slot];
            (fam, fam.slug())
        }
        V2FuzzMode::Standard => {
            let slot = idx.wrapping_add((seed % (HoleTargetFamily::ALL.len() as u64)) as usize)
                % HoleTargetFamily::ALL.len();
            let fam = HoleTargetFamily::ALL[slot];
            (fam, fam.slug())
        }
    }
}

fn captured_v2_u32_case(
    id: String,
    crate_name: String,
    source: String,
    entry_fn: &str,
    (arg_a, arg_b, arg_sel): (u32, u32, u8),
    expected_conservative_marker: &str,
) -> TraceTestCase {
    TraceTestCase {
        id,
        category: CaseCategory::FuzzGenerated,
        pure_rust_source: source,
        traced_rust_source: None,
        entry_fn: entry_fn.to_string(),
        rust_arg_exprs: vec![format!("{arg_a}u32"), format!("{arg_b}u32"), format!("{arg_sel}u8")],
        lean_args: vec![TraceVal::u32(arg_a), TraceVal::u32(arg_b), TraceVal::u8(arg_sel)],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: LeanProgramSpec::CapturedRust {
            crate_name,
            select_fn: entry_fn.to_string(),
        },
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 512,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class: ExpectedCaseClass::ConservativeOverApprox,
        expected_ub: None,
        expected_conservative: Some(ExpectedConservativeSpec::new(
            ConservativeRefKind::Returned,
            expected_conservative_marker,
        )),
        disclosed_gap: None,
    }
}

fn build_bitops_endian_checked(
    seed: u64,
    index: usize,
    r: u64,
) -> (&'static str, String, String, &'static str) {
    let variant = (r >> 8) % 3;
    match variant {
        0 => (
            "CoreCallOp::numLeadingZeros",
            "fuzz_v2_bitops".to_string(),
            r#"#![no_std]
use core::num::NonZero;

#[inline(never)]
pub fn fuzz_v2_bitops(a: u32, b: u32, sel: u8) -> u32 {
    let nz = NonZero::<u32>::new(a | 1).unwrap();
    let lz = a.leading_zeros();
    let tz = b.trailing_zeros();
    let co = (a ^ b).count_ones();
    let p2 = (nz.get() & 0xFF).is_power_of_two() as u32;
    let np2 = ((a & 0x7F) | 1).next_power_of_two();
    let sh = (sel & 15) as u32;
    let shl = a.wrapping_shl(sh);
    let shr = b.wrapping_shr(sh);
    let base = nz.get() ^ lz ^ tz ^ co ^ p2 ^ np2;
    match sel % 3 {
        0 => base.wrapping_add(shl),
        1 => base.wrapping_sub(shr),
        _ => base ^ (shl.wrapping_add(shr)),
    }
}
"#
            .to_string(),
            "unsupported",
        ),
        1 => (
            "CoreCallOp::intToLeBytes",
            "fuzz_v2_endian".to_string(),
            format!(
                r#"#![no_std]

#[inline(never)]
pub fn fuzz_v2_endian(a: u32, b: u32, sel: u8) -> u32 {{
    let le = a.to_le_bytes();
    let be = b.to_be_bytes();
    let round_le = u32::from_le_bytes([le[0], le[1], le[2], le[3]]);
    let round_be = u32::from_be_bytes([be[3], be[2], be[1], be[0]]);
    let ne = (a ^ b).to_ne_bytes();
    let round_ne = u32::from_ne_bytes(ne);
    let mask = ((seed_mix(sel) & 0xFF) as u32).wrapping_mul(0x0101_0101);
    round_le ^ round_be ^ (round_ne & mask)
}}

#[inline(never)]
fn seed_mix(sel: u8) -> u32 {{
    (sel as u32).wrapping_add({k}u32)
}}
"#,
                k = ((seed ^ (index as u64)) & 0xFF) as u32
            ),
            "unsupported",
        ),
        _ => (
            "CoreCallOp::numCheckedAdd",
            "fuzz_v2_checked".to_string(),
            r#"#![no_std]

#[inline(never)]
pub fn fuzz_v2_checked(a: u32, b: u32, sel: u8) -> u32 {
    let sh = (sel & 15) as u32;
    let c_add = match a.checked_add(b & 0xFFFF) {
        Some(v) => v,
        None => u32::MAX,
    };
    let c_sub = match a.checked_sub(b & 0x0FFF) {
        Some(v) => v,
        None => 0,
    };
    let c_shl = match (a & 0xFF).checked_shl(sh) {
        Some(v) => v,
        None => 0,
    };
    let (ov, wrapped) = (a & 0xFFFF).overflowing_mul((b & 0xFFFF).saturating_add(1));
    let sat = a.saturating_add(b & 0x7FFF);
    let lo = core::cmp::min(c_add, sat);
    let hi = core::cmp::max(c_sub, c_shl);
    lo.wrapping_add(hi).wrapping_add(ov ^ (wrapped as u32))
}
"#
            .to_string(),
            "unsupported",
        ),
    }
}

fn build_adt_enum_option_try(r: u64) -> (&'static str, String, String, &'static str) {
    let variant = (r >> 8) % 3;
    match variant {
        0 => (
            "CoreCallOp::tryBranchOption",
            "fuzz_v2_option_try".to_string(),
            r#"#![no_std]

#[inline(never)]
fn step_opt(x: u32, y: u32, sel: u8) -> Option<u32> {
    let v = if (sel & 1) == 0 { Some(x) } else { None };
    let base = v?;
    base.checked_add(y & 0xFFFF)
}

#[inline(never)]
fn step_res(x: u32, y: u32, sel: u8) -> Result<u32, u8> {
    let mut opt = Some(x ^ 0xA5);
    let taken = opt.take().ok_or(1u8)?;
    if opt.is_some() {
        return Err(2);
    }
    Ok(taken.wrapping_add(y.wrapping_add(sel as u32)))
}

#[inline(never)]
pub fn fuzz_v2_option_try(a: u32, b: u32, sel: u8) -> u32 {
    let o = match step_opt(a, b, sel) {
        Some(v) => v,
        None => b ^ 0x55,
    };
    let r = match step_res(a, b, sel) {
        Ok(v) => v,
        Err(e) => (e as u32) ^ 9,
    };
    o ^ r
}
"#
            .to_string(),
            "unsupported",
        ),
        1 => (
            "MirTy::adtEnum",
            "fuzz_v2_adt_enum".to_string(),
            r#"#![no_std]

#[derive(Clone, Copy)]
pub enum FrameMsg {
    Empty,
    Small(u8),
    Pair { tag: u16, val: u32 },
}

#[inline(never)]
pub fn fuzz_v2_adt_enum(a: u32, b: u32, sel: u8) -> u32 {
    let msg = match sel % 3 {
        0 => FrameMsg::Empty,
        1 => FrameMsg::Small((a & 0xFF) as u8),
        _ => FrameMsg::Pair { tag: (b & 0xFFFF) as u16, val: a ^ b },
    };
    match msg {
        FrameMsg::Empty => a.wrapping_add(1),
        FrameMsg::Small(v) => (v as u32).wrapping_add(b),
        FrameMsg::Pair { tag, val } => val.wrapping_add(tag as u32),
    }
}
"#
            .to_string(),
            "unsupported",
        ),
        _ => (
            "StatementKind::SetDiscriminant",
            "fuzz_v2_set_discr_aligned".to_string(),
            r#"#![no_std]

#[repr(C, align(16))]
#[derive(Clone, Copy)]
pub enum AlignedState {
    Idle(u16),
    Active { count: u32, acc: u64 },
}

#[inline(never)]
pub fn fuzz_v2_set_discr_aligned(a: u32, b: u32, sel: u8) -> u32 {
    let mut st = AlignedState::Idle((a & 0xFFFF) as u16);
    if (sel & 1) == 0 {
        st = AlignedState::Active { count: b, acc: (a as u64).wrapping_add(b as u64) };
    }
    match st {
        AlignedState::Idle(v) => v as u32,
        AlignedState::Active { count, acc } => count ^ (acc as u32),
    }
}
"#
            .to_string(),
            // Capture/eval may conservatively refuse SetDiscriminant or
            // MirTotal may refuse v2.
            "unsupported",
        ),
    }
}

fn build_alloc_box_vec_drop(r: u64) -> (&'static str, String, String, &'static str) {
    let variant = (r >> 8) % 3;
    match variant {
        0 => (
            "MirTy::recAdt",
            "fuzz_v2_box_rec_adt".to_string(),
            r#"#![no_std]
extern crate alloc;
use alloc::boxed::Box;

pub struct ChainNode {
    pub val: u32,
    pub next: Option<Box<ChainNode>>,
}

#[inline(never)]
pub fn fuzz_v2_box_rec_adt(a: u32, b: u32, sel: u8) -> u32 {
    let tail = Box::new(ChainNode { val: b, next: None });
    let cloned = tail.val;
    let head = if (sel & 1) == 0 {
        ChainNode { val: a, next: Some(tail) }
    } else {
        ChainNode { val: a ^ cloned, next: None }
    };
    let tail_val = match head.next {
        Some(n) => n.val,
        None => 7,
    };
    head.val.wrapping_add(tail_val)
}
"#
            .to_string(),
            "unsupported",
        ),
        1 => (
            "CoreCallOp::vecPush",
            "fuzz_v2_vec_alloc".to_string(),
            r#"#![no_std]
extern crate alloc;
use alloc::vec::Vec;

#[inline(never)]
pub fn fuzz_v2_vec_alloc(a: u32, b: u32, sel: u8) -> u32 {
    let mut v: Vec<u32> = Vec::with_capacity(4);
    v.push(a);
    v.push(b);
    let extra = [1u32, 3u32];
    v.extend_from_slice(&extra);
    let idx = (sel as usize) % v.len();
    v[idx].wrapping_add(v.len() as u32)
}
"#
            .to_string(),
            "unsupported",
        ),
        _ => (
            "TerminatorKind::drop",
            "fuzz_v2_drop_mem".to_string(),
            r#"#![no_std]

pub struct AccGuard<'a> {
    pub slot: &'a mut u32,
    pub delta: u32,
}

impl Drop for AccGuard<'_> {
    #[inline(never)]
    fn drop(&mut self) {
        *self.slot = self.slot.wrapping_add(self.delta);
    }
}

#[inline(never)]
pub fn fuzz_v2_drop_mem(a: u32, b: u32, sel: u8) -> u32 {
    let mut acc = a;
    {
        let mut x = b;
        let prev = core::mem::replace(&mut x, a ^ 0x33);
        let _guard = AccGuard { slot: &mut acc, delta: prev ^ (sel as u32) };
    }
    if (sel & 2) != 0 {
        acc = acc.wrapping_add(core::mem::size_of::<u64>() as u32);
    }
    acc.wrapping_add(core::mem::align_of_val(&acc) as u32)
}
"#
            .to_string(),
            "unsupported",
        ),
    }
}

fn build_slices_strings_ranges_simd(r: u64) -> (&'static str, String, String, &'static str) {
    let variant = (r >> 8) % 3;
    match variant {
        0 => (
            "CoreCallOp::sliceSplitAt",
            "fuzz_v2_slices_ranges".to_string(),
            r#"#![no_std]

#[inline(never)]
pub fn fuzz_v2_slices_ranges(a: u32, b: u32, sel: u8) -> u32 {
    let ab = a.to_le_bytes();
    let bb = b.to_le_bytes();
    let buf: [u8; 8] = [ab[0], ab[1], ab[2], ab[3], bb[0], bb[1], bb[2], bb[3]];
    let cut = ((sel & 3) as usize) + 1;
    let (left, right) = buf.split_at(cut);
    let sub = &buf[1..6];
    let tail = &buf[cut..];
    let head = &buf[..cut];
    let eq_bonus = if left == head { 1u32 } else { 0u32 };
    let mut acc = eq_bonus;
    if !right.is_empty() && !tail.is_empty() {
        // SAFETY: `cut <= 4` and `buf.len() == 8`, so index 0 and `sub[0]` are in bounds.
        let x = unsafe { *sub.get_unchecked(0) } as u32;
        acc = acc.wrapping_add(x).wrapping_add(tail.len() as u32);
    }
    acc
}
"#
            .to_string(),
            "unsupported",
        ),
        1 => (
            "MirTy::str",
            "fuzz_v2_str_mut".to_string(),
            r#"#![no_std]

#[inline(never)]
pub fn fuzz_v2_str_mut(a: u32, b: u32, sel: u8) -> u32 {
    let imm = "anneal";
    let mut ascii: [u8; 4] = [
        b'a' + (a as u8 & 7),
        b'b' + (b as u8 & 7),
        b'c' + (sel & 7),
        b'd',
    ];
    let mut sum = imm.len() as u32;
    if let Ok(ms) = core::str::from_utf8_mut(&mut ascii) {
        let bytes = unsafe { ms.as_bytes_mut() };
        bytes[0] = bytes[0].to_ascii_uppercase();
        sum = sum.wrapping_add(ms.as_bytes()[0] as u32);
    }
    sum
}
"#
            .to_string(),
            "unsupported",
        ),
        _ => (
            "MirTy::array",
            "fuzz_v2_packed_lanes".to_string(),
            r#"#![no_std]

#[inline(never)]
pub fn fuzz_v2_packed_lanes(a: u32, b: u32, sel: u8) -> u32 {
    let lhs: [i32; 4] = [a as i32, (a >> 8) as i32, b as i32, sel as i32];
    let rhs: [i32; 4] = [1, 3, -5, 7];
    let mut out = [0i32; 4];
    let mut i = 0;
    while i < 4 {
        out[i] = lhs[i].wrapping_add(rhs[i]) ^ (i as i32);
        i += 1;
    }
    let idx = (sel as usize) & 3;
    out[idx] as u32
}
"#
            .to_string(),
            "unsupported",
        ),
    }
}

fn build_pointers_unions_indirect_ffi(r: u64) -> (&'static str, String, String, &'static str) {
    let variant = (r >> 8) % 3;
    match variant {
        0 => (
            "CoreCallOp::ptrCopyNonoverlapping",
            "fuzz_v2_raw_ptr".to_string(),
            r#"#![no_std]

#[inline(never)]
pub fn fuzz_v2_raw_ptr(a: u32, b: u32, sel: u8) -> u32 {
    let src: [u8; 4] = a.to_le_bytes();
    let mut dst: [u8; 4] = b.to_le_bytes();
    let null_p: *const u8 = core::ptr::null();
    let p_src = src.as_ptr();
    let p_dst = dst.as_mut_ptr();
    if null_p.is_null() && p_dst.is_aligned() {
        let count = ((sel & 3) as usize).min(4);
        // SAFETY: `src` and `dst` are distinct 4-byte stack arrays and `count <= 4`.
        unsafe {
            core::ptr::copy_nonoverlapping(p_src, p_dst, count);
            let shifted = p_src.add(count.min(3));
            let byte = core::ptr::read_unaligned(shifted);
            core::ptr::write_unaligned(p_dst, byte);
        }
    }
    u32::from_le_bytes(dst)
}
"#
            .to_string(),
            "unsupported",
        ),
        1 => (
            "CoreCallOp::nonNullNewUnchecked",
            "fuzz_v2_rawptr_slice".to_string(),
            r#"#![no_std]
use core::ptr::NonNull;

#[inline(never)]
pub fn fuzz_v2_rawptr_slice(a: u32, b: u32, sel: u8) -> u32 {
    let mut buf: [u8; 4] = a.to_le_bytes();
    let (sl_len, sl_empty) = {
        let sl: &[u8] = &buf;
        (sl.len() as u32, sl.is_empty())
    };
    let idx = (sel as usize) & 3;
    // SAFETY: `idx <= 3` keeps the pointer within the 4-byte stack array `buf`,
    // and the shared borrow `sl` ended before `buf.as_mut_ptr()`.
    let raw_elem: *mut u8 = unsafe { buf.as_mut_ptr().add(idx) };
    let nn = unsafe { NonNull::new_unchecked(raw_elem) };
    let typed: *const u8 = raw_elem.cast::<u8>();
    let byte = if typed.is_null() || sl_empty {
        0u8
    } else {
        // SAFETY: `typed` and `nn` read the same initialized byte inside `buf`.
        let v0 = unsafe { *typed };
        let v1 = unsafe { *nn.as_ptr() };
        v0 ^ v1 ^ ((idx as u8) + 1)
    };
    (byte as u32).wrapping_add(sl_len).wrapping_add(b & 0xFF)
}
"#
            .to_string(),
            "unsupported",
        ),
        _ => (
            "Rvalue::reifyFnPtr",
            "fuzz_v2_fnptr_ffi".to_string(),
            r#"#![no_std]

#[inline(never)]
fn op_xor(x: u32, y: u32) -> u32 {
    x ^ y
}

#[inline(never)]
extern "C" fn op_extern_c_add(x: u32, y: u32) -> u32 {
    x.wrapping_add(y)
}

#[inline(never)]
pub fn fuzz_v2_fnptr_ffi(a: u32, b: u32, sel: u8) -> u32 {
    let fp: fn(u32, u32) -> u32 = if (sel & 1) == 0 { op_xor } else { |x, y| x.wrapping_sub(y) };
    let v0 = fp(a, b);
    let v1 = op_extern_c_add(v0, sel as u32);
    v1
}
"#
            .to_string(),
            "unsupported",
        ),
    }
}

fn build_scalar_float_and_bounds(r: u64) -> (&'static str, String, String, &'static str) {
    let variant = (r >> 8) % 2;
    match variant {
        0 => (
            "MirTy::float",
            "fuzz_v2_float_bits".to_string(),
            r#"#![no_std]

#[inline(never)]
pub fn fuzz_v2_float_bits(a: u32, b: u32, sel: u8) -> u32 {
    // Construct normalized finite floats via bounded mantissa bits to avoid
    // NaN payload divergence.
    let fa = f32::from_bits(0x3F80_0000 | (a & 0x000F_FFFF));
    let fb = f32::from_bits(0x4000_0000 | (b & 0x000F_FFFF));
    let neg_zero = -0.0f32;
    let sum = if (sel & 1) == 0 { fa + fb } else { (fa - fb) + neg_zero };
    sum.to_bits()
}
"#
            .to_string(),
            "unsupported",
        ),
        _ => (
            "AssertKind::boundsCheck",
            "fuzz_v2_bounds_safe".to_string(),
            r#"#![no_std]

#[inline(never)]
pub fn fuzz_v2_bounds_safe(a: u32, b: u32, sel: u8) -> u32 {
    let table: [u32; 4] = [a, b, a ^ b, a.wrapping_add(b)];
    let idx = (sel as usize) & 3;
    table[idx].wrapping_add(table[3 - idx])
}
"#
            .to_string(),
            "unsupported",
        ),
    }
}

/// Generate a deterministic batch of Profile v2 (`v2_alloc_adt`) fuzz cases.
///
/// When `hole_ledger` is supplied and `mode` is not
/// [`V2FuzzMode::ArraysOnly`], each case's family is drawn from the ledger's
/// weights instead of the mode's default rotation (see [`V2FuzzMode`]).
pub fn generate_v2_fuzz_programs(
    seed: u64,
    count: usize,
    mode: V2FuzzMode,
    hole_ledger: Option<&LoadedHoleLedger>,
) -> Vec<V2FuzzProgram> {
    let mut out = Vec::with_capacity(count);
    for idx in 0..count {
        let r = splitmix64(seed ^ (idx as u64).wrapping_add(1).wrapping_mul(0xD6E8_FEB8_6659_FD93));
        let (family, ledger_tag) = if let Some(ledger) = hole_ledger {
            if mode == V2FuzzMode::ArraysOnly {
                (HoleTargetFamily::SlicesStringsRangesSimd, "MirTy::slice")
            } else {
                ledger.pick_target_for_step(seed, idx)
            }
        } else {
            pick_default_family(seed, idx, mode)
        };

        let arg_a = (r as u32) | 1;
        let arg_b = ((r >> 32) as u32).wrapping_add((idx as u32).wrapping_mul(17));
        let arg_sel = ((r >> 16) as u8).wrapping_add(idx as u8);

        let (default_key, entry_fn, src, marker) = match family {
            HoleTargetFamily::BitopsEndianChecked => build_bitops_endian_checked(seed, idx, r),
            HoleTargetFamily::AdtEnumOptionResultTry => build_adt_enum_option_try(r),
            HoleTargetFamily::AllocBoxVecDropUnwind => build_alloc_box_vec_drop(r),
            HoleTargetFamily::SlicesStringsRangesSimd => build_slices_strings_ranges_simd(r),
            HoleTargetFamily::PointersUnionsIndirectFfi => build_pointers_unions_indirect_ffi(r),
            HoleTargetFamily::ScalarFloatConcurrency => build_scalar_float_and_bounds(r),
        };

        let construct_key = if hole_ledger.is_some() && !ledger_tag.is_empty() {
            ledger_tag.to_string()
        } else {
            default_key.to_string()
        };
        let case_id = format!("fuzz_v2_s{seed:x}_i{idx:03}_{entry_fn}");
        let crate_name = format!("{entry_fn}_s{seed:x}_i{idx:03}");
        let trace_case = captured_v2_u32_case(
            case_id,
            crate_name,
            src,
            &entry_fn,
            (arg_a, arg_b, arg_sel),
            marker,
        );

        out.push(V2FuzzProgram { trace_case, family, construct_key, seed, index: idx });
    }
    out
}

fn score_v1_program_against_ledger(prog: &FuzzProgram, ledger: &LoadedHoleLedger) -> u64 {
    let w = |fam: HoleTargetFamily| ledger.family_weights.get(&fam).copied().unwrap_or(0);
    let mut score = 0u64;
    for step in &prog.steps {
        score += match step {
            FuzzStep::ArithImm { .. } => w(HoleTargetFamily::BitopsEndianChecked),
            FuzzStep::HelperCall { .. } => w(HoleTargetFamily::PointersUnionsIndirectFfi),
            FuzzStep::PaddedRoundTrip { .. } => {
                w(HoleTargetFamily::AllocBoxVecDropUnwind)
                    + w(HoleTargetFamily::AdtEnumOptionResultTry)
            }
            FuzzStep::UnwindProbe { .. } => {
                w(HoleTargetFamily::AllocBoxVecDropUnwind)
                    + w(HoleTargetFamily::ScalarFloatConcurrency)
            }
            FuzzStep::BranchMix { .. } | FuzzStep::BoundedLoop { .. } => {
                w(HoleTargetFamily::SlicesStringsRangesSimd)
            }
        };
    }
    score
}

/// Select `count` Profile v1 [`FuzzProgram`]s from a deterministic `2 * count`
/// pool, prioritized by match against `hole_ledger` weights.
pub fn select_hole_directed_v1_batch(
    seed: u64,
    count: usize,
    hole_ledger: &LoadedHoleLedger,
) -> Vec<FuzzProgram> {
    if count == 0 {
        return Vec::new();
    }
    let pool_size = count.saturating_mul(2).max(count);
    let pool = generate_fuzz_batch(seed, pool_size);
    let mut scored: Vec<(u64, usize, FuzzProgram)> = pool
        .into_iter()
        .enumerate()
        .map(|(pos, prog)| (score_v1_program_against_ledger(&prog, hole_ledger), pos, prog))
        .collect();
    scored.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let mut selected: Vec<FuzzProgram> =
        scored.into_iter().take(count).map(|(_, _, p)| p).collect();
    selected.sort_by_key(|p| p.index);
    selected
}

/// Regression probes for constructs (`Rvalue::aggregate_union`,
/// `CoreCallOp::num_count_zeros`, `CoreCallOp::ptr_wrapping_add`,
/// `CoreCallOp::ptr_slice_from_raw_parts`) that `anneal-rustc-capture` emits
/// but `tools/anneal-mir-eval/src/ir.rs` does not yet deserialize (held outside
/// default `fuzz_v2` batches until `anneal-mir-eval` supports them).
pub fn eval_schema_gap_probes() -> Vec<TraceTestCase> {
    vec![
        captured_v2_u32_case(
            "eval_gap_probe_union".to_string(),
            "eval_gap_union".to_string(),
            r#"#![no_std]

#[repr(C)]
pub union WordBytes {
    pub word: u32,
    pub bytes: [u8; 4],
}

#[inline(never)]
pub fn eval_gap_union(a: u32, b: u32, sel: u8) -> u32 {
    let mut u = WordBytes { word: a };
    let idx = (sel as usize) & 3;
    // SAFETY: Active `u32`/`[u8; 4]` bytes share identical 4-byte initialization.
    unsafe {
        u.bytes[idx] ^= (b & 0xFF) as u8;
        u.word
    }
}
"#
            .to_string(),
            "eval_gap_union",
            (0x1234_5678, 0x9ABC_DEF0, 1),
            "unsupported",
        ),
        captured_v2_u32_case(
            "eval_gap_probe_count_zeros".to_string(),
            "eval_gap_count_zeros".to_string(),
            r#"#![no_std]

#[inline(never)]
pub fn eval_gap_count_zeros(a: u32, b: u32, sel: u8) -> u32 {
    b.count_zeros() ^ a.rotate_left((sel & 31) as u32)
}
"#
            .to_string(),
            "eval_gap_count_zeros",
            (0x0F0F_F0F0, 0x00FF_00FF, 5),
            "unsupported",
        ),
        captured_v2_u32_case(
            "eval_gap_probe_ptr_wrapping_add".to_string(),
            "eval_gap_ptr_wrapping_add".to_string(),
            r#"#![no_std]

#[inline(never)]
pub fn eval_gap_ptr_wrapping_add(a: u32, _b: u32, sel: u8) -> u32 {
    let buf: [u8; 4] = a.to_le_bytes();
    let idx = (sel as usize) & 3;
    let p = (&raw const buf[0]).wrapping_add(idx);
    // SAFETY: `idx <= 3` lies inside the 4-byte `buf`.
    unsafe { *p as u32 }
}
"#
            .to_string(),
            "eval_gap_ptr_wrapping_add",
            (0x1122_3344, 0, 2),
            "unsupported",
        ),
        captured_v2_u32_case(
            "eval_gap_probe_slice_from_raw_parts".to_string(),
            "eval_gap_slice_from_raw_parts".to_string(),
            r#"#![no_std]

#[inline(never)]
pub fn eval_gap_slice_from_raw_parts(a: u32, _b: u32, _sel: u8) -> u32 {
    let buf: [u8; 4] = a.to_le_bytes();
    let slice_p: *const [u8] = core::ptr::slice_from_raw_parts((&raw const buf) as *const u8, 4);
    slice_p.len() as u32
}
"#
            .to_string(),
            "eval_gap_slice_from_raw_parts",
            (0x1122_3344, 0, 0),
            "unsupported",
        ),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generates_all_families_and_validates_inputs() {
        let progs = generate_v2_fuzz_programs(0xA11E_A202, 24, V2FuzzMode::AllocAndAdt, None);
        assert_eq!(progs.len(), 24);
        let families: std::collections::BTreeSet<_> = progs.iter().map(|p| p.family).collect();
        assert_eq!(families.len(), HoleTargetFamily::ALL.len());
        for p in &progs {
            assert_eq!(p.trace_case.lean_args.len(), 3);
            assert_eq!(p.trace_case.rust_arg_exprs.len(), 3);
            assert_eq!(p.trace_case.expected_class, ExpectedCaseClass::ConservativeOverApprox);
        }
        assert_eq!(eval_schema_gap_probes().len(), 4);
    }

    #[test]
    fn hole_ledger_biases_generated_v2_batch_deterministically() {
        let ledger = LoadedHoleLedger::parse_json_str(
            r#"{
              "schema": "anneal-correspondence-ledger/v1",
              "schema_version": 1,
              "zone": "public",
              "profiles": [{
                "profile_version": "v2",
                "constructs": [{
                  "construct_key": "MirTy::adtEnum",
                  "category": "MirTy",
                  "facet": "soundness",
                  "state": "UNAUDITED_DEBT",
                  "scope_kind": "DOMAIN_CANARY_ONLY",
                  "hole_priority": {"score": 100.0, "tier": "P0", "quiescent": true, "soundness_risk": "high"}
                }]
              }]
            }"#,
        )
        .unwrap();

        let a = generate_v2_fuzz_programs(0x5555, 20, V2FuzzMode::AllocAndAdt, Some(&ledger));
        let b = generate_v2_fuzz_programs(0x5555, 20, V2FuzzMode::AllocAndAdt, Some(&ledger));
        assert_eq!(
            a.iter().map(|p| p.trace_case.id.clone()).collect::<Vec<_>>(),
            b.iter().map(|p| p.trace_case.id.clone()).collect::<Vec<_>>()
        );
        let adt_hits =
            a.iter().filter(|p| p.family == HoleTargetFamily::AdtEnumOptionResultTry).count();
        assert!(adt_hits >= 10, "expected >=10 ADT-biased hits out of 20, got {adt_hits}");
    }

    #[test]
    fn hole_directed_v1_selection_keeps_highest_scoring_pool_programs() {
        let ledger = LoadedHoleLedger::parse_json_str(
            r#"{
              "schema": "anneal-correspondence-ledger/v1",
              "schema_version": 1,
              "profiles": [{
                "profile_version": "v2",
                "constructs": [{
                  "construct_key": "TerminatorKind::drop",
                  "category": "TerminatorKind",
                  "state": "UNAUDITED_DEBT",
                  "scope_kind": "DOMAIN_CANARY_ONLY",
                  "hole_priority": {"score": 95.0, "tier": "P0", "quiescent": true}
                }]
              }]
            }"#,
        )
        .unwrap();
        let (seed, count) = (0x9876_5432u64, 6usize);
        let selected = select_hole_directed_v1_batch(seed, count, &ledger);
        assert_eq!(selected.len(), count);
        assert!(selected.windows(2).all(|w| w[0].index < w[1].index));

        let pool = generate_fuzz_batch(seed, count * 2);
        let chosen: std::collections::BTreeSet<_> = selected.iter().map(|p| p.index).collect();
        let min_selected =
            selected.iter().map(|p| score_v1_program_against_ledger(p, &ledger)).min().unwrap();
        let max_rejected = pool
            .iter()
            .filter(|p| !chosen.contains(&p.index))
            .map(|p| score_v1_program_against_ledger(p, &ledger))
            .max()
            .unwrap();
        assert!(
            min_selected >= max_rejected,
            "selected min score {min_selected} < rejected max score {max_rejected}"
        );
        assert!(select_hole_directed_v1_batch(seed, 0, &ledger).is_empty());
    }
}
