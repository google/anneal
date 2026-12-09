// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri (`-Zmiri-tree-borrows`) + Lean `evalStepV2` (`decide +kernel`)
//! negative UB and abort probes targeting previously zero-coverage Profile v2
//! surfaces:
//!
//! 1. `core::mem::zeroed` on invalid types (`&u8`, `&mut u8`, `NonZero<u8>`,
//!    `NonZero<u32>`, non-zero-discriminant enum, plus capture-refused
//!    `NonNull<u8>`), alongside valid positive `mem::zeroed::<u32>()` and
//!    `mem::zeroed::<bool>()`.
//! 2. `core::num::NonZero::new_unchecked(0)` across unsigned and signed widths
//!    (`u8`, `u16`, `u32`, `u64`, `usize`, `i8`, `i16`, `i32`, `i64`, `isize`),
//!    alongside positive non-zero controls.
//! 3. `slice::get_unchecked` out-of-bounds across `Index`, `Range` (OOB end and
//!    inverted `start > end`), `RangeFrom`, and `RangeTo`, alongside positive
//!    in-bounds controls.
//! 4. Stack `StorageDead` use-after-free (reading and writing through a raw
//!    pointer escaped from an inner lexical block), alongside an in-scope
//!    positive control.
//! 5. Integer `div`/`rem` by `0` and `i32::MIN / -1` / `i32::MIN % -1`:
//!    checked Rust operators (Miri panic vs. Lean `.aborted`), unchecked
//!    division/remainder via `NonZero::new_unchecked(0)` (Miri UB vs. Lean
//!    `.undefined`), plus direct Lean `decide +kernel` checks of raw MIR
//!    `BinOp.div` / `BinOp.rem` faulting `.undefined` on zero divisor and
//!    `i32::MIN / -1`.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery, LeanScalarVal,
        LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, ExpectedMiriOutcome, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
    observed_to_leg, render_lean_query_literal, scalar_val, width_str,
};

const EXTRA_LEAN_HELPERS: &str = "\
private noncomputable def isSignedScalar (w : IntWidth) (bits : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width w && sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false

private noncomputable def isAborted : Option (StepResult State TerminalOut) → Bool
  | some (.done (.aborted _)) => true
  | _ => false

private noncomputable def isUnsupported : Option (StepResult State TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
";

const PROFILE_V2_UB_DEFS: &str = r#"
use core::num::NonZero;

#[repr(u8)]
#[derive(Copy, Clone)]
pub enum NonZeroTag {
    A = 1,
    B = 2,
}

// --- 1. core::mem::zeroed on valid and invalid types ---

pub fn v2_zeroed_u32_ok() -> u32 {
    unsafe { core::mem::zeroed::<u32>() }
}

pub fn v2_zeroed_bool_ok() -> u8 {
    let b: bool = unsafe { core::mem::zeroed::<bool>() };
    b as u8
}

#[allow(invalid_value)]
pub fn v2_zeroed_shared_ref_invalid() -> u8 {
    let r: &u8 = unsafe { core::mem::zeroed::<&u8>() };
    *r
}

#[allow(invalid_value)]
pub fn v2_zeroed_mut_ref_invalid() -> u8 {
    let r: &mut u8 = unsafe { core::mem::zeroed::<&mut u8>() };
    *r
}

#[allow(invalid_value)]
pub fn v2_zeroed_nonzero_u8_invalid() -> u8 {
    let nz: NonZero<u8> = unsafe { core::mem::zeroed::<NonZero<u8>>() };
    nz.get()
}

#[allow(invalid_value)]
pub fn v2_zeroed_nonzero_u32_invalid() -> u32 {
    let nz: NonZero<u32> = unsafe { core::mem::zeroed::<NonZero<u32>>() };
    nz.get()
}

#[allow(invalid_value)]
pub fn v2_zeroed_nonzero_enum_invalid() -> u8 {
    let t: NonZeroTag = unsafe { core::mem::zeroed::<NonZeroTag>() };
    t as u8
}

// --- 2. NonZero::new_unchecked(0) across widths ---

pub fn v2_nz_u8(v: u8) -> u8 {
    unsafe { NonZero::<u8>::new_unchecked(v) }.get()
}

pub fn v2_nz_u16(v: u16) -> u16 {
    unsafe { NonZero::<u16>::new_unchecked(v) }.get()
}

pub fn v2_nz_u32(v: u32) -> u32 {
    unsafe { NonZero::<u32>::new_unchecked(v) }.get()
}

pub fn v2_nz_u64(v: u64) -> u64 {
    unsafe { NonZero::<u64>::new_unchecked(v) }.get()
}

pub fn v2_nz_usize(v: usize) -> usize {
    unsafe { NonZero::<usize>::new_unchecked(v) }.get()
}

pub fn v2_nz_i8(v: i8) -> i8 {
    unsafe { NonZero::<i8>::new_unchecked(v) }.get()
}

pub fn v2_nz_i16(v: i16) -> i16 {
    unsafe { NonZero::<i16>::new_unchecked(v) }.get()
}

pub fn v2_nz_i32(v: i32) -> i32 {
    unsafe { NonZero::<i32>::new_unchecked(v) }.get()
}

pub fn v2_nz_i64(v: i64) -> i64 {
    unsafe { NonZero::<i64>::new_unchecked(v) }.get()
}

pub fn v2_nz_isize(v: isize) -> isize {
    unsafe { NonZero::<isize>::new_unchecked(v) }.get()
}

// --- 3. slice::get_unchecked out-of-bounds ---

pub fn v2_slice_get_unchecked_index(s: &[u8], idx: usize) -> u8 {
    *unsafe { s.get_unchecked(idx) }
}

pub fn v2_slice_get_unchecked_range(s: &[u8], start: usize, end: usize) -> usize {
    unsafe { s.get_unchecked(start..end) }.len()
}

pub fn v2_slice_get_unchecked_range_from(s: &[u8], start: usize) -> usize {
    unsafe { s.get_unchecked(start..) }.len()
}

pub fn v2_slice_get_unchecked_range_to(s: &[u8], end: usize) -> usize {
    unsafe { s.get_unchecked(..end) }.len()
}

// --- 4. Stack StorageDead use-after-free ---

pub fn v2_stack_raw_ptr_in_scope_ok(init: u8, delta: u8) -> u8 {
    let mut x = init;
    let p: *mut u8 = &raw mut x;
    unsafe {
        *p = (*p).wrapping_add(delta);
        *p
    }
}

pub fn v2_storage_dead_read_uaf_ub(v: u8) -> u8 {
    let p: *const u8;
    {
        let x: u8 = v;
        p = &raw const x;
    }
    unsafe { *p }
}

pub fn v2_storage_dead_write_uaf_ub(v: u8) -> u8 {
    let p: *mut u8;
    {
        let mut x: u8 = v;
        p = &raw mut x;
    }
    unsafe {
        *p = 99;
    }
    0
}

pub fn v2_storage_dead_u32_read_uaf_ub(v: u32) -> u32 {
    let p: *const u32;
    {
        let x: u32 = v;
        p = &raw const x;
    }
    unsafe { *p }
}

// --- 5. Integer div / rem by 0 and i32::MIN / -1 ---

pub fn v2_u32_div(a: u32, b: u32) -> u32 {
    a / b
}

pub fn v2_u32_rem(a: u32, b: u32) -> u32 {
    a % b
}

pub fn v2_i32_div(a: i32, b: i32) -> i32 {
    a / b
}

pub fn v2_i32_rem(a: i32, b: i32) -> i32 {
    a % b
}

pub fn v2_u32_div_ceil(a: u32, b: u32) -> u32 {
    a.div_ceil(b)
}

pub fn v2_u32_div_by_unchecked_nonzero(a: u32, d: u32) -> u32 {
    let nz = unsafe { NonZero::<u32>::new_unchecked(d) };
    a / nz.get()
}

pub fn v2_u32_rem_by_unchecked_nonzero(a: u32, d: u32) -> u32 {
    let nz = unsafe { NonZero::<u32>::new_unchecked(d) };
    a % nz.get()
}
"#;

const PROFILE_V2_UB_MIRI_WRAPPERS: &str = r#"
pub fn miri_zeroed_u32_ok() -> u32 {
    v2_zeroed_u32_ok()
}

pub fn miri_zeroed_bool_ok() -> u8 {
    v2_zeroed_bool_ok()
}

pub fn miri_zeroed_shared_ref_invalid() -> u8 {
    v2_zeroed_shared_ref_invalid()
}

pub fn miri_zeroed_mut_ref_invalid() -> u8 {
    v2_zeroed_mut_ref_invalid()
}

pub fn miri_zeroed_nonzero_u8_invalid() -> u8 {
    v2_zeroed_nonzero_u8_invalid()
}

pub fn miri_zeroed_nonzero_u32_invalid() -> u32 {
    v2_zeroed_nonzero_u32_invalid()
}

pub fn miri_zeroed_nonzero_enum_invalid() -> u8 {
    v2_zeroed_nonzero_enum_invalid()
}

pub fn miri_nz_u8_ok() -> u8 {
    v2_nz_u8(core::hint::black_box(7))
}

pub fn miri_nz_u32_ok() -> u32 {
    v2_nz_u32(core::hint::black_box(42))
}

pub fn miri_nz_i32_ok() -> i32 {
    v2_nz_i32(core::hint::black_box(-5))
}

pub fn miri_nz_u8_zero_ub() -> u8 {
    v2_nz_u8(core::hint::black_box(0))
}

pub fn miri_nz_u16_zero_ub() -> u16 {
    v2_nz_u16(core::hint::black_box(0))
}

pub fn miri_nz_u32_zero_ub() -> u32 {
    v2_nz_u32(core::hint::black_box(0))
}

pub fn miri_nz_u64_zero_ub() -> u64 {
    v2_nz_u64(core::hint::black_box(0))
}

pub fn miri_nz_usize_zero_ub() -> usize {
    v2_nz_usize(core::hint::black_box(0))
}

pub fn miri_nz_i8_zero_ub() -> i8 {
    v2_nz_i8(core::hint::black_box(0))
}

pub fn miri_nz_i16_zero_ub() -> i16 {
    v2_nz_i16(core::hint::black_box(0))
}

pub fn miri_nz_i32_zero_ub() -> i32 {
    v2_nz_i32(core::hint::black_box(0))
}

pub fn miri_nz_i64_zero_ub() -> i64 {
    v2_nz_i64(core::hint::black_box(0))
}

pub fn miri_nz_isize_zero_ub() -> isize {
    v2_nz_isize(core::hint::black_box(0))
}

pub fn miri_slice_index_ok() -> u8 {
    v2_slice_get_unchecked_index(core::hint::black_box(&[10u8, 42, 22]), core::hint::black_box(1))
}

pub fn miri_slice_range_ok() -> usize {
    v2_slice_get_unchecked_range(
        core::hint::black_box(&[10u8, 42, 22]),
        core::hint::black_box(1),
        core::hint::black_box(3),
    )
}

pub fn miri_slice_range_from_ok() -> usize {
    v2_slice_get_unchecked_range_from(
        core::hint::black_box(&[10u8, 42, 22]),
        core::hint::black_box(1),
    )
}

pub fn miri_slice_range_to_ok() -> usize {
    v2_slice_get_unchecked_range_to(
        core::hint::black_box(&[10u8, 42, 22]),
        core::hint::black_box(2),
    )
}

pub fn miri_slice_index_oob_ub() -> u8 {
    v2_slice_get_unchecked_index(core::hint::black_box(&[10u8, 42, 22]), core::hint::black_box(3))
}

pub fn miri_slice_range_oob_end_ub() -> usize {
    v2_slice_get_unchecked_range(
        core::hint::black_box(&[10u8, 42, 22]),
        core::hint::black_box(1),
        core::hint::black_box(4),
    )
}

pub fn miri_slice_range_inverted_ub() -> usize {
    v2_slice_get_unchecked_range(
        core::hint::black_box(&[10u8, 42, 22]),
        core::hint::black_box(2),
        core::hint::black_box(1),
    )
}

pub fn miri_slice_range_from_oob_ub() -> usize {
    v2_slice_get_unchecked_range_from(
        core::hint::black_box(&[10u8, 42, 22]),
        core::hint::black_box(4),
    )
}

pub fn miri_slice_range_to_oob_ub() -> usize {
    v2_slice_get_unchecked_range_to(
        core::hint::black_box(&[10u8, 42, 22]),
        core::hint::black_box(4),
    )
}

pub fn miri_stack_raw_ptr_in_scope_ok() -> u8 {
    v2_stack_raw_ptr_in_scope_ok(core::hint::black_box(10), core::hint::black_box(32))
}

pub fn miri_storage_dead_read_uaf_ub() -> u8 {
    v2_storage_dead_read_uaf_ub(core::hint::black_box(42))
}

pub fn miri_storage_dead_write_uaf_ub() -> u8 {
    v2_storage_dead_write_uaf_ub(core::hint::black_box(1))
}

pub fn miri_storage_dead_u32_read_uaf_ub() -> u32 {
    v2_storage_dead_u32_read_uaf_ub(core::hint::black_box(0x1234_5678))
}

pub fn miri_u32_div_ok() -> u32 {
    v2_u32_div(core::hint::black_box(20), core::hint::black_box(3))
}

pub fn miri_u32_rem_ok() -> u32 {
    v2_u32_rem(core::hint::black_box(20), core::hint::black_box(3))
}

pub fn miri_i32_div_ok() -> i32 {
    v2_i32_div(core::hint::black_box(-7), core::hint::black_box(2))
}

pub fn miri_i32_rem_ok() -> i32 {
    v2_i32_rem(core::hint::black_box(-7), core::hint::black_box(2))
}

pub fn miri_u32_div_by_zero_aborts() -> u32 {
    v2_u32_div(core::hint::black_box(10), core::hint::black_box(0))
}

pub fn miri_u32_rem_by_zero_aborts() -> u32 {
    v2_u32_rem(core::hint::black_box(10), core::hint::black_box(0))
}

pub fn miri_i32_div_by_zero_aborts() -> i32 {
    v2_i32_div(core::hint::black_box(10), core::hint::black_box(0))
}

pub fn miri_i32_rem_by_zero_aborts() -> i32 {
    v2_i32_rem(core::hint::black_box(10), core::hint::black_box(0))
}

pub fn miri_i32_min_div_neg_one_aborts() -> i32 {
    v2_i32_div(core::hint::black_box(i32::MIN), core::hint::black_box(-1))
}

pub fn miri_i32_min_rem_neg_one_aborts() -> i32 {
    v2_i32_rem(core::hint::black_box(i32::MIN), core::hint::black_box(-1))
}

pub fn miri_u32_div_ceil_ok() -> u32 {
    v2_u32_div_ceil(core::hint::black_box(10), core::hint::black_box(3))
}

pub fn miri_u32_div_ceil_by_zero_aborts() -> u32 {
    v2_u32_div_ceil(core::hint::black_box(10), core::hint::black_box(0))
}

pub fn miri_u32_div_by_unchecked_nonzero_ok() -> u32 {
    v2_u32_div_by_unchecked_nonzero(core::hint::black_box(20), core::hint::black_box(3))
}

pub fn miri_u32_div_by_unchecked_nonzero_zero_ub() -> u32 {
    v2_u32_div_by_unchecked_nonzero(core::hint::black_box(10), core::hint::black_box(0))
}

pub fn miri_u32_rem_by_unchecked_nonzero_zero_ub() -> u32 {
    v2_u32_rem_by_unchecked_nonzero(core::hint::black_box(10), core::hint::black_box(0))
}
"#;

const CAPTURE_REFUSED_NONNULL_ZEROED_SRC: &str = r#"
#[allow(invalid_value)]
pub fn v2_zeroed_nonnull_u8_invalid() -> *mut u8 {
    let nn: core::ptr::NonNull<u8> = unsafe { core::mem::zeroed::<core::ptr::NonNull<u8>>() };
    nn.as_ptr()
}
"#;

fn s_unsigned(w: LeanIntWidth, bits: u128) -> LeanVal {
    scalar_val(w, bits)
}

fn s_signed(w: LeanIntWidth, bits: u128) -> LeanVal {
    LeanVal::Scalar(LeanScalarVal { width: w, signed: true, bits })
}

fn slice_u8_query(extra_args: Vec<LeanVal>) -> LeanQuery {
    let mut args = vec![LeanVal::SlicePtr {
        ptr: LeanPtrVal { alloc_id: Some(2), offset_bytes: 0, width: LeanIntWidth::Isize },
        len: 3,
    }];
    args.extend(extra_args);
    LeanQuery {
        args,
        caller_mem: vec![LeanAllocation {
            alloc_id: 2,
            align_log2: 0,
            mutability: LeanMutability::Shared,
            bytes: le_bytes_with_prov(&[10, 42, 22], None),
            live: true,
        }],
    }
}

#[derive(Clone, Copy)]
enum SurfaceProbeKind {
    OkUnsigned(LeanIntWidth, IntKind, u128),
    OkSigned(LeanIntWidth, IntKind, u128),
    /// Both live Miri and Lean `evalStepV2` fault UB (`.fault .undefined`).
    Ub,
    /// Live Miri panics (or faults UB); Lean `evalStepV2` fails closed with
    /// `.fault .unsupported` (never `.done (.returned _)`).
    UnsupportedFailClosedPanicOrUb,
    /// Checked Rust panic/abort: live Miri panics and Lean `evalStepV2`
    /// terminates cleanly with `.done (.aborted _)`.
    AbortPanics,
}

#[test]
fn profile_v2_ub_surfaces_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-v2-ub-surfaces-")
        .tempdir()
        .expect("create profile_v2_ub_surfaces differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("v2_ub_surfaces_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("profile_v2_ub_surfaces.rs");
    fs::write(&src_path, PROFILE_V2_UB_DEFS).expect("write profile_v2_ub_surfaces.rs");

    let selected = [
        "v2_zeroed_u32_ok",
        "v2_zeroed_bool_ok",
        "v2_zeroed_shared_ref_invalid",
        "v2_zeroed_mut_ref_invalid",
        "v2_zeroed_nonzero_u8_invalid",
        "v2_zeroed_nonzero_u32_invalid",
        "v2_zeroed_nonzero_enum_invalid",
        "v2_nz_u8",
        "v2_nz_u16",
        "v2_nz_u32",
        "v2_nz_u64",
        "v2_nz_usize",
        "v2_nz_i8",
        "v2_nz_i16",
        "v2_nz_i32",
        "v2_nz_i64",
        "v2_nz_isize",
        "v2_slice_get_unchecked_index",
        "v2_slice_get_unchecked_range",
        "v2_slice_get_unchecked_range_from",
        "v2_slice_get_unchecked_range_to",
        "v2_stack_raw_ptr_in_scope_ok",
        "v2_storage_dead_read_uaf_ub",
        "v2_storage_dead_write_uaf_ub",
        "v2_storage_dead_u32_read_uaf_ub",
        "v2_u32_div",
        "v2_u32_rem",
        "v2_i32_div",
        "v2_i32_rem",
        "v2_u32_div_ceil",
        "v2_u32_div_by_unchecked_nonzero",
        "v2_u32_rem_by_unchecked_nonzero",
    ];
    let compiled =
        env.capture_and_compile_v2(&cap_dir, "profile_v2_ub_surfaces", &src_path, &selected);

    // Also verify `core::mem::zeroed::<NonNull<u8>>()` fails closed at capture
    // time (while live Miri rejects it).
    let nonnull_src = cap_dir.join("zeroed_nonnull_refused.rs");
    fs::write(&nonnull_src, CAPTURE_REFUSED_NONNULL_ZEROED_SRC)
        .expect("write zeroed_nonnull_refused.rs");
    let nonnull_cap_out = env.run_capture(
        &cap_dir,
        "zeroed_nonnull_refused",
        &nonnull_src,
        &["v2_zeroed_nonnull_u8_invalid"],
    );
    assert!(
        !nonnull_cap_out.status.success(),
        "expected capture to refuse mem::zeroed::<NonNull<u8>>():\n{}",
        String::from_utf8_lossy(&nonnull_cap_out.stdout),
    );
    let nonnull_refusal: Value = serde_json::from_slice(&nonnull_cap_out.stdout)
        .expect("parse NonNull zeroed capture refusal JSON");
    assert_eq!(nonnull_refusal["status"], "unsupported", "{nonnull_refusal}");

    let q1u =
        |w: LeanIntWidth, v: u128| LeanQuery { args: vec![s_unsigned(w, v)], caller_mem: vec![] };
    let q1s =
        |w: LeanIntWidth, v: u128| LeanQuery { args: vec![s_signed(w, v)], caller_mem: vec![] };
    let q2u = |w: LeanIntWidth, a: u128, b: u128| LeanQuery {
        args: vec![s_unsigned(w, a), s_unsigned(w, b)],
        caller_mem: vec![],
    };
    let q2s = |w: LeanIntWidth, a: u128, b: u128| LeanQuery {
        args: vec![s_signed(w, a), s_signed(w, b)],
        caller_mem: vec![],
    };

    let neg5_i32_bits = u128::from((-5i32) as u32);
    let neg7_i32_bits = u128::from((-7i32) as u32);
    let neg3_i32_bits = u128::from((-3i32) as u32);
    let neg1_i32_bits = u128::from((-1i32) as u32);
    let i32_min_bits = u128::from(i32::MIN as u32);

    let probes: [(&str, &str, LeanQuery, SurfaceProbeKind); 48] = [
        // 1. mem::zeroed
        (
            "zeroed_u32_ok",
            "v2_zeroed_u32_ok",
            LeanQuery::empty(),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::I32, IntKind::U32, 0),
        ),
        (
            "zeroed_bool_ok",
            "v2_zeroed_bool_ok",
            LeanQuery::empty(),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::I8, IntKind::U8, 0),
        ),
        (
            "zeroed_shared_ref_invalid",
            "v2_zeroed_shared_ref_invalid",
            LeanQuery::empty(),
            SurfaceProbeKind::UnsupportedFailClosedPanicOrUb,
        ),
        (
            "zeroed_mut_ref_invalid",
            "v2_zeroed_mut_ref_invalid",
            LeanQuery::empty(),
            SurfaceProbeKind::UnsupportedFailClosedPanicOrUb,
        ),
        (
            "zeroed_nonzero_u8_invalid",
            "v2_zeroed_nonzero_u8_invalid",
            LeanQuery::empty(),
            SurfaceProbeKind::UnsupportedFailClosedPanicOrUb,
        ),
        (
            "zeroed_nonzero_u32_invalid",
            "v2_zeroed_nonzero_u32_invalid",
            LeanQuery::empty(),
            SurfaceProbeKind::UnsupportedFailClosedPanicOrUb,
        ),
        (
            "zeroed_nonzero_enum_invalid",
            "v2_zeroed_nonzero_enum_invalid",
            LeanQuery::empty(),
            SurfaceProbeKind::UnsupportedFailClosedPanicOrUb,
        ),
        // 2. NonZero::new_unchecked
        (
            "nz_u8_ok",
            "v2_nz_u8",
            q1u(LeanIntWidth::I8, 7),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::I8, IntKind::U8, 7),
        ),
        (
            "nz_u32_ok",
            "v2_nz_u32",
            q1u(LeanIntWidth::I32, 42),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::I32, IntKind::U32, 42),
        ),
        (
            "nz_i32_ok",
            "v2_nz_i32",
            q1s(LeanIntWidth::I32, neg5_i32_bits),
            SurfaceProbeKind::OkSigned(LeanIntWidth::I32, IntKind::I32, neg5_i32_bits),
        ),
        ("nz_u8_zero_ub", "v2_nz_u8", q1u(LeanIntWidth::I8, 0), SurfaceProbeKind::Ub),
        ("nz_u16_zero_ub", "v2_nz_u16", q1u(LeanIntWidth::I16, 0), SurfaceProbeKind::Ub),
        ("nz_u32_zero_ub", "v2_nz_u32", q1u(LeanIntWidth::I32, 0), SurfaceProbeKind::Ub),
        ("nz_u64_zero_ub", "v2_nz_u64", q1u(LeanIntWidth::I64, 0), SurfaceProbeKind::Ub),
        ("nz_usize_zero_ub", "v2_nz_usize", q1u(LeanIntWidth::Isize, 0), SurfaceProbeKind::Ub),
        ("nz_i8_zero_ub", "v2_nz_i8", q1s(LeanIntWidth::I8, 0), SurfaceProbeKind::Ub),
        ("nz_i16_zero_ub", "v2_nz_i16", q1s(LeanIntWidth::I16, 0), SurfaceProbeKind::Ub),
        ("nz_i32_zero_ub", "v2_nz_i32", q1s(LeanIntWidth::I32, 0), SurfaceProbeKind::Ub),
        ("nz_i64_zero_ub", "v2_nz_i64", q1s(LeanIntWidth::I64, 0), SurfaceProbeKind::Ub),
        ("nz_isize_zero_ub", "v2_nz_isize", q1s(LeanIntWidth::Isize, 0), SurfaceProbeKind::Ub),
        // 3. slice::get_unchecked
        (
            "slice_index_ok",
            "v2_slice_get_unchecked_index",
            slice_u8_query(vec![s_unsigned(LeanIntWidth::Isize, 1)]),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::I8, IntKind::U8, 42),
        ),
        (
            "slice_range_ok",
            "v2_slice_get_unchecked_range",
            slice_u8_query(vec![
                s_unsigned(LeanIntWidth::Isize, 1),
                s_unsigned(LeanIntWidth::Isize, 3),
            ]),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::Isize, IntKind::Usize, 2),
        ),
        (
            "slice_range_from_ok",
            "v2_slice_get_unchecked_range_from",
            slice_u8_query(vec![s_unsigned(LeanIntWidth::Isize, 1)]),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::Isize, IntKind::Usize, 2),
        ),
        (
            "slice_range_to_ok",
            "v2_slice_get_unchecked_range_to",
            slice_u8_query(vec![s_unsigned(LeanIntWidth::Isize, 2)]),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::Isize, IntKind::Usize, 2),
        ),
        (
            "slice_index_oob_ub",
            "v2_slice_get_unchecked_index",
            slice_u8_query(vec![s_unsigned(LeanIntWidth::Isize, 3)]),
            SurfaceProbeKind::Ub,
        ),
        (
            "slice_range_oob_end_ub",
            "v2_slice_get_unchecked_range",
            slice_u8_query(vec![
                s_unsigned(LeanIntWidth::Isize, 1),
                s_unsigned(LeanIntWidth::Isize, 4),
            ]),
            SurfaceProbeKind::Ub,
        ),
        (
            "slice_range_inverted_ub",
            "v2_slice_get_unchecked_range",
            slice_u8_query(vec![
                s_unsigned(LeanIntWidth::Isize, 2),
                s_unsigned(LeanIntWidth::Isize, 1),
            ]),
            SurfaceProbeKind::Ub,
        ),
        (
            "slice_range_from_oob_ub",
            "v2_slice_get_unchecked_range_from",
            slice_u8_query(vec![s_unsigned(LeanIntWidth::Isize, 4)]),
            SurfaceProbeKind::Ub,
        ),
        (
            "slice_range_to_oob_ub",
            "v2_slice_get_unchecked_range_to",
            slice_u8_query(vec![s_unsigned(LeanIntWidth::Isize, 4)]),
            SurfaceProbeKind::Ub,
        ),
        // 4. Stack StorageDead use-after-free
        (
            "stack_raw_ptr_in_scope_ok",
            "v2_stack_raw_ptr_in_scope_ok",
            q2u(LeanIntWidth::I8, 10, 32),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::I8, IntKind::U8, 42),
        ),
        (
            "storage_dead_read_uaf_ub",
            "v2_storage_dead_read_uaf_ub",
            q1u(LeanIntWidth::I8, 42),
            SurfaceProbeKind::Ub,
        ),
        (
            "storage_dead_write_uaf_ub",
            "v2_storage_dead_write_uaf_ub",
            q1u(LeanIntWidth::I8, 1),
            SurfaceProbeKind::Ub,
        ),
        (
            "storage_dead_u32_read_uaf_ub",
            "v2_storage_dead_u32_read_uaf_ub",
            q1u(LeanIntWidth::I32, 0x1234_5678),
            SurfaceProbeKind::Ub,
        ),
        // 5. Integer div / rem
        (
            "u32_div_ok",
            "v2_u32_div",
            q2u(LeanIntWidth::I32, 20, 3),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::I32, IntKind::U32, 6),
        ),
        (
            "u32_rem_ok",
            "v2_u32_rem",
            q2u(LeanIntWidth::I32, 20, 3),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::I32, IntKind::U32, 2),
        ),
        (
            "i32_div_ok",
            "v2_i32_div",
            q2s(LeanIntWidth::I32, neg7_i32_bits, 2),
            SurfaceProbeKind::OkSigned(LeanIntWidth::I32, IntKind::I32, neg3_i32_bits),
        ),
        (
            "i32_rem_ok",
            "v2_i32_rem",
            q2s(LeanIntWidth::I32, neg7_i32_bits, 2),
            SurfaceProbeKind::OkSigned(LeanIntWidth::I32, IntKind::I32, neg1_i32_bits),
        ),
        (
            "u32_div_by_zero_aborts",
            "v2_u32_div",
            q2u(LeanIntWidth::I32, 10, 0),
            SurfaceProbeKind::AbortPanics,
        ),
        (
            "u32_rem_by_zero_aborts",
            "v2_u32_rem",
            q2u(LeanIntWidth::I32, 10, 0),
            SurfaceProbeKind::AbortPanics,
        ),
        (
            "i32_div_by_zero_aborts",
            "v2_i32_div",
            q2s(LeanIntWidth::I32, 10, 0),
            SurfaceProbeKind::AbortPanics,
        ),
        (
            "i32_rem_by_zero_aborts",
            "v2_i32_rem",
            q2s(LeanIntWidth::I32, 10, 0),
            SurfaceProbeKind::AbortPanics,
        ),
        (
            "i32_min_div_neg_one_aborts",
            "v2_i32_div",
            q2s(LeanIntWidth::I32, i32_min_bits, neg1_i32_bits),
            SurfaceProbeKind::AbortPanics,
        ),
        (
            "i32_min_rem_neg_one_aborts",
            "v2_i32_rem",
            q2s(LeanIntWidth::I32, i32_min_bits, neg1_i32_bits),
            SurfaceProbeKind::AbortPanics,
        ),
        (
            "u32_div_ceil_ok",
            "v2_u32_div_ceil",
            q2u(LeanIntWidth::I32, 10, 3),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::I32, IntKind::U32, 4),
        ),
        (
            "u32_div_ceil_by_zero_aborts",
            "v2_u32_div_ceil",
            q2u(LeanIntWidth::I32, 10, 0),
            SurfaceProbeKind::UnsupportedFailClosedPanicOrUb,
        ),
        (
            "u32_div_by_unchecked_nonzero_ok",
            "v2_u32_div_by_unchecked_nonzero",
            q2u(LeanIntWidth::I32, 20, 3),
            SurfaceProbeKind::OkUnsigned(LeanIntWidth::I32, IntKind::U32, 6),
        ),
        (
            "u32_div_by_unchecked_nonzero_zero_ub",
            "v2_u32_div_by_unchecked_nonzero",
            q2u(LeanIntWidth::I32, 10, 0),
            SurfaceProbeKind::Ub,
        ),
        (
            "u32_rem_by_unchecked_nonzero_zero_ub",
            "v2_u32_rem_by_unchecked_nonzero",
            q2u(LeanIntWidth::I32, 10, 0),
            SurfaceProbeKind::Ub,
        ),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n{EXTRA_LEAN_HELPERS}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            SurfaceProbeKind::OkUnsigned(w, _, bits) => {
                format!("isScalar {} {bits} (runCase prog_{func} {q_lit})", width_str(w).0)
            }
            SurfaceProbeKind::OkSigned(w, _, bits) => {
                format!("isSignedScalar {} {bits} (runCase prog_{func} {q_lit})", width_str(w).0)
            }
            SurfaceProbeKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
            SurfaceProbeKind::UnsupportedFailClosedPanicOrUb => {
                format!("isUnsupported (runCase prog_{func} {q_lit})")
            }
            SurfaceProbeKind::AbortPanics => format!("isAborted (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    // Also verify directly in the Lean kernel that raw MIR `BinOp.div` /
    // `BinOp.rem` (without a preceding `Assert` terminator) fault `.undefined`
    // on divisor `0` and `i32::MIN / -1` / `i32::MIN % -1`.
    batch_lean.push_str(
        r#"
private noncomputable def rawDivRemUbCheck (op : BinOp) (signed : Bool) (l r : Nat) : Bool :=
  let ty : MirTy := .int .i32 signed
  let prog : Program := {
    pointerWidthBits := 64
    mirProfileVersion := 2
    scope := .unit
    entryDefId := 0
    bodies := [{
      argumentCount := 2
      identity := "raw_div_rem_ub"
      locals := [ty, ty, ty]
      basicBlocks := [{
        statements := [.assign ⟨0, []⟩ (.binaryOp op (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))]
        terminator := .return_
      }]
    }]
  }
  let q : Query := {
    args := [
      .scalar ⟨.i32, signed, BitVec.ofNat 128 l⟩,
      .scalar ⟨.i32, signed, BitVec.ofNat 128 r⟩
    ]
  }
  isUb (runCase prog q)

theorem raw_mir_u32_div_zero_ub : rawDivRemUbCheck .div false 10 0 = true := by decide +kernel
theorem raw_mir_u32_rem_zero_ub : rawDivRemUbCheck .rem false 10 0 = true := by decide +kernel
theorem raw_mir_i32_div_zero_ub : rawDivRemUbCheck .div true 10 0 = true := by decide +kernel
theorem raw_mir_i32_rem_zero_ub : rawDivRemUbCheck .rem true 10 0 = true := by decide +kernel
theorem raw_mir_i32_min_div_neg1_ub :
    rawDivRemUbCheck .div true 2147483648 4294967295 = true := by decide +kernel
theorem raw_mir_i32_min_rem_neg1_ub :
    rawDivRemUbCheck .rem true 2147483648 4294967295 = true := by decide +kernel
"#,
    );
    env.check_lean_file(
        &cap_dir,
        &compiled.lean_path,
        "ProfileV2UbSurfacesMatrix.lean",
        &batch_lean,
    );

    let miri_src_path = work_dir.join("profile_v2_ub_surfaces_miri.rs");
    fs::write(&miri_src_path, format!("{PROFILE_V2_UB_DEFS}\n{PROFILE_V2_UB_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            match *kind {
                SurfaceProbeKind::OkUnsigned(_, ik, bits)
                | SurfaceProbeKind::OkSigned(_, ik, bits) => mk_miri_case(
                    id,
                    &miri_src_path,
                    &miri_fn,
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: ik, bits }),
                ),
                SurfaceProbeKind::Ub => {
                    mk_miri_case(id, &miri_src_path, &miri_fn, Expectation::Ub, None)
                }
                SurfaceProbeKind::UnsupportedFailClosedPanicOrUb => mk_miri_case(
                    id,
                    &miri_src_path,
                    &miri_fn,
                    Expectation::UnsupportedControl,
                    None,
                ),
                SurfaceProbeKind::AbortPanics => {
                    let mut c = mk_miri_case(
                        id,
                        &miri_src_path,
                        &miri_fn,
                        Expectation::UnsupportedControl,
                        None,
                    );
                    c.expected_miri = Some(ExpectedMiriOutcome::Panic);
                    c
                }
            }
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for Profile v2 UB surfaces probes");

    for (id, func, query, kind) in &probes {
        let miri = &miri_outcomes[*id];
        match *kind {
            SurfaceProbeKind::OkUnsigned(_, ik, bits) | SurfaceProbeKind::OkSigned(_, ik, bits) => {
                let lean_leg =
                    LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind: ik, bits }));
                let miri_leg = observed_to_leg(miri);
                let body_id = compiled.body_ids_by_fn[*func];
                let mirror_leg = env
                    .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, query)
                    .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
                let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
                assert!(
                    !v.blocks_merge,
                    "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
                     mirror={mirror_leg:?} verdict={v:?}"
                );
                assert!(
                    matches!(
                        v.disposition,
                        ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag
                    ),
                    "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
                );
            }
            SurfaceProbeKind::Ub => {
                let miri_leg = observed_to_leg(miri);
                let lean_leg = LegOutcome::Ub("lean_kernel_v2_ub".into());
                let body_id = compiled.body_ids_by_fn[*func];
                let mirror_leg = env
                    .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, query)
                    .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
                let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
                assert!(
                    !v.blocks_merge,
                    "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
                     mirror={mirror_leg:?} verdict={v:?}"
                );
                assert!(
                    matches!(
                        v.disposition,
                        ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag
                    ),
                    "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
                );
            }
            SurfaceProbeKind::UnsupportedFailClosedPanicOrUb => {
                assert!(
                    matches!(
                        miri,
                        ObservedOutcome::UndefinedBehavior { .. } | ObservedOutcome::Panic { .. }
                    ),
                    "{id}: Miri must reject invalid mem::zeroed with UB or panic, got {miri:?}"
                );
            }
            SurfaceProbeKind::AbortPanics => {
                assert!(
                    matches!(miri, ObservedOutcome::Panic { .. }),
                    "{id}: Miri must panic on checked div/rem trap, got {miri:?}"
                );
            }
        }
    }
}
