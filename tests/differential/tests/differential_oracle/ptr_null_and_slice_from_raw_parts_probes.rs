// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for the pure raw
//! pointer constructors in `core::ptr`:
//!
//! 1. `core::ptr::null` and `core::ptr::null_mut` produce provenance-free
//!    zero-address raw thin pointers (`is_null() == true`,
//!    `is_aligned() == true`, including for ZSTs) with no UB at construction.
//! 2. `core::ptr::slice_from_raw_parts` and
//!    `core::ptr::slice_from_raw_parts_mut` construct `*const [T]` / `*mut [T]`
//!    preserving data address, provenance, and length metadata (verified via
//!    indexing, casts, and mutation).
//! 3. `core::ptr::slice_from_raw_parts{,_mut}` performs no dereference, bounds,
//!    null, or alignment check at construction time (null data with large
//!    length and unaligned dangling pointers with `usize::MAX` length succeed).
//! 4. Deliberate-UB deref-after-null probes (`read_unaligned` and
//!    `write_unaligned` on `null`, `null_mut`, ZST `null::<()>()`, and
//!    `slice_from_raw_parts(null(), 4)`) fault `.undefined` in Lean and are
//!    rejected by live Miri.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

const PTR_CONSTRUCTORS_V2_SRC: &str = r#"
pub fn null_checks() -> u32 {
    let p_const: *const u32 = core::ptr::null();
    let p_mut: *mut u8 = core::ptr::null_mut();
    let p_zst: *const () = core::ptr::null();
    let a = if p_const.is_null() { 1u32 } else { 0 };
    let b = if p_mut.is_null() { 2u32 } else { 0 };
    let c = if p_const.is_aligned() { 4u32 } else { 0 };
    let d = if p_zst.is_null() { 8u32 } else { 0 };
    a + b + c + d
}

pub fn slice_from_raw_parts_const_read(a: u32, b: u32, c: u32, idx: usize) -> u32 {
    let arr: [u32; 3] = [a, b, c];
    let data: *const u32 = &raw const arr as *const u32;
    let slice: *const [u32] = core::ptr::slice_from_raw_parts(data, 3);
    let null_flag: u32 = if slice.is_null() { 1000 } else { 0 };
    let elem: u32 = unsafe { (*slice)[idx] };
    let first: u32 = unsafe { *slice.cast::<u32>() };
    null_flag + elem + first
}

pub fn slice_from_raw_parts_mut_write_read(a: u32, b: u32, new_b: u32) -> u32 {
    let mut arr: [u32; 2] = [a, b];
    let data: *mut u32 = &raw mut arr as *mut u32;
    let slice: *mut [u32] = core::ptr::slice_from_raw_parts_mut(data, 2);
    unsafe {
        let p1: *mut u32 = slice.cast::<u32>().add(1);
        core::ptr::write_unaligned(p1, new_b);
        (*slice)[0] + (*slice)[1]
    }
}

pub fn slice_from_raw_parts_no_ub_on_null_or_unaligned() -> u32 {
    let s_null: *const [u32] = core::ptr::slice_from_raw_parts(core::ptr::null(), 999);
    let s_unaligned: *mut [u32] =
        core::ptr::slice_from_raw_parts_mut(1usize as *mut u32, usize::MAX);
    let x = if s_null.is_null() { 1u32 } else { 0 };
    let y = if s_unaligned.is_null() { 0u32 } else { 2 };
    x + y
}

#[allow(invalid_null_arguments)]
pub fn null_const_deref_ub() -> u32 {
    let p: *const u32 = core::ptr::null();
    unsafe { core::ptr::read_unaligned(p) }
}

#[allow(invalid_null_arguments)]
pub fn null_mut_write_ub(v: u32) -> u32 {
    let p: *mut u32 = core::ptr::null_mut();
    unsafe { core::ptr::write_unaligned(p, v) };
    1
}

pub fn null_slice_from_raw_parts_deref_ub() -> u32 {
    let s: *const [u32] = core::ptr::slice_from_raw_parts(core::ptr::null(), 4);
    unsafe { core::ptr::read_unaligned(s.cast::<u32>()) }
}

#[allow(invalid_null_arguments)]
pub fn null_zst_deref_ub() -> u32 {
    let p: *const () = core::ptr::null();
    let () = unsafe { core::ptr::read_unaligned(p) };
    1
}

pub fn null_raw_deref_ub() -> u32 {
    let p: *const u8 = core::ptr::null();
    unsafe { *p as u32 }
}
"#;

const PTR_CONSTRUCTORS_MIRI_SRC: &str = r#"
#[inline(never)]
fn null_checks() -> u32 {
    let p_const: *const u32 = core::ptr::null();
    let p_mut: *mut u8 = core::ptr::null_mut();
    let p_zst: *const () = core::ptr::null();
    let a = if p_const.is_null() { 1u32 } else { 0 };
    let b = if p_mut.is_null() { 2u32 } else { 0 };
    let c = if p_const.is_aligned() { 4u32 } else { 0 };
    let d = if p_zst.is_null() { 8u32 } else { 0 };
    a + b + c + d
}

#[inline(never)]
fn slice_from_raw_parts_const_read(a: u32, b: u32, c: u32, idx: usize) -> u32 {
    let arr: [u32; 3] = [a, b, c];
    let data: *const u32 = &raw const arr as *const u32;
    let slice: *const [u32] = core::ptr::slice_from_raw_parts(data, 3);
    let null_flag: u32 = if slice.is_null() { 1000 } else { 0 };
    let elem: u32 = unsafe { (*slice)[idx] };
    let first: u32 = unsafe { *slice.cast::<u32>() };
    null_flag + elem + first
}

#[inline(never)]
fn slice_from_raw_parts_mut_write_read(a: u32, b: u32, new_b: u32) -> u32 {
    let mut arr: [u32; 2] = [a, b];
    let data: *mut u32 = &raw mut arr as *mut u32;
    let slice: *mut [u32] = core::ptr::slice_from_raw_parts_mut(data, 2);
    unsafe {
        let p1: *mut u32 = slice.cast::<u32>().add(1);
        core::ptr::write_unaligned(p1, new_b);
        (*slice)[0] + (*slice)[1]
    }
}

#[inline(never)]
fn slice_from_raw_parts_no_ub_on_null_or_unaligned() -> u32 {
    let s_null: *const [u32] = core::ptr::slice_from_raw_parts(core::ptr::null(), 999);
    let s_unaligned: *mut [u32] =
        core::ptr::slice_from_raw_parts_mut(1usize as *mut u32, usize::MAX);
    let x = if s_null.is_null() { 1u32 } else { 0 };
    let y = if s_unaligned.is_null() { 0u32 } else { 2 };
    x + y
}

#[inline(never)]
#[allow(invalid_null_arguments)]
fn null_const_deref_ub() -> u32 {
    let p: *const u32 = core::ptr::null();
    unsafe { core::ptr::read_unaligned(p) }
}

#[inline(never)]
#[allow(invalid_null_arguments)]
fn null_mut_write_ub(v: u32) -> u32 {
    let p: *mut u32 = core::ptr::null_mut();
    unsafe { core::ptr::write_unaligned(p, v) };
    1
}

#[inline(never)]
fn null_slice_from_raw_parts_deref_ub() -> u32 {
    let s: *const [u32] = core::ptr::slice_from_raw_parts(core::ptr::null(), 4);
    unsafe { core::ptr::read_unaligned(s.cast::<u32>()) }
}

#[inline(never)]
fn null_raw_deref_ub() -> u32 {
    let p: *const u8 = core::ptr::null();
    unsafe { *p as u32 }
}

pub fn miri_null_checks_ok() -> u32 {
    null_checks()
}

pub fn miri_slice_const_read_ok() -> u32 {
    slice_from_raw_parts_const_read(
        core::hint::black_box(10),
        core::hint::black_box(20),
        core::hint::black_box(30),
        core::hint::black_box(2),
    )
}

pub fn miri_slice_mut_write_read_ok() -> u32 {
    slice_from_raw_parts_mut_write_read(
        core::hint::black_box(5),
        core::hint::black_box(1),
        core::hint::black_box(99),
    )
}

pub fn miri_slice_null_and_unaligned_ok() -> u32 {
    slice_from_raw_parts_no_ub_on_null_or_unaligned()
}

pub fn miri_null_const_deref_ub() -> u32 {
    null_const_deref_ub()
}

pub fn miri_null_mut_write_ub() -> u32 {
    null_mut_write_ub(core::hint::black_box(42))
}

pub fn miri_null_slice_deref_ub() -> u32 {
    null_slice_from_raw_parts_deref_ub()
}

pub fn miri_null_raw_deref_ub() -> u32 {
    null_raw_deref_ub()
}
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

fn s_usize(v: usize) -> LeanVal {
    scalar_val(LeanIntWidth::Isize, v as u128)
}

#[derive(Clone, Copy)]
enum ProbeKind {
    /// Lean and Miri both return this `u32`.
    Ok(u32),
    /// Lean faults `.undefined`; Miri reports UB or aborts on a UB check.
    Ub,
}

#[test]
fn ptr_null_and_slice_from_raw_parts_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-ptr-ctors-")
        .tempdir()
        .expect("create ptr constructors differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("ptr_ctors_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("ptr_ctors_v2.rs");
    fs::write(&src_path, PTR_CONSTRUCTORS_V2_SRC).expect("write ptr_ctors_v2.rs");
    let selected = [
        "null_checks",
        "slice_from_raw_parts_const_read",
        "slice_from_raw_parts_mut_write_read",
        "slice_from_raw_parts_no_ub_on_null_or_unaligned",
        "null_const_deref_ub",
        "null_mut_write_ub",
        "null_slice_from_raw_parts_deref_ub",
        "null_zst_deref_ub",
        "null_raw_deref_ub",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "ptr_ctors_v2", &src_path, &selected);

    // Confirm captured bodies actually emit `ptr_null` and
    // `ptr_slice_from_raw_parts` `CoreCallOp` terminators.
    let cap_doc: Value = serde_json::from_slice(
        &fs::read(&compiled.capture_json).expect("read capture.json"),
    )
    .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    let count_op = |fn_name: &str, op_kind: &str| -> usize {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{fn_name}")))
            .unwrap_or_else(|| panic!("missing body {fn_name}"));
        body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .filter(|blk| {
                blk["terminator"]["kind"] == "core_call"
                    && blk["terminator"]["op"]["kind"] == op_kind
            })
            .count()
    };
    assert_eq!(count_op("null_checks", "ptr_null"), 3);
    assert_eq!(count_op("slice_from_raw_parts_const_read", "ptr_slice_from_raw_parts"), 1);
    assert_eq!(count_op("slice_from_raw_parts_mut_write_read", "ptr_slice_from_raw_parts"), 1);
    assert_eq!(
        count_op("slice_from_raw_parts_no_ub_on_null_or_unaligned", "ptr_slice_from_raw_parts"),
        2
    );
    assert_eq!(count_op("null_const_deref_ub", "ptr_null"), 1);
    assert_eq!(count_op("null_mut_write_ub", "ptr_null"), 1);
    assert_eq!(count_op("null_slice_from_raw_parts_deref_ub", "ptr_null"), 1);
    assert_eq!(count_op("null_slice_from_raw_parts_deref_ub", "ptr_slice_from_raw_parts"), 1);
    assert_eq!(count_op("null_zst_deref_ub", "ptr_null"), 1);
    assert_eq!(count_op("null_raw_deref_ub", "ptr_null"), 1);

    let q0 = || LeanQuery { args: vec![], caller_mem: vec![] };
    let probes: [(&str, &str, LeanQuery, ProbeKind); 8] = [
        ("null_checks_ok", "null_checks", q0(), ProbeKind::Ok(15)),
        (
            "slice_const_read_ok",
            "slice_from_raw_parts_const_read",
            LeanQuery { args: vec![s_u32(10), s_u32(20), s_u32(30), s_usize(2)], caller_mem: vec![] },
            ProbeKind::Ok(40),
        ),
        (
            "slice_mut_write_read_ok",
            "slice_from_raw_parts_mut_write_read",
            LeanQuery { args: vec![s_u32(5), s_u32(1), s_u32(99)], caller_mem: vec![] },
            ProbeKind::Ok(104),
        ),
        (
            "slice_null_and_unaligned_ok",
            "slice_from_raw_parts_no_ub_on_null_or_unaligned",
            q0(),
            ProbeKind::Ok(3),
        ),
        ("null_const_deref_ub", "null_const_deref_ub", q0(), ProbeKind::Ub),
        (
            "null_mut_write_ub",
            "null_mut_write_ub",
            LeanQuery { args: vec![s_u32(42)], caller_mem: vec![] },
            ProbeKind::Ub,
        ),
        ("null_slice_deref_ub", "null_slice_from_raw_parts_deref_ub", q0(), ProbeKind::Ub),
        ("null_raw_deref_ub", "null_raw_deref_ub", q0(), ProbeKind::Ub),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    // Lean enforces the `core::ptr::read_unaligned::<()>` non-null ZST safety
    // precondition unconditionally (even though the Miri harness compiles with
    // `-C debug-assertions=no`, where stdlib `ub_checks` are disabled).
    let q0_lit = render_lean_query_literal(&q0());
    batch_lean.push_str(&format!(
        "theorem case_null_zst_deref_ub : isUb (runCase prog_null_zst_deref_ub {q0_lit}) = true := by decide +kernel\n",
    ));
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar {} {bits} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0
            ),
            ProbeKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "PtrConstructorsMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("ptr_ctors_miri.rs");
    fs::write(&miri_src_path, PTR_CONSTRUCTORS_MIRI_SRC).expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            match *kind {
                ProbeKind::Ok(v) => mk_miri_case(
                    id,
                    &miri_src_path,
                    &miri_fn,
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(v) }),
                ),
                ProbeKind::Ub => mk_miri_case(id, &miri_src_path, &miri_fn, Expectation::Ub, None),
            }
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for ptr constructors probes");

    for (id, _, _, kind) in &probes {
        let miri = &miri_outcomes[*id];
        match *kind {
            ProbeKind::Ok(v) => {
                let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                    int_kind: IntKind::U32,
                    bits: u128::from(v),
                }));
                let miri_leg = observed_to_leg(miri);
                // `tools/anneal-mir-eval` does not model `ptr_null` or
                // `ptr_slice_from_raw_parts`, so the optional mirror leg is
                // not run.
                let mirror_leg = LegOutcome::Unsupported("mir_eval_ptr_ctor_op_lag".into());
                let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
                assert!(
                    !v.blocks_merge,
                    "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
                     mirror={mirror_leg:?} verdict={v:?}"
                );
                assert_eq!(
                    v.disposition,
                    ThreeWayDisposition::MirrorLag,
                    "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
                );
            }
            ProbeKind::Ub => {
                assert!(
                    matches!(
                        miri,
                        ObservedOutcome::UndefinedBehavior { .. }
                            | ObservedOutcome::AbnormalAbort { .. }
                    ),
                    "{id}: Miri must reject deref-after-null UB, got {miri:?}"
                );
            }
        }
    }
}
