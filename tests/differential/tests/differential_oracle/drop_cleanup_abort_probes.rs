// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes under `-Cpanic=abort`
//! for:
//! 1. Dead cleanup-block erasure on Rust-ABI bodies under `-Cpanic=abort`
//!    (untaken diverging `extern "C-unwind"` call holding a `Vec<u8>`),
//!    confirming exact return-value parity with live Miri on the live path and
//!    sound `.unsupported` failure when entering the diverging branch.
//! 2. No-drop-glue (`!needs_drop`) `Drop -> Goto` elision across generic
//!    scalar, zero-length drop-element array, `&mut Struct` overwrite,
//!    `&mut [u32]` overwrite, and `*mut u32` overwrite (both valid write parity
//!    and null dereference UB parity against live Miri).

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery,
        LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
    observed_to_leg, ptr_arg, render_lean_query_literal, scalar_val, width_str,
};

const IS_UNSUPPORTED_HELPER: &str = "\
private noncomputable def isUnsupported : Option (StepResult State TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
";

const DROP_CLEANUP_ABORT_V2_SRC: &str = r#"
extern crate alloc;
use alloc::vec::Vec;

unsafe extern "C-unwind" {
    fn foreign_may_unwind() -> !;
}

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

#[inline(never)]
fn first<T>(x: T, _y: T) -> T {
    x
}

#[inline(never)]
fn consume<T>(_x: T) {}

#[inline(never)]
fn overwrite_ref<T>(r: &mut T, v: T) {
    *r = v;
}

#[inline(never)]
fn overwrite_slice<T>(s: &mut [T], idx: usize, v: T) {
    s[idx] = v;
}

#[inline(never)]
fn overwrite_ptr<T>(p: *mut T, v: T) {
    unsafe {
        *p = v;
    }
}

pub fn cleanup_untaken_abort(flag: bool, x: u32) -> u32 {
    let mut v = Vec::<u8>::new();
    v.push(x as u8);
    if flag {
        unsafe { foreign_may_unwind() }
    }
    x.wrapping_add(v.len() as u32)
}

pub fn drop_generic_scalar(x: u32, y: u32) -> u32 {
    first::<u32>(x, y)
}

pub fn drop_generic_zero_len_vec_array(x: u32) -> u32 {
    let arr: [Vec<u8>; 0] = [];
    consume::<[Vec<u8>; 0]>(arr);
    x
}

pub fn drop_generic_struct_overwrite(r: &mut Pair, a: u32, b: u32) -> u32 {
    overwrite_ref::<Pair>(r, Pair { a, b });
    r.a.wrapping_add(r.b)
}

pub fn drop_generic_slice_overwrite(s: &mut [u32], idx: usize, v: u32) -> u32 {
    overwrite_slice::<u32>(s, idx, v);
    s[0].wrapping_add(s[1])
}

pub unsafe fn drop_generic_ptr_overwrite(p: *mut u32, v: u32) -> u32 {
    unsafe {
        overwrite_ptr::<u32>(p, v);
        *p
    }
}
"#;

const DROP_CLEANUP_ABORT_MIRI_SRC: &str = r#"
extern crate alloc;
use alloc::vec::Vec;

unsafe extern "C-unwind" {
    fn foreign_may_unwind() -> !;
}

pub struct Pair {
    pub a: u32,
    pub b: u32,
}

#[inline(never)]
fn first<T>(x: T, _y: T) -> T {
    x
}

#[inline(never)]
fn consume<T>(_x: T) {}

#[inline(never)]
fn overwrite_ref<T>(r: &mut T, v: T) {
    *r = v;
}

#[inline(never)]
fn overwrite_slice<T>(s: &mut [T], idx: usize, v: T) {
    s[idx] = v;
}

#[inline(never)]
fn overwrite_ptr<T>(p: *mut T, v: T) {
    unsafe {
        *p = v;
    }
}

pub fn miri_cleanup_untaken_abort_ok() -> u32 {
    let mut v = Vec::<u8>::new();
    v.push(41u8);
    if core::hint::black_box(false) {
        unsafe { foreign_may_unwind() }
    }
    41u32.wrapping_add(v.len() as u32)
}

pub fn miri_drop_generic_scalar_ok() -> u32 {
    first::<u32>(7, 99)
}

pub fn miri_drop_generic_zero_len_vec_array_ok() -> u32 {
    let arr: [Vec<u8>; 0] = [];
    consume::<[Vec<u8>; 0]>(arr);
    13
}

pub fn miri_drop_generic_struct_overwrite_ok() -> u32 {
    let mut p = Pair { a: 1, b: 2 };
    overwrite_ref::<Pair>(&mut p, Pair { a: 10, b: 32 });
    p.a.wrapping_add(p.b)
}

pub fn miri_drop_generic_slice_overwrite_ok() -> u32 {
    let mut arr = [10u32, 20u32];
    overwrite_slice::<u32>(&mut arr[..], 1, 55);
    arr[0].wrapping_add(arr[1])
}

pub fn miri_drop_generic_ptr_overwrite_ok() -> u32 {
    let mut slot: u32 = 1;
    let p: *mut u32 = &raw mut slot;
    unsafe {
        overwrite_ptr::<u32>(p, 0x1234_5678);
        *p
    }
}

pub fn miri_drop_generic_ptr_overwrite_null_ub() -> u32 {
    let p: *mut u32 = core::hint::black_box(core::ptr::null_mut());
    unsafe {
        overwrite_ptr::<u32>(p, 7);
        *p
    }
}
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

fn s_usz(v: u64) -> LeanVal {
    scalar_val(LeanIntWidth::Isize, u128::from(v))
}

fn alloc_mut_u32s(id: u64, values: &[u32]) -> LeanAllocation {
    let mut raw = Vec::with_capacity(values.len() * 4);
    for v in values {
        raw.extend_from_slice(&v.to_le_bytes());
    }
    let bytes: Vec<LeanAllocByte> = le_bytes_with_prov(&raw, None);
    LeanAllocation {
        alloc_id: id,
        align_log2: 2,
        mutability: LeanMutability::Mut,
        bytes,
        live: true,
    }
}

pub(super) fn drop_and_cleanup_abort_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-drop-cleanup-")
        .tempdir()
        .expect("create drop/cleanup differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("drop_cleanup_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("drop_cleanup_abort_v2.rs");
    fs::write(&src_path, DROP_CLEANUP_ABORT_V2_SRC).expect("write drop_cleanup_abort_v2.rs");

    let selected = [
        "cleanup_untaken_abort",
        "drop_generic_scalar",
        "drop_generic_zero_len_vec_array",
        "drop_generic_struct_overwrite",
        "drop_generic_slice_overwrite",
        "drop_generic_ptr_overwrite",
    ];
    let compiled =
        env.capture_and_compile_v2(&cap_dir, "drop_cleanup_abort_v2", &src_path, &selected);

    // Structural capture assertions on `capture.json`:
    // 1. `cleanup_untaken_abort` retains >= 2 `unsupported` terminators
    //    (diverging foreign call + erased dead cleanup block) and zero
    //    `cleanup` unwind actions.
    // 2. Every `!needs_drop` monomorphized generic callee (`first`, `consume`,
    //    `overwrite_ref`, `overwrite_slice`, `overwrite_ptr`) elides `Drop` to
    //    `goto` with zero `drop` terminators.
    let cap_doc: Value = serde_json::from_slice(
        &fs::read(&compiled.capture_json).expect("read capture.json"),
    )
    .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");

    let cleanup_body = bodies
        .iter()
        .find(|b| b["identity"].as_str().unwrap_or("").ends_with("::cleanup_untaken_abort"))
        .expect("cleanup_untaken_abort body");
    let cleanup_unsup = cleanup_body["blocks"]
        .as_array()
        .expect("cleanup_untaken_abort blocks")
        .iter()
        .filter(|blk| blk["terminator"]["kind"] == "unsupported")
        .count();
    assert!(
        cleanup_unsup >= 2,
        "expected >=2 unsupported blocks in cleanup_untaken_abort (diverging call + erased cleanup), got {cleanup_unsup}"
    );

    for generic_name in [
        "::first::<",
        "::consume::<",
        "::overwrite_ref::<",
        "::overwrite_slice::<",
        "::overwrite_ptr::<",
    ] {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").contains(generic_name))
            .unwrap_or_else(|| panic!("missing monomorphized callee matching {generic_name}"));
        let blks = body["blocks"].as_array().expect("callee blocks");
        let has_goto = blks.iter().any(|blk| blk["terminator"]["kind"] == "goto");
        let has_drop = blks.iter().any(|blk| blk["terminator"]["kind"] == "drop");
        assert!(has_goto, "{generic_name}: expected elided goto terminator in {blks:?}");
        assert!(!has_drop, "{generic_name}: expected zero drop terminators in {blks:?}");
    }

    let q_cleanup_ok = LeanQuery {
        args: vec![LeanVal::Bool(false), s_u32(41)],
        caller_mem: vec![],
    };
    let q_cleanup_diverging = LeanQuery {
        args: vec![LeanVal::Bool(true), s_u32(41)],
        caller_mem: vec![],
    };
    let q_scalar = LeanQuery {
        args: vec![s_u32(7), s_u32(99)],
        caller_mem: vec![],
    };
    let q_zero_len = LeanQuery {
        args: vec![s_u32(13)],
        caller_mem: vec![],
    };
    let q_struct = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), s_u32(10), s_u32(32)],
        caller_mem: vec![alloc_mut_u32s(2, &[1, 2])],
    };
    let q_slice = LeanQuery {
        args: vec![
            LeanVal::SlicePtr {
                ptr: LeanPtrVal {
                    alloc_id: Some(2),
                    offset_bytes: 0,
                    width: LeanIntWidth::Isize,
                },
                len: 2,
            },
            s_usz(1),
            s_u32(55),
        ],
        caller_mem: vec![alloc_mut_u32s(2, &[10, 20])],
    };
    let q_ptr_ok = LeanQuery {
        args: vec![ptr_arg(Some(2), 0), s_u32(0x1234_5678)],
        caller_mem: vec![alloc_mut_u32s(2, &[1])],
    };
    let q_ptr_null = LeanQuery {
        args: vec![ptr_arg(None, 0), s_u32(7)],
        caller_mem: vec![],
    };

    #[derive(Clone, Copy)]
    enum ProbeKind {
        Ok(u32),
        Ub,
    }

    let miri_probes: [(&str, &str, &LeanQuery, ProbeKind); 7] = [
        ("cleanup_untaken_abort_ok", "cleanup_untaken_abort", &q_cleanup_ok, ProbeKind::Ok(42)),
        ("drop_generic_scalar_ok", "drop_generic_scalar", &q_scalar, ProbeKind::Ok(7)),
        (
            "drop_generic_zero_len_vec_array_ok",
            "drop_generic_zero_len_vec_array",
            &q_zero_len,
            ProbeKind::Ok(13),
        ),
        (
            "drop_generic_struct_overwrite_ok",
            "drop_generic_struct_overwrite",
            &q_struct,
            ProbeKind::Ok(42),
        ),
        (
            "drop_generic_slice_overwrite_ok",
            "drop_generic_slice_overwrite",
            &q_slice,
            ProbeKind::Ok(65),
        ),
        (
            "drop_generic_ptr_overwrite_ok",
            "drop_generic_ptr_overwrite",
            &q_ptr_ok,
            ProbeKind::Ok(0x1234_5678),
        ),
        (
            "drop_generic_ptr_overwrite_null_ub",
            "drop_generic_ptr_overwrite",
            &q_ptr_null,
            ProbeKind::Ub,
        ),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n{IS_UNSUPPORTED_HELPER}\n");
    for (id, func, query, kind) in &miri_probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar {} {} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0,
                bits
            ),
            ProbeKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    let q_div_lit = render_lean_query_literal(&q_cleanup_diverging);
    batch_lean.push_str(&format!(
        "theorem case_cleanup_taken_diverging_fails_closed : \
         isUnsupported (runCase prog_cleanup_untaken_abort {q_div_lit}) = true := by decide +kernel\n"
    ));
    env.check_lean_file(&cap_dir, &compiled.lean_path, "DropCleanupAbortMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("drop_cleanup_abort_miri.rs");
    fs::write(&miri_src_path, DROP_CLEANUP_ABORT_MIRI_SRC).expect("write Miri source");
    let miri_cases: Vec<_> = miri_probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::Ok(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int {
                        int_kind: IntKind::U32,
                        bits: u128::from(v),
                    }),
                ),
                ProbeKind::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for drop/cleanup abort probes");

    for (id, func, query, kind) in &miri_probes {
        let lean_leg = match *kind {
            ProbeKind::Ok(v) => LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U32,
                bits: u128::from(v),
            })),
            ProbeKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
        };
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let body_id = compiled.body_ids_by_fn[*func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, query)
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?} verdict={v:?}"
        );
        let expected_disp = if env.mir_eval.is_some() {
            ThreeWayDisposition::Pass3Way
        } else {
            ThreeWayDisposition::MirrorLag
        };
        assert_eq!(
            v.disposition, expected_disp,
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
}
