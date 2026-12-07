// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes under `-Cpanic=abort`
//! for static, non-escaping closures lowered at capture time to upvar structs
//! and direct calls of the closure body:
//! 1. `Fn::call` with one and two untupled arguments and an owned upvar.
//! 2. `Fn::call` with zero arguments (the `()` tuple untuples to nothing).
//! 3. `FnMut::call_mut` mutating an owned upvar across two calls.
//! 4. `FnOnce::call_once` moving an owned upvar out of a by-value
//!    environment.
//! 5. `FnOnce::call_once` dereferencing a raw-pointer argument, with both a
//!    valid pointer (value parity) and a null pointer (UB parity).

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanQuery, LeanVal,
        LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
    observed_to_leg, ptr_arg, render_lean_query_literal, scalar_val, width_str,
};

/// The closure definitions shared by the captured crate and the Miri crate.
const CLOSURE_DEFS: &str = r#"
pub struct Token(pub u32);

pub fn closure_fn_one_arg(y: u32) -> u32 {
    let f = move |x: u32| x.wrapping_add(y);
    f(3)
}

pub fn closure_fn_two_args(y: u32) -> u32 {
    let f = move |x: u32, z: u8| x.wrapping_mul(y).wrapping_sub(z as u32);
    f(5, 7)
}

pub fn closure_zero_args() -> u32 {
    let f = || 7u32;
    f()
}

pub fn closure_fn_mut_state(y: u32) -> u32 {
    let mut acc = y;
    let mut f = move |x: u32| {
        acc = acc.wrapping_add(x);
        acc
    };
    let a = f(1);
    a.wrapping_add(f(2))
}

pub fn closure_fn_once_moves(y: u32) -> u32 {
    let s = Token(y);
    let f = move || {
        let t = s;
        t.0.wrapping_mul(3)
    };
    f()
}

pub unsafe fn closure_once_deref(p: *const u32) -> u32 {
    let t = Token(1);
    let f = move |q: *const u32| {
        let t = t;
        unsafe { *q }.wrapping_add(t.0)
    };
    f(p)
}
"#;

const CLOSURE_MIRI_WRAPPERS: &str = r#"
pub fn miri_closure_fn_one_arg_ok() -> u32 {
    closure_fn_one_arg(39)
}

pub fn miri_closure_fn_two_args_ok() -> u32 {
    closure_fn_two_args(9)
}

pub fn miri_closure_zero_args_ok() -> u32 {
    closure_zero_args()
}

pub fn miri_closure_fn_mut_state_ok() -> u32 {
    closure_fn_mut_state(10)
}

pub fn miri_closure_fn_once_moves_ok() -> u32 {
    closure_fn_once_moves(14)
}

pub fn miri_closure_once_deref_ok() -> u32 {
    let slot: u32 = 41;
    unsafe { closure_once_deref(&raw const slot) }
}

pub fn miri_closure_once_deref_null_ub() -> u32 {
    let p: *const u32 = core::hint::black_box(core::ptr::null());
    unsafe { closure_once_deref(p) }
}
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

fn alloc_mut_u32(id: u64, value: u32) -> LeanAllocation {
    let bytes: Vec<LeanAllocByte> = le_bytes_with_prov(&value.to_le_bytes(), None);
    LeanAllocation {
        alloc_id: id,
        align_log2: 2,
        mutability: LeanMutability::Mut,
        bytes,
        live: true,
    }
}

pub(super) fn static_closure_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-closures-")
        .tempdir()
        .expect("create closure differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("closure_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("closure_v2.rs");
    fs::write(&src_path, CLOSURE_DEFS).expect("write closure_v2.rs");

    let selected = [
        "closure_fn_one_arg",
        "closure_fn_two_args",
        "closure_zero_args",
        "closure_fn_mut_state",
        "closure_fn_once_moves",
        "closure_once_deref",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "closure_v2", &src_path, &selected);

    // Structural capture assertions on `capture.json`: every selected root
    // calls its closure through a direct `call` terminator, and every closure
    // body is captured as its own (non-root) body.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for func in selected {
        let root = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{func}")))
            .unwrap_or_else(|| panic!("missing root body {func}"));
        let calls = root["blocks"]
            .as_array()
            .expect("root blocks")
            .iter()
            .filter(|blk| blk["terminator"]["kind"] == "call")
            .count();
        assert!(calls >= 1, "{func}: expected a direct closure call in {root}");
        let closure_body = format!("::{func}::{{closure#0}}");
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().unwrap_or("").ends_with(&closure_body)),
            "{func}: missing captured closure body {closure_body}"
        );
    }

    let q_one = LeanQuery { args: vec![s_u32(39)], caller_mem: vec![] };
    let q_two = LeanQuery { args: vec![s_u32(9)], caller_mem: vec![] };
    let q_zero = LeanQuery { args: vec![], caller_mem: vec![] };
    let q_mut = LeanQuery { args: vec![s_u32(10)], caller_mem: vec![] };
    let q_once = LeanQuery { args: vec![s_u32(14)], caller_mem: vec![] };
    let q_deref_ok =
        LeanQuery { args: vec![ptr_arg(Some(2), 0)], caller_mem: vec![alloc_mut_u32(2, 41)] };
    let q_deref_null = LeanQuery { args: vec![ptr_arg(None, 0)], caller_mem: vec![] };

    #[derive(Clone, Copy)]
    enum ProbeKind {
        Ok(u32),
        Ub,
    }

    let miri_probes: [(&str, &str, &LeanQuery, ProbeKind); 7] = [
        ("closure_fn_one_arg_ok", "closure_fn_one_arg", &q_one, ProbeKind::Ok(42)),
        ("closure_fn_two_args_ok", "closure_fn_two_args", &q_two, ProbeKind::Ok(38)),
        ("closure_zero_args_ok", "closure_zero_args", &q_zero, ProbeKind::Ok(7)),
        ("closure_fn_mut_state_ok", "closure_fn_mut_state", &q_mut, ProbeKind::Ok(24)),
        ("closure_fn_once_moves_ok", "closure_fn_once_moves", &q_once, ProbeKind::Ok(42)),
        ("closure_once_deref_ok", "closure_once_deref", &q_deref_ok, ProbeKind::Ok(42)),
        ("closure_once_deref_null_ub", "closure_once_deref", &q_deref_null, ProbeKind::Ub),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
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
    env.check_lean_file(&cap_dir, &compiled.lean_path, "StaticClosureMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("closure_miri.rs");
    fs::write(&miri_src_path, format!("{CLOSURE_DEFS}\n{CLOSURE_MIRI_WRAPPERS}"))
        .expect("write Miri source");
    let miri_cases: Vec<_> = miri_probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            let (exp, ret) = match *kind {
                ProbeKind::Ok(v) => (
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(v) }),
                ),
                ProbeKind::Ub => (Expectation::Ub, None),
            };
            mk_miri_case(id, &miri_src_path, &miri_fn, exp, ret)
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for static closure probes");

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
