// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for intra-crate calls
//! to `unsafe fn` callees.
//!
//! Operationally, Profile v2 (`evalCallV2`) and Profile v3 (`evalCallTb`)
//! execute the callee's body inside the caller's run while the verification
//! boundary (`ProgramVerifiedV2`, `MirProfileV2`, `MirProfileV3Tb`) discharges
//! the callee's `SpecsV2.safety` / `VerifiedEntry.contract.safetyPre`
//! precondition at every reachable call site (`CallSiteSafetyV2` /
//! `CallSiteSafetyTbWith`):
//!
//! 1. A scalar-only caller of a scalar-only `unsafe fn` is captured under
//!    Profile v2 (selected by the unsafe callee call) and returns the callee's
//!    result, matching live Miri.
//! 2. A caller that passes a pointer to its own local to an `unsafe fn` that
//!    reads through it returns the local's value, matching live Miri.
//! 3. A caller that passes a pointer without provenance faults `.undefined` at
//!    the callee's dereference, matching live Miri undefined behavior.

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

// Every local in this crate is a `u32`, so only the call to an `unsafe fn`
// selects Profile v2.
const UNSAFE_CALLEE_SCALAR_V2_SRC: &str = r#"
/// # Safety
///
/// Every `u32` is a valid argument.
unsafe fn xor_one(x: u32) -> u32 {
    x ^ 1
}

pub fn call_xor_one(x: u32) -> u32 {
    unsafe { xor_one(x) }
}
"#;

const UNSAFE_CALLEE_PTR_V2_SRC: &str = r#"
/// # Safety
///
/// `p` must be valid for a read of a `u32`.
unsafe fn read_u32(p: *mut u32) -> u32 {
    unsafe { *p }
}

pub fn call_read_local(v: u32) -> u32 {
    let mut x = v;
    let p = &raw mut x;
    unsafe { read_u32(p) }
}

pub fn call_read_addr(addr: u32) -> u32 {
    let p = addr as usize as *mut u32;
    unsafe { read_u32(p) }
}
"#;

const UNSAFE_CALLEE_MIRI_SRC: &str = r#"
#[inline(never)]
unsafe fn xor_one(x: u32) -> u32 {
    x ^ 1
}

#[inline(never)]
fn call_xor_one(x: u32) -> u32 {
    unsafe { xor_one(x) }
}

#[inline(never)]
unsafe fn read_u32(p: *mut u32) -> u32 {
    unsafe { *p }
}

#[inline(never)]
fn call_read_local(v: u32) -> u32 {
    let mut x = v;
    let p = &raw mut x;
    unsafe { read_u32(p) }
}

#[inline(never)]
fn call_read_addr(addr: u32) -> u32 {
    let p = addr as usize as *mut u32;
    unsafe { read_u32(p) }
}

pub fn miri_scalar_ok() -> u32 {
    call_xor_one(core::hint::black_box(6))
}

pub fn miri_read_local_ok() -> u32 {
    call_read_local(core::hint::black_box(7))
}

pub fn miri_read_addr_ub() -> u32 {
    call_read_addr(core::hint::black_box(8))
}
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

#[derive(Clone, Copy)]
enum ProbeKind {
    /// Lean and Miri both return this `u32`.
    Ok(u32),
    /// Lean faults `.undefined` and Miri reports undefined behavior in the
    /// callee's body.
    CalleeUb,
}

/// Assert that `capture_json` holds a safe body `caller` whose `Call`
/// terminator targets the `unsafe fn` body `callee`.
fn assert_calls_unsafe_callee(capture_json: &std::path::Path, caller: &str, callee: &str) {
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    let index_of = |name: &str| {
        bodies
            .iter()
            .position(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing body {name}"))
    };
    let (caller_idx, callee_idx) = (index_of(caller), index_of(callee));
    assert_eq!(bodies[callee_idx]["is_unsafe"], true, "{callee} must be an unsafe fn");
    assert_eq!(bodies[caller_idx]["is_unsafe"], false, "{caller} must be a safe fn");
    let calls = bodies[caller_idx]["blocks"]
        .as_array()
        .expect("blocks array")
        .iter()
        .filter(|blk| {
            blk["terminator"]["kind"] == "call" && blk["terminator"]["callee"] == callee_idx
        })
        .count();
    assert_eq!(calls, 1, "{caller} must call {callee} once");
}

#[test]
fn unsafe_callee_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-unsafe-callee-")
        .tempdir()
        .expect("create unsafe callee differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    let scalar_dir = work_dir.join("unsafe_callee_scalar_cap");
    fs::create_dir_all(&scalar_dir).expect("create scalar capture subdir");
    let scalar_src = scalar_dir.join("unsafe_callee_scalar_v2.rs");
    fs::write(&scalar_src, UNSAFE_CALLEE_SCALAR_V2_SRC).expect("write scalar source");
    let scalar = env.capture_and_compile_v2(
        &scalar_dir,
        "unsafe_callee_scalar_v2",
        &scalar_src,
        &["call_xor_one"],
    );
    assert_calls_unsafe_callee(&scalar.capture_json, "call_xor_one", "xor_one");

    let ptr_dir = work_dir.join("unsafe_callee_ptr_cap");
    fs::create_dir_all(&ptr_dir).expect("create pointer capture subdir");
    let ptr_src = ptr_dir.join("unsafe_callee_ptr_v2.rs");
    fs::write(&ptr_src, UNSAFE_CALLEE_PTR_V2_SRC).expect("write pointer source");
    let ptr = env.capture_and_compile_v2(
        &ptr_dir,
        "unsafe_callee_ptr_v2",
        &ptr_src,
        &["call_read_local", "call_read_addr"],
    );
    for caller in ["call_read_local", "call_read_addr"] {
        assert_calls_unsafe_callee(&ptr.capture_json, caller, "read_u32");
    }

    let q1 = |x: u32| LeanQuery { args: vec![s_u32(x)], caller_mem: vec![] };
    let scalar_probes: [(&str, &str, LeanQuery, ProbeKind); 1] =
        [("scalar_ok", "call_xor_one", q1(6), ProbeKind::Ok(7))];
    let ptr_probes: [(&str, &str, LeanQuery, ProbeKind); 2] = [
        ("read_local_ok", "call_read_local", q1(7), ProbeKind::Ok(7)),
        ("read_addr_ub", "call_read_addr", q1(8), ProbeKind::CalleeUb),
    ];

    let render_batch = |probes: &[(&str, &str, LeanQuery, ProbeKind)]| {
        let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
        for (id, func, query, kind) in probes {
            let q_lit = render_lean_query_literal(query);
            let check = match *kind {
                ProbeKind::Ok(bits) => format!(
                    "isScalar {} {bits} (runCase prog_{func} {q_lit})",
                    width_str(LeanIntWidth::I32).0
                ),
                ProbeKind::CalleeUb => format!("isUb (runCase prog_{func} {q_lit})"),
            };
            batch_lean
                .push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
        }
        batch_lean
    };
    env.check_lean_file(
        &scalar_dir,
        &scalar.lean_path,
        "UnsafeCalleeScalarMatrix.lean",
        &render_batch(&scalar_probes),
    );
    env.check_lean_file(
        &ptr_dir,
        &ptr.lean_path,
        "UnsafeCalleePtrMatrix.lean",
        &render_batch(&ptr_probes),
    );

    let miri_src_path = work_dir.join("unsafe_callee_miri.rs");
    fs::write(&miri_src_path, UNSAFE_CALLEE_MIRI_SRC).expect("write Miri source");
    let probes: Vec<_> = scalar_probes.iter().chain(ptr_probes.iter()).collect();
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
                ProbeKind::CalleeUb => {
                    mk_miri_case(id, &miri_src_path, &miri_fn, Expectation::Ub, None)
                }
            }
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for unsafe callee probes");

    for (id, _, _, kind) in probes {
        let miri = &miri_outcomes[*id];
        match *kind {
            ProbeKind::Ok(v) => {
                let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                    int_kind: IntKind::U32,
                    bits: u128::from(v),
                }));
                let miri_leg = observed_to_leg(miri);
                // `tools/anneal-mir-eval` runs Profile v2 as a single frame
                // and does not model intra-crate calls there, so the optional
                // mirror leg is not run.
                let mirror_leg = LegOutcome::Unsupported("mir_eval_v2_call_lag".into());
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
            ProbeKind::CalleeUb => {
                // The Lean theorem above pins `.undefined`.
                assert!(
                    matches!(miri, ObservedOutcome::UndefinedBehavior { .. }),
                    "{id}: Miri must report UB in the unsafe callee, got {miri:?}"
                );
            }
        }
    }
}
