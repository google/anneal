// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for
//! `core::ptr::NonNull<T>`, which capture models as `*mut T`:
//!
//! 1. `NonNull::new_unchecked` of a pointer to a local, then `NonNull::cast`
//!    and `NonNull::as_ptr`, keeps the pointer's provenance: reading through
//!    the result returns the local's value, as in live Miri.
//! 2. `NonNull::new_unchecked` of a non-null provenance-free pointer succeeds,
//!    as in live Miri.
//! 3. `NonNull::new_unchecked` of a null pointer faults `.undefined`, where
//!    live Miri reports undefined behavior (an invalid `NonNull`) or aborts on
//!    the `assert_unsafe_precondition!` check, depending on whether UB checks
//!    are enabled.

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

const NON_NULL_V2_SRC: &str = r#"
use core::ptr::NonNull;

pub fn nn_roundtrip(v: u32) -> u32 {
    let mut x = v;
    let p = &raw mut x;
    let nn = unsafe { NonNull::new_unchecked(p) };
    let q = nn.cast::<u32>().as_ptr();
    unsafe { *q }
}

pub fn nn_from_addr(addr: u32) -> u32 {
    let p = addr as usize as *mut u32;
    let nn = unsafe { NonNull::new_unchecked(p) };
    if nn.as_ptr().is_null() { 1 } else { 0 }
}
"#;

const NON_NULL_MIRI_SRC: &str = r#"
use core::ptr::NonNull;

#[inline(never)]
fn nn_roundtrip(v: u32) -> u32 {
    let mut x = v;
    let p = &raw mut x;
    let nn = unsafe { NonNull::new_unchecked(p) };
    let q = nn.cast::<u32>().as_ptr();
    unsafe { *q }
}

#[inline(never)]
fn nn_from_addr(addr: u32) -> u32 {
    let p = addr as usize as *mut u32;
    let nn = unsafe { NonNull::new_unchecked(p) };
    if nn.as_ptr().is_null() { 1 } else { 0 }
}

pub fn miri_roundtrip_ok() -> u32 {
    nn_roundtrip(core::hint::black_box(7))
}

pub fn miri_dangling_addr_ok() -> u32 {
    nn_from_addr(core::hint::black_box(8))
}

pub fn miri_null_ub() -> u32 {
    nn_from_addr(core::hint::black_box(0))
}
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

#[derive(Clone, Copy)]
enum ProbeKind {
    /// Lean and Miri both return this `u32`.
    Ok(u32),
    /// Lean faults `.undefined`; Miri reports UB or aborts on the
    /// `NonNull::new_unchecked` precondition check.
    NullUb,
}

pub(super) fn non_null_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-non-null-")
        .tempdir()
        .expect("create NonNull differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("non_null_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("non_null_v2.rs");
    fs::write(&src_path, NON_NULL_V2_SRC).expect("write non_null_v2.rs");
    let selected = ["nn_roundtrip", "nn_from_addr"];
    let compiled = env.capture_and_compile_v2(&cap_dir, "non_null_v2", &src_path, &selected);

    // Both bodies call `NonNull::new_unchecked` through the new op.
    let cap_doc: Value = serde_json::from_slice(
        &fs::read(&compiled.capture_json).expect("read capture.json"),
    )
    .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    for name in selected {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing body {name}"));
        let calls = body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .filter(|blk| {
                blk["terminator"]["kind"] == "core_call"
                    && blk["terminator"]["op"]["kind"] == "non_null_new_unchecked"
            })
            .count();
        assert_eq!(calls, 1, "{name} must call non_null_new_unchecked once");
    }

    let q1 = |x: u32| LeanQuery { args: vec![s_u32(x)], caller_mem: vec![] };
    let probes: [(&str, &str, LeanQuery, ProbeKind); 3] = [
        ("roundtrip_ok", "nn_roundtrip", q1(7), ProbeKind::Ok(7)),
        ("dangling_addr_ok", "nn_from_addr", q1(8), ProbeKind::Ok(0)),
        ("null_ub", "nn_from_addr", q1(0), ProbeKind::NullUb),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar {} {bits} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0
            ),
            ProbeKind::NullUb => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "NonNullMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("non_null_miri.rs");
    fs::write(&miri_src_path, NON_NULL_MIRI_SRC).expect("write Miri source");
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
                ProbeKind::NullUb => {
                    mk_miri_case(id, &miri_src_path, &miri_fn, Expectation::Ub, None)
                }
            }
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for NonNull probes");

    for (id, _, _, kind) in &probes {
        let miri = &miri_outcomes[*id];
        match *kind {
            ProbeKind::Ok(v) => {
                let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                    int_kind: IntKind::U32,
                    bits: u128::from(v),
                }));
                let miri_leg = observed_to_leg(miri);
                // `tools/anneal-mir-eval` does not model the `ptr_cast` or
                // `non_null_new_unchecked` core calls, so the optional mirror
                // leg is not run.
                let mirror_leg = LegOutcome::Unsupported("mir_eval_non_null_op_lag".into());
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
            ProbeKind::NullUb => {
                // With UB checks enabled, `assert_unsafe_precondition!` aborts
                // through `panic_nounwind`; otherwise the null `NonNull` is
                // an invalid value. The Lean theorem above pins `.undefined`.
                assert!(
                    matches!(
                        miri,
                        ObservedOutcome::UndefinedBehavior { .. }
                            | ObservedOutcome::AbnormalAbort { .. }
                    ),
                    "{id}: Miri must reject the null NonNull, got {miri:?}"
                );
            }
        }
    }
}
