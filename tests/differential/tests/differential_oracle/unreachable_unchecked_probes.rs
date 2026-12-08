// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for diverging
//! `core::hint::unreachable_unchecked()` calls, which capture lowers to
//! `TerminatorKind.unreachable`:
//!
//! 1. Paths that leave the call cold return the same value as live Miri.
//! 2. Paths that reach the call fault `.undefined` exactly where live Miri
//!    reports undefined behavior.
//! 3. A literal-message panic in the same body still terminates as `.aborted`
//!    where live Miri panics, so the lowering leaves `CoreCallOp.panicAbort`
//!    alone.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, ExpectedMiriOutcome, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

const OUTCOME_HELPERS: &str = "\
private noncomputable def isAborted : Option (StepResult State TerminalOut) → Bool
  | some (.done (.aborted _)) => true
  | _ => false
";

const UNREACHABLE_V2_SRC: &str = r#"
pub fn cold_unreachable(x: u32) -> u32 {
    if x > 100 {
        unsafe { core::hint::unreachable_unchecked() }
    }
    x
}

pub fn match_unreachable(tag: u32) -> u32 {
    match tag {
        0 => 10,
        1 => 20,
        _ => unsafe { core::hint::unreachable_unchecked() },
    }
}

pub fn panic_or_unreachable(x: u32) -> u32 {
    if x == 0 {
        panic!("zero");
    }
    if x > 100 {
        unsafe { core::hint::unreachable_unchecked() }
    }
    x
}
"#;

const UNREACHABLE_MIRI_SRC: &str = r#"
#[inline(never)]
fn cold_unreachable(x: u32) -> u32 {
    if x > 100 {
        unsafe { core::hint::unreachable_unchecked() }
    }
    x
}

#[inline(never)]
fn match_unreachable(tag: u32) -> u32 {
    match tag {
        0 => 10,
        1 => 20,
        _ => unsafe { core::hint::unreachable_unchecked() },
    }
}

#[inline(never)]
fn panic_or_unreachable(x: u32) -> u32 {
    if x == 0 {
        panic!("zero");
    }
    if x > 100 {
        unsafe { core::hint::unreachable_unchecked() }
    }
    x
}

pub fn miri_cold_ok() -> u32 {
    cold_unreachable(100)
}

pub fn miri_cold_ub() -> u32 {
    cold_unreachable(core::hint::black_box(101))
}

pub fn miri_match_ok() -> u32 {
    match_unreachable(1)
}

pub fn miri_match_ub() -> u32 {
    match_unreachable(core::hint::black_box(7))
}

pub fn miri_mixed_ok() -> u32 {
    panic_or_unreachable(5)
}

pub fn miri_mixed_panics() -> u32 {
    panic_or_unreachable(core::hint::black_box(0))
}

pub fn miri_mixed_ub() -> u32 {
    panic_or_unreachable(core::hint::black_box(200))
}
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

#[derive(Clone, Copy)]
enum ProbeKind {
    /// Lean and Miri both return this `u32`.
    Ok(u32),
    /// Lean faults `.undefined`; Miri reports undefined behavior.
    ReachedUb,
    /// Lean terminates as `.aborted`; Miri panics.
    AbortPanics,
}

#[test]
fn unreachable_unchecked_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-unreachable-unchecked-")
        .tempdir()
        .expect("create unreachable_unchecked differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("unreachable_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("unreachable_v2.rs");
    fs::write(&src_path, UNREACHABLE_V2_SRC).expect("write unreachable_v2.rs");

    let selected = ["cold_unreachable", "match_unreachable", "panic_or_unreachable"];
    let compiled = env.capture_and_compile_v2(&cap_dir, "unreachable_v2", &src_path, &selected);

    // Structural capture assertions on `capture.json`: every body lowers its
    // `unreachable_unchecked()` call to `unreachable` and keeps no
    // `unsupported` terminator.
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    let bodies = cap_doc["program"]["bodies"].as_array().expect("bodies array");
    let count_terms = |name: &str, pred: &dyn Fn(&Value) -> bool| {
        let body = bodies
            .iter()
            .find(|b| b["identity"].as_str().unwrap_or("").ends_with(&format!("::{name}")))
            .unwrap_or_else(|| panic!("missing body {name}"));
        body["blocks"]
            .as_array()
            .expect("blocks array")
            .iter()
            .filter(|blk| pred(&blk["terminator"]))
            .count()
    };
    let is_unreachable = |t: &Value| t["kind"] == "unreachable";
    let is_unsupported = |t: &Value| t["kind"] == "unsupported";
    for name in selected {
        assert!(count_terms(name, &is_unreachable) >= 1, "{name} must lower to unreachable");
        assert_eq!(count_terms(name, &is_unsupported), 0, "{name} must not keep unsupported");
    }

    let q1 = |x: u32| LeanQuery { args: vec![s_u32(x)], caller_mem: vec![] };

    let probes: [(&str, &str, LeanQuery, ProbeKind); 7] = [
        ("cold_ok", "cold_unreachable", q1(100), ProbeKind::Ok(100)),
        ("cold_ub", "cold_unreachable", q1(101), ProbeKind::ReachedUb),
        ("match_ok", "match_unreachable", q1(1), ProbeKind::Ok(20)),
        ("match_ub", "match_unreachable", q1(7), ProbeKind::ReachedUb),
        ("mixed_ok", "panic_or_unreachable", q1(5), ProbeKind::Ok(5)),
        ("mixed_panics", "panic_or_unreachable", q1(0), ProbeKind::AbortPanics),
        ("mixed_ub", "panic_or_unreachable", q1(200), ProbeKind::ReachedUb),
    ];

    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n{OUTCOME_HELPERS}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalar {} {bits} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0
            ),
            ProbeKind::ReachedUb => format!("isUb (runCase prog_{func} {q_lit})"),
            ProbeKind::AbortPanics => format!("isAborted (runCase prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "UnreachableMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("unreachable_miri.rs");
    fs::write(&miri_src_path, UNREACHABLE_MIRI_SRC).expect("write Miri source");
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
                ProbeKind::ReachedUb => {
                    mk_miri_case(id, &miri_src_path, &miri_fn, Expectation::Ub, None)
                }
                ProbeKind::AbortPanics => {
                    let mut case = mk_miri_case(
                        id,
                        &miri_src_path,
                        &miri_fn,
                        Expectation::UnsupportedControl,
                        None,
                    );
                    case.expected_miri = Some(ExpectedMiriOutcome::Panic);
                    case
                }
            }
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for unreachable_unchecked probes");

    for (id, func, query, kind) in &probes {
        let miri = &miri_outcomes[*id];
        match *kind {
            ProbeKind::AbortPanics => {
                // A panic under `-Cpanic=unwind` (Miri's harness) is an abort
                // under `-Cpanic=abort`; the Lean theorem above pins
                // `.aborted`.
                assert!(
                    matches!(miri, ObservedOutcome::Panic { .. }),
                    "{id}: Miri must panic, got {miri:?}"
                );
            }
            ProbeKind::Ok(v) => {
                let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                    int_kind: IntKind::U32,
                    bits: u128::from(v),
                }));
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
            ProbeKind::ReachedUb => {
                // The Lean theorem above pins `.fault .undefined`; live Miri
                // must report undefined behavior at the same call.
                let miri_leg = observed_to_leg(miri);
                assert!(
                    matches!(miri_leg, LegOutcome::Ub(_)),
                    "{id}: Miri must report UB at unreachable_unchecked(), got {miri:?}"
                );
                let lean_leg = LegOutcome::Ub("lean_kernel_undefined".into());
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
            }
        }
    }
}
