// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` (Profile v2 and Profile v3 Tree Borrows)
//! differential probes for calls to `#[target_feature]` functions:
//!
//! 1. A portable call agrees across Miri, Lean v2, and Lean v3 TB.
//! 2. Calling a safe `avx2` function or an `unsafe` `pclmulqdq` function from
//!    an entry that does not require those features is undefined behavior in
//!    Miri (whose x86_64 baseline enables neither feature) and faults
//!    `.undefined` in Lean v2 and Lean v3 TB.
//! 3. Lean v2 and Lean v3 TB only: an `avx2` entry calls the `avx2` function
//!    (defined, since every CPU that runs the entry supports `avx2`) but not
//!    the `pclmulqdq` function (`.undefined`). Miri has no leg here because
//!    its baseline CPU cannot run an `avx2` entry at all.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, width_str,
};

const BATCH_TB_PREAMBLE: &str = "\
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step
import Trusted.MirSemantics.Boundary
import Entries

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def execProgTb :
    Nat → Program → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepTbWith p { bodyMeta := [] } 0 s with
    | .step s' => execProgTb n p s'
    | other => some other

private noncomputable def runCaseTb (p : Program) (q : Query) :
    Option (StepResult StateTb TerminalOut) :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error k => some (.fault k)
  | .ok s0 => execProgTb 256 p s0

private noncomputable def isScalarTb (w : IntWidth) (bits : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false

private noncomputable def isUbTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .undefined) => true
  | _ => false
";

const TARGET_FEATURE_FNS: &str = r#"
fn portable_inc(x: u32) -> u32 { x.wrapping_add(1) }

#[target_feature(enable = "avx2")]
fn avx2_inc(x: u32) -> u32 { x.wrapping_add(1) }

#[target_feature(enable = "pclmulqdq")]
unsafe fn pclmulqdq_inc(x: u32) -> u32 { x.wrapping_add(1) }

pub fn tf_portable_call() -> u32 {
    portable_inc(41)
}

pub fn tf_safe_avx2_call_ub() -> u32 {
    unsafe { avx2_inc(41) }
}

pub fn tf_unsafe_pclmulqdq_call_ub() -> u32 {
    unsafe { pclmulqdq_inc(41) }
}

#[target_feature(enable = "avx2")]
pub fn tf_avx2_entry_calls_avx2() -> u32 {
    avx2_inc(41)
}

#[target_feature(enable = "avx2")]
pub fn tf_avx2_entry_calls_pclmulqdq_ub() -> u32 {
    unsafe { pclmulqdq_inc(41) }
}
"#;

#[test]
fn target_feature_call_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-target-feature-")
        .tempdir()
        .expect("create target-feature differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let selected = [
        "tf_portable_call",
        "tf_safe_avx2_call_ub",
        "tf_unsafe_pclmulqdq_call_ub",
        "tf_avx2_entry_calls_avx2",
        "tf_avx2_entry_calls_pclmulqdq_ub",
    ];

    // Positive probes: (id, fn_name, expected u32 return).
    let pass_probes: [(&str, &str, u128); 1] = [("portable", "tf_portable_call", 42)];
    // Deliberate-UB probes: (id, fn_name).
    let ub_probes: [(&str, &str); 2] = [
        ("safe_avx2_ub", "tf_safe_avx2_call_ub"),
        ("unsafe_pclmulqdq_ub", "tf_unsafe_pclmulqdq_call_ub"),
    ];
    // Lean-only probes from an `avx2` entry: (id, fn_name, expected u32 return)
    // and (id, fn_name) for `.undefined`.
    let lean_only_pass: [(&str, &str, u128); 1] =
        [("avx2_entry_avx2_call", "tf_avx2_entry_calls_avx2", 42)];
    let lean_only_ub: [(&str, &str); 1] =
        [("avx2_entry_pclmulqdq_ub", "tf_avx2_entry_calls_pclmulqdq_ub")];
    let q_lit = render_lean_query_literal(&LeanQuery { args: vec![], caller_mem: vec![] });

    // Profile v2 capture + Lean kernel.
    let cap_dir = work_dir.join("target_feature_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");
    let src_path = cap_dir.join("target_feature_v2.rs");
    fs::write(&src_path, TARGET_FEATURE_FNS).expect("write target_feature_v2.rs");
    let compiled = env.capture_and_compile_v2(&cap_dir, "target_feature_v2", &src_path, &selected);
    let cap_text = fs::read_to_string(&compiled.capture_json).expect("read capture.json");
    assert_eq!(
        cap_text.matches("\"required_target_features\"").count(),
        4,
        "every target-feature function must record its features"
    );
    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, ret) in pass_probes.iter().chain(&lean_only_pass) {
        batch_lean.push_str(&format!(
            "theorem case_{id} : isScalar {} {ret} (runCase prog_{func} {q_lit}) = true := by \
             decide +kernel\n",
            width_str(LeanIntWidth::I32).0
        ));
    }
    for (id, func) in ub_probes.iter().chain(&lean_only_ub) {
        batch_lean.push_str(&format!(
            "theorem case_{id} : isUb (runCase prog_{func} {q_lit}) = true := by decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "TargetFeatureV2Matrix.lean", &batch_lean);

    // Profile v3 Tree Borrows capture + Lean kernel on the same probes.
    let cap_dir_tb = work_dir.join("target_feature_cap_tb");
    fs::create_dir_all(&cap_dir_tb).expect("create TB capture subdir");
    let src_path_tb = cap_dir_tb.join("target_feature_v3_tb.rs");
    fs::write(&src_path_tb, TARGET_FEATURE_FNS).expect("write target_feature_v3_tb.rs");
    let compiled_tb =
        env.capture_and_compile_v3_tb(&cap_dir_tb, "target_feature_v3_tb", &src_path_tb, &selected);
    let mut batch_tb = format!("{BATCH_TB_PREAMBLE}\n");
    for (id, func, ret) in pass_probes.iter().chain(&lean_only_pass) {
        batch_tb.push_str(&format!(
            "theorem case_tb_{id} : isScalarTb {} {ret} (runCaseTb prog_{func} {q_lit}) = true := \
             by decide +kernel\n",
            width_str(LeanIntWidth::I32).0
        ));
    }
    for (id, func) in ub_probes.iter().chain(&lean_only_ub) {
        batch_tb.push_str(&format!(
            "theorem case_tb_{id} : isUbTb (runCaseTb prog_{func} {q_lit}) = true := by \
             decide +kernel\n"
        ));
    }
    env.check_lean_file(
        &cap_dir_tb,
        &compiled_tb.lean_path,
        "TargetFeatureTbMatrix.lean",
        &batch_tb,
    );

    // Live Miri and three-way classification.
    let mut miri_src = String::from(TARGET_FEATURE_FNS);
    for (id, func, _) in &pass_probes {
        miri_src.push_str(&format!("\npub fn miri_{id}() -> u32 {{ {func}() }}\n"));
    }
    for (id, func) in &ub_probes {
        miri_src.push_str(&format!("\npub fn miri_{id}() -> u32 {{ {func}() }}\n"));
    }
    let miri_src_path = work_dir.join("target_feature_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");
    let mut miri_cases: Vec<_> = pass_probes
        .iter()
        .map(|(id, _, ret)| {
            mk_miri_case(
                id,
                &miri_src_path,
                &format!("miri_{id}"),
                Expectation::Pass,
                Some(MirValue::Int { int_kind: IntKind::U32, bits: *ret }),
            )
        })
        .collect();
    for (id, _) in &ub_probes {
        miri_cases.push(mk_miri_case(
            id,
            &miri_src_path,
            &format!("miri_{id}"),
            Expectation::Ub,
            None,
        ));
    }
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for target-feature probes");
    let empty_query = LeanQuery { args: vec![], caller_mem: vec![] };
    let legs = pass_probes
        .iter()
        .map(|(id, func, ret)| {
            let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                int_kind: IntKind::U32,
                bits: *ret,
            }));
            (*id, *func, lean_leg)
        })
        .chain(
            ub_probes
                .iter()
                .map(|(id, func)| (*id, *func, LegOutcome::Ub("lean_undefined".into()))),
        );
    for (id, func, lean_leg) in legs {
        let miri_leg = observed_to_leg(&miri_outcomes[id]);
        let body_id = compiled.body_ids_by_fn[func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &empty_query)
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}"
        );
        assert!(
            matches!(v.disposition, ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag),
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
}
