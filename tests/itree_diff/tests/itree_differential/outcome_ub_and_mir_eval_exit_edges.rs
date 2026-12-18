// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case coverage for `anneal_itree_diff`: corpus seed validation,
//! `IntKind` bit-masking and `TraceVal` enum equality, disclosed-gap and UB
//! cause compatibility, 4-way classification and spine comparison,
//! `anneal-mir-eval` JSON/exit-code protocol guards, and provenance/cache
//! checks.

use std::path::Path;

use anneal_itree_diff::{
    fuzzer::FuzzProgram, load_fuzz_programs_from_dir, telemetry::TelemetryContext,
};
use tempfile::TempDir;

use super::*;

fn make_auth(
    authority: &str,
    outcome: TerminalOutcome,
    spine: ObservableSpine,
) -> AuthorityRunResult {
    AuthorityRunResult {
        authority: authority.to_string(),
        outcome,
        spine,
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 1,
        post_only_mem_digest: false,
        entry_mem_digest: None,
    }
}

pub(super) fn corpus_seed_validation_and_cache_root_provenance_edges() {
    let tmp = TempDir::new().expect("create temp corpus dir");
    let bad_prog = FuzzProgram {
        seed: 7,
        index: 0,
        input_x: 1,
        input_y: 2,
        steps: vec![FuzzStep::HelperCall { callee_idx: 99, bias: 1 }],
        applied_mutators: Vec::new(),
    };
    let jsonl = serde_json::to_string(&bad_prog).expect("serialize bad FuzzProgram");
    fs::write(tmp.path().join("bad.jsonl"), format!("{jsonl}\n")).expect("write bad.jsonl");

    let seed_err = load_fuzz_programs_from_dir(tmp.path())
        .expect_err("invalid HelperCall callee_idx must fail seed validation");
    assert!(seed_err.contains("invalid seed"), "unexpected err: {seed_err}");
    assert!(seed_err.contains("HelperCall callee_idx=99"), "unexpected err: {seed_err}");

    let cache_err = validate_cache_root_outside_checkout(Path::new("/tmp/repo"), Path::new(""))
        .expect_err("empty cache_root must fail closed");
    assert!(cache_err.contains("cache_root is empty"), "unexpected err: {cache_err}");

    let mut ctx = TelemetryContext::discover(Path::new("/nonexistent/repo"));
    ctx.head_provenance_verified = true;
    ctx.commit_sha = "a".repeat(40);
    ctx.discovered_head_sha = Some("b".repeat(40));
    assert!(!ctx.is_verified_for_commit(), "mismatched HEAD SHA must fail provenance check");
    ctx.discovered_head_sha = Some("A".repeat(40));
    assert!(ctx.is_verified_for_commit(), "case-insensitive matching SHA must pass");
}

pub(super) fn outcome_mask_bits_enum_eq_disclosed_gap_and_ub_cause_edges() {
    assert_eq!(IntKind::U8.mask_bits(0x1ff), 0xff);
    assert_eq!(IntKind::U16.mask_bits(0x1_0001), 1);
    assert_eq!(IntKind::U128.mask_bits(u128::MAX), u128::MAX);

    let enum_val = |variant_index, discriminant| TraceVal::Enum {
        type_name: "E".to_string(),
        variant_name: "V".to_string(),
        variant_index,
        discriminant,
        tag_bytes: Some(1),
    };
    let e05 = enum_val(0, 5);
    assert!(e05.semantically_eq(&enum_val(0, 5)));
    assert!(!e05.semantically_eq(&enum_val(1, 5)));
    assert!(!e05.semantically_eq(&enum_val(0, 6)));

    let ws_gap = DisclosedGapSpec::new(DisclosedGapKind::UnbridgedSemantics, "   ");
    assert!(!ws_gap.matches_lean_outcome(&TerminalOutcome::CaptureRefused {
        reason: "anything   with   spaces".to_string(),
    }));
    assert!(!ws_gap.matches_lean_outcome(&TerminalOutcome::FaultUb {
        detail: "fault   with   spaces".to_string(),
    }));

    let custom_gap = DisclosedGapSpec::new(DisclosedGapKind::UnbridgedSemantics, "custom");
    assert!(!custom_gap.matches_lean_outcome(&TerminalOutcome::FaultUb {
        detail: "division by zero during custom".to_string(),
    }));
    assert!(custom_gap.matches_lean_outcome(&TerminalOutcome::FaultUb {
        detail: "unbridged custom construct".to_string(),
    }));

    assert!(!ub_fault_causes_compatible("", ""));
    assert!(!ub_fault_causes_compatible("   ", "   "));
    assert!(!ub_fault_causes_compatible("synth_alpha", "synth_beta"));
    assert!(ub_fault_causes_compatible("synth_alpha", "  synth_alpha  "));

    assert!(!ub_fault_causes_compatible(
        "callee `foo` scheduled ReturnBytes invalid: bad",
        "invalid scheduled ReturnBytes for bar",
    ));
    assert!(ub_fault_causes_compatible(
        "callee `foo` scheduled ReturnBytes invalid: bad",
        "invalid scheduled ReturnBytes for foo",
    ));
}

pub(super) fn four_way_o0_o2_miri_ub_guard_and_obs_erased_spine_edges() {
    let ok_ret = |v: u32, dig: &str| TerminalOutcome::Returned {
        ret: TraceVal::u32(v),
        mem_digest: dig.to_string(),
    };
    let branch_spine = ObservableSpine {
        events: vec![ObservableEvent::BranchTag { block: 0, discr: "1".to_string(), target: 1 }],
    };
    let empty_spine = ObservableSpine::default();

    let o0_branch = make_auth("rustc-O0", ok_ret(7, "d"), branch_spine);
    let o2_empty = make_auth("rustc-O2", ok_ret(7, "d"), empty_spine.clone());
    let v_o0_o2 = classify_four_way(
        &o0_branch,
        &o2_empty,
        None,
        None,
        None,
        SpineCompareMode::FullBranchesAndCalls,
        None,
    );
    match &v_o0_o2 {
        TraceVerdict::UnsoundAccept { detail } => {
            assert!(
                detail.contains("rustc O0 vs O2")
                    && detail.contains("branch tag spine mismatch")
                    && !detail.contains("terminal outcome divergence"),
                "{detail}"
            );
        }
        other => panic!("unexpected O0 vs O2 verdict: {other:?}"),
    }

    let o0_2 = make_auth("rustc-O0", ok_ret(2, "d2"), empty_spine.clone());
    let o2_2 = make_auth("rustc-O2", ok_ret(2, "d2"), empty_spine.clone());
    let miri_1 = make_auth("miri", ok_ret(1, "d1"), empty_spine.clone());
    let v_miri = classify_four_way(
        &o0_2,
        &o2_2,
        Some(&miri_1),
        None,
        None,
        SpineCompareMode::OutcomeOnly,
        None,
    );
    match &v_miri {
        TraceVerdict::UnsoundAccept { detail } => {
            assert!(detail.contains("miri vs rustc-O0 outcome divergence"), "{detail}");
        }
        other => panic!("unexpected miri vs O0 verdict: {other:?}"),
    }

    let skipped =
        AuthorityRunResult::skipped_for_ub("rustc-O0", "expected-UB skipped without Miri");
    let lean_acc = make_auth("lean", ok_ret(0, "d0"), empty_spine);
    let v_ub = classify_four_way_with_ub_guard(
        &skipped,
        &skipped,
        true,
        None,
        Some(&lean_acc),
        None,
        SpineCompareMode::OutcomeOnly,
        None,
    );
    assert!(
        matches!(
            &v_ub,
            TraceVerdict::UnsoundAccept { detail } if detail.contains("expected-UB case accepted")
        ),
        "unexpected UB guard verdict: {v_ub:?}"
    );

    let s1 = ObservableSpine {
        events: vec![ObservableEvent::CallEnter {
            callee: "f".to_string(),
            arg_bytes: vec![vec![Some(1)]],
            arg_reprs: vec!["u8".to_string()],
        }],
    };
    let s2 = ObservableSpine {
        events: vec![ObservableEvent::CallEnter {
            callee: "f".to_string(),
            arg_bytes: vec![vec![Some(2)]],
            arg_reprs: vec!["u8".to_string()],
        }],
    };
    let sp_err = compare_spines("r", &s1, "c", &s2, SpineCompareMode::ObsErasedCallsOnly)
        .expect_err("CallEnter arg difference must fail ObsErasedCallsOnly");
    assert!(sp_err.contains("obs-erased observable spine mismatch"), "{sp_err}");
}

pub(super) fn mir_eval_protocol_exit_codes_scalar_masking_and_tuple_refusal_edges() {
    let res_bad_exit =
        parse_mir_eval_output(Some(1), r#"{"outcome":{"kind":"out_of_fuel"}}"#, "bad", 1);
    assert!(
        res_bad_exit.tool_error.as_deref().unwrap_or("").contains("unexpected exit code"),
        "{:?}",
        res_bad_exit.tool_error
    );

    let res_unwound = parse_mir_eval_output(
        Some(2),
        r#"{"outcome":{"kind":"returned","value":{"kind":"unwound"}}}"#,
        "",
        1,
    );
    assert!(
        res_unwound.tool_error.as_deref().unwrap_or("").contains("Unwound JSON with exit code"),
        "{:?}",
        res_unwound.tool_error
    );

    let res_undef = parse_mir_eval_output(
        Some(0),
        r#"{"outcome":{"kind":"fault","value":{"kind":"undefined","reason":"ub"}}}"#,
        "",
        1,
    );
    assert!(
        res_undef.tool_error.as_deref().unwrap_or("").contains("undefined JSON with exit code"),
        "{:?}",
        res_undef.tool_error
    );

    let res_unsup = parse_mir_eval_output(
        Some(0),
        r#"{"outcome":{"kind":"fault","value":{"kind":"unsupported","reason":"no"}}}"#,
        "",
        1,
    );
    assert!(
        res_unsup.tool_error.as_deref().unwrap_or("").contains("unsupported JSON with exit code"),
        "{:?}",
        res_unsup.tool_error
    );

    let res_scalar = parse_mir_eval_output(
        Some(0),
        "{\"outcome\":{\"kind\":\"returned\",\"value\":{\"kind\":\"returned\",\"ret\":\
         {\"kind\":\"scalar\",\"value\":{\"width\":\"i8\",\"signed\":false,\"bits\":\"0x1ff\"}}}}}",
        "",
        1,
    );
    assert!(res_scalar.tool_error.is_none());
    assert!(
        matches!(
            res_scalar.outcome,
            TerminalOutcome::Returned {
                ret: TraceVal::Scalar { kind: IntKind::U8, bits: 0xff },
                ..
            }
        ),
        "out-of-width scalar must mask to u8 (0xff): {:?}",
        res_scalar.outcome
    );

    let res_tuple = parse_mir_eval_output(
        Some(0),
        "{\"outcome\":{\"kind\":\"returned\",\"value\":{\"kind\":\"returned\",\"ret\":\
         {\"kind\":\"tuple\",\"value\":[{\"kind\":\"bytes\",\"value\":[]}]}}}}",
        "",
        1,
    );
    assert!(res_tuple.tool_error.is_none());
    assert!(
        matches!(res_tuple.outcome, TerminalOutcome::CaptureRefused { .. }),
        "unrepresentable tuple element must refuse whole tuple: {:?}",
        res_tuple.outcome
    );
}
