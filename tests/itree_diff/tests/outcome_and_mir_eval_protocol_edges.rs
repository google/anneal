// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Boundary and protocol edge tests for `outcome` and `mir_eval_adapter`.

#![forbid(unsafe_code)]

use anneal_itree_diff::{
    mir_eval_adapter::{
        MirEvalAdapter, MirEvalAvailability, parse_mir_eval_output,
        parse_mir_eval_output_with_expected_args,
    },
    outcome::{
        AuthorityRunResult, CallerFrameLaw, OrderingVal, SpineCompareMode, TerminalOutcome,
        TraceVal, TraceVerdict, classify_four_way_with_ub_guard, compare_ub_fault_results,
        compute_boundary_mem_digest, normalize_unwind_reason, validate_boundary_slots_for_outcome,
        validate_terminal_boundary_slots,
    },
    trace_observer::ObservableSpine,
};

fn mk_auth(authority: &str, outcome: TerminalOutcome) -> AuthorityRunResult {
    AuthorityRunResult {
        authority: authority.to_string(),
        outcome,
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 1,
        post_only_mem_digest: false,
        entry_mem_digest: None,
    }
}

#[test]
fn trace_val_char_and_ordering_equality() {
    assert!(TraceVal::Char { scalar: 65 }.semantically_eq(&TraceVal::Char { scalar: 65 }));
    assert!(!TraceVal::Char { scalar: 65 }.semantically_eq(&TraceVal::Char { scalar: 66 }));

    let less = TraceVal::Ordering { value: OrderingVal::Less };
    let greater = TraceVal::Ordering { value: OrderingVal::Greater };
    assert!(less.semantically_eq(&TraceVal::Ordering { value: OrderingVal::Less }));
    assert!(!less.semantically_eq(&greater));
}

#[test]
fn terminal_outcome_unwound_aborted_and_slot_validation() {
    let unwound_a = TerminalOutcome::Unwound { mem_digest: "aa".repeat(32) };
    let unwound_b = TerminalOutcome::Unwound { mem_digest: "bb".repeat(32) };
    assert!(unwound_a.semantically_eq(&unwound_a.clone()));
    assert!(!unwound_a.semantically_eq(&unwound_b));

    let aborted_a = TerminalOutcome::Aborted { mem_digest: "cc".repeat(32) };
    let aborted_b = TerminalOutcome::Aborted { mem_digest: "dd".repeat(32) };
    assert!(aborted_a.semantically_eq(&aborted_a.clone()));
    assert!(!aborted_a.semantically_eq(&aborted_b));

    let bad_ret = validate_terminal_boundary_slots("miri", "returned", &[vec![Some(0x99)]]);
    assert!(
        bad_ret.as_ref().is_err_and(|e| e.contains("missing post-return boundary slot tag 0x10")),
        "expected missing 0x10 tag error, got {bad_ret:?}"
    );
    assert!(validate_terminal_boundary_slots("miri", "returned", &[vec![Some(0x10)]]).is_ok());

    let unwound_slots = vec![vec![Some(1)], vec![Some(0x20)]];
    assert!(
        validate_boundary_slots_for_outcome("miri", "unwound", None, Some(1), &unwound_slots)
            .is_ok()
    );
    let unwound_count_mismatch =
        validate_boundary_slots_for_outcome("miri", "unwound", None, Some(1), &[vec![Some(0x20)]]);
    assert!(
        unwound_count_mismatch.as_ref().is_err_and(|e| e.contains("boundary_slots count mismatch")),
        "expected boundary_slots count mismatch error, got {unwound_count_mismatch:?}"
    );
    let unwound_missing_tag = validate_boundary_slots_for_outcome(
        "miri",
        "unwound",
        None,
        Some(1),
        &[vec![Some(1)], vec![Some(0x99)]],
    );
    assert!(
        unwound_missing_tag
            .as_ref()
            .is_err_and(|e| e.contains("missing post-unwind boundary slot")),
        "expected missing 0x20 tag error, got {unwound_missing_tag:?}"
    );

    let mut merged = CallerFrameLaw::all_satisfied();
    let failed_locals = CallerFrameLaw {
        caller_locals_preserved: false,
        untouched_alloc_bytes_preserved: true,
        padding_mask_respected: true,
        violations: vec!["local mutated".to_string()],
    };
    merged.merge(&failed_locals);
    assert!(!merged.caller_locals_preserved);
    assert!(!merged.is_satisfied());
}

#[test]
fn four_way_classifier_and_ub_digest_guards() {
    let refused = TerminalOutcome::CaptureRefused { reason: "unsupported feature".to_string() };
    let rustc_ok = mk_auth(
        "rustc-O0",
        TerminalOutcome::Returned { ret: TraceVal::u32(1), mem_digest: "00".repeat(32) },
    );
    let rustc_o2_ok = mk_auth("rustc-O2", rustc_ok.outcome.clone());
    let miri_ok = mk_auth("miri", rustc_ok.outcome.clone());
    let miri_refused = mk_auth("miri", refused.clone());
    let lean_refused = mk_auth("lean", refused);

    // Accepting Miri Returned paired with Lean CaptureRefused classifies as
    // ConservativeOverApprox with undeclared_ub_fault: false (never Agree).
    let verdict_refused = classify_four_way_with_ub_guard(
        &rustc_ok,
        &rustc_o2_ok,
        false,
        Some(&miri_ok),
        Some(&lean_refused),
        None,
        SpineCompareMode::OutcomeOnly,
        None,
    );
    assert!(
        matches!(
            verdict_refused,
            TraceVerdict::ConservativeOverApprox {
                ub_refutation_disallowed: true,
                undeclared_ub_fault: false,
                ..
            }
        ),
        "expected ConservativeOverApprox for Returned vs CaptureRefused, got {verdict_refused:?}"
    );

    // Non-accepting Miri CaptureRefused paired with Lean FaultUb is an
    // UnsoundAccept mismatch, never ConservativeOverApprox.
    let lean_ub = mk_auth("lean", TerminalOutcome::FaultUb { detail: "ub: test".to_string() });
    let verdict_mismatch = classify_four_way_with_ub_guard(
        &rustc_ok,
        &rustc_o2_ok,
        false,
        Some(&miri_refused),
        Some(&lean_ub),
        None,
        SpineCompareMode::OutcomeOnly,
        None,
    );
    assert!(
        matches!(verdict_mismatch, TraceVerdict::UnsoundAccept { .. }),
        "expected UnsoundAccept for CaptureRefused vs FaultUb, got {verdict_mismatch:?}"
    );

    // Asymmetric missing entry_mem_digest without post_only_mem_digest fails.
    let mut ub_no_digest =
        mk_auth("miri", TerminalOutcome::FaultUb { detail: "ub: dangling".to_string() });
    ub_no_digest.post_only_mem_digest = false;
    let mut ub_with_digest =
        mk_auth("lean", TerminalOutcome::FaultUb { detail: "ub: dangling".to_string() });
    ub_with_digest.entry_mem_digest = Some("aa".repeat(32));
    let ub_err = compare_ub_fault_results(&ub_no_digest, &ub_with_digest);
    assert!(
        ub_err.as_ref().is_err_and(|e| e.contains("missing authenticated entry-input digest")),
        "expected missing digest error, got {ub_err:?}"
    );

    // Diverged with mismatched step fuel is ConservativeOverApprox, not Agree.
    let rustc_div_o0 = mk_auth("rustc-O0", TerminalOutcome::Diverged { fuel: 100 });
    let rustc_div_o2 = mk_auth("rustc-O2", TerminalOutcome::Diverged { fuel: 100 });
    let miri_div = mk_auth("miri", TerminalOutcome::Diverged { fuel: 100 });
    let lean_div = mk_auth("lean", TerminalOutcome::Diverged { fuel: 50 });
    let verdict_div = classify_four_way_with_ub_guard(
        &rustc_div_o0,
        &rustc_div_o2,
        false,
        Some(&miri_div),
        Some(&lean_div),
        None,
        SpineCompareMode::OutcomeOnly,
        None,
    );
    assert!(
        matches!(
            verdict_div,
            TraceVerdict::ConservativeOverApprox { undeclared_ub_fault: false, .. }
        ),
        "expected ConservativeOverApprox for mismatched fuel, got {verdict_div:?}"
    );
}

#[test]
fn normalize_unwind_reason_overflow_requires_both_affixes() {
    assert_eq!(normalize_unwind_reason("attempt to cast"), "unwind:attempt to cast");
    assert_eq!(normalize_unwind_reason("value with overflow"), "unwind:value with overflow");
    assert_eq!(normalize_unwind_reason("attempt to add with overflow"), "panic:overflow");
}

#[test]
fn mir_eval_protocol_entry_slot_detection_and_empty_discriminants() {
    let cases = [
        (
            "returned_bool",
            0,
            serde_json::json!({
                "kind": "returned",
                "value": {"kind": "returned", "ret": {"kind": "bool", "value": true}}
            }),
            vec![Some(0x10), Some(1)],
        ),
        (
            "returned_bytes",
            0,
            serde_json::json!({
                "kind": "returned",
                "value": {"kind": "returned", "ret": {"kind": "bytes", "value": []}}
            }),
            vec![Some(0x10)],
        ),
        (
            "unwound",
            0,
            serde_json::json!({"kind": "returned", "value": {"kind": "unwound"}}),
            vec![Some(0x20)],
        ),
        ("aborted", 4, serde_json::json!({"kind": "aborted", "value": {}}), vec![Some(0x30)]),
    ];

    for (label, exit_code, outcome_json, post_slot) in cases {
        let single_json = serde_json::json!([&post_slot]);
        let stdout_single = serde_json::json!({
            "outcome": outcome_json,
            "boundary_slots": single_json
        })
        .to_string();
        let res_single = parse_mir_eval_output_with_expected_args(
            Some(exit_code),
            &stdout_single,
            "",
            0,
            1,
            None,
            None,
        );
        assert!(res_single.tool_error.is_none(), "{label} single err: {:?}", res_single.tool_error);
        assert_eq!(
            res_single.entry_mem_digest, None,
            "{label} single post slot must have no entry digest"
        );

        let entry_slot = vec![Some(7u8)];
        let two_json = serde_json::json!([&entry_slot, &post_slot]);
        let stdout_two = serde_json::json!({
            "outcome": outcome_json,
            "boundary_slots": two_json
        })
        .to_string();
        let res_two = parse_mir_eval_output_with_expected_args(
            Some(exit_code),
            &stdout_two,
            "",
            0,
            1,
            None,
            None,
        );
        assert!(res_two.tool_error.is_none(), "{label} two-slot err: {:?}", res_two.tool_error);
        assert_eq!(
            res_two.entry_mem_digest,
            Some(compute_boundary_mem_digest(&[entry_slot])),
            "{label} two slots must digest the entry slot"
        );
    }

    let ub_empty = serde_json::json!({
        "outcome": {"kind": "fault", "value": {"kind": "undefined", "reason": "dangling"}},
        "boundary_slots": []
    })
    .to_string();
    let res_ub_empty =
        parse_mir_eval_output_with_expected_args(Some(2), &ub_empty, "", 0, 1, None, None);
    assert!(res_ub_empty.tool_error.is_none(), "ub empty err: {:?}", res_ub_empty.tool_error);
    assert_eq!(res_ub_empty.entry_mem_digest, None);

    let ub_with_entry = serde_json::json!({
        "outcome": {"kind": "fault", "value": {"kind": "undefined", "reason": "dangling"}},
        "boundary_slots": [[1]]
    })
    .to_string();
    let res_ub_entry =
        parse_mir_eval_output_with_expected_args(Some(2), &ub_with_entry, "", 0, 1, None, None);
    assert!(res_ub_entry.tool_error.is_none(), "ub entry err: {:?}", res_ub_entry.tool_error);
    assert_eq!(res_ub_entry.entry_mem_digest, Some(compute_boundary_mem_digest(&[vec![Some(1)]])));

    // Empty discriminants list falls back to variant index as discriminant.
    let enum_json = serde_json::json!({
        "outcome": {
            "kind": "returned",
            "value": {
                "kind": "returned",
                "ret": {"kind": "enum_val", "value": {"ty": {"discriminants": []}, "variant": 1}}
            }
        }
    })
    .to_string();
    let res_enum = parse_mir_eval_output(Some(0), &enum_json, "", 1);
    assert!(res_enum.tool_error.is_none(), "enum err: {:?}", res_enum.tool_error);
    match res_enum.outcome {
        TerminalOutcome::Returned {
            ret: TraceVal::Enum { variant_index, discriminant, .. },
            ..
        } => {
            assert_eq!(variant_index, 1);
            assert_eq!(discriminant, 1);
        }
        other => panic!("expected Returned Enum, got {other:?}"),
    }
}

#[cfg(unix)]
#[test]
fn mir_eval_probe_rejects_non_executable_override_and_accepts_executable() {
    use std::{collections::BTreeMap, ffi::OsString, fs, os::unix::fs::PermissionsExt};

    let tmp = tempfile::TempDir::new().expect("create tempdir");
    let non_exec = tmp.path().join("mir-eval-non-exec");
    fs::write(&non_exec, "#!/bin/sh\nexit 0\n").expect("write non-exec");
    fs::set_permissions(&non_exec, fs::Permissions::from_mode(0o644)).expect("chmod 0644");

    let env_non_exec =
        BTreeMap::from([("ANNEAL_MIR_EVAL_BIN".to_string(), OsString::from(non_exec.as_os_str()))]);
    let avail_non_exec = MirEvalAdapter::probe_with_env(|k| env_non_exec.get(k).cloned());
    assert!(
        matches!(
            avail_non_exec,
            MirEvalAvailability::InvalidConfig { ref reason } if reason.contains("not executable")
        ),
        "expected InvalidConfig for 0o644 file, got {avail_non_exec:?}"
    );

    let exec_bin = tmp.path().join("mir-eval-exec");
    fs::write(&exec_bin, "#!/bin/sh\nexit 0\n").expect("write exec");
    fs::set_permissions(&exec_bin, fs::Permissions::from_mode(0o755)).expect("chmod 0755");

    let env_exec =
        BTreeMap::from([("ANNEAL_MIR_EVAL_BIN".to_string(), OsString::from(exec_bin.as_os_str()))]);
    let avail_exec = MirEvalAdapter::probe_with_env(|k| env_exec.get(k).cloned());
    assert!(
        matches!(avail_exec, MirEvalAvailability::Available(_)),
        "expected Available for 0o755 executable, got {avail_exec:?}"
    );
}
