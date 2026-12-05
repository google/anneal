// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust edge-case tests for `anneal-itree-diff` telemetry honesty
//! validation, bug deduplication lifecycle and signature checks, trace
//! observer spine queries, and corpus directory loading.

#![forbid(unsafe_code)]

use std::{fs, path::Path};

use anneal_itree_diff::{
    dedup::{
        BugRegistry, BugStatus, CanonicalBugFingerprint, DedupRecordOutcome,
        KNOWN_BUG_RECORD_SCHEMA, KnownBugRecord, format_bug_summary,
        normalize_lean_fault_or_accept_kind, normalize_mir_eval_fault_or_accept_kind,
    },
    evaluate_metamorphic_duality,
    fuzzer::{FuzzArithOp, FuzzProgram, FuzzStep},
    load_fuzz_programs_from_dir, load_fuzz_seeds_from_dir,
    outcome::{
        AuthorityRunResult, CallerFrameLaw, IntKind, TerminalOutcome, TraceVal, UbFaultClass,
        compute_boundary_mem_digest,
    },
    rustc_runner::RustcDualResult,
    shrink::{ShrinkFailureSignature, ShrinkInput, ShrinkStep, ShrinkableCase},
    telemetry::{
        ALPHA_BANNER_DEFAULT, DifferentialRunTelemetry, EvidenceBlockTelemetry,
        SEMANTIC_DETAIL_SCHEMA, SemanticDetailRecord, TRUST_TIER_DEFAULT,
    },
    trace_observer::{EnvSchedule, ObservableSpine, TraceRecorder},
};

fn dummy_auth(authority: &str, outcome: TerminalOutcome) -> AuthorityRunResult {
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

fn base_semantic_detail_record() -> SemanticDetailRecord {
    SemanticDetailRecord {
        schema: SEMANTIC_DETAIL_SCHEMA.to_string(),
        alpha_notice: ALPHA_BANNER_DEFAULT.to_string(),
        repo: "google/zerocopy".to_string(),
        branch: "main".to_string(),
        commit_sha: "a".repeat(40),
        commit_unix_ts: 1_700_000_000,
        mir_dialect: "mir_v1_itree".to_string(),
        environment_profile: "local-itree-diff".to_string(),
        trust_tier: TRUST_TIER_DEFAULT.to_string(),
        build_freshness: "verified_at_head".to_string(),
        build_exit_code: 0,
        overall_status: "PASS".to_string(),
        source_url: String::new(),
        evidence_blocks: vec![EvidenceBlockTelemetry {
            domain: "differential_oracle".to_string(),
            evidence_grade: "empirical_difftest".to_string(),
            build_freshness: "verified_at_head".to_string(),
            build_exit_code: 0,
            overall_status: "PASS".to_string(),
        }],
        differential_runs: vec![DifferentialRunTelemetry {
            suite: "itree_diff_corpus".to_string(),
            legs: vec!["miri_tree_borrows".to_string(), "lean_compositional_itree".to_string()],
            compared_count: 1,
            agree_count: 1,
            unsound_missed_fault_count: 0,
            value_mismatch_count: 0,
            kernel_checked_count: 1,
            sound_conservative_abstraction_count: 0,
            undeclared_ub_fault_count: 0,
            disclosed_gap_count: 0,
            degraded_count: 0,
            tool_error_count: 0,
            panic_agreed_count: 0,
            expectation_mismatch_count: 0,
            overall_status: "PASS".to_string(),
        }],
        known_bugs: Vec::new(),
    }
}

#[test]
fn telemetry_validate_honesty_rejects_bad_schema_status_stale_pass_and_block_pass() {
    let valid = base_semantic_detail_record();
    assert!(valid.validate_honesty().is_ok());

    let mut bad_schema = valid.clone();
    bad_schema.schema = "anneal-other-schema/v0".to_string();
    let err = bad_schema.validate_honesty().unwrap_err();
    assert!(err.contains("unexpected schema"), "unexpected err: {err}");

    let mut bad_status = valid.clone();
    bad_status.overall_status = "UNKNOWN".to_string();
    let err = bad_status.validate_honesty().unwrap_err();
    assert!(err.contains("invalid overall_status"), "unexpected err: {err}");

    // Stale parent with PASS must fail at the parent freshness gate even when
    // the evidence block itself claims verified PASS.
    let mut stale_pass = valid.clone();
    stale_pass.build_freshness = "stale".to_string();
    let err = stale_pass.validate_honesty().unwrap_err();
    assert!(
        err.contains("overall_status PASS forbidden when build_freshness="),
        "unexpected err: {err}"
    );

    // Non-zero build_exit_code with PASS must also fail at the parent gate.
    let mut nonzero_pass = valid.clone();
    nonzero_pass.build_freshness = "failed_or_oom".to_string();
    nonzero_pass.build_exit_code = 1;
    let err = nonzero_pass.validate_honesty().unwrap_err();
    assert!(
        err.contains("overall_status PASS forbidden when build_freshness="),
        "unexpected err: {err}"
    );

    // An evidence block cannot claim PASS when parent overall_status is
    // UNVERIFIED even if the block and parent freshness are VerifiedAtHead.
    let mut block_pass_under_unverified = valid;
    block_pass_under_unverified.overall_status = "UNVERIFIED".to_string();
    block_pass_under_unverified.differential_runs.clear();
    let err = block_pass_under_unverified.validate_honesty().unwrap_err();
    assert!(err.contains("cannot report PASS when parent"), "unexpected err: {err}");

    block_pass_under_unverified.evidence_blocks[0].overall_status = "UNVERIFIED".to_string();
    assert!(block_pass_under_unverified.validate_honesty().is_ok());
}

#[test]
fn dedup_status_tags_lifecycle_summary_and_signature_shape_edges() {
    // 1. BugStatus::parse and BugStatus::as_str round-trip every variant.
    assert_eq!(BugStatus::parse("open"), Some(BugStatus::Open));
    assert_eq!(BugStatus::parse("triaged"), Some(BugStatus::Triaged));
    assert_eq!(BugStatus::parse("fixed"), Some(BugStatus::Fixed));
    assert_eq!(BugStatus::parse("closed"), None);
    assert_eq!(BugStatus::Open.as_str(), "open");
    assert_eq!(BugStatus::Triaged.as_str(), "triaged");
    assert_eq!(BugStatus::Fixed.as_str(), "fixed");

    // 2. Bool TraceVal shape tag and Returned normalization across authorities.
    let bool_ret = TerminalOutcome::Returned {
        ret: TraceVal::Bool { value: true },
        mem_digest: compute_boundary_mem_digest(&[vec![Some(0x10), Some(1)]]),
    };
    let bool_o0 = dummy_auth("rustc-O0", bool_ret.clone());
    let bool_o2 = dummy_auth("rustc-O2", bool_ret.clone());
    let dual = RustcDualResult {
        o0: bool_o0,
        o2: bool_o2,
        parity_ok: true,
        skipped_for_ub: false,
        mismatch_detail: None,
    };
    let lean_called = dummy_auth("lean-compositional-itree", bool_ret.clone());
    let lean_inlined = dummy_auth("lean-strict-verbatim", bool_ret.clone());
    let receipt =
        evaluate_metamorphic_duality(&dual, None, &lean_called, &dual, None, lean_inlined);
    assert!(receipt.duality_holds, "unexpected failure: {}", receipt.detail);
    assert!(
        receipt.twin_outcome_summary.contains("returned(bool)@eq0"),
        "missing bool shape tag in twin_outcome_summary: {}",
        receipt.twin_outcome_summary
    );
    assert_eq!(normalize_lean_fault_or_accept_kind(Some(&lean_called)), "returned");
    assert_eq!(normalize_mir_eval_fault_or_accept_kind(Some(&lean_called)), "returned");

    // 3. KnownBugRecord::validate rejects whitespace-only bug_id and accepts
    //    triaged records without fixed_sha.
    let mut rec = KnownBugRecord {
        schema_version: KNOWN_BUG_RECORD_SCHEMA.to_string(),
        repo: "google/zerocopy".to_string(),
        bug_id: "   ".to_string(),
        branch_scope: "main".to_string(),
        exposed_on_main: true,
        dialect_key: "mir_v1_itree".to_string(),
        source: "itree_diff_fuzzer".to_string(),
        status: "triaged".to_string(),
        severity: "P0".to_string(),
        witness_polarity: "unsound_missed_ub".to_string(),
        summary: "summary".to_string(),
        tracking_url: String::new(),
        repro_case_id: "repro_0123456789ab_0".to_string(),
        introduced_sha: "b".repeat(40),
        fixed_sha: String::new(),
    };
    let err = rec.validate().unwrap_err();
    assert!(err.contains("missing bug_id"), "unexpected err: {err}");
    rec.bug_id = "ITREE-MISSUB-0123456789ab".to_string();
    assert!(rec.validate().is_ok());

    // 4. format_bug_summary preserves short strings and bounds >1024-byte text.
    let short_fp = CanonicalBugFingerprint::new(
        "main",
        "mir_v1_itree",
        "unsound_accept:missed_ub:ref=fault_ub:lean=returned",
        vec!["arith_imm".to_string()],
        "out_of_bounds",
        "returned",
        "abcd1234",
    );
    let short_summary = format_bug_summary(&short_fp, 12, true);
    assert_eq!(
        short_summary,
        "[mir=arith_imm] Miri=out_of_bounds vs Lean=returned (skel=abcd1234, evals=12, 1min=true)"
    );
    let long_fp = CanonicalBugFingerprint::new(
        "main",
        "mir_v1_itree",
        "unsound_accept:missed_ub:ref=fault_ub:lean=returned",
        vec!["arith_imm".to_string()],
        format!("{}\u{00e9}", "x".repeat(1002)),
        "returned",
        "abcd1234",
    );
    let long_summary = format_bug_summary(&long_fp, 12, true);
    assert_eq!(long_summary.len(), 1023);
    assert!(long_summary.starts_with("[mir=arith_imm] Miri=xxx"));
    assert!(long_summary.ends_with('x'));

    // 5. record_shrinkable_case rejects invalid verdict_kind via
    //    validate_signature_shape while admitting valid unsound_accept.
    let sc = ShrinkableCase {
        name: "sig_shape_edge".to_string(),
        scalar_width: IntKind::U32,
        inputs: vec![ShrinkInput { local_id: 0, width: IntKind::U32, value: 1, align_hint: None }],
        struct_fields: Vec::new(),
        slice_len: None,
        slice_align: 1,
        helpers: Vec::new(),
        steps: vec![ShrinkStep::ArithImm { dst_local: 0, op: FuzzArithOp::Add, imm: 1 }],
        env_schedule: EnvSchedule::default(),
        return_local: 0,
    };
    let miri_ub =
        dummy_auth("miri", TerminalOutcome::FaultUb { detail: "out-of-bounds read".to_string() });
    let lean_ret = dummy_auth("lean-compositional-itree", bool_ret);
    let skipped_dual = RustcDualResult::skipped_for_ub("Miri UB");
    let mut sig = ShrinkFailureSignature {
        verdict_kind: "bogus_verdict",
        ref_outcome_kind: "fault_ub",
        lean_outcome_kind: "returned",
        mismatch_category: "missed_ub",
        ref_ub_class: Some(UbFaultClass::PointerOrMemoryAccess),
        lean_ub_class: None,
        lean_fault_site_kind: "returned".to_string(),
        metamorphic_relations: Vec::new(),
        metamorphic_leg_kinds: String::new(),
        spine_relation: None,
    };
    let head_sha = "c".repeat(40);
    let mut reg = BugRegistry::new("google/zerocopy");
    let bad_out = reg.record_shrinkable_case(
        &sc,
        &sig,
        Some(&skipped_dual),
        Some(&miri_ub),
        Some(&lean_ret),
        "main",
        true,
        "mir_v1_itree",
        &head_sha,
        1,
        true,
    );
    match bad_out {
        DedupRecordOutcome::Provisional { reason } => {
            assert!(reason.contains("invalid shrinkable verdict_kind"), "reason: {reason}");
        }
        other => panic!("expected Provisional for invalid verdict_kind, got {other:?}"),
    }

    sig.verdict_kind = "unsound_accept";
    let ok_out = reg.record_shrinkable_case(
        &sc,
        &sig,
        Some(&skipped_dual),
        Some(&miri_ub),
        Some(&lean_ret),
        "main",
        true,
        "mir_v1_itree",
        &head_sha,
        1,
        true,
    );
    assert!(matches!(ok_out, DedupRecordOutcome::NewBug { .. }), "got {ok_out:?}");
}

#[test]
fn trace_observer_recorder_and_spine_extract_branches_and_caller_checks() {
    let mut rec = TraceRecorder::new(EnvSchedule::default());
    rec.record_branch(2, "0_u32", 5);
    rec.record_caller_frame_check("both_ok", true, true);
    rec.record_caller_frame_check("allocs_failed", true, false);
    rec.record_caller_frame_check("locals_failed", false, true);
    rec.record_caller_frame_check("both_failed", false, false);
    rec.record_branch(5, "otherwise", 9);

    assert_eq!(
        rec.spine.branch_tags(),
        vec![(2, "0_u32".to_string(), 5), (5, "otherwise".to_string(), 9)]
    );
    assert_eq!(
        rec.spine.caller_frame_checks(),
        vec![
            ("both_ok".to_string(), true, true, true),
            ("allocs_failed".to_string(), true, false, false),
            ("locals_failed".to_string(), false, true, false),
            ("both_failed".to_string(), false, false, false),
        ]
    );
    assert_eq!(rec.spine.erased_branch_spine().len(), 4);
    assert!(rec.spine.erased_call_spine().is_empty());
}

#[test]
fn corpus_loading_validates_empty_path_symlinks_and_json_formats() {
    let err = load_fuzz_programs_from_dir(Path::new("")).unwrap_err();
    assert!(err.contains("non-empty"), "unexpected err: {err}");
    let err = load_fuzz_seeds_from_dir(Path::new("")).unwrap_err();
    assert!(err.contains("non-empty"), "unexpected err: {err}");

    let tmp = tempfile::tempdir().expect("create tempdir");
    let valid_dir = tmp.path().join("valid");
    fs::create_dir_all(&valid_dir).expect("create valid dir");

    let prog1 = FuzzProgram {
        seed: 101,
        index: 0,
        input_x: 3,
        input_y: 7,
        steps: vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 5 }],
        applied_mutators: Vec::new(),
    };
    let prog2 = FuzzProgram {
        seed: 102,
        index: 1,
        input_x: 9,
        input_y: 2,
        steps: vec![FuzzStep::BranchMix { then_imm: 1, else_imm: 2 }],
        applied_mutators: Vec::new(),
    };
    fs::write(valid_dir.join("a.json"), serde_json::to_string(&prog1).unwrap()).unwrap();
    fs::write(valid_dir.join("b.jsonl"), format!("\n{}\n", serde_json::to_string(&prog2).unwrap()))
        .unwrap();

    let loaded = load_fuzz_programs_from_dir(&valid_dir).expect("load valid seeds");
    assert_eq!(loaded, vec![prog1.clone(), prog2.clone()]);
    let cases = load_fuzz_seeds_from_dir(&valid_dir).expect("lower valid seeds");
    assert_eq!(cases.len(), 2);
    assert_eq!(cases[0].id, "fuzz_s101_i000");
    assert_eq!(cases[1].id, "fuzz_s102_i001");

    #[cfg(unix)]
    {
        let target_file = tmp.path().join("outside.json");
        fs::write(&target_file, serde_json::to_string(&prog1).unwrap()).unwrap();
        let link_dir = tmp.path().join("with_symlink_entry");
        fs::create_dir_all(&link_dir).unwrap();
        std::os::unix::fs::symlink(&target_file, link_dir.join("linked.json")).unwrap();
        let err = load_fuzz_programs_from_dir(&link_dir).unwrap_err();
        assert!(err.contains("symlink"), "unexpected err: {err}");

        let dir_link = tmp.path().join("dir_link");
        std::os::unix::fs::symlink(&valid_dir, &dir_link).unwrap();
        let err = load_fuzz_seeds_from_dir(&dir_link).unwrap_err();
        assert!(err.contains("symlink"), "unexpected err: {err}");
    }
}
