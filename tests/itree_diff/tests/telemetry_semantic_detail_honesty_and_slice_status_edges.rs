// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust honesty and slice-status edge tests for
//! [`SemanticDetailRecord`].

#![forbid(unsafe_code)]

use anneal_itree_diff::{
    CaseReport, DifferentialReport,
    dedup::{BugRegistry, SemanticsDetailKnownBug},
    lean_trace_runner::{LeanTraceMode, MetamorphicDualityReceipt},
    outcome::{
        AuthorityRunResult, CallerFrameLaw, MetamorphicStatus, TerminalOutcome, TraceVal,
        TraceVerdict, compute_boundary_mem_digest,
    },
    rustc_runner::RustcDualResult,
    spec::{CaseCategory, ExpectedCaseClass},
    telemetry::{BuildFreshness, SemanticDetailRecord, TelemetryContext},
    trace_observer::ObservableSpine,
};

fn mk_ctx(verified: bool) -> TelemetryContext {
    let sha = "a".repeat(40);
    TelemetryContext {
        repo: "google/zerocopy".to_string(),
        branch: "main".to_string(),
        branch_scope: "main".to_string(),
        exposed_on_main: true,
        commit_sha: sha.clone(),
        commit_unix_ts: 1_700_000_000,
        environment_profile: "unit-test".to_string(),
        source_url: String::new(),
        profile_v2: false,
        build_freshness_override: None,
        build_exit_code_override: None,
        head_provenance_verified: verified,
        discovered_head_sha: Some(sha),
    }
}

fn mk_auth(authority: &str) -> AuthorityRunResult {
    AuthorityRunResult {
        authority: authority.to_string(),
        outcome: TerminalOutcome::Returned {
            ret: TraceVal::u32(7),
            mem_digest: compute_boundary_mem_digest(&[]),
        },
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        entry_mem_digest: None,
        post_only_mem_digest: false,
        elapsed_ms: 1,
        raw_diagnostics: String::new(),
        tool_error: None,
    }
}

fn mk_case(id: &str, category: CaseCategory, verdict: TraceVerdict) -> CaseReport {
    CaseReport {
        case_id: id.to_string(),
        category,
        expected_class: ExpectedCaseClass::Agree,
        verdict,
        expectation_violation: None,
        rustc_dual: RustcDualResult {
            o0: mk_auth("rustc-O0"),
            o2: mk_auth("rustc-O2"),
            parity_ok: true,
            skipped_for_ub: false,
            mismatch_detail: None,
        },
        miri: Some(mk_auth("miri")),
        lean: Some(mk_auth("lean-compositional-itree")),
        lean_strict_probe: None,
        mir_eval: None,
        metamorphic: None,
    }
}

fn build_rec_with_ctx(
    cases: Vec<CaseReport>,
    miri_avail: bool,
    req_miri: bool,
    ctx: &TelemetryContext,
) -> Result<SemanticDetailRecord, String> {
    let reg = BugRegistry::new("google/zerocopy");
    let miri_status = if miri_avail { "available" } else { "unavailable" };
    let rep = DifferentialReport::from_cases(
        miri_status,
        miri_avail,
        req_miri,
        "unavailable",
        LeanTraceMode::CompositionalITree,
        cases,
        Vec::new(),
    );
    SemanticDetailRecord::from_report_and_registry(&rep, &reg, ctx)
}

fn build_rec(
    cases: Vec<CaseReport>,
    miri_avail: bool,
    req_miri: bool,
    verified: bool,
) -> SemanticDetailRecord {
    build_rec_with_ctx(cases, miri_avail, req_miri, &mk_ctx(verified)).expect("build record")
}

fn assert_honesty_err(rec: &SemanticDetailRecord, needle: &str) {
    let err = rec.validate_honesty().unwrap_err();
    assert!(err.contains(needle), "expected {needle:?} in {err:?}");
}

fn mk_metamorphic(status: MetamorphicStatus) -> MetamorphicDualityReceipt {
    let duality_holds = matches!(status, MetamorphicStatus::Passed);
    MetamorphicDualityReceipt {
        called_lean: mk_auth("lean-compositional-itree"),
        inlined_lean: mk_auth("lean-strict-verbatim"),
        inlined_rustc_parity_ok: true,
        inlined_miri_matched: Some(true),
        tool_error: None,
        status,
        duality_holds,
        detail: "metamorphic check".to_string(),
        failed_relations: Vec::new(),
        twin_outcome_summary: String::new(),
    }
}

fn mk_pass_record() -> SemanticDetailRecord {
    let rec = build_rec(
        vec![mk_case("corpus_ok", CaseCategory::ScalarBitwise, TraceVerdict::Agree)],
        true,
        true,
        true,
    );
    assert_eq!(rec.overall_status, "PASS");
    assert_eq!(rec.differential_runs[0].overall_status, "PASS");
    rec
}

fn mk_unverified_record(freshness: &str) -> SemanticDetailRecord {
    let mut rec = mk_pass_record();
    rec.build_freshness = freshness.to_string();
    rec.overall_status = "UNVERIFIED".to_string();
    rec.evidence_blocks[0].build_freshness = freshness.to_string();
    rec.evidence_blocks[0].overall_status = "UNVERIFIED".to_string();
    rec.differential_runs[0].overall_status = "UNVERIFIED".to_string();
    rec
}

fn mk_bug(bug_id: &str, introduced_sha: &str) -> SemanticsDetailKnownBug {
    SemanticsDetailKnownBug {
        bug_id: bug_id.to_string(),
        branch_scope: "main".to_string(),
        exposed_on_main: true,
        mir_dialect: "mir_v1_itree".to_string(),
        source: "unit_test".to_string(),
        status: "open".to_string(),
        severity: "high".to_string(),
        witness_polarity: "unsound_accept".to_string(),
        summary: "test bug".to_string(),
        tracking_issue: "https://example.invalid/1".to_string(),
        repro_case_id: "case_1".to_string(),
        introduced_sha: introduced_sha.to_string(),
        resolved_by_commit: None,
    }
}

#[test]
fn from_report_and_registry_downgrades_non_verified_and_unverified_causes() {
    let corpus_ok = mk_case("corpus_ok", CaseCategory::ScalarBitwise, TraceVerdict::Agree);
    let fuzz_fail = mk_case(
        "fuzz_fail",
        CaseCategory::FuzzGenerated,
        TraceVerdict::UnsoundAccept { detail: "value mismatch".to_string() },
    );

    let rec_mixed = build_rec(vec![corpus_ok.clone(), fuzz_fail.clone()], true, false, true);
    assert_eq!(rec_mixed.overall_status, "FAIL");
    assert_eq!(rec_mixed.differential_runs[0].overall_status, "PASS");
    assert_eq!(rec_mixed.differential_runs[1].overall_status, "FAIL");

    // Stale (exit_code = 0) and missing Miri downgrade corpus slice under FAIL.
    let rec_stale = build_rec(vec![corpus_ok.clone(), fuzz_fail.clone()], true, false, false);
    assert_eq!(rec_stale.build_freshness, BuildFreshness::Stale.as_str());
    assert_eq!(rec_stale.differential_runs[0].overall_status, "UNVERIFIED");
    assert_eq!(rec_stale.differential_runs[1].overall_status, "FAIL");

    let rec_no_miri = build_rec(vec![corpus_ok.clone(), fuzz_fail], false, false, true);
    assert_eq!(rec_no_miri.differential_runs[0].overall_status, "UNVERIFIED");
    assert_eq!(rec_no_miri.differential_runs[1].overall_status, "FAIL");

    // Single UNVERIFIED triggers plus non-zero exit-code override rejection.
    assert_eq!(build_rec(vec![corpus_ok.clone()], true, false, false).overall_status, "UNVERIFIED");
    assert_eq!(build_rec(vec![corpus_ok.clone()], false, false, true).overall_status, "UNVERIFIED");

    let mut ctx_exit = mk_ctx(true);
    ctx_exit.build_exit_code_override = Some(1);
    let exit_err = build_rec_with_ctx(vec![corpus_ok.clone()], true, false, &ctx_exit)
        .expect_err("non-zero exit code override must fail");
    assert!(exit_err.contains("forbids non-zero build_exit_code"), "got: {exit_err}");

    let mut no_miri_case = corpus_ok;
    no_miri_case.miri = None;
    assert_eq!(build_rec(vec![no_miri_case], true, false, true).overall_status, "UNVERIFIED");
}

#[test]
fn from_report_and_registry_fail_triggers_for_single_failure_signals() {
    let cases = [
        mk_case(
            "unsound",
            CaseCategory::ScalarBitwise,
            TraceVerdict::UnsoundAccept { detail: "missed fault".to_string() },
        ),
        mk_case(
            "undeclared_ub",
            CaseCategory::ScalarBitwise,
            TraceVerdict::ConservativeOverApprox {
                ub_refutation_disallowed: true,
                undeclared_ub_fault: true,
                reason: "undeclared UB".to_string(),
            },
        ),
        {
            let mut c = mk_case("exp", CaseCategory::ScalarBitwise, TraceVerdict::Agree);
            c.expectation_violation = Some("expected conservative".to_string());
            c
        },
        {
            let mut c = mk_case("meta_fail", CaseCategory::ScalarBitwise, TraceVerdict::Agree);
            c.metamorphic = Some(mk_metamorphic(MetamorphicStatus::Failed));
            c
        },
    ];
    for c in cases {
        assert_eq!(build_rec(vec![c], true, false, true).overall_status, "FAIL");
    }

    let mut meta_pass = mk_case("meta_pass", CaseCategory::ScalarBitwise, TraceVerdict::Agree);
    meta_pass.metamorphic = Some(mk_metamorphic(MetamorphicStatus::Passed));
    assert_eq!(build_rec(vec![meta_pass], true, true, true).overall_status, "PASS");
}

#[test]
fn validate_honesty_rejects_stale_blocks_and_accounting_inequalities() {
    let base = mk_pass_record();
    base.validate_honesty().expect("valid pass record");

    let mut bad_repo = base.clone();
    bad_repo.repo = " ".to_string();
    assert_honesty_err(&bad_repo, "repo and mir_dialect must be non-empty");

    let mut zero_parent = mk_unverified_record("verified_at_head");
    zero_parent.commit_sha = "0".repeat(40);
    assert_honesty_err(&zero_parent, "commit_sha cannot be all-zero");
    zero_parent.build_freshness = "stale".to_string();
    zero_parent.evidence_blocks[0].build_freshness = "stale".to_string();
    zero_parent.validate_honesty().expect("stale unverified zero parent sha ok");

    let mut stale_pass = base.clone();
    stale_pass.build_freshness = "stale".to_string();
    assert_honesty_err(&stale_pass, "overall_status PASS forbidden when build_freshness");

    let mut empty_fail = base.clone();
    empty_fail.overall_status = "FAIL".to_string();
    empty_fail.evidence_blocks.clear();
    empty_fail.differential_runs.clear();
    empty_fail.validate_honesty().expect("empty fail ok");

    let mut pass_block_unverified = mk_unverified_record("verified_at_head");
    pass_block_unverified.evidence_blocks[0].overall_status = "PASS".to_string();
    assert_honesty_err(&pass_block_unverified, "cannot report PASS when parent");

    // Stale evidence block (exit_code = 0) with block PASS.
    for parent_status in ["FAIL", "PASS"] {
        let mut stale_blk = base.clone();
        stale_blk.overall_status = parent_status.to_string();
        if parent_status == "FAIL" {
            stale_blk.differential_runs.clear();
        }
        stale_blk.evidence_blocks[0].build_freshness = "stale".to_string();
        stale_blk.evidence_blocks[0].build_exit_code = 0;
        stale_blk.evidence_blocks[0].overall_status = "PASS".to_string();
        assert_honesty_err(&stale_blk, "has freshness=");
    }

    // Accounting equality boundaries pass, while strictly greater counts fail.
    let mut unverified_base = mk_unverified_record("verified_at_head");
    unverified_base.differential_runs[0].panic_agreed_count = 1;
    unverified_base.differential_runs[0].kernel_checked_count = 1;
    unverified_base.validate_honesty().expect("equality boundaries ok");

    let mut bad_panic = unverified_base.clone();
    bad_panic.differential_runs[0].panic_agreed_count = 2;
    assert_honesty_err(&bad_panic, "inconsistent result accounting");

    let mut bad_exp = base;
    bad_exp.overall_status = "FAIL".to_string();
    bad_exp.evidence_blocks[0].overall_status = "FAIL".to_string();
    bad_exp.differential_runs[0].overall_status = "FAIL".to_string();
    bad_exp.differential_runs[0].expectation_mismatch_count = 1;
    bad_exp.validate_honesty().expect("expectation_mismatch == compared ok");
    bad_exp.differential_runs[0].expectation_mismatch_count = 2;
    assert_honesty_err(&bad_exp, "inconsistent result accounting");

    let mut bad_kernel = unverified_base;
    bad_kernel.differential_runs[0].kernel_checked_count = 2;
    assert_honesty_err(&bad_kernel, "inconsistent result accounting");
}

#[test]
fn validate_honesty_rejects_hard_slice_failures_and_degraded_pass() {
    let base = mk_pass_record();
    let unverified = mk_unverified_record("stale");
    unverified.validate_honesty().expect("clean unverified slice");

    let mut exp_fail = unverified.clone();
    exp_fail.differential_runs[0].expectation_mismatch_count = 1;
    assert_honesty_err(&exp_fail, "with non-zero failure counters");

    let mut zero_agree = unverified;
    zero_agree.differential_runs[0].agree_count = 0;
    for mutate in [
        (|r: &mut SemanticDetailRecord| r.differential_runs[0].tool_error_count = 1)
            as fn(&mut SemanticDetailRecord),
        |r| r.differential_runs[0].unsound_missed_fault_count = 1,
        |r| r.differential_runs[0].value_mismatch_count = 1,
        |r| r.differential_runs[0].undeclared_ub_fault_count = 1,
    ] {
        let mut rec = zero_agree.clone();
        mutate(&mut rec);
        assert_honesty_err(&rec, "with non-zero failure counters");
    }

    let mut degraded_pass = base.clone();
    degraded_pass.differential_runs[0].agree_count = 0;
    degraded_pass.differential_runs[0].degraded_count = 1;
    assert_honesty_err(&degraded_pass, "overall_status PASS forbidden when differential slice");

    // Slice-level degraded guard under a FAIL parent with another FAIL slice.
    let mut slice_degraded = degraded_pass;
    slice_degraded.overall_status = "FAIL".to_string();
    slice_degraded.evidence_blocks[0].overall_status = "FAIL".to_string();
    let mut fail_slice = base.differential_runs[0].clone();
    fail_slice.suite = "itree_diff_fuzz".to_string();
    fail_slice.overall_status = "FAIL".to_string();
    fail_slice.agree_count = 0;
    fail_slice.value_mismatch_count = 1;
    slice_degraded.differential_runs.push(fail_slice);
    assert_honesty_err(&slice_degraded, "cannot report PASS");

    let mut unverified_slice_pass_parent = base;
    unverified_slice_pass_parent.differential_runs[0].overall_status = "UNVERIFIED".to_string();
    assert_honesty_err(
        &unverified_slice_pass_parent,
        "overall_status PASS forbidden when differential slice",
    );
}

#[test]
fn validate_honesty_enforces_slice_pass_guards_and_known_bug_shas() {
    let base = mk_pass_record();

    let mut strict_pass = base.clone();
    strict_pass.differential_runs[0].legs =
        vec!["miri_tree_borrows".to_string(), "lean_strict_verbatim".to_string()];
    strict_pass.validate_honesty().expect("strict verbatim pass");

    for legs in
        [vec!["lean_compositional_itree".to_string()], vec!["miri_tree_borrows".to_string()]]
    {
        let mut bad_legs = base.clone();
        bad_legs.differential_runs[0].legs = legs;
        assert_honesty_err(&bad_legs, "cannot report PASS");
    }

    for parent_status in ["UNVERIFIED", "FAIL"] {
        let mut bad_parent = base.clone();
        bad_parent.overall_status = parent_status.to_string();
        bad_parent.evidence_blocks[0].overall_status = parent_status.to_string();
        assert_honesty_err(&bad_parent, "cannot report PASS");
    }

    let mut zero_slice_pass = base.clone();
    let mut empty_slice = base.differential_runs[0].clone();
    empty_slice.suite = "itree_diff_fuzz".to_string();
    empty_slice.compared_count = 0;
    empty_slice.agree_count = 0;
    zero_slice_pass.differential_runs.push(empty_slice);
    assert_honesty_err(&zero_slice_pass, "cannot report PASS");

    let zero_sha = "0".repeat(40);
    let mut verified_zero_bug = mk_unverified_record("verified_at_head");
    verified_zero_bug.known_bugs.push(mk_bug("bug-1", &zero_sha));
    assert_honesty_err(&verified_zero_bug, "introduced_sha cannot be all-zero");

    let mut stale_zero_bug = verified_zero_bug;
    stale_zero_bug.build_freshness = "stale".to_string();
    stale_zero_bug.evidence_blocks[0].build_freshness = "stale".to_string();
    stale_zero_bug.validate_honesty().expect("stale unverified zero-sha bug allowed");
}
