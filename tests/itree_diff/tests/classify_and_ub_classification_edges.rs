// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{fs, path::Path, process::Command};

use anneal_itree_diff::{
    outcome::{
        AuthorityRunResult, CallerFrameLaw, ConservativeRefKind, DisclosedGapKind,
        DisclosedGapSpec, ExpectedConservativeSpec, ExpectedUbSpec, SpineCompareMode,
        TerminalOutcome, TraceVal, TraceVerdict, UbFaultClass, classify_four_way,
        classify_four_way_with_ub_guard, classify_ub_fault_detail, compare_spines,
        compare_ub_fault_results, is_rust_scheduled_return_decode_fault, normalize_unwind_reason,
        ub_fault_causes_compatible,
    },
    telemetry::{
        BuildFreshness, TelemetryContext, normalize_repo_slug, try_normalize_repo_slug,
        verify_head_build_provenance_with,
    },
    trace_observer::{ObservableEvent, ObservableSpine},
};

fn ok_res(auth: &str, v: u32, events: Vec<ObservableEvent>) -> AuthorityRunResult {
    AuthorityRunResult {
        authority: auth.to_owned(),
        outcome: TerminalOutcome::Returned { ret: TraceVal::u32(v), mem_digest: "d0".to_owned() },
        spine: ObservableSpine { events },
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 0,
        post_only_mem_digest: false,
        entry_mem_digest: Some("e0".to_owned()),
    }
}

fn ub_res(
    auth: &str,
    detail: &str,
    entry_dig: Option<&str>,
    post_only: bool,
) -> AuthorityRunResult {
    AuthorityRunResult {
        authority: auth.to_owned(),
        outcome: TerminalOutcome::FaultUb { detail: detail.to_owned() },
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 0,
        post_only_mem_digest: post_only,
        entry_mem_digest: entry_dig.map(str::to_owned),
    }
}

#[test]
fn ub_classification_and_authority_gap_spec_edges() {
    assert!(is_rust_scheduled_return_decode_fault(
        "callee `foo` scheduled ReturnBytes invalid: len"
    ));
    assert!(!is_rust_scheduled_return_decode_fault("callee `` scheduled ReturnBytes invalid: len"));
    assert!(!is_rust_scheduled_return_decode_fault(
        "callee `foo` scheduled ReturnBytes invalid:   "
    ));
    assert!(!is_rust_scheduled_return_decode_fault("other scheduled ReturnBytes message"));

    for (msg, cls) in [
        ("invalid scheduled ReturnBytes for bar", UbFaultClass::ScheduledReturnDecode),
        ("entered unreachable_unchecked", UbFaultClass::UnreachableOrNoUnwind),
        ("Overflowing Shift amount", UbFaultClass::UncheckedShiftOverflow),
        ("unchecked_add overflow", UbFaultClass::UncheckedArithOrDivOverflow),
        ("dangling pointer dereference", UbFaultClass::PointerOrMemoryAccess),
        ("Constructing Invalid Value: bool", UbFaultClass::InvalidValueOrUninit),
        ("custom synthetic fault", UbFaultClass::Unclassified),
    ] {
        assert_eq!(classify_ub_fault_detail(msg), cls, "{msg}");
    }

    assert!(ub_fault_causes_compatible(
        "callee `f` scheduled ReturnBytes invalid: size",
        "invalid scheduled ReturnBytes for f"
    ));
    assert!(!ub_fault_causes_compatible(
        "callee `f` scheduled ReturnBytes invalid: size",
        "invalid scheduled ReturnBytes for g"
    ));
    assert!(ub_fault_causes_compatible(
        "scheduled returnbytes error",
        "invalid scheduled ReturnBytes for f"
    ));
    assert!(ub_fault_causes_compatible("  tok  ", "tok"));
    assert!(!ub_fault_causes_compatible("   ", "   "));
    assert!(!ub_fault_causes_compatible("tok", "dangling pointer"));

    let ub_spec =
        ExpectedUbSpec::new(UbFaultClass::PointerOrMemoryAccess, "dangling", Some(".mem"))
            .with_lean_refusal_marker("raw ptr")
            .with_mir_eval_marker("mem");
    assert_eq!(ub_spec.lean_refusal_marker.as_deref(), Some("raw ptr"));
    assert_eq!(ub_spec.mir_eval_marker.as_deref(), Some("mem"));

    let te = AuthorityRunResult::tool_error("lean", "boom");
    assert_eq!(te.tool_error.as_deref(), Some("boom"));
    assert!(matches!(te.outcome, TerminalOutcome::CaptureRefused { .. }));
    let sk = AuthorityRunResult::skipped_for_ub("rustc-O0", "ub skipped");
    assert!(sk.tool_error.is_none());
    assert!(matches!(sk.outcome, TerminalOutcome::CaptureRefused { .. }));

    let ret_out = TerminalOutcome::Returned { ret: TraceVal::Unit, mem_digest: "d".into() };
    let unw_out = TerminalOutcome::Unwound { mem_digest: "d".into() };
    let abt_out = TerminalOutcome::Aborted { mem_digest: "d".into() };
    let exp_cons = ExpectedConservativeSpec::new(ConservativeRefKind::Unwound, "unmodeled");
    assert_eq!(exp_cons.lean_marker, "unmodeled");
    assert!(ConservativeRefKind::Returned.matches_outcome(Some(&ret_out)));
    assert!(ConservativeRefKind::Unwound.matches_outcome(Some(&unw_out)));
    assert!(ConservativeRefKind::Aborted.matches_outcome(Some(&abt_out)));
    assert!(!ConservativeRefKind::Returned.matches_outcome(None));
    assert!(!ConservativeRefKind::Returned.matches_outcome(Some(&unw_out)));

    let ptr_refusal =
        TerminalOutcome::CaptureRefused { reason: "raw ptr alias unsupported".into() };
    let ub_bad = TerminalOutcome::FaultUb { detail: "custom overflow in add".into() };
    for (kind, marker, out, ok) in [
        (DisclosedGapKind::UnbridgedSemantics, "  ", &te.outcome, false),
        (DisclosedGapKind::UnbridgedSemantics, "ret", &ret_out, false),
        (DisclosedGapKind::UnbridgedSemantics, "custom", &ub_bad, false),
        (DisclosedGapKind::CallerRawPtrAliasing, "unsupported", &ptr_refusal, false),
        (DisclosedGapKind::CallerRawPtrAliasing, "raw ptr", &ptr_refusal, true),
        (DisclosedGapKind::SelectedUnitScope, "alias", &ptr_refusal, true),
    ] {
        assert_eq!(DisclosedGapSpec::new(kind, marker).matches_lean_outcome(out), ok, "{marker}");
    }
}

#[test]
fn four_way_classification_ub_comparison_and_spine_edges() {
    let o0_ok = ok_res("rustc-O0", 7, vec![]);
    let o2_ok = ok_res("rustc-O2", 7, vec![]);
    let miri_ub = ub_res("miri", "dangling pointer", Some("e0"), false);
    let lean_ub = ub_res("lean", "pointer dereference", Some("e0"), false);

    assert!(compare_ub_fault_results(&o0_ok, &lean_ub).unwrap_err().contains("expected FaultUb"));
    assert!(
        compare_ub_fault_results(
            &miri_ub,
            &ub_res("lean", "pointer dereference", Some("e1"), false)
        )
        .unwrap_err()
        .contains("boundary digest mismatch")
    );
    assert!(
        compare_ub_fault_results(&miri_ub, &ub_res("lean", "pointer dereference", None, false))
            .unwrap_err()
            .contains("missing authenticated entry-input digest")
    );
    compare_ub_fault_results(&miri_ub, &ub_res("lean", "pointer dereference", None, true)).unwrap();
    assert!(
        compare_ub_fault_results(&miri_ub, &ub_res("lean", "division by zero", Some("e0"), false))
            .unwrap_err()
            .contains("cause mismatch")
    );

    // Miri UB ignores host rustc ToolError; active ToolError wins.
    let o0_te = AuthorityRunResult::tool_error("rustc-O0", "ice");
    let miri_ok = ok_res("miri", 7, vec![]);
    let lean_ok = ok_res("lean", 7, vec![]);
    let mode = SpineCompareMode::OutcomeOnly;
    let v = classify_four_way(&o0_te, &o2_ok, Some(&miri_ub), Some(&lean_ub), None, mode, None);
    assert_eq!(v, TraceVerdict::Agree);
    let v = classify_four_way(&o0_te, &o2_ok, Some(&miri_ok), Some(&lean_ok), None, mode, None);
    assert!(matches!(v, TraceVerdict::ToolError { ref authority, .. } if authority == "rustc-O0"));

    // CallerFrameLaw violation on accepting run produces UnsoundAccept.
    let mut bad_frame = ok_res("lean", 7, vec![]);
    bad_frame.caller_frame_law = CallerFrameLaw {
        caller_locals_preserved: false,
        untouched_alloc_bytes_preserved: true,
        padding_mask_respected: true,
        violations: vec!["local mutated".into()],
    };
    let v = classify_four_way(&o0_ok, &o2_ok, Some(&miri_ok), Some(&bad_frame), None, mode, None);
    assert!(
        matches!(v, TraceVerdict::UnsoundAccept { ref detail } if detail.contains("CallerFrameLaw"))
    );

    // O0 vs O2 mismatch fails; Miri without Lean returns DegradedNoLean.
    let o2_8 = ok_res("rustc-O2", 8, vec![]);
    let v = classify_four_way(&o0_ok, &o2_8, Some(&miri_ok), None, None, mode, None);
    assert!(matches!(v, TraceVerdict::UnsoundAccept { ref detail } if detail.contains("O0 vs O2")));
    let v = classify_four_way(&o0_ok, &o2_ok, Some(&miri_ub), None, None, mode, None);
    assert!(
        matches!(v, TraceVerdict::DegradedNoLean { ref detail } if detail.contains("Undefined"))
    );

    // Critical mir_eval failure beats non-critical Lean ConservativeOverApprox.
    let lean_refusal = AuthorityRunResult::skipped_for_ub("lean", "unbridged");
    let me_bad_ub = ok_res("anneal-mir-eval", 7, vec![]);
    let v = classify_four_way(
        &o0_ok,
        &o2_ok,
        Some(&miri_ub),
        Some(&lean_refusal),
        Some(&me_bad_ub),
        mode,
        None,
    );
    assert!(matches!(v, TraceVerdict::UnsoundAccept { ref detail } if detail.contains("accepted")));

    // Miri-absent UB guard never agrees and catches lean/mir_eval UB drift.
    let sk_o0 = AuthorityRunResult::skipped_for_ub("rustc-O0", "ub");
    let sk_o2 = AuthorityRunResult::skipped_for_ub("rustc-O2", "ub");
    let me_unreach = ub_res("mir-eval", "unreachable", Some("e0"), false);
    let g4 = |o0, o2, skip, lean, me, gap| {
        classify_four_way_with_ub_guard(o0, o2, skip, None, lean, me, mode, gap)
    };
    let v = g4(&sk_o0, &sk_o2, true, Some(&lean_ub), Some(&me_unreach), None);
    assert!(
        matches!(v, TraceVerdict::UnsoundAccept { ref detail } if detail.contains("cause mismatch"))
    );
    let gap = DisclosedGapSpec::new(DisclosedGapKind::UnbridgedSemantics, "unbridged");
    let v = g4(&sk_o0, &sk_o2, true, Some(&lean_refusal), None, Some(&gap));
    assert!(matches!(
        v,
        TraceVerdict::DisclosedGapArtifact { gap: DisclosedGapKind::UnbridgedSemantics, .. }
    ));
    assert!(matches!(
        g4(&o0_ok, &o2_ok, false, Some(&lean_ok), None, None),
        TraceVerdict::DegradedNoMiri { .. }
    ));

    // compare_spines and normalize_unwind_reason edge modes.
    let sp_a = ObservableSpine {
        events: vec![
            ObservableEvent::BranchTag { block: 0, discr: "1".into(), target: 1 },
            ObservableEvent::CallUnwind {
                callee: "f".into(),
                reason: "index out of bounds: the len is 2 but the index is 5".into(),
            },
        ],
    };
    let sp_b = ObservableSpine {
        events: vec![
            ObservableEvent::BranchTag { block: 0, discr: "2".into(), target: 3 },
            ObservableEvent::CallUnwind {
                callee: "f".into(),
                reason: "assert:bounds_check".into(),
            },
        ],
    };
    compare_spines("a", &sp_a, "b", &sp_b, SpineCompareMode::OutcomeOnly).unwrap();
    compare_spines("a", &sp_a, "b", &sp_b, SpineCompareMode::ObsErasedCallsOnly).unwrap();
    let e_obs = compare_spines(
        "a",
        &sp_a,
        "c",
        &ObservableSpine::default(),
        SpineCompareMode::ObsErasedCallsOnly,
    )
    .unwrap_err();
    assert!(e_obs.contains("obs-erased observable spine mismatch"), "{e_obs}");
    let e_call =
        compare_spines("a", &sp_a, "b", &sp_b, SpineCompareMode::FullBranchesAndCalls).unwrap_err();
    assert!(e_call.contains("full call spine mismatch"), "{e_call}");
    let sp_c = ObservableSpine {
        events: vec![ObservableEvent::BranchTag { block: 0, discr: "1".into(), target: 1 }],
    };
    let sp_d = ObservableSpine {
        events: vec![ObservableEvent::BranchTag { block: 0, discr: "1".into(), target: 2 }],
    };
    let e_br =
        compare_spines("c", &sp_c, "d", &sp_d, SpineCompareMode::FullBranchesAndCalls).unwrap_err();
    assert!(e_br.contains("branch tag"), "{e_br}");
    assert_eq!(normalize_unwind_reason(" abort:oom "), "abort:oom");
    assert_eq!(normalize_unwind_reason("attempt to divide by zero"), "panic:div_by_zero");
    assert_eq!(
        normalize_unwind_reason("attempt to calculate the remainder with a divisor of zero"),
        "panic:rem_by_zero"
    );
    assert_eq!(normalize_unwind_reason("attempt to add with overflow"), "panic:overflow");
    assert_eq!(normalize_unwind_reason(" custom "), "unwind:custom");
}

#[test]
fn telemetry_repo_slug_freshness_and_provenance_edges() {
    for bad in [
        " ",
        "file://localhost/org/repo",
        "FILE:/tmp/repo",
        "/abs/repo",
        "./rel/repo",
        "../up/repo",
        "win\\repo",
        "C:repo",
        "nohost:org/repo",
        "https://host/only",
        "https://host/../r",
        "https://host/o/bad$n",
        "https://x/o/r@github.com",
    ] {
        assert!(try_normalize_repo_slug(bad).is_err(), "{bad} should fail");
        assert_eq!(normalize_repo_slug(bad), "google/zerocopy", "{bad}");
    }
    assert!(
        try_normalize_repo_slug("https://x/o/r@github.com")
            .unwrap_err()
            .contains("missing owner/repo path")
    );
    for (raw, exp) in [
        ("https://user:pw@github.com/org/repo.git?x=1#y", "org/repo"),
        ("git@github.com:org/repo.bundle/", "org/repo"),
        ("github.com/mirror/org/repo/", "org/repo"),
        ("org/repo_1.2", "org/repo_1.2"),
    ] {
        assert_eq!(try_normalize_repo_slug(raw).unwrap(), exp);
        assert_eq!(normalize_repo_slug(raw), exp);
    }

    for (bf, tag) in [
        (BuildFreshness::VerifiedAtHead, "verified_at_head"),
        (BuildFreshness::FailedOrOom, "failed_or_oom"),
        (BuildFreshness::TimedOut, "timed_out"),
        (BuildFreshness::Stale, "stale"),
        (BuildFreshness::NotRun, "not_run"),
    ] {
        assert_eq!(bf.as_str(), tag);
        assert_eq!(BuildFreshness::parse(tag), Some(bf));
    }
    assert_eq!(BuildFreshness::parse("other"), None);

    // Non-git root falls back safely and self-provenance always fails closed.
    let tmp = tempfile::tempdir().unwrap();
    let non_git = tmp.path().join("plain");
    fs::create_dir_all(&non_git).unwrap();
    let fb = TelemetryContext::discover(&non_git);
    assert_eq!((fb.repo.as_str(), fb.branch.as_str()), ("google/zerocopy", "unknown"));
    assert_eq!(fb.commit_sha, "0".repeat(40));
    assert!(!fb.head_provenance_verified && !fb.is_verified_for_commit());

    // Clean Git repo on `main` resolves sanitized slug and commit SHA.
    let repo = tmp.path().join("git_repo");
    fs::create_dir_all(&repo).unwrap();
    let run_git = |args: &[&str]| {
        let mut cmd = Command::new("git");
        for v in [
            "GIT_DIR",
            "GIT_WORK_TREE",
            "GIT_INDEX_FILE",
            "GIT_COMMON_DIR",
            "GIT_OBJECT_DIRECTORY",
            "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        ] {
            cmd.env_remove(v);
        }
        let out = cmd
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .env("GIT_CONFIG_SYSTEM", "/dev/null")
            .env("GIT_TERMINAL_PROMPT", "0")
            .args(["-c", "commit.gpgsign=false", "-c", "core.hooksPath=/dev/null"])
            .arg("-C")
            .arg(&repo)
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "git {args:?}");
    };
    run_git(&["init", "-b", "main"]);
    run_git(&["config", "user.name", "Tester"]);
    run_git(&["config", "user.email", "tester@example.com"]);
    run_git(&["remote", "add", "origin", "https://tok@github.com/acme/demo.git"]);
    fs::write(repo.join("f.txt"), b"hi\n").unwrap();
    run_git(&["add", "f.txt"]);
    run_git(&["commit", "-m", "init"]);

    let mut ctx = TelemetryContext::discover(&repo);
    assert_eq!(
        (ctx.repo.as_str(), ctx.branch.as_str(), ctx.branch_scope.as_str()),
        ("acme/demo", "main", "main")
    );
    assert!(ctx.exposed_on_main && !ctx.head_provenance_verified && !ctx.is_verified_for_commit());
    let sha = ctx.discovered_head_sha.clone().unwrap();
    let p1 = verify_head_build_provenance_with(
        &repo,
        Some(&sha),
        Path::new("."),
        None,
        Some(&sha),
        Some("clean"),
    );
    let zero_sha = "0".repeat(40);
    let p2 =
        verify_head_build_provenance_with(&repo, Some(&zero_sha), Path::new("."), None, None, None);
    assert!(!p1 && !p2);

    ctx.head_provenance_verified = true;
    assert!(ctx.is_verified_for_commit());
    ctx.commit_sha = sha.to_ascii_uppercase();
    assert!(ctx.is_verified_for_commit());
    ctx.commit_sha = "1".repeat(40);
    assert!(!ctx.is_verified_for_commit());
}
