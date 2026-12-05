// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Pure-Rust integration tests for `evaluate_rustc_fast_leg`,
//! `evaluate_mir_eval_leg`, witness persistence, shrink re-evaluation,
//! case expectation checks, metamorphic duality, and report accounting.

use std::{
    cell::Cell,
    collections::BTreeSet,
    path::{Path, PathBuf},
    time::Duration,
};

use anneal_itree_diff::{
    CaseReport, DifferentialReport, apply_fuzz_shrink_outcome_with_seen,
    check_case_expectation_for_case, check_case_expectation_with_mir_eval,
    evaluate_metamorphic_duality, evaluate_mir_eval_leg, evaluate_rustc_fast_leg,
    fuzzer::{FuzzArithOp, FuzzProgram, FuzzStep},
    lean_trace_runner::LeanTraceMode,
    mir_eval_adapter::MirEvalAdapter,
    outcome::{
        AuthorityRunResult, CallerFrameLaw, DisclosedGapKind, ExpectedUbSpec, MetamorphicStatus,
        SpineCompareMode, TerminalOutcome, TraceVal, TraceVerdict, UbFaultClass,
        compute_boundary_mem_digest,
    },
    rustc_runner::RustcDualResult,
    shrink::{FastLegStrategy, ShrinkBudget, ShrinkFailureSignature, WitnessArtifact},
    shrink_and_build_witness_two_tier_with_budget,
    spec::{CaseCategory, ExpectedCaseClass, LeanProgramSpec, MetamorphicTwin, TraceTestCase},
};

fn auth(authority: &str, outcome: TerminalOutcome) -> AuthorityRunResult {
    AuthorityRunResult { outcome, ..AuthorityRunResult::skipped_for_ub(authority, "") }
}

fn ret(who: &str, v: u32) -> AuthorityRunResult {
    auth(who, TerminalOutcome::Returned { ret: TraceVal::u32(v), mem_digest: "a".repeat(64) })
}

fn dual(v0: u32, v2: u32) -> RustcDualResult {
    RustcDualResult {
        o0: ret("rustc-O0", v0),
        o2: ret("rustc-O2", v2),
        parity_ok: v0 == v2,
        skipped_for_ub: false,
        mismatch_detail: (v0 != v2).then(|| "mismatch".into()),
    }
}

fn mk_bad_dual(mut d: RustcDualResult, o2: bool) -> RustcDualResult {
    let f = CallerFrameLaw { caller_locals_preserved: false, ..CallerFrameLaw::all_satisfied() };
    if o2 {
        d.o2.caller_frame_law = f
    } else {
        d.o0.caller_frame_law = f
    }
    d
}

fn ap(
    d: &Path,
    r: &mut CaseReport,
    ws: &mut Vec<WitnessArtifact>,
    w: WitnessArtifact,
    s: Option<&mut BTreeSet<String>>,
) {
    apply_fuzz_shrink_outcome_with_seen(r, Some(d), ws, w, None, s);
}

fn mk_case(lean_program_spec: LeanProgramSpec, expected_class: ExpectedCaseClass) -> TraceTestCase {
    TraceTestCase {
        id: "c".into(),
        category: CaseCategory::BranchLoopCfg,
        lean_program_spec,
        metamorphic_inlined_twin: None,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class,
        ..mk_prog(0).to_trace_test_case()
    }
}

fn mk_rep(id: &str, verdict: TraceVerdict) -> CaseReport {
    CaseReport {
        case_id: id.into(),
        category: CaseCategory::FuzzGenerated,
        expected_class: ExpectedCaseClass::Agree,
        verdict,
        expectation_violation: None,
        rustc_dual: RustcDualResult::skipped_for_ub("ub"),
        miri: Some(auth("miri", TerminalOutcome::FaultUb { detail: "use-after-free".into() })),
        lean: Some(ret("lean", 7)),
        lean_strict_probe: None,
        mir_eval: None,
        metamorphic: None,
    }
}

fn mk_prog(n: usize) -> FuzzProgram {
    let steps =
        (0..n).map(|i| FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: i as u32 + 1 }).collect();
    FuzzProgram { seed: 1, index: 0, input_x: 3, input_y: 5, steps, applied_mutators: Vec::new() }
}

#[test]
fn rustc_fast_leg_and_mir_eval_unavailable_edges() {
    let cap = LeanProgramSpec::CapturedRust { crate_name: "c".into(), select_fn: "f".into() };
    let mut case = mk_case(cap, ExpectedCaseClass::Agree);
    let twin = MetamorphicTwin {
        crate_name: "twin".into(),
        pure_rust_source: "pub fn g() -> u32 { 0 }".into(),
        entry_fn: "g".into(),
    };
    case.metamorphic_inlined_twin = Some(twin);

    let fl = |rels: &[&str], f: &dyn Fn(&TraceTestCase) -> RustcDualResult| {
        let sig = ShrinkFailureSignature {
            verdict_kind: "unsound_accept",
            ref_outcome_kind: "returned",
            lean_outcome_kind: "returned",
            mismatch_category: "metamorphic_duality",
            ref_ub_class: None,
            lean_ub_class: None,
            lean_fault_site_kind: "returned".into(),
            metamorphic_relations: rels.iter().map(|s| (*s).to_owned()).collect(),
            metamorphic_leg_kinds: String::new(),
            spine_relation: None,
        };
        evaluate_rustc_fast_leg(&case, &sig, false, |_| unreachable!(), |c| f(c))
    };

    let o2_err = RustcDualResult { o2: AuthorityRunResult::tool_error("o2", "e"), ..dual(1, 2) };
    assert!(fl(&["called_rustc_o0_vs_o2"], &|_| o2_err.clone()).is_none());

    let called = fl(&["called_rustc_o0_vs_o2"], &|c| {
        assert_eq!(c.id, "c");
        dual(1, 2)
    });
    assert!(called.expect("called divergence").twin_miri_and_rustc.is_none());

    let ct = |c: &TraceTestCase, t: RustcDualResult| if c.id == "c" { dual(1, 1) } else { t };
    assert!(fl(&["inlined_rustc_o0_vs_o2"], &|c| ct(c, o2_err.clone())).is_none());
    let has_twin = |rels: &[&str], v: u32| {
        fl(rels, &|c| if c.id == "c" { dual(1, 2) } else { dual(1, v) })
            .is_some_and(|f| f.twin_miri_and_rustc.is_some())
    };
    assert!(has_twin(&["called_rustc_o0_vs_o2", "inlined_rustc_o0_vs_o2"], 3));
    assert!(has_twin(&["called_rustc_o0_vs_o2", "rustc_called_vs_inlined"], 9));
    assert!(fl(&["rustc_called_vs_inlined"], &|_| dual(1, 1)).is_none());

    let adapter = MirEvalAdapter { binary: PathBuf::from("/nonexistent/anneal-mir-eval") };
    let me = evaluate_mir_eval_leg(Some(&adapter), None, &case).expect("mir_eval result");
    let TerminalOutcome::CaptureRefused { reason } = me.outcome else { panic!("expected refusal") };
    assert!(reason.contains("MIR capture artifacts unavailable"));
}

#[test]
fn witness_stem_writer_and_shrink_budget_reeval_edges() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let p1 = mk_prog(1);
    let v_un =
        TraceVerdict::UnsoundAccept { detail: "miri detected UB while lean accepted".into() };
    let base = mk_rep("dup", v_un.clone());
    let sig = ShrinkFailureSignature::from_case_report(&base).expect("sig");
    let bud = |n| ShrinkBudget { max_evals: n, max_duration: Duration::from_secs(10) };

    // Normal convergence runs +1 re-eval; `max_evals = n - 1` skips it.
    let run_shrink = |max_e| {
        let calls = Cell::new(0usize);
        let (w, err) = shrink_and_build_witness_two_tier_with_budget(
            "dup",
            &p1,
            &v_un,
            &sig,
            bud(max_e),
            FastLegStrategy::FullFourWay,
            |_| true,
            |c| {
                calls.set(calls.get() + 1);
                if c == &p1 { base.clone() } else { mk_rep("dup", TraceVerdict::Agree) }
            },
        );
        (calls.get(), w, err)
    };
    let (n, wit, err) = run_shrink(256);
    assert!(n > 1 && err.is_none());
    assert_eq!(
        (wit.shrink.predicate_evaluations, wit.shrink.pass_stats.full_oracle_evaluations),
        (n, n)
    );
    let (c_exact, w_exact, err_exact) = run_shrink(n - 1);
    assert!(err_exact.is_none());
    assert_eq!(
        (
            c_exact,
            w_exact.shrink.predicate_evaluations,
            w_exact.shrink.pass_stats.full_oracle_evaluations,
        ),
        (n - 1, n - 1, n - 1)
    );
    for bad in [".", "", "a\x01b"] {
        let mut r = mk_rep(bad, TraceVerdict::Agree);
        ap(tmp.path(), &mut r, &mut Vec::new(), wit.clone(), None);
        assert!(matches!(
            r.verdict,
            TraceVerdict::ToolError { ref detail, .. }
                if detail.contains("single safe filename component")
        ));
    }

    let (mut seen, mut written) = (BTreeSet::new(), Vec::new());
    for _ in 0..3 {
        ap(tmp.path(), &mut base.clone(), &mut written, wit.clone(), Some(&mut seen));
    }
    assert_eq!(written.len(), 3);
    for name in ["dup.witness.json", "dup_dup2.witness.json", "dup_dup3.witness.json"] {
        assert!(tmp.path().join(name).is_file(), "missing {name}");
    }
    let mut non_1m = wit;
    non_1m.shrink.is_one_minimal = false;
    let (mut skip_rep, mut skip_ws) = (mk_rep("n1m", TraceVerdict::Agree), Vec::new());
    ap(tmp.path(), &mut skip_rep, &mut skip_ws, non_1m, None);
    assert_eq!(skip_rep.verdict, TraceVerdict::Agree);
    assert!(skip_ws.is_empty() && !tmp.path().join("n1m.witness.json").exists());

    // ToolError on cand != initial_prog keeps shrink-witness error.
    let (init2, seen_init) = (mk_prog(2), Cell::new(false));
    let te_r = mk_rep("cte", TraceVerdict::ToolError { authority: "k".into(), detail: "e".into() });
    let (_, err_te) = shrink_and_build_witness_two_tier_with_budget(
        "cte",
        &init2,
        &v_un,
        &sig,
        bud(64),
        FastLegStrategy::FullFourWay,
        |_| true,
        |c| {
            if c != &init2 {
                te_r.clone()
            } else if !seen_init.replace(true) {
                base.clone()
            } else {
                mk_rep("cte", TraceVerdict::Agree)
            }
        },
    );
    let Some(TraceVerdict::ToolError { authority, .. }) = err_te else { panic!("expected err") };
    assert_eq!(authority, "shrink-witness");
}

#[test]
fn case_expectation_and_mir_eval_validation_edges() {
    let cap = LeanProgramSpec::CapturedRust { crate_name: "c".into(), select_fn: "f".into() };
    let skip_r = RustcDualResult::skipped_for_ub("ub");
    let m_ub = auth("miri", TerminalOutcome::FaultUb { detail: "dangling deref".into() });
    let l_ub = auth("lean", TerminalOutcome::FaultUb { detail: "dangling deref".into() });
    let me_ref = auth("mir_eval", TerminalOutcome::CaptureRefused { reason: "unsupported".into() });

    let chk = |u: &ExpectedUbSpec, me: Option<&AuthorityRunResult>| {
        check_case_expectation_with_mir_eval(
            ExpectedCaseClass::UndefinedBehavior,
            Some(u),
            None,
            CaseCategory::NegativeUbAndOverApprox,
            &cap,
            &TraceVerdict::Agree,
            &skip_r,
            Some(&m_ub),
            Some(&l_ub),
            me,
            LeanTraceMode::CompositionalITree,
        )
    };
    let bad_ub = ExpectedUbSpec::new(UbFaultClass::PointerOrMemoryAccess, "   ", None);
    assert!(chk(&bad_ub, None).is_some_and(|s| s.contains("invalid `expected_ub`")));

    let good_ub = ExpectedUbSpec::new(UbFaultClass::PointerOrMemoryAccess, "dangling", None);
    assert!(chk(&good_ub, None).is_none());
    assert!(
        chk(&good_ub, Some(&me_ref))
            .is_some_and(|s| s.contains("expected anneal-mir-eval FaultUb"))
    );

    let mc = LeanProgramSpec::MultiCallWithCapturedCallees {
        crate_name: "c".into(),
        captured_callees: Vec::new(),
        caller_lean_body: "{ argumentCount := 0, locals := [.unit], basicBlocks := [] }".into(),
        caller_identity: "f".into(),
        external_callees: vec!["ext".into()],
    };
    let mut mc_case = mk_case(mc, ExpectedCaseClass::UndefinedBehavior);
    mc_case.expected_ub = Some(good_ub);
    let l_ref = auth("lean", TerminalOutcome::CaptureRefused { reason: "external call".into() });
    let e3 = check_case_expectation_for_case(
        &mc_case,
        &TraceVerdict::Agree,
        &skip_r,
        Some(&m_ub),
        Some(&l_ref),
        None,
        LeanTraceMode::StrictVerbatim,
    );
    assert!(e3.is_some_and(|s| s.contains("unexpected verdict")));
}

#[test]
fn metamorphic_duality_and_report_critical_counts_edges() {
    let (ok_d, r7_l, skip_r) = (dual(7, 7), ret("lean", 7), RustcDualResult::skipped_for_ub("ub"));
    let div_l = auth("lean", TerminalOutcome::Diverged { fuel: 64 });
    let div_r = evaluate_metamorphic_duality(&ok_d, None, &div_l, &ok_d, None, r7_l.clone());
    assert!(
        matches!(div_r.status, MetamorphicStatus::SkippedConservative { .. })
            && div_r.failed_relations.is_empty()
    );

    let ab_l =
        auth("lean", TerminalOutcome::Aborted { mem_digest: compute_boundary_mem_digest(&[]) });
    let r_ab = evaluate_metamorphic_duality(
        &skip_r,
        Some(&ret("miri", 7)),
        &ab_l,
        &ok_d,
        None,
        r7_l.clone(),
    );
    assert!(r_ab.failed_relations.iter().any(|r| r == "called_miri_vs_lean_ub"));

    let m_ub = auth("miri", TerminalOutcome::FaultUb { detail: "dangling pointer".into() });
    let r_ub = evaluate_metamorphic_duality(&skip_r, Some(&m_ub), &r7_l, &ok_d, None, r7_l.clone());
    assert!(r_ub.detail.contains("Miri detected UB"));

    let mut il_bad = r7_l.clone();
    il_bad.caller_frame_law.caller_locals_preserved = false;
    for (tag, cd, td, il) in [
        ("called_rustc", mk_bad_dual(dual(7, 7), false), dual(7, 7), r7_l.clone()),
        ("called_rustc", mk_bad_dual(dual(7, 7), true), dual(7, 7), r7_l.clone()),
        ("inlined_rustc", dual(7, 7), mk_bad_dual(dual(7, 7), true), r7_l.clone()),
        ("inlined_lean", dual(7, 7), dual(7, 7), il_bad),
    ] {
        let rec = evaluate_metamorphic_duality(&cd, None, &r7_l, &td, None, il);
        assert!(rec.failed_relations.contains(&format!("metamorphic_caller_frame_law:{tag}")));
    }

    let rep_of = |req_m, avail_m, v| {
        DifferentialReport::from_cases(
            "ok",
            avail_m,
            req_m,
            "off",
            LeanTraceMode::CompositionalITree,
            vec![mk_rep("c", v)],
            Vec::new(),
        )
    };
    let cov = |u| TraceVerdict::ConservativeOverApprox {
        reason: "r".into(),
        ub_refutation_disallowed: true,
        undeclared_ub_fault: u,
    };
    assert!(!rep_of(false, false, TraceVerdict::Agree).has_critical_failures());
    assert!(!rep_of(true, true, TraceVerdict::Agree).has_critical_failures());
    let dnm = TraceVerdict::DegradedNoMiri { detail: "d".into() };
    assert_eq!(rep_of(false, false, dnm.clone()).counts.degraded_no_miri, 1);
    let rc = rep_of(false, false, cov(false));
    assert_eq!((rc.counts.conservative_over_approx, rc.counts.undeclared_ub_fault), (1, 0));
    let gap = TraceVerdict::DisclosedGapArtifact {
        gap: DisclosedGapKind::UnbridgedSemantics,
        detail: "g".into(),
    };
    assert_eq!(rep_of(false, false, gap).counts.disclosed_gap_artifact, 1);
    assert!(
        [
            (false, false, TraceVerdict::UnsoundAccept { detail: "u".into() }),
            (false, false, cov(true)),
            (false, false, TraceVerdict::ToolError { authority: "a".into(), detail: "e".into() }),
            (true, false, TraceVerdict::Agree),
            (true, true, dnm),
        ]
        .into_iter()
        .all(|(req_m, avail_m, v)| rep_of(req_m, avail_m, v).has_critical_failures())
    );
}
