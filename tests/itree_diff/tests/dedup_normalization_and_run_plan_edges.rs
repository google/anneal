// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Deduplication normalization, run-plan path guards, strict-probe
//! validation, case-expectation, and metamorphic-duality edge tests.

#![forbid(unsafe_code)]

use std::{ffi::OsString, fs, path::Path};

use anneal_itree_diff::{
    self as id, CaseReport, DifferentialReport, dedup as d,
    lean_trace_runner::LeanTraceMode,
    miri_runner::MiriProbeError,
    outcome::{
        AuthorityRunResult, CallerFrameLaw, ConservativeRefKind, DisclosedGapKind,
        DisclosedGapSpec, ExpectedConservativeSpec, ExpectedUbSpec, IntKind, MetamorphicStatus,
        SpineCompareMode, TerminalOutcome as TO, TraceVal, TraceVerdict as TV, UbFaultClass,
        compute_boundary_mem_digest,
    },
    rustc_runner::RustcDualResult,
    shrink::ShrinkFailureSignature,
    spec::{
        CaseCategory, ExpectedCaseClass as ECC, LeanProgramSpec as LPS, MetamorphicTwin,
        ReturnShape, TraceTestCase,
    },
    trace_observer::{EnvAction, EnvSchedule, ObservableEvent, ObservableSpine},
};
use tempfile::TempDir;

fn mk_auth(authority: &str, outcome: TO) -> AuthorityRunResult {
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

fn mk_ret(v: u32) -> TO {
    TO::Returned { ret: TraceVal::u32(v), mem_digest: compute_boundary_mem_digest(&[]) }
}

fn mk_sig(verdict_kind: &'static str, mismatch_category: &'static str) -> ShrinkFailureSignature {
    ShrinkFailureSignature {
        verdict_kind,
        ref_outcome_kind: "returned",
        lean_outcome_kind: "fault_ub",
        mismatch_category,
        ref_ub_class: None,
        lean_ub_class: None,
        lean_fault_site_kind: String::new(),
        metamorphic_relations: Vec::new(),
        metamorphic_leg_kinds: String::new(),
        spine_relation: None,
    }
}

fn sample_case(spec: LPS) -> TraceTestCase {
    TraceTestCase {
        id: "sample_case".into(),
        category: CaseCategory::MultiCallChain,
        pure_rust_source: "pub fn entry() -> u32 { 7 }".into(),
        traced_rust_source: None,
        entry_fn: "entry".into(),
        rust_arg_exprs: vec![],
        lean_args: vec![],
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: spec,
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 500,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class: ECC::Agree,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: None,
    }
}

fn mk_report(id: &str, cat: CaseCategory, verdict: TV, viol: Option<&str>) -> CaseReport {
    let ret = mk_ret(1);
    CaseReport {
        case_id: id.into(),
        category: cat,
        expected_class: ECC::Agree,
        verdict,
        expectation_violation: viol.map(str::to_string),
        rustc_dual: RustcDualResult {
            o0: mk_auth("rustc-O0", ret.clone()),
            o2: mk_auth("rustc-O2", ret.clone()),
            parity_ok: true,
            skipped_for_ub: false,
            mismatch_detail: None,
        },
        miri: Some(mk_auth("miri", ret.clone())),
        lean: Some(mk_auth("lean", ret)),
        lean_strict_probe: None,
        mir_eval: None,
        metamorphic: None,
    }
}

#[test]
fn dedup_normalization_polarity_severity_summary_and_miri_probe_err() {
    let nl = d::normalize_lean_fault_or_accept_kind;
    let nm = d::normalize_mir_eval_fault_or_accept_kind;
    assert_eq!(nl(None), "none");
    assert_eq!(nm(None), "none");
    for (out, want) in [
        (mk_ret(3), "returned"),
        (TO::Unwound { mem_digest: "d".into() }, "unwound"),
        (TO::Aborted { mem_digest: "d".into() }, "aborted"),
        (TO::Diverged { fuel: 9 }, "diverged"),
    ] {
        assert_eq!(nl(Some(&mk_auth("lean", out))), want);
    }

    let shift = mk_auth("lean", TO::FaultUb { detail: "unchecked shift".into() });
    assert_eq!(nl(Some(&shift)), "fault_ub:unchecked_shift");
    let uncls = mk_auth("mir_eval", TO::FaultUb { detail: "custom".into() });
    assert!(nm(Some(&uncls)).starts_with("fault_ub:unclassified_ub:"));
    let refused = mk_auth("mir_eval", TO::CaptureRefused { reason: "r".into() });
    assert!(nm(Some(&refused)).starts_with("capture_refused:"));

    let kp =
        |cat, want| assert_eq!(d::derive_witness_polarity(&mk_sig("unsound_accept", cat)), want);
    kp("spurious_lean_ub", "spurious_lean_ub");
    kp("missed_ub", "unsound_missed_ub");
    kp("ub_cause_mismatch", "unsound_missed_ub");
    kp("spine_mismatch", "unsound_spine_mismatch");
    kp("caller_frame_law", "unsound_caller_frame");
    kp("metamorphic_duality", "unsound_metamorphic");
    kp("value_mismatch", "unsound_value_mismatch");
    assert_eq!(d::derive_severity(&mk_sig("unsound_accept", "x")), "P0");
    assert_eq!(d::derive_severity(&mk_sig("undeclared_ub_fault", "x")), "P1");
    assert_eq!(d::derive_severity(&mk_sig("conservative_over_approx", "x")), "P2");

    let sigs = vec!["B".into(), "A".into(), "A".into()];
    let fp = d::CanonicalBugFingerprint::new("main", "strict", "v", sigs, "u", "l", "deadbeef");
    assert_eq!(fp.mir_construct_sig, vec!["A", "B"]);
    assert_eq!(
        d::format_bug_summary(&fp, 42, true),
        "[mir=A,B] Miri=u vs Lean=l (skel=deadbeef, evals=42, 1min=true)"
    );
    let lfp = d::CanonicalBugFingerprint::new("m", "s", "v", vec![], "x".repeat(1200), "l", "h");
    let trunc_ascii = d::format_bug_summary(&lfp, 1, false);
    assert_eq!(trunc_ascii.len(), 1024);
    let u_fill = "\u{20ac}".repeat(400);
    let ufp = d::CanonicalBugFingerprint::new("m", "s", "v", vec![], u_fill.clone(), "l", "h");
    let trunc_utf8 = d::format_bug_summary(&ufp, 1, false);
    let full_utf8 = format!("[mir=] Miri={u_fill} vs Lean=l (skel=h, evals=1, 1min=false)");
    assert!(trunc_utf8.len() <= 1024 && trunc_utf8.len() > 1020, "len={}", trunc_utf8.len());
    assert!(full_utf8.starts_with(&trunc_utf8) && trunc_utf8.len() < full_utf8.len());

    let (u, inv) =
        (MiriProbeError::Unavailable("m".into()), MiriProbeError::InvalidConfig("b".into()));
    assert!(!u.is_invalid_config());
    assert!(inv.is_invalid_config());
    assert_eq!(u.reason(), "m");
    assert_eq!(inv.reason(), "b");
    assert_eq!(u.into_reason(), "m");
    assert_eq!(inv.into_reason(), "b");
}

#[test]
fn run_plan_output_paths_and_cache_root_guard_edges() {
    let chk_plan = |rc, cd, flt, fz, sh, wd, needle: &str| {
        let e = id::validate_cli_run_plan_with_corpus_dir(rc, cd, flt, fz, sh, wd).unwrap_err();
        assert!(e.contains(needle), "missing `{needle}` in `{e}`");
    };
    chk_plan(false, false, Some("foo"), Some(1), false, false, "--filter requires corpus");
    chk_plan(true, false, None, Some(0), false, false, "--fuzz count must be >= 1");
    chk_plan(false, false, None, None, false, false, "no test cases selected");
    chk_plan(true, false, None, None, true, false, "--shrink requires a fuzz campaign");
    chk_plan(false, false, None, Some(1), false, true, "--witness-dir requires both --shrink");
    assert!(id::validate_run_plan(false, Some("f"), None).unwrap_err().contains("--filter"));
    assert!(id::validate_cli_run_plan(true, Some("f"), Some(2), true, true).is_ok());
    assert!(id::validate_cli_run_plan_with_corpus_dir(false, true, None, None, true, true).is_ok());

    let td = TempDir::new().unwrap();
    let d = td.path();
    let (oa, sub) = (d.join("out.json"), d.join("dir"));
    let e =
        id::validate_distinct_output_paths(&[("--a", Path::new("")), ("--b", &oa)]).unwrap_err();
    assert!(e.contains("must not be empty"), "{e}");
    let chk_out = |o: &[(&str, &Path)], dirs: &[(&str, &Path)], n: &str| {
        let err = id::validate_distinct_output_paths_with_dirs(o, dirs).unwrap_err();
        assert!(err.contains(n), "missing `{n}` in `{err}`");
    };
    chk_out(&[("--a", &oa), ("--b", &d.join("./out.json"))], &[], "output paths collide or nest");
    chk_out(&[("--o", &sub.join("r.json"))], &[("--w", &sub)], "collides with");
    chk_out(&[], &[("--a", &sub), ("--b", &sub.join("x"))], "managed directory");
    let (r1, r2, cs, ws) = (d.join("r1.json"), d.join("r2.json"), d.join("corp"), d.join("wit"));
    id::validate_distinct_output_paths_with_dirs(
        &[("--o1", &r1), ("--o2", &r2)],
        &[("--c", &cs), ("--w", &ws)],
    )
    .unwrap();

    assert!(id::normalize_configured_path(Path::new("")).as_os_str().is_empty());
    assert_eq!(id::normalize_configured_path(&d.join("clean")), d.join("clean"));
    let repo = d.join("repo");
    fs::create_dir_all(repo.join(".git")).unwrap();
    let empty_e = id::validate_cache_root_outside_checkout(&repo, Path::new("")).unwrap_err();
    assert!(empty_e.contains("cache_root is empty"), "{empty_e}");
    let in_e = id::validate_cache_root_outside_checkout(&repo, &repo.join("sub")).unwrap_err();
    assert!(in_e.contains("must reside outside the checkout"), "{in_e}");
    let ext = d.join("ext_cache");
    id::validate_cache_root_outside_checkout(&repo, &ext).unwrap();

    let res = id::resolve_default_cache_root_with_env(
        &repo,
        |k| (k == "ANNEAL_ITREE_CACHE_DIR").then(|| OsString::from(&ext)),
        d,
    );
    assert_eq!(res.as_path(), ext);
    let tmp_res = id::resolve_default_cache_root_with_env(&repo, |_| None, d);
    assert!(tmp_res.as_path().is_dir() && !tmp_res.as_path().starts_with(&repo));
}

#[test]
fn strict_probe_strip_env_metamorphic_twin_and_report_counts_edges() {
    let mut sched = EnvSchedule::default();
    sched.global.push_back(EnvAction::Abort { reason: "ab".into() });
    sched.push_callee("ext_a", EnvAction::ReturnBytes(vec![1]));
    sched.per_callee.insert("idle_b".into(), Default::default());
    let mut mc = sample_case(LPS::MultiCallWithCapturedCallees {
        crate_name: "c".into(),
        captured_callees: vec!["h".into()],
        caller_lean_body: "body".into(),
        caller_identity: "id".into(),
        external_callees: vec!["already".into()],
    });
    mc.env_schedule = sched;
    let stripped = id::strip_env_schedule_for_strict_probe(&mc);
    assert!(stripped.env_schedule.is_empty());
    let LPS::MultiCallWithCapturedCallees { external_callees, .. } = &stripped.lean_program_spec
    else {
        panic!("expected MultiCallWithCapturedCallees");
    };
    assert_eq!(external_callees, &vec!["already".to_string(), "ext_a".into(), "*".into()]);

    let src = "pub fn tw(){}".into();
    let tw =
        MetamorphicTwin { crate_name: "tw".into(), pure_rust_source: src, entry_fn: "tw".into() };
    let mut base_mc = mc.clone();
    base_mc.spine_mode = SpineCompareMode::ObsErasedCallsOnly;
    base_mc.disclosed_gap =
        Some(DisclosedGapSpec::new(DisclosedGapKind::CallerRawPtrAliasing, "*const"));
    let built = id::build_metamorphic_twin_case(&base_mc, &tw);
    assert_eq!(built.id, "sample_case__inlined_twin");
    assert_eq!(built.entry_fn, "tw");
    assert_eq!(built.spine_mode, SpineCompareMode::OutcomeOnly);
    assert!(built.env_schedule.is_empty());
    assert_eq!(built.expected_class, base_mc.expected_class);
    assert_eq!(built.fuel, base_mc.fuel);
    assert_eq!(built.lean_args, base_mc.lean_args);
    assert!(built.disclosed_gap.is_none() && built.metamorphic_inlined_twin.is_none());
    assert!(matches!(built.lean_program_spec, LPS::CapturedRust { .. }));

    let mut primary = mk_auth("lean", mk_ret(7));
    let ev_c =
        ObservableEvent::CallEnter { callee: "h".into(), arg_bytes: vec![], arg_reprs: vec![] };
    primary.spine.events.push(ev_c);
    let mut probe = mk_auth("lean-strict", mk_ret(7));
    let cap_probe = mk_auth("lean-strict", TO::CaptureRefused { reason: "ref".into() });
    let vc = id::validate_strict_multicall_probe_for_case;
    let vs = id::validate_strict_multicall_probe_for_spec;
    let err = vc(&mc, &primary, &probe, &TV::Agree).unwrap();
    assert!(err.to_string().contains("CaptureRefused"), "{err}");
    assert!(vs(&mc.lean_program_spec, &primary, &cap_probe, &TV::Agree).is_none());
    assert!(id::validate_strict_multicall_probe(&primary, &cap_probe, &TV::Agree).is_none());
    probe.tool_error = Some("crash".into());
    assert!(matches!(
        id::validate_strict_multicall_probe(&primary, &probe, &TV::Agree),
        Some(TV::ToolError { .. })
    ));

    let sym = LPS::SyntheticMirAst { program_lean_expr: "p".into(), external_callees: vec![] };
    let bad_ret = mk_auth("lean-strict", mk_ret(99));
    let intra = vc(&sample_case(sym), &primary, &bad_ret, &TV::Agree).unwrap();
    assert!(intra.to_string().contains("diverged"), "{intra}");

    let r1 = mk_report("a", CaseCategory::ScalarBitwise, TV::Agree, None);
    let cons = TV::ConservativeOverApprox {
        reason: "r".into(),
        ub_refutation_disallowed: false,
        undeclared_ub_fault: true,
    };
    let mut r2 = mk_report("b", CaseCategory::FuzzGenerated, cons, Some("viol"));
    r2.rustc_dual = RustcDualResult::skipped_for_ub("ub");
    let r3 =
        mk_report("c", CaseCategory::ScalarBitwise, TV::UnsoundAccept { detail: "d".into() }, None);
    let lm = LeanTraceMode::CompositionalITree;
    let rep = DifferentialReport::from_cases("ok", true, true, "ok", lm, vec![r1, r2, r3], vec![]);
    assert_eq!(rep.counts.total, 3);
    assert_eq!(rep.counts.agree, 1);
    assert_eq!(rep.counts.undeclared_ub_fault, 1);
    assert_eq!(rep.counts.expectation_mismatches, 1);
    assert_eq!(rep.counts.rustc_o0_o2_parity_checked, 2);
    assert_eq!(rep.by_category.get(&CaseCategory::ScalarBitwise), Some(&2));
    assert!(rep.has_critical_failures());
}

#[test]
fn case_expectation_and_metamorphic_duality_edges() {
    let mut c = sample_case(LPS::CapturedRust { crate_name: "k".into(), select_fn: "e".into() });
    let ret = mk_ret(7);
    let dual = RustcDualResult {
        o0: mk_auth("rustc-O0", ret.clone()),
        o2: mk_auth("rustc-O2", ret.clone()),
        parity_ok: true,
        skipped_for_ub: false,
        mismatch_detail: None,
    };
    let miri = mk_auth("miri", ret.clone());
    let lean = mk_auth("lean", ret.clone());
    let mode = LeanTraceMode::CompositionalITree;
    let chk = |case: &TraceTestCase, v: &TV, l: Option<&AuthorityRunResult>, m| {
        id::check_case_expectation_for_case(case, v, &dual, Some(&miri), l, None, m)
    };

    let crit = chk(&c, &TV::UnsoundAccept { detail: "u".into() }, Some(&lean), mode).unwrap();
    assert!(crit.contains("critical verdict failure"), "{crit}");
    c.expected_ub = Some(ExpectedUbSpec::new(UbFaultClass::Unclassified, "ub", None));
    assert!(chk(&c, &TV::Agree, Some(&lean), mode).unwrap().contains("expected_ub"));
    c.expected_ub = None;
    c.expected_conservative =
        Some(ExpectedConservativeSpec::new(ConservativeRefKind::Returned, "m"));
    assert!(chk(&c, &TV::Agree, Some(&lean), mode).unwrap().contains("expected_conservative"));

    let cons_case = TraceTestCase {
        expected_class: ECC::ConservativeOverApprox,
        expected_conservative: Some(ExpectedConservativeSpec::new(
            ConservativeRefKind::Returned,
            "want_tok",
        )),
        ..sample_case(LPS::CapturedRust { crate_name: "k".into(), select_fn: "e".into() })
    };
    let ref_cap = mk_auth("lean", TO::CaptureRefused { reason: "wrong".into() });
    let cons_v = TV::ConservativeOverApprox {
        reason: "r".into(),
        ub_refutation_disallowed: false,
        undeclared_ub_fault: false,
    };
    let sv = LeanTraceMode::StrictVerbatim;
    let ec = cons_case.expected_conservative.as_ref();
    let sp = &cons_case.lean_program_spec;
    let cm = |l| {
        id::check_case_expectation_with_mir_eval(
            ECC::ConservativeOverApprox,
            None,
            ec,
            CaseCategory::MultiCallChain,
            sp,
            &cons_v,
            &dual,
            Some(&miri),
            l,
            None,
            sv,
        )
    };
    let m_err = cm(Some(&ref_cap)).unwrap();
    assert!(m_err.contains("marker mismatch"), "{m_err}");
    let ok_cap = mk_auth("lean", TO::CaptureRefused { reason: "want_tok".into() });
    assert!(chk(&cons_case, &cons_v, Some(&ok_cap), sv).is_none());

    let ev = |d: &RustcDualResult, tw: &RustcDualResult, il: AuthorityRunResult| {
        id::evaluate_metamorphic_duality(d, Some(&miri), &lean, tw, Some(&miri), il)
    };
    let pass = ev(&dual, &dual, lean.clone());
    assert!(pass.duality_holds);
    assert_eq!(pass.status, MetamorphicStatus::Passed);
    assert_eq!(pass.inlined_miri_matched, Some(true));

    let skip = ev(&dual, &dual, ok_cap);
    assert!(!skip.duality_holds);
    assert!(matches!(skip.status, MetamorphicStatus::SkippedConservative { .. }));

    let fail = ev(&dual, &dual, mk_auth("lean-tw", mk_ret(8)));
    assert!(!fail.duality_holds);
    assert!(fail.failed_relations.contains(&"lean_called_vs_inlined".into()));

    let mut bad_tw_dual = dual.clone();
    bad_tw_dual.o0 = mk_auth("rustc-O0", mk_ret(99));
    let rc_fail = ev(&dual, &bad_tw_dual, lean.clone());
    assert!(rc_fail.failed_relations.contains(&"rustc_called_vs_inlined".into()));

    let mut err_dual = dual.clone();
    err_dual.o0.tool_error = Some("o0err".into());
    assert_eq!(ev(&err_dual, &dual, lean.clone()).failed_relations, vec!["tool_error"]);
}
