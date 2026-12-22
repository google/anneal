// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

use anneal_itree_diff::{
    CaseReport,
    fuzzer::{FuzzProgram, FuzzStep},
    outcome::{
        AuthorityRunResult, CallerFrameLaw, IntKind, TerminalOutcome, TraceVal, TraceVerdict,
        classify_ub_fault_detail,
    },
    rustc_runner::RustcDualResult,
    shrink::{
        ProgramShrinkResult, ShrinkFailureSignature, ShrinkPassStats, ShrinkableCase,
        WitnessArtifact, WitnessBundle, canonical_shrinkable_artifact_id,
        canonical_shrinkable_artifact_id_with_authority, canonical_witness_artifact_id,
    },
    spec::{CaseCategory, ExpectedCaseClass},
    trace_observer::{EnvAction, EnvSchedule, ObservableSpine},
};

const META_LEAN: &str = "metamorphic_duality: Lean multi-call vs source-inlined outcome mismatch";

fn helper_prog() -> FuzzProgram {
    FuzzProgram {
        seed: 46,
        index: 2,
        input_x: 1,
        input_y: 2,
        steps: vec![FuzzStep::HelperCall { callee_idx: 0, bias: 1 }],
        applied_mutators: Vec::new(),
    }
}

fn shrink_ok(prog: FuzzProgram) -> ProgramShrinkResult {
    ProgramShrinkResult {
        original: prog.clone(),
        minimized: prog,
        original_steps: 1,
        minimized_steps: 1,
        predicate_evaluations: 1,
        succeeded: true,
        is_one_minimal: true,
        budget_exhausted: false,
        converged_1_minimal: true,
        pass_stats: ShrinkPassStats::default(),
    }
}

fn auth(authority: &str, outcome: TerminalOutcome) -> AuthorityRunResult {
    AuthorityRunResult {
        authority: authority.to_string(),
        outcome,
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 0,
        post_only_mem_digest: false,
        entry_mem_digest: None,
    }
}

fn ret_outcome(bits: u128) -> TerminalOutcome {
    TerminalOutcome::Returned {
        ret: TraceVal::Scalar { kind: IntKind::U32, bits },
        mem_digest: format!("digest_{bits}"),
    }
}

fn make_report(case_id: &str, verdict: TraceVerdict, miri: TerminalOutcome) -> CaseReport {
    let dual = RustcDualResult {
        o0: auth("rustc-O0", ret_outcome(1)),
        o2: auth("rustc-O2", ret_outcome(1)),
        parity_ok: true,
        skipped_for_ub: false,
        mismatch_detail: None,
    };
    CaseReport {
        case_id: case_id.to_string(),
        category: CaseCategory::FuzzGenerated,
        expected_class: ExpectedCaseClass::Agree,
        verdict,
        expectation_violation: None,
        rustc_dual: dual,
        miri: Some(auth("miri", miri)),
        lean: Some(auth("lean", ret_outcome(2))),
        lean_strict_probe: None,
        mir_eval: None,
        metamorphic: None,
    }
}

fn sig_from_detail(detail: &str) -> ShrinkFailureSignature {
    let v = TraceVerdict::UnsoundAccept { detail: detail.to_string() };
    ShrinkFailureSignature::from_verdict_and_legs(&v, None, None).unwrap()
}

fn bundle_with_sig(
    verdict: TraceVerdict,
    sig: ShrinkFailureSignature,
    sched: Option<&EnvSchedule>,
) -> Result<WitnessBundle, String> {
    let mut art = WitnessArtifact::from_shrink_with_schedule(
        "c1",
        verdict.clone(),
        verdict,
        shrink_ok(helper_prog()),
        sched,
    );
    art.signature = Some(sig);
    WitnessBundle::try_from_witness(art, sched)
}

#[test]
fn artifact_ids_with_signature_and_minimized_report_edges() {
    let prog = helper_prog();
    let v_a = TraceVerdict::UnsoundAccept { detail: "value mismatch A".into() };
    let v_b = TraceVerdict::UnsoundAccept { detail: "value mismatch B".into() };
    let id_a = canonical_witness_artifact_id("deadbeef1234", &prog, None, None, &v_a);
    let id_b = canonical_witness_artifact_id("deadbeef1234", &prog, None, None, &v_b);
    for id in [&id_a, &id_b] {
        let suffix = id.strip_prefix("deadbeef1234_").expect("prefix");
        assert_eq!(suffix.len(), 24);
        assert!(suffix.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
    }
    assert_ne!(id_a, id_b);

    let case = ShrinkableCase::from_fuzz_program(&prog, None);
    let sig_term = sig_from_detail("value mismatch");
    let sid_plain = canonical_shrinkable_artifact_id("cafebabe5678", &case, &sig_term);
    let sid_auth = canonical_shrinkable_artifact_id_with_authority(
        "cafebabe5678",
        &case,
        &sig_term,
        Some("ub=uninit"),
    );
    assert_ne!(sid_plain, sid_auth);
    let sid_suf = sid_plain.strip_prefix("cafebabe5678_").expect("prefix");
    assert_eq!(sid_suf.len(), 24);
    assert!(sid_suf.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));

    // ReturnBytes overrides dual harness unless is_metamorphic is true.
    let mut sched = EnvSchedule::default();
    sched.push_callee("fuzz_helper_0", EnvAction::ReturnBytes(vec![1, 0, 0, 0]));
    let base_art = WitnessArtifact::from_shrink_with_schedule(
        "c1",
        v_a.clone(),
        v_a,
        shrink_ok(prog),
        Some(&sched),
    );
    assert!(!base_art.reproducer_rust_source.contains("subject_inlined"));

    let sig_meta = sig_from_detail(META_LEAN);
    let art_meta = base_art.clone().with_signature(sig_meta);
    assert!(art_meta.reproducer_rust_source.contains("subject_inlined"));

    let meta_v = TraceVerdict::UnsoundAccept { detail: META_LEAN.into() };
    let base_meta_art = WitnessArtifact::from_shrink_with_schedule(
        "c1",
        meta_v.clone(),
        meta_v,
        shrink_ok(helper_prog()),
        Some(&sched),
    );
    assert!(base_meta_art.reproducer_rust_source.contains("subject_inlined"));
    let art_downgraded = base_meta_art.clone().with_signature(sig_term);
    assert!(!art_downgraded.reproducer_rust_source.contains("subject_inlined"));

    // with_minimized_report preserves repro_case_id on stored != derived,
    // and switches from metamorphic to non-metamorphic on terminal mismatch.
    let mismatch_rep = make_report(
        "c1",
        TraceVerdict::UnsoundAccept { detail: "value mismatch".into() },
        ret_outcome(9),
    );
    let before_id = art_meta.repro_case_id.clone();
    let kept = art_meta.with_minimized_report(mismatch_rep.clone());
    assert_eq!(kept.repro_case_id, before_id);
    let term_updated = base_meta_art.with_minimized_report(mismatch_rep);
    assert!(!term_updated.reproducer_rust_source.contains("subject_inlined"));

    // Matching stored == derived updates repro_case_id with authority detail.
    let meta_rep =
        make_report("c1", TraceVerdict::UnsoundAccept { detail: META_LEAN.into() }, ret_outcome(9));
    let matching_sig = ShrinkFailureSignature::from_case_report(&meta_rep).expect("sig");
    let art_matching = base_art.with_signature(matching_sig);
    let before_matching_id = art_matching.repro_case_id.clone();
    let updated = art_matching.with_minimized_report(meta_rep);
    assert_ne!(updated.repro_case_id, before_matching_id);
    assert!(updated.reproducer_rust_source.contains("subject_inlined"));
}

#[test]
fn try_from_witness_guards_and_metamorphic_harness_flag() {
    let mut sched = EnvSchedule::default();
    sched.push_callee("fuzz_helper_0", EnvAction::ReturnBytes(vec![1, 0, 0, 0]));
    let meta_v = TraceVerdict::UnsoundAccept { detail: META_LEAN.into() };
    let meta_sig = sig_from_detail(META_LEAN);
    let term_v = TraceVerdict::UnsoundAccept { detail: "terminal value mismatch".into() };
    let term_sig = sig_from_detail("terminal value mismatch");

    let bundle_meta = bundle_with_sig(meta_v, meta_sig.clone(), Some(&sched)).expect("meta");
    assert!(bundle_meta.repro_rust_source.contains("subject_inlined"));
    let bundle_term = bundle_with_sig(term_v.clone(), term_sig, Some(&sched)).expect("term");
    assert!(!bundle_term.repro_rust_source.contains("subject_inlined"));

    // Convergence flags and schedule conflicts must fail closed.
    let flag_mutators: [fn(&mut WitnessArtifact); 4] = [
        |b| b.shrink.succeeded = false,
        |b| b.shrink.is_one_minimal = false,
        |b| b.shrink.converged_1_minimal = false,
        |b| b.shrink.budget_exhausted = true,
    ];
    for mutate in flag_mutators {
        let mut bad = bundle_term.artifact.clone();
        mutate(&mut bad);
        assert!(WitnessBundle::try_from_witness(bad, None).is_err());
    }

    let mut conflict_sched = EnvSchedule::default();
    conflict_sched.push_global(EnvAction::Abort { reason: "x".into() });
    assert!(
        WitnessBundle::try_from_witness(bundle_term.artifact.clone(), Some(&conflict_sched))
            .is_err()
    );

    // Matching report case_id succeeds, mismatched case_id and sig fail.
    let mut ok_rep_art = bundle_term.artifact.clone();
    ok_rep_art.signature = None;
    ok_rep_art.minimized_report = Some(Box::new(make_report("c1", term_v.clone(), ret_outcome(1))));
    assert!(WitnessBundle::try_from_witness(ok_rep_art, None).is_ok());

    let mut wrong_id_art = bundle_term.artifact.clone();
    wrong_id_art.signature = None;
    wrong_id_art.minimized_report =
        Some(Box::new(make_report("other", term_v.clone(), ret_outcome(1))));
    let wrong_id_err = WitnessBundle::try_from_witness(wrong_id_art, None).unwrap_err();
    assert!(wrong_id_err.contains("does not match witness artifact case_id"), "{wrong_id_err}");

    let mut sig_conflict_art = bundle_term.artifact.clone();
    sig_conflict_art.signature = Some(meta_sig);
    sig_conflict_art.minimized_report = Some(Box::new(make_report("c1", term_v, ret_outcome(1))));
    assert!(WitnessBundle::try_from_witness(sig_conflict_art, None).is_err());

    // Non-failing verdict must be rejected.
    let agree_art = WitnessArtifact::from_shrink(
        "c1",
        TraceVerdict::Agree,
        TraceVerdict::Agree,
        shrink_ok(helper_prog()),
    );
    assert!(WitnessBundle::try_from_witness(agree_art, None).is_err());
}

#[test]
fn metamorphic_relations_caller_frame_base_and_ub_clauses() {
    let check_rels = |detail: &str, stored_rels: &[&str]| -> bool {
        let v = TraceVerdict::UnsoundAccept { detail: detail.to_string() };
        let mut sig = sig_from_detail(detail);
        sig.metamorphic_relations = stored_rels.iter().map(|s| (*s).to_string()).collect();
        bundle_with_sig(v, sig, None).is_ok()
    };

    let cf_detail = "metamorphic_duality: CallerFrameLaw failed in metamorphic pair";
    assert!(check_rels(cf_detail, &["metamorphic_caller_frame_law:called_rustc"]));
    assert!(check_rels(cf_detail, &["metamorphic_caller_frame_law:inlined_lean"]));
    assert!(!check_rels(cf_detail, &["metamorphic_caller_frame_law:bogus"]));
    assert!(!check_rels(cf_detail, &["lean_called_vs_inlined"]));

    let lean_detail = "metamorphic_duality: Lean multi-call vs source-inlined outcome mismatch";
    assert!(check_rels(lean_detail, &["lean_called_vs_inlined"]));
    assert!(!check_rels(lean_detail, &[]));
    assert!(!check_rels(lean_detail, &["bogus_relation"]));
    assert!(!check_rels(lean_detail, &["metamorphic_unspecified"]));
    assert!(!check_rels(lean_detail, &["lean_called_vs_inlined", "metamorphic_unspecified"]));
    assert!(!check_rels(lean_detail, &["lean_called_vs_inlined", "called_rustc_vs_lean"]));
    assert!(!check_rels(
        lean_detail,
        &["lean_called_vs_inlined", "metamorphic_caller_frame_law:called_rustc"],
    ));

    let miri_ub_rel = "metamorphic_duality: original multi-call Miri detected UB";
    assert!(check_rels(miri_ub_rel, &["called_miri_vs_lean_ub"]));
    assert!(!check_rels(miri_ub_rel, &["inlined_miri_vs_lean_ub"]));

    let dual_detail = [
        "metamorphic_duality: Lean multi-call vs source-inlined outcome mismatch",
        "rustc multi-call vs source-inlined mismatch",
    ]
    .join("; ");
    assert!(check_rels(&dual_detail, &["lean_called_vs_inlined", "rustc_called_vs_inlined"]));
    assert!(!check_rels(&dual_detail, &["lean_called_vs_inlined"]));

    // Non-UB unspecified allows only metamorphic_unspecified.
    let unspec = "metamorphic_duality: unspecified twin mismatch";
    assert!(check_rels(unspec, &["metamorphic_unspecified"]));
    assert!(!check_rels(unspec, &["called_miri_vs_lean_ub"]));
    assert!(!check_rels(unspec, &["inlined_miri_vs_lean_ub"]));

    // Each unqualified UB clause maps unspecified to Miri-vs-Lean UB rels.
    for clause in [
        "metamorphic_duality: UB fault cause mismatch: m vs l",
        "metamorphic_duality: UB entry-input boundary digest mismatch: x vs y",
        "metamorphic_duality: UB fault missing authenticated entry-input digest",
    ] {
        assert!(check_rels(clause, &["called_miri_vs_lean_ub"]));
        assert!(check_rels(clause, &["inlined_miri_vs_lean_ub"]));
    }
}

#[test]
fn stored_signature_field_spine_and_spurious_ub_matching() {
    let base_v = TraceVerdict::UnsoundAccept { detail: "terminal mismatch".into() };
    let base_sig = sig_from_detail("terminal mismatch");

    let mut s_verdict = base_sig.clone();
    s_verdict.verdict_kind = "undeclared_ub_fault";
    assert!(bundle_with_sig(base_v.clone(), s_verdict, None).is_err());

    let mut s_ref = base_sig.clone();
    s_ref.ref_outcome_kind = "returned";
    assert!(bundle_with_sig(base_v.clone(), s_ref, None).is_err());

    let mut s_lean = base_sig.clone();
    s_lean.lean_outcome_kind = "returned";
    assert!(bundle_with_sig(base_v.clone(), s_lean, None).is_err());

    let mut s_ref_ub = base_sig.clone();
    s_ref_ub.ref_ub_class = Some(classify_ub_fault_detail("entering unreachable code"));
    assert!(bundle_with_sig(base_v.clone(), s_ref_ub, None).is_err());

    let mut s_lean_ub = base_sig.clone();
    s_lean_ub.lean_ub_class = Some(classify_ub_fault_detail("entering unreachable code"));
    assert!(bundle_with_sig(base_v.clone(), s_lean_ub, None).is_err());

    let mut s_site = base_sig.clone();
    s_site.lean_fault_site_kind = "returned".into();
    assert!(bundle_with_sig(base_v.clone(), s_site, None).is_err());

    let mut s_leg_kinds = base_sig.clone();
    s_leg_kinds.metamorphic_leg_kinds = "returned_vs_diverged".into();
    assert!(bundle_with_sig(base_v.clone(), s_leg_kinds, None).is_err());

    // Spine relation aliasing (O0 vs O2 -> spine_mismatch) and mismatches.
    let o0o2_v = TraceVerdict::UnsoundAccept { detail: "rustc O0 vs O2 mismatch".into() };
    let mut s_alias_ok = sig_from_detail("rustc O0 vs O2 mismatch");
    s_alias_ok.mismatch_category = "spine_mismatch";
    s_alias_ok.spine_relation = Some("rustc_o0_vs_o2".into());
    assert!(bundle_with_sig(o0o2_v.clone(), s_alias_ok.clone(), None).is_ok());

    let mut s_alias_bad = s_alias_ok.clone();
    s_alias_bad.spine_relation = Some("miri_vs_rustc_o0".into());
    assert!(bundle_with_sig(o0o2_v, s_alias_bad, None).is_err());
    assert!(bundle_with_sig(base_v.clone(), s_alias_ok, None).is_err());

    let mut s_extra_spine = base_sig;
    s_extra_spine.spine_relation = Some("unexpected".into());
    assert!(bundle_with_sig(base_v, s_extra_spine, None).is_err());

    let spine_v = TraceVerdict::UnsoundAccept { detail: "spine mismatch: m=[1] vs r=[2]".into() };
    let spine_ok = sig_from_detail("spine mismatch: m=[1] vs r=[2]");
    assert!(bundle_with_sig(spine_v.clone(), spine_ok.clone(), None).is_ok());
    let mut spine_wrong = spine_ok;
    spine_wrong.spine_relation = Some("other_vs_rel".into());
    assert!(bundle_with_sig(spine_v, spine_wrong, None).is_err());

    // spurious_lean_ub accepts valid lean_outcome_kind ("none"), while
    // undeclared_ub_fault: false is rejected as non-failing.
    let ub_v = TraceVerdict::ConservativeOverApprox {
        reason: "spurious".into(),
        ub_refutation_disallowed: true,
        undeclared_ub_fault: true,
    };
    let ub_ok = ShrinkFailureSignature::from_verdict_and_legs(&ub_v, None, None).unwrap();
    assert!(bundle_with_sig(ub_v, ub_ok, None).is_ok());

    let non_failing = TraceVerdict::ConservativeOverApprox {
        reason: "declared".into(),
        ub_refutation_disallowed: true,
        undeclared_ub_fault: false,
    };
    let non_failing_art = WitnessArtifact::from_shrink(
        "c1",
        non_failing,
        TraceVerdict::Agree,
        shrink_ok(helper_prog()),
    );
    assert!(WitnessBundle::try_from_witness(non_failing_art, None).is_err());
}
