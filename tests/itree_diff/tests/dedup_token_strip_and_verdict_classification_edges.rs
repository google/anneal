// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `anneal_itree_diff::dedup`: volatile token stripping,
//! non-Miri fault/refusal normalization, metamorphic twin summary formatting,
//! and verdict classification.

use anneal_itree_diff::{
    CaseReport,
    dedup::{
        CanonicalBugFingerprint, derive_verdict_class, normalize_lean_fault_or_accept_kind,
        normalize_mir_eval_fault_or_accept_kind,
    },
    evaluate_metamorphic_duality,
    fuzzer::FuzzProgram,
    lean_trace_runner::MetamorphicDualityReceipt,
    outcome::{
        AuthorityRunResult, CallerFrameLaw, IntKind, MetamorphicStatus, TerminalOutcome, TraceVal,
        TraceVerdict,
    },
    rustc_runner::RustcDualResult,
    shrink::{
        ProgramShrinkResult, ShrinkFailureSignature, ShrinkInput, ShrinkPassStats, ShrinkableCase,
        WitnessArtifact,
    },
    spec::{CaseCategory, ExpectedCaseClass},
    trace_observer::{EnvSchedule, ObservableEvent, ObservableSpine},
};

fn auth_outcome(authority: &str, outcome: TerminalOutcome) -> AuthorityRunResult {
    AuthorityRunResult {
        authority: authority.to_owned(),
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

fn ret_u32(authority: &str, val: u32, digest_byte: char) -> AuthorityRunResult {
    let mem_digest = std::iter::repeat_n(digest_byte, 64).collect();
    auth_outcome(authority, TerminalOutcome::Returned { ret: TraceVal::u32(val), mem_digest })
}

fn dual_ok(val: u32, digest_byte: char) -> RustcDualResult {
    RustcDualResult {
        o0: ret_u32("rustc-O0", val, digest_byte),
        o2: ret_u32("rustc-O2", val, digest_byte),
        parity_ok: true,
        skipped_for_ub: false,
        mismatch_detail: None,
    }
}

fn minimal_fuzz_program() -> FuzzProgram {
    FuzzProgram {
        seed: 1,
        index: 0,
        input_x: 2,
        input_y: 3,
        steps: Vec::new(),
        applied_mutators: Vec::new(),
    }
}

fn minimal_shrinkable_case() -> ShrinkableCase {
    ShrinkableCase {
        name: "edge_case".to_owned(),
        scalar_width: IntKind::U32,
        inputs: vec![ShrinkInput { local_id: 1, width: IntKind::U32, value: 0, align_hint: None }],
        struct_fields: Vec::new(),
        slice_len: None,
        slice_align: 1,
        helpers: Vec::new(),
        steps: Vec::new(),
        env_schedule: EnvSchedule::default(),
        return_local: 0,
    }
}

fn base_sig(verdict_kind: &'static str, mismatch_category: &'static str) -> ShrinkFailureSignature {
    ShrinkFailureSignature {
        verdict_kind,
        ref_outcome_kind: "returned",
        lean_outcome_kind: "returned",
        mismatch_category,
        ref_ub_class: None,
        lean_ub_class: None,
        lean_fault_site_kind: "returned".to_owned(),
        metamorphic_relations: Vec::new(),
        metamorphic_leg_kinds: String::new(),
        spine_relation: None,
    }
}

fn frame_law(l: bool, m: bool, p: bool, tag: &str) -> CallerFrameLaw {
    CallerFrameLaw {
        caller_locals_preserved: l,
        untouched_alloc_bytes_preserved: m,
        padding_mask_respected: p,
        violations: vec![tag.to_owned()],
    }
}

fn witness_verdict_class(w: &WitnessArtifact, rep: &CaseReport) -> String {
    CanonicalBugFingerprint::from_1_minimal_witness(w, rep, "main", "mir_v1_itree", None)
        .unwrap()
        .verdict_class
}

fn norm_ub(detail: &str) -> String {
    normalize_lean_fault_or_accept_kind(Some(&auth_outcome(
        "lean",
        TerminalOutcome::FaultUb { detail: detail.to_owned() },
    )))
}

#[test]
fn volatile_token_stripping_and_refusal_tag_edges() {
    assert_eq!(normalize_lean_fault_or_accept_kind(None), "none");
    assert_eq!(normalize_mir_eval_fault_or_accept_kind(None), "none");
    assert_eq!(normalize_lean_fault_or_accept_kind(Some(&ret_u32("lean", 1, 'a'))), "returned");
    assert_eq!(normalize_mir_eval_fault_or_accept_kind(Some(&ret_u32("mev", 1, 'a'))), "returned");

    // 1. Angle-bracket numeric tags and delimiter boundary checks.
    assert_eq!(norm_ub("custom <12> ok"), norm_ub("custom <99> ok"));
    assert_eq!(norm_ub("x<12>"), norm_ub("x<34>"));
    assert_eq!(norm_ub("<42>"), norm_ub("<7>"));
    assert_ne!(norm_ub("<123"), norm_ub("<456"));
    assert_ne!(norm_ub("custom <12x> ok"), norm_ub("custom <99x> ok"));
    assert_ne!(norm_ub("x <> ok"), norm_ub("x <9> ok"));
    assert_eq!(norm_ub("x <12> y"), norm_ub("x <tag> y"));

    // 2. Keyword numeric stripping (`tag`/`pid`) and identifier boundaries.
    assert_eq!(norm_ub("tag=12 pid:34"), norm_ub("tag=99 pid:78"));
    // No-panic bounds probes for trailing keywords/delimiters without digits.
    assert_eq!(norm_ub("tag="), norm_ub("tag= "));
    let _ = (norm_ub("tag"), norm_ub("pid"), norm_ub("pid:"));
    assert_eq!(norm_ub("tag=1"), norm_ub("tag=9"));
    assert_ne!(norm_ub("tag=1foo"), norm_ub("tag=9foo"));
    assert_ne!(norm_ub("tag=1_foo"), norm_ub("tag=9_foo"));

    // 3. Recognized vs fallback CaptureRefused normalization.
    let rec_a = auth_outcome(
        "lean",
        TerminalOutcome::CaptureRefused { reason: "unsupported terminator x".to_owned() },
    );
    let rec_b = auth_outcome(
        "lean",
        TerminalOutcome::CaptureRefused { reason: "unsupported terminator y".to_owned() },
    );
    let plain_a =
        auth_outcome("lean", TerminalOutcome::CaptureRefused { reason: "alpha detail".to_owned() });
    let plain_b =
        auth_outcome("lean", TerminalOutcome::CaptureRefused { reason: "beta detail".to_owned() });
    assert_eq!(
        normalize_lean_fault_or_accept_kind(Some(&rec_a)),
        "capture_refused:unsupported_terminator"
    );
    assert_eq!(
        normalize_lean_fault_or_accept_kind(Some(&rec_a)),
        normalize_lean_fault_or_accept_kind(Some(&rec_b))
    );
    assert_ne!(
        normalize_lean_fault_or_accept_kind(Some(&plain_a)),
        normalize_lean_fault_or_accept_kind(Some(&plain_b))
    );
    assert!(
        normalize_mir_eval_fault_or_accept_kind(Some(&plain_a)).starts_with("capture_refused:")
    );
}

#[test]
fn metamorphic_twin_summary_and_frame_token_edges() {
    // 1. Matching vs distinct return values populate relative @eq groups.
    let same = dual_ok(7, 'a');
    let r7_miri = ret_u32("miri", 7, 'a');
    let r7_lean = ret_u32("lean", 7, 'a');
    let eq_all = evaluate_metamorphic_duality(
        &same,
        Some(&r7_miri),
        &r7_lean,
        &same,
        Some(&r7_miri),
        r7_lean.clone(),
    );
    assert!(!eq_all.twin_outcome_summary.contains("@eq1"));
    assert!(eq_all.twin_outcome_summary.contains("called_o0=returned(scalar:u32)@eq0"));
    assert!(eq_all.twin_outcome_summary.contains("inlined_lean=returned(scalar:u32)@eq0"));

    let d1 = dual_ok(1, 'a');
    let d2 = dual_ok(2, 'b');
    let r1_lean = ret_u32("lean", 1, 'a');
    let r2_lean = ret_u32("lean", 2, 'b');
    let eq_split = evaluate_metamorphic_duality(&d1, None, &r1_lean, &d2, None, r2_lean);
    assert!(eq_split.twin_outcome_summary.contains("called_o0=returned(scalar:u32)@eq0"));
    assert!(eq_split.twin_outcome_summary.contains("inlined_o0=returned(scalar:u32)@eq1"));
    assert!(!eq_split.twin_outcome_summary.contains("@eq2"));

    // 2. Miri vs non-Miri FaultUb tag formatting, frame flags, and call spine.
    let ub_detail = "use-after-free on allocation";
    let mut called_miri =
        auth_outcome("miri", TerminalOutcome::FaultUb { detail: ub_detail.to_owned() });
    called_miri.caller_frame_law = frame_law(false, true, true, "local");
    called_miri.spine = ObservableSpine {
        events: vec![
            ObservableEvent::CallEnter {
                callee: "f".to_owned(),
                arg_bytes: Vec::new(),
                arg_reprs: Vec::new(),
            },
            ObservableEvent::CallReturn {
                callee: "f".to_owned(),
                ret_bytes: Vec::new(),
                ret_repr: "()".to_owned(),
            },
            ObservableEvent::CallUnwind { callee: "f".to_owned(), reason: "p".to_owned() },
        ],
    };
    let mut twin_miri = auth_outcome(
        "miri",
        TerminalOutcome::Returned { ret: TraceVal::Unit, mem_digest: "c".repeat(64) },
    );
    twin_miri.caller_frame_law = frame_law(true, false, true, "mem");
    let mut called_lean =
        auth_outcome("lean", TerminalOutcome::FaultUb { detail: ub_detail.to_owned() });
    called_lean.caller_frame_law = frame_law(true, true, false, "pad");
    let mut inlined_lean = ret_u32("lean", 5, 'd');
    inlined_lean.caller_frame_law = frame_law(true, true, true, "other");

    let skip_rustc = RustcDualResult::skipped_for_ub("ub");
    let mixed = evaluate_metamorphic_duality(
        &skip_rustc,
        Some(&called_miri),
        &called_lean,
        &d1,
        Some(&twin_miri),
        inlined_lean,
    );
    assert!(mixed.twin_outcome_summary.contains(
        "called_miri=fault_ub:pointer_or_memory_access:dangling_or_use_after_free\
         +frame[L]+calls[enter>ret>unwind]"
    ));
    assert!(mixed.twin_outcome_summary.contains("inlined_miri=returned(unit)@eq2+frame[M]"));
    assert!(
        mixed.twin_outcome_summary.contains("called_lean=fault_ub:assign_or_mem_deref+frame[P]")
    );
    assert!(mixed.twin_outcome_summary.contains("inlined_lean=returned(scalar:u32)@eq3+frame[V]"));
    assert!(!eq_all.twin_outcome_summary.contains("frame["));
    assert!(!eq_all.twin_outcome_summary.contains("calls["));
}

#[test]
fn derive_verdict_class_and_fingerprint_classification_edges() {
    // 1. Direct derive_verdict_class branch guards.
    let mut non_meta = base_sig("unsound_accept", "terminal_outcome_mismatch");
    non_meta.metamorphic_relations = vec!["lean_called_vs_inlined".to_owned()];
    assert_eq!(
        derive_verdict_class(&non_meta),
        "unsound_accept:terminal_outcome_mismatch:ref=returned:lean=returned"
    );

    assert_eq!(
        derive_verdict_class(&base_sig("unsound_accept", "metamorphic_duality")),
        "unsound_accept:metamorphic_duality:ref=returned:lean=returned"
    );
    let mut meta_no_legs = base_sig("unsound_accept", "metamorphic_duality");
    meta_no_legs.metamorphic_relations = vec!["lean_called_vs_inlined".to_owned()];
    assert_eq!(
        derive_verdict_class(&meta_no_legs),
        "unsound_accept:metamorphic_duality:lean_called_vs_inlined"
    );
    let mut meta_with_legs = meta_no_legs;
    meta_with_legs.metamorphic_leg_kinds = "called=returned".to_owned();
    assert_eq!(
        derive_verdict_class(&meta_with_legs),
        "unsound_accept:metamorphic_duality:lean_called_vs_inlined:called=returned"
    );

    let mut spine_sig = base_sig("unsound_accept", "spine_mismatch");
    spine_sig.spine_relation = Some("miri_vs_lean".to_owned());
    assert_eq!(
        derive_verdict_class(&spine_sig),
        "unsound_accept:spine_mismatch:miri_vs_lean:ref=returned:lean=returned"
    );
    spine_sig.spine_relation = Some(String::new());
    assert_eq!(
        derive_verdict_class(&spine_sig),
        "unsound_accept:spine_mismatch:ref=returned:lean=returned"
    );
    assert_eq!(
        derive_verdict_class(&base_sig("undeclared_ub_fault", "custom_cat")),
        "undeclared_ub_fault:spurious_lean_ub:ref=returned:lean=returned"
    );
    assert_eq!(
        derive_verdict_class(&base_sig("custom_verdict", "custom_cat")),
        "custom_verdict:custom_cat:ref=returned:lean=returned"
    );

    // 2. Witness fingerprint authority classification.
    let prog = minimal_fuzz_program();
    let shrink_res = ProgramShrinkResult {
        original: prog.clone(),
        minimized: prog,
        original_steps: 0,
        minimized_steps: 0,
        predicate_evaluations: 1,
        succeeded: true,
        is_one_minimal: true,
        budget_exhausted: false,
        converged_1_minimal: true,
        pass_stats: ShrinkPassStats::default(),
    };
    let meta_verdict = TraceVerdict::UnsoundAccept {
        detail: "metamorphic_duality: Lean multi-call vs source-inlined outcome mismatch"
            .to_owned(),
    };
    let mut meta_rep = CaseReport {
        case_id: "c1".to_owned(),
        category: CaseCategory::FuzzGenerated,
        expected_class: ExpectedCaseClass::Agree,
        verdict: meta_verdict.clone(),
        expectation_violation: None,
        rustc_dual: dual_ok(1, 'a'),
        miri: Some(ret_u32("miri", 1, 'a')),
        lean: Some(ret_u32("lean", 1, 'a')),
        lean_strict_probe: None,
        mir_eval: Some(ret_u32("mir_eval", 1, 'a')),
        metamorphic: Some(MetamorphicDualityReceipt {
            called_lean: ret_u32("called_lean", 1, 'a'),
            inlined_lean: ret_u32("inlined_lean", 2, 'b'),
            inlined_rustc_parity_ok: true,
            inlined_miri_matched: Some(true),
            tool_error: None,
            status: MetamorphicStatus::Failed,
            duality_holds: false,
            detail: "mismatch".to_owned(),
            failed_relations: vec!["lean_called_vs_inlined".to_owned()],
            twin_outcome_summary: "called_o0=returned(scalar:u32)@eq0".to_owned(),
        }),
    };
    let w_meta =
        WitnessArtifact::from_shrink("c1", meta_verdict.clone(), meta_verdict, shrink_res.clone());
    let fp_mev = witness_verdict_class(&w_meta, &meta_rep);
    assert!(fp_mev.ends_with("|mir_eval:returned") && !fp_mev.contains("|legs="));

    meta_rep.mir_eval = None;
    let fp_no_mev = witness_verdict_class(&w_meta, &meta_rep);
    assert!(!fp_no_mev.contains("|mir_eval:") && !fp_no_mev.contains("|legs="));

    meta_rep.metamorphic.as_mut().unwrap().twin_outcome_summary = "   ".to_owned();
    assert!(witness_verdict_class(&w_meta, &meta_rep).contains("|legs=o0:returned,o2:returned,"));

    let std_verdict = TraceVerdict::UnsoundAccept {
        detail: "terminal outcome mismatch: ref=Returned(1) vs lean=Returned(2)".to_owned(),
    };
    let std_rep = CaseReport {
        case_id: "c2".to_owned(),
        category: CaseCategory::ScalarBitwise,
        verdict: std_verdict.clone(),
        lean: Some(ret_u32("lean", 2, 'b')),
        mir_eval: None,
        metamorphic: None,
        ..meta_rep
    };
    let w_std = WitnessArtifact::from_shrink("c2", std_verdict.clone(), std_verdict, shrink_res);
    assert!(
        witness_verdict_class(&w_std, &std_rep)
            .ends_with("|legs=o0:returned,o2:returned,miri:returned,lean:returned,mir_eval:none")
    );

    // 3. ShrinkableCase fingerprint skipped_for_ub dual-tag formatting.
    let sc = minimal_shrinkable_case();
    let sc_vc = |d: RustcDualResult| {
        CanonicalBugFingerprint::from_shrinkable_case(
            &sc,
            &non_meta,
            Some(&d),
            None,
            None,
            "main",
            "mir_v1_itree",
        )
        .verdict_class
    };
    assert!(sc_vc(dual_ok(1, 'a')).contains("|legs=o0:returned,o2:returned,"));
    assert!(sc_vc(RustcDualResult::skipped_for_ub("ub")).contains("|legs=o0:skipped,o2:skipped,"));
}
