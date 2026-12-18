// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `anneal_itree_diff::shrink`: `FastLegStrategy`, fault-site
//! normalization, metamorphic relation deduplication, bracket-aware spine
//! extraction, `ShrinkFailureSignature`, and
//! `SequenceShrinkOutcome::reduction_ratio`.

use anneal_itree_diff::{
    CaseReport,
    lean_trace_runner::MetamorphicDualityReceipt,
    outcome::{
        AuthorityRunResult, CallerFrameLaw, MetamorphicStatus, TerminalOutcome, TraceVal,
        TraceVerdict, UbFaultClass,
    },
    rustc_runner::RustcDualResult,
    shrink::{
        FastLegStrategy, SequenceShrinkOutcome, ShrinkFailureSignature,
        normalize_lean_fault_site_kind,
    },
    spec::{CaseCategory, ExpectedCaseClass},
    trace_observer::ObservableSpine,
};

fn base_sig(mismatch_category: &'static str) -> ShrinkFailureSignature {
    ShrinkFailureSignature {
        verdict_kind: "unsound_accept",
        ref_outcome_kind: "returned",
        lean_outcome_kind: "returned",
        mismatch_category,
        ref_ub_class: None,
        lean_ub_class: None,
        lean_fault_site_kind: String::new(),
        metamorphic_relations: Vec::new(),
        metamorphic_leg_kinds: String::new(),
        spine_relation: None,
    }
}

fn auth_ok(authority: &str, v: u32) -> AuthorityRunResult {
    AuthorityRunResult {
        authority: authority.to_owned(),
        outcome: TerminalOutcome::Returned { ret: TraceVal::u32(v), mem_digest: "0".repeat(64) },
        spine: ObservableSpine::default(),
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 1,
        post_only_mem_digest: false,
        entry_mem_digest: None,
    }
}

fn base_case_report(verdict: TraceVerdict) -> CaseReport {
    let o0 = auth_ok("rustc-O0", 1);
    let o2 = auth_ok("rustc-O2", 1);
    CaseReport {
        case_id: "c0".to_owned(),
        category: CaseCategory::MultiCallChain,
        expected_class: ExpectedCaseClass::Agree,
        verdict,
        expectation_violation: None,
        rustc_dual: RustcDualResult {
            o0,
            o2,
            parity_ok: true,
            skipped_for_ub: false,
            mismatch_detail: None,
        },
        miri: Some(auth_ok("miri", 1)),
        lean: Some(auth_ok("lean", 1)),
        lean_strict_probe: None,
        mir_eval: None,
        metamorphic: None,
    }
}

#[test]
fn fast_leg_strategy_select_and_as_str_edges() {
    // 1. Metamorphic duality routing, emptiness guards, and leg requirements.
    let empty_meta = base_sig("metamorphic_duality");
    assert_eq!(
        FastLegStrategy::select(&empty_meta, true, true, true),
        FastLegStrategy::FullFourWay
    );
    let mut empty_ub_meta = base_sig("metamorphic_duality");
    empty_ub_meta.ref_ub_class = Some(UbFaultClass::UncheckedArithOrDivOverflow);
    assert_eq!(
        FastLegStrategy::select(&empty_ub_meta, true, false, true),
        FastLegStrategy::FullFourWay
    );

    let mut rustc_meta = base_sig("metamorphic_duality");
    rustc_meta.metamorphic_relations =
        vec!["called_rustc_o0_vs_o2".to_owned(), "rustc_called_vs_inlined".to_owned()];
    assert_eq!(
        FastLegStrategy::select(&rustc_meta, true, true, true),
        FastLegStrategy::RustcDualFirst
    );
    assert_eq!(
        FastLegStrategy::select(&rustc_meta, true, false, true),
        FastLegStrategy::FullFourWay
    );

    let mut mixed_meta = rustc_meta.clone();
    mixed_meta.metamorphic_relations.push("lean_called_vs_inlined".to_owned());
    assert_eq!(
        FastLegStrategy::select(&mixed_meta, true, true, true),
        FastLegStrategy::FullFourWay
    );

    let mut miri_ub_meta = base_sig("metamorphic_duality");
    miri_ub_meta.metamorphic_relations = vec!["called_miri_vs_lean_ub".to_owned()];
    miri_ub_meta.ref_ub_class = Some(UbFaultClass::UncheckedArithOrDivOverflow);
    assert_eq!(
        FastLegStrategy::select(&miri_ub_meta, true, true, true),
        FastLegStrategy::MiriUbFirst
    );
    assert_eq!(
        FastLegStrategy::select(&miri_ub_meta, false, true, true),
        FastLegStrategy::FullFourWay
    );
    miri_ub_meta.ref_ub_class = None;
    assert_eq!(
        FastLegStrategy::select(&miri_ub_meta, true, true, true),
        FastLegStrategy::FullFourWay
    );

    // 2. fault_ub -> MiriUbFirst only when has_miri.
    let mut fault_ub = base_sig("missed_ub");
    fault_ub.ref_outcome_kind = "fault_ub";
    assert_eq!(FastLegStrategy::select(&fault_ub, true, true, true), FastLegStrategy::MiriUbFirst);
    assert_eq!(FastLegStrategy::select(&fault_ub, false, true, true), FastLegStrategy::FullFourWay);

    // 3. rustc_o0_o2 and spine rustc_o0_vs_o2 -> RustcDualFirst.
    let o0_o2 = base_sig("rustc_o0_o2");
    assert_eq!(FastLegStrategy::select(&o0_o2, false, true, true), FastLegStrategy::RustcDualFirst);
    assert_eq!(FastLegStrategy::select(&o0_o2, true, false, true), FastLegStrategy::FullFourWay);

    let mut spine_o0_o2 = base_sig("spine_mismatch");
    spine_o0_o2.spine_relation = Some("rustc_o0_vs_o2".to_owned());
    assert_eq!(
        FastLegStrategy::select(&spine_o0_o2, false, true, true),
        FastLegStrategy::RustcDualFirst
    );
    let mut wrong_cat_spine = base_sig("terminal_outcome_mismatch");
    wrong_cat_spine.spine_relation = Some("rustc_o0_vs_o2".to_owned());
    assert_eq!(
        FastLegStrategy::select(&wrong_cat_spine, true, true, true),
        FastLegStrategy::FullFourWay
    );

    // 4. miri_vs_rustc and spine miri_vs_rustc_o0 -> MiriAndRustcFirst.
    let miri_rustc = base_sig("miri_vs_rustc");
    assert_eq!(
        FastLegStrategy::select(&miri_rustc, true, true, true),
        FastLegStrategy::MiriAndRustcFirst
    );
    assert_eq!(
        FastLegStrategy::select(&miri_rustc, false, true, true),
        FastLegStrategy::FullFourWay
    );
    assert_eq!(
        FastLegStrategy::select(&miri_rustc, true, false, true),
        FastLegStrategy::FullFourWay
    );

    let mut spine_mr = base_sig("spine_mismatch");
    spine_mr.spine_relation = Some("miri_vs_rustc_o0".to_owned());
    assert_eq!(
        FastLegStrategy::select(&spine_mr, true, true, true),
        FastLegStrategy::MiriAndRustcFirst
    );
    let mut wrong_cat_mr = base_sig("terminal_outcome_mismatch");
    wrong_cat_mr.spine_relation = Some("miri_vs_rustc_o0".to_owned());
    assert_eq!(
        FastLegStrategy::select(&wrong_cat_mr, true, true, true),
        FastLegStrategy::FullFourWay
    );
    let mut other_spine = base_sig("spine_mismatch");
    other_spine.spine_relation = Some("miri_0_vs_lean_1".to_owned());
    assert_eq!(
        FastLegStrategy::select(&other_spine, true, true, true),
        FastLegStrategy::FullFourWay
    );

    // 5. undeclared_ub_fault -> LeanUbFirst when has_lean and lean_ub_class.
    let mut undecl = base_sig("spurious_lean_ub");
    undecl.verdict_kind = "undeclared_ub_fault";
    undecl.lean_ub_class = Some(UbFaultClass::InvalidValueOrUninit);
    assert_eq!(FastLegStrategy::select(&undecl, false, false, true), FastLegStrategy::LeanUbFirst);
    assert_eq!(FastLegStrategy::select(&undecl, true, true, false), FastLegStrategy::FullFourWay);
    undecl.lean_ub_class = None;
    assert_eq!(FastLegStrategy::select(&undecl, true, true, true), FastLegStrategy::FullFourWay);
    let mut wrong_vk = base_sig("spurious_lean_ub");
    wrong_vk.lean_ub_class = Some(UbFaultClass::InvalidValueOrUninit);
    assert_eq!(FastLegStrategy::select(&wrong_vk, true, true, true), FastLegStrategy::FullFourWay);

    // 6. Strategy string labels.
    assert_eq!(FastLegStrategy::MiriUbFirst.as_str(), "miri_ub_first");
    assert_eq!(FastLegStrategy::RustcDualFirst.as_str(), "rustc_dual_first");
    assert_eq!(FastLegStrategy::MiriAndRustcFirst.as_str(), "miri_and_rustc_first");
    assert_eq!(FastLegStrategy::LeanUbFirst.as_str(), "lean_ub_first");
    assert_eq!(FastLegStrategy::FullFourWay.as_str(), "full_four_way");
}

#[test]
fn fault_site_norm_metamorphic_dedup_spine_brackets_and_ratio() {
    // 1. normalize_lean_fault_site_kind initstate fallback.
    assert_eq!(
        normalize_lean_fault_site_kind(&TerminalOutcome::CaptureRefused {
            reason: "unsupported initstate".to_owned()
        }),
        "unsupported_init_state"
    );
    assert_eq!(
        normalize_lean_fault_site_kind(&TerminalOutcome::CaptureRefused {
            reason: "other refusal".to_owned()
        }),
        "capture_refused"
    );

    // 2. Metamorphic relation deduplication.
    let dup_verdict = TraceVerdict::UnsoundAccept {
        detail: "metamorphic_duality: Lean multi-call vs source-inlined outcome mismatch; \
                 Lean multi-call vs source-inlined outcome mismatch"
            .to_owned(),
    };
    let sig_dup = ShrinkFailureSignature::from_verdict_and_legs(&dup_verdict, None, None).unwrap();
    assert_eq!(sig_dup.metamorphic_relations, vec!["lean_called_vs_inlined"]);

    // 3. Bracket-aware spine extraction with nested brackets and quotes.
    let nested_spine = TraceVerdict::UnsoundAccept {
        detail: "spine mismatch: Miri-0=[[\"a]]\\\"c\"], [1]] vs Lean_1=[0]; \
                 secondary ignored"
            .to_owned(),
    };
    let sig_spine =
        ShrinkFailureSignature::from_verdict_and_legs(&nested_spine, None, None).unwrap();
    assert_eq!(sig_spine.spine_relation.as_deref(), Some("miri_0_vs_lean_1"));

    let unclosed_spine = TraceVerdict::UnsoundAccept {
        detail: "spine mismatch: Miri-0=[0 vs Lean_1=[0]".to_owned(),
    };
    let sig_unclosed =
        ShrinkFailureSignature::from_verdict_and_legs(&unclosed_spine, None, None).unwrap();
    assert_eq!(sig_unclosed.mismatch_category, "spine_mismatch");
    assert_eq!(sig_unclosed.spine_relation, None);

    // 4. ShrinkFailureSignature::from_case_report guards.
    let mut rep_skipped = base_case_report(TraceVerdict::UnsoundAccept {
        detail: "rustc O0 vs O2 divergence".to_owned(),
    });
    rep_skipped.rustc_dual.skipped_for_ub = true;
    let sig_skipped = ShrinkFailureSignature::from_case_report(&rep_skipped).unwrap();
    assert_eq!(sig_skipped.mismatch_category, "rustc_o0_o2");

    let rep_o0_o2 = base_case_report(TraceVerdict::UnsoundAccept {
        detail: "rustc O0 vs O2 divergence".to_owned(),
    });
    let sig_o0_o2 = ShrinkFailureSignature::from_case_report(&rep_o0_o2).unwrap();
    assert_eq!(sig_o0_o2.mismatch_category, "spine_mismatch");
    assert_eq!(sig_o0_o2.spine_relation.as_deref(), Some("rustc_o0_vs_o2"));

    let mut rep_o0_o2_diff = rep_o0_o2;
    rep_o0_o2_diff.rustc_dual.o2 = auth_ok("rustc-O2", 2);
    let sig_o0_o2_diff = ShrinkFailureSignature::from_case_report(&rep_o0_o2_diff).unwrap();
    assert_eq!(sig_o0_o2_diff.mismatch_category, "rustc_o0_o2");
    assert_eq!(sig_o0_o2_diff.spine_relation, None);

    let rep_mr = base_case_report(TraceVerdict::UnsoundAccept {
        detail: "miri vs rustc-O0 divergence".to_owned(),
    });
    let sig_mr = ShrinkFailureSignature::from_case_report(&rep_mr).unwrap();
    assert_eq!(sig_mr.mismatch_category, "spine_mismatch");
    assert_eq!(sig_mr.spine_relation.as_deref(), Some("miri_vs_rustc_o0"));

    let mut rep_mr_diff = rep_mr;
    rep_mr_diff.miri = Some(auth_ok("miri", 2));
    let sig_mr_diff = ShrinkFailureSignature::from_case_report(&rep_mr_diff).unwrap();
    assert_eq!(sig_mr_diff.mismatch_category, "miri_vs_rustc");
    assert_eq!(sig_mr_diff.spine_relation, None);

    let mut rep_meta_empty = base_case_report(dup_verdict);
    rep_meta_empty.metamorphic = Some(MetamorphicDualityReceipt {
        called_lean: auth_ok("lean_called", 1),
        inlined_lean: auth_ok("lean_inlined", 2),
        inlined_rustc_parity_ok: true,
        inlined_miri_matched: Some(true),
        tool_error: None,
        status: MetamorphicStatus::Failed,
        duality_holds: false,
        detail: "mismatch".to_owned(),
        failed_relations: Vec::new(),
        twin_outcome_summary: "1 vs 2".to_owned(),
    });
    let sig_meta_empty = ShrinkFailureSignature::from_case_report(&rep_meta_empty).unwrap();
    assert_eq!(sig_meta_empty.metamorphic_relations, vec!["lean_called_vs_inlined"]);
    assert_eq!(sig_meta_empty.metamorphic_leg_kinds, "1 vs 2");

    let mut rep_meta_override = rep_meta_empty.clone();
    rep_meta_override.metamorphic.as_mut().unwrap().failed_relations =
        vec!["rustc_called_vs_inlined".to_owned()];
    let sig_meta_override = ShrinkFailureSignature::from_case_report(&rep_meta_override).unwrap();
    assert_eq!(sig_meta_override.metamorphic_relations, vec!["rustc_called_vs_inlined"]);

    let mut rep_meta_err = rep_meta_empty;
    rep_meta_err.metamorphic.as_mut().unwrap().tool_error =
        Some(("lean".to_owned(), "failed to compile".to_owned()));
    assert!(ShrinkFailureSignature::from_case_report(&rep_meta_err).is_none());

    // 5. SequenceShrinkOutcome::reduction_ratio edge cases.
    let zero = SequenceShrinkOutcome {
        original_len: 0,
        minimized: Vec::<u8>::new(),
        predicate_evaluations: 1,
        succeeded: true,
        is_one_minimal: true,
    };
    assert_eq!(zero.reduction_ratio(), 0.0);

    let shrunk = SequenceShrinkOutcome {
        original_len: 4,
        minimized: vec![1u8],
        predicate_evaluations: 2,
        succeeded: true,
        is_one_minimal: true,
    };
    assert!((shrunk.reduction_ratio() - 0.75).abs() < 1e-12);

    let unchanged = SequenceShrinkOutcome {
        original_len: 4,
        minimized: vec![1u8, 2, 3, 4],
        predicate_evaluations: 1,
        succeeded: true,
        is_one_minimal: true,
    };
    assert_eq!(unchanged.reduction_ratio(), 0.0);
}
