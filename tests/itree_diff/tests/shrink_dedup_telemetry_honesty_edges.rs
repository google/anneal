// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `dedup`, `fuzzer`, and `shrink` edge guards:
//! `from_1_minimal_witness` minimality, `record_shrinkable_case` `slice_align`,
//! `resolve_authoritative_signature` `case_id`, UB class and `StrictProbe`
//! parity, `push_common_lean_step` branch blocks, two-tier/scalar budget and
//! `alpha_rename_applied`, `u32`/`u64`/`u128` strides, def-use `SplitAt`,
//! `16B` align reads, and single-width vs multi-width `.mir.lean` helpers.

#![forbid(unsafe_code)]

use anneal_itree_diff::{
    CaseReport,
    dedup::{BugRegistry, CanonicalBugFingerprint, DedupRecordOutcome},
    fuzzer::{FuzzArithOp, FuzzProgram, FuzzStep},
    outcome::{
        AuthorityRunResult, CallerFrameLaw, IntKind, TerminalOutcome, TraceVal, TraceVerdict,
        UbFaultClass, compute_boundary_mem_digest,
    },
    rustc_runner::RustcDualResult,
    shrink::{
        FastLegStrategy, HandleId, ShrinkBudget, ShrinkFailureSignature, ShrinkHelper,
        ShrinkHelperOp, ShrinkInput, ShrinkStep, ShrinkableCase, WitnessArtifact,
        all_handles_defined_and_typed, render_standalone_shrinkable_mir_lean,
        render_standalone_shrinkable_repro_rs, shrink_case_two_tier_with_budget,
        shrink_fuzz_program_two_tier_with_budget, smaller_u32_stride_candidates,
        smaller_u64_stride_candidates, smaller_u128_stride_candidates,
    },
    spec::{CaseCategory, ExpectedCaseClass, LeanProgramSpec},
    trace_observer::{EnvSchedule, ObservableEvent, ObservableSpine},
};

const SHA40: &str = "0123456789abcdef0123456789abcdef01234567";

fn auth(name: &str, outcome: TerminalOutcome, events: Vec<ObservableEvent>) -> AuthorityRunResult {
    AuthorityRunResult {
        authority: name.to_string(),
        outcome,
        spine: ObservableSpine { events },
        caller_frame_law: CallerFrameLaw::all_satisfied(),
        tool_error: None,
        raw_diagnostics: String::new(),
        elapsed_ms: 1,
        post_only_mem_digest: false,
        entry_mem_digest: None,
    }
}

fn ret(v: u32) -> TerminalOutcome {
    TerminalOutcome::Returned {
        ret: TraceVal::u32(v),
        mem_digest: compute_boundary_mem_digest(&[]),
    }
}

fn base_report(
    id: &str,
    verdict: TraceVerdict,
    miri: TerminalOutcome,
    lean: AuthorityRunResult,
) -> CaseReport {
    let o0 = auth("rustc-O0", ret(1), Vec::new());
    CaseReport {
        case_id: id.to_string(),
        category: CaseCategory::FuzzGenerated,
        expected_class: ExpectedCaseClass::Agree,
        verdict,
        expectation_violation: None,
        rustc_dual: RustcDualResult {
            o0: o0.clone(),
            o2: o0,
            parity_ok: true,
            skipped_for_ub: false,
            mismatch_detail: None,
        },
        miri: Some(auth("miri", miri, Vec::new())),
        lean: Some(lean),
        lean_strict_probe: None,
        mir_eval: None,
        metamorphic: None,
    }
}

fn min_prog(steps: Vec<FuzzStep>) -> FuzzProgram {
    FuzzProgram { seed: 7, index: 0, input_x: 1, input_y: 2, steps, applied_mutators: Vec::new() }
}

fn mk_w(id: &str, verd: &TraceVerdict, p: &FuzzProgram) -> WitnessArtifact {
    let sr = shrink_fuzz_program_two_tier_with_budget(
        p,
        ShrinkBudget::default(),
        FastLegStrategy::FullFourWay,
        |_| true,
        |c| c.steps.len() == 1,
    );
    WitnessArtifact::from_shrink(id, verd.clone(), verd.clone(), sr)
}

fn base_shrinkable() -> ShrinkableCase {
    ShrinkableCase {
        name: "sc".to_string(),
        scalar_width: IntKind::U64,
        inputs: vec![ShrinkInput { local_id: 1, width: IntKind::U64, value: 9, align_hint: None }],
        struct_fields: Vec::new(),
        slice_len: None,
        slice_align: 1,
        helpers: Vec::new(),
        steps: vec![ShrinkStep::ArithImm { dst_local: 1, op: FuzzArithOp::Add, imm: 1 }],
        env_schedule: EnvSchedule::default(),
        return_local: 1,
    }
}

fn rec_sc(
    reg: &mut BugRegistry,
    sc: &ShrinkableCase,
    sig: &ShrinkFailureSignature,
    miri: &AuthorityRunResult,
    lean: &AuthorityRunResult,
) -> DedupRecordOutcome {
    reg.record_shrinkable_case(
        sc,
        sig,
        None,
        Some(miri),
        Some(lean),
        "main",
        true,
        "d",
        SHA40,
        1,
        true,
    )
}

fn rec_w(reg: &mut BugRegistry, w: &WitnessArtifact, rep: &CaseReport) -> DedupRecordOutcome {
    reg.record_witness(w, rep, "main", true, "d", SHA40, None)
}

fn split(left: usize, right: usize, align: u32) -> ShrinkStep {
    ShrinkStep::SplitAt {
        left: HandleId(left),
        right: HandleId(right),
        src: HandleId(0),
        mid: 8,
        len: 16,
        align,
    }
}

fn hc(dst_local: usize, block_id: usize, bias: u64) -> ShrinkStep {
    ShrinkStep::HelperCall { dst_local, helper_id: 0, block_id, bias, rhs_local: None }
}

#[test]
fn dedup_minimality_case_id_ub_class_and_strict_probe_guards() {
    let p = min_prog(vec![FuzzStep::ArithImm { op: FuzzArithOp::Add, imm: 1 }]);
    let verd = TraceVerdict::UnsoundAccept { detail: "terminal mismatch".into() };
    let rep = base_report("c1", verd.clone(), ret(1), auth("lean", ret(2), Vec::new()));

    // `from_1_minimal_witness` gates `is_one_minimal` and `succeeded`.
    let mut w = mk_w("c1", &verd, &p);
    let mk_fp = CanonicalBugFingerprint::from_1_minimal_witness;
    assert!(mk_fp(&w, &rep, "main", "d", None).is_ok());
    w.shrink.is_one_minimal = false;
    let err_min = mk_fp(&w, &rep, "main", "d", None).unwrap_err();
    assert!(err_min.contains("is_one_minimal=false"), "{err_min}");
    w.shrink.is_one_minimal = true;
    w.shrink.succeeded = false;
    assert!(mk_fp(&w, &rep, "main", "d", None).is_err());

    // `from_1_minimal_witness`: `min_rep.case_id` must match `witness.case_id`.
    w.shrink.succeeded = true;
    let mut rep_c2 = rep.clone();
    rep_c2.case_id = "c2".to_string();
    w.minimized_report = Some(Box::new(rep_c2.clone()));
    let err_id = mk_fp(&w, &rep_c2, "main", "d", None).unwrap_err();
    assert!(err_id.contains("does not match witness case_id"), "{err_id}");

    // `record_shrinkable_case` rejects zero or non-pow2 `slice_align`.
    let mut reg = BugRegistry::new("google/anneal");
    let mut sc = base_shrinkable();
    let sc_lean = auth("lean", ret(2), Vec::new());
    let sc_miri = auth("miri", ret(1), Vec::new());
    let sc_sig =
        ShrinkFailureSignature::from_verdict_and_legs(&verd, Some(&sc_miri), Some(&sc_lean))
            .unwrap();
    for bad_align in [3usize, 0] {
        sc.slice_len = Some(8);
        sc.slice_align = bad_align;
        let out = rec_sc(&mut reg, &sc, &sc_sig, &sc_miri, &sc_lean);
        assert_eq!(
            out,
            DedupRecordOutcome::Provisional {
                reason: "ShrinkableCase has invalid slice_align".into()
            }
        );
    }
    sc.slice_align = 4;
    let sc_ok = rec_sc(&mut reg, &sc, &sc_sig, &sc_miri, &sc_lean);
    assert!(
        matches!(
            sc_ok,
            DedupRecordOutcome::Provisional { ref reason } if reason.contains("not lowerable")
        ),
        "{sc_ok:?}"
    );

    // Signature validation checks `lean_ub_class` even when `lean_outcome_kind`
    // and `lean_fault_site_kind` already match.
    let miri_ub =
        auth("miri", TerminalOutcome::FaultUb { detail: "division by zero".into() }, Vec::new());
    let lean_ub = auth(
        "lean",
        TerminalOutcome::FaultUb { detail: "out-of-bounds memory access".into() },
        Vec::new(),
    );
    let mut ub_sig = ShrinkFailureSignature {
        verdict_kind: "unsound_accept",
        ref_outcome_kind: "fault_ub",
        lean_outcome_kind: "fault_ub",
        mismatch_category: "ub_cause_mismatch",
        ref_ub_class: Some(UbFaultClass::UncheckedArithOrDivOverflow),
        lean_ub_class: Some(UbFaultClass::InvalidValueOrUninit),
        lean_fault_site_kind: "assign_or_mem_deref".to_string(),
        metamorphic_relations: Vec::new(),
        metamorphic_leg_kinds: String::new(),
        spine_relation: None,
    };
    let sc_pure = base_shrinkable();
    let mis = rec_sc(&mut reg, &sc_pure, &ub_sig, &miri_ub, &lean_ub);
    assert!(
        matches!(
            mis,
            DedupRecordOutcome::Provisional { ref reason }
                if reason.contains("shrinkable signature lean mismatch")
        ),
        "{mis:?}"
    );
    ub_sig.lean_ub_class = Some(UbFaultClass::PointerOrMemoryAccess);
    assert!(matches!(
        rec_sc(&mut reg, &sc_pure, &ub_sig, &miri_ub, &lean_ub),
        DedupRecordOutcome::NewBug { .. }
    ));

    // `strict_probe_accepted_multicall` requires `tool_error.is_none()` and
    // non-`CaptureRefused` `lean_strict_probe`.
    let sp_verd = TraceVerdict::UnsoundAccept {
        detail: "StrictVerbatim failed to conservatively refuse multicall".into(),
    };
    let call_ev =
        ObservableEvent::CallEnter { callee: "h0".into(), arg_bytes: vec![], arg_reprs: vec![] };
    let mut sp_rep =
        base_report("sp1", sp_verd.clone(), ret(1), auth("lean", ret(1), vec![call_ev]));
    let mut w_sp = mk_w("sp1", &sp_verd, &p);
    let ref_out = TerminalOutcome::CaptureRefused { reason: "refused".into() };
    sp_rep.lean_strict_probe = Some(auth("lean_strict", ref_out, vec![]));
    let r_ref = rec_w(&mut reg, &w_sp, &sp_rep);
    assert!(
        matches!(
            r_ref,
            DedupRecordOutcome::Provisional { ref reason } if reason.contains("non-refused")
        ),
        "{r_ref:?}"
    );

    let mut probe_err = auth("lean_strict", ret(1), Vec::new());
    probe_err.tool_error = Some("probe crashed".into());
    sp_rep.lean_strict_probe = Some(probe_err);
    assert!(matches!(rec_w(&mut reg, &w_sp, &sp_rep), DedupRecordOutcome::Provisional { .. }));

    sp_rep.lean_strict_probe = Some(auth("lean_strict", ret(1), Vec::new()));
    w_sp.minimized_report = Some(Box::new(sp_rep.clone()));
    assert!(matches!(rec_w(&mut reg, &w_sp, &sp_rep), DedupRecordOutcome::NewBug { .. }));
}

#[test]
fn fuzzer_branch_bb_alpha_rename_and_stride_candidate_edges() {
    // `push_common_lean_step`: `BranchMix` sets `then_bb = blocks.len() + 1`.
    let fp = min_prog(vec![
        FuzzStep::BranchMix { then_imm: 3, else_imm: 7 },
        FuzzStep::BranchMix { then_imm: 5, else_imm: 9 },
    ]);
    let tc = fp.to_trace_test_case();
    let LeanProgramSpec::MultiCallWithCapturedCallees { caller_lean_body, .. } =
        tc.lean_program_spec
    else {
        panic!("expected MultiCallWithCapturedCallees");
    };
    assert!(caller_lean_body.contains("(BitVec.ofNat 128 0, 1)], 2"), "{caller_lean_body}");
    assert!(caller_lean_body.contains("(BitVec.ofNat 128 0, 4)], 5"), "{caller_lean_body}");

    // Pass 6 `canonicalize_fuzz_program_helpers` renames `canon != best`.
    let fp_alpha = min_prog(vec![FuzzStep::HelperCall { callee_idx: 4, bias: 5 }]);
    let sr_alpha = shrink_fuzz_program_two_tier_with_budget(
        &fp_alpha,
        ShrinkBudget::default(),
        FastLegStrategy::FullFourWay,
        |_| true,
        |c| {
            c.steps.iter().any(
                |s| matches!(s, FuzzStep::HelperCall { callee_idx, .. } if callee_idx % 3 == 1),
            )
        },
    );
    assert_eq!(sr_alpha.minimized.steps, vec![FuzzStep::HelperCall { callee_idx: 1, bias: 0 }]);
    assert_eq!(sr_alpha.pass_stats.alpha_rename_applied, 1);

    // Overall `max_evals` cap in `shrink_fuzz_program_two_tier_with_budget`
    // (per-pass early breaks are shadowed by the evaluator-level gate).
    let fp_unw = min_prog(vec![FuzzStep::UnwindProbe { trigger_unwind: true }; 3]);
    let sr_bud = shrink_fuzz_program_two_tier_with_budget(
        &fp_unw,
        ShrinkBudget { max_evals: 2, max_duration: std::time::Duration::from_secs(10) },
        FastLegStrategy::FullFourWay,
        |_| true,
        |c| c.steps.iter().any(|s| matches!(s, FuzzStep::UnwindProbe { trigger_unwind: true })),
    );
    assert!(sr_bud.budget_exhausted && sr_bud.predicate_evaluations == 2);

    // `smaller_u{32,64,128}_stride_candidates` stride/bit-drop reductions.
    let u32_c = smaller_u32_stride_candidates(49, Some(7));
    assert!(u32_c.contains(&21) && u32_c.iter().all(|&c| c < 49), "{u32_c:?}");
    let v64 = (1u64 << 40) | (1u64 << 20) | 13;
    let u64_c = smaller_u64_stride_candidates(v64, None);
    assert!(u64_c.contains(&((1u64 << 40) | 13)) && u64_c.iter().all(|&c| c < v64));
    let u128_c = smaller_u128_stride_candidates(49u128, Some(7u128));
    assert!(u128_c.contains(&21u128) && u128_c.iter().all(|&c| c < 49), "{u128_c:?}");
}

#[test]
fn shrinkable_def_use_scalar_budget_align_reads_and_mir_lean_edges() {
    // `check_steps_def_use` rejects `SplitAt` when `left == right` or `align`
    // is invalid (`!is_power_of_two()`).
    let alloc = ShrinkStep::Alloc { handle: HandleId(0), size: 16, align: 8, local_id: 2 };
    assert!(!all_handles_defined_and_typed(&[alloc.clone(), split(1, 1, 8)], &[]));
    assert!(!all_handles_defined_and_typed(&[alloc.clone(), split(1, 2, 3)], &[]));
    assert!(all_handles_defined_and_typed(&[alloc, split(1, 2, 8)], &[]));

    // Overall `max_evals` cap in `shrink_case_two_tier_with_budget` on
    // `PaddedRoundTrip` (per-pass early breaks are shadowed by evaluator gate).
    let mut sc_pad = base_shrinkable();
    sc_pad.steps = vec![ShrinkStep::PaddedRoundTrip { local_id: 1, tag_byte: 255 }];
    let sr_pad = shrink_case_two_tier_with_budget(
        &sc_pad,
        ShrinkBudget { max_evals: 2, max_duration: std::time::Duration::from_secs(10) },
        FastLegStrategy::FullFourWay,
        |_| true,
        |c| !c.steps.is_empty(),
    );
    assert!(sr_pad.budget_exhausted && sr_pad.predicate_evaluations == 2);

    // `emit_zst_and_typed_align_reads_named` requires `>= 16` for both.
    let mut sc_rd = base_shrinkable();
    for (align, len, want, forbid) in [
        (16usize, 8usize, "*const u64", Some("*const u128")),
        (8, 16, "*const u64", Some("*const u128")),
        (16, 16, "*const u128", None),
    ] {
        sc_rd.slice_len = Some(len);
        sc_rd.slice_align = align;
        let rs = render_standalone_shrinkable_repro_rs(&sc_rd, "0123456789abcdef");
        assert!(rs.contains(want), "missing {want} for align={align} len={len}");
        if let Some(bad) = forbid {
            assert!(!rs.contains(bad), "unexpected {bad} for align={align} len={len}");
        }
    }

    // `render_standalone_shrinkable_mir_lean` omits width suffix on 1 width.
    let mut sc_lean = base_shrinkable();
    let op = ShrinkHelperOp::AffineMulAdd;
    sc_lean.helpers = vec![ShrinkHelper { helper_id: 0, multiplier: 3, addend: 5, op }];
    sc_lean.steps = vec![hc(1, 0, 1)];
    let mir1 = render_standalone_shrinkable_mir_lean(&sc_lean, "0123456789abcdef").unwrap();
    assert!(mir1.contains("identity := \"h0\"") && !mir1.contains("h0_u64"), "{mir1}");

    let inp2 = ShrinkInput { local_id: 2, width: IntKind::U32, value: 4, align_hint: None };
    sc_lean.inputs.push(inp2);
    sc_lean.steps.push(hc(2, 1, 2));
    let mir2 = render_standalone_shrinkable_mir_lean(&sc_lean, "0123456789abcdef").unwrap();
    assert!(
        mir2.contains("identity := \"h0_u32\"") && mir2.contains("identity := \"h0_u64\""),
        "{mir2}"
    );
}
