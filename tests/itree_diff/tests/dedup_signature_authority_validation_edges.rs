// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Authority-signature validation tests for deduplication promotion.

#![forbid(unsafe_code)]

use anneal_itree_diff::{
    CaseReport,
    dedup::{BugRegistry, DedupRecordOutcome},
    fuzzer::{FuzzArithOp, FuzzProgram},
    lean_trace_runner::MetamorphicDualityReceipt,
    outcome::{
        AuthorityRunResult, CallerFrameLaw, IntKind, MetamorphicStatus, TerminalOutcome, TraceVal,
        TraceVerdict, UbFaultClass,
    },
    rustc_runner::RustcDualResult,
    shrink::{
        ProgramShrinkResult, ShrinkFailureSignature, ShrinkInput, ShrinkPassStats, ShrinkStep,
        ShrinkableCase, WitnessArtifact,
    },
    spec::{CaseCategory, ExpectedCaseClass},
    trace_observer::{EnvSchedule, ObservableEvent, ObservableSpine},
};

type Auth = AuthorityRunResult;
type Dual = RustcDualResult;
type Sig = ShrinkFailureSignature;

const SHA: &str = "0123456789abcdef0123456789abcdef01234567";
const LEAN: &str = "lean-compositional-itree";
const UB_PTR: &str = "pointer dereference undefined";
const UB_VAL: &str = "uninitialized or invalid value undefined";
const N_TE: &str = "contains a tool_error";
const N_UB_REQ: &str = "requires FaultUb on reference and Lean or mir_eval";
const N_MASK: &str = "cannot mask FaultUb";
const N_UB_CR: &str = "cannot promote UB or CaptureRefused";
const N_DIS: &str = "disagrees with supplied reference/Lean";
const N_MO0: &str = "requires matching accepting outcomes with diverging Miri and rustc-O0 spines";
const N_META: &str = "MetamorphicDualityReceipt";
const DK: &str = "v2_compositional_itree";

fn ret(v: u32) -> TerminalOutcome {
    let bits = u128::from(v);
    let ret = TraceVal::Scalar { kind: IntKind::U32, bits };
    TerminalOutcome::Returned { ret, mem_digest: "00".into() }
}

fn ub(d: &str) -> TerminalOutcome {
    TerminalOutcome::FaultUb { detail: d.into() }
}

fn auth(authority: &str, outcome: TerminalOutcome) -> Auth {
    Auth {
        authority: authority.into(),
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

fn auth_sp(authority: &str, outcome: TerminalOutcome) -> Auth {
    let ev = ObservableEvent::BranchTag { block: 0, discr: "1".into(), target: 1 };
    Auth { spine: ObservableSpine { events: vec![ev] }, ..auth(authority, outcome) }
}

fn auth_err(authority: &str, outcome: TerminalOutcome) -> Auth {
    Auth { tool_error: Some("tool failure".into()), ..auth(authority, outcome) }
}

fn dual(o0: Auth, o2: Auth, skip: bool, ok: bool) -> Dual {
    Dual { o0, o2, parity_ok: ok, skipped_for_ub: skip, mismatch_detail: None }
}

fn sig(vk: &'static str, rk: &'static str, lk: &'static str, cat: &'static str) -> Sig {
    let site = if lk == "fault_ub" { "uninit_or_invalid_value" } else { lk };
    Sig {
        verdict_kind: vk,
        ref_outcome_kind: rk,
        lean_outcome_kind: lk,
        mismatch_category: cat,
        ref_ub_class: (rk == "fault_ub").then_some(UbFaultClass::PointerOrMemoryAccess),
        lean_ub_class: (lk == "fault_ub").then_some(UbFaultClass::InvalidValueOrUninit),
        lean_fault_site_kind: site.into(),
        metamorphic_relations: Vec::new(),
        metamorphic_leg_kinds: String::new(),
        spine_relation: None,
    }
}

fn sp_sig(rk: &'static str, lk: &'static str, rel: &str) -> Sig {
    Sig { spine_relation: Some(rel.into()), ..sig("unsound_accept", rk, lk, "spine_mismatch") }
}

fn run_case(s: &Sig, d: Option<&Dual>, m: Option<&Auth>, l: &Auth) -> DedupRecordOutcome {
    let steps = vec![ShrinkStep::ArithImm { dst_local: 0, op: FuzzArithOp::Add, imm: 1 }];
    let case = ShrinkableCase {
        name: "sig_val_case".into(),
        scalar_width: IntKind::U32,
        inputs: vec![ShrinkInput { local_id: 1, width: IntKind::U32, value: 7, align_hint: None }],
        struct_fields: Vec::new(),
        slice_len: None,
        slice_align: 1,
        helpers: Vec::new(),
        steps,
        env_schedule: EnvSchedule::default(),
        return_local: 0,
    };
    BugRegistry::new("google/anneal").record_shrinkable_case(
        &case,
        s,
        d,
        m,
        Some(l),
        "main",
        true,
        DK,
        SHA,
        1,
        true,
    )
}

fn base_report(id: &str, cat: CaseCategory, detail: &str, l: Auth) -> CaseReport {
    CaseReport {
        case_id: id.into(),
        category: cat,
        expected_class: ExpectedCaseClass::Agree,
        verdict: TraceVerdict::UnsoundAccept { detail: detail.into() },
        expectation_violation: None,
        rustc_dual: dual(auth("rustc-O0", ret(1)), auth("rustc-O2", ret(1)), false, true),
        miri: Some(auth("miri", ret(1))),
        lean: Some(l),
        lean_strict_probe: None,
        mir_eval: None,
        metamorphic: None,
    }
}

fn run_report(rep: CaseReport) -> DedupRecordOutcome {
    let (v, id) = (rep.verdict.clone(), rep.case_id.clone());
    let p = FuzzProgram {
        seed: 1,
        index: 0,
        input_x: 1,
        input_y: 2,
        steps: Vec::new(),
        applied_mutators: Vec::new(),
    };
    let shrink = ProgramShrinkResult {
        original: p.clone(),
        minimized: p,
        original_steps: 0,
        minimized_steps: 0,
        predicate_evaluations: 1,
        succeeded: true,
        is_one_minimal: true,
        budget_exhausted: false,
        converged_1_minimal: true,
        pass_stats: ShrinkPassStats::default(),
    };
    let mut wit = WitnessArtifact::from_shrink(id, v.clone(), v, shrink);
    wit.minimized_report = Some(Box::new(rep.clone()));
    BugRegistry::new("google/anneal").record_witness(&wit, &rep, "main", true, DK, SHA, None)
}

fn check_ok(out: DedupRecordOutcome, ctx: &str) {
    assert!(matches!(out, DedupRecordOutcome::NewBug { .. }), "{ctx}: got {out:?}");
}

fn check_err(out: DedupRecordOutcome, needle: &str, ctx: &str) {
    match out {
        DedupRecordOutcome::Provisional { reason } => {
            assert!(reason.contains(needle), "{ctx}: expected {needle:?} in {reason:?}");
        }
        other => panic!("{ctx}: expected Provisional({needle:?}), got {other:?}"),
    }
}

fn ok_c(s: &Sig, d: Option<&Dual>, m: &Auth, l: &Auth, c: &str) {
    check_ok(run_case(s, d, Some(m), l), c);
}

fn err_c(s: &Sig, d: Option<&Dual>, m: Option<&Auth>, l: &Auth, n: &str, c: &str) {
    check_err(run_case(s, d, m, l), n, c);
}

#[test]
fn tool_error_caller_frame_and_ref_header_validation_edges() {
    let (o0, o2) = (auth("rustc-O0", ret(1)), auth("rustc-O2", ret(1)));
    let (eo0, eo2) = (auth_err("rustc-O0", ret(1)), auth_err("rustc-O2", ret(1)));
    let (m1, m_ub, l1, l2) =
        (auth("miri", ret(1)), auth("miri", ub(UB_PTR)), auth(LEAN, ret(1)), auth(LEAN, ret(2)));

    // Ignored o0 tool_error requires skipped_for_ub, not Miri FaultUb alone.
    let missed = sig("unsound_accept", "fault_ub", "returned", "missed_ub");
    ok_c(&missed, Some(&dual(eo0.clone(), o2.clone(), true, false)), &m_ub, &l1, "skip o0 err");
    let d_eo0_unskip = dual(eo0.clone(), o2.clone(), false, true);
    err_c(&missed, Some(&d_eo0_unskip), Some(&m_ub), &l1, N_TE, "unskipped o0 err on miri ub");
    let mut bad_frame = o0.clone();
    bad_frame.caller_frame_law.caller_locals_preserved = false;
    ok_c(&missed, Some(&dual(bad_frame, o2.clone(), false, true)), &m_ub, &l1, "miri ub frame");

    // Non-skipped o0/o2, miri, and lean tool_error must fail closed.
    let val = sig("unsound_accept", "returned", "returned", "terminal_outcome_mismatch");
    let errs = [
        ("o0 err", dual(eo0, o2.clone(), false, true), m1.clone(), l2.clone()),
        ("o2 err", dual(o0.clone(), eo2, false, true), m1.clone(), l2.clone()),
        ("miri", dual(o0.clone(), o2.clone(), false, true), auth_err("miri", ret(1)), l2.clone()),
        ("lean", dual(o0.clone(), o2.clone(), false, true), m1.clone(), auth_err(LEAN, ret(2))),
    ];
    for (ctx, d, m, l) in errs {
        err_c(&val, Some(&d), Some(&m), &l, N_TE, ctx);
    }

    // Ref UB class mismatch and host rustc parity_ok = false must reject.
    let mut wrong_ub = missed;
    wrong_ub.ref_ub_class = Some(UbFaultClass::InvalidValueOrUninit);
    let d_skip = dual(o0.clone(), o2.clone(), true, false);
    err_c(&wrong_ub, Some(&d_skip), Some(&m_ub), &l1, "signature ref mismatch", "ub_cls");
    let d_fail = dual(o0, o2, false, false);
    err_c(&val, Some(&d_fail), Some(&m1), &l2, "before host rustc O0/O2 parity passes", "parity");
}

#[test]
fn ub_cause_mismatch_and_spurious_lean_ub_validation_edges() {
    let cause = sig("unsound_accept", "fault_ub", "fault_ub", "ub_cause_mismatch");
    let (m_ub, l_ub) = (auth("miri", ub(UB_PTR)), auth(LEAN, ub(UB_VAL)));
    let (m1, l1) = (auth("miri", ret(1)), auth(LEAN, ret(1)));
    ok_c(&cause, None, &m_ub, &l_ub, "valid ub_cause");

    let no_l = sig("unsound_accept", "fault_ub", "returned", "ub_cause_mismatch");
    err_c(&no_l, None, Some(&m_ub), &l1, N_UB_REQ, "no lean ub");
    let no_r = sig("unsound_accept", "returned", "fault_ub", "ub_cause_mismatch");
    err_c(&no_r, None, Some(&m1), &l_ub, N_UB_REQ, "no ref ub");

    let spur = sig("undeclared_ub_fault", "returned", "fault_ub", "spurious_lean_ub");
    let (o0, o2) = (auth("rustc-O0", ret(1)), auth("rustc-O2", ret(1)));
    let n_sp = "terminating accepting non-UB reference";
    err_c(&spur, Some(&dual(o0.clone(), o2.clone(), true, false)), Some(&m1), &l_ub, n_sp, "skip");
    ok_c(&spur, Some(&dual(o0, o2, false, true)), &m1, &l_ub, "valid spurious_lean_ub");
}

#[test]
fn rustc_o0_o2_guard_validation_edges() {
    let opt = sig("unsound_accept", "returned", "returned", "rustc_o0_o2");
    let (o0_1, o2_1, o2_2) =
        (auth("rustc-O0", ret(1)), auth("rustc-O2", ret(1)), auth("rustc-O2", ret(2)));
    let (m1, l1) = (auth("miri", ret(1)), auth(LEAN, ret(1)));
    ok_c(&opt, Some(&dual(o0_1.clone(), o2_2.clone(), false, false)), &m1, &l1, "valid o0_o2");
    let n_opt = "rustc_o0_o2 signature requires";
    for (ctx, d) in [
        ("none", None),
        ("skip", Some(dual(o0_1.clone(), o2_2.clone(), true, false))),
        ("parity", Some(dual(o0_1.clone(), o2_2, false, true))),
        ("eq", Some(dual(o0_1, o2_1, false, false))),
    ] {
        err_c(&opt, d.as_ref(), Some(&m1), &l1, n_opt, ctx);
    }
}

#[test]
fn terminal_outcome_mismatch_ub_masking_and_mir_eval_edges() {
    let r_ub = sig("unsound_accept", "fault_ub", "returned", "terminal_outcome_mismatch");
    err_c(&r_ub, None, Some(&auth("miri", ub(UB_PTR))), &auth(LEAN, ret(2)), N_MASK, "ref ub");
    let l_ub = sig("unsound_accept", "returned", "fault_ub", "terminal_outcome_mismatch");
    err_c(&l_ub, None, Some(&auth("miri", ret(1))), &auth(LEAN, ub(UB_VAL)), N_MASK, "lean ub");

    let mk = |me_out: TerminalOutcome| {
        let mut r = base_report(
            "me_case",
            CaseCategory::FuzzGenerated,
            "terminal outcome mismatch",
            auth(LEAN, ret(2)),
        );
        r.mir_eval = Some(auth("mir-eval", me_out));
        r
    };
    check_err(run_report(mk(ub(UB_VAL))), N_MASK, "mir_eval ub");
    check_ok(run_report(mk(ret(2))), "mir_eval ret");
}

#[test]
fn spine_mismatch_variants_and_comparable_outcomes_edges() {
    let (o0, o2) = (auth("rustc-O0", ret(1)), auth("rustc-O2", ret(1)));
    let (sp_o0, sp_o2) = (auth_sp("rustc-O0", ret(1)), auth_sp("rustc-O2", ret(1)));
    let (m_ok, sp_m, l_ok) = (auth("miri", ret(1)), auth_sp("miri", ret(1)), auth(LEAN, ret(1)));

    let s_o0_o2 = sp_sig("returned", "returned", "rustc_o0_vs_o2");
    ok_c(&s_o0_o2, Some(&dual(sp_o0.clone(), o2.clone(), false, false)), &m_ok, &l_ok, "o0_o2");
    let s_o0_ub = sp_sig("fault_ub", "returned", "rustc_o0_vs_o2");
    let d_skip = dual(sp_o0.clone(), o2.clone(), true, false);
    let m_ub = auth("miri", ub(UB_PTR));
    let n_mub = "cannot promote when Miri reports FaultUb";
    err_c(&s_o0_ub, Some(&d_skip), Some(&m_ub), &l_ok, n_mub, "o0_o2 miri ub");
    // Single message at dedup.rs:2404; ctx distinguishes trigger.
    err_c(&s_o0_o2, Some(&d_skip), Some(&m_ok), &l_ok, "parity_ok = false", "o0_o2 skip");
    let d_par = dual(sp_o0.clone(), o2.clone(), false, true);
    err_c(&s_o0_o2, Some(&d_par), Some(&m_ok), &l_ok, "parity_ok = false", "o0_o2 parity_ok");

    let s_m_o0 = sp_sig("returned", "returned", "miri_vs_rustc_o0");
    let d_ok = dual(o0, o2, false, true);
    ok_c(&s_m_o0, Some(&d_ok), &sp_m, &l_ok, "m_o0 ok");
    err_c(&s_m_o0, Some(&d_ok), None, &l_ok, "with O0/O2 parity", "m_o0 missing miri");
    // Single error message at dedup.rs:2450; ctx distinguishes trigger.
    let m2_sp = auth_sp("miri", ret(2));
    err_c(&s_m_o0, Some(&d_ok), Some(&m2_sp), &l_ok, N_MO0, "m_o0 val");
    err_c(&s_m_o0, Some(&d_ok), Some(&m_ok), &l_ok, N_MO0, "m_o0 sp");

    let rel = "miri_vs_lean_compositional_itree";
    let mut generic = sp_sig("returned", "returned", rel);
    let d_sp = dual(sp_o0, sp_o2, false, true);
    ok_c(&generic, Some(&d_sp), &sp_m, &l_ok, "gen ok");

    let r_ub_sp = auth_sp("miri", ub(UB_PTR));
    err_c(&sp_sig("fault_ub", "returned", rel), None, Some(&r_ub_sp), &l_ok, N_UB_CR, "gen r ub");
    let l_ub = auth(LEAN, ub(UB_VAL));
    err_c(&sp_sig("returned", "fault_ub", rel), Some(&d_sp), Some(&sp_m), &l_ub, N_UB_CR, "l ub");
    let cr = TerminalOutcome::CaptureRefused { reason: "r".into() };
    let r_cr_sp = auth_sp("miri", cr.clone());
    err_c(&sp_sig("capture_refused", "returned", rel), None, Some(&r_cr_sp), &l_ok, N_UB_CR, "rcr");
    let l_cr = auth(LEAN, cr);
    err_c(
        &sp_sig("returned", "capture_refused", rel),
        Some(&d_sp),
        Some(&sp_m),
        &l_cr,
        N_UB_CR,
        "lcr",
    );

    let l_div = auth(LEAN, TerminalOutcome::Diverged { fuel: 50 });
    err_c(&sp_sig("returned", "diverged", rel), Some(&d_sp), Some(&sp_m), &l_div, N_DIS, "div");
    err_c(&generic, Some(&d_sp), Some(&sp_m), &auth(LEAN, ret(2)), N_DIS, "val");
    generic.spine_relation = Some("wrong_vs_rel".into());
    err_c(&generic, Some(&d_sp), Some(&sp_m), &l_ok, N_DIS, "rel");
}

#[test]
fn caller_frame_law_and_metamorphic_duality_report_edges() {
    let mut bad_lean = auth(LEAN, ret(1));
    bad_lean.caller_frame_law.caller_locals_preserved = false;
    let mk_frame =
        |l| base_report("frame_case", CaseCategory::FuzzGenerated, "CallerFrameLaw violated", l);
    check_ok(run_report(mk_frame(bad_lean)), "valid caller_frame_law");
    check_err(run_report(mk_frame(auth(LEAN, ret(1)))), "violating CallerFrameLaw", "satisfied");

    let mk_meta = |r_err: bool, c_err: bool, i_err: bool, holds: bool, st: MetamorphicStatus| {
        let mut r = base_report(
            "meta_case",
            CaseCategory::MetamorphicInliningDuality,
            "metamorphic_duality: mismatch",
            auth(LEAN, ret(1)),
        );
        r.metamorphic = Some(MetamorphicDualityReceipt {
            called_lean: if c_err { auth_err(LEAN, ret(1)) } else { auth(LEAN, ret(1)) },
            inlined_lean: if i_err {
                auth_err("lean-strict-verbatim", ret(2))
            } else {
                auth("lean-strict-verbatim", ret(2))
            },
            inlined_rustc_parity_ok: true,
            inlined_miri_matched: Some(true),
            tool_error: r_err.then(|| ("metamorphic".into(), "receipt error".into())),
            status: st,
            duality_holds: holds,
            detail: "metamorphic_duality: mismatch".into(),
            failed_relations: vec!["lean_called_vs_inlined".into()],
            twin_outcome_summary: "called_o0=returned(u32)@eq0".into(),
        });
        r
    };
    check_ok(
        run_report(mk_meta(false, false, false, false, MetamorphicStatus::Failed)),
        "valid meta",
    );
    let n_r = "is not a shrinkable semantic divergence";
    for (ctx, r_e, c_e, i_e, h, st, needle) in [
        ("receipt err", true, false, false, false, MetamorphicStatus::Failed, n_r),
        ("called err", false, true, false, false, MetamorphicStatus::Failed, N_META),
        ("inlined err", false, false, true, false, MetamorphicStatus::Failed, N_META),
        ("holds true", false, false, false, true, MetamorphicStatus::Failed, N_META),
        ("status passed", false, false, false, false, MetamorphicStatus::Passed, N_META),
    ] {
        check_err(run_report(mk_meta(r_e, c_e, i_e, h, st)), needle, ctx);
    }
}
