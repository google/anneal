// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::time::{Duration, Instant};

use anneal_differential_tests::{
    fuzz::{
        FuzzCaseReport, MiriUbBucket, TerminalKindTag, failure_signature_of,
        is_admitted_authority_ub, is_missed_targeted_ub_probe, is_shrinkable_case,
        report_has_any_tool_error,
    },
    r#gen::{
        ALL_INT_KINDS, BOUNDARY_CHARS, GenCategory, GenConfig, GenExpr, GenLocal, GenParam,
        GenProgram, GenStmt, GenType, SIGNED_INT_KINDS, SplitMix64, UNSIGNED_NON_USIZE_INT_KINDS,
        generate_case,
    },
    mutants::{MutantResult, MutantSuiteReport, SyntheticProbeResult},
    shrink::{
        IntoShrinkOutcome, MemoizedOracle, ShrinkConfig, ShrinkOutcome, shrink_program,
        shrink_program_with_deadline,
    },
    verdict::{
        FuzzCaseEvaluation, IntKind, MirValue, ObservedOutcome, OracleAgreementClass,
        RustcCheckStatus, evaluate_fuzz_case_with_rustc_leg,
    },
};

fn base_report(
    category: GenCategory,
    miri: ObservedOutcome,
    lean: ObservedOutcome,
    rustc: Option<ObservedOutcome>,
    rustc_leg_active: bool,
    capture_rejected: Option<String>,
) -> FuzzCaseReport {
    let evaluation = evaluate_fuzz_case_with_rustc_leg(
        &miri,
        &lean,
        rustc.as_ref(),
        None,
        capture_rejected.as_deref(),
        rustc_leg_active,
    );
    FuzzCaseReport {
        case_id: "case_0".to_owned(),
        fn_name: "fuzz_case_0000".to_owned(),
        master_seed: 1,
        case_index: 0,
        category,
        args: vec![],
        program_sha256: "0".repeat(64),
        fuel: 1_500,
        capture_body: None,
        rustc,
        miri,
        lean,
        mir_eval: None,
        capture_rejected,
        leg_evidence: None,
        exercised_move_reinit: false,
        move_reinit_evidence: None,
        evaluation,
        source: None,
        shrink_trace: None,
        shrink_verification: None,
    }
}

fn minimal_u32_prog(param_val: u128, decoy_stmt: bool) -> GenProgram {
    let lit = |bits| GenExpr::Lit(MirValue::Int { int_kind: IntKind::U32, bits });
    let mut locals = vec![];
    let mut body = vec![];
    if decoy_stmt {
        locals.push(GenLocal { ty: GenType::Int(IntKind::U32), init: lit(99) });
        body.push(GenStmt::Assign { local: 0, expr: lit(42) });
    }
    GenProgram {
        case_id: "shrink_edge".to_owned(),
        fn_name: "shrink_fn".to_owned(),
        master_seed: 7,
        case_index: 0,
        category: GenCategory::SafeAdmitted,
        is_unsafe: false,
        params: vec![GenParam {
            ty: GenType::Int(IntKind::U32),
            value: MirValue::Int { int_kind: IntKind::U32, bits: param_val },
        }],
        locals,
        body,
        ret_ty: GenType::Int(IntKind::U32),
        ret_expr: GenExpr::Param(0),
        fuel: 1_500,
    }
}

#[test]
fn splitmix64_constants_and_gen_category_edges() {
    // Same `(master_seed, case_index)` repeats; neighbors diverge.
    let mut a1 = SplitMix64::for_case(123, 0);
    let mut a2 = SplitMix64::for_case(123, 0);
    let mut b = SplitMix64::for_case(123, 1);
    let mut c = SplitMix64::for_case(124, 0);
    let seq1: Vec<u64> = (0..6).map(|_| a1.next_u64()).collect();
    let seq2: Vec<u64> = (0..6).map(|_| a2.next_u64()).collect();
    assert_eq!(seq1, seq2);
    assert_ne!(seq1[0], b.next_u64());
    assert_ne!(seq1[0], c.next_u64());
    assert_eq!(SplitMix64::for_case(0, 0).next_u64(), 0x8674_BBC2_7359_55AF);

    // `next_u128` packs `(hi << 64) | lo` from consecutive `next_u64` calls.
    let mut u1 = SplitMix64::for_case(99, 3);
    let mut u2 = u1.clone();
    let hi = u128::from(u1.next_u64());
    let lo = u128::from(u1.next_u64());
    assert_eq!(u2.next_u128(), (hi << 64) | lo);

    // `gen_range(0|1)` returns 0 without advancing; larger bounds stay in 0..n.
    let mut snapshot = u1.clone();
    assert_eq!(u1.gen_range(0), 0);
    assert_eq!(u1.gen_range(1), 0);
    assert_eq!(u1.next_u64(), snapshot.next_u64());
    for _ in 0..32 {
        assert!(u1.gen_range(5) < 5);
    }

    // `coin` bounds: `den == 0` -> false, `num == 0` -> false, `num >= den`
    // -> true; `pick` chooses valid elements deterministically.
    assert!(!u1.coin(1, 0));
    assert!(!u1.coin(0, 7));
    assert!(u1.coin(7, 7));
    assert!(u1.coin(9, 7));
    let items = ["alpha", "beta", "gamma"];
    let mut p1 = SplitMix64::for_case(55, 2);
    let mut p2 = SplitMix64::for_case(55, 2);
    let picked: Vec<&str> = (0..8).map(|_| *p1.pick(&items)).collect();
    let picked2: Vec<&str> = (0..8).map(|_| *p2.pick(&items)).collect();
    assert_eq!(picked, picked2);
    assert!(picked.iter().all(|s| items.contains(s)) && picked.iter().any(|&s| s != items[0]));

    // Verify integer kind tables, Unicode boundary chars, and category flags.
    assert_eq!(ALL_INT_KINDS.len(), 12);
    assert_eq!(SIGNED_INT_KINDS.len(), 6);
    assert!(SIGNED_INT_KINDS.iter().all(|k| k.is_signed()));
    assert_eq!(UNSIGNED_NON_USIZE_INT_KINDS.len(), 5);
    assert!(UNSIGNED_NON_USIZE_INT_KINDS.iter().all(|k| !k.is_signed() && *k != IntKind::Usize));
    assert_eq!(BOUNDARY_CHARS, [0x0000, 0x0041, 0x007F, 0x00FF, 0x03BB, 0xD7FF, 0xE000, 0x10_FFFF]);
    assert!(BOUNDARY_CHARS.iter().all(|&cp| char::from_u32(cp).is_some()));

    assert_eq!(GenCategory::SafeAdmitted.as_str(), "safe_admitted");
    assert_eq!(GenCategory::BoundaryEdgeCase.as_str(), "boundary_edge_case");
    assert_eq!(GenCategory::TargetedUbProbe.as_str(), "targeted_ub_probe");
    assert_eq!(GenCategory::ScopeControl.as_str(), "scope_control");
    assert!(GenCategory::SafeAdmitted.counts_toward_admission());
    assert!(GenCategory::BoundaryEdgeCase.counts_toward_admission());
    assert!(!GenCategory::TargetedUbProbe.counts_toward_admission());
    assert!(!GenCategory::ScopeControl.counts_toward_admission());

    let cfg = GenConfig::default();
    assert!(cfg.validate().is_ok());
    for bad in [
        GenConfig { max_stmts: 0, ..cfg.clone() },
        GenConfig { max_stmts: 21, ..cfg.clone() },
        GenConfig { ub_ratio: -0.01, ..cfg.clone() },
        GenConfig { ub_ratio: 0.86, ..cfg.clone() },
        GenConfig { ub_ratio: f64::NAN, ..cfg.clone() },
        GenConfig { default_fuel: 0, ..cfg.clone() },
    ] {
        assert!(bad.validate().is_err(), "{bad:?}");
    }
    let (g1, g2) = (generate_case(&cfg, 4), generate_case(&cfg, 4));
    assert_eq!((&g1, g1.program_sha256()), (&g2, g2.program_sha256()));
}

#[test]
fn miri_ub_buckets_tool_error_and_failure_signature_edges() {
    // Classify all 8 MiriUbBucket variants including case insensitivity.
    let cases = [
        ("Undefined Behavior: DIVIDING by zero", MiriUbBucket::DivisionByZero),
        ("divisor of zero in rem", MiriUbBucket::DivisionByZero),
        ("Overflow in Signed division", MiriUbBucket::SignedDivOverflow),
        ("calculating the remainder with overflow", MiriUbBucket::SignedDivOverflow),
        ("dividing MIN by -1", MiriUbBucket::SignedDivOverflow),
        ("ARITHMETIC OVERFLOW occurred", MiriUbBucket::ArithmeticOverflow),
        ("overflowing add UB", MiriUbBucket::ArithmeticOverflow),
        ("overflowing sub UB", MiriUbBucket::ArithmeticOverflow),
        ("overflowing mul UB", MiriUbBucket::ArithmeticOverflow),
        ("attempt to compute overflowing shift", MiriUbBucket::OversizedShift),
        ("entering UNREACHABLE code", MiriUbBucket::Unreachable),
        ("constructing INVALID VALUE of type bool", MiriUbBucket::InvalidValue),
        ("reading invalid discriminant tag", MiriUbBucket::InvalidValue),
        ("reading UNINITIALIZED byte", MiriUbBucket::Uninitialized),
        ("use of uninit memory", MiriUbBucket::Uninitialized),
        ("pointer dereferenced after free", MiriUbBucket::Other),
    ];
    for (msg, expected) in cases {
        assert_eq!(MiriUbBucket::classify(msg), expected, "detail={msg:?}");
    }

    let ok_u8 =
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U8, bits: 1 } };
    let tool_err = ObservedOutcome::ToolError { detail: "infra fail".to_owned() };
    let ub_div0 = ObservedOutcome::UndefinedBehavior { detail: "dividing by zero".to_owned() };
    let init_unsup = ObservedOutcome::InitUnsupported { detail: "missing body".to_owned() };

    // `IgnoredDueToMiriUb` suppresses a `rustc` `ToolError` in active checks.
    let ignored_rustc_rep = base_report(
        GenCategory::SafeAdmitted,
        ub_div0.clone(),
        ub_div0.clone(),
        Some(tool_err.clone()),
        true,
        None,
    );
    assert_eq!(ignored_rustc_rep.evaluation.rustc_status, RustcCheckStatus::IgnoredDueToMiriUb);
    assert!(!report_has_any_tool_error(&ignored_rustc_rep));
    let sig_admitted = failure_signature_of(&ignored_rustc_rep).unwrap();
    assert!(sig_admitted.admitted_authority_ub);
    assert_eq!(sig_admitted.miri_ub_bucket, Some(MiriUbBucket::DivisionByZero));
    assert_eq!(sig_admitted.lean_ub_bucket, Some(MiriUbBucket::DivisionByZero));

    // When Miri did not hit UB, `rustc` `ToolError` forces `None`.
    let rustc_err_rep = base_report(
        GenCategory::SafeAdmitted,
        ok_u8.clone(),
        ok_u8.clone(),
        Some(tool_err.clone()),
        true,
        None,
    );
    assert!(report_has_any_tool_error(&rustc_err_rep));
    assert!(failure_signature_of(&rustc_err_rep).is_none());

    // `lean == ToolError` counts iff `capture_rejected.is_none()`.
    let lean_tool_rep =
        base_report(GenCategory::SafeAdmitted, ok_u8.clone(), tool_err.clone(), None, false, None);
    assert!(report_has_any_tool_error(&lean_tool_rep));
    assert!(failure_signature_of(&lean_tool_rep).is_none());

    let cap_rej_rep = base_report(
        GenCategory::TargetedUbProbe,
        ub_div0.clone(),
        tool_err,
        None,
        false,
        Some("unsupported construct".to_owned()),
    );
    assert!(!report_has_any_tool_error(&cap_rej_rep));
    let cap_sig = failure_signature_of(&cap_rej_rep).unwrap();
    assert!(cap_sig.missed_targeted_ub_probe);
    assert_eq!(cap_sig.lean_kind, None);
    assert!(!cap_sig.lean_init_unsupported);

    // `InitUnsupported` on Lean records `lean_init_unsupported = true` cleanly.
    let init_rep =
        base_report(GenCategory::TargetedUbProbe, ub_div0.clone(), init_unsup, None, false, None);
    assert!(is_missed_targeted_ub_probe(init_rep.category, &init_rep.miri, &init_rep.evaluation));
    assert!(is_shrinkable_case(init_rep.category, &init_rep.miri, &init_rep.evaluation));
    let init_sig = failure_signature_of(&init_rep).unwrap();
    assert!(init_sig.lean_init_unsupported);
    assert_eq!(init_sig.agreement, OracleAgreementClass::AuthorityDisagreement);
    assert_eq!(init_sig.miri_kind, TerminalKindTag::UndefinedBehavior);
    assert!(!is_admitted_authority_ub(GenCategory::TargetedUbProbe, &ub_div0));
    assert!(!is_shrinkable_case(
        GenCategory::SafeAdmitted,
        &ok_u8,
        &FuzzCaseEvaluation {
            agreement: OracleAgreementClass::BiFaultEquivAgreement,
            disclosed_gap: None,
            rustc_status: RustcCheckStatus::NotRun,
            is_spurious_lean_ub: false,
            detail: String::new(),
        }
    ));
}

#[test]
fn shrink_oracle_outcomes_deadlines_and_mutant_serde_edges() {
    let def_cfg = ShrinkConfig::default();
    assert_eq!(def_cfg.max_steps, 256);
    assert_eq!(def_cfg.max_duration_secs, 90);

    // Verify `IntoShrinkOutcome` for `bool` and `ShrinkOutcome`.
    assert_eq!(true.into_shrink_outcome(), ShrinkOutcome::Preserved);
    assert_eq!(false.into_shrink_outcome(), ShrinkOutcome::NotPreserved);
    assert_eq!(ShrinkOutcome::Inconclusive.into_shrink_outcome(), ShrinkOutcome::Inconclusive);

    // Verify `MemoizedOracle` caching, `Inconclusive`, and budget caps.
    let p_a = minimal_u32_prog(7, false);
    let p_b = minimal_u32_prog(8, false);
    let p_c = minimal_u32_prog(9, false);
    let calls = std::cell::Cell::new(0usize);
    let future = Instant::now() + Duration::from_secs(30);
    let mut oracle = MemoizedOracle::new_until(
        |p: &GenProgram| {
            calls.set(calls.get() + 1);
            match p.params[0].value {
                MirValue::Int { bits: 7, .. } => ShrinkOutcome::Preserved,
                MirValue::Int { bits: 8, .. } => ShrinkOutcome::Inconclusive,
                _ => ShrinkOutcome::NotPreserved,
            }
        },
        &ShrinkConfig { max_steps: 3, max_duration_secs: 30 },
        future,
    );
    assert_eq!(oracle.deadline(), future);
    assert_eq!(oracle.eval(&p_a), Some(true));
    assert_eq!(oracle.eval(&p_a), Some(true));
    assert_eq!(oracle.oracle_runs, 1);
    assert_eq!(oracle.cache_hits, 1);
    assert_eq!(oracle.total_steps(), 2);

    // `Inconclusive` is not memo-cached; 3rd distinct probe hits `max_steps`.
    assert_eq!(oracle.eval(&p_b), Some(false));
    assert_eq!(oracle.eval(&p_b), Some(false));
    assert!(oracle.had_inconclusive);
    assert_eq!(oracle.cache_hits, 1);
    assert_eq!(calls.get(), 3);
    assert!(!oracle.budget_exhausted);
    assert_eq!(oracle.eval(&p_c), None);
    assert!(oracle.budget_exhausted);
    assert_eq!(calls.get(), 3);
    assert_eq!(oracle.eval(&p_a), Some(true));

    // Expired deadline sets `budget_exhausted = true` and returns `None`.
    let past = Instant::now() - Duration::from_secs(1);
    let mut expired = MemoizedOracle::new_until(
        |_: &GenProgram| ShrinkOutcome::Preserved,
        &ShrinkConfig { max_steps: 10, max_duration_secs: 1 },
        past,
    );
    assert_eq!(expired.eval(&p_a), None);
    assert!(expired.budget_exhausted);

    // `max_duration_secs = 0` clamps to a future deadline; `Inconclusive`
    // maps to `Some(false)` and sets `had_inconclusive` under a 30s deadline.
    let zero_duration_clamped = MemoizedOracle::new(
        |_: &GenProgram| ShrinkOutcome::Inconclusive,
        &ShrinkConfig { max_steps: 10, max_duration_secs: 0 },
    );
    assert!(zero_duration_clamped.deadline() > Instant::now());
    let mut far_inc = MemoizedOracle::new_until(
        |_: &GenProgram| ShrinkOutcome::Inconclusive,
        &ShrinkConfig { max_steps: 10, max_duration_secs: 30 },
        Instant::now() + Duration::from_secs(30),
    );
    assert_eq!(far_inc.eval(&p_a), Some(false));
    assert!(far_inc.had_inconclusive);

    // `shrink_program` converges cleanly (`1`-minimal) vs `max_steps = 1`
    // (`converged_1_minimal = false`).
    let initial = minimal_u32_prog(9, true);
    let (min_ok, tr_ok) = shrink_program(&initial, &ShrinkConfig::default(), |p: &GenProgram| {
        matches!(p.ret_expr, GenExpr::Param(0))
            && p.params
                .first()
                .is_some_and(|pr| matches!(pr.value, MirValue::Int { bits: 5..=9, .. }))
    });
    assert!(tr_ok.converged_1_minimal);
    assert!(tr_ok.shrunk_nodes < tr_ok.original_nodes);
    assert_eq!(min_ok.args(), vec![MirValue::Int { int_kind: IntKind::U32, bits: 5 }]);

    let (_min_lim, tr_lim) = shrink_program_with_deadline(
        &initial,
        &ShrinkConfig { max_steps: 1, max_duration_secs: 10 },
        |_: &GenProgram, deadline: Instant| {
            assert!(deadline > Instant::now());
            ShrinkOutcome::Preserved
        },
    );
    assert!(!tr_lim.converged_1_minimal);
    assert_eq!(tr_lim.oracle_runs, 1);

    // Verify `mutants.rs` report types serialize and round-trip via JSON.
    let report = MutantSuiteReport {
        total_mutants: 2,
        killed_mutants: 2,
        killed_pct: 100.0,
        results: vec![MutantResult {
            mutant_id: "m1".to_owned(),
            target_case_id: "c1".to_owned(),
            description: "desc".to_owned(),
            killed: true,
            expected_kill_verdict: "ValueMismatch".to_owned(),
            actual_verdict: "ValueMismatch".to_owned(),
        }],
        synthetic_lean_probes: vec![SyntheticProbeResult {
            probe_id: "p1".to_owned(),
            description: "synth".to_owned(),
            passed: true,
            expected_kill_verdict: "UnsoundMissedFault".to_owned(),
            actual_verdict: "UnsoundMissedFault".to_owned(),
        }],
    };
    let json = serde_json::to_string(&report).unwrap();
    let round: MutantSuiteReport = serde_json::from_str(&json).unwrap();
    assert_eq!(round, report);
}
