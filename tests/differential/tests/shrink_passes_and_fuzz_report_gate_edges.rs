// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `anneal_differential_tests::shrink` expression passes and
//! `anneal_differential_tests::fuzz` defaults, gate predicates, and setup.

use std::{collections::BTreeMap, path::PathBuf};

use anneal_differential_tests::{
    fuzz::{
        FuzzCaseReport, FuzzMetrics, FuzzOptions, FuzzReport, FuzzSession, TerminalKindTag,
        failure_signature_of,
    },
    r#gen::{
        GenArithOp, GenCategory, GenEnumKind, GenExpr, GenParam, GenProgram, GenType, GenUnOp,
    },
    shrink::{ShrinkConfig, shrink_program},
    verdict::{
        FuzzCaseEvaluation, IntKind, MirValue, ObservedOutcome, OracleAgreementClass, OrderingKind,
        RustcCheckStatus,
    },
};

fn base_prog(params: Vec<GenParam>, ret_ty: GenType, ret_expr: GenExpr) -> GenProgram {
    GenProgram {
        case_id: "shrink_edge".to_owned(),
        fn_name: "shrink_edge".to_owned(),
        master_seed: 1,
        case_index: 0,
        category: GenCategory::SafeAdmitted,
        is_unsafe: false,
        params,
        locals: Vec::new(),
        body: Vec::new(),
        ret_ty,
        ret_expr,
        fuel: 100,
    }
}

fn lit_i32(v: i32) -> GenExpr {
    GenExpr::Lit(MirValue::Int { int_kind: IntKind::I32, bits: u128::from(v as u32) })
}

fn enum_match(arms: [i32; 4]) -> GenExpr {
    GenExpr::MatchEnum {
        param_idx: 0,
        enum_kind: GenEnumKind::SignedTag,
        ty: GenType::Int(IntKind::I32),
        arms: arms.into_iter().map(lit_i32).collect(),
    }
}

fn signed_tag_param() -> GenParam {
    GenParam {
        ty: GenType::Enum(GenEnumKind::SignedTag),
        value: GenEnumKind::SignedTag.mir_value(0),
    }
}

#[test]
fn shrink_canonical_i8_min_and_expr_child_passes() {
    // 1. Signed i8::MIN canonical literal shrink (`bits == 0x80`).
    let i8_add = GenExpr::BinArith {
        op: GenArithOp::Add,
        ty: IntKind::I8,
        lhs: Box::new(GenExpr::Lit(MirValue::Int { int_kind: IntKind::I8, bits: 2 })),
        rhs: Box::new(GenExpr::Lit(MirValue::Int { int_kind: IntKind::I8, bits: 3 })),
    };
    let p_min = base_prog(Vec::new(), GenType::Int(IntKind::I8), i8_add.clone());
    let (shrunk, trace) = shrink_program(&p_min, &ShrinkConfig::default(), |cand| {
        cand.ret_expr == i8_add
            || cand.ret_expr == GenExpr::Lit(MirValue::Int { int_kind: IntKind::I8, bits: 0x80 })
    });
    assert!(trace.converged_1_minimal);
    assert_eq!(shrunk.ret_expr, GenExpr::Lit(MirValue::Int { int_kind: IntKind::I8, bits: 0x80 }));

    // 2. BinArith lhs and rhs recursive child shrinking.
    let bin_lhs = GenExpr::BinArith {
        op: GenArithOp::Add,
        ty: IntKind::I32,
        lhs: Box::new(enum_match([0, 0, 0, 0])),
        rhs: Box::new(lit_i32(1)),
    };
    let p_lhs = base_prog(vec![signed_tag_param()], GenType::Int(IntKind::I32), bin_lhs);
    let (s_lhs, _) = shrink_program(
        &p_lhs,
        &ShrinkConfig::default(),
        |cand| matches!(&cand.ret_expr, GenExpr::BinArith { rhs, .. } if **rhs == lit_i32(1)),
    );
    assert_eq!(
        s_lhs.ret_expr,
        GenExpr::BinArith {
            op: GenArithOp::Add,
            ty: IntKind::I32,
            lhs: Box::new(lit_i32(0)),
            rhs: Box::new(lit_i32(1)),
        }
    );

    let bin_rhs = GenExpr::BinArith {
        op: GenArithOp::Add,
        ty: IntKind::I32,
        lhs: Box::new(lit_i32(1)),
        rhs: Box::new(enum_match([0, 0, 0, 0])),
    };
    let p_rhs = base_prog(vec![signed_tag_param()], GenType::Int(IntKind::I32), bin_rhs);
    let (s_rhs, _) = shrink_program(
        &p_rhs,
        &ShrinkConfig::default(),
        |cand| matches!(&cand.ret_expr, GenExpr::BinArith { lhs, .. } if **lhs == lit_i32(1)),
    );
    assert_eq!(
        s_rhs.ret_expr,
        GenExpr::BinArith {
            op: GenArithOp::Add,
            ty: IntKind::I32,
            lhs: Box::new(lit_i32(1)),
            rhs: Box::new(lit_i32(0)),
        }
    );

    // 3. Unary and Cast recursive operand/inner shrinking.
    let un_expr = GenExpr::Unary {
        op: GenUnOp::Neg,
        ty: GenType::Int(IntKind::I32),
        operand: Box::new(enum_match([0, 0, 0, 0])),
    };
    let p_un = base_prog(vec![signed_tag_param()], GenType::Int(IntKind::I32), un_expr);
    let (s_un, _) = shrink_program(&p_un, &ShrinkConfig::default(), |cand| {
        matches!(&cand.ret_expr, GenExpr::Unary { op: GenUnOp::Neg, .. })
    });
    assert_eq!(
        s_un.ret_expr,
        GenExpr::Unary {
            op: GenUnOp::Neg,
            ty: GenType::Int(IntKind::I32),
            operand: Box::new(lit_i32(0)),
        }
    );

    let cast_expr = GenExpr::Cast {
        expr: Box::new(enum_match([0, 0, 0, 0])),
        src_ty: GenType::Int(IntKind::I32),
        dst_ty: GenType::Int(IntKind::I64),
    };
    let p_cast = base_prog(vec![signed_tag_param()], GenType::Int(IntKind::I64), cast_expr);
    let (s_cast, _) = shrink_program(&p_cast, &ShrinkConfig::default(), |cand| {
        matches!(
            &cand.ret_expr,
            GenExpr::Cast {
                src_ty: GenType::Int(IntKind::I32),
                dst_ty: GenType::Int(IntKind::I64),
                ..
            }
        )
    });
    assert_eq!(
        s_cast.ret_expr,
        GenExpr::Cast {
            expr: Box::new(lit_i32(0)),
            src_ty: GenType::Int(IntKind::I32),
            dst_ty: GenType::Int(IntKind::I64),
        }
    );

    // 4. MatchEnum arm shrinking.
    let sum01 = GenExpr::BinArith {
        op: GenArithOp::Add,
        ty: IntKind::I32,
        lhs: Box::new(lit_i32(0)),
        rhs: Box::new(lit_i32(1)),
    };
    let m_enum = GenExpr::MatchEnum {
        param_idx: 0,
        enum_kind: GenEnumKind::SignedTag,
        ty: GenType::Int(IntKind::I32),
        arms: vec![sum01.clone(), lit_i32(2), lit_i32(3), lit_i32(4)],
    };
    let p_enum = base_prog(vec![signed_tag_param()], GenType::Int(IntKind::I32), m_enum);
    let (s_enum, _) = shrink_program(&p_enum, &ShrinkConfig::default(), |cand| {
        matches!(
            &cand.ret_expr,
            GenExpr::MatchEnum { arms, .. }
                if arms.len() == 4 && arms[1] == lit_i32(2)
                    && arms[2] == lit_i32(3) && arms[3] == lit_i32(4)
        )
    });
    assert!(matches!(
        &s_enum.ret_expr,
        GenExpr::MatchEnum { arms, .. } if arms[0] == lit_i32(0)
    ));

    // 5. MatchOrdering less/equal arm shrinking with fixed scrutinee.
    let ord_param = GenParam {
        ty: GenType::Ordering,
        value: MirValue::Ordering { value: OrderingKind::Equal },
    };
    let m_ord = GenExpr::MatchOrdering {
        scrutinee: Box::new(GenExpr::Param(0)),
        ty: GenType::Int(IntKind::I32),
        less: Box::new(sum01.clone()),
        equal: Box::new(sum01),
        greater: Box::new(lit_i32(2)),
    };
    let p_ord = base_prog(vec![ord_param], GenType::Int(IntKind::I32), m_ord);
    let (s_ord, _) = shrink_program(&p_ord, &ShrinkConfig::default(), |cand| {
        matches!(
            &cand.ret_expr,
            GenExpr::MatchOrdering { scrutinee, greater, .. }
                if **scrutinee == GenExpr::Param(0) && **greater == lit_i32(2)
        )
    });
    assert!(matches!(
        &s_ord.ret_expr,
        GenExpr::MatchOrdering { less, equal, .. }
            if **less == lit_i32(0) && **equal == lit_i32(0)
    ));
}

fn sample_case(rustc: Option<ObservedOutcome>) -> FuzzCaseReport {
    FuzzCaseReport {
        case_id: "c0".to_owned(),
        fn_name: "f0".to_owned(),
        master_seed: 1,
        case_index: 0,
        category: GenCategory::SafeAdmitted,
        args: Vec::new(),
        program_sha256: "0".repeat(64),
        fuel: 1_500,
        capture_body: None,
        rustc,
        miri: ObservedOutcome::Returned { value: MirValue::Unit },
        lean: ObservedOutcome::Returned { value: MirValue::Unit },
        mir_eval: None,
        capture_rejected: None,
        leg_evidence: None,
        exercised_move_reinit: false,
        move_reinit_evidence: None,
        evaluation: FuzzCaseEvaluation {
            agreement: OracleAgreementClass::BiFaultEquivAgreement,
            disclosed_gap: None,
            rustc_status: RustcCheckStatus::NotRun,
            is_spurious_lean_ub: false,
            detail: "ok".to_owned(),
        },
        source: None,
        shrink_trace: None,
        shrink_verification: None,
    }
}

fn sample_report(legs: Vec<String>, rustc: Option<ObservedOutcome>) -> FuzzReport {
    FuzzReport {
        schema: "anneal-fuzz-run/v1".to_owned(),
        alpha_notice: "alpha".to_owned(),
        mir_dialect: "profile_v1".to_owned(),
        seed: 1,
        max_stmts: 6,
        ub_ratio: 0.20,
        fuel: 1_500,
        capture_bin_source: "explicit".to_owned(),
        capture_bin_sha256: "0".repeat(64),
        prebuilt_overlay: "ok".to_owned(),
        legs,
        min_admission_rate: 0.90,
        metrics: FuzzMetrics {
            total_cases: 2,
            safe_admitted_cases: 1,
            boundary_edge_cases: 0,
            targeted_ub_probes: 1,
            scope_control_cases: 0,
            admission_eligible_cases: 1,
            admitted_cases: 1,
            admission_rate: 1.0,
            bi_fault_equiv_count: 1,
            ub_probes_agreed_count: 1,
            conservative_over_approx_count: 0,
            spurious_lean_ub_count: 0,
            admitted_authority_ub_count: 0,
            unsound_accept_count: 0,
            authority_disagreement_count: 0,
            move_reinit_exercised_count: 0,
            disclosed_gaps: BTreeMap::new(),
            rustc_agreed_count: 0,
            rustc_ignored_ub_count: 0,
            rustc_disagreement_count: 0,
            wall_clock_sec: 0.1,
        },
        gate_error: None,
        cases: vec![sample_case(rustc)],
    }
}

#[test]
fn fuzz_defaults_report_gates_failure_signature_and_prepare_exclusivity() {
    // 1. FuzzOptions defaults and serde default deserialization.
    let opts = FuzzOptions::default();
    assert_eq!(opts.max_stmts, 6);
    assert!((opts.ub_ratio - 0.20).abs() < 1e-12);
    assert_eq!(opts.fuel, 1_500);

    let rep = sample_report(vec!["miri".to_owned()], None);
    let mut val = serde_json::to_value(&rep).unwrap();
    let obj = val.as_object_mut().unwrap();
    obj.remove("max_stmts");
    obj.remove("ub_ratio");
    obj.remove("fuel");
    let deser: FuzzReport = serde_json::from_value(val).unwrap();
    assert_eq!(deser.max_stmts, 6);
    assert!((deser.ub_ratio - 0.20).abs() < 1e-12);
    assert_eq!(deser.fuel, 1_500);

    // 2. FuzzReport::is_passing completeness and anti-vacuity boundary gates.
    assert!(sample_report(vec!["miri".to_owned()], None).is_passing());
    assert!(
        sample_report(
            vec!["miri".to_owned(), "rustc_compiled".to_owned()],
            Some(ObservedOutcome::Returned { value: MirValue::Unit }),
        )
        .is_passing()
    );
    assert!(!sample_report(vec!["rustc_compiled".to_owned()], None).is_passing());

    let mut zero_bi = sample_report(vec!["miri".to_owned()], None);
    zero_bi.metrics.bi_fault_equiv_count = 0;
    zero_bi.metrics.targeted_ub_probes = 0;
    zero_bi.metrics.ub_probes_agreed_count = 0;
    assert!(!zero_bi.is_passing());

    let mut zero_adm = sample_report(vec!["miri".to_owned()], None);
    zero_adm.min_admission_rate = 0.0;
    zero_adm.metrics.admission_eligible_cases = 0;
    zero_adm.metrics.admitted_cases = 0;
    zero_adm.metrics.admission_rate = 0.0;
    assert!(!zero_adm.is_passing());

    // 3. failure_signature_of clears lean_init_unsupported if capture refused,
    // and preserves it when capture succeeded.
    let mut cap_refused = sample_case(None);
    cap_refused.capture_rejected = Some("unsupported mir".to_owned());
    cap_refused.lean = ObservedOutcome::InitUnsupported { detail: "placeholder".to_owned() };
    cap_refused.evaluation.agreement = OracleAgreementClass::AuthorityDisagreement;
    let sig = failure_signature_of(&cap_refused).expect("AuthorityDisagreement yields signature");
    assert!(!sig.lean_init_unsupported && sig.lean_kind.is_none());

    let mut cap_ok = cap_refused.clone();
    cap_ok.capture_rejected = None;
    let pos_sig = failure_signature_of(&cap_ok).expect("AuthorityDisagreement yields signature");
    assert!(pos_sig.lean_init_unsupported);
    assert_eq!(pos_sig.lean_kind, Some(TerminalKindTag::Unsupported));

    // 4. FuzzSession::prepare mutual exclusion check.
    let single_err = FuzzSession::prepare(&FuzzOptions {
        mir_eval_bin: Some(PathBuf::from("mir-eval")),
        mir_eval_manifest: None,
        cache_root: Some(PathBuf::from("bad/../cache")),
        ..FuzzOptions::default()
    })
    .err()
    .expect("traversal --cache-root should fail after mutual-exclusion pass");
    assert!(
        single_err.contains("--cache-root") && !single_err.contains("mutually exclusive"),
        "got: {single_err}"
    );

    let both_err = FuzzSession::prepare(&FuzzOptions {
        mir_eval_bin: Some(PathBuf::from("mir-eval")),
        mir_eval_manifest: Some(PathBuf::from("manifest.toml")),
        ..FuzzOptions::default()
    })
    .err()
    .expect("both flags must be rejected");
    assert!(both_err.contains("mutually exclusive"), "got: {both_err}");
}
