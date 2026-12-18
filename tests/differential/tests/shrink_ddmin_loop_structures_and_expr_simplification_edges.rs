// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `shrink`: fixpoint loop re-iteration, `ddmin` statement chunk
//! guards, structural branch/loop/MoveReinit reduction, and expression match
//! simplification with type-sound parameter filtering.

use std::collections::BTreeSet;

use anneal_differential_tests::{
    r#gen::{
        GenArithOp, GenCategory, GenEnumKind, GenExpr, GenLocal, GenParam, GenProgram, GenStmt,
        GenType,
    },
    shrink::{ShrinkConfig, ShrinkOutcome, shrink_program, shrink_program_with_deadline},
    verdict::{IntKind, MirValue, OrderingKind},
};

fn u32_lit(bits: u128) -> GenExpr {
    GenExpr::Lit(MirValue::Int { int_kind: IntKind::U32, bits })
}

fn u32_local() -> GenLocal {
    GenLocal { ty: GenType::Int(IntKind::U32), init: u32_lit(0) }
}

fn u32_assign(local: usize, bits: u128) -> GenStmt {
    GenStmt::Assign { local, expr: u32_lit(bits) }
}

fn make_prog(
    params: Vec<GenParam>,
    locals: Vec<GenLocal>,
    body: Vec<GenStmt>,
    ret_ty: GenType,
    ret_expr: GenExpr,
) -> GenProgram {
    GenProgram {
        case_id: "shrink_edge_case".to_owned(),
        fn_name: "shrink_edge_fn".to_owned(),
        master_seed: 1,
        case_index: 0,
        category: GenCategory::SafeAdmitted,
        is_unsafe: false,
        params,
        locals,
        body,
        ret_ty,
        ret_expr,
        fuel: 500,
    }
}

fn assign_tags(body: &[GenStmt]) -> BTreeSet<u128> {
    body.iter()
        .filter_map(|stmt| match stmt {
            GenStmt::Assign { expr: GenExpr::Lit(MirValue::Int { bits, .. }), .. } => Some(*bits),
            _ => None,
        })
        .collect()
}

#[test]
fn fixpoint_reiteration_and_ddmin_chunk_bounds_converge() {
    let cfg = ShrinkConfig { max_steps: 256, max_duration_secs: 10 };

    // Removing `s0` unlocks only after Pass 5 narrows Param(0) from 10 to 0,
    // requiring a second outer loop iteration to minimize `body`.
    let p_two = GenParam {
        ty: GenType::Int(IntKind::U32),
        value: MirValue::Int { int_kind: IntKind::U32, bits: 10 },
    };
    let two_pass = make_prog(
        vec![p_two],
        vec![u32_local()],
        vec![u32_assign(0, 1)],
        GenType::Int(IntKind::U32),
        GenExpr::Param(0),
    );
    let (min_two, trace_two) = shrink_program_with_deadline(&two_pass, &cfg, |cand, _dl| {
        let p0 = match cand.params.first().map(|p| &p.value) {
            Some(MirValue::Int { bits, .. }) => *bits,
            _ => return false,
        };
        !cand.body.is_empty() || p0 == 0
    });
    assert!(trace_two.converged_1_minimal);
    assert!(min_two.body.is_empty(), "second outer pass must drop stmt: {:?}", min_two.body);

    // Coupled statements (3, 4) in `[2, 1, 3, 4, 5]` require `chunk_size == 1`
    // to drop `2` first, then re-chunking to `chunk_size == 2` at `pos == 1`
    // (`end + pos == best.len()` must not break early) to drop `[3, 4]`.
    let rechunk = make_prog(
        vec![],
        vec![u32_local()],
        vec![2, 1, 3, 4, 5].into_iter().map(|t| u32_assign(0, t)).collect(),
        GenType::Int(IntKind::U32),
        GenExpr::Local(0),
    );
    let (min_rechunk, trace_rechunk) = shrink_program(&rechunk, &cfg, |cand| {
        let tags = assign_tags(&cand.body);
        let (has_2, has_3, has_4) = (tags.contains(&2), tags.contains(&3), tags.contains(&4));
        tags.contains(&1)
            && tags.contains(&5)
            && if has_2 { has_3 && has_4 } else { has_3 == has_4 }
    });
    assert!(trace_rechunk.converged_1_minimal);
    assert_eq!((trace_rechunk.oracle_runs, trace_rechunk.cache_hits), (24, 14));
    assert_eq!(assign_tags(&min_rechunk.body), BTreeSet::from([1, 5]));
    // Tight budget forces `[2]` drop + re-chunk `[3, 4]` drop inside Pass 1
    // rather than relying on a later outer fixpoint pass.
    let tight_rechunk = ShrinkConfig { max_steps: 15, max_duration_secs: 10 };
    let (min_rechunk_tight, _) = shrink_program(&rechunk, &tight_rechunk, |cand| {
        let tags = assign_tags(&cand.body);
        let (has_2, has_3, has_4) = (tags.contains(&2), tags.contains(&3), tags.contains(&4));
        tags.contains(&1)
            && tags.contains(&5)
            && if has_2 { has_3 && has_4 } else { has_3 == has_4 }
    });
    assert_eq!(assign_tags(&min_rechunk_tight.body), BTreeSet::from([1, 5]));
}

#[test]
fn move_reinit_lowering_else_budget_and_oracle_rejections_hold() {
    let cfg = ShrinkConfig { max_steps: 256, max_duration_secs: 10 };
    let enum_lit = GenExpr::Lit(GenEnumKind::SignedTag.mir_value(0));

    // MoveReinit lowers to Assign when oracle only demands a single statement.
    let movable = make_prog(
        vec![],
        vec![GenLocal { ty: GenType::Enum(GenEnumKind::SignedTag), init: enum_lit.clone() }],
        vec![GenStmt::MoveReinit { local: 0, expr: enum_lit.clone() }],
        GenType::Int(IntKind::U32),
        u32_lit(1),
    );
    let (lowered, _) = shrink_program(&movable, &cfg, |cand| cand.body.len() == 1);
    assert!(matches!(lowered.body.as_slice(), [GenStmt::Assign { .. }]));

    // Rejected MoveReinit lowering, rejected else_body drop, and rejected
    // continue_cond drop must never corrupt the program on NotPreserved probes.
    let bool_p = GenParam { ty: GenType::Bool, value: MirValue::Bool { value: true } };
    let enum_l = GenLocal { ty: GenType::Enum(GenEnumKind::SignedTag), init: enum_lit.clone() };
    let inner_if = GenStmt::IfElse {
        cond: GenExpr::Param(0),
        then_body: vec![u32_assign(1, 2)],
        else_body: vec![],
    };
    let guard_prog = make_prog(
        vec![bool_p.clone()],
        vec![enum_l, u32_local()],
        vec![
            GenStmt::MoveReinit { local: 0, expr: enum_lit },
            GenStmt::IfElse {
                cond: GenExpr::Param(0),
                then_body: vec![u32_assign(1, 1)],
                else_body: vec![inner_if, u32_assign(1, 9)],
            },
            GenStmt::WhileLoop {
                bound: 1,
                body: vec![],
                break_cond: None,
                continue_cond: Some(GenExpr::Lit(MirValue::Bool { value: false })),
            },
        ],
        GenType::Int(IntKind::U32),
        GenExpr::Local(1),
    );
    let (kept_guards, trace_guards) = shrink_program(&guard_prog, &cfg, |cand| {
        if cand.body.len() != 3 {
            return ShrinkOutcome::NotPreserved;
        }
        let has_mr = matches!(cand.body[0], GenStmt::MoveReinit { .. });
        let has_else = matches!(
            &cand.body[1],
            GenStmt::IfElse { else_body, .. }
                if !else_body.is_empty() && matches!(else_body[0], GenStmt::IfElse { .. })
        );
        let has_cc = matches!(&cand.body[2], GenStmt::WhileLoop { continue_cond: Some(_), .. });
        if has_mr && has_else && has_cc {
            ShrinkOutcome::Preserved
        } else {
            ShrinkOutcome::NotPreserved
        }
    });
    assert!(trace_guards.converged_1_minimal);
    assert!(matches!(kept_guards.body[0], GenStmt::MoveReinit { .. }));
    match &kept_guards.body[1] {
        GenStmt::IfElse { else_body, .. } => {
            assert_eq!(else_body.len(), 1);
            assert!(matches!(else_body[0], GenStmt::IfElse { .. }));
        }
        other => panic!("expected IfElse, got {other:?}"),
    }
    assert!(matches!(kept_guards.body[2], GenStmt::WhileLoop { continue_cond: Some(_), .. }));

    // Tight budget exhausting during `then_body` recursion must skip
    // `else_body` shrinking without extra cached probes of `cand_no_else`.
    let else_budget_prog = make_prog(
        vec![bool_p],
        vec![u32_local()],
        vec![GenStmt::IfElse {
            cond: GenExpr::Param(0),
            then_body: vec![u32_assign(0, 1), u32_assign(0, 3)],
            else_body: vec![u32_assign(0, 2)],
        }],
        GenType::Int(IntKind::U32),
        GenExpr::Local(0),
    );
    let tight = ShrinkConfig { max_steps: 6, max_duration_secs: 10 };
    let (_, tight_trace) = shrink_program(&else_budget_prog, &tight, |cand| {
        matches!(
            cand.body.as_slice(),
            [GenStmt::IfElse { then_body, else_body, .. }]
                if !then_body.is_empty() && !else_body.is_empty()
        )
    });
    assert!(!tight_trace.converged_1_minimal);
    assert_eq!(tight_trace.oracle_runs, 6);
    assert_eq!(tight_trace.cache_hits, 1, "exhaustion in then_body must skip else_body probe");
}

#[test]
fn while_loop_bound_shrinking_halving_stepdown_and_zero_safe() {
    let cfg = ShrinkConfig { max_steps: 256, max_duration_secs: 10 };

    // Bound = 0 must not panic from `bound - 1` underflow.
    let zero_loop = make_prog(
        vec![],
        vec![u32_local()],
        vec![GenStmt::WhileLoop { bound: 0, body: vec![], break_cond: None, continue_cond: None }],
        GenType::Int(IntKind::U32),
        u32_lit(7),
    );
    let (min_zero, _) = shrink_program(&zero_loop, &cfg, |cand| cand.body.len() == 1);
    assert!(matches!(min_zero.body.as_slice(), [GenStmt::WhileLoop { bound: 0, .. }]));

    // Bound 6 -> 1 (single-step `1` jump), 6 -> 3 (`bound / 2 > 1`),
    // 5 -> 4 (`bound - 1`), and 1 -> 1.
    for (init_b, allowed_min) in [(6u32, 1u32), (6u32, 3u32), (5u32, 4u32), (1u32, 1u32)] {
        let lp = make_prog(
            vec![],
            vec![u32_local()],
            vec![GenStmt::WhileLoop {
                bound: init_b,
                body: vec![u32_assign(0, 1)],
                break_cond: None,
                continue_cond: None,
            }],
            GenType::Int(IntKind::U32),
            GenExpr::Local(0),
        );
        let (shrunk, _) = shrink_program(&lp, &cfg, |cand| {
            matches!(
                cand.body.as_slice(),
                [GenStmt::WhileLoop { bound, body, .. }]
                    if (*bound == allowed_min || *bound == init_b) && !body.is_empty()
            )
        });
        match shrunk.body.as_slice() {
            [GenStmt::WhileLoop { bound, .. }] => {
                assert_eq!(*bound, allowed_min, "from {init_b}, got bound {bound}");
            }
            other => panic!("expected WhileLoop from {init_b}, got {other:?}"),
        }
    }

    // Bound 2 deduplicates `bound_cands` to `[0, 1]` without probing `1` twice.
    let bound_two = make_prog(
        vec![],
        vec![],
        vec![GenStmt::WhileLoop { bound: 2, body: vec![], break_cond: None, continue_cond: None }],
        GenType::Int(IntKind::U32),
        u32_lit(7),
    );
    let (kept_two, trace_two) = shrink_program(&bound_two, &cfg, |cand| {
        matches!(cand.body.as_slice(), [GenStmt::WhileLoop { bound: 2, .. }])
    });
    assert!(matches!(kept_two.body.as_slice(), [GenStmt::WhileLoop { bound: 2, .. }]));
    assert_eq!(trace_two.cache_hits, 4, "bound = 2 must not re-probe bound = 1");
}

#[test]
fn expr_simplifications_match_arms_and_typed_param_filter() {
    let cfg = ShrinkConfig { max_steps: 256, max_duration_secs: 10 };
    let i32_zero = GenExpr::Lit(MirValue::Int { int_kind: IntKind::I32, bits: 0 });
    let i32_seven = GenExpr::Lit(MirValue::Int { int_kind: IntKind::I32, bits: 7 });
    let target_arm = GenExpr::BinArith {
        op: GenArithOp::Add,
        ty: IntKind::I32,
        lhs: Box::new(GenExpr::Param(1)),
        rhs: Box::new(i32_seven),
    };
    let i32_param = GenParam {
        ty: GenType::Int(IntKind::I32),
        value: MirValue::Int { int_kind: IntKind::I32, bits: 5 },
    };

    // MatchOrdering, MatchEnum, and MatchChar must each extract a compound arm.
    let ord_p =
        GenParam { ty: GenType::Ordering, value: MirValue::Ordering { value: OrderingKind::Less } };
    let enum_p = GenParam {
        ty: GenType::Enum(GenEnumKind::SignedTag),
        value: GenEnumKind::SignedTag.mir_value(0),
    };
    let char_p = GenParam { ty: GenType::Char, value: MirValue::Char { scalar: u32::from(b'a') } };

    let match_cases = [
        make_prog(
            vec![ord_p, i32_param.clone()],
            vec![],
            vec![],
            GenType::Int(IntKind::I32),
            GenExpr::MatchOrdering {
                scrutinee: Box::new(GenExpr::Param(0)),
                ty: GenType::Int(IntKind::I32),
                less: Box::new(target_arm.clone()),
                equal: Box::new(i32_zero.clone()),
                greater: Box::new(i32_zero.clone()),
            },
        ),
        make_prog(
            vec![enum_p, i32_param.clone()],
            vec![],
            vec![],
            GenType::Int(IntKind::I32),
            GenExpr::MatchEnum {
                param_idx: 0,
                enum_kind: GenEnumKind::SignedTag,
                ty: GenType::Int(IntKind::I32),
                arms: vec![
                    target_arm.clone(),
                    i32_zero.clone(),
                    i32_zero.clone(),
                    i32_zero.clone(),
                ],
            },
        ),
        make_prog(
            vec![char_p, i32_param.clone()],
            vec![],
            vec![],
            GenType::Int(IntKind::I32),
            GenExpr::MatchChar {
                scrutinee: Box::new(GenExpr::Param(0)),
                ty: GenType::Int(IntKind::I32),
                arms: vec![(u32::from(b'a'), target_arm.clone())],
                otherwise: Box::new(i32_zero),
            },
        ),
    ];
    for prog in match_cases {
        let init_expr = prog.ret_expr.clone();
        let (shrunk, trace) = shrink_program(&prog, &cfg, |cand| {
            cand.ret_expr == target_arm || cand.ret_expr == init_expr
        });
        assert!(trace.converged_1_minimal);
        assert_eq!(shrunk.ret_expr, target_arm, "failed to extract compound match arm");
    }

    // Parameter replacement candidate generation must preserve return type even
    // when non-enum parameters of another type (`bool`) are in scope.
    let typed_prog = make_prog(
        vec![GenParam { ty: GenType::Bool, value: MirValue::Bool { value: false } }, i32_param],
        vec![],
        vec![],
        GenType::Int(IntKind::I32),
        GenExpr::BinArith {
            op: GenArithOp::Add,
            ty: IntKind::I32,
            lhs: Box::new(GenExpr::Param(1)),
            rhs: Box::new(GenExpr::Lit(MirValue::Int { int_kind: IntKind::I32, bits: 1 })),
        },
    );
    let mut saw_invalid = false;
    let (_, _) = shrink_program(&typed_prog, &cfg, |cand| {
        if cand.ret_expr.ty(&cand.params, &cand.locals) != cand.ret_ty {
            saw_invalid = true;
        }
        cand.ret_expr == typed_prog.ret_expr
    });
    assert!(!saw_invalid, "shrinker generated an ill-typed parameter candidate");
}
