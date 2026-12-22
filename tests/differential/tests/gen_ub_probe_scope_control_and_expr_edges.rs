// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `TargetedUbProbe`, `ScopeControl`, safe statement
//! recursion/loop bounds, `GenType::Ordering` return generation, and
//! `ThreeWayCmp` depth accounting in `anneal_differential_tests::r#gen`.

#![forbid(unsafe_code)]

use anneal_differential_tests::{
    r#gen::{GenCategory, GenConfig, GenExpr, GenStmt, GenSysrootNumOp, GenType, generate_case},
    verdict::{IntKind, MirValue},
};

fn expected_max_bits(kind: IntKind) -> u128 {
    if kind.is_signed() { kind.mask() >> 1 } else { kind.mask() }
}

fn check_stmt_tree(
    stmt: &GenStmt,
    depth_used: usize,
    saw_nested_loop: &mut bool,
    saw_top_loop_gt2: &mut bool,
    saw_continue: &mut bool,
    saw_deep_else: &mut bool,
) {
    match stmt {
        GenStmt::Assign { .. }
        | GenStmt::MoveReinit { .. }
        | GenStmt::Abort
        | GenStmt::HintUnreachable => {}
        GenStmt::IfElse { then_body, else_body, .. } => {
            assert!(depth_used <= 1, "IfElse exceeded max nesting depth: {depth_used}");
            if depth_used == 1 && !else_body.is_empty() {
                *saw_deep_else = true;
            }
            for s in then_body {
                check_stmt_tree(
                    s,
                    depth_used + 1,
                    saw_nested_loop,
                    saw_top_loop_gt2,
                    saw_continue,
                    saw_deep_else,
                );
            }
            for s in else_body {
                check_stmt_tree(
                    s,
                    depth_used + 1,
                    saw_nested_loop,
                    saw_top_loop_gt2,
                    saw_continue,
                    saw_deep_else,
                );
            }
        }
        GenStmt::WhileLoop { bound, body, continue_cond, .. } => {
            assert!(depth_used <= 1, "WhileLoop exceeded max nesting depth: {depth_used}");
            assert!(*bound >= 1, "WhileLoop bound must be >= 1");
            assert!(!body.is_empty(), "WhileLoop body must be non-empty");
            if depth_used == 0 && *bound >= 3 {
                *saw_top_loop_gt2 = true;
            }
            if depth_used >= 1 {
                *saw_nested_loop = true;
                assert!(*bound <= 2, "nested WhileLoop bound must be <= 2, got {bound}");
            }
            if continue_cond.is_some() {
                *saw_continue = true;
            }
            for s in body {
                check_stmt_tree(
                    s,
                    depth_used + 1,
                    saw_nested_loop,
                    saw_top_loop_gt2,
                    saw_continue,
                    saw_deep_else,
                );
            }
        }
    }
}

fn check_expr_tree(expr: &GenExpr, saw_match_ordering_three_way: &mut bool) {
    match expr {
        GenExpr::Lit(_) | GenExpr::Param(_) | GenExpr::Local(_) => {}
        GenExpr::BinArith { lhs, rhs, .. }
        | GenExpr::Shift { lhs, rhs, .. }
        | GenExpr::SysrootNum { lhs, rhs, .. }
        | GenExpr::Cmp { lhs, rhs, .. }
        | GenExpr::BoolLogic { lhs, rhs, .. }
        | GenExpr::ThreeWayCmp { lhs, rhs } => {
            check_expr_tree(lhs, saw_match_ordering_three_way);
            check_expr_tree(rhs, saw_match_ordering_three_way);
        }
        GenExpr::Unary { operand: inner, .. } | GenExpr::Cast { expr: inner, .. } => {
            check_expr_tree(inner, saw_match_ordering_three_way);
        }
        GenExpr::MatchOrdering { scrutinee, less, equal, greater, .. } => {
            if let GenExpr::ThreeWayCmp { lhs, rhs } = &**scrutinee {
                *saw_match_ordering_three_way = true;
                assert_eq!(lhs.node_count(), 1, "ThreeWayCmp lhs at depth 1 must be an atom");
                assert_eq!(rhs.node_count(), 1, "ThreeWayCmp rhs at depth 1 must be an atom");
            }
            check_expr_tree(scrutinee, saw_match_ordering_three_way);
            check_expr_tree(less, saw_match_ordering_three_way);
            check_expr_tree(equal, saw_match_ordering_three_way);
            check_expr_tree(greater, saw_match_ordering_three_way);
        }
        GenExpr::MatchEnum { arms, .. } => {
            for arm in arms {
                check_expr_tree(arm, saw_match_ordering_three_way);
            }
        }
        GenExpr::MatchInt { scrutinee, arms, otherwise, .. } => {
            check_expr_tree(scrutinee, saw_match_ordering_three_way);
            for (_, arm) in arms {
                check_expr_tree(arm, saw_match_ordering_three_way);
            }
            check_expr_tree(otherwise, saw_match_ordering_three_way);
        }
        GenExpr::MatchChar { scrutinee, arms, otherwise, .. } => {
            check_expr_tree(scrutinee, saw_match_ordering_three_way);
            for (_, arm) in arms {
                check_expr_tree(arm, saw_match_ordering_three_way);
            }
            check_expr_tree(otherwise, saw_match_ordering_three_way);
        }
    }
}

fn walk_stmt_exprs(stmt: &GenStmt, saw_match_ordering_three_way: &mut bool) {
    match stmt {
        GenStmt::Assign { expr, .. } | GenStmt::MoveReinit { expr, .. } => {
            check_expr_tree(expr, saw_match_ordering_three_way);
        }
        GenStmt::IfElse { cond, then_body, else_body } => {
            check_expr_tree(cond, saw_match_ordering_three_way);
            for s in then_body {
                walk_stmt_exprs(s, saw_match_ordering_three_way);
            }
            for s in else_body {
                walk_stmt_exprs(s, saw_match_ordering_three_way);
            }
        }
        GenStmt::WhileLoop { body, break_cond, continue_cond, .. } => {
            for s in body {
                walk_stmt_exprs(s, saw_match_ordering_three_way);
            }
            if let Some(c) = break_cond {
                check_expr_tree(c, saw_match_ordering_three_way);
            }
            if let Some(c) = continue_cond {
                check_expr_tree(c, saw_match_ordering_three_way);
            }
        }
        GenStmt::Abort | GenStmt::HintUnreachable => {}
    }
}

#[test]
fn ub_probe_covers_all_five_variants_and_operand_edges() {
    let mut saw_v0_loop_at_4 = false;
    let mut saw_v1_two_decoys = false;
    let mut saw_v4_two_decoys = false;

    for max_stmts in [1usize, 2, 4, 6] {
        let cfg =
            GenConfig { master_seed: 20_261_124, max_stmts, ub_ratio: 0.85, default_fuel: 1_500 };
        let mut seen = [false; 5];

        for case_index in 0..80 {
            let prog = generate_case(&cfg, case_index);
            if prog.category != GenCategory::TargetedUbProbe {
                continue;
            }
            assert!(prog.total_stmt_count() <= max_stmts);
            assert!(prog.is_unsafe);

            match &prog.ret_expr {
                GenExpr::SysrootNum {
                    op: GenSysrootNumOp::UncheckedAdd,
                    ty,
                    guarded: false,
                    ..
                } => {
                    seen[0] = true;
                    assert_eq!(
                        prog.params[0].value,
                        MirValue::Int { int_kind: *ty, bits: expected_max_bits(*ty) }
                    );
                    if max_stmts == 4
                        && prog.body.iter().any(|s| matches!(s, GenStmt::WhileLoop { .. }))
                    {
                        saw_v0_loop_at_4 = true;
                        assert_eq!(prog.body.len(), 1);
                    }
                }
                GenExpr::SysrootNum {
                    op: GenSysrootNumOp::UncheckedSub,
                    ty,
                    guarded: false,
                    ..
                } if ty.is_signed() => {
                    seen[1] = true;
                    assert_eq!(
                        prog.params[0].value,
                        MirValue::Int { int_kind: *ty, bits: 1u128 << (ty.bits() - 1) }
                    );
                    if max_stmts == 6
                        && prog.body.len() == 2
                        && prog.body.iter().all(|s| matches!(s, GenStmt::MoveReinit { .. }))
                    {
                        saw_v1_two_decoys = true;
                    }
                }
                GenExpr::SysrootNum {
                    op: GenSysrootNumOp::UncheckedSub,
                    ty,
                    guarded: false,
                    ..
                } => {
                    seen[2] = true;
                    assert_eq!(prog.params[0].value, MirValue::Int { int_kind: *ty, bits: 0 });
                    assert_eq!(prog.params[1].value, MirValue::Int { int_kind: *ty, bits: 1 });
                }
                GenExpr::SysrootNum {
                    op: GenSysrootNumOp::UncheckedMul,
                    ty,
                    guarded: false,
                    ..
                } => {
                    seen[3] = true;
                    assert_eq!(
                        prog.params[0].value,
                        MirValue::Int { int_kind: *ty, bits: 1u128 << (ty.bits() - 2) }
                    );
                }
                GenExpr::Local(0) => {
                    seen[4] = true;
                    let GenType::Int(kind) = prog.ret_ty else {
                        panic!("expected Int return type for variant 4");
                    };
                    assert_eq!(
                        prog.params[0].value,
                        MirValue::Int { int_kind: kind, bits: expected_max_bits(kind) }
                    );
                    if max_stmts == 1 {
                        assert_eq!(prog.body.len(), 1);
                        assert!(matches!(prog.body[0], GenStmt::Assign { .. }));
                    } else if max_stmts == 2 {
                        assert_eq!(prog.body.len(), 1);
                        assert!(matches!(prog.body[0], GenStmt::IfElse { .. }));
                    } else if max_stmts == 6 && prog.body.len() == 3 {
                        saw_v4_two_decoys = true;
                    }
                }
                other => panic!("unexpected TargetedUbProbe return expr: {other:?}"),
            }
        }
        assert_eq!(seen, [true; 5], "missing UB probe variant at max_stmts={max_stmts}");
    }

    assert!(saw_v0_loop_at_4, "expected variant 0 decoy loop at max_stmts=4");
    assert!(saw_v1_two_decoys, "expected variant 1 with 2 MoveReinit decoys at max_stmts=6");
    assert!(saw_v4_two_decoys, "expected variant 4 with 2 decoys + IfElse at max_stmts=6");
}

#[test]
fn scope_control_covers_abort_hint_and_out_of_fuel_across_max_stmts() {
    for max_stmts in [1usize, 2, 4] {
        let cfg =
            GenConfig { master_seed: 20_261_124, max_stmts, ub_ratio: 0.0, default_fuel: 1_500 };
        let mut saw_abort = false;
        let mut saw_hint = false;
        let mut saw_loop = false;

        for case_index in 0..160 {
            let prog = generate_case(&cfg, case_index);
            if prog.category != GenCategory::ScopeControl {
                continue;
            }
            assert!(prog.total_stmt_count() <= max_stmts);
            assert_eq!(prog.body.len(), 1);
            if case_index == 3 && max_stmts == 1 {
                assert_eq!(prog.body[0], GenStmt::HintUnreachable);
            }
            if case_index == 3 && max_stmts == 4 {
                assert!(matches!(prog.body[0], GenStmt::WhileLoop { bound: 120, .. }));
            }
            match &prog.body[0] {
                GenStmt::Abort => {
                    assert_eq!(max_stmts, 1);
                    saw_abort = true;
                }
                GenStmt::HintUnreachable => {
                    assert_eq!(max_stmts, 1);
                    saw_hint = true;
                }
                GenStmt::IfElse { then_body, .. } => {
                    assert!(max_stmts >= 2);
                    match then_body.as_slice() {
                        [GenStmt::Abort] => saw_abort = true,
                        [GenStmt::HintUnreachable] => saw_hint = true,
                        other => panic!("unexpected ScopeControl branch body: {other:?}"),
                    }
                }
                GenStmt::WhileLoop { bound: 120, .. } => {
                    assert!(max_stmts >= 4);
                    assert!(prog.fuel <= 40);
                    saw_loop = true;
                }
                other => panic!("unexpected ScopeControl statement: {other:?}"),
            }
        }
        assert!(saw_abort && saw_hint, "missing Abort/HintUnreachable at max_stmts={max_stmts}");
        assert_eq!(saw_loop, max_stmts >= 4, "unexpected loop presence at max_stmts={max_stmts}");
    }
}

#[test]
fn safe_stmt_nesting_depth_loop_bounds_and_remaining_budget() {
    let mut saw_nested_loop = false;
    let mut saw_top_loop_gt2 = false;
    let mut saw_continue = false;
    let mut saw_deep_else = false;

    for max_stmts in 1..=12 {
        let cfg =
            GenConfig { master_seed: 20_261_124, max_stmts, ub_ratio: 0.0, default_fuel: 1_500 };
        for case_index in 0..350 {
            let prog = generate_case(&cfg, case_index);
            assert!(prog.total_stmt_count() <= max_stmts);
            assert!(prog.node_count() < 10_000);
            if prog.category != GenCategory::SafeAdmitted {
                continue;
            }
            for stmt in &prog.body {
                check_stmt_tree(
                    stmt,
                    0,
                    &mut saw_nested_loop,
                    &mut saw_top_loop_gt2,
                    &mut saw_continue,
                    &mut saw_deep_else,
                );
            }
        }
    }

    assert!(saw_nested_loop, "expected nested WhileLoop in safe statement sweep");
    assert!(saw_top_loop_gt2, "expected top-level WhileLoop with bound >= 3");
    assert!(saw_continue, "expected WhileLoop continue_cond in safe statement sweep");
    assert!(saw_deep_else, "expected nested IfElse else_body in safe statement sweep");
}

#[test]
fn safe_return_and_ordering_expr_depth_edges() {
    let mut saw_safe_ordering_return = false;
    let mut saw_match_ordering_three_way = false;

    for max_stmts in [1usize, 4] {
        let cfg =
            GenConfig { master_seed: 20_261_124, max_stmts, ub_ratio: 0.0, default_fuel: 1_500 };
        for case_index in 0..120 {
            let prog = generate_case(&cfg, case_index);
            assert!(prog.node_count() < 10_000);
            if prog.category == GenCategory::SafeAdmitted
                && prog.ret_ty == GenType::Ordering
                && matches!(prog.ret_expr, GenExpr::ThreeWayCmp { .. })
            {
                saw_safe_ordering_return = true;
            }
            for local in &prog.locals {
                check_expr_tree(&local.init, &mut saw_match_ordering_three_way);
            }
            for stmt in &prog.body {
                walk_stmt_exprs(stmt, &mut saw_match_ordering_three_way);
            }
            check_expr_tree(&prog.ret_expr, &mut saw_match_ordering_three_way);
        }
    }

    assert!(saw_safe_ordering_return, "expected SafeAdmitted Ordering ThreeWayCmp return");
    assert!(saw_match_ordering_three_way, "expected MatchOrdering with ThreeWayCmp scrutinee");
}
