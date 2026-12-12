// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `anneal_differential_tests::gen` AST node counts,
//! `unsafe` propagation across expressions and statements, and sequential loop
//! counter rendering.

#![forbid(unsafe_code)]

use anneal_differential_tests::{
    r#gen::{
        GenArithOp, GenCategory, GenCmpOp, GenEnumKind, GenExpr, GenLocal, GenParam, GenProgram,
        GenStmt, GenSysrootNumOp, GenType, GenUnOp,
    },
    verdict::{IntKind, MirValue, OrderingKind},
};

fn safe_u32(v: u128) -> GenExpr {
    GenExpr::Lit(MirValue::Int { int_kind: IntKind::U32, bits: v })
}

fn safe_bool(b: bool) -> GenExpr {
    GenExpr::Lit(MirValue::Bool { value: b })
}

fn safe_u32_3() -> GenExpr {
    GenExpr::BinArith {
        op: GenArithOp::Add,
        ty: IntKind::U32,
        lhs: Box::new(safe_u32(1)),
        rhs: Box::new(safe_u32(2)),
    }
}

fn safe_bool_3() -> GenExpr {
    GenExpr::Cmp { op: GenCmpOp::Lt, lhs: Box::new(safe_u32(1)), rhs: Box::new(safe_u32(2)) }
}

fn safe_ord_3() -> GenExpr {
    GenExpr::ThreeWayCmp { lhs: Box::new(safe_u32(1)), rhs: Box::new(safe_u32(2)) }
}

fn safe_char_3() -> GenExpr {
    GenExpr::Cast {
        expr: Box::new(GenExpr::Unary {
            op: GenUnOp::Not,
            ty: GenType::Int(IntKind::U8),
            operand: Box::new(GenExpr::Lit(MirValue::Int { int_kind: IntKind::U8, bits: 1 })),
        }),
        src_ty: GenType::Int(IntKind::U8),
        dst_ty: GenType::Char,
    }
}

fn unsafe_u32() -> GenExpr {
    GenExpr::SysrootNum {
        op: GenSysrootNumOp::UncheckedAdd,
        ty: IntKind::U32,
        lhs: Box::new(safe_u32(1)),
        rhs: Box::new(safe_u32(2)),
        guarded: true,
    }
}

#[test]
fn expr_node_count_sums_all_children_for_match_variants() {
    let match_ord = GenExpr::MatchOrdering {
        scrutinee: Box::new(safe_ord_3()),
        ty: GenType::Int(IntKind::U32),
        less: Box::new(safe_u32_3()),
        equal: Box::new(safe_u32_3()),
        greater: Box::new(safe_u32_3()),
    };
    assert_eq!(match_ord.node_count(), 13);

    let match_enum = GenExpr::MatchEnum {
        param_idx: 0,
        enum_kind: GenEnumKind::ZstUnit,
        ty: GenType::Int(IntKind::U32),
        arms: vec![safe_u32_3(), safe_u32_3()],
    };
    assert_eq!(match_enum.node_count(), 7);

    let match_int = GenExpr::MatchInt {
        scrutinee: Box::new(safe_u32_3()),
        scrutinee_ty: IntKind::U32,
        ty: GenType::Int(IntKind::U32),
        arms: vec![(0, safe_u32_3()), (1, safe_u32_3())],
        otherwise: Box::new(safe_u32_3()),
    };
    assert_eq!(match_int.node_count(), 13);

    let match_char = GenExpr::MatchChar {
        scrutinee: Box::new(safe_char_3()),
        ty: GenType::Int(IntKind::U32),
        arms: vec![(u32::from(b'A'), safe_u32_3()), (u32::from(b'B'), safe_u32_3())],
        otherwise: Box::new(safe_u32_3()),
    };
    assert_eq!(match_char.node_count(), 13);
}

#[test]
fn expr_uses_unsafe_detects_single_unsafe_child_in_sysroot_and_match_forms() {
    let wrap_both_safe = GenExpr::SysrootNum {
        op: GenSysrootNumOp::WrappingAdd,
        ty: IntKind::U32,
        lhs: Box::new(safe_u32(1)),
        rhs: Box::new(safe_u32(2)),
        guarded: false,
    };
    let wrap_lhs_unsafe = GenExpr::SysrootNum {
        op: GenSysrootNumOp::WrappingAdd,
        ty: IntKind::U32,
        lhs: Box::new(unsafe_u32()),
        rhs: Box::new(safe_u32(2)),
        guarded: false,
    };
    let wrap_rhs_unsafe = GenExpr::SysrootNum {
        op: GenSysrootNumOp::WrappingAdd,
        ty: IntKind::U32,
        lhs: Box::new(safe_u32(1)),
        rhs: Box::new(unsafe_u32()),
        guarded: false,
    };
    assert!(!wrap_both_safe.uses_unsafe());
    assert!(wrap_lhs_unsafe.uses_unsafe());
    assert!(wrap_rhs_unsafe.uses_unsafe());

    let unsafe_ord =
        GenExpr::ThreeWayCmp { lhs: Box::new(unsafe_u32()), rhs: Box::new(safe_u32(1)) };
    let safe_ord = GenExpr::Lit(MirValue::Ordering { value: OrderingKind::Equal });
    let match_ord_cases = [
        (false, safe_ord.clone(), safe_u32(1), safe_u32(2), safe_u32(3)),
        (true, unsafe_ord, safe_u32(1), safe_u32(2), safe_u32(3)),
        (true, safe_ord.clone(), unsafe_u32(), safe_u32(2), safe_u32(3)),
        (true, safe_ord.clone(), safe_u32(1), unsafe_u32(), safe_u32(3)),
        (true, safe_ord, safe_u32(1), safe_u32(2), unsafe_u32()),
    ];
    for (expected, scrutinee, less, equal, greater) in match_ord_cases {
        let e = GenExpr::MatchOrdering {
            scrutinee: Box::new(scrutinee),
            ty: GenType::Int(IntKind::U32),
            less: Box::new(less),
            equal: Box::new(equal),
            greater: Box::new(greater),
        };
        assert_eq!(e.uses_unsafe(), expected);
    }

    let match_int_cases = [
        (false, safe_u32(0), safe_u32(1), safe_u32(2)),
        (true, unsafe_u32(), safe_u32(1), safe_u32(2)),
        (true, safe_u32(0), unsafe_u32(), safe_u32(2)),
        (true, safe_u32(0), safe_u32(1), unsafe_u32()),
    ];
    for (expected, scrutinee, arm, otherwise) in match_int_cases {
        let e = GenExpr::MatchInt {
            scrutinee: Box::new(scrutinee),
            scrutinee_ty: IntKind::U32,
            ty: GenType::Int(IntKind::U32),
            arms: vec![(0, safe_u32(9)), (1, arm)],
            otherwise: Box::new(otherwise),
        };
        assert_eq!(e.uses_unsafe(), expected);
    }

    let safe_ch = GenExpr::Lit(MirValue::Char { scalar: u32::from(b'A') });
    let unsafe_ch = GenExpr::MatchInt {
        scrutinee: Box::new(unsafe_u32()),
        scrutinee_ty: IntKind::U32,
        ty: GenType::Char,
        arms: vec![],
        otherwise: Box::new(safe_ch.clone()),
    };
    let match_char_cases = [
        (false, safe_ch.clone(), safe_u32(1), safe_u32(2)),
        (true, unsafe_ch, safe_u32(1), safe_u32(2)),
        (true, safe_ch.clone(), unsafe_u32(), safe_u32(2)),
        (true, safe_ch, safe_u32(1), unsafe_u32()),
    ];
    for (expected, scrutinee, arm, otherwise) in match_char_cases {
        let e = GenExpr::MatchChar {
            scrutinee: Box::new(scrutinee),
            ty: GenType::Int(IntKind::U32),
            arms: vec![(u32::from(b'A'), safe_u32(9)), (u32::from(b'B'), arm)],
            otherwise: Box::new(otherwise),
        };
        assert_eq!(e.uses_unsafe(), expected);
    }
}

#[test]
fn stmt_node_count_and_uses_unsafe_cover_if_else_and_while_loop_branches() {
    let if_counted = GenStmt::IfElse {
        cond: safe_bool_3(),
        then_body: vec![GenStmt::Assign { local: 0, expr: safe_u32_3() }],
        else_body: vec![GenStmt::Assign { local: 0, expr: safe_u32_3() }],
    };
    assert_eq!(if_counted.node_count(), 12);

    let while_counted = GenStmt::WhileLoop {
        bound: 2,
        body: vec![GenStmt::Assign { local: 0, expr: safe_u32_3() }],
        break_cond: Some(safe_bool_3()),
        continue_cond: Some(safe_bool_3()),
    };
    assert_eq!(while_counted.node_count(), 11);

    let safe_assign = GenStmt::Assign { local: 0, expr: safe_u32(1) };
    let unsafe_assign = GenStmt::Assign { local: 0, expr: unsafe_u32() };
    let unsafe_cond =
        GenExpr::Cmp { op: GenCmpOp::Eq, lhs: Box::new(unsafe_u32()), rhs: Box::new(safe_u32(1)) };

    let if_cases = [
        (false, safe_bool(true), safe_assign.clone(), safe_assign.clone()),
        (true, unsafe_cond.clone(), safe_assign.clone(), safe_assign.clone()),
        (true, safe_bool(true), unsafe_assign.clone(), safe_assign.clone()),
        (true, safe_bool(true), safe_assign.clone(), unsafe_assign.clone()),
    ];
    for (expected, cond, then_s, else_s) in if_cases {
        let stmt = GenStmt::IfElse { cond, then_body: vec![then_s], else_body: vec![else_s] };
        assert_eq!(stmt.uses_unsafe(), expected);
    }

    let while_cases = [
        (false, safe_assign.clone(), Some(safe_bool(false)), Some(safe_bool(false))),
        (true, unsafe_assign, Some(safe_bool(false)), Some(safe_bool(false))),
        (true, safe_assign.clone(), Some(unsafe_cond.clone()), Some(safe_bool(false))),
        (true, safe_assign, Some(safe_bool(false)), Some(unsafe_cond)),
    ];
    for (expected, body_s, break_cond, continue_cond) in while_cases {
        let stmt = GenStmt::WhileLoop { bound: 1, body: vec![body_s], break_cond, continue_cond };
        assert_eq!(stmt.uses_unsafe(), expected);
    }
}

#[test]
fn render_fn_item_increments_loop_counter_across_sibling_while_loops() {
    let loop_stmt = |val| GenStmt::WhileLoop {
        bound: 2,
        body: vec![GenStmt::Assign { local: 0, expr: safe_u32(val) }],
        break_cond: None,
        continue_cond: None,
    };
    let if_stmt = GenStmt::IfElse {
        cond: safe_bool(true),
        then_body: vec![GenStmt::Assign { local: 0, expr: safe_u32(2) }],
        else_body: vec![GenStmt::Assign { local: 0, expr: safe_u32(3) }],
    };
    let prog = GenProgram {
        case_id: "sibling_loops".into(),
        fn_name: "sibling_loops_fn".into(),
        master_seed: 1,
        case_index: 0,
        category: GenCategory::SafeAdmitted,
        is_unsafe: false,
        params: vec![
            GenParam {
                ty: GenType::Int(IntKind::U32),
                value: MirValue::Int { int_kind: IntKind::U32, bits: 0 },
            },
            GenParam {
                ty: GenType::Int(IntKind::U32),
                value: MirValue::Int { int_kind: IntKind::U32, bits: 1 },
            },
        ],
        locals: vec![
            GenLocal { ty: GenType::Int(IntKind::U32), init: safe_u32_3() },
            GenLocal { ty: GenType::Int(IntKind::U32), init: safe_u32_3() },
        ],
        body: vec![loop_stmt(1), if_stmt, loop_stmt(4)],
        ret_ty: GenType::Int(IntKind::U32),
        ret_expr: safe_u32_3(),
        fuel: 100,
    };
    assert_eq!(prog.node_count(), 25);
    let rendered = prog.render_fn_item();
    assert!(rendered.contains("let mut __loop_i_0: u32 = 0u32;"), "{rendered}");
    assert!(rendered.contains("while __loop_i_0 < 2u32 {"), "{rendered}");
    assert!(rendered.contains("let mut __loop_i_1: u32 = 0u32;"), "{rendered}");
    assert!(rendered.contains("while __loop_i_1 < 2u32 {"), "{rendered}");
    assert!(rendered.contains("\n        v0 = 1u32;\n"), "{rendered}");
    assert!(rendered.contains("\n        v0 = 2u32;\n"), "{rendered}");
    assert!(rendered.contains("\n        v0 = 3u32;\n"), "{rendered}");
}
