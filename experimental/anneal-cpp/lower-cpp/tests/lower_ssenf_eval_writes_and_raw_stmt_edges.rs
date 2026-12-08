// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for SSENF escaping, written-variable collection, glvalue
//! root traversal, footprint tracking, and unsequenced-side-effect checks.

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, HashMap, HashSet};

use anneal_lower_cpp::{
    raw::{ArithOp, BinaryOp, CastKind, RawExpr, RawExprKind, RawStmt, RawType, UnaryOp},
    ssenf::{
        collect_escaped, collect_escaped_with_ref_fields, collect_glvalue_root_vars,
        collect_written_vars_expr, collect_written_vars_stmt, Ssenf,
    },
    LowerError,
};

fn int_ty() -> RawType {
    RawType::Int { bits: 32, signed: true, is_char_like: false }
}

fn make_expr(is_lvalue: bool, kind: RawExprKind) -> RawExpr {
    RawExpr { ty: int_ty(), is_lvalue, is_const: false, kind }
}

fn make_int(value: i128) -> RawExpr {
    make_expr(false, RawExprKind::IntLit { value })
}

fn make_var(var_id: u32) -> RawExpr {
    make_expr(
        true,
        RawExprKind::VarRef { var_id, is_param: false, param_idx: None, is_ref_binding: false },
    )
}

fn make_ref_var(var_id: u32) -> RawExpr {
    make_expr(
        true,
        RawExprKind::VarRef { var_id, is_param: false, param_idx: None, is_ref_binding: true },
    )
}

fn make_cast(is_lvalue: bool, kind: CastKind, sub: RawExpr) -> RawExpr {
    make_expr(is_lvalue, RawExprKind::Cast { kind, sub: Box::new(sub) })
}

fn make_rvalue_read(sub: RawExpr) -> RawExpr {
    make_cast(false, CastKind::LvalueToRvalue, sub)
}

fn make_unary(is_lvalue: bool, op: UnaryOp, sub: RawExpr) -> RawExpr {
    make_expr(is_lvalue, RawExprKind::Unary { op, sub: Box::new(sub) })
}

fn make_binary(is_lvalue: bool, op: BinaryOp, lhs: RawExpr, rhs: RawExpr) -> RawExpr {
    make_expr(
        is_lvalue,
        RawExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), compute_tys: None },
    )
}

fn make_assign(lhs: RawExpr, rhs: RawExpr, is_lvalue: bool) -> RawExpr {
    make_binary(is_lvalue, BinaryOp::Assign, lhs, rhs)
}

fn make_cond(is_lvalue: bool, cond: RawExpr, then_expr: RawExpr, else_expr: RawExpr) -> RawExpr {
    make_expr(
        is_lvalue,
        RawExprKind::Conditional {
            cond: Box::new(cond),
            then_expr: Box::new(then_expr),
            else_expr: Box::new(else_expr),
        },
    )
}

fn make_array_subscript(var_id: u32, idx: RawExpr) -> RawExpr {
    let decay = make_cast(false, CastKind::ArrayToPointerDecay, make_var(var_id));
    make_expr(true, RawExprKind::ArraySubscript { base: Box::new(decay), idx: Box::new(idx) })
}

fn make_member(base: RawExpr, is_arrow: bool, record_id: &str, field_idx: u32) -> RawExpr {
    make_expr(
        true,
        RawExprKind::Member {
            base: Box::new(base),
            is_arrow,
            field_name: "f".into(),
            record_id: record_id.into(),
            field_idx,
            is_bitfield: false,
        },
    )
}

fn make_call(
    implicit_object: Option<RawExpr>,
    args: Vec<RawExpr>,
    param_is_ref: Vec<bool>,
    trivial_assign: bool,
) -> RawExpr {
    make_expr(
        trivial_assign,
        RawExprKind::Call {
            callee_symbol: Some("fn_sym".into()),
            args,
            is_indirect: false,
            is_builtin: false,
            implicit_object: implicit_object.map(Box::new),
            implicit_object_is_ptr: false,
            is_virtual: false,
            param_is_ref,
            returns_ref: trivial_assign,
            trivial_assign,
            is_variadic: false,
            fixed_param_count: None,
            vtable_slot: None,
        },
    )
}

fn make_construct(
    args: Vec<RawExpr>,
    param_is_ref: Vec<bool>,
    is_trivial: bool,
    is_copy_or_move: bool,
) -> RawExpr {
    RawExpr {
        ty: RawType::Record { id: "S".into() },
        is_lvalue: false,
        is_const: false,
        kind: RawExprKind::Construct {
            ctor_symbol: "S::S".into(),
            record_id: "S".into(),
            args,
            param_is_ref,
            is_trivial,
            is_copy_or_move,
            is_default: false,
            zero_init: false,
            is_array_construct: false,
            is_complete: true,
        },
    }
}

fn make_init_list(record_id: &str, inits: Vec<RawExpr>, is_transparent: bool) -> RawExpr {
    RawExpr {
        ty: RawType::Record { id: record_id.into() },
        is_lvalue: false,
        is_const: false,
        kind: RawExprKind::InitList {
            inits,
            is_transparent,
            has_union_field: false,
            array_filler: None,
        },
    }
}

fn make_decl(var_id: u32, init: Option<RawExpr>) -> RawStmt {
    RawStmt::Decl {
        var_id,
        name: "v".into(),
        ty: int_ty(),
        init,
        is_const: false,
        is_ref: false,
        dtor_symbol: None,
        is_nrvo: false,
        is_static_const: false,
    }
}

fn assert_unsequenced(ssenf: &Ssenf<'_>, expr: &RawExpr, needle: &str) {
    let err = ssenf
        .check_full_expr(expr)
        .expect_err(&format!("expected UnsequencedSideEffects `{needle}`"));
    match err {
        LowerError::UnsequencedSideEffects { detail } => {
            assert!(detail.contains(needle), "`{detail}` did not contain `{needle}`");
        }
        other => panic!("expected UnsequencedSideEffects `{needle}`, got {other:?}"),
    }
}

#[test]
fn test_collect_escaped_and_glvalue_root_vars_edges() {
    let sub_expr = make_array_subscript(1, make_unary(false, UnaryOp::AddrOf, make_var(2)));
    let lval_cond = make_cond(true, make_rvalue_read(make_var(10)), make_var(3), make_var(4));
    let init_ref = make_init_list("RefPair", vec![make_var(5), make_var(6)], false);
    let call_esc =
        make_call(Some(make_var(7)), vec![make_var(8), make_var(9)], vec![true, false], false);
    let ctor_esc =
        make_construct(vec![make_var(11), make_var(12)], vec![false, true], false, false);

    let root = make_init_list("Top", vec![sub_expr, lval_cond, init_ref, call_esc, ctor_esc], true);
    let mut no_ref_escaped = HashSet::new();
    collect_escaped(&root, &mut no_ref_escaped);
    assert_eq!(no_ref_escaped, HashSet::from([2, 3, 4, 7, 8, 12]));

    let ref_map = HashMap::from([("RefPair".into(), vec![true, false])]);
    let mut with_ref_escaped = HashSet::new();
    collect_escaped_with_ref_fields(&root, &ref_map, &mut with_ref_escaped);
    assert_eq!(with_ref_escaped, HashSet::from([2, 3, 4, 5, 7, 8, 12]));

    // Glvalue root walk across wrappers, casts, arrows, commas, and assign.
    let mut roots = HashSet::new();
    for g in [
        make_ref_var(1),
        make_var(2),
        make_cast(
            true,
            CastKind::DerivedToBase { offset_bytes: 0 },
            make_member(
                make_cast(true, CastKind::UserDefinedConversion, make_var(3)),
                false,
                "D",
                0,
            ),
        ),
        make_member(make_var(4), true, "P", 0),
        make_array_subscript(5, make_int(0)),
        make_binary(true, BinaryOp::CompoundAssign(ArithOp::Add), make_var(6), make_int(1)),
        make_binary(true, BinaryOp::Comma, make_var(99), make_var(7)),
        make_unary(true, UnaryOp::PreInc, make_var(8)),
        make_call(Some(make_var(9)), vec![], vec![], true),
    ] {
        collect_glvalue_root_vars(&g, &mut roots);
    }
    assert_eq!(roots, HashSet::from([2, 3, 5, 6, 7, 8, 9]));
}

#[test]
fn test_collect_written_vars_expr_and_stmt_edges() {
    let mut expr_writes = HashSet::new();
    let compound = make_binary(
        false,
        BinaryOp::Comma,
        make_assign(
            make_cast(true, CastKind::Noop, make_member(make_var(1), false, "S", 0)),
            make_int(0),
            false,
        ),
        make_assign(
            make_binary(
                true,
                BinaryOp::Comma,
                make_var(99),
                make_cond(true, make_int(1), make_var(3), make_var(4)),
            ),
            make_int(0),
            false,
        ),
    );
    let arrow_assign = make_assign(make_member(make_var(2), true, "S", 0), make_int(1), false);
    let ref_assign = make_assign(make_ref_var(9), make_int(1), false);
    let post_dec = make_unary(false, UnaryOp::PostDec, make_array_subscript(5, make_int(0)));
    let trivial_call = make_call(Some(make_var(6)), vec![], vec![], true);
    for e in [compound, arrow_assign, ref_assign, post_dec, trivial_call] {
        collect_written_vars_expr(&e, &mut expr_writes);
    }
    assert_eq!(expr_writes, HashSet::from([1, 3, 4, 5, 6]));

    let write_var = |v| make_assign(make_var(v), make_int(1), false);
    let stmt = RawStmt::Compound(vec![
        RawStmt::DeclGroup(vec![make_decl(20, Some(write_var(1))), make_decl(21, None)]),
        RawStmt::DoWhile { body: Box::new(RawStmt::Expr(write_var(2))), cond: write_var(3) },
        RawStmt::For {
            init: Some(Box::new(RawStmt::Expr(write_var(4)))),
            cond: Some(write_var(5)),
            inc: Some(write_var(6)),
            body: Box::new(RawStmt::Expr(write_var(7))),
        },
        RawStmt::Switch {
            cond: write_var(8),
            body: Box::new(RawStmt::Compound(vec![
                RawStmt::Case {
                    value: 0,
                    sub: Box::new(RawStmt::Label {
                        label: "L".into(),
                        sub: Box::new(RawStmt::Expr(write_var(9))),
                    }),
                },
                RawStmt::Default { sub: Box::new(RawStmt::Return(Some(write_var(10)))) },
                RawStmt::Break,
                RawStmt::Continue,
                RawStmt::Goto { label: "L".into() },
                RawStmt::Null,
            ])),
        },
    ]);
    let mut stmt_writes = HashSet::new();
    collect_written_vars_stmt(&stmt, &mut stmt_writes);
    assert_eq!(stmt_writes, (1..=10).collect::<HashSet<u32>>());
}

#[test]
fn test_ssenf_footprints_conflicts_and_check_store_edges() {
    let escaped = HashSet::from([1, 10]);
    let ref_fields = HashMap::from([("Box".into(), HashSet::from([0]))]);
    let ssenf = Ssenf::new(&escaped).with_ref_fields(&ref_fields);
    let eval_fp = |e: RawExpr| ssenf.check_full_expr(&e).expect("valid expression footprint");

    let fp_unesc = eval_fp(make_rvalue_read(make_var(2)));
    assert_eq!((fp_unesc.reads, fp_unesc.mem_reads), (BTreeSet::from([2]), false));
    let fp_esc = eval_fp(make_rvalue_read(make_var(1)));
    assert_eq!((fp_esc.reads, fp_esc.mem_reads), (BTreeSet::from([1]), true));

    // Non-ref Member forwards Loc::Var(#3); ref_field Member reads #3 -> Mem.
    let fp_plain = eval_fp(make_rvalue_read(make_member(make_var(3), false, "Box", 1)));
    assert_eq!((fp_plain.reads, fp_plain.mem_reads), (BTreeSet::from([3]), false));
    let fp_ref = eval_fp(make_rvalue_read(make_member(make_var(3), false, "Box", 0)));
    assert_eq!((fp_ref.reads, fp_ref.mem_reads), (BTreeSet::from([3]), true));

    // Unescaped array stays Loc::Var(#4); escaped array (#10) -> Mem.
    assert!(!eval_fp(make_rvalue_read(make_array_subscript(4, make_int(0)))).mem_reads);
    assert!(eval_fp(make_rvalue_read(make_array_subscript(10, make_int(0)))).mem_reads);

    let fp_lval = eval_fp(make_rvalue_read(make_assign(make_var(5), make_int(1), true)));
    assert_eq!((fp_lval.writes, fp_lval.mem_reads), (BTreeSet::from([5]), false));

    let w_v2 = make_assign(make_var(2), make_int(1), false);
    let r_v2 = make_rvalue_read(make_var(2));
    let deref = |v| make_unary(true, UnaryOp::Deref, make_rvalue_read(make_var(v)));
    let w_mem = make_assign(deref(20), make_int(1), false);
    let r_mem = make_rvalue_read(deref(21));
    let w_esc1 = make_assign(make_var(1), make_int(7), false);
    let add = |a, b| make_binary(false, BinaryOp::Add, a, b);

    // Symmetric sibling conflict cases and check_store rejections.
    for (expr, needle) in [
        (add(w_v2.clone(), w_v2.clone()), "both operands write variable #2"),
        (add(w_v2.clone(), r_v2.clone()), "one operand writes variable #2"),
        (add(r_v2, w_v2), "one operand writes variable #2"),
        (add(w_mem.clone(), w_mem.clone()), "both operands write memory or call"),
        (add(w_mem.clone(), r_mem.clone()), "writes memory or calls while the other reads"),
        (add(r_mem, w_mem.clone()), "writes memory or calls while the other reads"),
        (make_assign(make_var(1), w_mem, false), "store to address-taken variable #1"),
        (make_assign(deref(20), w_esc1, false), "memory store is unsequenced with another memory"),
    ] {
        assert_unsequenced(&ssenf, &expr, needle);
    }
}

#[test]
fn test_ssenf_value_ops_temporaries_construct_and_sequencing_edges() {
    let escaped = HashSet::new();
    let ssenf = Ssenf::new(&escaped);

    let bind_tmp = make_expr(
        false,
        RawExprKind::BindTemporary { sub: Box::new(make_int(1)), dtor_symbol: "Tmp::~Tmp".into() },
    );
    let fp_tmp = ssenf.check_full_expr(&bind_tmp).expect("bind_temporary");
    assert_eq!((fp_tmp.calls, fp_tmp.mem_reads), (1, true));

    let bitcast = make_expr(
        false,
        RawExprKind::BuiltinBitCast { sub: Box::new(make_var(1)), from_ty: int_ty() },
    );
    assert_eq!(ssenf.check_full_expr(&bitcast).expect("bitcast").reads, BTreeSet::from([1]));

    let trivial_copy = make_construct(vec![make_var(2)], vec![false], true, true);
    let fp_copy = ssenf.check_full_expr(&trivial_copy).expect("trivial copy");
    assert_eq!((fp_copy.reads, fp_copy.calls, fp_copy.mem_reads), (BTreeSet::from([2]), 0, false));

    let nontrivial_ref_ctor = make_construct(vec![make_var(4)], vec![true], false, false);
    let fp_nt = ssenf.check_full_expr(&nontrivial_ref_ctor).expect("nontrivial ref ctor");
    assert_eq!((fp_nt.reads, fp_nt.calls, fp_nt.mem_reads), (BTreeSet::from([4]), 1, true));

    // Sequenced operators permit write + read of #3; InitList rejects them.
    let w3 = make_assign(make_var(3), make_int(1), false);
    let r3 = make_rvalue_read(make_var(3));
    for seq_op in [BinaryOp::LogAnd, BinaryOp::LogOr, BinaryOp::Comma] {
        let e = make_binary(false, seq_op, w3.clone(), r3.clone());
        ssenf.check_full_expr(&e).expect("sequenced binary operator accepts write+read");
    }
    let bad_init = make_init_list("Pair", vec![w3, r3], false);
    assert_unsequenced(&ssenf, &bad_init, "initializer list:");
}
