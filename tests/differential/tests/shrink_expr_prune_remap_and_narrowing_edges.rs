// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Integration tests for `anneal_differential_tests::shrink` covering match
//! `otherwise` arm shrinking, statement expression simplification
//! (`MoveReinit`, `IfElse` `else_body`, `WhileLoop` `continue_cond`), dead
//! local/param pruning and index remapping, `is_unsafe` minimization,
//! multi-param scan budget cutoff, and scalar/char narrowing candidates.

use anneal_differential_tests::{
    r#gen::{
        GenArithOp, GenBoolBinOp, GenCategory, GenEnumKind, GenExpr, GenLocal, GenParam,
        GenProgram, GenStmt, GenSysrootNumOp, GenType,
    },
    shrink::{ShrinkConfig, ShrinkTrace, shrink_program},
    verdict::{IntKind, MirValue},
};

const I32_T: GenType = GenType::Int(IntKind::I32);
const U32_T: GenType = GenType::Int(IntKind::U32);

fn mv_i(k: IntKind, bits: u128) -> MirValue {
    MirValue::Int { int_kind: k, bits }
}

fn lit_i(k: IntKind, bits: u128) -> GenExpr {
    GenExpr::Lit(mv_i(k, bits))
}

fn lit_b(value: bool) -> GenExpr {
    GenExpr::Lit(MirValue::Bool { value })
}

fn param_i(k: IntKind, bits: u128) -> GenParam {
    GenParam { ty: GenType::Int(k), value: mv_i(k, bits) }
}

fn assign(local: usize, expr: GenExpr) -> GenStmt {
    GenStmt::Assign { local, expr }
}

fn bx<T>(v: T) -> Box<T> {
    Box::new(v)
}

fn add(ty: IntKind, lhs: GenExpr, rhs: GenExpr) -> GenExpr {
    GenExpr::BinArith { op: GenArithOp::Add, ty, lhs: bx(lhs), rhs: bx(rhs) }
}

fn add_i32(a: u128, b: u128) -> GenExpr {
    add(IntKind::I32, lit_i(IntKind::I32, a), lit_i(IntKind::I32, b))
}

fn prog(
    ps: Vec<GenParam>,
    ls: Vec<GenLocal>,
    body: Vec<GenStmt>,
    ty: GenType,
    ret: GenExpr,
) -> GenProgram {
    GenProgram {
        case_id: "shrink_edge".to_owned(),
        fn_name: "shrink_edge".to_owned(),
        master_seed: 1,
        case_index: 0,
        category: GenCategory::BoundaryEdgeCase,
        is_unsafe: false,
        params: ps,
        locals: ls,
        body,
        ret_ty: ty,
        ret_expr: ret,
        fuel: 200,
    }
}

fn prog_ls(ls: Vec<GenLocal>, body: Vec<GenStmt>, ret: GenExpr) -> GenProgram {
    prog(vec![], ls, body, I32_T, ret)
}

fn prog_ps(ps: Vec<GenParam>, ty: GenType, ret: GenExpr) -> GenProgram {
    prog(ps, vec![], vec![], ty, ret)
}

fn shrink_steps(
    p: &GenProgram,
    steps: usize,
    pred: impl FnMut(&GenProgram) -> bool,
) -> (GenProgram, ShrinkTrace) {
    shrink_program(p, &ShrinkConfig { max_steps: steps, max_duration_secs: 30 }, pred)
}

fn shrink_param(param: GenParam, mut pred: impl FnMut(&GenProgram) -> bool) -> MirValue {
    let p = prog_ps(vec![param.clone()], param.ty, GenExpr::Param(0));
    let (min_p, tr) = shrink_steps(&p, 256, |c| matches!(c.ret_expr, GenExpr::Param(0)) && pred(c));
    assert!(tr.converged_1_minimal, "expected convergence: {tr:#?}");
    min_p.params[0].value.clone()
}

#[test]
fn match_int_and_char_otherwise_arms_shrink_and_halt_on_exhausted_budget() {
    let oth = add_i32(10, 20);
    let check_oth = |p: &GenProgram, steps, arm_bin: bool, exp: &GenExpr, ok: bool| {
        let (out, tr) = shrink_steps(p, steps, |cand| {
            let (arms, arm0) = match &cand.ret_expr {
                GenExpr::MatchInt { arms, .. } => (arms.len(), arms.first().map(|a| &a.1)),
                GenExpr::MatchChar { arms, .. } => (arms.len(), arms.first().map(|a| &a.1)),
                _ => (0, None),
            };
            arms == 1 && (!arm_bin || matches!(arm0, Some(GenExpr::BinArith { .. })))
        });
        assert_eq!((tr.converged_1_minimal, tr.oracle_runs <= steps), (ok, true));
        let got = match &out.ret_expr {
            GenExpr::MatchInt { otherwise, .. } | GenExpr::MatchChar { otherwise, .. } => otherwise,
            _ => panic!("expected MatchInt or MatchChar"),
        };
        assert_eq!(**got, *exp);
    };
    let p_int = prog_ls(
        vec![],
        vec![],
        GenExpr::MatchInt {
            scrutinee: bx(lit_i(IntKind::U32, 0)),
            scrutinee_ty: IntKind::U32,
            ty: I32_T,
            arms: vec![(0, add_i32(5, 6))],
            otherwise: bx(oth.clone()),
        },
    );
    check_oth(&p_int, 128, false, &lit_i(IntKind::I32, 0), true);
    check_oth(&p_int, 9, true, &oth, false);
    let p_char = prog_ls(
        vec![],
        vec![],
        GenExpr::MatchChar {
            scrutinee: bx(GenExpr::Lit(MirValue::Char { scalar: 0 })),
            ty: I32_T,
            arms: vec![(u32::from(b'A'), add_i32(5, 6))],
            otherwise: bx(oth.clone()),
        },
    );
    check_oth(&p_char, 128, false, &lit_i(IntKind::I32, 0), true);
    check_oth(&p_char, 9, true, &oth, false);
}

#[test]
fn stmt_expr_shrinking_covers_move_reinit_else_body_and_continue_cond() {
    let ek = GenEnumKind::SignedTag;
    let move_prog = prog(
        vec![GenParam { ty: GenType::Enum(ek), value: ek.mir_value(1) }],
        vec![GenLocal { ty: GenType::Enum(ek), init: GenExpr::Lit(ek.mir_value(0)) }],
        vec![GenStmt::MoveReinit {
            local: 0,
            expr: GenExpr::MatchEnum {
                param_idx: 0,
                enum_kind: ek,
                ty: GenType::Enum(ek),
                arms: [3, 2, 1, 1].into_iter().map(|i| GenExpr::Lit(ek.mir_value(i))).collect(),
            },
        }],
        I32_T,
        lit_i(IntKind::I32, 0),
    );
    let (min_m, tr_m) =
        shrink_steps(&move_prog, 64, |p| matches!(p.body.as_slice(), [GenStmt::MoveReinit { .. }]));
    assert!(tr_m.converged_1_minimal && min_m.params.is_empty());
    assert_eq!(min_m.body, [GenStmt::MoveReinit { local: 0, expr: GenExpr::Lit(ek.mir_value(0)) }]);

    let else_expr = add_i32(7, 8);
    let if_prog = prog_ls(
        vec![GenLocal { ty: I32_T, init: lit_i(IntKind::I32, 0) }],
        vec![GenStmt::IfElse {
            cond: lit_b(false),
            then_body: vec![assign(0, add_i32(3, 4))],
            else_body: vec![assign(0, else_expr.clone())],
        }],
        lit_i(IntKind::I32, 0),
    );
    let (min_if, tr_if) = shrink_steps(
        &if_prog,
        128,
        |p| matches!(p.body.as_slice(), [GenStmt::IfElse { else_body: eb, .. }] if !eb.is_empty()),
    );
    assert!(tr_if.converged_1_minimal);
    let GenStmt::IfElse { else_body, .. } = &min_if.body[0] else { panic!("IfElse") };
    assert_eq!(*else_body, [assign(0, lit_i(IntKind::I32, 0))]);

    let (halt_if, h_if_tr) = shrink_steps(&if_prog, 7, |p| {
        matches!(p.body.as_slice(), [GenStmt::IfElse { then_body, else_body, .. }]
            if !else_body.is_empty() && matches!(then_body.as_slice(),
                [GenStmt::Assign { expr: GenExpr::BinArith { .. }, .. }]))
    });
    assert!(!h_if_tr.converged_1_minimal && h_if_tr.oracle_runs <= 7);
    let GenStmt::IfElse { else_body: h_else, .. } = &halt_if.body[0] else { panic!("IfElse") };
    assert_eq!(*h_else, [assign(0, else_expr)]);

    let or_cond =
        GenExpr::BoolLogic { op: GenBoolBinOp::Or, lhs: bx(lit_b(true)), rhs: bx(lit_b(false)) };
    let loop_prog = prog_ls(
        vec![],
        vec![GenStmt::WhileLoop {
            bound: 0,
            body: vec![],
            break_cond: None,
            continue_cond: Some(or_cond),
        }],
        lit_i(IntKind::I32, 0),
    );
    let (min_lp, tr_lp) = shrink_steps(&loop_prog, 64, |p| {
        matches!(p.body.as_slice(), [GenStmt::WhileLoop { continue_cond: Some(_), .. }])
    });
    assert!(tr_lp.converged_1_minimal);
    assert!(matches!(min_lp.body.as_slice(),
        [GenStmt::WhileLoop { continue_cond: Some(c), .. }] if *c == lit_b(false)));
}

#[test]
fn unused_pruning_clears_unsafe_when_safe_and_remaps_local_and_param_indices() {
    let mut cleared = prog_ls(vec![], vec![GenStmt::HintUnreachable], lit_i(IntKind::I32, 0));
    cleared.is_unsafe = true;
    let (min_c, tr_c) = shrink_steps(&cleared, 256, |p| p.ret_expr == lit_i(IntKind::I32, 0));
    assert!(tr_c.converged_1_minimal && min_c.body.is_empty());
    assert!(!min_c.is_unsafe && !min_c.needs_unsafe());
    let mut unchk = prog_ls(
        vec![],
        vec![],
        GenExpr::SysrootNum {
            op: GenSysrootNumOp::UncheckedAdd,
            ty: IntKind::I32,
            lhs: bx(lit_i(IntKind::I32, 1)),
            rhs: bx(lit_i(IntKind::I32, 1)),
            guarded: false,
        },
    );
    unchk.is_unsafe = true;
    for unsafe_prog in [&cleared, &unchk] {
        let (min_u, tr_u) = shrink_steps(unsafe_prog, 256, GenProgram::has_syntactic_unsafe);
        assert!(tr_u.converged_1_minimal && min_u.is_unsafe);
    }
    let local_prog = prog_ls(
        vec![
            GenLocal { ty: GenType::Bool, init: lit_b(false) },
            GenLocal { ty: I32_T, init: lit_i(IntKind::I32, 0) },
            GenLocal { ty: U32_T, init: lit_i(IntKind::U32, 0) },
        ],
        vec![assign(1, lit_i(IntKind::I32, 1)), assign(2, lit_i(IntKind::U32, 1))],
        GenExpr::Local(1),
    );
    let has_a = |p: &GenProgram, k: IntKind| {
        p.body.iter().any(|s| {
            matches!(s, GenStmt::Assign { local, expr }
                if *expr == lit_i(k, 1)
                    && p.locals.get(*local).is_some_and(|l| l.ty == GenType::Int(k)))
        })
    };
    let (min_l, tr_l) = shrink_steps(&local_prog, 256, |p| {
        let ret_i32 = matches!(
            p.ret_expr,
            GenExpr::Local(i) if p.locals.get(i).is_some_and(|l| l.ty == I32_T)
        );
        has_a(p, IntKind::I32) && has_a(p, IntKind::U32) && ret_i32
    });
    assert!(tr_l.converged_1_minimal && min_l.locals.len() == 2);
    assert_eq!((min_l.locals[0].ty, min_l.locals[1].ty), (I32_T, U32_T));
    assert_eq!(min_l.body, [assign(0, lit_i(IntKind::I32, 1)), assign(1, lit_i(IntKind::U32, 1))]);
    assert_eq!(min_l.ret_expr, GenExpr::Local(0));
    let cast_p =
        |idx| GenExpr::Cast { expr: bx(GenExpr::Param(idx)), src_ty: U32_T, dst_ty: I32_T };
    let param_prog = prog_ps(
        vec![
            GenParam { ty: GenType::Bool, value: MirValue::Bool { value: false } },
            param_i(IntKind::I32, 0),
            param_i(IntKind::U32, 0),
        ],
        I32_T,
        add(IntKind::I32, GenExpr::Param(1), cast_p(2)),
    );
    let (min_p, tr_p) = shrink_steps(&param_prog, 256, |p| {
        matches!(&p.ret_expr, GenExpr::BinArith { lhs, rhs, .. }
            if matches!(lhs.as_ref(), GenExpr::Param(i1)
                if p.params.get(*i1).is_some_and(|pa| pa.ty == I32_T))
                && matches!(rhs.as_ref(), GenExpr::Cast { expr, .. }
                    if matches!(expr.as_ref(), GenExpr::Param(i2)
                        if p.params.get(*i2).is_some_and(|pa| pa.ty == U32_T))))
    });
    assert!(tr_p.converged_1_minimal && min_p.params.len() == 2);
    assert_eq!((min_p.params[0].ty, min_p.params[1].ty), (I32_T, U32_T));
    assert_eq!(min_p.ret_expr, add(IntKind::I32, GenExpr::Param(0), cast_p(1)));
}

#[test]
fn param_narrowing_completes_all_params_and_stops_on_mid_scan_budget_exhaustion() {
    let two_prog = prog_ps(
        vec![param_i(IntKind::U32, 100), param_i(IntKind::U32, 200)],
        U32_T,
        add(IntKind::U32, GenExpr::Param(0), GenExpr::Param(1)),
    );
    let u32_ge = |p: &GenProgram, min: u128| {
        p.params.iter().all(
            |pa| matches!(pa.value, MirValue::Int { int_kind: IntKind::U32, bits } if bits >= min),
        )
    };
    let (min_two, tr_two) = shrink_steps(&two_prog, 256, |p| {
        p.ret_expr == add(IntKind::U32, GenExpr::Param(0), GenExpr::Param(1)) && u32_ge(p, 10)
    });
    assert!(tr_two.converged_1_minimal);
    assert_eq!([&min_two.params[0].value, &min_two.params[1].value], [&mv_i(IntKind::U32, 10); 2]);

    let sum12 = add(IntKind::U32, GenExpr::Param(1), GenExpr::Param(2));
    let p3_expr = add(IntKind::U32, GenExpr::Param(0), sum12);
    let p3 = prog_ps(
        vec![param_i(IntKind::U32, 1000), param_i(IntKind::U32, 2000), param_i(IntKind::U32, 3000)],
        U32_T,
        p3_expr.clone(),
    );
    let (min_p3, trace) = shrink_steps(&p3, 52, |p| p.ret_expr == p3_expr && u32_ge(p, 500));
    assert!(!trace.converged_1_minimal);
    assert_eq!(min_p3.params[0].value, mv_i(IntKind::U32, 500));
    assert_eq!(min_p3.params[2].value, mv_i(IntKind::U32, 3000));
}

#[test]
fn int_narrowing_hits_sparse_pow2_highest_pow2_byte_mask_dyadic_and_signed_targets() {
    // Sparse pow2 (16), shifted highest_pow2 (32768), byte_mask (0xFFFF), and
    // dyadic (8192*4 + ((5*4) >> 3) = 32770) starting from 0x1_0005.
    for target in [16, 32768, 0xFFFF, 32770] {
        assert_eq!(
            shrink_param(param_i(IntKind::U32, 0x1_0005), |p| {
                matches!(p.params[0].value, MirValue::Int { int_kind: IntKind::U32, bits }
                    if bits == 0x1_0005 || bits == target)
            }),
            mv_i(IntKind::U32, target)
        );
    }
    for start in [i64::MAX as u128, 1000] {
        assert_eq!(
            shrink_param(param_i(IntKind::I64, start), |p| {
                matches!(p.params[0].value, MirValue::Int { int_kind: IntKind::I64, bits }
                    if IntKind::I64.to_signed_i128(bits) >= 16)
            }),
            mv_i(IntKind::I64, 16)
        );
    }
    assert_eq!(
        shrink_param(param_i(IntKind::U128, 1u128 << 100), |p| {
            matches!(p.params[0].value, MirValue::Int { int_kind: IntKind::U128, bits }
                if bits == (1u128 << 100) || bits == (1u128 << 96))
        }),
        mv_i(IntKind::U128, 1u128 << 96)
    );
}

#[test]
fn char_narrowing_steps_down_handles_char_max_and_avoids_duplicate_or_higher_rank() {
    let char_p =
        |ch: char| GenParam { ty: GenType::Char, value: MirValue::Char { scalar: u32::from(ch) } };
    for (start, min_sc) in [('D', u32::from(b'B')), ('\u{10FFFF}', 0x10_FFFE), ('\u{E000}', 0xD7FF)]
    {
        assert_eq!(
            shrink_param(char_p(start), |p| {
                matches!(p.params[0].value, MirValue::Char { scalar } if scalar >= min_sc)
            }),
            MirValue::Char { scalar: min_sc }
        );
    }

    // For '\u{2}', `scalar / 2` and `scalar - 1` both yield 1; deduplication
    // avoids evaluating `\u{1}` twice.
    let p_two = prog_ps(vec![char_p('\u{2}')], I32_T, lit_i(IntKind::I32, 0));
    let (min_two, tr_two) = shrink_steps(&p_two, 256, |p| {
        p.params.first().is_some_and(|pa| pa.value == MirValue::Char { scalar: 2 })
    });
    assert!(tr_two.converged_1_minimal && tr_two.cache_hits == 0);
    assert_eq!(min_two.params[0].value, MirValue::Char { scalar: 2 });

    // For '\u{1}', 'A' has lower rank (tier 0) and is rejected by predicate,
    // while '\u{0}' has lowest rank and no higher-rank candidate is proposed.
    for sc in [1u32, 0] {
        assert_eq!(
            shrink_param(char_p(char::from_u32(sc).expect("scalar")), |p| {
                p.params[0].value == MirValue::Char { scalar: sc }
            }),
            MirValue::Char { scalar: sc }
        );
    }
}
