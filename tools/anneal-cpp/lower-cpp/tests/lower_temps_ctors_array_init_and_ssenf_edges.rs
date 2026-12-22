// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `lower` records, constructors, `InitList`/`ArrayInit`,
//! hoisted `static const` locals, reference binding, and `Ssenf` lvalues.

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, HashMap, HashSet};

use anneal_lower_cpp::{
    ir::{Expr, Stmt, Terminator, Ty},
    lower::{lower_bundle, Options},
    raw::{
        parse_bundle, ArithOp, BinaryOp, CastKind, RawBundle, RawExpr, RawExprKind, RawStmt,
        RawType, UnaryOp,
    },
    ssenf::Ssenf,
    LowerError,
};

const I32_TY: RawType = RawType::Int { bits: 32, signed: true, is_char_like: false };
const U32_TY: RawType = RawType::Int { bits: 32, signed: false, is_char_like: false };
const I8_TY: RawType = RawType::Int { bits: 8, signed: true, is_char_like: false };
const I64_TY: RawType = RawType::Int { bits: 64, signed: true, is_char_like: false };
const BOOL_TY: RawType = RawType::Bool;
const MAL: &str = "Malformed";
const UNS: &str = "UnsupportedConstruct";

const BASE_JSON: &str = r#"{"schema_version":1,"tu_main_file":"e.cpp",
"target_triple":"x86_64-unknown-linux-gnu","lang_policy":{"is_cplusplus":true,
"lang_standard":"c++20","pointer_width_bits":64,"char_is_signed":true,"strict_aliasing":true,
"signed_overflow":"iso_ub","exceptions_enabled":false,"fast_math":false,"little_endian":true},
"records":[{"id":"Pair","is_union":false,"size_bytes":8,"align_bytes":4,"fields":[
{"name":"x","offset_bits":0,"ty":{"kind":"int","bits":32,"signed":true},"is_const":false},
{"name":"y","offset_bits":32,"ty":{"kind":"int","bits":32,"signed":true},"is_const":false}]},
{"id":"PaddedRec","is_union":false,"size_bytes":8,"align_bytes":4,"fields":[
{"name":"tag","offset_bits":0,"ty":{"kind":"int","bits":8,"signed":true},"is_const":false},
{"name":"val","offset_bits":32,"ty":{"kind":"int","bits":32,"signed":true},"is_const":false}]},
{"id":"BitRec","is_union":false,"size_bytes":8,"align_bytes":4,"fields":[
{"name":"low","offset_bits":0,"bit_width":4,"is_const":false,
"ty":{"kind":"int","bits":32,"signed":false}},{"name":"","offset_bits":4,"bit_width":4,
"is_const":false,"ty":{"kind":"int","bits":32,"signed":false}},
{"name":"high","offset_bits":32,"is_const":false,"ty":{"kind":"int","bits":32,"signed":true}}]},
{"id":"DenseBits","is_union":false,"size_bytes":4,"align_bytes":4,"fields":[
{"name":"a","offset_bits":0,"bit_width":16,"is_const":false,"ty":{"kind":"int","bits":32,
"signed":false}},{"name":"b","offset_bits":16,"bit_width":16,"is_const":false,
"ty":{"kind":"int","bits":32,"signed":false}}]},{"id":"BadBit","is_union":false,"size_bytes":4,
"align_bytes":4,"fields":[{"name":"flag","offset_bits":0,"bit_width":1,"ty":{"kind":"bool"},
"is_const":false}]},{"id":"WithDtor","is_union":false,"size_bytes":4,"align_bytes":4,
"is_trivially_copyable":false,"dtor_symbol":"_ZN8WithDtorD1Ev","fields":[{"name":"v",
"offset_bits":0,"is_const":false,"ty":{"kind":"int","bits":32,"signed":true}}]},
{"id":"NonCopy","is_union":false,"size_bytes":4,"align_bytes":4,"is_trivially_copyable":false,
"fields":[{"name":"v","offset_bits":0,"is_const":false,"ty":{"kind":"int","bits":32,
"signed":true}}]},{"id":"MutRec","is_union":false,"size_bytes":4,"align_bytes":4,"has_mutable":true,
"fields":[{"name":"v","offset_bits":0,"ty":{"kind":"int","bits":32,"signed":true},
"is_const":false}]}],"functions":[{"symbol":"entry","unmangled_name":"entry",
"is_definition":false,"params":[],"return_ty":{"kind":"int","bits":32,"signed":true},
"abi_witness":{"cc":"c","return_passing":{"kind":"direct_int","bits":32},"param_passing":[]}},
{"symbol":"_ZN4PairC1Ev","unmangled_name":"Pair::Pair","is_definition":false,
"method_kind":"ctor","params":[{"name":"this","is_const":true,"is_this":true,"ty":{"kind":"ptr",
"pointee":{"kind":"record","id":"Pair"},"is_const":false,"is_restrict":false,"may_alias":false}}],
"return_ty":{"kind":"void"},"abi_witness":{"cc":"c","return_passing":{"kind":"ignore"},
"param_passing":[{"kind":"direct_ptr"}]}}]}"#;

fn ptr_ty(pt: RawType) -> RawType {
    RawType::Ptr { pointee: Box::new(pt), is_const: false, is_restrict: false, may_alias: false }
}

fn ref_ty(pt: RawType) -> RawType {
    RawType::Ref { pointee: Box::new(pt), is_const: false, is_rvalue: false, may_alias: false }
}

fn rec_ty(id: &str) -> RawType {
    RawType::Record { id: id.to_owned() }
}

fn arr_ty(elem: RawType, len: u64) -> RawType {
    RawType::Array { elem: Box::new(elem), len }
}

fn expr(ty: RawType, is_lvalue: bool, kind: RawExprKind) -> RawExpr {
    RawExpr { ty, is_lvalue, is_const: false, kind }
}

fn int_lit(value: i128) -> RawExpr {
    expr(I32_TY, false, RawExprKind::IntLit { value })
}

fn var_ref(id: u32, ty: RawType) -> RawExpr {
    let k =
        RawExprKind::VarRef { var_id: id, is_param: false, param_idx: None, is_ref_binding: false };
    expr(ty, true, k)
}

fn cast_e(kind: CastKind, ty: RawType, lval: bool, sub: RawExpr) -> RawExpr {
    expr(ty, lval, RawExprKind::Cast { kind, sub: Box::new(sub) })
}

fn rval(sub: RawExpr) -> RawExpr {
    let ty = sub.ty.clone();
    cast_e(CastKind::LvalueToRvalue, ty, false, sub)
}

fn unary_e(op: UnaryOp, ty: RawType, lval: bool, sub: RawExpr) -> RawExpr {
    expr(ty, lval, RawExprKind::Unary { op, sub: Box::new(sub) })
}

fn member_at(base: RawExpr, name: &str, rec: &str, idx: u32, bf: bool, ty: RawType) -> RawExpr {
    let k = RawExprKind::Member {
        base: Box::new(base),
        is_arrow: false,
        field_name: name.to_owned(),
        record_id: rec.to_owned(),
        field_idx: idx,
        is_bitfield: bf,
    };
    expr(ty, true, k)
}

fn bin_op(op: BinaryOp, ty: RawType, lval: bool, lhs: RawExpr, rhs: RawExpr) -> RawExpr {
    let k = RawExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), compute_tys: None };
    expr(ty, lval, k)
}

fn assign(lhs: RawExpr, rhs: RawExpr) -> RawExpr {
    bin_op(BinaryOp::Assign, I32_TY, true, lhs, rhs)
}

fn decl_var(id: u32, ty: RawType, init: Option<RawExpr>) -> RawStmt {
    RawStmt::Decl {
        var_id: id,
        name: format!("v{id}"),
        ty,
        init,
        is_const: false,
        is_ref: false,
        dtor_symbol: None,
        is_nrvo: false,
        is_static_const: false,
    }
}

fn bundle_with(stmts: Vec<RawStmt>, keep_this: bool) -> RawBundle {
    let mut b = parse_bundle(BASE_JSON).expect("base json valid");
    b.functions[0].is_definition = true;
    b.functions[0].body = Some(RawStmt::Compound(stmts));
    if !keep_this {
        b.functions[1].params.clear();
        b.functions[1].abi_witness.param_passing.clear();
    }
    b
}

fn assert_stmt_errors(cases: &[(&str, Vec<RawStmt>, &str, &str)]) {
    for (label, stmts, want_kind, want_needle) in cases {
        let err = lower_bundle(&bundle_with(stmts.clone(), true), &Options::default())
            .expect_err(&format!("case `{label}` unexpectedly succeeded"));
        assert_eq!(err.kind_name(), *want_kind, "case `{label}` wrong kind: {err}");
        let msg = err.to_string();
        assert!(msg.contains(want_needle), "case `{label}` `{msg}` missing `{want_needle}`");
    }
}

#[test]
fn lower_ctors_records_inits_statics_and_refs_edges() {
    let ctor_expr = |sym: &str, args, triv, cp, def, zero| {
        let k = RawExprKind::Construct {
            ctor_symbol: sym.to_owned(),
            record_id: "Pair".to_owned(),
            args,
            param_is_ref: vec![],
            is_trivial: triv,
            is_copy_or_move: cp,
            is_default: def,
            zero_init: zero,
            is_array_construct: false,
            is_complete: true,
        };
        expr(rec_ty("Pair"), false, k)
    };
    let init_list = |ty, inits, fill: Option<RawExpr>| {
        let k = RawExprKind::InitList {
            inits,
            is_transparent: false,
            has_union_field: false,
            array_filler: fill.map(Box::new),
        };
        expr(ty, false, k)
    };
    let with_f = |mut s, c, r, dt: Option<&str>, st| {
        if let RawStmt::Decl { is_const, is_ref, dtor_symbol, is_static_const, .. } = &mut s {
            (*is_const, *is_ref, *dtor_symbol, *is_static_const) =
                (c, r, dt.map(str::to_owned), st);
        }
        s
    };
    let impl_v = |ty| expr(ty, false, RawExprKind::ImplicitValueInit);
    let stat_v = |id, ty, init, cst| with_f(decl_var(id, ty, init), cst, false, None, true);
    let ref_v = |id, init, st| with_f(decl_var(id, ref_ty(I32_TY), Some(init)), st, true, None, st);
    let decl1 = |ty, e| vec![decl_var(1, ty, Some(e))];
    let (pair, pad, dbits) = (rec_ty("Pair"), rec_ty("PaddedRec"), rec_ty("DenseBits"));
    let (bit_rec, vr1) = (rec_ty("BitRec"), var_ref(1, I32_TY));
    let lit_ty = |ty, value| expr(ty, false, RawExprKind::IntLit { value });
    let (a2, a3, pad3) = (arr_ty(I32_TY, 2), arr_ty(I32_TY, 3), arr_ty(pad.clone(), 3));
    let (i0, i1, i2) = (int_lit(0), int_lit(1), int_lit(2));
    let ctor0 = |triv, zero| ctor_expr("_ZN4PairC1Ev", vec![], triv, false, true, zero);
    let copy_c =
        ctor_expr("_ZN4PairC1ERKS_", vec![var_ref(1, pair.clone())], true, true, false, false);
    let pad_e = init_list(pad.clone(), vec![lit_ty(I8_TY, 1), i2.clone()], None);
    let pad_init = init_list(pad3.clone(), vec![pad_e], Some(impl_v(pad.clone())));
    let bit_init = init_list(bit_rec.clone(), vec![lit_ty(U32_TY, 1), i2.clone()], None);
    let bool_t = expr(BOOL_TY, false, RawExprKind::BoolLit { value: true });
    let a3_init = init_list(a3.clone(), vec![i1.clone()], Some(impl_v(I32_TY)));
    let pos = vec![
        decl_var(1, pair.clone(), Some(ctor0(true, true))),
        decl_var(2, pair.clone(), Some(ctor0(true, false))),
        decl_var(3, pair.clone(), Some(copy_c)),
        decl_var(4, pair.clone(), Some(ctor0(false, true))),
        decl_var(5, bit_rec.clone(), Some(bit_init)),
        decl_var(6, a3.clone(), Some(a3_init)),
        decl_var(7, pad3, Some(pad_init)),
        RawStmt::If {
            cond: bool_t.clone(),
            then_branch: Box::new(stat_v(8, I32_TY, Some(int_lit(7)), true)),
            else_branch: None,
        },
        RawStmt::Return(Some(rval(var_ref(8, I32_TY)))),
    ];
    let prog = lower_bundle(&bundle_with(pos, true), &Options::default()).expect("positive cases");
    let blocks = &prog.bodies[0].blocks;
    let stmts: Vec<&Stmt> = blocks.iter().flat_map(|b| b.stmts.iter()).collect();
    let zero_count = |p: fn(&Ty) -> bool| {
        stmts.iter().filter(|s| matches!(s, Stmt::ZeroInit(_, t) if p(t))).count()
    };
    assert_eq!(zero_count(|t| matches!(t, Ty::Record(r) if r == "Pair")), 2);
    assert_eq!(zero_count(|t| matches!(t, Ty::Array(..))), 1);
    assert_eq!(zero_count(|t| matches!(t, Ty::Record(r) if r == "PaddedRec")), 2);
    assert!(stmts
        .iter()
        .any(|s| matches!(s, Stmt::Assign(_, Ty::Record(r), Expr::ReadPlace(..)) if r == "Pair")));
    assert!(blocks.iter().any(|b| matches!(
        &b.term,
        Terminator::Call(s, a, None, _)
            if s == "_ZN4PairC1Ev" && matches!(a.first(), Some(Expr::AddrOf(..)))
    )));
    assert!(blocks[0].stmts.iter().any(
        |s| matches!(s, Stmt::Assign(p, Ty::I32, Expr::ConstInt(_, _, _, 7)) if p.projs.is_empty())
    ));

    let bad_c = |arr, comp| {
        let mut e = ctor0(true, false);
        if let RawExprKind::Construct { is_array_construct, is_complete, .. } = &mut e.kind {
            (*is_array_construct, *is_complete) = (arr, comp);
        }
        e
    };
    let ret_e = |ty, e| vec![decl_var(1, ty, None), RawStmt::Return(Some(e))];
    let cp2 = |ty: RawType| {
        vec![decl_var(1, ty.clone(), None), decl_var(2, ty.clone(), Some(rval(var_ref(1, ty))))]
    };
    let bad_bit =
        assign(member_at(var_ref(1, rec_ty("BadBit")), "flag", "BadBit", 0, true, BOOL_TY), bool_t);
    let wrong_fld = rval(member_at(var_ref(1, pair.clone()), "wrong", "Pair", 0, false, I32_TY));
    let plain_bf = rval(member_at(var_ref(1, bit_rec.clone()), "low", "BitRec", 0, false, U32_TY));
    let triv_args = ctor_expr("_ZN4PairC1Ei", vec![i1.clone()], true, false, false, false);
    let rv1 = rval(vr1.clone());
    let self_pad = init_list(pad.clone(), vec![impl_v(I8_TY), rv1.clone()], None);
    let bit_b = rval(member_at(var_ref(1, dbits.clone()), "b", "DenseBits", 1, true, U32_TY));
    let self_bit = init_list(dbits.clone(), vec![bit_b, impl_v(U32_TY)], None);
    let addr_of = unary_e(UnaryOp::AddrOf, ptr_ty(I32_TY), false, vr1.clone());
    let sc1 = stat_v(1, I32_TY, Some(i1.clone()), true);
    let bf_pl = member_at(var_ref(1, bit_rec.clone()), "low", "BitRec", 0, true, U32_TY);
    let c_dt = ret_e(arr_ty(rec_ty("WithDtor"), 2), i0.clone());
    let c_na = cp2(arr_ty(rec_ty("NonCopy"), 2));
    let c_bi = vec![decl_var(1, rec_ty("BadBit"), None), RawStmt::Expr(bad_bit)];
    let c_ca = decl1(pair.clone(), bad_c(true, true));
    let c_ci = decl1(pair.clone(), bad_c(false, false));
    let c_il = decl1(pair.clone(), init_list(pair.clone(), vec![i1.clone()], None));
    let c_ex = decl1(a2.clone(), init_list(a2, vec![i1.clone(), i2.clone(), int_lit(3)], None));
    let c_nf = decl1(a3.clone(), init_list(a3.clone(), vec![i1.clone()], None));
    let c_bf = decl1(a3.clone(), init_list(a3, vec![i1.clone()], Some(i0)));
    let (w_dt, d_sym) = (rec_ty("WithDtor"), Some("_ZN8WithDtorD1Ev"));
    let c_sd =
        vec![with_f(decl_var(1, w_dt.clone(), Some(impl_v(w_dt))), true, false, d_sym, true)];
    let c_sw = vec![sc1.clone(), RawStmt::Expr(assign(vr1.clone(), i2))];
    let c_sn = vec![decl_var(1, I32_TY, Some(i1.clone())), stat_v(2, I32_TY, Some(rv1), true)];
    let c_sr = vec![decl_var(1, I32_TY, Some(i1.clone())), ref_v(2, vr1, true)];
    let c_sm = vec![stat_v(1, rec_ty("MutRec"), Some(impl_v(rec_ty("MutRec"))), true)];
    let c_rb = vec![decl_var(1, bit_rec, None), ref_v(2, bf_pl, false)];
    let c_rm = vec![decl_var(1, I64_TY, None), ref_v(2, var_ref(1, I64_TY), false)];
    assert_stmt_errors(&[
        ("field_name_mismatch", ret_e(pair.clone(), wrong_fld), MAL, "is `x`, not `wrong`"),
        ("member_plain_bitfield", ret_e(rec_ty("BitRec"), plain_bf), UNS, "bit-field access"),
        ("array_non_trivial_dtor", c_dt, UNS, "non-trivially-destructible class"),
        ("by_val_non_copyable", cp2(rec_ty("NonCopy")), UNS, "not trivially copyable"),
        ("by_val_non_copyable_arr", c_na, UNS, "not trivially copyable"),
        ("non_int_bitfield", c_bi, UNS, "non-integer bit-field"),
        ("ctor_array_construct", c_ca, UNS, "for an array element, base"),
        ("ctor_incomplete", c_ci, UNS, "for an array element, base"),
        ("ctor_trivial_with_args", decl1(pair.clone(), triv_args), UNS, "trivial constructor"),
        ("init_len_mismatch", c_il, MAL, "1 elements for 2 members"),
        ("self_read_padded", decl1(pad, self_pad), UNS, "padded record"),
        ("self_read_bitfield", decl1(dbits, self_bit), UNS, "bit-field record"),
        ("array_excess", c_ex, MAL, "3 initializers for an array of 2"),
        ("array_no_filler", c_nf, MAL, "without a filler"),
        ("array_bad_filler", c_bf, UNS, "other than value-initialization"),
        ("static_not_const", vec![stat_v(1, I32_TY, Some(i1), false)], MAL, "without is_const"),
        ("static_ref", c_sr, UNS, "static local reference"),
        ("static_mutable", c_sm, UNS, "mutable` subobject"),
        ("static_dtor", c_sd, UNS, "non-trivial destructor"),
        ("static_modified", c_sw, UNS, "is modified"),
        ("static_escaped", vec![sc1, RawStmt::Expr(addr_of)], UNS, "escapes"),
        ("static_nonconst_init", c_sn, UNS, "constant initializer"),
        ("ref_bitfield", c_rb, MAL, "directly to a bit-field"),
        ("ref_mismatch", c_rm, MAL, "bound to"),
    ]);
    let err =
        lower_bundle(&bundle_with(decl1(pair, ctor0(false, false)), false), &Options::default())
            .expect_err("ctor_missing_this");
    assert!(matches!(err, LowerError::Malformed { detail } if detail.contains("without `this`")));
}

#[test]
fn ssenf_store_conflicts_and_lvalue_edges() {
    let deref = |id| unary_e(UnaryOp::Deref, I32_TY, true, rval(var_ref(id, ptr_ty(I32_TY))));
    let subscr_raw = |base, idx| {
        expr(I32_TY, true, RawExprKind::ArraySubscript { base: Box::new(base), idx: Box::new(idx) })
    };
    let decay = |e| cast_e(CastKind::ArrayToPointerDecay, ptr_ty(I32_TY), false, e);
    let subscr = |id, idx| subscr_raw(decay(var_ref(id, arr_ty(I32_TY, 4))), idx);
    let comma = |ty, lv, l, r| bin_op(BinaryOp::Comma, ty, lv, l, r);
    let ref_fields = HashMap::from([("RefHolder".to_owned(), HashSet::from([0]))]);
    let (none, esc1) = (HashSet::new(), HashSet::from([1]));
    let check_ok = |esc, e| Ssenf::new(esc).check_full_expr(&e).expect("expected ok");
    let arr_write = assign(subscr(1, int_lit(0)), int_lit(5));
    let (fp_loc, fp_esc) = (check_ok(&none, arr_write.clone()), check_ok(&esc1, arr_write));
    assert_eq!((&fp_loc.writes, fp_loc.mem_writes), (&BTreeSet::from([1]), 0));
    assert_eq!((fp_esc.writes.is_empty(), fp_esc.mem_writes), (true, 1));

    let noop = cast_e(CastKind::Noop, I32_TY, true, var_ref(1, I32_TY));
    let base_c = cast_e(CastKind::DerivedToBase { offset_bytes: 8 }, I32_TY, true, noop);
    let paren = expr(I32_TY, true, RawExprKind::Paren { sub: Box::new(base_c) });
    let clean = expr(I32_TY, true, RawExprKind::ExprWithCleanups { sub: Box::new(paren) });
    let post = unary_e(UnaryOp::PostInc, I32_TY, false, var_ref(2, I32_TY));
    let comma_w = assign(comma(I32_TY, true, post, clean), int_lit(1));
    assert_eq!(check_ok(&none, comma_w).writes, BTreeSet::from([1, 2]));
    let dot_w =
        assign(member_at(var_ref(1, rec_ty("Pair")), "x", "Pair", 0, false, I32_TY), int_lit(3));
    assert_eq!(check_ok(&none, dot_w).writes, BTreeSet::from([1]));

    let ref_rec = rec_ty("RefHolder");
    let ref_dot = member_at(var_ref(1, ref_rec.clone()), "r", "RefHolder", 0, false, I32_TY);
    let mut ref_arr = ref_dot.clone();
    if let RawExprKind::Member { base, is_arrow, .. } = &mut ref_arr.kind {
        (**base, *is_arrow) = (rval(var_ref(2, ptr_ty(ref_rec.clone()))), true);
    }
    let a4 = arr_ty(I32_TY, 4);
    let (v1, v2, i1, i2) = (var_ref(1, I32_TY), var_ref(2, I32_TY), int_lit(1), int_lit(2));
    let c_arr = comma(a4.clone(), true, assign(v2, i1.clone()), var_ref(1, a4));
    let subscr_bad = subscr_raw(decay(c_arr), rval(var_ref(2, I32_TY)));
    let rhs_rb = comma(I32_TY, false, assign(var_ref(1, ref_rec), int_lit(0)), i1.clone());
    let comp = bin_op(BinaryOp::CompoundAssign(ArithOp::Add), I32_TY, true, v1.clone(), i1.clone());
    let preinc = unary_e(UnaryOp::PreInc, I32_TY, true, v1.clone());
    let c_loc = assign(v1.clone(), assign(v1.clone(), i2.clone()));
    let c_esc = assign(v1.clone(), assign(deref(2), int_lit(3)));
    let c_mem = assign(deref(2), assign(deref(3), i1.clone()));
    let c_sub = assign(subscr(1, assign(subscr(1, int_lit(0)), i2.clone())), i1.clone());
    for (label, esc, full, needle) in [
        ("store_local_write", &none, c_loc, "store to variable #1"),
        ("store_escaped_mem", &esc1, c_esc, "address-taken variable #1"),
        ("store_mem_mem", &none, c_mem, "another memory write"),
        ("subscr_siblings", &none, subscr_bad, "writes variable #2"),
        ("subscr_esc_mem", &esc1, c_sub, "memory write"),
        ("ref_dot_read", &none, assign(ref_dot, rhs_rb), "reads"),
        ("ref_arrow_read", &none, assign(ref_arr, assign(deref(3), i1.clone())), "reads memory"),
        ("assign_lval", &none, assign(assign(v1.clone(), i1), i2.clone()), "store to variable #1"),
        ("compound_lval", &none, assign(comp, i2.clone()), "store to variable #1"),
        ("preinc_lval", &none, assign(preinc, i2), "store to variable #1"),
    ] {
        let err = Ssenf::new(esc)
            .with_ref_fields(&ref_fields)
            .check_full_expr(&full)
            .expect_err(&format!("case `{label}` succeeded"));
        assert_eq!(err.kind_name(), "UnsequencedSideEffects", "case `{label}` got {err}");
        assert!(err.to_string().contains(needle), "case `{label}` `{err}` missing `{needle}`");
    }
}
