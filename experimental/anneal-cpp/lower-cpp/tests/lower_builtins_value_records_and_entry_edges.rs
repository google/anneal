// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_lower_cpp::lower`: std-library template builtins
//! with ABI tags, pure integer and null-pointer constants, pointer subtraction
//! offsets, copyable arrays, bit-field signedness, dense zero-init, C/dtor
//! gates, `records_used_by_value`, and `--entry` global-load stub pruning.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_lower_cpp::{
    ir::{Expr, Program, Proj, Stmt, Terminator, Ty, UnOp},
    lower::{lower_bundle, GLOBAL_LOAD_STUB_PREFIX},
    raw::{
        BinaryOp, CastKind, MethodKind, RawAbiWitness, RawBundle, RawCtorInit, RawExpr,
        RawExprKind, RawField, RawFunction, RawLangPolicy, RawParam, RawPassing, RawRecord,
        RawStmt, RawSubobjectDtor, RawType, UnaryOp,
    },
    LowerError, Options,
};

type ProgRes = Result<Program, LowerError>;
const I32_T: RawType = RawType::Int { bits: 32, signed: true, is_char_like: false };
const U32_T: RawType = RawType::Int { bits: 32, signed: false, is_char_like: false };
const I64_T: RawType = RawType::Int { bits: 64, signed: true, is_char_like: false };
const U64_T: RawType = RawType::Int { bits: 64, signed: false, is_char_like: false };
const VOID_T: RawType = RawType::Void;

fn ptr_to(pt: RawType) -> RawType {
    RawType::Ptr { pointee: Box::new(pt), is_const: false, is_restrict: false, may_alias: false }
}
fn rec_ty(id: &str) -> RawType {
    RawType::Record { id: id.into() }
}
fn rec_ptr(id: &str) -> RawType {
    ptr_to(rec_ty(id))
}
fn expr(ty: RawType, lval: bool, kind: RawExprKind) -> RawExpr {
    RawExpr { ty, is_lvalue: lval, is_const: false, kind }
}
fn int_lit(ty: RawType, value: i128) -> RawExpr {
    expr(ty, false, RawExprKind::IntLit { value })
}
fn var_ref(ty: RawType, var_id: u32, param_idx: Option<u32>) -> RawExpr {
    let is_param = param_idx.is_some();
    expr(ty, true, RawExprKind::VarRef { var_id, is_param, param_idx, is_ref_binding: false })
}
fn cast_expr(ty: RawType, kind: CastKind, sub: RawExpr) -> RawExpr {
    expr(ty, false, RawExprKind::Cast { kind, sub: Box::new(sub) })
}
fn read_val(sub: RawExpr) -> RawExpr {
    cast_expr(sub.ty.clone(), CastKind::LvalueToRvalue, sub)
}
fn unary(ty: RawType, op: UnaryOp, sub: RawExpr) -> RawExpr {
    expr(ty, false, RawExprKind::Unary { op, sub: Box::new(sub) })
}
fn bin_op(ty: RawType, op: BinaryOp, lhs: RawExpr, rhs: RawExpr) -> RawExpr {
    let k = RawExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), compute_tys: None };
    expr(ty, false, k)
}
fn call_fn(ty: RawType, sym: &str, args: Vec<RawExpr>) -> RawExpr {
    let is_builtin = sym.starts_with("_Z") || sym == "__builtin_expect";
    let param_is_ref = if is_builtin && sym != "__builtin_expect" { vec![true] } else { vec![] };
    let returns_ref = sym.starts_with("_Z") && !sym.contains("addressof");
    let kind = RawExprKind::Call {
        callee_symbol: Some(sym.into()),
        args,
        is_indirect: false,
        is_builtin,
        implicit_object: None,
        implicit_object_is_ptr: false,
        is_virtual: false,
        param_is_ref,
        returns_ref,
        trivial_assign: false,
        is_variadic: false,
        fixed_param_count: None,
        vtable_slot: None,
    };
    expr(ty, returns_ref, kind)
}
fn bf_mem(ty: RawType, base: RawExpr, is_arrow: bool, rec: &str, idx: u32, name: &str) -> RawExpr {
    let kind = RawExprKind::Member {
        base: Box::new(base),
        is_arrow,
        field_name: name.into(),
        record_id: rec.into(),
        field_idx: idx,
        is_bitfield: true,
    };
    expr(ty, true, kind)
}
fn decl(var_id: u32, ty: RawType, init: Option<RawExpr>, dtor: Option<&str>) -> RawStmt {
    RawStmt::Decl {
        var_id,
        name: format!("v{var_id}"),
        ty,
        init,
        is_const: false,
        is_ref: false,
        dtor_symbol: dtor.map(str::to_owned),
        is_nrvo: false,
        is_static_const: false,
    }
}
fn param(name: &str, ty: RawType) -> RawParam {
    RawParam { name: name.into(), ty, is_const: false, is_this: false, dtor_symbol: None }
}
fn fld(name: &str, offset_bits: u64, bit_width: Option<u64>, ty: RawType) -> RawField {
    RawField { name: name.into(), offset_bits, bit_width, ty, is_const: false }
}
fn record(id: &str, size_bytes: u64, fields: Vec<RawField>) -> RawRecord {
    RawRecord {
        id: id.into(),
        is_union: false,
        size_bytes,
        align_bytes: size_bytes.clamp(1, 8),
        fields,
        base_ids: vec![],
        is_polymorphic: false,
        dtor_symbol: None,
        is_trivially_copyable: true,
        has_mutable: false,
        has_address_dependent_ctor: false,
    }
}
fn raw_pass(ty: &RawType) -> RawPassing {
    match ty {
        RawType::Void => RawPassing::Ignore,
        RawType::Int { bits, .. } => RawPassing::DirectInt { bits: *bits },
        _ => RawPassing::DirectPtr,
    }
}
fn raw_fn(sym: &str, ret: RawType, ps: Vec<RawParam>, body: Option<Vec<RawStmt>>) -> RawFunction {
    let param_passing = ps.iter().map(|item| raw_pass(&item.ty)).collect();
    let aw = RawAbiWitness { cc: "c".into(), return_passing: raw_pass(&ret), param_passing };
    RawFunction {
        symbol: sym.into(),
        unmangled_name: sym.into(),
        is_definition: body.is_some(),
        is_variadic: false,
        return_ty: ret,
        params: ps,
        abi_witness: aw,
        body: body.map(RawStmt::Compound),
        is_extern_c: false,
        method_kind: MethodKind::Free,
        is_virtual: false,
        is_trivial: false,
        ctor_inits: vec![],
        subobject_dtors: vec![],
        presumed_file: None,
        qualified_name: None,
        template_args: None,
    }
}
fn run(cxx: bool, recs: Vec<RawRecord>, fns: Vec<RawFunction>, ent: Option<&str>) -> ProgRes {
    let bundle = RawBundle {
        tu_main_file: "t.cpp".into(),
        target_triple: "x86_64-unknown-linux-gnu".into(),
        lang_policy: RawLangPolicy {
            is_cplusplus: cxx,
            lang_standard: if cxx { "c++20" } else { "c11" }.into(),
            pointer_width_bits: 64,
            char_is_signed: true,
            strict_aliasing: true,
            signed_overflow: "iso_ub".into(),
            exceptions_enabled: false,
            fast_math: false,
            little_endian: true,
        },
        records: recs,
        functions: fns,
        jni_native_methods: vec![],
    };
    lower_bundle(&bundle, &Options { entry: ent.map(str::to_owned) })
}
fn assert_err(res: ProgRes, mal: bool, needle: &str) {
    let detail = match res.unwrap_err() {
        LowerError::Malformed { detail } if mal => detail,
        LowerError::UnsupportedConstruct { detail } if !mal => detail,
        other => panic!("unexpected: {other:?}"),
    };
    assert!(detail.contains(needle), "{detail}");
}

#[test]
fn std_template_builtins_pure_int_const_and_null_pointer_edges() {
    let ptr_i32 = ptr_to(I32_T);
    let x_var = var_ref(I32_T, 1, Some(0));
    let x_read = read_val(x_var.clone());
    let run_fn =
        |r, s| run(true, vec![], vec![raw_fn("f", r, vec![param("x", I32_T)], Some(s))], None);
    let call_x = |cty, sym| vec![RawStmt::Expr(call_fn(cty, sym, vec![x_var.clone()]))];
    let ok1 = "_ZNSt3__u9addressofIiEEPT_RS0_ _ZNSt3__111__addressofB7v180000IiEEPT_RS0_";
    let ok2 = "_ZNSt3__18as_constB1zIiEERKT_RS2_ _ZNSt3__u15move_if_noexceptB2_aIiEEOT_RS0_";
    let ok3 = "_ZNSt3__u7forwardB2abIiEEOT_RNSt3__u16remove_referenceIS0_E4typeE";
    for sym in ok1.split(' ').chain(ok2.split(' ')).chain([ok3]) {
        let cty = if sym.contains("addressof") { ptr_i32.clone() } else { I32_T };
        assert_eq!(run_fn(VOID_T, call_x(cty, sym)).unwrap().bodies.len(), 1);
    }
    let bad1 = "_ZFoo7forwardIiE _ZNSt3__u7forwardB0IiE _ZNSt3__u7forwardBXxIiE";
    let bad2 = "_ZNSt3__u7forwardB2a$IiE _ZNSt3__u7forwardB2abX _ZNSt3__u7forwardB99IiE";
    for bad in bad1.split(' ').chain(bad2.split(' ')) {
        assert_err(run_fn(VOID_T, call_x(I32_T, bad)), false, "compiler builtin");
    }
    let bf_rec = record("S", 4, vec![fld("b", 0, Some(3), I32_T)]);
    let bf_node = bf_mem(I32_T, read_val(var_ref(rec_ptr("S"), 1, Some(0))), true, "S", 0, "b");
    let bf_stmt = RawStmt::Expr(call_fn(I32_T, "_ZNSt3__u7forwardIiEEOT_RS0_", vec![bf_node]));
    let fn_bf = raw_fn("fn_bf", VOID_T, vec![param("s", rec_ptr("S"))], Some(vec![bf_stmt]));
    assert_err(run(true, vec![bf_rec], vec![fn_bf], None), true, "bit-field");
    let sz = expr(I64_T, false, RawExprKind::SizeofOrAlignof { value_bytes: 4 });
    let sz_c = Box::new(cast_expr(I64_T, CastKind::IntegralCast, sz));
    let not_p = unary(I64_T, UnaryOp::BitNot, expr(I64_T, false, RawExprKind::Paren { sub: sz_c }));
    let hint = cast_expr(I64_T, CastKind::Noop, not_p);
    let exp_ok = call_fn(I32_T, "__builtin_expect", vec![x_read.clone(), hint.clone()]);
    let exp_bad = call_fn(I32_T, "__builtin_expect", vec![x_read.clone(), x_read.clone()]);
    let np_stmt = |ty, sub| RawStmt::Expr(cast_expr(ty, CastKind::NullToPointer, sub));
    let null_p = np_stmt(ptr_i32.clone(), expr(RawType::NullPtrT, false, RawExprKind::NullptrLit));
    let plus0 = unary(I64_T, UnaryOp::Plus, int_lit(I64_T, 0));
    let noop0 = cast_expr(ptr_i32.clone(), CastKind::Noop, plus0);
    let np0 = cast_expr(ptr_i32.clone(), CastKind::NullToPointer, noop0);
    let ok_s = vec![null_p, np_stmt(ptr_i32.clone(), np0), RawStmt::Return(Some(exp_ok))];
    assert_eq!(run_fn(I32_T, ok_s).unwrap().bodies[0].blocks.len(), 1);
    assert_err(run_fn(I32_T, vec![RawStmt::Return(Some(exp_bad))]), false, "compiler builtin");
    assert_err(run_fn(I32_T, vec![np_stmt(ptr_i32, x_read)]), false, "side effects");
    assert_err(run_fn(I32_T, vec![np_stmt(I32_T, hint)]), true, "non-pointer type");
}

#[test]
fn negated_offset_copyable_array_bitfield_sign_and_dense_edges() {
    let ptr_i32 = ptr_to(I32_T);
    let run_sub = |ty, value| {
        let p_val = read_val(var_ref(ptr_i32.clone(), 1, Some(0)));
        let sub_e = bin_op(ptr_i32.clone(), BinaryOp::Sub, p_val, int_lit(ty, value));
        let ps = vec![param("p", ptr_i32.clone())];
        let body = Some(vec![RawStmt::Return(Some(sub_e))]);
        run(false, vec![], vec![raw_fn("f", ptr_i32.clone(), ps, body)], None)
    };
    let s0 = &run_sub(I32_T, 2).unwrap().bodies[0].blocks[0].stmts;
    let neg = |o: &Expr| matches!(o, Expr::Unary(UnOp::Neg, Ty::I64, _));
    assert!(s0.iter().any(|s| matches!(s, Stmt::Assign(_, _, Expr::PtrAdd(_, _, _, o)) if neg(o))));
    for bad_ty in [U64_T, RawType::Int { bits: 128, signed: true, is_char_like: false }] {
        assert_err(run_sub(bad_ty, 1), false, "pointer subtraction of a");
    }
    let mut non_copy = record("NonCopy", 4, vec![fld("v", 0, None, I32_T)]);
    non_copy.is_trivially_copyable = false;
    let nc_arr = RawType::Array { elem: Box::new(rec_ty("NonCopy")), len: 2 };
    let nc_decl = decl(2, nc_arr.clone(), Some(call_fn(nc_arr.clone(), "ext", vec![])), None);
    let fns_nc =
        vec![raw_fn("f", VOID_T, vec![], Some(vec![nc_decl])), raw_fn("ext", nc_arr, vec![], None)];
    assert_err(run(true, vec![non_copy], fns_nc, None), false, "not trivially copyable");
    let pk = record("Packed", 4, vec![fld("s", 0, Some(4), I32_T), fld("u", 4, Some(28), U32_T)]);
    let pad = record("Padded", 8, vec![fld("x", 0, None, I32_T)]);
    let pk_t = rec_ty("Packed");
    let pk_var = var_ref(pk_t.clone(), 10, None);
    let bf_s = read_val(bf_mem(I32_T, pk_var.clone(), false, "Packed", 0, "s"));
    let bf_u = read_val(bf_mem(U32_T, pk_var, false, "Packed", 1, "u"));
    let init_arr = |var_id, id: &str| {
        let zero = expr(rec_ty(id), false, RawExprKind::ImplicitValueInit);
        let aty = RawType::Array { elem: Box::new(rec_ty(id)), len: 2 };
        let k = RawExprKind::InitList {
            inits: vec![zero.clone()],
            is_transparent: false,
            has_union_field: false,
            array_filler: Some(Box::new(zero)),
        };
        decl(var_id, aty.clone(), Some(expr(aty, false, k)), None)
    };
    let mut fs = vec![decl(10, pk_t, None, None), init_arr(11, "Packed"), init_arr(12, "Padded")];
    fs.extend([RawStmt::Expr(bf_u), RawStmt::Return(Some(bf_s))]);
    let res = run(false, vec![pk, pad], vec![raw_fn("f", I32_T, vec![], Some(fs))], None).unwrap();
    let out = &res.bodies[0].blocks[0].stmts;
    let has_zi = |id: &str| {
        let rec = Ty::Record(id.into());
        out.iter().any(|s| matches!(s, Stmt::ZeroInit(_, Ty::Array(e, 2)) if **e == rec))
    };
    let bf_sg = |idx: u32, sg: bool| {
        out.iter().any(|st| {
            let Stmt::Assign(_, _, Expr::ReadPlace(pl, _)) = st else { return false };
            let Some(Proj::Bitfield(r, i, _, _, b)) = pl.projs.last() else { return false };
            r == "Packed" && *i == idx && *b == sg
        })
    };
    assert!(has_zi("Packed"), "expected dense Packed array to use ZeroInit");
    assert!(!has_zi("Padded"), "expected Padded array not to use ZeroInit");
    assert!(bf_sg(0, true), "expected signed bit-field 0");
    assert!(bf_sg(1, false), "expected unsigned bit-field 1");
}

#[test]
fn function_gates_dtor_subobjects_and_records_used_by_value_edges() {
    let mut mut_rec = record("MutRec", 4, vec![fld("m", 0, None, I32_T)]);
    mut_rec.has_mutable = true;
    let p_mut = param("p", rec_ty("MutRec"));
    let f_cm =
        raw_fn("cm", VOID_T, vec![RawParam { is_const: true, ..p_mut.clone() }], Some(vec![]));
    assert_err(run(true, vec![mut_rec.clone()], vec![f_cm], None), false, "mutable");
    let f_nc = raw_fn("nc", VOID_T, vec![p_mut], Some(vec![]));
    assert!(run(true, vec![mut_rec], vec![f_nc], None).is_ok());
    let mut fn_m = raw_fn("cm", VOID_T, vec![], Some(vec![]));
    fn_m.method_kind = MethodKind::Method;
    assert_err(run(false, vec![], vec![fn_m], None), true, "in a C bundle");
    let mut fn_ci = raw_fn("ci", VOID_T, vec![], Some(vec![]));
    fn_ci.ctor_inits = vec![RawCtorInit::Unsupported { desc: "x".into() }];
    assert_err(run(false, vec![], vec![fn_ci], None), true, "in a C bundle");
    let base_rec = record("Base", 4, vec![fld("b", 0, None, I32_T)]);
    let mut der_rec = record("Der", 4, vec![]);
    der_rec.base_ids = vec!["Base".into()];
    let mut u_rec = record("U", 4, vec![fld("x", 0, None, I32_T)]);
    u_rec.is_union = true;
    u_rec.dtor_symbol = Some("U_dtor".into());
    let recs_dtor = vec![base_rec, der_rec, u_rec];
    let this_p = |id| RawParam { is_this: true, is_const: true, ..param("this", rec_ptr(id)) };
    let base_dtor = raw_fn("Base_dtor", VOID_T, vec![this_p("Base")], None);
    let mut dtor_fn = raw_fn("Der_dtor", VOID_T, vec![this_p("Der")], Some(vec![]));
    dtor_fn.method_kind = MethodKind::Dtor;
    let run_dtor = |rid: &str, fidx, off| {
        let mut func = dtor_fn.clone();
        func.subobject_dtors = vec![RawSubobjectDtor {
            record_id: rid.into(),
            field_idx: fidx,
            offset_bytes: off,
            dtor_symbol: "Base_dtor".into(),
        }];
        run(true, recs_dtor.clone(), vec![func, base_dtor.clone()], None)
    };
    let dtor_blk = &run_dtor("Base", None, Some(0)).unwrap().bodies[0].blocks[0];
    let Terminator::Call(sym, args, _, _) = &dtor_blk.term else { panic!("expected call") };
    assert_eq!(sym, "Base_dtor");
    assert!(matches!(args.first(), Some(Expr::PtrCast(..))), "expected PtrCast dtor arg");
    assert_err(run_dtor("Base", None, Some(4)), false, "non-zero");
    assert_err(run_dtor("U", Some(0), None), true, "implicit member");
    // `records_used_by_value`: AddrOf/PtrCast/PtrAdd/Ref + field/base.
    let ap = read_val(var_ref(rec_ptr("AddrRec"), 1, Some(0)));
    let mut deref_a = unary(rec_ty("AddrRec"), UnaryOp::Deref, ap);
    deref_a.is_lvalue = true;
    let addr_a = unary(rec_ptr("AddrRec"), UnaryOp::AddrOf, deref_a);
    let e_pc = cast_expr(rec_ptr("CastRec"), CastKind::PointerCast, addr_a);
    let add_lhs = read_val(var_ref(rec_ptr("AddRec"), 3, Some(2)));
    let e_add = bin_op(rec_ptr("AddRec"), BinaryOp::Add, add_lhs, int_lit(I32_T, 1));
    let bc_sub = Box::new(var_ref(rec_ty("FromRec"), 6, None));
    let bc_k = RawExprKind::BuiltinBitCast { sub: bc_sub, from_ty: rec_ty("FromRec") };
    let e_bc = expr(rec_ty("ToRec"), false, bc_k);
    let ref_rec = RawType::Ref {
        pointee: Box::new(rec_ty("RefRec")),
        is_const: false,
        is_rvalue: false,
        may_alias: false,
    };
    let zi = expr(rec_ty("ZRec"), false, RawExprKind::ImplicitValueInit);
    let val_ids = "OnlyPtr ZRec AddrRec CastRec AddRec FromRec ToRec RefRec FieldSub BaseSub";
    let mut base_recs: Vec<_> =
        val_ids.split(' ').map(|id| record(id, 4, vec![fld("v", 0, None, I32_T)])).collect();
    base_recs[1].fields[0].ty = rec_ty("FieldSub");
    base_recs[1].base_ids = vec!["BaseSub".into()];
    let mut params = vec![param("pa", rec_ptr("AddrRec")), param("rr", ref_rec)];
    params.extend([param("pd", rec_ptr("AddRec")), param("po", rec_ptr("OnlyPtr"))]);
    let z_d = decl(5, rec_ty("ZRec"), Some(zi), None);
    let mut stmts = vec![z_d, decl(6, rec_ty("FromRec"), None, None)];
    stmts.extend([e_pc, e_add, e_bc].map(RawStmt::Expr));
    let base_fn = raw_fn("f", VOID_T, params, Some(stmts));
    let bad_ty = RawType::Unsupported { desc: "fnptr".into() };
    let run_uses = |idx: usize| {
        let mut recs = base_recs.clone();
        recs[idx].fields[0].ty = bad_ty.clone();
        run(true, recs, vec![base_fn.clone()], None)
    };
    assert!(!run_uses(0).unwrap().records.iter().any(|r| r.record_id == "OnlyPtr"));
    for idx in 2..10 {
        assert_err(run_uses(idx), false, "fnptr");
    }
}

#[test]
fn entry_pruning_global_load_stubs_and_collision_edges() {
    let run_ent = |cxx, fns| run(cxx, vec![], fns, Some("entry_fn"));
    let g32 = read_val(expr(I32_T, true, RawExprKind::GlobalRef { symbol: "g".into() }));
    let g64 = read_val(expr(U64_T, true, RawExprKind::GlobalRef { symbol: "g".into() }));
    let g32_ret = RawStmt::Return(Some(g32));
    let fn_ent = raw_fn("entry_fn", I32_T, vec![], Some(vec![g32_ret.clone()]));
    let bad_s = RawStmt::Unsupported { desc: "bad".into() };
    let fn_dead = raw_fn("dead", VOID_T, vec![], Some(vec![bad_s]));
    let ok_res = run_ent(false, vec![fn_ent.clone(), fn_dead]).unwrap();
    let ids: BTreeSet<String> = ok_res.bodies.into_iter().map(|b| b.identity).collect();
    assert_eq!(ids, BTreeSet::from(["entry_fn".into(), "anneal.global_load.g".into()]));
    let fn_miss =
        raw_fn("entry_fn", VOID_T, vec![], Some(vec![decl(1, I32_T, None, Some("missing_dtor"))]));
    assert_err(run_ent(true, vec![fn_miss]), true, "outside the bundle");
    let call_help = RawStmt::Expr(call_fn(U64_T, "helper", vec![]));
    let fn_both = raw_fn("entry_fn", I32_T, vec![], Some(vec![call_help, g32_ret]));
    let fn_help = raw_fn("helper", U64_T, vec![], Some(vec![RawStmt::Return(Some(g64))]));
    assert_err(run_ent(false, vec![fn_both, fn_help]), true, "read at two types");
    let stub_nm = format!("{GLOBAL_LOAD_STUB_PREFIX}g");
    let z = int_lit(I32_T, 0);
    let fn_col = raw_fn(&stub_nm, I32_T, vec![], Some(vec![RawStmt::Return(Some(z))]));
    assert_err(run_ent(false, vec![fn_ent, fn_col]), true, "collides with a function");
}
