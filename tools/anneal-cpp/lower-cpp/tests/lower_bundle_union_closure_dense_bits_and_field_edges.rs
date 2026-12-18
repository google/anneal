// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    ir::{Program, Stmt, Ty},
    lower::{lower_bundle, GLOBAL_LOAD_STUB_PREFIX},
    raw::{
        BinaryOp, CastKind, MethodKind, RawAbiWitness, RawBundle, RawExpr, RawExprKind, RawField,
        RawFunction, RawLangPolicy, RawParam, RawPassing, RawRecord, RawStmt, RawType,
    },
    LowerError, Options,
};

const C: bool = false;
const X: bool = true;
const V: RawType = RawType::Void;
const I32: RawType = RawType::Int { bits: 32, signed: true, is_char_like: false };
const U8: RawType = RawType::Int { bits: 8, signed: false, is_char_like: false };
const I64: RawType = RawType::Int { bits: 64, signed: true, is_char_like: false };

fn ptr_t(p: RawType) -> RawType {
    RawType::Ptr { pointee: Box::new(p), is_const: false, is_restrict: false, may_alias: false }
}
fn rec_t(id: &str) -> RawType {
    RawType::Record { id: id.into() }
}
fn rec(id: &str, sz: u64, fields: Vec<RawField>, is_union: bool) -> RawRecord {
    RawRecord {
        id: id.into(),
        is_union,
        size_bytes: sz,
        align_bytes: 4,
        fields,
        base_ids: vec![],
        is_polymorphic: false,
        dtor_symbol: None,
        is_trivially_copyable: true,
        has_mutable: false,
        has_address_dependent_ctor: false,
    }
}
fn fld(name: &str, off: u64, bw: Option<u64>, ty: RawType) -> RawField {
    RawField { name: name.into(), offset_bits: off, bit_width: bw, ty, is_const: false }
}
fn ex(ty: RawType, lv: bool, kind: RawExprKind) -> RawExpr {
    RawExpr { ty, is_lvalue: lv, is_const: false, kind }
}
fn vr(ty: RawType, p: Option<u32>) -> RawExpr {
    let k = RawExprKind::VarRef {
        var_id: 1,
        is_param: p.is_some(),
        param_idx: p,
        is_ref_binding: false,
    };
    ex(ty, true, k)
}
fn rval(e: RawExpr) -> RawExpr {
    ex(e.ty.clone(), false, RawExprKind::Cast { kind: CastKind::LvalueToRvalue, sub: Box::new(e) })
}
fn mem(base: RawExpr, rid: &str, idx: u32, nm: &str, arrow: bool, bf: bool) -> RawExpr {
    let k = RawExprKind::Member {
        base: Box::new(base),
        is_arrow: arrow,
        field_name: nm.into(),
        record_id: rid.into(),
        field_idx: idx,
        is_bitfield: bf,
    };
    ex(I32, true, k)
}
fn il(ty: RawType, inits: Vec<RawExpr>) -> RawExpr {
    let k = RawExprKind::InitList {
        inits,
        is_transparent: false,
        has_union_field: false,
        array_filler: None,
    };
    ex(ty, false, k)
}
fn dv(ty: RawType, init: Option<RawExpr>) -> RawStmt {
    RawStmt::Decl {
        var_id: 1,
        name: "v1".into(),
        ty,
        init,
        is_const: false,
        is_ref: false,
        dtor_symbol: None,
        is_nrvo: false,
        is_static_const: false,
    }
}
fn d1(id: &str) -> RawStmt {
    dv(rec_t(id), None)
}
fn mk_fn(sym: &str, ret: RawType, ps: Vec<(RawType, bool)>, stmts: Vec<RawStmt>) -> RawFunction {
    let pass = |t: &RawType| match t {
        RawType::Void => RawPassing::Ignore,
        RawType::Int { bits, .. } => RawPassing::DirectInt { bits: *bits },
        RawType::Ptr { .. } => RawPassing::DirectPtr,
        _ => RawPassing::Other { desc: "mem".into() },
    };
    let params = ps
        .iter()
        .map(|(t, th)| RawParam {
            name: "p".into(),
            ty: t.clone(),
            is_const: *th,
            is_this: *th,
            dtor_symbol: None,
        })
        .collect();
    let w = RawAbiWitness {
        cc: "c".into(),
        return_passing: pass(&ret),
        param_passing: ps.iter().map(|(t, _)| pass(t)).collect(),
    };
    RawFunction {
        symbol: sym.into(),
        unmangled_name: sym.into(),
        is_definition: true,
        is_variadic: false,
        return_ty: ret,
        params,
        abi_witness: w,
        body: Some(RawStmt::Compound(stmts)),
        is_extern_c: true,
        method_kind: MethodKind::Free,
        is_virtual: false,
        is_trivial: false,
        ctor_inits: vec![],
        subobject_dtors: vec![],
    }
}
fn f0(stmts: Vec<RawStmt>) -> RawFunction {
    mk_fn("f", V, vec![], stmts)
}
fn pfn(id: &str) -> RawFunction {
    mk_fn("f", V, vec![(ptr_t(rec_t(id)), false)], vec![])
}
fn run_e(
    cxx: bool,
    recs: Vec<RawRecord>,
    fns: Vec<RawFunction>,
    entry: Option<&str>,
) -> Result<Program, LowerError> {
    let b = RawBundle {
        tu_main_file: "t.cpp".into(),
        target_triple: "x86_64-unknown-linux-gnu".into(),
        lang_policy: RawLangPolicy {
            is_cplusplus: cxx,
            lang_standard: if cxx { "c++20" } else { "c11" }.into(),
            pointer_width_bits: 64,
            char_is_signed: true,
            strict_aliasing: false,
            signed_overflow: "iso_ub".into(),
            exceptions_enabled: false,
            fast_math: false,
            little_endian: true,
        },
        records: recs,
        functions: fns,
    };
    lower_bundle(&b, &Options { entry: entry.map(str::to_string) })
}
fn run(cxx: bool, recs: Vec<RawRecord>, fns: Vec<RawFunction>) -> Result<Program, LowerError> {
    run_e(cxx, recs, fns, None)
}
fn chk(res: Result<Program, LowerError>, want: &str) {
    let got = res.expect_err(want).to_string();
    assert!(got.contains(want), "expected `{want}` in `{got}`");
}

#[test]
fn record_field_deferred_record_and_copyable_array_guards() {
    let s_rec = rec("S", 4, vec![fld("bf", 0, Some(4), I32)], C);
    for (rid, idx, nm, want) in [
        ("Ghost", 0, "bf", "Malformed: unknown record `Ghost`"),
        ("S", 9, "bf", "Malformed: record `S` has no field #9"),
        ("S", 0, "wrong", "Malformed: record `S` field #0 is `bf`, not `wrong`"),
        ("S", 0, "bf", "UnsupportedConstruct: bit-field access `S.bf`"),
    ] {
        let m = mem(vr(rec_t("S"), None), rid, idx, nm, C, C);
        let f = f0(vec![d1("S"), RawStmt::Return(Some(rval(m)))]);
        chk(run(C, vec![s_rec.clone()], vec![f]), want);
    }

    // Isolate Member guards from local decls (`record_def` and `record_field`).
    let bad_t = RawType::Unsupported { desc: "bad_f".into() };
    let bad_fs = vec![fld("bf", 0, Some(4), bad_t.clone()), fld("f", 32, None, bad_t)];
    let bad = rec("Bad", 8, bad_fs, C);
    let base_u =
        ex(ptr_t(rec_t("Bad")), C, RawExprKind::Unsupported { desc: "not_reached".into() });
    for (idx, nm, is_bf) in [(0, "bf", X), (1, "f", C)] {
        let f_m = f0(vec![RawStmt::Expr(mem(base_u.clone(), "Bad", idx, nm, X, is_bf))]);
        chk(run(C, vec![bad.clone()], vec![f_m]), "UnsupportedConstruct: type `bad_f`");
    }

    // `require_copyable_value` recurses through `Ty::Array` in `init_into`.
    let mut nc = rec("NC", 4, vec![fld("x", 0, None, I32)], C);
    nc.has_address_dependent_ctor = X;
    let arr_t = RawType::Array { elem: Box::new(rec_t("NC")), len: 2 };
    let u_init = ex(arr_t.clone(), C, RawExprKind::Unsupported { desc: "skipped".into() });
    let f_nc = f0(vec![dv(arr_t, Some(u_init))]);
    chk(run(X, vec![nc], vec![f_nc]), "UnsupportedConstruct: by-value copy of record `NC`");
}

#[test]
fn dense_bits_zero_init_and_union_padding_edges() {
    let imp = |ty: RawType| ex(ty, C, RawExprKind::ImplicitValueInit);
    let zi = |s: &Stmt| matches!(s, Stmt::ZeroInit(pl, Ty::Record(_)) if pl.projs.is_empty());
    let has_zi = |recs, inits| {
        let p = run(X, recs, vec![f0(vec![dv(rec_t("R"), Some(il(rec_t("R"), inits)))])]);
        p.expect("ok").bodies[0].blocks.iter().any(|k| k.stmts.iter().any(zi))
    };

    // Bool + u8 (16b) + unnamed overlapping `:0` bitfield -> whole ZeroInit.
    let f1 =
        vec![fld("b", 0, None, RawType::Bool), fld("", 4, Some(0), I32), fld("c", 8, None, U8)];
    let b_t = ex(RawType::Bool, C, RawExprKind::BoolLit { value: X });
    assert!(has_zi(vec![rec("R", 2, f1, C)], vec![b_t, imp(U8)]));

    // Ptr + Array([u8; 2]) = 80 bits (10 bytes) -> whole ZeroInit.
    let arr2 = RawType::Array { elem: Box::new(U8), len: 2 };
    let nl = Box::new(ex(RawType::NullPtrT, C, RawExprKind::NullptrLit));
    let np = ex(ptr_t(I32), C, RawExprKind::Cast { kind: CastKind::NullToPointer, sub: nl });
    let r2 = rec("R", 10, vec![fld("p", 0, None, ptr_t(I32)), fld("a", 64, None, arr2.clone())], C);
    assert!(has_zi(vec![r2], vec![np, imp(arr2)]));

    // Nested field with tail padding prevents outer `dense_bits` ZeroInit.
    // Keep R 2B so In's 1B+3B tail-pad (not a field gap) kills the mutant.
    let pad_in = rec("In", 4, vec![fld("x", 0, None, U8)], C);
    let r3 = rec("R", 2, vec![fld("i", 0, None, rec_t("In")), fld("y", 8, None, U8)], C);
    let i_in = il(rec_t("In"), vec![ex(U8, C, RawExprKind::IntLit { value: 1 })]);
    assert!(!has_zi(vec![pad_in, r3], vec![i_in, imp(U8)]));

    // Union field forces `dense_bits` -> `None` on aliased partial init.
    let u_rec = rec("U", 4, vec![fld("x", 0, None, I32)], X);
    let s_rec = rec("S", 8, vec![fld("u", 0, None, rec_t("U")), fld("y", 32, None, I32)], C);
    let self_y = rval(mem(vr(rec_t("S"), None), "S", 1, "y", C, C));
    let f_s = f0(vec![dv(rec_t("S"), Some(il(rec_t("S"), vec![imp(rec_t("U")), self_y])))]);
    let want_zi = "UnsupportedConstruct: self-referential partial initializer on padded record";
    chk(run(X, vec![u_rec, s_rec], vec![f_s]), want_zi);
}

#[test]
fn bundle_closure_symbols_stubs_and_ctor_ref_bitfield_guards() {
    // Multi-hop `mutable_records` closure in reverse order `[Top, Mid, Leaf]`.
    let mut r_leaf = rec("Leaf", 4, vec![fld("m", 0, None, I32)], C);
    r_leaf.has_mutable = X;
    let r_mid = rec("Mid", 4, vec![fld("l", 0, None, rec_t("Leaf"))], C);
    let mut r_top = rec("Top", 4, vec![fld("pad", 0, None, I32)], C);
    r_top.base_ids = vec!["Mid".into()];
    let mut c_top = dv(rec_t("Top"), Some(ex(rec_t("Top"), C, RawExprKind::ImplicitValueInit)));
    if let RawStmt::Decl { is_const, .. } = &mut c_top {
        *is_const = X;
    }
    let want_m = "UnsupportedConstruct: const local `v1` has a `mutable` subobject";
    chk(run(X, vec![r_top, r_mid, r_leaf], vec![f0(vec![c_top])]), want_m);

    // `!is_trivially_copyable` blocks copy without dtor or addr-dep ctor.
    let mut r_ntc = rec("Ntc", 4, vec![fld("x", 0, None, I32)], C);
    r_ntc.is_trivially_copyable = C;
    let want_ntc =
        "UnsupportedConstruct: `f`: by-value record `Ntc` that is not trivially copyable";
    chk(run(X, vec![r_ntc], vec![mk_fn("f", V, vec![(rec_t("Ntc"), C)], vec![])]), want_ntc);

    // Unnamed bitfield skipped in `record_named_ref_fields` (ctor `this`).
    let ref_i = RawType::Ref { pointee: Box::new(I32), is_const: C, is_rvalue: C, may_alias: C };
    let r_rb = rec("RefBox", 8, vec![fld("", 0, Some(4), I32), fld("r", 32, None, ref_i)], C);
    let r_out =
        rec("Outer", 12, vec![fld("x", 0, None, I32), fld("b", 32, None, rec_t("RefBox"))], C);
    let this_x = mem(ex(ptr_t(rec_t("Outer")), C, RawExprKind::CxxThis), "Outer", 0, "x", X, C);
    let st = vec![RawStmt::Expr(il(rec_t("RefBox"), vec![this_x]))];
    let mut ctor = mk_fn("Ctor", V, vec![(ptr_t(rec_t("Outer")), X)], st);
    ctor.method_kind = MethodKind::Ctor;
    let fns = vec![ctor, mk_fn("cp", V, vec![(rec_t("Outer"), C)], vec![])];
    let want_o =
        "UnsupportedConstruct: `cp`: by-value record `Outer` that is not trivially copyable";
    chk(run_e(X, vec![r_rb, r_out], fns, Some("cp")), want_o);

    // Undeclared callee, undeclared dtor under `entry`, and global stub guards.
    let call_u = ex(
        V,
        C,
        RawExprKind::Call {
            callee_symbol: Some("undef_fn".into()),
            args: vec![],
            is_indirect: C,
            is_builtin: C,
            implicit_object: None,
            implicit_object_is_ptr: C,
            is_virtual: C,
            param_is_ref: vec![],
            returns_ref: C,
            trivial_assign: C,
        },
    );
    let f_c = f0(vec![RawStmt::Expr(call_u)]);
    chk(run(C, vec![], vec![f_c]), "Malformed: callee `undef_fn` is not declared");
    let mut dtor_st = dv(I32, None);
    if let RawStmt::Decl { dtor_symbol, .. } = &mut dtor_st {
        *dtor_symbol = Some("missing_fn".into());
    }
    let want_d = "Malformed: call to `missing_fn` outside the bundle";
    chk(run_e(X, vec![], vec![mk_fn("main", V, vec![], vec![dtor_st])], Some("main")), want_d);

    let g_rd = |ty: RawType| rval(ex(ty, X, RawExprKind::GlobalRef { symbol: "g".into() }));
    let f_g1 = mk_fn("main", I32, vec![], vec![RawStmt::Return(Some(g_rd(I32)))]);
    let f_col = mk_fn(&format!("{GLOBAL_LOAD_STUB_PREFIX}g"), V, vec![], vec![]);
    chk(run(C, vec![], vec![f_g1.clone(), f_col]), "Malformed: synthesized stub");
    let f_g2 = mk_fn("f2", I64, vec![], vec![RawStmt::Return(Some(g_rd(I64)))]);
    chk(run(C, vec![], vec![f_g1, f_g2]), "read at two types");
}

#[test]
fn inline_union_polymorphic_unlowerable_and_opaque_closure_edges() {
    let u = rec("U", 4, vec![fld("x", 0, None, I32)], X);
    let s_mid = rec("SMid", 4, vec![fld("u", 0, None, rec_t("U"))], C);
    let s_fld = rec("SField", 4, vec![fld("m", 0, None, rec_t("SMid"))], C);
    // Synthetic union in `base_ids` covers `union_records` base guard directly.
    let mut s_base = rec("SBase", 4, vec![], C);
    s_base.base_ids = vec!["U".into()];
    let u_arr = RawType::Array { elem: Box::new(rec_t("U")), len: 2 };
    let s_arr = rec("SArr", 8, vec![fld("a", 0, None, u_arr)], C);
    let recs_u = vec![s_fld, s_mid, s_base, s_arr, u.clone()];
    for (bad_id, want) in [
        ("SField", "record `SField` field `m` contains inline by-value union"),
        ("SBase", "record `SBase` base `U` contains inline by-value union"),
        ("SArr", "record `SArr` field `a` contains inline by-value union"),
    ] {
        chk(run(X, recs_u.clone(), vec![f0(vec![d1(bad_id)])]), want);
    }

    let u2 = rec("U2", 4, vec![fld("u", 0, None, rec_t("U"))], X);
    let want_u2 = "UnsupportedConstruct: union `U2` is used by value";
    chk(run(C, vec![u.clone(), u2], vec![f0(vec![d1("U2")])]), want_u2);

    // Ptr-only unlowerable wrapper is opaque; by-value walks `def.fields`.
    let bad =
        rec("Bad", 8, vec![fld("f", 0, None, RawType::Unsupported { desc: "fn_ptr".into() })], C);
    let wrap = rec("WrapBad", 8, vec![fld("b", 0, None, rec_t("Bad"))], C);
    let prog = run(C, vec![bad.clone(), wrap.clone()], vec![pfn("WrapBad")]).expect("opaque ok");
    assert!(!prog.records.iter().any(|r| r.record_id == "WrapBad"), "WrapBad must be opaque");
    chk(run(C, vec![bad, wrap], vec![f0(vec![d1("WrapBad")])]), "fn_ptr");

    // Polymorphic closure through base_ids and polymorphic union deps.
    let mut pb = rec("PolyB", 8, vec![], C);
    pb.is_polymorphic = X;
    let mut pd = rec("PolyD", 8, vec![], C);
    pd.base_ids = vec!["PolyB".into()];
    chk(run(X, vec![pb.clone(), pd], vec![pfn("PolyD")]), "polymorphic record `PolyB`");
    let u_poly = rec("UPoly", 4, vec![fld("pb", 0, None, rec_t("PolyB"))], X);
    chk(run(X, vec![pb, u_poly], vec![pfn("UPoly")]), "polymorphic record `PolyB`");

    // Bitfield assignment and external signature return track by-value.
    let s_bf = rec("SbfU", 8, vec![fld("a", 0, Some(4), I32), fld("u", 32, None, rec_t("U"))], C);
    let bf_a = mem(rval(vr(ptr_t(rec_t("SbfU")), Some(0))), "SbfU", 0, "a", X, X);
    let rhs = Box::new(ex(I32, C, RawExprKind::IntLit { value: 1 }));
    let bf_asg = ex(
        I32,
        C,
        RawExprKind::Binary { op: BinaryOp::Assign, lhs: Box::new(bf_a), rhs, compute_tys: None },
    );
    let f_bf = mk_fn("f", V, vec![(ptr_t(rec_t("SbfU")), C)], vec![RawStmt::Expr(bf_asg)]);
    chk(run(C, vec![u.clone(), s_bf], vec![f_bf]), "contains inline by-value union");

    let mut f_ret_u = mk_fn("ext_u", rec_t("U"), vec![], vec![]);
    f_ret_u.is_definition = C;
    f_ret_u.body = None;
    let fns_u = vec![mk_fn("main", V, vec![], vec![]), f_ret_u];
    chk(run(X, vec![u], fns_u), "union `U` is used by value");
}
