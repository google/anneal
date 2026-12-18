// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema-edge tests for the raw JSON parsers (`types`, `bundle`, `expr`,
//! `stmt`) plus `LowerError` display and `ir` helper invariants.

use anneal_lower_cpp::{
    error::LowerError,
    ir::{AbiAlignTable, Place, Proj, Sign, Ty, Width},
    raw::{
        parse_bundle, parse_expr, parse_stmt, parse_type, ArithOp, BinaryOp, CastKind, MethodKind,
        RawCtorInit, RawExprKind, RawPassing, RawStmt, RawType, UnaryOp,
    },
};
use serde_json::{json, Value};

fn as_err(e: &LowerError) -> &dyn std::error::Error {
    e
}

fn assert_schema(res: anneal_lower_cpp::error::Result<impl std::fmt::Debug>, needle: &str) {
    let err = res.expect_err("expected Schema error");
    assert_eq!(err.kind_name(), "Schema", "unexpected {err}");
    assert!(err.to_string().contains(needle), "missing `{needle}` in `{err}`");
}

fn i32_raw() -> Value {
    json!({"kind": "int", "bits": 32, "signed": true})
}

fn ex(kind: &str, cat: &str, extra: Value) -> Value {
    let mut obj = json!({"kind": kind, "ty": i32_raw(), "value_category": cat});
    if let (Some(d), Some(s)) = (obj.as_object_mut(), extra.as_object()) {
        d.extend(s.iter().map(|(k, v)| (k.clone(), v.clone())));
    }
    obj
}

fn int_expr(v: i128) -> Value {
    ex("int_lit", "prvalue", json!({"value_str": v.to_string(), "bits": 32, "signed": true}))
}

fn base_bundle() -> Value {
    let lp = json!({
        "is_cplusplus": true, "lang_standard": "c++20", "pointer_width_bits": 64,
        "char_is_signed": true, "strict_aliasing": true, "signed_overflow": "ub",
        "exceptions_enabled": false, "fast_math": false, "little_endian": true
    });
    json!({
        "schema_version": 1, "tu_main_file": "u.cpp", "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": lp, "records": [], "functions": []
    })
}

fn bad_ex(kind: &str, cat: &str, extra: Value, needle: &str) {
    assert_schema(parse_expr(&ex(kind, cat, extra)), needle);
}

fn bad_pr(kind: &str, extra: Value, needle: &str) {
    bad_ex(kind, "prvalue", extra, needle);
}

macro_rules! check_pairs {
    ($f:expr, $($k:expr => $w:expr),* $(,)?) => {{
        $( $f($k, $w); )*
    }};
}

fn minimal_fn() -> Value {
    json!({
        "symbol": "f", "unmangled_name": "f", "is_definition": false,
        "return_ty": {"kind": "void"}, "params": [],
        "abi_witness": {"cc": "c", "return_passing": {"kind": "ignore"}, "param_passing": []}
    })
}

#[test]
fn lower_error_variants_kind_name_and_display() {
    use LowerError as E;
    let chk = |err: E, k: &str, d: &str| {
        assert_eq!((err.kind_name(), err.to_string()), (k, format!("{k}: {d}")));
        assert!(as_err(&err).source().is_none());
    };
    chk(E::Json { detail: "eof".into() }, "Json", "eof");
    chk(E::Schema { detail: "bad".into() }, "Schema", "bad");
    chk(E::UnsupportedLangPolicy { detail: "eh".into() }, "UnsupportedLangPolicy", "eh");
    chk(E::UnsequencedSideEffects { detail: "seq".into() }, "UnsequencedSideEffects", "seq");
    chk(E::UnsupportedConstruct { detail: "va".into() }, "UnsupportedConstruct", "va");
    chk(E::AbiMismatch { detail: "cc".into() }, "AbiMismatch", "cc");
    chk(E::Malformed { detail: "ret".into() }, "Malformed", "ret");
}

#[test]
fn ir_width_align_table_policy_types_and_places() {
    for (b, w) in
        [(8, Width::W8), (16, Width::W16), (32, Width::W32), (64, Width::W64), (128, Width::W128)]
    {
        assert_eq!((Width::from_bits(b), u64::from(w.bits())), (Some(w), b));
    }
    for b in [0, 24, 256] {
        assert_eq!(Width::from_bits(b), None);
    }
    let nat = AbiAlignTable::LP64_NATURAL;
    let al = [
        nat.i8_align_log2,
        nat.i16_align_log2,
        nat.i32_align_log2,
        nat.i64_align_log2,
        nat.i128_align_log2,
        nat.ptr_align_log2,
        nat.aggregate_align_log2,
    ];
    assert_eq!(al, [0, 1, 2, 3, 4, 3, 0]);

    assert_eq!(Ty::I32.int_parts(), Some((Width::W32, Sign::Signed, false)));
    assert_eq!(Ty::U32.int_parts(), Some((Width::W32, Sign::Unsigned, false)));
    assert_eq!(Ty::I64.int_parts(), Some((Width::W64, Sign::Signed, false)));
    assert_eq!(Ty::Bool.int_parts(), None);
    let ptr = Ty::Ptr(Box::new(Ty::I32), true, false, false);
    assert_eq!((ptr.pointee(), Ty::Void.pointee()), (Some(&Ty::I32), None));

    let pl = Place::local(3).with(Proj::Deref).with(Proj::Field("f".into(), 1, Ty::I32));
    let pl = pl.with(Proj::Index(Ty::U32, 2)).with(Proj::Bitfield("R".into(), 0, 8, 4, true));
    assert_eq!((pl.base, pl.projs.len()), (3, 4));
}

#[test]
fn raw_parse_type_and_bundle_schema_edges() {
    use RawPassing as RP;
    use RawType as RT;
    let i8_j = json!({"kind": "int", "bits": 8, "signed": true});
    let i8_t = RT::Int { bits: 8, signed: true, is_char_like: false };
    let ptr_j = json!({
        "kind": "ptr", "pointee": {"kind": "bool"},
        "is_const": true, "is_restrict": false, "may_alias": true
    });
    let ref_j = json!({"kind": "ref", "pointee": i8_j, "is_const": true, "is_rvalue": true});
    let pt = |v, w| assert_eq!(parse_type(&v).unwrap(), w);
    pt(json!({"kind": "void"}), RT::Void);
    pt(json!({"kind": "bool"}), RT::Bool);
    pt(i8_j, i8_t.clone());
    pt(json!({"kind": "nullptr_t"}), RT::NullPtrT);
    pt(json!({"kind": "record", "id": "S"}), RT::Record { id: "S".into() });
    pt(json!({"kind": "unsupported", "desc": "v"}), RT::Unsupported { desc: "v".into() });
    let p_w = RT::Ptr {
        pointee: Box::new(RT::Bool),
        is_const: true,
        is_restrict: false,
        may_alias: true,
    };
    let a_w = RT::Array { elem: Box::new(RT::Void), len: 4 };
    let r_w =
        RT::Ref { pointee: Box::new(i8_t), is_const: true, is_rvalue: true, may_alias: false };
    pt(ptr_j, p_w);
    pt(json!({"kind": "array", "elem": {"kind": "void"}, "len": 4}), a_w);
    pt(ref_j, r_w);
    let bt = |v, n| assert_schema(parse_type(&v), n);
    bt(json!(42), "type: expected object");
    bt(json!({}), "missing field `kind`");
    bt(json!({"kind": "float"}), "unknown type kind `float`");
    bt(json!({"kind": "int", "bits": "8", "signed": true}), "must be a non-negative integer");
    bt(json!({"kind": "int", "bits": 8, "signed": 1}), "must be a bool");
    bt(json!({"kind": "record", "id": 9}), "must be a string");

    assert_eq!(parse_bundle("{bad").unwrap_err().kind_name(), "Json");
    assert_schema(parse_bundle("[]"), "bundle: expected object");
    let mut bad_ver = base_bundle();
    bad_ver["schema_version"] = json!(2);
    assert_schema(parse_bundle(&bad_ver.to_string()), "unsupported schema_version 2");

    let mut b = base_bundle();
    let fld =
        json!({"name": "bf", "offset_bits": 0, "bit_width": 3, "ty": i32_raw(), "is_const": false});
    b["records"] = json!([{
        "id": "R", "is_union": false, "size_bytes": 4, "align_bytes": 4,
        "fields": [fld], "bases": [{"record_id": "Base"}], "dtor_symbol": "d"
    }]);
    let mut f = minimal_fn();
    f["method_kind"] = json!("ctor");
    f["is_definition"] = json!(true);
    f["body_stmt"] = json!({"kind": "null_stmt"});
    f["abi_witness"] = json!({
        "cc": "c", "return_passing": {"kind": "custom", "desc": "sret"},
        "param_passing": [
            {"kind": "direct_int", "bits": 32}, {"kind": "extend_int", "bits": 8},
            {"kind": "direct_ptr"}, {"kind": "mystery"}
        ]
    });
    f["ctor_inits"] = json!([
        {"kind": "field", "record_id": "R", "field_idx": 0, "init": int_expr(1)},
        {"kind": "base", "record_id": "B", "offset_bytes": 8, "init": int_expr(2)},
        {"kind": "other_init", "desc": "delegate"}
    ]);
    f["member_dtors"] = json!([{"record_id": "M", "field_idx": 1, "dtor_symbol": "~M"}]);
    f["base_dtors"] = json!([{"record_id": "B", "offset_bytes": 16, "dtor_symbol": "~B"}]);
    b["functions"] = json!([f]);
    let parsed = parse_bundle(&b.to_string()).unwrap();
    let pr = &parsed.records[0];
    assert_eq!(pr.base_ids, vec!["Base".to_string()]);
    assert_eq!(pr.dtor_symbol.as_deref(), Some("d"));
    assert_eq!(pr.fields[0].bit_width, Some(3));
    let pf = &parsed.functions[0];
    assert_eq!(pf.method_kind, MethodKind::Ctor);
    assert_eq!(pf.abi_witness.return_passing, RP::Other { desc: "custom:sret".into() });
    assert!(matches!(
        pf.abi_witness.param_passing.as_slice(),
        [RP::DirectInt { bits: 32 }, RP::ExtendInt { bits: 8 }, RP::DirectPtr, RP::Other { desc }]
            if desc == "mystery"
    ));
    assert!(matches!(pf.ctor_inits[0], RawCtorInit::Field { field_idx: 0, .. }));
    assert!(matches!(pf.ctor_inits[1], RawCtorInit::Base { offset_bytes: 8, .. }));
    assert!(matches!(pf.ctor_inits[2], RawCtorInit::Unsupported { .. }));
    let dtors = (pf.subobject_dtors[0].field_idx, pf.subobject_dtors[1].offset_bytes);
    assert_eq!(dtors, (Some(1), Some(16)));

    let bad_fn = |k: &str, v: Value, needle: &str| {
        let (mut bb, mut ff) = (base_bundle(), minimal_fn());
        ff[k] = v;
        bb["functions"] = json!([ff]);
        assert_schema(parse_bundle(&bb.to_string()), needle);
    };
    bad_fn("is_definition", json!(true), "is_definition disagrees");
    bad_fn("method_kind", json!("weird"), "unknown method_kind `weird`");
    bad_fn("ctor_inits", json!(1), "ctor_inits must be an array");
    bad_fn("member_dtors", json!("bad"), "member_dtors must be an array");

    let rec0 =
        json!({"id": "R", "is_union": false, "size_bytes": 1, "align_bytes": 1, "fields": []});
    let fld_bad = json!([{
        "name": "x", "offset_bits": 0, "bit_width": "x", "ty": {"kind": "bool"}, "is_const": false
    }]);
    let bad_rec = |k: &str, v: Value, n: &str| {
        let (mut br, mut r) = (base_bundle(), rec0.clone());
        r[k] = v;
        br["records"] = json!([r]);
        assert_schema(parse_bundle(&br.to_string()), n);
    };
    bad_rec("bases", json!(9), "bases must be an array");
    bad_rec("dtor_symbol", json!(5), "dtor_symbol must be a string or null");
    bad_rec("fields", fld_bad, "bit_width must be an integer or null");
}

#[test]
fn raw_parse_expr_operators_casts_and_schema_edges() {
    let i_ty = i32_raw();
    let xv = parse_expr(&ex("var_ref", "xvalue", json!({"var_id": 1, "is_param": false}))).unwrap();
    assert!(xv.is_lvalue && matches!(xv.kind, RawExprKind::VarRef { var_id: 1, .. }));
    let bad_cat = parse_expr(&ex("cxx_this", "glvalue_x", json!({}))).unwrap();
    assert!(!bad_cat.is_lvalue && matches!(bad_cat.kind, RawExprKind::Unsupported { .. }));

    let i128_min = parse_expr(&json!({
        "kind": "int_lit", "ty": {"kind": "int", "bits": 128, "signed": true},
        "value_category": "prvalue", "value_str": i128::MIN.to_string(), "bits": 128, "signed": true
    }))
    .unwrap();
    assert!(matches!(i128_min.kind, RawExprKind::IntLit { value } if value == i128::MIN));

    use ArithOp as A;
    use BinaryOp as B;
    use CastKind as C;
    use UnaryOp as U;
    let chk_u = |raw_u, want| {
        let e = parse_expr(&ex("unary_op", "prvalue", json!({"op": raw_u, "sub": int_expr(1)})))
            .unwrap();
        assert!(matches!(e.kind, RawExprKind::Unary { op, .. } if op == want));
    };
    check_pairs!(
        chk_u, "plus" => U::Plus, "minus" => U::Minus, "bit_not" => U::BitNot,
        "log_not" => U::LogNot, "addr_of" => U::AddrOf, "deref" => U::Deref,
        "pre_inc" => U::PreInc, "pre_dec" => U::PreDec, "post_inc" => U::PostInc,
        "post_dec" => U::PostDec,
    );

    let chk_b = |raw_b, want| {
        let pay = json!({
            "op": raw_b, "lhs": int_expr(1), "rhs": int_expr(2),
            "compute_lhs_ty": i_ty, "compute_result_ty": i_ty
        });
        let e = parse_expr(&ex("binary_op", "prvalue", pay)).unwrap();
        assert!(matches!(e.kind, RawExprKind::Binary { op, .. } if op == want));
    };
    check_pairs!(
        chk_b, "add" => B::Add, "sub" => B::Sub, "mul" => B::Mul, "div" => B::Div,
        "rem" => B::Rem, "shl" => B::Shl, "shr" => B::Shr, "bit_and" => B::BitAnd,
        "bit_or" => B::BitOr, "bit_xor" => B::BitXor, "eq" => B::Eq, "ne" => B::Ne,
        "lt" => B::Lt, "le" => B::Le, "gt" => B::Gt, "ge" => B::Ge,
        "log_and" => B::LogAnd, "log_or" => B::LogOr, "comma" => B::Comma, "assign" => B::Assign,
        "add_assign" => B::CompoundAssign(A::Add), "sub_assign" => B::CompoundAssign(A::Sub),
        "mul_assign" => B::CompoundAssign(A::Mul), "div_assign" => B::CompoundAssign(A::Div),
        "rem_assign" => B::CompoundAssign(A::Rem), "shl_assign" => B::CompoundAssign(A::Shl),
        "shr_assign" => B::CompoundAssign(A::Shr), "and_assign" => B::CompoundAssign(A::BitAnd),
        "or_assign" => B::CompoundAssign(A::BitOr), "xor_assign" => B::CompoundAssign(A::BitXor),
    );

    let chk_c = |ck, want| {
        let e = parse_expr(&ex("cast", "prvalue", json!({"cast_kind": ck, "sub": int_expr(0)})))
            .unwrap();
        assert!(matches!(e.kind, RawExprKind::Cast { kind, .. } if kind == want));
    };
    check_pairs!(
        chk_c, "lvalue_to_rvalue" => C::LvalueToRvalue, "integral_cast" => C::IntegralCast,
        "int_to_bool" => C::IntToBool, "bool_to_int" => C::BoolToInt, "bit_cast" => C::BitCast,
        "null_to_pointer" => C::NullToPointer, "array_to_pointer_decay" => C::ArrayToPointerDecay,
        "pointer_cast" => C::PointerCast, "noop" => C::Noop, "to_void" => C::ToVoid,
        "ptr_to_bool" => C::PtrToBool, "constructor_conversion" => C::ConstructorConversion,
        "user_defined_conversion" => C::UserDefinedConversion,
    );
    let dtb_p =
        json!({"cast_kind": "derived_to_base", "base_offset_bytes": 16, "sub": int_expr(0)});
    let dtb = parse_expr(&ex("cast", "prvalue", dtb_p)).unwrap();
    assert!(matches!(
        dtb.kind,
        RawExprKind::Cast { kind: C::DerivedToBase { offset_bytes: 16 }, .. }
    ));
    let z = int_expr(0);
    let unk =
        parse_expr(&ex("cast", "prvalue", json!({"cast_kind": "dyn_cast", "sub": &z}))).unwrap();
    assert!(matches!(unk.kind, RawExprKind::Unsupported { .. }));

    let call_p = json!({
        "callee_symbol": "g", "args": [int_expr(3)], "is_indirect": false,
        "implicit_object": int_expr(4), "param_is_ref": [true]
    });
    let call_e = parse_expr(&ex("call", "prvalue", call_p)).unwrap();
    assert!(matches!(call_e.kind, RawExprKind::Call { implicit_object: Some(_), .. }));
    let init_p = json!({"is_const": true, "inits": [], "union_field_idx": 0, "array_filler": &z});
    let init = parse_expr(&ex("init_list", "prvalue", init_p)).unwrap();
    assert!(matches!(
        init.kind,
        RawExprKind::InitList { has_union_field: true, array_filler: Some(_), .. }
    ));

    bad_pr("int_lit", json!({"value_str": "bad", "bits": 32, "signed": true}), "not a decimal");
    bad_pr("int_lit", json!({"value_str": "1", "bits": 64, "signed": true}), "bits/signed");
    bad_ex("var_ref", "lvalue", json!({"var_id": 0, "is_param": true, "param_idx": "x"}), "u32");
    bad_pr("unary_op", json!({"op": "tilde_x", "sub": &z}), "unknown unary op");
    bad_pr("binary_op", json!({"op": "x", "lhs": &z, "rhs": int_expr(1)}), "unknown binary");
    bad_pr("cast", json!({"cast_kind": "derived_to_base", "sub": &z}), "base_offset_bytes");
    bad_pr("call", json!({"callee_symbol": 5, "args": [], "is_indirect": false}), "string or null");
    bad_pr("call", json!({"args": [], "is_indirect": false, "param_is_ref": [1]}), "booleans");
    bad_pr("bind_temporary", json!({"sub": int_expr(0), "dtor_symbol": "~T"}), "is_const");
    bad_pr("bogus_expr", json!({}), "unknown expr kind");
}

#[test]
fn raw_parse_stmt_all_variants_and_schema_edges() {
    let i_ty = i32_raw();
    let nul = json!({"kind": "null_stmt"});
    let decl_a = json!({
        "kind": "decl_stmt", "var_id": 0, "name": "a", "ty": i_ty,
        "init": int_expr(1), "is_const": true, "dtor_symbol": null
    });
    let stmts = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_group", "decls": [decl_a, {"kind": "unsupported_stmt", "desc": "vla"}]},
            {"kind": "if", "cond": int_expr(1), "then_branch": nul, "else_branch": nul},
            {"kind": "while", "cond": int_expr(1), "body": {"kind": "break"}},
            {"kind": "do_while", "body": {"kind": "continue"}, "cond": int_expr(0)},
            {
                "kind": "for", "init": nul, "cond": int_expr(1), "inc": int_expr(2),
                "body": {"kind": "expr_stmt", "expr": int_expr(3)}
            },
            {"kind": "switch", "cond": int_expr(0), "body": {"kind": "compound", "stmts": [
                {"kind": "case", "value_str": "-7", "sub": {"kind": "goto", "label": "end"}},
                {"kind": "default", "sub": nul}
            ]}},
            {"kind": "label", "label": "end", "sub": {"kind": "return", "expr": int_expr(0)}},
            {"kind": "return"}
        ]
    });
    let RawStmt::Compound(items) = parse_stmt(&stmts).unwrap() else { panic!("expected compound") };
    assert_eq!(items.len(), 8);
    assert!(matches!(&items[0], RawStmt::DeclGroup(d) if d.len() == 2));
    assert!(matches!(items[7], RawStmt::Return(None)));

    let hi_id = u64::from(u32::MAX) + 1;
    let bad_decl =
        json!({"kind": "decl_stmt", "var_id": hi_id, "name": "x", "ty": i_ty, "is_const": false});
    let bs = |v, n| assert_schema(parse_stmt(&v), n);
    bs(json!({"kind": "decl_group", "decls": [{"kind": "break"}]}), "decl_group element");
    bs(bad_decl, "exceeds u32");
    bs(json!({"kind": "case", "value_str": "nope", "sub": nul}), "not a decimal integer");
    bs(json!({"kind": "mystery_stmt"}), "unknown stmt kind");
}
