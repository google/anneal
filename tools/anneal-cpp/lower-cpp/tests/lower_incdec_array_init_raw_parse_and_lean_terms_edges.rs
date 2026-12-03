// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `ir/lean_terms` escaping and rendering, `incdec` and
//! compound-assignment lvalue lowering, `switch`/jump/array-filler diagnostics,
//! SSENF `array_subscript` checks, and `raw` schema error rejections.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    ir::{BinOp, Expr, Program, Sign, Stmt, Ty, Width},
    lower_bundle_json, lower_bundle_json_to_lean, EmitOptions, LowerError, Options,
};
use serde_json::{json, Value};

fn int_ty(bits: u64, signed: bool) -> Value {
    json!({"kind": "int", "bits": bits, "signed": signed, "is_char_like": false})
}
fn i32_t() -> Value {
    int_ty(32, true)
}
fn void_t() -> Value {
    json!({"kind": "void"})
}
fn ptr_ty(pointee: Value) -> Value {
    json!({
        "kind": "ptr", "pointee": pointee,
        "is_const": false, "is_restrict": false, "may_alias": false
    })
}
fn arr_ty(elem: Value, len: u64) -> Value {
    json!({"kind": "array", "elem": elem, "len": len})
}
fn lit32(value: i64) -> Value {
    json!({
        "kind": "int_lit", "value_str": value.to_string(),
        "bits": 32, "signed": true, "ty": i32_t(), "value_category": "prvalue"
    })
}
fn var_ref(var_id: u32, param_idx: Option<u32>, ty: Value) -> Value {
    json!({
        "kind": "var_ref", "var_id": var_id, "is_param": param_idx.is_some(),
        "param_idx": param_idx, "ty": ty, "value_category": "lvalue"
    })
}
fn cast_expr(kind: &str, sub: Value, ty: Value) -> Value {
    json!({"kind": "cast", "cast_kind": kind, "sub": sub, "ty": ty, "value_category": "prvalue"})
}
fn unop(op: &str, sub: Value, ty: Value, cat: &str) -> Value {
    json!({"kind": "unary_op", "op": op, "sub": sub, "ty": ty, "value_category": cat})
}
fn binop(op: &str, lhs: Value, rhs: Value, ty: Value, cat: &str) -> Value {
    json!({"kind": "binary_op", "op": op, "lhs": lhs, "rhs": rhs, "ty": ty, "value_category": cat})
}
fn decl_stmt(var_id: u32, name: &str, ty: Value, init: Option<Value>) -> Value {
    json!({
        "kind": "decl_stmt", "var_id": var_id, "name": name,
        "ty": ty, "init": init, "is_const": false
    })
}
fn expr_stmt(expr: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": expr})
}
fn cmpd(stmts: Value) -> Value {
    json!({"kind": "compound", "stmts": stmts})
}
fn fn_def(
    sym: &str,
    ret: Value,
    params: Value,
    rp: Value,
    pp: Value,
    body: Option<Value>,
) -> Value {
    json!({
        "symbol": sym, "unmangled_name": sym, "is_definition": body.is_some(),
        "return_ty": ret, "params": params,
        "abi_witness": {"cc": "c", "return_passing": rp, "param_passing": pp},
        "body_stmt": body
    })
}
fn bundle_val(is_cxx: bool, records: Value, functions: Value) -> Value {
    json!({
        "schema_version": 1, "tu_main_file": "test.cc",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": is_cxx, "lang_standard": if is_cxx { "c++20" } else { "c11" },
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": false,
            "signed_overflow": "iso_ub", "exceptions_enabled": false, "fast_math": false,
            "little_endian": true
        },
        "records": records, "functions": functions
    })
}
fn wrap_stmts(is_cxx: bool, stmts: Value) -> Value {
    let f =
        fn_def("neg", void_t(), json!([]), json!({"kind": "ignore"}), json!([]), Some(cmpd(stmts)));
    bundle_val(is_cxx, json!([]), json!([f]))
}
fn assert_err(bundle: &Value, expected_kind: &str, needle: &str) {
    let txt = bundle.to_string();
    match lower_bundle_json(&txt, &Options::default()) {
        Err(err) => {
            assert_eq!(err.kind_name(), expected_kind, "wrong error kind: {err:?}");
            let msg = err.to_string();
            assert!(msg.contains(needle), "expected {needle:?} in {msg:?}");
        }
        Ok(_) => panic!("expected {expected_kind} containing {needle:?}, got Ok"),
    }
}

#[test]
fn lean_terms_comment_escapes_ops_calls_and_namespace_edges() {
    let bool_t = json!({"kind": "bool"});
    let arr_t = arr_ty(i32_t(), 2);
    let p0 = cast_expr("lvalue_to_rvalue", var_ref(1, Some(0), i32_t()), i32_t());
    let p1 = cast_expr("lvalue_to_rvalue", var_ref(2, Some(1), i32_t()), i32_t());
    let call_e = |sym: &str, ty: Value| {
        json!({
            "kind": "call", "callee_symbol": sym, "args": [],
            "is_indirect": false, "ty": ty, "value_category": "prvalue"
        })
    };
    let arr_init = json!({
        "kind": "init_list", "inits": [lit32(1), lit32(2)],
        "is_const": false, "ty": arr_t, "value_category": "prvalue"
    });
    let arr_ptr =
        cast_expr("array_to_pointer_decay", var_ref(3, None, arr_t.clone()), ptr_ty(i32_t()));
    let sub_e = json!({
        "kind": "array_subscript", "base": arr_ptr,
        "idx": lit32(0), "ty": i32_t(), "value_category": "lvalue"
    });
    let cmp_e = |op| binop(op, p0.clone(), p1.clone(), bool_t.clone(), "prvalue");
    let u_op = |op| unop(op, p0.clone(), i32_t(), "prvalue");
    let neg_sum = binop("add", u_op("minus"), u_op("bit_not"), i32_t(), "prvalue");
    let body = cmpd(json!([
        decl_stmt(3, "arr", arr_t, Some(arr_init)),
        expr_stmt(binop("assign", sub_e, lit32(3), i32_t(), "lvalue")),
        expr_stmt(call_e("ext_void", void_t())),
        decl_stmt(4, "ext_v", i32_t(), Some(call_e("ext_i32", i32_t()))),
        decl_stmt(5, "le", bool_t.clone(), Some(cmp_e("le"))),
        decl_stmt(6, "ge", bool_t.clone(), Some(cmp_e("ge"))),
        {"kind": "return", "expr": neg_sum}
    ]));
    let params = json!([
        {"name": "a", "ty": i32_t(), "is_const": false},
        {"name": "b", "ty": i32_t(), "is_const": false}
    ]);
    let d32 = json!({"kind": "direct_int", "bits": 32});
    let fns = json!([
        fn_def("fn_x\x07_\u{1f600}", i32_t(), params, d32.clone(), json!([d32, d32]), Some(body)),
        fn_def("ext_void", void_t(), json!([]), json!({"kind": "ignore"}), json!([]), None),
        fn_def("ext_i32", i32_t(), json!([]), d32, json!([]), None)
    ]);
    let bundle = bundle_val(true, json!([]), fns).to_string();
    let lean = lower_bundle_json_to_lean(&bundle, &EmitOptions::default())
        .unwrap_or_else(|err| panic!("unexpected emit failure: {err:?}"));
    for needle in [
        "/-- `fn_x?_?` -/",
        "\"fn_x\\x07_\u{1f600}\"",
        "(CppProjElem.index (CppTy.int CppIntWidth.w32 Signedness.signed false)",
        "CppUnOp.neg",
        "CppUnOp.bitNot",
        "CppBinOp.le",
        "CppBinOp.ge",
        "CppTerminator.call \"ext_void\" [] none",
        "CppTerminator.call \"ext_i32\" [] (some ({ base :=",
    ] {
        assert!(lean.contains(needle), "missing {needle:?} in Lean:\n{lean}");
    }
    let bad_opts = EmitOptions { namespace: "1bad".to_owned(), lower: Options::default() };
    let res = lower_bundle_json_to_lean(&bundle, &bad_opts);
    match &res {
        Err(LowerError::Malformed { detail }) => {
            assert!(detail.contains("not a valid Lean namespace"), "unexpected detail: {detail}");
        }
        other => panic!("expected invalid Lean namespace Malformed, got {other:?}"),
    }
}

#[test]
fn incdec_compound_lvalue_array_filler_and_control_flow_edges() {
    let u64_t = int_ty(64, false);
    let rec_t = json!({"kind": "record", "id": "struct.Bits"});
    let bits_rec = json!([{
        "id": "struct.Bits", "is_union": false, "size_bytes": 8, "align_bytes": 8,
        "fields": [{
            "name": "bf", "offset_bits": 0, "bit_width": 32, "ty": u64_t, "is_const": false
        }]
    }]);
    let mod_lhs = json!({
        "kind": "binary_op", "op": "rem_assign", "lhs": var_ref(2, None, i32_t()),
        "rhs": lit32(3), "compute_lhs_ty": i32_t(),
        "compute_result_ty": i32_t(), "ty": i32_t(), "value_category": "lvalue"
    });
    let bf_mem = json!({
        "kind": "member", "base": var_ref(3, None, rec_t.clone()), "is_arrow": false,
        "field_name": "bf", "record_id": "struct.Bits", "field_idx": 0,
        "is_bitfield": true, "ty": u64_t, "value_category": "lvalue"
    });
    let pre_lhs = unop("pre_inc", var_ref(2, None, i32_t()), i32_t(), "lvalue");
    let p_ref = var_ref(1, Some(0), ptr_ty(i32_t()));
    let body = cmpd(json!([
        decl_stmt(2, "x", i32_t(), Some(lit32(4))),
        decl_stmt(3, "s", rec_t, None),
        expr_stmt(unop("addr_of", mod_lhs, ptr_ty(i32_t()), "prvalue")),
        expr_stmt(unop("addr_of", pre_lhs, ptr_ty(i32_t()), "prvalue")),
        expr_stmt(unop("post_inc", bf_mem, u64_t, "prvalue")),
        expr_stmt(unop("post_dec", p_ref, ptr_ty(i32_t()), "prvalue"))
    ]));
    let p_param = json!([{"name": "p", "ty": ptr_ty(i32_t()), "is_const": false}]);
    let ig = json!({"kind": "ignore"});
    let dp = json!([{"kind": "direct_ptr"}]);
    let fn_step = fn_def("step", void_t(), p_param, ig.clone(), dp.clone(), Some(body));
    let txt = bundle_val(true, bits_rec, json!([fn_step])).to_string();
    let prog: Program = lower_bundle_json(&txt, &Options::default())
        .unwrap_or_else(|err| panic!("expected Ok lowering, got {err:?}"));
    let assigns: Vec<&Expr> = prog.bodies[0]
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .filter_map(|s| if let Stmt::Assign(_, _, e) = s { Some(e) } else { None })
        .collect();
    let has = |pred: fn(&Expr) -> bool, label: &str| {
        assert!(assigns.iter().any(|e| pred(e)), "missing {label}: {assigns:#?}");
    };
    has(|e| matches!(e, Expr::Binary(BinOp::Rem, ..)), "Rem assign");
    has(
        |e| matches!(e, Expr::Binary(BinOp::Add, Ty::Int(Width::W32, Sign::Signed, false), ..)),
        "pre_inc Add",
    );
    has(
        |e| {
            matches!(
                e,
                Expr::IntCast(Width::W32, Sign::Unsigned, Width::W64, Sign::Unsigned, false, b)
                    if matches!(
                        b.as_ref(),
                        Expr::Binary(BinOp::Add, Ty::Int(Width::W32, Sign::Unsigned, _), ..)
                    )
            )
        },
        "U32 bitfield promotion",
    );
    fn is_neg1(o: &Expr) -> bool {
        matches!(o, Expr::ConstInt(_, _, _, -1))
    }
    has(|e| matches!(e, Expr::PtrAdd(_, _, _, o) if is_neg1(o)), "PtrAdd -1");

    let arr_t = arr_ty(i32_t(), 2);
    let bad_init = json!({
        "kind": "init_list", "inits": [lit32(1)], "array_filler": lit32(0),
        "is_const": false, "ty": arr_t, "value_category": "prvalue"
    });
    let esc_stmt = cmpd(json!([
        decl_stmt(10, "esc", i32_t(), None),
        expr_stmt(unop("addr_of", var_ref(10, None, i32_t()), ptr_ty(i32_t()), "prvalue"))
    ]));
    let static_ref = json!({
        "kind": "decl_stmt", "var_id": 10, "name": "sr", "ty": i32_t(),
        "init": lit32(1), "is_const": true, "is_ref": true, "is_static_const": true
    });
    let nrvo_dtor = json!({
        "kind": "decl_stmt", "var_id": 10, "name": "nv", "ty": i32_t(),
        "init": null, "is_const": false, "is_nrvo": true, "dtor_symbol": "~S"
    });
    let live_dtor = json!({
        "kind": "decl_stmt", "var_id": 10, "name": "d", "ty": i32_t(),
        "init": null, "is_const": false, "dtor_symbol": "~D"
    });
    let null_s = json!({"kind": "null_stmt"});
    let goto_dtor = json!([
        live_dtor,
        {"kind": "goto", "label": "l"},
        {"kind": "label", "label": "l", "sub": null_s}
    ]);
    let bool_lit = json!({
        "kind": "bool_lit", "value": true, "ty": {"kind": "bool"}, "value_category": "prvalue"
    });
    let i8_lit = json!({
        "kind": "int_lit", "value_str": "0", "bits": 8, "signed": true,
        "ty": int_ty(8, true), "value_category": "prvalue"
    });
    let two_def =
        cmpd(json!([{"kind": "default", "sub": null_s}, {"kind": "default", "sub": null_s}]));
    let sw = |cond, body| json!([{"kind": "switch", "cond": cond, "body": body}]);
    let bad_case = json!({"kind": "case", "value_str": "200", "sub": null_s});
    let case1 = json!([{"kind": "case", "value_str": "1", "sub": null_s}]);
    let unk_rec =
        json!([{"name": "m", "ty": {"kind": "record", "id": "struct.Missing"}, "is_const": false}]);
    let unk_fn = fn_def("unk", void_t(), unk_rec, ig, dp, Some(cmpd(json!([]))));
    assert_err(&bundle_val(true, json!([]), json!([unk_fn])), "Malformed", "unknown record");
    let (unsup, mal) = ("UnsupportedConstruct", "Malformed");
    for (is_cxx, stmts, kind, needle) in [
        (true, json!([decl_stmt(10, "a", arr_t.clone(), Some(bad_init))]), unsup, "array filler"),
        (true, json!([static_ref]), unsup, "static local reference"),
        (true, json!([nrvo_dtor]), unsup, "named-return-value local"),
        (false, json!([esc_stmt]), unsup, "declared in a nested scope"),
        (true, goto_dtor, unsup, "non-trivial destructor is live"),
        (true, sw(bool_lit, null_s.clone()), mal, "switch on a non-integer"),
        (true, sw(lit32(0), two_def), mal, "switch with two default labels"),
        (true, sw(i8_lit, bad_case), mal, "case value 200 does not fit"),
        (true, case1, mal, "case label outside"),
        (true, json!([{"kind": "break"}]), mal, "outside a loop or switch"),
        (true, json!([{"kind": "continue"}]), mal, "`continue` outside a loop"),
    ] {
        assert_err(&wrap_stmts(is_cxx, stmts), kind, needle);
    }

    let assign_i =
        |v: i64| binop("assign", var_ref(11, None, i32_t()), lit32(v), i32_t(), "lvalue");
    let arr_ptr =
        cast_expr("array_to_pointer_decay", var_ref(10, None, arr_t.clone()), ptr_ty(i32_t()));
    let base_comma = binop("comma", assign_i(0), arr_ptr, ptr_ty(i32_t()), "prvalue");
    let unseq_sub = json!({
        "kind": "array_subscript", "base": base_comma,
        "idx": assign_i(1), "ty": i32_t(), "value_category": "lvalue"
    });
    let unseq_b = wrap_stmts(
        false,
        json!([
            decl_stmt(10, "a", arr_t, None),
            decl_stmt(11, "i", i32_t(), Some(lit32(0))),
            expr_stmt(cast_expr("lvalue_to_rvalue", unseq_sub, i32_t()))
        ]),
    );
    assert_err(&unseq_b, "UnsequencedSideEffects", "array subscript");
}

#[test]
fn raw_bundle_record_expr_and_stmt_schema_rejections() {
    let field_f = json!({
        "name": "f", "offset_bits": 0, "bit_width": null, "ty": i32_t(), "is_const": false
    });
    let rec = json!({
        "id": "struct.R", "is_union": false, "size_bytes": 4, "align_bytes": 4,
        "fields": [field_f]
    });
    let mut base = wrap_stmts(true, json!([]));
    base["records"] = json!([rec]);
    let edit_err = |f: fn(&mut Value), needle: &str| {
        let mut b = base.clone();
        f(&mut b);
        assert_err(&b, "Schema", needle);
    };
    let with_stmt = |stmt: Value| -> Value {
        let mut b = base.clone();
        b["functions"][0]["body_stmt"]["stmts"] = json!([stmt]);
        b
    };
    let with_expr = |expr: Value| with_stmt(expr_stmt(expr));
    let mut bad_var = var_ref(1, Some(0), i32_t());
    bad_var["param_idx"] = json!("bad");
    let bad_cast = json!({
        "kind": "cast", "cast_kind": "derived_to_base",
        "sub": lit32(0), "ty": i32_t(), "value_category": "prvalue"
    });
    let bad_call = json!({
        "kind": "call", "callee_symbol": 123, "args": [],
        "is_indirect": false, "ty": i32_t(), "value_category": "prvalue"
    });
    let bad_lit = json!({
        "kind": "int_lit", "value_str": "0",
        "bits": 64, "signed": true, "ty": i32_t(), "value_category": "prvalue"
    });
    let bad_expr = json!({"kind": "bogus_expr", "ty": i32_t(), "value_category": "prvalue"});
    let bad_group = json!({"kind": "decl_group", "decls": [{"kind": "null_stmt"}]});
    edit_err(|b| b["records"][0]["fields"][0]["bit_width"] = json!("bad"), "bit_width must");
    edit_err(|b| b["records"][0]["bases"] = json!({}), "bases must be an array");
    edit_err(
        |b| b["records"][0]["dtor_symbol"] = json!(99),
        "dtor_symbol must be a string or null",
    );
    edit_err(|b| b["functions"][0]["return_ty"] = json!({"kind": "bogus_ty"}), "unknown type kind");
    for (bundle, needle) in [
        (with_expr(bad_var), "param_idx must be a u32 or null"),
        (with_expr(bad_cast), "without base_offset_bytes"),
        (with_expr(bad_call), "callee_symbol must be a string or null"),
        (with_expr(bad_lit), "bits/signed disagree"),
        (with_expr(bad_expr), "unknown expr kind"),
        (with_stmt(bad_group), "decl_stmt or unsupported_stmt"),
        (with_stmt(json!({"kind": "bogus_stmt"})), "unknown stmt kind"),
    ] {
        assert_err(&bundle, "Schema", needle);
    }
}
