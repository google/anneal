// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal-lower-cpp` operators, `BitAnd`/`BitOr` compound
//! assignment, `Rem`, `ImplicitValueInit`, `PtrToBool` and `DerivedToBase`
//! casts, `record_def`/`field_place`/array/indirect-call/binary errors,
//! unresolved `goto` diagnostics, and top-level `DeclGroup` tracking.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    lower_bundle_json, lower_bundle_json_to_lean, EmitOptions, LowerError, Options,
};
use serde_json::{json, Value};

fn int_ty(bits: u64, signed: bool) -> Value {
    json!({"kind": "int", "bits": bits, "signed": signed, "is_char_like": false})
}
fn i32_t() -> Value {
    int_ty(32, true)
}
fn bool_t() -> Value {
    json!({"kind": "bool"})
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
fn rec_ty(id: &str) -> Value {
    json!({"kind": "record", "id": id})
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
fn imp_init(ty: Value) -> Value {
    json!({"kind": "implicit_value_init", "ty": ty, "value_category": "prvalue"})
}
fn decl_stmt(var_id: u32, name: &str, ty: Value, init: Option<Value>) -> Value {
    json!({
        "kind": "decl_stmt", "var_id": var_id, "name": name,
        "ty": ty, "init": init, "is_const": false
    })
}
fn fn_def(sym: &str, ret: Value, params: Value, rp: Value, pp: Value, stmts: Value) -> Value {
    json!({
        "symbol": sym, "unmangled_name": sym, "is_definition": true,
        "return_ty": ret, "params": params,
        "abi_witness": {"cc": "c", "return_passing": rp, "param_passing": pp},
        "body_stmt": {"kind": "compound", "stmts": stmts}
    })
}
fn make_bundle(is_cxx: bool, records: Value, functions: Value) -> Value {
    json!({
        "schema_version": 1, "tu_main_file": "edge.cc",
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
fn assert_lower_err(bundle: &Value, expected_kind: &str, needle: &str) {
    let txt = bundle.to_string();
    match lower_bundle_json(&txt, &Options::default()) {
        Err(err) => {
            assert_eq!(err.kind_name(), expected_kind, "wrong error kind: {err:?}");
            match &err {
                LowerError::UnsupportedConstruct { .. } | LowerError::Malformed { .. } => {}
                other => panic!("unexpected LowerError variant: {other:?}"),
            }
            let msg = err.to_string();
            assert!(msg.contains(needle), "expected {needle:?} in {msg:?}");
        }
        Ok(_) => panic!("expected {expected_kind} containing {needle:?}, got Ok"),
    }
}
fn simple_rec(id: &str) -> Value {
    json!({
        "id": id, "is_union": false, "size_bytes": 4, "align_bytes": 4,
        "fields": [{
            "name": "x", "offset_bits": 0, "bit_width": null,
            "ty": i32_t(), "is_const": false
        }]
    })
}

#[test]
fn ops_casts_implicit_init_and_top_level_decl_group_lowering() {
    let direct32 = json!({"kind": "direct_int", "bits": 32});
    let par_i32 = |name: &str| json!({"name": name, "ty": i32_t(), "is_const": false});
    let rvalue_bin = |op: &str, lhs: Value, rhs: Value, ty: Value| {
        json!({
            "kind": "binary_op", "op": op, "lhs": lhs, "rhs": rhs,
            "ty": ty, "value_category": "prvalue"
        })
    };
    let l2r = |sub: Value, ty: Value| {
        json!({
            "kind": "cast", "cast_kind": "lvalue_to_rvalue", "sub": sub,
            "ty": ty, "value_category": "prvalue"
        })
    };
    let cmp_assign = |op: &str| {
        json!({
            "kind": "expr_stmt",
            "expr": {
                "kind": "binary_op", "op": op,
                "lhs": var_ref(1, Some(0), i32_t()),
                "rhs": l2r(var_ref(2, Some(1), i32_t()), i32_t()),
                "compute_lhs_ty": i32_t(), "compute_result_ty": i32_t(),
                "ty": i32_t(), "value_category": "prvalue"
            }
        })
    };

    let arith_fn = fn_def(
        "arith_ops",
        i32_t(),
        json!([par_i32("a"), par_i32("b")]),
        direct32.clone(),
        json!([direct32.clone(), direct32]),
        json!([
            cmp_assign("and_assign"),
            cmp_assign("or_assign"),
            decl_stmt(3, "q", i32_t(), Some(rvalue_bin(
                "div",
                l2r(var_ref(1, Some(0), i32_t()), i32_t()),
                l2r(var_ref(2, Some(1), i32_t()), i32_t()),
                i32_t(),
            ))),
            decl_stmt(4, "r", i32_t(), Some(rvalue_bin(
                "rem",
                l2r(var_ref(1, Some(0), i32_t()), i32_t()),
                l2r(var_ref(2, Some(1), i32_t()), i32_t()),
                i32_t(),
            ))),
            decl_stmt(
                5,
                "zi",
                i32_t(),
                Some(rvalue_bin("add", imp_init(i32_t()), lit32(2), i32_t())),
            ),
            {"kind": "return", "expr": l2r(var_ref(5, None, i32_t()), i32_t())},
        ]),
    );

    let derived_rec = json!({
        "id": "Derived", "is_union": false, "size_bytes": 8, "align_bytes": 4,
        "bases": [{"record_id": "Base"}],
        "fields": [{
            "name": "x", "offset_bits": 32, "bit_width": null,
            "ty": i32_t(), "is_const": false
        }]
    });
    let cast_fn = fn_def(
        "cast_ops",
        bool_t(),
        json!([]),
        json!({"kind": "direct_int", "bits": 1}),
        json!([]),
        json!([
            decl_stmt(12, "base_ptr", ptr_ty(rec_ty("Base")), Some(json!({
                "kind": "cast", "cast_kind": "derived_to_base", "base_offset_bytes": 0,
                "sub": imp_init(ptr_ty(rec_ty("Derived"))),
                "ty": ptr_ty(rec_ty("Base")), "value_category": "prvalue"
            }))),
            {"kind": "return", "expr": json!({
                "kind": "cast", "cast_kind": "ptr_to_bool",
                "sub": imp_init(ptr_ty(i32_t())),
                "ty": bool_t(), "value_category": "prvalue"
            })},
        ]),
    );
    let cxx_bundle =
        make_bundle(true, json!([simple_rec("Base"), derived_rec]), json!([arith_fn, cast_fn]));
    let lean = lower_bundle_json_to_lean(&cxx_bundle.to_string(), &EmitOptions::default())
        .expect("lower valid ops, casts, and implicit init");
    for pat in [
        "CppBinOp.bitAnd",
        "CppBinOp.bitOr",
        "CppBinOp.div",
        "CppBinOp.rem",
        "(CppExpr.constInt CppIntWidth.w32 Signedness.signed false (Int.ofNat 0))",
        "(CppExpr.binary CppBinOp.ne CppTy.bool (CppExpr.nullPtr ",
        "(CppExpr.ptrCast ",
    ] {
        assert!(lean.contains(pat), "missing `{pat}` in Lean output:\n{lean}");
    }

    // Top-level C11 `DeclGroup` registers address-taken vars in
    // `top_level_vars`.
    let c_decl_group = fn_def(
        "c_group",
        void_t(),
        json!([]),
        json!({"kind": "ignore"}),
        json!([]),
        json!([
            {"kind": "decl_group", "decls": [decl_stmt(10, "x", i32_t(), Some(lit32(7)))]},
            decl_stmt(11, "px", ptr_ty(i32_t()), Some(json!({
                "kind": "unary_op", "op": "addr_of",
                "sub": var_ref(10, None, i32_t()),
                "ty": ptr_ty(i32_t()), "value_category": "prvalue"
            }))),
        ]),
    );
    let c_bundle = make_bundle(false, json!([]), json!([c_decl_group]));
    lower_bundle_json(&c_bundle.to_string(), &Options::default())
        .expect("top-level C11 DeclGroup variable may be address-taken");
}

#[test]
fn record_field_array_indirect_call_ops_and_goto_errors() {
    let direct_ptr = json!({"kind": "direct_ptr"});
    let ignore = json!({"kind": "ignore"});
    let ctor = |rec_id: &str, field_idx: u32| {
        let this_ty = ptr_ty(rec_ty("Sub"));
        json!({
            "symbol": "_ZN3SubC2Ev", "unmangled_name": "Sub", "is_extern_c": true,
            "is_definition": true, "is_variadic": false, "method_kind": "ctor",
            "return_ty": void_t(),
            "params": [{"name": "this", "ty": this_ty, "is_const": false, "is_this": true}],
            "abi_witness": {"cc": "c", "param_passing": [direct_ptr], "return_passing": ignore},
            "ctor_inits": [{
                "kind": "field", "record_id": rec_id, "field_idx": field_idx, "init": lit32(0)
            }],
            "body_stmt": {"kind": "compound", "stmts": []}
        })
    };

    // Unknown record id and out-of-bounds field index in `ctor_inits` return
    // `LowerError::Malformed`.
    assert_lower_err(
        &make_bundle(true, json!([simple_rec("Sub")]), json!([ctor("MissingRec", 0)])),
        "Malformed",
        "unknown record",
    );
    assert_lower_err(
        &make_bundle(true, json!([simple_rec("Sub")]), json!([ctor("Sub", 5)])),
        "Malformed",
        "has no field",
    );

    let void_fn = |sym: &str, stmts: Value| {
        fn_def(sym, void_t(), json!([]), ignore.clone(), json!([]), stmts)
    };
    let l2r_expr = |sub: Value| {
        json!({"kind": "expr_stmt", "expr": {
            "kind": "cast", "cast_kind": "lvalue_to_rvalue", "sub": sub,
            "ty": i32_t(), "value_category": "prvalue"
        }})
    };

    // Lvalue array assignment (`&(a = b)`) and indirect lvalue call return
    // `LowerError::UnsupportedConstruct`.
    let arr2 = arr_ty(i32_t(), 2);
    let arr_assign = void_fn(
        "arr_assign",
        json!([
            decl_stmt(1, "a", arr2.clone(), None),
            decl_stmt(2, "b", arr2.clone(), None),
            {"kind": "expr_stmt", "expr": {
                "kind": "unary_op", "op": "addr_of",
                "sub": {
                    "kind": "binary_op", "op": "assign",
                    "lhs": var_ref(1, None, arr2.clone()),
                    "rhs": var_ref(2, None, arr2.clone()),
                    "ty": arr2.clone(), "value_category": "lvalue"
                },
                "ty": ptr_ty(arr2), "value_category": "prvalue"
            }},
        ]),
    );
    assert_lower_err(
        &make_bundle(true, json!([]), json!([arr_assign])),
        "UnsupportedConstruct",
        "assignment to",
    );

    let ind_call = void_fn(
        "ind_call",
        json!([l2r_expr(json!({
            "kind": "call", "callee_symbol": null, "args": [],
            "is_indirect": true, "param_is_ref": [], "returns_ref": true,
            "ty": i32_t(), "value_category": "lvalue"
        }))]),
    );
    assert_lower_err(
        &make_bundle(true, json!([]), json!([ind_call])),
        "UnsupportedConstruct",
        "indirect call through a function pointer",
    );

    // `ArraySubscript` over `ArrayToPointerDecay` of non-array returns
    // `LowerError::Malformed`.
    let bad_decay = void_fn(
        "bad_decay",
        json!([
            decl_stmt(1, "x", i32_t(), Some(lit32(1))),
            l2r_expr(json!({
                "kind": "array_subscript",
                "base": {
                    "kind": "cast", "cast_kind": "array_to_pointer_decay",
                    "sub": var_ref(1, None, i32_t()),
                    "ty": ptr_ty(i32_t()), "value_category": "prvalue"
                },
                "idx": lit32(0), "ty": i32_t(), "value_category": "lvalue"
            })),
        ]),
    );
    assert_lower_err(
        &make_bundle(false, json!([]), json!([bad_decay])),
        "Malformed",
        "array decay of",
    );

    // Comparing or adding two `Bool` values returns
    // `LowerError::UnsupportedConstruct`.
    let bool_lit = |v: bool| {
        let cat = "prvalue";
        json!({"kind": "bool_lit", "value": v, "ty": bool_t(), "value_category": cat})
    };
    let bool_bin = |sym: &str, op: &str| {
        fn_def(
            sym,
            bool_t(),
            json!([]),
            json!({"kind": "direct_int", "bits": 1}),
            json!([]),
            json!([{
                "kind": "return",
                "expr": {
                    "kind": "binary_op", "op": op,
                    "lhs": bool_lit(true), "rhs": bool_lit(false),
                    "ty": bool_t(), "value_category": "prvalue"
                }
            }]),
        )
    };
    assert_lower_err(
        &make_bundle(true, json!([]), json!([bool_bin("cmp_bool", "eq")])),
        "UnsupportedConstruct",
        "comparison Eq of Bool and Bool",
    );
    assert_lower_err(
        &make_bundle(true, json!([]), json!([bool_bin("add_bool", "add")])),
        "UnsupportedConstruct",
        "operator Add on Bool and Bool",
    );

    // Unresolved `goto` without a matching label returns
    // `LowerError::Malformed`.
    let bad_goto = void_fn("bad_goto", json!([{"kind": "goto", "label": "missing_lbl"}]));
    assert_lower_err(
        &make_bundle(false, json!([]), json!([bad_goto])),
        "Malformed",
        "without a matching label",
    );
}
