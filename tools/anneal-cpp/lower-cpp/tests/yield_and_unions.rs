// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for pointer-only union pruning, inline-union fail-closed diagnostics,
//! C++20 reference members (`std::vector` destructor patterns), qualification
//! casts on lvalues (`LValueToRValue` and `ReturnedRef`), C++ library builtins
//! (`std::move`, `std::forward`, `std::addressof`), and C++ lvalue operators.

use anneal_lower_cpp::{
    ir::{Body, Expr, Proj, Stmt, Ty},
    lower_bundle_json, lower_bundle_json_to_lean, EmitOptions, LowerError, Options,
};
use serde_json::{json, Value};

fn i32_ty() -> Value {
    json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false})
}

fn ptr_ty(pointee: Value, is_const: bool) -> Value {
    json!({
        "kind": "ptr",
        "pointee": pointee,
        "is_const": is_const,
        "is_restrict": false,
        "may_alias": false
    })
}

fn ref_ty(pointee: Value, is_const: bool, is_rvalue: bool) -> Value {
    json!({
        "kind": "ref",
        "pointee": pointee,
        "is_const": is_const,
        "is_rvalue": is_rvalue,
        "may_alias": false
    })
}

fn rec_ty(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}

fn int_lit(v: i64) -> Value {
    json!({
        "kind": "int_lit",
        "value_str": v.to_string(),
        "bits": 32,
        "signed": true,
        "ty": i32_ty(),
        "value_category": "prvalue"
    })
}

fn param_ref(var_id: u32, param_idx: u32, ty: Value, is_ref_binding: bool) -> Value {
    json!({
        "kind": "var_ref",
        "var_id": var_id,
        "is_param": true,
        "param_idx": param_idx,
        "is_ref_binding": is_ref_binding,
        "ty": ty,
        "value_category": "lvalue"
    })
}

fn local_ref(var_id: u32, ty: Value, is_ref_binding: bool) -> Value {
    json!({
        "kind": "var_ref",
        "var_id": var_id,
        "is_param": false,
        "param_idx": null,
        "is_ref_binding": is_ref_binding,
        "ty": ty,
        "value_category": "lvalue"
    })
}

fn l2r(sub: Value, ty: Value) -> Value {
    json!({
        "kind": "cast",
        "cast_kind": "lvalue_to_rvalue",
        "sub": sub,
        "ty": ty,
        "value_category": "prvalue"
    })
}

fn noop_lval(sub: Value, ty: Value) -> Value {
    json!({
        "kind": "cast",
        "cast_kind": "noop",
        "sub": sub,
        "ty": ty,
        "value_category": "lvalue"
    })
}

fn cxx20_bundle(records: Value, functions: Value) -> String {
    json!({
        "schema_version": 1,
        "tu_main_file": "yield_test.cc",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "char_is_signed": true,
            "strict_aliasing": false,
            "signed_overflow": "iso_ub",
            "exceptions_enabled": false,
            "fast_math": false,
            "little_endian": true
        },
        "records": records,
        "functions": functions
    })
    .to_string()
}

fn union_rec(id: &str) -> Value {
    json!({
        "id": id,
        "is_union": true,
        "size_bytes": 8,
        "align_bytes": 8,
        "fields": [
            {"name": "a", "ty": i32_ty(), "offset_bits": 0, "is_const": false},
            {
                "name": "b",
                "ty": {"kind": "int", "bits": 64, "signed": true, "is_char_like": false},
                "offset_bits": 0,
                "is_const": false
            }
        ]
    })
}

fn struct_rec(id: &str, size_bytes: u64, align_bytes: u64, fields: Value) -> Value {
    json!({
        "id": id,
        "is_union": false,
        "is_cxx_record": true,
        "is_trivially_copyable": true,
        "size_bytes": size_bytes,
        "align_bytes": align_bytes,
        "fields": fields
    })
}

fn body_by_id<'a>(bodies: &'a [Body], id: &str) -> &'a Body {
    bodies.iter().find(|b| b.identity == id).unwrap_or_else(|| panic!("missing body `{id}`"))
}

// --------------------- pointer-only & inline unions ------------------------

#[test]
fn pointer_only_union_field_is_omitted_from_records() {
    let s_ptr = ptr_ty(rec_ty("struct.WithUnionPtr"), true);
    let bundle = cxx20_bundle(
        json!([
            union_rec("union.Unused"),
            struct_rec(
                "struct.WithUnionPtr",
                16,
                8,
                json!([
                    {"name": "x", "ty": i32_ty(), "offset_bits": 0, "is_const": false},
                    {
                        "name": "u",
                        "ty": ptr_ty(rec_ty("union.Unused"), false),
                        "offset_bits": 64,
                        "is_const": false
                    }
                ]),
            )
        ]),
        json!([{
            "symbol": "read_x",
            "unmangled_name": "read_x",
            "is_definition": true,
            "return_ty": i32_ty(),
            "params": [{"name": "s", "ty": s_ptr, "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "direct_int", "bits": 32}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": l2r(
                        json!({
                            "kind": "member",
                            "base": l2r(param_ref(0, 0, s_ptr.clone(), false), s_ptr),
                            "is_arrow": true,
                            "field_name": "x",
                            "record_id": "struct.WithUnionPtr",
                            "field_idx": 0,
                            "ty": i32_ty(),
                            "value_category": "lvalue"
                        }),
                        i32_ty()
                    )
                }]
            }
        }]),
    );

    let prog = lower_bundle_json(&bundle, &Options::default())
        .expect("pointer-only union field must lower");
    assert_eq!(prog.records.len(), 1);
    assert_eq!(prog.records[0].record_id, "struct.WithUnionPtr");
    assert!(prog.records.iter().all(|r| !r.is_union));

    let lean = lower_bundle_json_to_lean(&bundle, &EmitOptions::default())
        .expect("Lean emission must succeed");
    assert!(!lean.contains("isUnion := true"), "union leaked into Lean:\n{lean}");
}

#[test]
fn pointer_only_union_param_and_ptr_to_inline_union_struct_are_opaque() {
    let outer_ptr = ptr_ty(rec_ty("struct.Outer"), true);
    let u_ptr = ptr_ty(rec_ty("union.Unused"), true);
    let bundle = cxx20_bundle(
        json!([
            union_rec("union.Unused"),
            struct_rec(
                "struct.InnerWithUnion",
                16,
                8,
                json!([
                    {"name": "k", "ty": i32_ty(), "offset_bits": 0, "is_const": false},
                    {"name": "u", "ty": rec_ty("union.Unused"), "offset_bits": 64, "is_const": false}
                ]),
            ),
            struct_rec(
                "struct.Outer",
                16,
                8,
                json!([
                    {"name": "tag", "ty": i32_ty(), "offset_bits": 0, "is_const": false},
                    {
                        "name": "p",
                        "ty": ptr_ty(rec_ty("struct.InnerWithUnion"), false),
                        "offset_bits": 64,
                        "is_const": false
                    }
                ]),
            )
        ]),
        json!([
            {
                "symbol": "read_outer",
                "unmangled_name": "read_outer",
                "is_definition": true,
                "return_ty": i32_ty(),
                "params": [
                    {"name": "o", "ty": outer_ptr, "is_const": false},
                    {"name": "u", "ty": u_ptr, "is_const": false}
                ],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}, {"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_int", "bits": 32}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": l2r(
                            json!({
                                "kind": "member",
                                "base": l2r(param_ref(0, 0, outer_ptr.clone(), false), outer_ptr),
                                "is_arrow": true,
                                "field_name": "tag",
                                "record_id": "struct.Outer",
                                "field_idx": 0,
                                "ty": i32_ty(),
                                "value_category": "lvalue"
                            }),
                            i32_ty()
                        )
                    }]
                }
            }
        ]),
    );

    let prog = lower_bundle_json(&bundle, &Options::default())
        .expect("pointer-only struct containing inline union must be omitted as opaque");
    assert_eq!(prog.records.len(), 1);
    assert_eq!(prog.records[0].record_id, "struct.Outer");
}

#[test]
fn inline_by_value_union_field_in_accessed_struct_fails_closed() {
    let s_ptr = ptr_ty(rec_ty("struct.HasInlineUnion"), true);
    let bundle = cxx20_bundle(
        json!([
            union_rec("union.InlineU"),
            struct_rec(
                "struct.HasInlineUnion",
                16,
                8,
                json!([
                    {"name": "tag", "ty": i32_ty(), "offset_bits": 0, "is_const": false},
                    {"name": "u", "ty": rec_ty("union.InlineU"), "offset_bits": 64, "is_const": false}
                ]),
            )
        ]),
        json!([{
            "symbol": "read_tag",
            "unmangled_name": "read_tag",
            "is_definition": true,
            "return_ty": i32_ty(),
            "params": [{"name": "s", "ty": s_ptr, "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "direct_int", "bits": 32}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": l2r(
                        json!({
                            "kind": "member",
                            "base": l2r(param_ref(0, 0, s_ptr.clone(), false), s_ptr),
                            "is_arrow": true,
                            "field_name": "tag",
                            "record_id": "struct.HasInlineUnion",
                            "field_idx": 0,
                            "ty": i32_ty(),
                            "value_category": "lvalue"
                        }),
                        i32_ty()
                    )
                }]
            }
        }]),
    );

    match lower_bundle_json(&bundle, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("struct.HasInlineUnion"), "got: {detail}");
            assert!(detail.contains("`u`"), "got: {detail}");
            assert!(detail.contains("union.InlineU"), "got: {detail}");
        }
        other => panic!("expected UnsupportedConstruct for inline union field, got {other:?}"),
    }
}

#[test]
fn union_passed_by_reference_fails_closed() {
    // `Trusted.CppSemantics.refArgsOk` inspects pointee layout of reference
    // parameters, so a `union` reference cannot be treated as opaque.
    let bundle = cxx20_bundle(
        json!([union_rec("union.U")]),
        json!([{
            "symbol": "take_u_ref",
            "unmangled_name": "take_u_ref",
            "is_definition": true,
            "return_ty": i32_ty(),
            "params": [{
                "name": "u",
                "ty": ref_ty(rec_ty("union.U"), true, false),
                "is_const": false
            }],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "direct_int", "bits": 32}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{"kind": "return", "expr": int_lit(0)}]
            }
        }]),
    );

    match lower_bundle_json(&bundle, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("union.U"), "got: {detail}");
        }
        other => panic!("expected UnsupportedConstruct for union reference param, got {other:?}"),
    }
}

// --------------------- reference members & vec dtor ------------------------

#[test]
fn cxx_reference_member_vec_dtor_ctor_and_member_call_lower() {
    // Models libc++ `std::vector::__destroy_vector`: a helper struct holding
    // `Vec& __vec_`, initialized via constructor member initializer and read
    // via `__vec_.__begin_`, plus a method call through a reference field.
    let vec_ty = rec_ty("struct.Vec");
    let vec_ptr = ptr_ty(vec_ty.clone(), false);
    let destroy_ty = rec_ty("struct.DestroyVec");
    let destroy_ptr = ptr_ty(destroy_ty.clone(), false);
    let i32_ptr = ptr_ty(i32_ty(), false);

    let bundle = cxx20_bundle(
        json!([
            struct_rec(
                "struct.Vec",
                16,
                8,
                json!([
                    {"name": "__begin_", "ty": i32_ptr, "offset_bits": 0, "is_const": false},
                    {"name": "__end_", "ty": i32_ptr, "offset_bits": 64, "is_const": false}
                ]),
            ),
            struct_rec(
                "struct.DestroyVec",
                8,
                8,
                json!([{
                    "name": "__vec_",
                    "ty": ref_ty(vec_ty.clone(), false, false),
                    "offset_bits": 0,
                    "is_const": false
                }]),
            )
        ]),
        json!([
            {
                "symbol": "_ZN10DestroyVecC1ER3Vec",
                "unmangled_name": "DestroyVec",
                "method_kind": "ctor",
                "is_definition": true,
                "return_ty": {"kind": "void"},
                "params": [
                    {"name": "this", "ty": destroy_ptr, "is_this": true, "is_const": true},
                    {
                        "name": "v",
                        "ty": ref_ty(vec_ty.clone(), false, false),
                        "is_const": false
                    }
                ],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}, {"kind": "direct_ptr"}],
                    "return_passing": {"kind": "ignore"}
                },
                "ctor_inits": [{
                    "kind": "field",
                    "record_id": "struct.DestroyVec",
                    "field_idx": 0,
                    "init": param_ref(1, 1, vec_ty.clone(), true)
                }],
                "body_stmt": {"kind": "compound", "stmts": []}
            },
            {
                "symbol": "_ZN3Vec5resetEv",
                "unmangled_name": "reset",
                "method_kind": "method",
                "is_definition": false,
                "return_ty": {"kind": "void"},
                "params": [{"name": "this", "ty": vec_ptr, "is_this": true, "is_const": true}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "ignore"}
                }
            },
            {
                "symbol": "_ZN10DestroyVecclEv",
                "unmangled_name": "operator()",
                "method_kind": "method",
                "is_definition": true,
                "return_ty": i32_ptr,
                "params": [{"name": "this", "ty": destroy_ptr, "is_this": true, "is_const": true}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [
                        {
                            "kind": "expr_stmt",
                            "expr": {
                                "kind": "call",
                                "callee_symbol": "_ZN3Vec5resetEv",
                                "is_indirect": false,
                                "implicit_object": {
                                    "kind": "member",
                                    "base": {
                                        "kind": "cxx_this",
                                        "ty": destroy_ptr,
                                        "value_category": "prvalue"
                                    },
                                    "is_arrow": true,
                                    "field_name": "__vec_",
                                    "record_id": "struct.DestroyVec",
                                    "field_idx": 0,
                                    "ty": vec_ty,
                                    "value_category": "lvalue"
                                },
                                "implicit_object_is_ptr": false,
                                "args": [],
                                "param_is_ref": [],
                                "returns_ref": false,
                                "ty": {"kind": "void"},
                                "value_category": "prvalue"
                            }
                        },
                        {
                            "kind": "return",
                            "expr": l2r(
                                json!({
                                    "kind": "member",
                                    "base": {
                                        "kind": "member",
                                        "base": {
                                            "kind": "cxx_this",
                                            "ty": destroy_ptr,
                                            "value_category": "prvalue"
                                        },
                                        "is_arrow": true,
                                        "field_name": "__vec_",
                                        "record_id": "struct.DestroyVec",
                                        "field_idx": 0,
                                        "ty": vec_ty,
                                        "value_category": "lvalue"
                                    },
                                    "is_arrow": false,
                                    "field_name": "__begin_",
                                    "record_id": "struct.Vec",
                                    "field_idx": 0,
                                    "ty": i32_ptr,
                                    "value_category": "lvalue"
                                }),
                                i32_ptr
                            )
                        }
                    ]
                }
            }
        ]),
    );

    let prog = lower_bundle_json(&bundle, &Options::default())
        .expect("reference member ctor, member call, and .__begin_ access must lower");
    let op_body = body_by_id(&prog.bodies, "_ZN10DestroyVecclEv");
    let has_deref_then_begin = op_body.blocks.iter().flat_map(|b| &b.stmts).any(|s| match s {
        Stmt::Assign(_, _, Expr::ReadPlace(p, _)) => matches!(
            p.projs.as_slice(),
            [
                Proj::Deref,
                Proj::Field(r1, 0, Ty::Ptr(..)),
                Proj::Deref,
                Proj::Field(r2, 0, Ty::Ptr(..))
            ] if r1 == "struct.DestroyVec" && r2 == "struct.Vec"
        ),
        _ => false,
    });
    assert!(
        has_deref_then_begin,
        "expected dereference of reference field `__vec_` before `.__begin_`: {op_body:?}"
    );
}

#[test]
fn cxx_reference_member_init_list_escapes_referent_for_ssenf() {
    // `struct Box { int& r; }; int f(int x) { Box b{x}; return (b.r=1)+x; }`
    // must fail closed with UnsequencedSideEffects because `b.r` aliases `x`.
    let box_ty = rec_ty("struct.Box");
    let bundle = cxx20_bundle(
        json!([struct_rec(
            "struct.Box",
            8,
            8,
            json!([{
                "name": "r",
                "ty": ref_ty(i32_ty(), false, false),
                "offset_bits": 0,
                "is_const": false
            }]),
        )]),
        json!([{
            "symbol": "unseq_ref_member",
            "unmangled_name": "unseq_ref_member",
            "is_definition": true,
            "return_ty": i32_ty(),
            "params": [{"name": "x", "ty": i32_ty(), "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_int", "bits": 32}],
                "return_passing": {"kind": "direct_int", "bits": 32}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [
                    {
                        "kind": "decl_stmt",
                        "var_id": 1,
                        "name": "b",
                        "ty": box_ty,
                        "is_const": false,
                        "is_ref": false,
                        "init": {
                            "kind": "init_list",
                            "is_const": false,
                            "inits": [param_ref(0, 0, i32_ty(), false)],
                            "ty": box_ty,
                            "value_category": "prvalue"
                        }
                    },
                    {
                        "kind": "return",
                        "expr": {
                            "kind": "binary_op",
                            "op": "add",
                            "lhs": l2r(
                                json!({
                                    "kind": "binary_op",
                                    "op": "assign",
                                    "lhs": {
                                        "kind": "member",
                                        "base": local_ref(1, box_ty, false),
                                        "is_arrow": false,
                                        "field_name": "r",
                                        "record_id": "struct.Box",
                                        "field_idx": 0,
                                        "ty": i32_ty(),
                                        "value_category": "lvalue"
                                    },
                                    "rhs": int_lit(1),
                                    "ty": i32_ty(),
                                    "value_category": "lvalue"
                                }),
                                i32_ty()
                            ),
                            "rhs": l2r(param_ref(0, 0, i32_ty(), false), i32_ty()),
                            "ty": i32_ty(),
                            "value_category": "prvalue"
                        }
                    }
                ]
            }
        }]),
    );

    match lower_bundle_json(&bundle, &Options::default()) {
        Err(LowerError::UnsequencedSideEffects { .. }) => {}
        other => panic!("expected UnsequencedSideEffects on aliased ref member, got {other:?}"),
    }
}

// ------------- LValueToRValue & ReturnedRef qualification casts ------------

#[test]
fn cxx_noop_lvalue_qual_conv_lowers_for_returned_ref_and_lval_to_rval() {
    let mut_ptr = ptr_ty(i32_ty(), false);
    let const_ptr = ptr_ty(i32_ty(), true);
    let bundle = cxx20_bundle(
        json!([]),
        json!([
            {
                "symbol": "ret_const_ptr_ref",
                "unmangled_name": "ret_const_ptr_ref",
                "is_definition": true,
                "return_ty": ref_ty(const_ptr.clone(), true, false),
                "params": [{
                    "name": "p",
                    "ty": ref_ty(mut_ptr.clone(), false, false),
                    "is_const": false
                }],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": noop_lval(param_ref(0, 0, mut_ptr.clone(), true), const_ptr.clone())
                    }]
                }
            },
            {
                "symbol": "const_cast_ptr_read",
                "unmangled_name": "const_cast_ptr_read",
                "is_definition": true,
                "return_ty": mut_ptr,
                "params": [{
                    "name": "p",
                    "ty": ref_ty(const_ptr.clone(), false, false),
                    "is_const": false
                }],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": l2r(
                            noop_lval(param_ref(0, 0, const_ptr, true), mut_ptr.clone()),
                            mut_ptr
                        )
                    }]
                }
            }
        ]),
    );

    let prog = lower_bundle_json(&bundle, &Options::default())
        .expect("pointer qualification no-op lvalue casts must lower");
    let read_body = body_by_id(&prog.bodies, "const_cast_ptr_read");
    let has_ptr_cast = read_body
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .any(|s| matches!(s, Stmt::Assign(_, _, Expr::PtrCast(_, _))));
    assert!(has_ptr_cast, "expected PtrCast for qualification lvalue-to-rvalue: {read_body:?}");
}

#[test]
fn cxx_noop_lvalue_incompatible_type_fails_closed_as_malformed() {
    let mut_ptr = ptr_ty(i32_ty(), false);
    let bundle = cxx20_bundle(
        json!([]),
        json!([{
            "symbol": "bad_noop",
            "unmangled_name": "bad_noop",
            "is_definition": true,
            "return_ty": mut_ptr,
            "params": [{"name": "x", "ty": i32_ty(), "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_int", "bits": 32}],
                "return_passing": {"kind": "direct_ptr"}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": l2r(noop_lval(param_ref(0, 0, i32_ty(), false), mut_ptr.clone()), mut_ptr)
                }]
            }
        }]),
    );

    assert!(matches!(
        lower_bundle_json(&bundle, &Options::default()),
        Err(LowerError::Malformed { .. })
    ));
}

#[test]
fn restrict_qualified_pointer_fails_closed_as_unsupported() {
    let restrict_ptr = json!({
        "kind": "ptr",
        "pointee": i32_ty(),
        "is_const": false,
        "is_restrict": true,
        "may_alias": false
    });
    let plain_ptr = ptr_ty(i32_ty(), false);
    let bundle = cxx20_bundle(
        json!([]),
        json!([{
            "symbol": "read_restrict",
            "unmangled_name": "read_restrict",
            "is_definition": true,
            "return_ty": i32_ty(),
            "params": [{"name": "p", "ty": restrict_ptr, "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "direct_int", "bits": 32}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": l2r(
                        json!({
                            "kind": "unary_op",
                            "op": "deref",
                            "sub": l2r(param_ref(0, 0, restrict_ptr, false), plain_ptr),
                            "ty": i32_ty(),
                            "value_category": "lvalue"
                        }),
                        i32_ty()
                    )
                }]
            }
        }]),
    );

    match lower_bundle_json(&bundle, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("restrict"), "got: {detail}");
        }
        other => panic!("expected UnsupportedConstruct for restrict pointer, got {other:?}"),
    }
}

// --------- C++ std::move / std::forward / std::addressof builtins ----------

#[test]
fn cxx_std_move_forward_and_addressof_builtins_lower() {
    let i32_ptr = ptr_ty(i32_ty(), false);
    let bundle = cxx20_bundle(
        json!([]),
        json!([
            {
                "symbol": "ret_move",
                "unmangled_name": "ret_move",
                "is_definition": true,
                "return_ty": ref_ty(i32_ty(), false, true),
                "params": [{
                    "name": "x",
                    "ty": ref_ty(i32_ty(), false, false),
                    "is_const": false
                }],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": {
                            "kind": "call",
                            "callee_symbol": "_ZSt4moveIRiEONSt16remove_referenceIT_E4typeEOS2_",
                            "is_indirect": false,
                            "is_builtin": true,
                            "args": [param_ref(0, 0, i32_ty(), true)],
                            "param_is_ref": [true],
                            "returns_ref": true,
                            "ty": i32_ty(),
                            "value_category": "xvalue"
                        }
                    }]
                }
            },
            {
                "symbol": "addr_of",
                "unmangled_name": "addr_of",
                "is_definition": true,
                "return_ty": i32_ptr,
                "params": [{
                    "name": "x",
                    "ty": ref_ty(i32_ty(), false, false),
                    "is_const": false
                }],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": {
                            "kind": "call",
                            "callee_symbol": "_ZSt11__addressofIiEPT_RS0_",
                            "is_indirect": false,
                            "is_builtin": true,
                            "args": [param_ref(0, 0, i32_ty(), true)],
                            "param_is_ref": [true],
                            "returns_ref": false,
                            "ty": i32_ptr,
                            "value_category": "prvalue"
                        }
                    }]
                }
            }
        ]),
    );

    lower_bundle_json(&bundle, &Options::default())
        .expect("std::move and std::__addressof builtins must lower");
}

#[test]
fn cxx_unknown_ref_returning_builtin_fails_closed_as_unsupported() {
    let bundle = cxx20_bundle(
        json!([]),
        json!([{
            "symbol": "unknown_ref_builtin",
            "unmangled_name": "unknown_ref_builtin",
            "is_definition": true,
            "return_ty": ref_ty(i32_ty(), false, false),
            "params": [{
                "name": "x",
                "ty": ref_ty(i32_ty(), false, false),
                "is_const": false
            }],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "direct_ptr"}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": {
                        "kind": "call",
                        "callee_symbol": "__builtin_mystery_ref",
                        "is_indirect": false,
                        "is_builtin": true,
                        "args": [param_ref(0, 0, i32_ty(), true)],
                        "param_is_ref": [true],
                        "returns_ref": true,
                        "ty": i32_ty(),
                        "value_category": "lvalue"
                    }
                }]
            }
        }]),
    );

    match lower_bundle_json(&bundle, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("__builtin_mystery_ref"), "got: {detail}");
        }
        other => panic!("expected UnsupportedConstruct for unknown ref builtin, got {other:?}"),
    }
}

// --------------------- C++20 lvalue expressions ----------------------------

#[test]
fn cxx_lvalue_preinc_compound_comma_and_conditional_lower() {
    let bundle = cxx20_bundle(
        json!([]),
        json!([
            {
                "symbol": "preinc_and_compound",
                "unmangled_name": "preinc_and_compound",
                "is_definition": true,
                "return_ty": i32_ty(),
                "params": [{"name": "x", "ty": i32_ty(), "is_const": false}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_int", "bits": 32}],
                    "return_passing": {"kind": "direct_int", "bits": 32}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [
                        {
                            "kind": "decl_stmt",
                            "var_id": 1,
                            "name": "y",
                            "ty": i32_ty(),
                            "is_const": false,
                            "is_ref": false,
                            "init": l2r(
                                json!({
                                    "kind": "unary_op",
                                    "op": "pre_inc",
                                    "sub": param_ref(0, 0, i32_ty(), false),
                                    "ty": i32_ty(),
                                    "value_category": "lvalue"
                                }),
                                i32_ty()
                            )
                        },
                        {
                            "kind": "return",
                            "expr": l2r(
                                json!({
                                    "kind": "binary_op",
                                    "op": "add_assign",
                                    "lhs": local_ref(1, i32_ty(), false),
                                    "rhs": int_lit(3),
                                    "compute_lhs_ty": i32_ty(),
                                    "compute_result_ty": i32_ty(),
                                    "ty": i32_ty(),
                                    "value_category": "lvalue"
                                }),
                                i32_ty()
                            )
                        }
                    ]
                }
            },
            {
                "symbol": "cond_and_comma_ret_ref",
                "unmangled_name": "cond_and_comma_ret_ref",
                "is_definition": true,
                "return_ty": ref_ty(i32_ty(), false, false),
                "params": [
                    {"name": "c", "ty": {"kind": "bool"}, "is_const": false},
                    {"name": "a", "ty": ref_ty(i32_ty(), false, false), "is_const": false},
                    {"name": "b", "ty": ref_ty(i32_ty(), false, false), "is_const": false}
                ],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [
                        {"kind": "extend_int", "bits": 1},
                        {"kind": "direct_ptr"},
                        {"kind": "direct_ptr"}
                    ],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": {
                            "kind": "conditional",
                            "cond": l2r(
                                param_ref(0, 0, json!({"kind": "bool"}), false),
                                json!({"kind": "bool"})
                            ),
                            "then_expr": {
                                "kind": "binary_op",
                                "op": "comma",
                                "lhs": int_lit(0),
                                "rhs": param_ref(1, 1, i32_ty(), true),
                                "ty": i32_ty(),
                                "value_category": "lvalue"
                            },
                            "else_expr": param_ref(2, 2, i32_ty(), true),
                            "ty": i32_ty(),
                            "value_category": "lvalue"
                        }
                    }]
                }
            }
        ]),
    );

    lower_bundle_json(&bundle, &Options::default())
        .expect("C++ lvalue ++, +=, comma, and conditional must lower");
}

#[test]
fn cxx_conditional_lvalue_unsequenced_write_fails_closed() {
    // `(c ? a : b) = (a = 1);` must fail closed with UnsequencedSideEffects.
    let bundle = cxx20_bundle(
        json!([]),
        json!([{
            "symbol": "unseq_cond_lval",
            "unmangled_name": "unseq_cond_lval",
            "is_definition": true,
            "return_ty": {"kind": "void"},
            "params": [
                {"name": "c", "ty": {"kind": "bool"}, "is_const": false},
                {"name": "a", "ty": i32_ty(), "is_const": false},
                {"name": "b", "ty": i32_ty(), "is_const": false}
            ],
            "abi_witness": {
                "cc": "c",
                "param_passing": [
                    {"kind": "extend_int", "bits": 1},
                    {"kind": "direct_int", "bits": 32},
                    {"kind": "direct_int", "bits": 32}
                ],
                "return_passing": {"kind": "ignore"}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "expr_stmt",
                    "expr": {
                        "kind": "binary_op",
                        "op": "assign",
                        "lhs": {
                            "kind": "conditional",
                            "cond": l2r(
                                param_ref(0, 0, json!({"kind": "bool"}), false),
                                json!({"kind": "bool"})
                            ),
                            "then_expr": param_ref(1, 1, i32_ty(), false),
                            "else_expr": param_ref(2, 2, i32_ty(), false),
                            "ty": i32_ty(),
                            "value_category": "lvalue"
                        },
                        "rhs": l2r(
                            json!({
                                "kind": "binary_op",
                                "op": "assign",
                                "lhs": param_ref(1, 1, i32_ty(), false),
                                "rhs": int_lit(1),
                                "ty": i32_ty(),
                                "value_category": "lvalue"
                            }),
                            i32_ty()
                        ),
                        "ty": i32_ty(),
                        "value_category": "lvalue"
                    }
                }]
            }
        }]),
    );

    match lower_bundle_json(&bundle, &Options::default()) {
        Err(LowerError::UnsequencedSideEffects { .. }) => {}
        other => panic!("expected UnsequencedSideEffects on conditional lvalue, got {other:?}"),
    }
}

#[test]
fn cxx_comma_lvalue_unsequenced_write_and_read_fails_closed() {
    // `((0, x) = 1) + x` and `(++(0, x)) + x` must fail closed under SSENF
    // because the comma lvalue designates local `x`.
    let comma_x = json!({
        "kind": "binary_op",
        "op": "comma",
        "lhs": int_lit(0),
        "rhs": param_ref(0, 0, i32_ty(), false),
        "ty": i32_ty(),
        "value_category": "lvalue"
    });
    let make_bundle = |lhs_lval: Value| {
        cxx20_bundle(
            json!([]),
            json!([{
                "symbol": "unseq_comma_lval",
                "unmangled_name": "unseq_comma_lval",
                "is_definition": true,
                "return_ty": i32_ty(),
                "params": [{"name": "x", "ty": i32_ty(), "is_const": false}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_int", "bits": 32}],
                    "return_passing": {"kind": "direct_int", "bits": 32}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": {
                            "kind": "binary_op",
                            "op": "add",
                            "lhs": l2r(lhs_lval, i32_ty()),
                            "rhs": l2r(param_ref(0, 0, i32_ty(), false), i32_ty()),
                            "ty": i32_ty(),
                            "value_category": "prvalue"
                        }
                    }]
                }
            }]),
        )
    };

    let assign_bundle = make_bundle(json!({
        "kind": "binary_op",
        "op": "assign",
        "lhs": comma_x,
        "rhs": int_lit(1),
        "ty": i32_ty(),
        "value_category": "lvalue"
    }));
    match lower_bundle_json(&assign_bundle, &Options::default()) {
        Err(LowerError::UnsequencedSideEffects { .. }) => {}
        other => panic!("expected UnsequencedSideEffects on ((0, x) = 1) + x, got {other:?}"),
    }

    let preinc_bundle = make_bundle(json!({
        "kind": "unary_op",
        "op": "pre_inc",
        "sub": comma_x,
        "ty": i32_ty(),
        "value_category": "lvalue"
    }));
    match lower_bundle_json(&preinc_bundle, &Options::default()) {
        Err(LowerError::UnsequencedSideEffects { .. }) => {}
        other => panic!("expected UnsequencedSideEffects on (++(0, x)) + x, got {other:?}"),
    }
}

#[test]
fn cxx_discarded_addressof_and_move_builtins_keep_addr_of() {
    // Discarded `std::__addressof(*p)` and `std::move(*p)` must still emit
    // `Expr::AddrOf` on `*p` so dereference validity checks are preserved.
    let i32_ptr = ptr_ty(i32_ty(), false);
    let deref_p = json!({
        "kind": "unary_op",
        "op": "deref",
        "sub": l2r(param_ref(0, 0, i32_ptr.clone(), false), i32_ptr.clone()),
        "ty": i32_ty(),
        "value_category": "lvalue"
    });
    let bundle = cxx20_bundle(
        json!([]),
        json!([
            {
                "symbol": "discard_addressof",
                "unmangled_name": "discard_addressof",
                "is_definition": true,
                "return_ty": {"kind": "void"},
                "params": [{"name": "p", "ty": i32_ptr, "is_const": false}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "ignore"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "expr_stmt",
                        "expr": {
                            "kind": "call",
                            "callee_symbol": "_ZSt11__addressofIiEPT_RS0_",
                            "is_indirect": false,
                            "is_builtin": true,
                            "args": [deref_p],
                            "param_is_ref": [true],
                            "returns_ref": false,
                            "ty": i32_ptr,
                            "value_category": "prvalue"
                        }
                    }]
                }
            },
            {
                "symbol": "discard_move",
                "unmangled_name": "discard_move",
                "is_definition": true,
                "return_ty": {"kind": "void"},
                "params": [{"name": "p", "ty": i32_ptr, "is_const": false}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "ignore"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "expr_stmt",
                        "expr": {
                            "kind": "call",
                            "callee_symbol": "_ZSt4moveIRiEONSt16remove_referenceIT_E4typeEOS2_",
                            "is_indirect": false,
                            "is_builtin": true,
                            "args": [deref_p],
                            "param_is_ref": [true],
                            "returns_ref": true,
                            "ty": i32_ty(),
                            "value_category": "xvalue"
                        }
                    }]
                }
            }
        ]),
    );

    let prog = lower_bundle_json(&bundle, &Options::default())
        .expect("discarded addressof and move builtins must lower");
    for sym in ["discard_addressof", "discard_move"] {
        let b = body_by_id(&prog.bodies, sym);
        let has_deref_addr_of = b.blocks.iter().flat_map(|bb| &bb.stmts).any(|st| {
            matches!(
                st,
                Stmt::Assign(_, _, Expr::AddrOf(p, _)) if p.projs.as_slice() == [Proj::Deref]
            )
        });
        assert!(has_deref_addr_of, "{sym} dropped Expr::AddrOf on `*p`: {b:?}");
    }
}

#[test]
fn derived_struct_inheriting_inline_union_or_unlowerable_base_fails_closed() {
    let derived_ptr = ptr_ty(rec_ty("struct.Derived"), true);
    let outer_ptr = ptr_ty(rec_ty("struct.Outer"), true);
    let derived_rec = json!({
        "id": "struct.Derived",
        "is_union": false,
        "is_cxx_record": true,
        "is_trivially_copyable": true,
        "bases": [{"record_id": "struct.Base", "offset_bytes": 0, "is_virtual": false}],
        "size_bytes": 16,
        "align_bytes": 8,
        "fields": [{"name": "y", "ty": i32_ty(), "offset_bits": 64, "is_const": false}]
    });
    let read_y_fn = json!({
        "symbol": "read_y",
        "unmangled_name": "read_y",
        "is_definition": true,
        "return_ty": i32_ty(),
        "params": [{"name": "d", "ty": derived_ptr, "is_const": false}],
        "abi_witness": {
            "cc": "c",
            "param_passing": [{"kind": "direct_ptr"}],
            "return_passing": {"kind": "direct_int", "bits": 32}
        },
        "body_stmt": {
            "kind": "compound",
            "stmts": [{
                "kind": "return",
                "expr": l2r(
                    json!({
                        "kind": "member",
                        "base": l2r(param_ref(0, 0, derived_ptr.clone(), false), derived_ptr),
                        "is_arrow": true,
                        "field_name": "y",
                        "record_id": "struct.Derived",
                        "field_idx": 0,
                        "ty": i32_ty(),
                        "value_category": "lvalue"
                    }),
                    i32_ty()
                )
            }]
        }
    });

    // 1. Accessed derived struct inheriting an inline-union base fails closed.
    let base_with_union = struct_rec(
        "struct.Base",
        8,
        8,
        json!([{"name": "u", "ty": rec_ty("union.U"), "offset_bits": 0, "is_const": false}]),
    );
    let union_base_bundle = cxx20_bundle(
        json!([derived_rec, base_with_union, union_rec("union.U")]),
        json!([read_y_fn]),
    );
    match lower_bundle_json(&union_base_bundle, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("struct.Derived"), "got: {detail}");
            assert!(detail.contains("struct.Base"), "got: {detail}");
            assert!(detail.contains("union.U"), "got: {detail}");
        }
        other => panic!("expected UnsupportedConstruct for inline-union base, got {other:?}"),
    }
    let union_base_bundle_base_first = cxx20_bundle(
        json!([union_rec("union.U"), base_with_union, derived_rec]),
        json!([read_y_fn]),
    );
    match lower_bundle_json(&union_base_bundle_base_first, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("struct.Base"), "got: {detail}");
            assert!(detail.contains("union.U"), "got: {detail}");
        }
        other => panic!("expected UnsupportedConstruct for inline-union base, got {other:?}"),
    }

    // 2. Accessed derived struct inheriting an unlowerable base fails closed.
    let bad_base = struct_rec(
        "struct.Base",
        8,
        8,
        json!([{
            "name": "d",
            "ty": {"kind": "unsupported", "desc": "double"},
            "offset_bits": 0,
            "is_const": false
        }]),
    );
    let bad_base_bundle = cxx20_bundle(json!([bad_base, derived_rec]), json!([read_y_fn]));
    assert!(matches!(
        lower_bundle_json(&bad_base_bundle, &Options::default()),
        Err(LowerError::UnsupportedConstruct { .. })
    ));

    // 3. Pointer-only derived struct with inline-union base is omitted opaque.
    let outer_rec = struct_rec(
        "struct.Outer",
        16,
        8,
        json!([
            {"name": "tag", "ty": i32_ty(), "offset_bits": 0, "is_const": false},
            {
                "name": "d",
                "ty": ptr_ty(rec_ty("struct.Derived"), false),
                "offset_bits": 64,
                "is_const": false
            }
        ]),
    );
    let read_outer_fn = json!({
        "symbol": "read_outer_tag",
        "unmangled_name": "read_outer_tag",
        "is_definition": true,
        "return_ty": i32_ty(),
        "params": [{"name": "o", "ty": outer_ptr, "is_const": false}],
        "abi_witness": {
            "cc": "c",
            "param_passing": [{"kind": "direct_ptr"}],
            "return_passing": {"kind": "direct_int", "bits": 32}
        },
        "body_stmt": {
            "kind": "compound",
            "stmts": [{
                "kind": "return",
                "expr": l2r(
                    json!({
                        "kind": "member",
                        "base": l2r(param_ref(0, 0, outer_ptr.clone(), false), outer_ptr),
                        "is_arrow": true,
                        "field_name": "tag",
                        "record_id": "struct.Outer",
                        "field_idx": 0,
                        "ty": i32_ty(),
                        "value_category": "lvalue"
                    }),
                    i32_ty()
                )
            }]
        }
    });
    let ptr_only_bundle = cxx20_bundle(
        json!([union_rec("union.U"), base_with_union, derived_rec, outer_rec]),
        json!([read_outer_fn]),
    );
    let prog = lower_bundle_json(&ptr_only_bundle, &Options::default())
        .expect("pointer-only derived struct with inline-union base must be opaque");
    assert_eq!(prog.records.len(), 1);
    assert_eq!(prog.records[0].record_id, "struct.Outer");

    // 4. Pointer-only derived struct with unlowerable base is omitted opaque.
    let ptr_only_bad_base =
        cxx20_bundle(json!([bad_base, derived_rec, outer_rec]), json!([read_outer_fn]));
    let prog = lower_bundle_json(&ptr_only_bad_base, &Options::default())
        .expect("pointer-only derived struct with unlowerable base must be opaque");
    assert_eq!(prog.records.len(), 1);
    assert_eq!(prog.records[0].record_id, "struct.Outer");
}

#[test]
fn union_deref_returned_as_ref_fails_closed() {
    // `union U& id(union U* p) { return *p; }` uses `AddrOf` on `*p`, which
    // requires `union.U` layout in `Trusted.CppSemantics`, so it fails closed.
    let u_ptr = ptr_ty(rec_ty("union.U"), false);
    let bundle = cxx20_bundle(
        json!([union_rec("union.U")]),
        json!([{
            "symbol": "deref_u_ref",
            "unmangled_name": "deref_u_ref",
            "is_definition": true,
            "return_ty": ref_ty(rec_ty("union.U"), false, false),
            "params": [{"name": "p", "ty": u_ptr, "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "direct_ptr"}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": {
                        "kind": "unary_op",
                        "op": "deref",
                        "sub": l2r(param_ref(0, 0, u_ptr.clone(), false), u_ptr),
                        "ty": rec_ty("union.U"),
                        "value_category": "lvalue"
                    }
                }]
            }
        }]),
    );
    match lower_bundle_json(&bundle, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("union.U"), "got: {detail}");
        }
        other => panic!("expected UnsupportedConstruct for union deref ref, got {other:?}"),
    }
}

#[test]
fn cxx_incdec_and_compound_assign_pin_deref_chain_before_mutation() {
    // `struct Node { Node* next; };` with `++(arr->next->next)`,
    // `(arr->next->next += 1)`, and `Node*& r = ++(arr->next->next);`.
    // Pinning `arr->next` into a temporary before storing ensures subsequent
    // reads and `&` bindings still designate the original `Node::next` slot.
    let node_ptr = ptr_ty(rec_ty("struct.Node"), false);
    let node_rec = struct_rec(
        "struct.Node",
        8,
        8,
        json!([{"name": "next", "ty": node_ptr, "offset_bits": 0, "is_const": false}]),
    );
    let arr_next = || {
        json!({
            "kind": "member",
            "base": l2r(param_ref(0, 0, node_ptr.clone(), false), node_ptr.clone()),
            "is_arrow": true,
            "field_name": "next",
            "record_id": "struct.Node",
            "field_idx": 0,
            "ty": node_ptr,
            "value_category": "lvalue"
        })
    };
    let arr_next_next = || {
        json!({
            "kind": "member",
            "base": l2r(arr_next(), node_ptr.clone()),
            "is_arrow": true,
            "field_name": "next",
            "record_id": "struct.Node",
            "field_idx": 0,
            "ty": node_ptr,
            "value_category": "lvalue"
        })
    };
    let preinc_chain = json!({
        "kind": "unary_op",
        "op": "pre_inc",
        "sub": arr_next_next(),
        "ty": node_ptr,
        "value_category": "lvalue"
    });
    let add_assign_chain = json!({
        "kind": "binary_op",
        "op": "add_assign",
        "lhs": arr_next_next(),
        "rhs": int_lit(1),
        "compute_lhs_ty": node_ptr,
        "compute_result_ty": node_ptr,
        "ty": node_ptr,
        "value_category": "lvalue"
    });
    let assign_chain = json!({
        "kind": "binary_op",
        "op": "assign",
        "lhs": arr_next_next(),
        "rhs": l2r(param_ref(1, 1, node_ptr.clone(), false), node_ptr.clone()),
        "ty": node_ptr,
        "value_category": "lvalue"
    });
    let bundle = cxx20_bundle(
        json!([node_rec]),
        json!([
            {
                "symbol": "preinc_val",
                "unmangled_name": "preinc_val",
                "is_definition": true,
                "return_ty": node_ptr,
                "params": [{"name": "arr", "ty": node_ptr, "is_const": false}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{"kind": "return", "expr": l2r(preinc_chain.clone(), node_ptr.clone())}]
                }
            },
            {
                "symbol": "add_assign_val",
                "unmangled_name": "add_assign_val",
                "is_definition": true,
                "return_ty": node_ptr,
                "params": [{"name": "arr", "ty": node_ptr, "is_const": false}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{"kind": "return", "expr": l2r(add_assign_chain, node_ptr.clone())}]
                }
            },
            {
                "symbol": "preinc_ref",
                "unmangled_name": "preinc_ref",
                "is_definition": true,
                "return_ty": ref_ty(node_ptr.clone(), false, false),
                "params": [{"name": "arr", "ty": node_ptr, "is_const": false}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{"kind": "return", "expr": preinc_chain}]
                }
            },
            {
                "symbol": "assign_val",
                "unmangled_name": "assign_val",
                "is_definition": true,
                "return_ty": node_ptr,
                "params": [
                    {"name": "arr", "ty": node_ptr, "is_const": false},
                    {"name": "q", "ty": node_ptr, "is_const": false}
                ],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}, {"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{"kind": "return", "expr": l2r(assign_chain, node_ptr.clone())}]
                }
            }
        ]),
    );

    let prog =
        lower_bundle_json(&bundle, &Options::default()).expect("chained lvalue ops must lower");
    for sym in ["preinc_val", "add_assign_val", "preinc_ref", "assign_val"] {
        let b = body_by_id(&prog.bodies, sym);
        let stmts: Vec<&Stmt> = b.blocks.iter().flat_map(|bb| &bb.stmts).collect();
        // Find the temp pinning `arr->next` (`Place(1, [Deref, Field])`).
        let pin_tmp = stmts.iter().find_map(|st| match st {
            Stmt::Assign(dst, _, Expr::ReadPlace(src, _))
                if dst.projs.is_empty()
                    && src.base == 1
                    && matches!(src.projs.as_slice(), [Proj::Deref, Proj::Field(..)]) =>
            {
                Some(dst.base)
            }
            _ => None,
        });
        let pin_tmp = pin_tmp.unwrap_or_else(|| {
            panic!("{sym} must pin `arr->next` into a temporary before mutation: {b:?}")
        });
        // No statement may use an unpinned double-deref projection chain.
        for st in &stmts {
            let check_place = |p: &anneal_lower_cpp::ir::Place| {
                let derefs = p.projs.iter().filter(|pr| matches!(pr, Proj::Deref)).count();
                assert!(derefs <= 1, "{sym} used unpinned multi-deref place {p:?} in {st:?}");
            };
            match st {
                Stmt::Assign(dst, _, expr) => {
                    check_place(dst);
                    if let Expr::ReadPlace(p, _) | Expr::AddrOf(p, _) = expr {
                        check_place(p);
                    }
                }
                Stmt::ZeroInit(dst, _) => check_place(dst),
                Stmt::StorageLive(_) | Stmt::StorageDead(_) => {}
            }
        }
        // Return slot `_0` must read/take address of `(*pin_tmp).next`.
        let ret_uses_pin = stmts.iter().any(|st| match st {
            Stmt::Assign(dst, _, Expr::ReadPlace(p, _))
            | Stmt::Assign(dst, _, Expr::AddrOf(p, _))
                if dst.base == 0 && dst.projs.is_empty() =>
            {
                p.base == pin_tmp && matches!(p.projs.as_slice(), [Proj::Deref, Proj::Field(..)])
            }
            _ => false,
        });
        assert!(ret_uses_pin, "{sym} return must use pinned temporary {pin_tmp}: {b:?}");
    }
}

#[test]
fn cxx_lvalue_to_rvalue_validates_intermediate_noop_casts_and_nullptr_t() {
    let i32_ptr = ptr_ty(i32_ty(), false);
    let restrict_i32_ptr = json!({
        "kind": "ptr",
        "pointee": i32_ty(),
        "is_const": false,
        "is_restrict": true,
        "may_alias": false
    });
    let volatile_i32 = json!({"kind": "unsupported", "desc": "volatile int"});

    // 1. Intermediate `restrict` pointer inside nested Noop fails closed.
    let restrict_nested = cxx20_bundle(
        json!([]),
        json!([{
            "symbol": "nested_restrict",
            "unmangled_name": "nested_restrict",
            "is_definition": true,
            "return_ty": i32_ptr,
            "params": [{"name": "p", "ty": i32_ptr, "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "direct_ptr"}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": l2r(
                        noop_lval(
                            noop_lval(param_ref(0, 0, i32_ptr.clone(), false), restrict_i32_ptr),
                            i32_ptr.clone()
                        ),
                        i32_ptr.clone()
                    )
                }]
            }
        }]),
    );
    assert!(matches!(
        lower_bundle_json(&restrict_nested, &Options::default()),
        Err(LowerError::UnsupportedConstruct { .. })
    ));

    // 2. Intermediate unsupported (`volatile int`) Noop fails closed.
    let volatile_nested = cxx20_bundle(
        json!([]),
        json!([{
            "symbol": "nested_volatile",
            "unmangled_name": "nested_volatile",
            "is_definition": true,
            "return_ty": i32_ty(),
            "params": [{"name": "x", "ty": i32_ty(), "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_int", "bits": 32}],
                "return_passing": {"kind": "direct_int", "bits": 32}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": l2r(
                        noop_lval(
                            noop_lval(param_ref(0, 0, i32_ty(), false), volatile_i32),
                            i32_ty()
                        ),
                        i32_ty()
                    )
                }]
            }
        }]),
    );
    assert!(matches!(
        lower_bundle_json(&volatile_nested, &Options::default()),
        Err(LowerError::UnsupportedConstruct { .. })
    ));

    // 3. Incompatible intermediate type (`int*` inside `int`) is malformed.
    let bad_mid_nested = cxx20_bundle(
        json!([]),
        json!([{
            "symbol": "nested_mismatch",
            "unmangled_name": "nested_mismatch",
            "is_definition": true,
            "return_ty": i32_ty(),
            "params": [{"name": "x", "ty": i32_ty(), "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_int", "bits": 32}],
                "return_passing": {"kind": "direct_int", "bits": 32}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": l2r(
                        noop_lval(
                            noop_lval(param_ref(0, 0, i32_ty(), false), i32_ptr.clone()),
                            i32_ty()
                        ),
                        i32_ty()
                    )
                }]
            }
        }]),
    );
    assert!(matches!(
        lower_bundle_json(&bad_mid_nested, &Options::default()),
        Err(LowerError::Malformed { .. })
    ));

    // 4. `LvalueToRvalue` of `std::nullptr_t` at wrong type is malformed.
    let bad_nullptr_l2r = cxx20_bundle(
        json!([]),
        json!([{
            "symbol": "bad_nullptr_read",
            "unmangled_name": "bad_nullptr_read",
            "is_definition": true,
            "return_ty": i32_ptr,
            "params": [{"name": "np", "ty": {"kind": "nullptr_t"}, "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "direct_ptr"}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": l2r(
                        param_ref(0, 0, json!({"kind": "nullptr_t"}), false),
                        i32_ptr
                    )
                }]
            }
        }]),
    );
    assert!(matches!(
        lower_bundle_json(&bad_nullptr_l2r, &Options::default()),
        Err(LowerError::Malformed { .. })
    ));
}

#[test]
fn cxx_ctor_observes_this_via_ref_member_init_list_and_lvalue_cond() {
    let self_ref_ty = rec_ty("struct.SelfRef");
    let self_ref_ptr = ptr_ty(self_ref_ty.clone(), false);
    let this_expr =
        |pty: Value| json!({"kind": "cxx_this", "ty": pty, "value_category": "prvalue"});

    // 1. Trivially copyable `struct SelfRef`: `SelfRef() : x(0), r(this->x)`.
    let self_ref_rec = json!({
        "id": "struct.SelfRef",
        "is_union": false,
        "is_cxx_record": true,
        "is_trivially_copyable": true,
        "has_address_dependent_ctor": false,
        "size_bytes": 16,
        "align_bytes": 8,
        "fields": [
            {"name": "x", "ty": i32_ty(), "offset_bits": 0, "is_const": false},
            {"name": "r", "ty": ref_ty(i32_ty(), false, false), "offset_bits": 64, "is_const": false}
        ]
    });
    let bundle_ref_ctor = cxx20_bundle(
        json!([self_ref_rec]),
        json!([
            {
                "symbol": "make_self_ref",
                "unmangled_name": "make_self_ref",
                "is_definition": true,
                "return_ty": self_ref_ty,
                "params": [],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": {
                            "kind": "construct",
                            "ty": self_ref_ty,
                            "value_category": "prvalue",
                            "is_const": false,
                            "ctor_symbol": "_ZN7SelfRefC1Ev",
                            "record_id": "struct.SelfRef",
                            "is_trivial": false,
                            "is_default": true,
                            "construction_kind": "complete",
                            "args": [],
                            "param_is_ref": []
                        }
                    }]
                }
            },
            {
                "symbol": "_ZN7SelfRefC1Ev",
                "unmangled_name": "SelfRef",
                "method_kind": "ctor",
                "is_trivial": false,
                "is_definition": true,
                "return_ty": {"kind": "void"},
                "params": [{"name": "this", "ty": self_ref_ptr, "is_this": true, "is_const": true}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "ignore"}
                },
                "ctor_inits": [
                    {
                        "kind": "field",
                        "record_id": "struct.SelfRef",
                        "field_idx": 0,
                        "init": int_lit(0)
                    },
                    {
                        "kind": "field",
                        "record_id": "struct.SelfRef",
                        "field_idx": 1,
                        "init": {
                            "kind": "member",
                            "base": this_expr(self_ref_ptr.clone()),
                            "is_arrow": true,
                            "field_name": "x",
                            "record_id": "struct.SelfRef",
                            "field_idx": 0,
                            "ty": i32_ty(),
                            "value_category": "lvalue"
                        }
                    }
                ],
                "body_stmt": {"kind": "compound", "stmts": []}
            }
        ]),
    );
    match lower_bundle_json(&bundle_ref_ctor, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("address-dependent constructor"), "got: {detail}");
        }
        other => panic!("expected address-dependent ctor rejection, got {other:?}"),
    }

    // 2. Trivially copyable `struct Outer`: `Outer() : x(0), in{this->x}`.
    let inner_ty = rec_ty("struct.Inner");
    let outer_ty = rec_ty("struct.Outer");
    let outer_ptr = ptr_ty(outer_ty.clone(), false);
    let inner_rec = json!({
        "id": "struct.Inner",
        "is_union": false,
        "is_cxx_record": true,
        "is_trivially_copyable": true,
        "size_bytes": 8,
        "align_bytes": 8,
        "fields": [
            {"name": "r", "ty": ref_ty(i32_ty(), false, false), "offset_bits": 0, "is_const": false}
        ]
    });
    let outer_rec = json!({
        "id": "struct.Outer",
        "is_union": false,
        "is_cxx_record": true,
        "is_trivially_copyable": true,
        "has_address_dependent_ctor": false,
        "size_bytes": 16,
        "align_bytes": 8,
        "fields": [
            {"name": "x", "ty": i32_ty(), "offset_bits": 0, "is_const": false},
            {"name": "in", "ty": inner_ty, "offset_bits": 64, "is_const": false}
        ]
    });
    let bundle_init_list = cxx20_bundle(
        json!([inner_rec, outer_rec]),
        json!([
            {
                "symbol": "make_outer",
                "unmangled_name": "make_outer",
                "is_definition": true,
                "return_ty": outer_ty,
                "params": [],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": {
                            "kind": "construct",
                            "ty": outer_ty,
                            "value_category": "prvalue",
                            "is_const": false,
                            "ctor_symbol": "_ZN5OuterC1Ev",
                            "record_id": "struct.Outer",
                            "is_trivial": false,
                            "is_default": true,
                            "construction_kind": "complete",
                            "args": [],
                            "param_is_ref": []
                        }
                    }]
                }
            },
            {
                "symbol": "_ZN5OuterC1Ev",
                "unmangled_name": "Outer",
                "method_kind": "ctor",
                "is_trivial": false,
                "is_definition": true,
                "return_ty": {"kind": "void"},
                "params": [{"name": "this", "ty": outer_ptr, "is_this": true, "is_const": true}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "ignore"}
                },
                "ctor_inits": [
                    {
                        "kind": "field",
                        "record_id": "struct.Outer",
                        "field_idx": 0,
                        "init": int_lit(0)
                    },
                    {
                        "kind": "field",
                        "record_id": "struct.Outer",
                        "field_idx": 1,
                        "init": {
                            "kind": "init_list",
                            "inits": [{
                                "kind": "member",
                                "base": this_expr(outer_ptr.clone()),
                                "is_arrow": true,
                                "field_name": "x",
                                "record_id": "struct.Outer",
                                "field_idx": 0,
                                "ty": i32_ty(),
                                "value_category": "lvalue"
                            }],
                            "ty": inner_ty,
                            "value_category": "prvalue",
                            "is_const": false
                        }
                    }
                ],
                "body_stmt": {"kind": "compound", "stmts": []}
            }
        ]),
    );
    match lower_bundle_json(&bundle_init_list, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("address-dependent constructor"), "got: {detail}");
        }
        other => panic!("expected address-dependent ctor rejection, got {other:?}"),
    }

    // 3. Ctor using lvalue conditional `(c ? this->a : this->b) = 1`.
    let cond_ty = rec_ty("struct.CondSelf");
    let cond_ptr = ptr_ty(cond_ty.clone(), false);
    let cond_rec = json!({
        "id": "struct.CondSelf",
        "is_union": false,
        "is_cxx_record": true,
        "is_trivially_copyable": true,
        "has_address_dependent_ctor": false,
        "size_bytes": 8,
        "align_bytes": 4,
        "fields": [
            {"name": "a", "ty": i32_ty(), "offset_bits": 0, "is_const": false},
            {"name": "b", "ty": i32_ty(), "offset_bits": 32, "is_const": false}
        ]
    });
    let bundle_lval_cond = cxx20_bundle(
        json!([cond_rec]),
        json!([
            {
                "symbol": "make_cond",
                "unmangled_name": "make_cond",
                "is_definition": true,
                "return_ty": cond_ty,
                "params": [{"name": "c", "ty": {"kind": "bool"}, "is_const": false}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_int", "bits": 8}],
                    "return_passing": {"kind": "direct_int", "bits": 64}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": {
                            "kind": "construct",
                            "ty": cond_ty,
                            "value_category": "prvalue",
                            "is_const": false,
                            "ctor_symbol": "_ZN8CondSelfC1Eb",
                            "record_id": "struct.CondSelf",
                            "is_trivial": false,
                            "is_default": false,
                            "construction_kind": "complete",
                            "args": [l2r(param_ref(0, 0, json!({"kind": "bool"}), false), json!({"kind": "bool"}))],
                            "param_is_ref": [false]
                        }
                    }]
                }
            },
            {
                "symbol": "_ZN8CondSelfC1Eb",
                "unmangled_name": "CondSelf",
                "method_kind": "ctor",
                "is_trivial": false,
                "is_definition": true,
                "return_ty": {"kind": "void"},
                "params": [
                    {"name": "this", "ty": cond_ptr, "is_this": true, "is_const": true},
                    {"name": "c", "ty": {"kind": "bool"}, "is_const": false}
                ],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}, {"kind": "direct_int", "bits": 8}],
                    "return_passing": {"kind": "ignore"}
                },
                "ctor_inits": [],
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "expr_stmt",
                        "expr": {
                            "kind": "binary_op",
                            "op": "assign",
                            "lhs": {
                                "kind": "conditional",
                                "cond": l2r(param_ref(1, 1, json!({"kind": "bool"}), false), json!({"kind": "bool"})),
                                "then_expr": {
                                    "kind": "member",
                                    "base": this_expr(cond_ptr.clone()),
                                    "is_arrow": true,
                                    "field_name": "a",
                                    "record_id": "struct.CondSelf",
                                    "field_idx": 0,
                                    "ty": i32_ty(),
                                    "value_category": "lvalue"
                                },
                                "else_expr": {
                                    "kind": "member",
                                    "base": this_expr(cond_ptr.clone()),
                                    "is_arrow": true,
                                    "field_name": "b",
                                    "record_id": "struct.CondSelf",
                                    "field_idx": 1,
                                    "ty": i32_ty(),
                                    "value_category": "lvalue"
                                },
                                "ty": i32_ty(),
                                "value_category": "lvalue"
                            },
                            "rhs": int_lit(1),
                            "ty": i32_ty(),
                            "value_category": "lvalue"
                        }
                    }]
                }
            }
        ]),
    );
    match lower_bundle_json(&bundle_lval_cond, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("address-dependent constructor"), "got: {detail}");
        }
        other => panic!("expected address-dependent ctor rejection, got {other:?}"),
    }
}

#[test]
fn ptr_cast_to_union_or_inline_union_struct_fails_closed() {
    let u_ptr = ptr_ty(rec_ty("union.U"), false);
    let cu_ptr = ptr_ty(rec_ty("union.U"), true);
    let void_ptr = ptr_ty(json!({"kind": "void"}), false);
    let has_u_ptr = ptr_ty(rec_ty("struct.HasU"), false);

    // 1. `const union U* as_const(union U* p) { return p; }` emits `PtrCast`
    // targeting `const union.U*`, which requires `union.U` layout in Lean.
    let union_cast_bundle = cxx20_bundle(
        json!([union_rec("union.U")]),
        json!([{
            "symbol": "as_const_union",
            "unmangled_name": "as_const_union",
            "is_definition": true,
            "return_ty": cu_ptr,
            "params": [{"name": "p", "ty": u_ptr, "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "direct_ptr"}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": {
                        "kind": "cast",
                        "cast_kind": "noop",
                        "sub": l2r(param_ref(0, 0, u_ptr.clone(), false), u_ptr),
                        "ty": cu_ptr,
                        "value_category": "prvalue"
                    }
                }]
            }
        }]),
    );
    match lower_bundle_json(&union_cast_bundle, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("union.U"), "got: {detail}");
        }
        other => panic!("expected UnsupportedConstruct for union PtrCast, got {other:?}"),
    }

    // 2. `static_cast<HasU*>(void_ptr)` targeting an inline-union struct.
    let has_u = struct_rec(
        "struct.HasU",
        8,
        8,
        json!([{"name": "u", "ty": rec_ty("union.U"), "offset_bits": 0, "is_const": false}]),
    );
    let inline_cast_bundle = cxx20_bundle(
        json!([union_rec("union.U"), has_u]),
        json!([{
            "symbol": "from_void",
            "unmangled_name": "from_void",
            "is_definition": true,
            "return_ty": has_u_ptr,
            "params": [{"name": "p", "ty": void_ptr, "is_const": false}],
            "abi_witness": {
                "cc": "c",
                "param_passing": [{"kind": "direct_ptr"}],
                "return_passing": {"kind": "direct_ptr"}
            },
            "body_stmt": {
                "kind": "compound",
                "stmts": [{
                    "kind": "return",
                    "expr": {
                        "kind": "cast",
                        "cast_kind": "pointer_cast",
                        "sub": l2r(param_ref(0, 0, void_ptr.clone(), false), void_ptr),
                        "ty": has_u_ptr,
                        "value_category": "prvalue"
                    }
                }]
            }
        }]),
    );
    match lower_bundle_json(&inline_cast_bundle, &Options::default()) {
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains("struct.HasU"), "got: {detail}");
            assert!(detail.contains("union.U"), "got: {detail}");
        }
        other => panic!("expected UnsupportedConstruct for inline-union PtrCast, got {other:?}"),
    }
}

#[test]
fn cxx_libcxx_abi_tagged_std_builtins_lower() {
    let i32_ptr = ptr_ty(i32_ty(), false);
    let bundle = cxx20_bundle(
        json!([]),
        json!([
            {
                "symbol": "move_abi_tag",
                "unmangled_name": "move_abi_tag",
                "is_definition": true,
                "return_ty": i32_ty(),
                "params": [{"name": "x", "ty": i32_ty(), "is_const": false}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_int", "bits": 32}],
                    "return_passing": {"kind": "direct_int", "bits": 32}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": l2r(
                            json!({
                                "kind": "call",
                                "callee_symbol": "_ZNSt3__14moveB8ne200100IRiEEONSt3__116remove_referenceIT_E4typeEOS3_",
                                "is_indirect": false,
                                "is_builtin": true,
                                "returns_ref": true,
                                "args": [param_ref(0, 0, i32_ty(), false)],
                                "param_is_ref": [true],
                                "ty": i32_ty(),
                                "value_category": "xvalue"
                            }),
                            i32_ty()
                        )
                    }]
                }
            },
            {
                "symbol": "addressof_abi_tag",
                "unmangled_name": "addressof_abi_tag",
                "is_definition": true,
                "return_ty": i32_ptr,
                "params": [{"name": "x", "ty": ref_ty(i32_ty(), false, false), "is_const": false}],
                "abi_witness": {
                    "cc": "c",
                    "param_passing": [{"kind": "direct_ptr"}],
                    "return_passing": {"kind": "direct_ptr"}
                },
                "body_stmt": {
                    "kind": "compound",
                    "stmts": [{
                        "kind": "return",
                        "expr": {
                            "kind": "call",
                            "callee_symbol": "_ZNSt3__19addressofB8ne200100IiEEPT_RS1_",
                            "is_indirect": false,
                            "is_builtin": true,
                            "returns_ref": false,
                            "args": [param_ref(0, 0, i32_ty(), true)],
                            "param_is_ref": [true],
                            "ty": i32_ptr,
                            "value_category": "prvalue"
                        }
                    }]
                }
            }
        ]),
    );
    let prog = lower_bundle_json(&bundle, &Options::default())
        .expect("libc++ ABI-tagged std::move and std::addressof builtins must lower");
    assert_eq!(prog.bodies.len(), 2);
}
