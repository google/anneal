// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for generalized fixed-vtable host-call lifting,
//! call-site C-variadic monomorphization with default promotions, incomplete
//! tag-pointer lowering, fail-closed pointer-integer cast handling, 4-origin
//! `JNIEnv*` / `JavaVM*` provenance, `*_jni.inc` metadata, and
//! `LazyGet` / `RegisterNatives` recognition.

use std::process::Command;

use anneal_lower_cpp::{
    ir::{Expr, Sign, Stmt, Terminator, Ty, Width},
    lower::lower_bundle_with_options,
    lower_bundle_json, lower_bundle_json_to_lean_with_options, lower_bundle_json_with_options,
    raw::{parse_bundle, CastKind, RawExprKind, RawType},
    LowerError, LowerOptions, Options, VtableLiftConfig,
};
use serde_json::{json, Value};

fn void_t() -> Value {
    json!({"kind": "void"})
}
fn bool_t() -> Value {
    json!({"kind": "bool"})
}
fn i8_t() -> Value {
    json!({"kind": "int", "bits": 8, "signed": true, "is_char_like": true})
}
fn i32_t() -> Value {
    json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false})
}
fn i64_t() -> Value {
    json!({"kind": "int", "bits": 64, "signed": true, "is_char_like": false})
}
fn ptr_t(pointee: Value, is_const: bool) -> Value {
    json!({
        "kind": "ptr",
        "pointee": pointee,
        "is_const": is_const,
        "is_restrict": false,
        "may_alias": false
    })
}
fn rec_t(id: &str) -> Value {
    json!({"kind": "record", "id": id})
}
fn incomplete_rec_t(id: &str) -> Value {
    json!({"kind": "record", "id": id, "is_incomplete": true})
}
fn jobject_t() -> Value {
    ptr_t(incomplete_rec_t("struct._jobject"), false)
}
fn jclass_t() -> Value {
    ptr_t(incomplete_rec_t("struct._jclass"), false)
}
fn jmethod_id_t() -> Value {
    ptr_t(incomplete_rec_t("struct._jmethodID"), false)
}
fn jfield_id_t() -> Value {
    ptr_t(incomplete_rec_t("struct._jfieldID"), false)
}
fn c_jni_env_t() -> Value {
    ptr_t(ptr_t(rec_t("struct.JNINativeInterface_"), true), false)
}
fn c_java_vm_t() -> Value {
    ptr_t(ptr_t(rec_t("struct.JNIInvokeInterface_"), true), false)
}
fn c_str_t() -> Value {
    ptr_t(i8_t(), true)
}

fn var_ref(id: u32, ty: Value, is_param: bool, param_idx: Option<u32>) -> Value {
    json!({
        "kind": "var_ref",
        "var_id": id,
        "is_param": is_param,
        "param_idx": param_idx,
        "ty": ty,
        "value_category": "lvalue"
    })
}

fn l2r(sub: Value) -> Value {
    let ty = sub["ty"].clone();
    json!({
        "kind": "cast",
        "cast_kind": "lvalue_to_rvalue",
        "sub": sub,
        "ty": ty,
        "value_category": "prvalue"
    })
}

fn int_lit(val: i64, bits: u64, signed: bool) -> Value {
    json!({
        "kind": "int_lit",
        "value_str": val.to_string(),
        "bits": bits,
        "signed": signed,
        "ty": {"kind": "int", "bits": bits, "signed": signed, "is_char_like": false},
        "value_category": "prvalue"
    })
}

fn bool_lit(val: bool) -> Value {
    json!({"kind": "bool_lit", "value": val, "ty": bool_t(), "value_category": "prvalue"})
}

fn string_lit(s: &str) -> Value {
    json!({
        "kind": "string_lit",
        "value": s,
        "is_valid_utf8": true,
        "byte_len": s.len(),
        "is_ascii": s.is_ascii(),
        "ty": c_str_t(),
        "value_category": "prvalue"
    })
}

fn cast_expr(kind: &str, sub: Value, ty: Value) -> Value {
    json!({
        "kind": "cast",
        "cast_kind": kind,
        "sub": sub,
        "ty": ty,
        "value_category": "prvalue"
    })
}

fn addr_of(sub: Value) -> Value {
    let ty = ptr_t(sub["ty"].clone(), false);
    json!({
        "kind": "unary_op",
        "op": "addr_of",
        "sub": sub,
        "ty": ty,
        "value_category": "prvalue"
    })
}

fn deref_expr(sub: Value) -> Value {
    let ty = sub["ty"]["pointee"].clone();
    json!({
        "kind": "unary_op",
        "op": "deref",
        "sub": sub,
        "ty": ty,
        "value_category": "lvalue"
    })
}

fn assign_expr(lhs: Value, rhs: Value, ty: Value) -> Value {
    json!({
        "kind": "binary_op",
        "op": "assign",
        "lhs": lhs,
        "rhs": rhs,
        "ty": ty,
        "value_category": "prvalue"
    })
}

fn abi_passing(ty: &Value) -> Value {
    match ty["kind"].as_str().unwrap() {
        "void" => json!({"kind": "ignore"}),
        "bool" => json!({"kind": "extend_int", "bits": 1}),
        "int" => {
            let bits = ty["bits"].as_u64().unwrap();
            if bits < 32 {
                json!({"kind": "extend_int", "bits": bits})
            } else {
                json!({"kind": "direct_int", "bits": bits})
            }
        }
        _ => json!({"kind": "direct_ptr"}),
    }
}

fn mk_fn(
    sym: &str,
    ret: Value,
    params: Vec<(&str, Value)>,
    body: Option<Value>,
    is_variadic: bool,
) -> Value {
    let param_passing: Vec<Value> = params.iter().map(|(_, t)| abi_passing(t)).collect();
    let param_objs: Vec<Value> =
        params.into_iter().map(|(n, t)| json!({"name": n, "ty": t, "is_const": false})).collect();
    json!({
        "symbol": sym,
        "unmangled_name": sym,
        "is_extern_c": true,
        "is_definition": body.is_some(),
        "is_variadic": is_variadic,
        "return_ty": ret,
        "params": param_objs,
        "abi_witness": {
            "cc": "c",
            "return_passing": abi_passing(&ret),
            "param_passing": param_passing
        },
        "body_stmt": body
    })
}

fn opaque_vtable_record(id: &str) -> Value {
    json!({
        "id": id,
        "is_union": false,
        "size_bytes": 64,
        "align_bytes": 8,
        "fields": [{
            "name": "slot0",
            "offset_bits": 0,
            "bit_width": null,
            "ty": {"kind": "unsupported", "desc": "int (*)(void *)"},
            "is_const": false
        }]
    })
}

fn mk_bundle(cxx: bool, records: Vec<Value>, functions: Vec<Value>, extra: Value) -> String {
    let mut root = json!({
        "schema_version": 1,
        "tu_main_file": if cxx { "sample.cc" } else { "sample.c" },
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": cxx,
            "lang_standard": if cxx { "c++20" } else { "c11" },
            "pointer_width_bits": 64,
            "char_is_signed": true,
            "strict_aliasing": true,
            "signed_overflow": "iso_ub",
            "exceptions_enabled": false,
            "fast_math": false,
            "little_endian": true
        },
        "records": records,
        "functions": functions
    });
    if let Some(map) = extra.as_object() {
        let root_map = root.as_object_mut().unwrap();
        for (k, v) in map {
            root_map.insert(k.clone(), v.clone());
        }
    }
    root.to_string()
}

struct VtableCallSpec<'a> {
    record_id: &'a str,
    record_name: &'a str,
    slot_name: &'a str,
    is_arrow: bool,
    base: Value,
    args: Vec<Value>,
    ret_ty: Value,
    is_variadic: bool,
    fixed_param_count: u32,
}

fn vtable_call_expr(spec: VtableCallSpec<'_>) -> Value {
    json!({
        "kind": "call",
        "callee_symbol": null,
        "is_indirect": true,
        "args": spec.args,
        "vtable_slot": {
            "record_id": spec.record_id,
            "record_name": spec.record_name,
            "slot_name": spec.slot_name,
            "field_idx": 0,
            "is_arrow": spec.is_arrow,
            "base": spec.base,
            "is_variadic": spec.is_variadic,
            "fixed_param_count": spec.fixed_param_count
        },
        "ty": spec.ret_ty,
        "value_category": "prvalue"
    })
}

fn assert_err<T: std::fmt::Debug>(
    label: &str,
    res: Result<T, LowerError>,
    kind: &str,
    needle: &str,
) {
    let err = res.expect_err(label);
    assert_eq!(err.kind_name(), kind, "{label}: unexpected error variant {err:?}");
    assert!(err.to_string().contains(needle), "{label}: expected {needle:?} in error `{err}`");
}

#[test]
fn generic_c_vtable_lift_fixed_and_variadic_and_ssenf() {
    let ops_ptr = ptr_t(rec_t("struct.OpsTable"), false);
    let call_read = vtable_call_expr(VtableCallSpec {
        record_id: "struct.OpsTable",
        record_name: "OpsTable",
        slot_name: "read",
        is_arrow: true,
        base: l2r(var_ref(0, ops_ptr.clone(), true, Some(0))),
        args: vec![
            l2r(var_ref(0, ops_ptr.clone(), true, Some(0))),
            l2r(var_ref(1, i32_t(), true, Some(1))),
        ],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 2,
    });
    let call_dot = vtable_call_expr(VtableCallSpec {
        record_id: "struct.OpsTable",
        record_name: "OpsTable",
        slot_name: "read",
        is_arrow: false,
        base: deref_expr(l2r(var_ref(0, ops_ptr.clone(), true, Some(0)))),
        args: vec![
            l2r(var_ref(0, ops_ptr.clone(), true, Some(0))),
            l2r(var_ref(1, i32_t(), true, Some(1))),
        ],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 2,
    });
    let call_log = vtable_call_expr(VtableCallSpec {
        record_id: "struct.OpsTable",
        record_name: "OpsTable",
        slot_name: "log",
        is_arrow: true,
        base: l2r(var_ref(0, ops_ptr.clone(), true, Some(0))),
        args: vec![
            l2r(var_ref(0, ops_ptr.clone(), true, Some(0))),
            string_lit("msg"),
            bool_lit(true),
            int_lit(7, 16, true),
        ],
        ret_ty: i32_t(),
        is_variadic: true,
        fixed_param_count: 2,
    });
    let body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "expr_stmt", "expr": call_read},
            {"kind": "expr_stmt", "expr": call_dot},
            {"kind": "return", "expr": call_log}
        ]
    });
    let bundle_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.OpsTable")],
        vec![mk_fn(
            "use_ops",
            i32_t(),
            vec![("ops", ops_ptr.clone()), ("n", i32_t())],
            Some(body),
            false,
        )],
        json!({}),
    );

    // Default options fail closed on indirect calls.
    assert_err(
        "default config rejects vtable call",
        lower_bundle_json(&bundle_json, &Options::default()),
        "UnsupportedConstruct",
        "indirect call through a function pointer",
    );

    // Configured allowlist lifts both fixed and variadic slots cleanly.
    let opts = LowerOptions {
        entry: Some("use_ops".into()),
        vtables: VtableLiftConfig::default()
            .with_slot("struct.OpsTable", "read", "OpsTable::read")
            .with_variadic_slot("struct.OpsTable", "log", "OpsTable::log"),
    };
    let prog =
        lower_bundle_json_with_options(&bundle_json, &opts).expect("generic vtable lift succeeds");
    assert!(prog.is_partial);
    assert!(prog.records.is_empty(), "OpsTable stays opaque");
    assert!(
        !prog.bodies[0].blocks.iter().any(|blk| blk.stmts.iter().any(|s| matches!(
            s,
            Stmt::Assign(_, _, Expr::AddrOf(place, _))
                if place.projs.as_slice() == [anneal_lower_cpp::ir::Proj::Deref]
        ))),
        "opaque OpsTable pointer guard must not emit AddrOf(Deref)"
    );
    assert!(prog.bodies.iter().any(|b| b.identity == "OpsTable::read" && b.is_external));
    let log_stub = prog
        .bodies
        .iter()
        .find(|b| b.identity == "OpsTable::log_2__i32_i32")
        .expect("monomorphized variadic log stub with promoted bool/i16 -> i32");
    assert!(log_stub.is_external);
    assert_eq!(log_stub.sig.params.len(), 5);
    assert_eq!(log_stub.sig.params[0].pointee(), Some(&Ty::Record("struct.OpsTable".into())));
    assert_eq!(log_stub.sig.params[3], Ty::I32);
    assert_eq!(log_stub.sig.params[4], Ty::I32);

    // Unlisted slot on an allowlisted record fails closed with a clear message.
    let call_close = vtable_call_expr(VtableCallSpec {
        record_id: "struct.OpsTable",
        record_name: "OpsTable",
        slot_name: "close",
        is_arrow: true,
        base: l2r(var_ref(0, ops_ptr.clone(), true, Some(0))),
        args: vec![l2r(var_ref(0, ops_ptr.clone(), true, Some(0)))],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 1,
    });
    let close_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.OpsTable")],
        vec![mk_fn(
            "use_close",
            i32_t(),
            vec![("ops", ops_ptr.clone())],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": call_close}]})),
            false,
        )],
        json!({}),
    );
    let opts_any = LowerOptions { entry: None, vtables: opts.vtables.clone() };
    assert_err(
        "unlisted slot fails closed",
        lower_bundle_json_with_options(&close_json, &opts_any),
        "UnsupportedConstruct",
        "unmodeled vtable slot `struct.OpsTable::close`",
    );

    // SSENF catches unsequenced side effect between vtable base and argument.
    let unseq_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.OpsTable",
        record_name: "OpsTable",
        slot_name: "read",
        is_arrow: true,
        base: json!({
            "kind": "unary_op",
            "op": "post_inc",
            "sub": var_ref(0, ops_ptr.clone(), true, Some(0)),
            "ty": ops_ptr.clone(),
            "value_category": "prvalue"
        }),
        args: vec![l2r(var_ref(0, ops_ptr.clone(), true, Some(0))), int_lit(1, 32, true)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 2,
    });
    let unseq_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.OpsTable")],
        vec![mk_fn(
            "unseq_ops",
            i32_t(),
            vec![("ops", ops_ptr)],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": unseq_call}]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "SSENF rejects unsequenced vtable base and arg",
        lower_bundle_json_with_options(&unseq_json, &opts_any),
        "UnsequencedSideEffects",
        "call arguments",
    );
}

#[test]
fn jni_vtable_lift_variadic_monomorph_and_incomplete_tags() {
    let env_var = var_ref(0, c_jni_env_t(), true, Some(0));
    let cls_var = var_ref(1, jclass_t(), true, Some(1));
    let mid_var = var_ref(2, jmethod_id_t(), true, Some(2));

    let env_vtable_base = l2r(deref_expr(l2r(env_var.clone())));
    let call_zero = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "NewObject",
        is_arrow: true,
        base: env_vtable_base.clone(),
        args: vec![l2r(env_var.clone()), l2r(cls_var.clone()), l2r(mid_var.clone())],
        ret_ty: jobject_t(),
        is_variadic: true,
        fixed_param_count: 3,
    });
    let call_i32 = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "NewObject",
        is_arrow: true,
        base: env_vtable_base.clone(),
        args: vec![
            l2r(env_var.clone()),
            l2r(cls_var.clone()),
            l2r(mid_var.clone()),
            int_lit(42, 32, true),
        ],
        ret_ty: jobject_t(),
        is_variadic: true,
        fixed_param_count: 3,
    });
    let call_i64 = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "NewObject",
        is_arrow: true,
        base: env_vtable_base.clone(),
        args: vec![
            l2r(env_var.clone()),
            l2r(cls_var.clone()),
            l2r(mid_var.clone()),
            int_lit(42, 64, true),
        ],
        ret_ty: jobject_t(),
        is_variadic: true,
        fixed_param_count: 3,
    });
    let call_find = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "FindClass",
        is_arrow: true,
        base: env_vtable_base,
        args: vec![l2r(env_var), string_lit("java/lang/String")],
        ret_ty: jclass_t(),
        is_variadic: false,
        fixed_param_count: 2,
    });
    let body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "expr_stmt", "expr": call_find},
            {"kind": "expr_stmt", "expr": call_zero},
            {"kind": "expr_stmt", "expr": call_i32},
            {"kind": "return", "expr": call_i64}
        ]
    });
    let mut f = mk_fn(
        "Java_Demo_make",
        jobject_t(),
        vec![("env", c_jni_env_t()), ("cls", jclass_t()), ("mid", jmethod_id_t())],
        Some(body),
        false,
    );
    f["presumed_file"] = json!("Demo_jni.inc");

    let bundle_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![f],
        json!({}),
    );

    let parsed = parse_bundle(&bundle_json).expect("parse bundle");
    assert_eq!(parsed.functions[0].presumed_file.as_deref(), Some("Demo_jni.inc"));
    assert!(matches!(
        &parsed.functions[0].return_ty,
        RawType::Ptr { pointee, .. } if matches!(&**pointee, RawType::IncompleteRecord { id } if id == "struct._jobject")
    ));

    let opts =
        LowerOptions { entry: Some("Java_Demo_make".into()), vtables: VtableLiftConfig::jni() };
    let prog = lower_bundle_with_options(&parsed, &opts).expect("JNI vtable lift succeeds");
    assert!(prog.is_partial);
    // Incomplete records and JNINativeInterface_ remain omitted (opaque).
    assert!(prog.records.is_empty());
    let stub_ids: Vec<&str> = prog.bodies.iter().map(|b| b.identity.as_str()).collect();
    assert!(stub_ids.contains(&"jni::FindClass"));
    assert!(stub_ids.contains(&"jni::NewObject_0"));
    assert!(stub_ids.contains(&"jni::NewObject_1__i32"));
    assert!(stub_ids.contains(&"jni::NewObject_1__i64"));
    assert!(stub_ids.iter().any(|s| s.starts_with("anneal.cstr.")));

    // Lean rendering succeeds cleanly without altering Trusted.CppAst.
    let lean = lower_bundle_json_to_lean_with_options(&bundle_json, &opts, "CapturedJni")
        .expect("Lean emission succeeds");
    assert!(lean.contains("jni::NewObject_1__i32"));
    assert!(lean.contains("jni::NewObject_1__i64"));
    assert!(lean.contains("CppTy.record \"struct._jobject\""));
}

#[test]
fn jni_forbidden_slots_and_invalid_variadics_fail_closed() {
    let env_var = var_ref(0, c_jni_env_t(), true, Some(0));
    let cls_var = var_ref(1, jclass_t(), true, Some(1));
    let mid_var = var_ref(2, jmethod_id_t(), true, Some(2));
    let env_base = l2r(deref_expr(l2r(env_var.clone())));
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };

    for (slot, variadic, fixed, args) in [
        ("DefineClass", false, 2u32, vec![l2r(env_var.clone()), l2r(cls_var.clone())]),
        (
            "NewObjectV",
            false,
            3u32,
            vec![l2r(env_var.clone()), l2r(cls_var.clone()), l2r(mid_var.clone())],
        ),
        (
            "CallIntMethodV",
            false,
            3u32,
            vec![l2r(env_var.clone()), l2r(cls_var.clone()), l2r(mid_var.clone())],
        ),
        (
            "NewObject",
            true,
            3u32,
            vec![
                l2r(env_var.clone()),
                l2r(cls_var.clone()),
                l2r(mid_var.clone()),
                int_lit(1, 128, true),
            ],
        ),
    ] {
        let call = vtable_call_expr(VtableCallSpec {
            record_id: "struct.JNINativeInterface_",
            record_name: "JNINativeInterface_",
            slot_name: slot,
            is_arrow: true,
            base: env_base.clone(),
            args,
            ret_ty: i32_t(),
            is_variadic: variadic,
            fixed_param_count: fixed,
        });
        let b = mk_bundle(
            false,
            vec![opaque_vtable_record("struct.JNINativeInterface_")],
            vec![mk_fn(
                "bad_slot",
                i32_t(),
                vec![("env", c_jni_env_t()), ("cls", jclass_t()), ("mid", jmethod_id_t())],
                Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": call}]})),
                false,
            )],
            json!({}),
        );
        assert_err(
            slot,
            lower_bundle_json_with_options(&b, &opts),
            "UnsupportedConstruct",
            if slot == "NewObject" { "variadic argument" } else { "unmodeled vtable slot" },
        );
    }

    // Direct variadic call fails closed unless allowlisted, and lifts when
    // allowlisted.
    let direct_decl = mk_fn("ext_var", i32_t(), vec![("n", i32_t())], None, true);
    let direct_call = json!({
        "kind": "call",
        "callee_symbol": "ext_var",
        "is_indirect": false,
        "is_variadic": true,
        "fixed_param_count": 1,
        "args": [int_lit(1, 32, true), int_lit(2, 16, true)],
        "ty": i32_t(),
        "value_category": "prvalue"
    });
    let caller = mk_fn(
        "call_ext_var",
        i32_t(),
        vec![],
        Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": direct_call}]})),
        false,
    );
    let direct_json = mk_bundle(false, vec![], vec![caller, direct_decl], json!({}));
    assert_err(
        "unlisted direct variadic rejected",
        lower_bundle_json(&direct_json, &Options::default()),
        "UnsupportedConstruct",
        "variadic function",
    );
    let allow_direct = LowerOptions {
        entry: Some("call_ext_var".into()),
        vtables: VtableLiftConfig::default().with_direct_variadic("ext_var", "host::ext_var"),
    };
    let prog = lower_bundle_json_with_options(&direct_json, &allow_direct)
        .expect("allowlisted direct variadic");
    assert!(prog.bodies.iter().any(|b| b.identity == "host::ext_var_1__i32"));
    // Verify the promoted IntCast (i16 -> i32) appears in the caller's
    // terminator.
    let has_promoted_cast = prog.bodies[0].blocks.iter().any(|blk| match &blk.term {
        Terminator::Call(sym, args, _, _) if sym == "host::ext_var_1__i32" => {
            matches!(
                args.get(1),
                Some(Expr::IntCast(Width::W16, Sign::Signed, Width::W32, Sign::Signed, false, _))
            )
        }
        _ => false,
    });
    assert!(has_promoted_cast, "expected C default integer promotion i16 -> i32");
}

#[test]
fn jni_env_four_origins_and_confinement_guards() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let void_ptr = ptr_t(void_t(), false);
    let vm_var = var_ref(0, c_java_vm_t(), true, Some(0));
    let obj_var = var_ref(1, jobject_t(), true, Some(1));
    let fetched_var = var_ref(10, void_ptr.clone(), false, None);
    let env_local = var_ref(11, c_jni_env_t(), false, None);

    // Origin 2: fused JavaVM::GetEnv(&fetched_env, ver) + (JNIEnv*)fetched_env.
    let get_env_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNIInvokeInterface_",
        record_name: "JNIInvokeInterface_",
        slot_name: "GetEnv",
        is_arrow: true,
        base: l2r(deref_expr(l2r(vm_var.clone()))),
        args: vec![
            l2r(vm_var.clone()),
            addr_of(fetched_var.clone()),
            int_lit(0x00010006, 32, true),
        ],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 3,
    });
    let use_env_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "GetArrayLength",
        is_arrow: true,
        base: l2r(deref_expr(l2r(env_local.clone()))),
        args: vec![l2r(env_local.clone()), l2r(obj_var.clone())],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 2,
    });
    let origin2_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 10, "name": "raw_env", "ty": void_ptr, "is_const": false},
            {"kind": "expr_stmt", "expr": get_env_call},
            {
                "kind": "decl_stmt",
                "var_id": 11,
                "name": "env",
                "ty": c_jni_env_t(),
                "is_const": false,
                "init": cast_expr("pointer_cast", l2r(fetched_var.clone()), c_jni_env_t())
            },
            {"kind": "return", "expr": use_env_call}
        ]
    });
    let origin2_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNIInvokeInterface_"),
            opaque_vtable_record("struct.JNINativeInterface_"),
        ],
        vec![mk_fn(
            "origin2_get_env",
            i32_t(),
            vec![("vm", c_java_vm_t()), ("arr", jobject_t())],
            Some(origin2_body),
            false,
        )],
        json!({}),
    );
    let prog = lower_bundle_json_with_options(&origin2_json, &opts)
        .expect("Origin 2 fused GetEnv succeeds");
    assert!(prog.bodies.iter().any(|b| b.identity == "jni::VmGetEnv"));
    assert!(prog.bodies.iter().any(|b| b.identity == "jni::GetArrayLength"));

    // Origin 2 negative: arbitrary void* -> JNIEnv* cast without GetEnv fails
    // closed.
    let forged_body = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "decl_stmt",
                "var_id": 11,
                "name": "env",
                "ty": c_jni_env_t(),
                "is_const": false,
                "init": cast_expr("pointer_cast", l2r(var_ref(0, ptr_t(void_t(), false), true, Some(0))), c_jni_env_t())
            },
            {"kind": "return", "expr": int_lit(0, 32, true)}
        ]
    });
    let forged_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![mk_fn(
            "forged_cast",
            i32_t(),
            vec![("p", ptr_t(void_t(), false))],
            Some(forged_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "arbitrary void* -> JNIEnv* cast fails closed",
        lower_bundle_json_with_options(&forged_json, &opts),
        "UnsupportedConstruct",
        "unverified pointer cast to JNIEnv*",
    );

    // Origin 2 negative: overwriting `raw_env` after GetEnv invalidates cast
    // provenance.
    let clobbered_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 10, "name": "raw_env", "ty": ptr_t(void_t(), false), "is_const": false},
            {"kind": "expr_stmt", "expr": get_env_call},
            {
                "kind": "expr_stmt",
                "expr": {
                    "kind": "binary_op",
                    "op": "assign",
                    "lhs": fetched_var.clone(),
                    "rhs": l2r(var_ref(1, ptr_t(void_t(), false), true, Some(1))),
                    "ty": ptr_t(void_t(), false),
                    "value_category": "prvalue"
                }
            },
            {
                "kind": "decl_stmt",
                "var_id": 11,
                "name": "env",
                "ty": c_jni_env_t(),
                "is_const": false,
                "init": cast_expr("pointer_cast", l2r(fetched_var), c_jni_env_t())
            },
            {"kind": "return", "expr": int_lit(0, 32, true)}
        ]
    });
    let clobbered_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNIInvokeInterface_"),
            opaque_vtable_record("struct.JNINativeInterface_"),
        ],
        vec![mk_fn(
            "clobbered_get_env",
            i32_t(),
            vec![("vm", c_java_vm_t()), ("other", ptr_t(void_t(), false))],
            Some(clobbered_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "clobbered out-param invalidates GetEnv provenance",
        lower_bundle_json_with_options(&clobbered_json, &opts),
        "UnsupportedConstruct",
        "unverified pointer cast to JNIEnv*",
    );

    // Origin 3: TLS getter `GetThreadLocalJniEnv()` grants tracked JNIEnv*.
    let tls_call = json!({
        "kind": "call",
        "callee_symbol": "GetThreadLocalJniEnv",
        "is_indirect": false,
        "args": [],
        "ty": c_jni_env_t(),
        "value_category": "prvalue"
    });
    let use_tls_env_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "GetArrayLength",
        is_arrow: true,
        base: l2r(deref_expr(l2r(env_local.clone()))),
        args: vec![l2r(env_local), l2r(var_ref(0, jobject_t(), true, Some(0)))],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 2,
    });
    let origin3_body = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "decl_stmt",
                "var_id": 11,
                "name": "env",
                "ty": c_jni_env_t(),
                "is_const": false,
                "init": tls_call
            },
            {"kind": "return", "expr": use_tls_env_call}
        ]
    });
    let origin3_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            mk_fn("origin3_tls", i32_t(), vec![("arr", jobject_t())], Some(origin3_body), false),
            mk_fn("GetThreadLocalJniEnv", c_jni_env_t(), vec![], None, false),
        ],
        json!({}),
    );
    let prog3 = lower_bundle_json_with_options(
        &origin3_json,
        &LowerOptions { entry: Some("origin3_tls".into()), vtables: VtableLiftConfig::jni() },
    )
    .expect("Origin 3 TLS getter succeeds");
    assert!(prog3.bodies.iter().any(|b| b.identity == "jni::GetThreadLocalEnv"));

    // Origin 4: non-escaping stack RAII wrapper holding `env_`.
    let scoped_rec = json!({
        "id": "struct.ScopedLocalRef",
        "is_union": false,
        "size_bytes": 16,
        "align_bytes": 8,
        "fields": [
            {"name": "env_", "offset_bits": 0, "bit_width": null, "ty": c_jni_env_t(), "is_const": false},
            {"name": "obj_", "offset_bits": 64, "bit_width": null, "ty": jobject_t(), "is_const": false}
        ]
    });
    let guard_var = var_ref(20, rec_t("struct.ScopedLocalRef"), false, None);
    let guard_env = json!({
        "kind": "member",
        "base": guard_var,
        "is_arrow": false,
        "field_name": "env_",
        "record_id": "struct.ScopedLocalRef",
        "field_idx": 0,
        "ty": c_jni_env_t(),
        "value_category": "lvalue"
    });
    let guard_obj = json!({
        "kind": "member",
        "base": var_ref(20, rec_t("struct.ScopedLocalRef"), false, None),
        "is_arrow": false,
        "field_name": "obj_",
        "record_id": "struct.ScopedLocalRef",
        "field_idx": 1,
        "ty": jobject_t(),
        "value_category": "lvalue"
    });
    let del_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "DeleteLocalRef",
        is_arrow: true,
        base: l2r(deref_expr(l2r(guard_env.clone()))),
        args: vec![l2r(guard_env), l2r(guard_obj)],
        ret_ty: void_t(),
        is_variadic: false,
        fixed_param_count: 2,
    });
    let origin4_body = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "decl_stmt",
                "var_id": 20,
                "name": "guard",
                "ty": rec_t("struct.ScopedLocalRef"),
                "is_const": false,
                "init": {
                    "kind": "init_list",
                    "is_const": false,
                    "inits": [
                        l2r(var_ref(0, c_jni_env_t(), true, Some(0))),
                        l2r(var_ref(1, jobject_t(), true, Some(1)))
                    ],
                    "ty": rec_t("struct.ScopedLocalRef"),
                    "value_category": "prvalue"
                }
            },
            {"kind": "expr_stmt", "expr": del_call.clone()},
            {"kind": "return"}
        ]
    });
    let origin4_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), scoped_rec.clone()],
        vec![mk_fn(
            "origin4_raii",
            void_t(),
            vec![("env", c_jni_env_t()), ("obj", jobject_t())],
            Some(origin4_body),
            false,
        )],
        json!({}),
    );
    let prog4 =
        lower_bundle_json_with_options(&origin4_json, &opts).expect("Origin 4 stack RAII succeeds");
    assert!(prog4.bodies.iter().any(|b| b.identity == "jni::DeleteLocalRef"));

    // Origin 4 negative: passing `&guard` to an unknown external callee marks
    // `guard` escaped so subsequent JNI calls on `guard.env_` fail closed.
    let leak_call = json!({
        "kind": "call",
        "callee_symbol": "leak_guard",
        "is_indirect": false,
        "args": [addr_of(var_ref(20, rec_t("struct.ScopedLocalRef"), false, None))],
        "ty": void_t(),
        "value_category": "prvalue"
    });
    let escaped_raii_body = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "decl_stmt",
                "var_id": 20,
                "name": "guard",
                "ty": rec_t("struct.ScopedLocalRef"),
                "is_const": false,
                "init": {
                    "kind": "init_list",
                    "is_const": false,
                    "inits": [
                        l2r(var_ref(0, c_jni_env_t(), true, Some(0))),
                        l2r(var_ref(1, jobject_t(), true, Some(1)))
                    ],
                    "ty": rec_t("struct.ScopedLocalRef"),
                    "value_category": "prvalue"
                }
            },
            {"kind": "expr_stmt", "expr": leak_call},
            {"kind": "expr_stmt", "expr": del_call},
            {"kind": "return"}
        ]
    });
    let escaped_raii_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), scoped_rec],
        vec![
            mk_fn(
                "escaped_raii",
                void_t(),
                vec![("env", c_jni_env_t()), ("obj", jobject_t())],
                Some(escaped_raii_body),
                false,
            ),
            mk_fn(
                "leak_guard",
                void_t(),
                vec![("g", ptr_t(rec_t("struct.ScopedLocalRef"), false))],
                None,
                false,
            ),
        ],
        json!({}),
    );
    assert_err(
        "escaped stack RAII wrapper loses JNIEnv* provenance",
        lower_bundle_json_with_options(&escaped_raii_json, &opts),
        "UnsupportedConstruct",
        "escaping JNIEnv* through escaped wrapper",
    );

    // Confinement negative controls: pointer arithmetic, vtable overwrite,
    // global load, non-local escape, and mismatched receiver/arg0.
    let env0 = var_ref(0, c_jni_env_t(), true, Some(0));
    let env1 = var_ref(1, c_jni_env_t(), true, Some(1));

    let ptr_arith_body = json!({
        "kind": "compound",
        "stmts": [{
            "kind": "return",
            "expr": {
                "kind": "binary_op",
                "op": "add",
                "lhs": l2r(env0.clone()),
                "rhs": int_lit(1, 64, true),
                "ty": c_jni_env_t(),
                "value_category": "prvalue"
            }
        }]
    });
    let ptr_arith_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![mk_fn(
            "env_arith",
            c_jni_env_t(),
            vec![("env", c_jni_env_t())],
            Some(ptr_arith_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "pointer arithmetic on JNIEnv* fails closed",
        lower_bundle_json_with_options(&ptr_arith_json, &opts),
        "UnsupportedConstruct",
        "pointer arithmetic on JNIEnv*/JavaVM*",
    );

    let overwrite_body = json!({
        "kind": "compound",
        "stmts": [{
            "kind": "expr_stmt",
            "expr": {
                "kind": "binary_op",
                "op": "assign",
                "lhs": deref_expr(l2r(env0.clone())),
                "rhs": l2r(deref_expr(l2r(env1.clone()))),
                "ty": ptr_t(rec_t("struct.JNINativeInterface_"), true),
                "value_category": "prvalue"
            }
        }]
    });
    let overwrite_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![mk_fn(
            "env_overwrite",
            void_t(),
            vec![("e0", c_jni_env_t()), ("e1", c_jni_env_t())],
            Some(overwrite_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "overwriting *env fails closed",
        lower_bundle_json_with_options(&overwrite_json, &opts),
        "UnsupportedConstruct",
        "overwriting JNI vtable pointer",
    );

    let global_env_body = json!({
        "kind": "compound",
        "stmts": [{
            "kind": "return",
            "expr": l2r(json!({
                "kind": "global_ref",
                "symbol": "g_bad_env",
                "ty": c_jni_env_t(),
                "value_category": "lvalue"
            }))
        }]
    });
    let global_env_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![mk_fn("global_env", c_jni_env_t(), vec![], Some(global_env_body), false)],
        json!({}),
    );
    assert_err(
        "loading JNIEnv* from global fails closed",
        lower_bundle_json_with_options(&global_env_json, &opts),
        "UnsupportedConstruct",
        "loading thread-confined JNIEnv*/JavaVM* from global",
    );

    let mismatch_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "GetVersion",
        is_arrow: true,
        base: l2r(deref_expr(l2r(env0))),
        args: vec![l2r(env1)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 1,
    });
    let mismatch_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![mk_fn(
            "mismatch_env",
            i32_t(),
            vec![("e0", c_jni_env_t()), ("e1", c_jni_env_t())],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": mismatch_call}]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "mismatched (*e0)->GetVersion(e1) fails closed",
        lower_bundle_json_with_options(&mismatch_json, &opts),
        "UnsupportedConstruct",
        "receiver does not match first argument",
    );
}

#[test]
fn lazy_get_and_register_natives_and_mutable_global_rejection() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let env0 = var_ref(0, c_jni_env_t(), true, Some(0));
    let cls1 = var_ref(1, jclass_t(), true, Some(1));
    let g_slot = json!({
        "kind": "global_ref",
        "symbol": "g_foo_bar_mid",
        "ty": jmethod_id_t(),
        "value_category": "lvalue"
    });
    let lazy_call = json!({
        "kind": "call",
        "callee_symbol": "LazyGetMethodID",
        "is_indirect": false,
        "args": [
            l2r(env0.clone()),
            l2r(cls1.clone()),
            string_lit("bar"),
            string_lit("(I)I"),
            addr_of(g_slot)
        ],
        "ty": jmethod_id_t(),
        "value_category": "prvalue"
    });
    let methods_ref = cast_expr(
        "array_to_pointer_decay",
        json!({
            "kind": "global_ref",
            "symbol": "kMethods",
            "ty": {"kind": "array", "elem": rec_t("struct.JNINativeMethod"), "len": 2},
            "value_category": "lvalue"
        }),
        ptr_t(rec_t("struct.JNINativeMethod"), true),
    );
    let reg_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "RegisterNatives",
        is_arrow: true,
        base: l2r(deref_expr(l2r(env0.clone()))),
        args: vec![l2r(env0.clone()), l2r(cls1.clone()), methods_ref, int_lit(2, 32, true)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 4,
    });
    let body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "expr_stmt", "expr": lazy_call},
            {"kind": "return", "expr": reg_call}
        ]
    });
    let jni_tables = json!({
        "jni_native_methods": [{
            "table_symbol": "kMethods",
            "is_const": true,
            "all_resolved": true,
            "entries": [
                {"java_name": "nativeAdd", "signature": "(II)I", "fn_symbol": "native_add", "resolved": true},
                {"java_name": "nativeSub", "signature": "(II)I", "fn_symbol": "native_sub", "resolved": true}
            ]
        }]
    });
    let lazy_decl = mk_fn(
        "LazyGetMethodID",
        jmethod_id_t(),
        vec![
            ("env", c_jni_env_t()),
            ("cls", jclass_t()),
            ("name", c_str_t()),
            ("sig", c_str_t()),
            ("slot", ptr_t(jmethod_id_t(), false)),
        ],
        None,
        false,
    );
    let bundle_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNINativeMethod"),
        ],
        vec![
            mk_fn(
                "init_jni",
                i32_t(),
                vec![("env", c_jni_env_t()), ("cls", jclass_t())],
                Some(body),
                false,
            ),
            lazy_decl.clone(),
        ],
        jni_tables,
    );
    let prog = lower_bundle_json_with_options(&bundle_json, &opts)
        .expect("LazyGet + RegisterNatives succeed");
    assert!(
        prog.bodies.iter().any(|b| {
            b.identity
                .strip_prefix("jni::LazyGetMethodID::g_foo_bar_mid::")
                .is_some_and(|h| h.len() == 16 && h.bytes().all(|c| c.is_ascii_hexdigit()))
        }),
        "expected hashed LazyGetMethodID stub, got {:?}",
        prog.bodies.iter().map(|b| &b.identity).collect::<Vec<_>>()
    );
    assert!(prog.bodies.iter().any(|b| b.identity == "jni::RegisterNatives::kMethods"));

    // Negative: LazyGet with dynamic string fails closed.
    let dyn_lazy = json!({
        "kind": "call",
        "callee_symbol": "LazyGetMethodID",
        "is_indirect": false,
        "args": [
            l2r(env0.clone()),
            l2r(cls1.clone()),
            l2r(var_ref(2, c_str_t(), true, Some(2))),
            string_lit("(I)I"),
            addr_of(json!({
                "kind": "global_ref",
                "symbol": "g_dyn_mid",
                "ty": jmethod_id_t(),
                "value_category": "lvalue"
            }))
        ],
        "ty": jmethod_id_t(),
        "value_category": "prvalue"
    });
    let dyn_lazy_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            mk_fn(
                "bad_lazy_dyn",
                jmethod_id_t(),
                vec![("env", c_jni_env_t()), ("cls", jclass_t()), ("name", c_str_t())],
                Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": dyn_lazy}]})),
                false,
            ),
            lazy_decl,
        ],
        json!({}),
    );
    assert_err(
        "dynamic LazyGet method name fails closed",
        lower_bundle_json_with_options(&dyn_lazy_json, &opts),
        "UnsupportedConstruct",
        "constant UTF-8 name and descriptor",
    );

    // Negative: RegisterNatives with unresolved entry or out-of-bounds count
    // fails closed.
    let bad_tables = json!({
        "jni_native_methods": [{
            "table_symbol": "kMethods",
            "is_const": true,
            "all_resolved": false,
            "entries": [
                {"java_name": "nativeAdd", "signature": "(II)I", "fn_symbol": "native_add", "resolved": true},
                {"java_name": "nativeSub", "signature": "(II)I", "fn_symbol": null, "resolved": false}
            ]
        }]
    });
    let bad_reg_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNINativeMethod"),
        ],
        vec![mk_fn(
            "init_jni_bad",
            i32_t(),
            vec![("env", c_jni_env_t()), ("cls", jclass_t())],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": reg_call}]})),
            false,
        )],
        bad_tables,
    );
    assert_err(
        "unresolved RegisterNatives entry fails closed",
        lower_bundle_json_with_options(&bad_reg_json, &opts),
        "UnsupportedConstruct",
        "unresolved entries",
    );

    // Negative: storing to a mutable global handle fails closed.
    let mut_global_body = json!({
        "kind": "compound",
        "stmts": [{
            "kind": "expr_stmt",
            "expr": {
                "kind": "binary_op",
                "op": "assign",
                "lhs": {
                    "kind": "global_ref",
                    "symbol": "g_cached_class",
                    "ty": jclass_t(),
                    "value_category": "lvalue"
                },
                "rhs": l2r(cls1),
                "ty": jclass_t(),
                "value_category": "prvalue"
            }
        }]
    });
    let mut_global_json = mk_bundle(
        false,
        vec![],
        vec![mk_fn(
            "store_global",
            void_t(),
            vec![("cls", jclass_t())],
            Some(mut_global_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "mutable global handle write fails closed",
        lower_bundle_json_with_options(&mut_global_json, &opts),
        "UnsupportedConstruct",
        "address of, or store to, global",
    );
}

#[test]
fn ptr_int_casts_parse_metadata_and_fail_closed() {
    let p_var = var_ref(0, jobject_t(), true, Some(0));
    let h_var = var_ref(0, i64_t(), true, Some(0));

    let p2i_body = json!({
        "kind": "compound",
        "stmts": [{"kind": "return", "expr": cast_expr("pointer_to_int", l2r(p_var), i64_t())}]
    });
    let i2p_body = json!({
        "kind": "compound",
        "stmts": [{"kind": "return", "expr": cast_expr("int_to_pointer", l2r(h_var), jobject_t())}]
    });

    let p2i_json = mk_bundle(
        false,
        vec![],
        vec![mk_fn("ptr_to_jlong", i64_t(), vec![("obj", jobject_t())], Some(p2i_body), false)],
        json!({}),
    );
    let i2p_json = mk_bundle(
        false,
        vec![],
        vec![mk_fn("jlong_to_ptr", jobject_t(), vec![("h", i64_t())], Some(i2p_body), false)],
        json!({}),
    );

    // Raw parser preserves structured CastKind::PointerToInt / IntToPointer
    // metadata.
    let parsed_p2i = parse_bundle(&p2i_json).expect("parse pointer_to_int");
    if let Some(anneal_lower_cpp::raw::RawStmt::Compound(stmts)) = &parsed_p2i.functions[0].body {
        if let anneal_lower_cpp::raw::RawStmt::Return(Some(e)) = &stmts[0] {
            assert!(matches!(e.kind, RawExprKind::Cast { kind: CastKind::PointerToInt, .. }));
        } else {
            panic!("expected return stmt");
        }
    }
    let parsed_i2p = parse_bundle(&i2p_json).expect("parse int_to_pointer");
    if let Some(anneal_lower_cpp::raw::RawStmt::Compound(stmts)) = &parsed_i2p.functions[0].body {
        if let anneal_lower_cpp::raw::RawStmt::Return(Some(e)) = &stmts[0] {
            assert!(matches!(e.kind, RawExprKind::Cast { kind: CastKind::IntToPointer, .. }));
        } else {
            panic!("expected return stmt");
        }
    }

    // Lean lowering MUST fail closed both under default options and --lift-jni!
    for opts in
        [LowerOptions::default(), LowerOptions { entry: None, vtables: VtableLiftConfig::jni() }]
    {
        assert_err(
            "pointer_to_int fails closed",
            lower_bundle_json_with_options(&p2i_json, &opts),
            "UnsupportedConstruct",
            "pointer-to-integer cast",
        );
        assert_err(
            "int_to_pointer fails closed",
            lower_bundle_json_with_options(&i2p_json, &opts),
            "UnsupportedConstruct",
            "integer-to-pointer cast",
        );
    }

    // Incomplete record dereference / PtrCast target fails closed.
    let ptr_cast_incomplete = mk_bundle(
        false,
        vec![],
        vec![mk_fn(
            "cast_to_jobj",
            jobject_t(),
            vec![("p", ptr_t(void_t(), false))],
            Some(json!({
                "kind": "compound",
                "stmts": [{"kind": "return", "expr": cast_expr("pointer_cast", l2r(var_ref(0, ptr_t(void_t(), false), true, Some(0))), jobject_t())}]
            })),
            false,
        )],
        json!({}),
    );
    assert_err(
        "PtrCast to incomplete record fails closed",
        lower_bundle_json(&ptr_cast_incomplete, &Options::default()),
        "UnsupportedConstruct",
        "incomplete record `struct._jobject` requires a complete layout",
    );

    // Standalone string literal outside allowlisted host call fails closed.
    let bare_str = mk_bundle(
        false,
        vec![],
        vec![mk_fn(
            "ret_str",
            c_str_t(),
            vec![],
            Some(
                json!({"kind": "compound", "stmts": [{"kind": "return", "expr": string_lit("hi")}]}),
            ),
            false,
        )],
        json!({}),
    );
    assert_err(
        "bare string literal fails closed",
        lower_bundle_json(&bare_str, &Options::default()),
        "UnsupportedConstruct",
        "string literal",
    );
}

#[test]
fn cli_vtable_flags_and_reference_returning_vtable_slot() {
    let mut cfg = VtableLiftConfig::default();
    cfg.add_cli_slot("struct.OpsTable:read", false).expect("default stub name");
    assert_eq!(cfg.lookup_slot("struct.OpsTable", "read").unwrap().stub_name, "OpsTable::read");
    cfg.add_cli_slot("struct.OpsTable:log=custom::log", true).expect("custom stub name");
    let log_rule = cfg.lookup_slot("struct.OpsTable", "log").unwrap();
    assert_eq!(log_rule.stub_name, "custom::log");
    assert!(log_rule.is_variadic);
    assert!(cfg.add_cli_slot("missing_colon", false).is_err());
    assert!(cfg.add_cli_slot("struct.Ops:slot=", false).is_err());
    assert!(cfg.add_cli_slot(":slot", false).is_err());

    // Reference-returning vtable slot in C++ (`lower.rs` `place()` path).
    let ops_ptr = ptr_t(rec_t("struct.OpsTable"), false);
    let mut ref_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.OpsTable",
        record_name: "OpsTable",
        slot_name: "get_ref",
        is_arrow: true,
        base: l2r(var_ref(0, ops_ptr.clone(), true, Some(0))),
        args: vec![l2r(var_ref(0, ops_ptr.clone(), true, Some(0)))],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 1,
    });
    ref_call["returns_ref"] = json!(true);
    ref_call["value_category"] = json!("lvalue");
    let cxx_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.OpsTable")],
        vec![mk_fn(
            "read_ref_slot",
            i32_t(),
            vec![("ops", ops_ptr)],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": l2r(ref_call)}]})),
            false,
        )],
        json!({}),
    );
    let prog = lower_bundle_json_with_options(
        &cxx_json,
        &LowerOptions {
            entry: Some("read_ref_slot".into()),
            vtables: VtableLiftConfig::default().with_slot(
                "struct.OpsTable",
                "get_ref",
                "OpsTable::get_ref",
            ),
        },
    )
    .expect("reference-returning vtable slot lifts cleanly");
    assert!(prog.bodies.iter().any(|b| b.identity == "OpsTable::get_ref"));
    assert!(prog.bodies[0].blocks.iter().any(|b| {
        b.stmts
            .iter()
            .any(|s| matches!(s, Stmt::Assign(_, Ty::Int(Width::W32, Sign::Signed, false), _)))
    }));

    // Smoke-test the CLI binary with `--lift-vtable`.
    let tmp = std::env::temp_dir().join(format!("anneal_vtable_cli_{}.json", std::process::id()));
    std::fs::write(&tmp, &cxx_json).expect("write temp bundle");
    let out = Command::new(env!("CARGO_BIN_EXE_anneal-lower-cpp"))
        .args(["--lift-vtable", "struct.OpsTable:get_ref", "--entry", "read_ref_slot"])
        .arg(&tmp)
        .output()
        .expect("run anneal-lower-cpp");
    let _ = std::fs::remove_file(&tmp);
    assert!(out.status.success(), "CLI failed: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("OpsTable::get_ref"));

    // Qualified C++ record IDs containing `::` parse cleanly via rsplit_once,
    // while malformed specs without a slot fail closed.
    cfg.add_cli_slot("struct.ns::OpsTable:read", false).expect("C++ qualified record id");
    let qrule = cfg.lookup_slot("struct.ns::OpsTable", "read").unwrap();
    assert_eq!(qrule.stub_name, "ns::OpsTable::read");
    assert!(cfg.add_cli_slot("struct.ns::OpsTable", false).is_err());
    assert!(cfg.add_cli_slot("struct.ns::OpsTable::", false).is_err());
}

#[test]
fn flow_sensitive_jni_provenance_branches_loops_and_gotos() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let void_ptr = ptr_t(void_t(), false);
    let vm0 = var_ref(0, c_java_vm_t(), true, Some(0));
    let flag1 = var_ref(1, i32_t(), true, Some(1));
    let raw_v = var_ref(10, void_ptr.clone(), false, None);
    let env_v = var_ref(11, c_jni_env_t(), false, None);

    let get_env_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNIInvokeInterface_",
        record_name: "JNIInvokeInterface_",
        slot_name: "GetEnv",
        is_arrow: true,
        base: l2r(deref_expr(l2r(vm0.clone()))),
        args: vec![l2r(vm0.clone()), addr_of(raw_v.clone()), int_lit(0x0001_0006, 32, true)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 3,
    });
    let cast_raw = cast_expr("pointer_cast", l2r(raw_v.clone()), c_jni_env_t());
    let get_ver = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "GetVersion",
        is_arrow: true,
        base: l2r(deref_expr(l2r(env_v.clone()))),
        args: vec![l2r(env_v.clone())],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 1,
    });

    // Negative: GetEnv in `then` branch must NOT leak provenance into `else`.
    let leak_else_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 10, "name": "raw", "ty": void_ptr, "is_const": false, "init": null},
            {"kind": "decl_stmt", "var_id": 11, "name": "env", "ty": c_jni_env_t(), "is_const": false, "init": null},
            {
                "kind": "if",
                "cond": l2r(flag1.clone()),
                "then_branch": {"kind": "expr_stmt", "expr": get_env_call.clone()},
                "else_branch": {
                    "kind": "compound",
                    "stmts": [
                        {"kind": "expr_stmt", "expr": assign_expr(env_v.clone(), cast_raw.clone(), c_jni_env_t())},
                        {"kind": "return", "expr": get_ver.clone()}
                    ]
                }
            },
            {"kind": "return", "expr": int_lit(0, 32, true)}
        ]
    });
    let leak_else_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNIInvokeInterface_"),
        ],
        vec![mk_fn(
            "leak_else",
            i32_t(),
            vec![("vm", c_java_vm_t()), ("flag", i32_t())],
            Some(leak_else_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "GetEnv in then-branch does not leak to else-branch",
        lower_bundle_json_with_options(&leak_else_json, &opts),
        "UnsupportedConstruct",
        "unverified pointer cast to JNIEnv*",
    );

    // Negative: GetEnv in one-armed `if` must NOT leak past join.
    let leak_join_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 10, "name": "raw", "ty": void_ptr, "is_const": false, "init": null},
            {
                "kind": "if",
                "cond": l2r(flag1.clone()),
                "then_branch": {"kind": "expr_stmt", "expr": get_env_call},
                "else_branch": null
            },
            {"kind": "decl_stmt", "var_id": 11, "name": "env", "ty": c_jni_env_t(), "is_const": false, "init": cast_raw},
            {"kind": "return", "expr": get_ver.clone()}
        ]
    });
    let leak_join_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNIInvokeInterface_"),
        ],
        vec![mk_fn(
            "leak_join",
            i32_t(),
            vec![("vm", c_java_vm_t()), ("flag", i32_t())],
            Some(leak_join_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "GetEnv in one-armed if does not leak past join",
        lower_bundle_json_with_options(&leak_join_json, &opts),
        "UnsupportedConstruct",
        "unverified pointer cast to JNIEnv*",
    );

    // Negative: loop back-edge clobber invalidates outer tracked local.
    let ext_bad_env = mk_fn("ext_bad_env", c_jni_env_t(), vec![], None, false);
    let call_bad = json!({
        "kind": "call",
        "callee_symbol": "ext_bad_env",
        "is_indirect": false,
        "args": [],
        "ty": c_jni_env_t(),
        "value_category": "prvalue"
    });
    let env0 = var_ref(0, c_jni_env_t(), true, Some(0));
    let loop_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 11, "name": "env", "ty": c_jni_env_t(), "is_const": false, "init": l2r(env0)},
            {
                "kind": "while",
                "cond": l2r(flag1),
                "body": {
                    "kind": "compound",
                    "stmts": [
                        {"kind": "expr_stmt", "expr": get_ver},
                        {"kind": "expr_stmt", "expr": assign_expr(env_v, call_bad, c_jni_env_t())}
                    ]
                }
            },
            {"kind": "return", "expr": int_lit(0, 32, true)}
        ]
    });
    let loop_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            mk_fn(
                "loop_clobber",
                i32_t(),
                vec![("e0", c_jni_env_t()), ("flag", i32_t())],
                Some(loop_body),
                false,
            ),
            ext_bad_env,
        ],
        json!({}),
    );
    assert_err(
        "loop back-edge clobber invalidates outer JNIEnv*",
        lower_bundle_json_with_options(&loop_json, &opts),
        "UnsupportedConstruct",
        "untracked JNIEnv*",
    );
}

#[test]
fn interprocedural_confinement_and_android_ndk_and_qualified_names() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let env0 = var_ref(0, c_jni_env_t(), true, Some(0));
    let void_ptr = ptr_t(void_t(), false);

    // Interprocedural laundering: passing untracked external JNIEnv* to a
    // helper must fail closed at the call site.
    let helper_ver = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "GetVersion",
        is_arrow: true,
        base: l2r(deref_expr(l2r(env0.clone()))),
        args: vec![l2r(env0.clone())],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 1,
    });
    let call_ext = json!({
        "kind": "call",
        "callee_symbol": "ext_env",
        "is_indirect": false,
        "args": [],
        "ty": c_jni_env_t(),
        "value_category": "prvalue"
    });
    let call_helper = json!({
        "kind": "call",
        "callee_symbol": "helper",
        "is_indirect": false,
        "args": [call_ext],
        "ty": i32_t(),
        "value_category": "prvalue"
    });
    let launder_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            mk_fn(
                "entry",
                i32_t(),
                vec![],
                Some(
                    json!({"kind": "compound", "stmts": [{"kind": "return", "expr": call_helper}]}),
                ),
                false,
            ),
            mk_fn(
                "helper",
                i32_t(),
                vec![("e", c_jni_env_t())],
                Some(
                    json!({"kind": "compound", "stmts": [{"kind": "return", "expr": helper_ver}]}),
                ),
                false,
            ),
            mk_fn("ext_env", c_jni_env_t(), vec![], None, false),
        ],
        json!({}),
    );
    assert_err(
        "passing untracked JNIEnv* to helper fails closed",
        lower_bundle_json_with_options(
            &launder_json,
            &LowerOptions { entry: Some("entry".into()), vtables: VtableLiftConfig::jni() },
        ),
        "UnsupportedConstruct",
        "untracked JNIEnv*",
    );

    // Confinement: `++env` and `(void**)env` fail closed.
    let inc_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "expr_stmt", "expr": {"kind": "unary_op", "op": "pre_inc", "sub": env0.clone(), "ty": c_jni_env_t(), "value_category": "prvalue"}},
            {"kind": "return", "expr": int_lit(0, 32, true)}
        ]
    });
    let inc_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![mk_fn("inc_env", i32_t(), vec![("env", c_jni_env_t())], Some(inc_body), false)],
        json!({}),
    );
    assert_err(
        "pre-increment on JNIEnv* fails closed",
        lower_bundle_json_with_options(&inc_json, &opts),
        "UnsupportedConstruct",
        "pointer arithmetic",
    );

    let cast_away_body = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "decl_stmt",
                "var_id": 20,
                "name": "p",
                "ty": ptr_t(void_ptr.clone(), false),
                "is_const": false,
                "init": cast_expr("pointer_cast", l2r(env0.clone()), ptr_t(void_ptr.clone(), false))
            },
            {"kind": "return", "expr": int_lit(0, 32, true)}
        ]
    });
    let cast_away_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![mk_fn(
            "cast_away",
            i32_t(),
            vec![("env", c_jni_env_t())],
            Some(cast_away_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "casting away from JNIEnv* fails closed",
        lower_bundle_json_with_options(&cast_away_json, &opts),
        "UnsupportedConstruct",
        "casting away from JNIEnv*",
    );

    // Confinement: clobber(&raw) after GetEnv invalidates cast provenance.
    let vm0 = var_ref(0, c_java_vm_t(), true, Some(0));
    let raw_v = var_ref(30, void_ptr.clone(), false, None);
    let get_env_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNIInvokeInterface_",
        record_name: "JNIInvokeInterface_",
        slot_name: "GetEnv",
        is_arrow: true,
        base: l2r(deref_expr(l2r(vm0.clone()))),
        args: vec![l2r(vm0.clone()), addr_of(raw_v.clone()), int_lit(0x0001_0006, 32, true)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 3,
    });
    let clobber_call = json!({
        "kind": "call",
        "callee_symbol": "clobber",
        "is_indirect": false,
        "args": [addr_of(raw_v.clone())],
        "ty": void_t(),
        "value_category": "prvalue"
    });
    let clobber_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 30, "name": "raw", "ty": void_ptr.clone(), "is_const": false, "init": null},
            {"kind": "expr_stmt", "expr": get_env_call},
            {"kind": "expr_stmt", "expr": clobber_call},
            {"kind": "decl_stmt", "var_id": 31, "name": "e", "ty": c_jni_env_t(), "is_const": false, "init": cast_expr("pointer_cast", l2r(raw_v), c_jni_env_t())},
            {"kind": "return", "expr": int_lit(0, 32, true)}
        ]
    });
    let clobber_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNIInvokeInterface_"),
        ],
        vec![
            mk_fn("use_clobber", i32_t(), vec![("vm", c_java_vm_t())], Some(clobber_body), false),
            mk_fn("clobber", void_t(), vec![("p", ptr_t(void_ptr, false))], None, false),
        ],
        json!({}),
    );
    assert_err(
        "clobber(&raw) aliases raw and fails closed at GetEnv",
        lower_bundle_json_with_options(
            &clobber_json,
            &LowerOptions { entry: Some("use_clobber".into()), vtables: VtableLiftConfig::jni() },
        ),
        "UnsupportedConstruct",
        "out-parameter must be the address of an unaliased stack local",
    );

    // Android NDK struct names without trailing underscores lift cleanly.
    let ndk_env_t = ptr_t(ptr_t(rec_t("struct.JNINativeInterface"), true), false);
    let ndk_env0 = var_ref(0, ndk_env_t.clone(), true, Some(0));
    let ndk_ver = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface",
        record_name: "JNINativeInterface",
        slot_name: "GetVersion",
        is_arrow: true,
        base: l2r(deref_expr(l2r(ndk_env0.clone()))),
        args: vec![l2r(ndk_env0)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 1,
    });
    let ndk_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface")],
        vec![mk_fn(
            "ndk_ver",
            i32_t(),
            vec![("env", ndk_env_t)],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": ndk_ver}]})),
            false,
        )],
        json!({}),
    );
    let ndk_prog = lower_bundle_json_with_options(&ndk_json, &opts)
        .expect("Android NDK JNINativeInterface lifts cleanly");
    assert!(ndk_prog.bodies.iter().any(|b| b.identity == "jni::GetVersion"));

    // Qualified C++ `base::android::FieldID::LazyGet` classifies as FieldId,
    // not MethodId, and bare `LazyGet` does not lift.
    let cls1 = var_ref(1, jclass_t(), true, Some(1));
    let g_field = json!({
        "kind": "global_ref",
        "symbol": "g_fid",
        "ty": jfield_id_t(),
        "value_category": "lvalue"
    });
    let mut field_lazy_decl = mk_fn(
        "_ZN4base7android7FieldID7LazyGetEP7_JNIEnvP7_jclassPKcS6_PP9_jfieldID",
        jfield_id_t(),
        vec![
            ("env", c_jni_env_t()),
            ("cls", jclass_t()),
            ("name", c_str_t()),
            ("sig", c_str_t()),
            ("slot", ptr_t(jfield_id_t(), false)),
        ],
        None,
        false,
    );
    field_lazy_decl["unmangled_name"] = json!("LazyGet");
    field_lazy_decl["qualified_name"] = json!("base::android::FieldID::LazyGet");
    field_lazy_decl["template_args"] = json!("<base::android::FieldID::TYPE_INSTANCE>");
    let field_lazy_call = json!({
        "kind": "call",
        "callee_symbol": "_ZN4base7android7FieldID7LazyGetEP7_JNIEnvP7_jclassPKcS6_PP9_jfieldID",
        "is_indirect": false,
        "args": [
            l2r(env0.clone()),
            l2r(cls1),
            string_lit("count"),
            string_lit("I"),
            addr_of(g_field)
        ],
        "ty": jfield_id_t(),
        "value_category": "prvalue"
    });
    let field_lazy_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            mk_fn(
                "get_fid",
                jfield_id_t(),
                vec![("env", c_jni_env_t()), ("cls", jclass_t())],
                Some(
                    json!({"kind": "compound", "stmts": [{"kind": "return", "expr": field_lazy_call}]}),
                ),
                false,
            ),
            field_lazy_decl,
        ],
        json!({}),
    );
    let fl_prog = lower_bundle_json_with_options(
        &field_lazy_json,
        &LowerOptions { entry: Some("get_fid".into()), vtables: VtableLiftConfig::jni() },
    )
    .expect("qualified FieldID::LazyGet lifts cleanly");
    assert!(
        fl_prog.bodies.iter().any(|b| {
            b.identity
                .strip_prefix("jni::LazyGetFieldID::g_fid::")
                .is_some_and(|h| h.len() == 16 && h.bytes().all(|c| c.is_ascii_hexdigit()))
        }),
        "expected hashed LazyGetFieldID stub, got {:?}",
        fl_prog.bodies.iter().map(|b| &b.identity).collect::<Vec<_>>()
    );
    assert!(!fl_prog.bodies.iter().any(|b| b.identity.starts_with("jni::LazyGetMethodID")));
}

#[test]
fn ssenf_vtable_slot_read_and_discarded_incomplete_deref_and_ref_params() {
    let ops_ptr = ptr_t(rec_t("struct.OpsTable"), false);
    let ops0 = var_ref(0, ops_ptr.clone(), true, Some(0));
    let p1 = var_ref(1, ptr_t(i32_t(), false), true, Some(1));

    // SSENF: `ops->read(ops, (*p = 1))` has an unsequenced memory read of the
    // vtable slot against the memory write `*p = 1` in the argument.
    let bad_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.OpsTable",
        record_name: "OpsTable",
        slot_name: "read",
        is_arrow: true,
        base: l2r(ops0.clone()),
        args: vec![
            l2r(ops0.clone()),
            assign_expr(deref_expr(l2r(p1)), int_lit(1, 32, true), i32_t()),
        ],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 2,
    });
    let ssenf_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.OpsTable")],
        vec![mk_fn(
            "bad_ssenf",
            i32_t(),
            vec![("ops", ops_ptr.clone()), ("p", ptr_t(i32_t(), false))],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": bad_call}]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "vtable slot read unsequenced with arg memory write fails SSENF",
        lower_bundle_json_with_options(
            &ssenf_json,
            &LowerOptions {
                entry: Some("bad_ssenf".into()),
                vtables: VtableLiftConfig::default().with_slot(
                    "struct.OpsTable",
                    "read",
                    "OpsTable::read",
                ),
            },
        ),
        "UnsequencedSideEffects",
        "call arguments",
    );

    // Discarded dereference `(void)*obj;` on an incomplete record pointer
    // fails closed.
    let obj0 = var_ref(0, jobject_t(), true, Some(0));
    let disc_deref = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "expr_stmt",
                "expr": cast_expr(
                    "to_void",
                    json!({"kind": "unary_op", "op": "deref", "sub": l2r(obj0), "ty": incomplete_rec_t("struct._jobject"), "value_category": "lvalue"}),
                    void_t()
                )
            },
            {"kind": "return", "expr": int_lit(0, 32, true)}
        ]
    });
    let disc_json = mk_bundle(
        false,
        vec![],
        vec![mk_fn("disc_inc", i32_t(), vec![("obj", jobject_t())], Some(disc_deref), false)],
        json!({}),
    );
    assert_err(
        "discarded dereference of incomplete record pointer fails closed",
        lower_bundle_json(&disc_json, &Options::default()),
        "UnsupportedConstruct",
        "incomplete record",
    );

    // Indirect C++ vtable call with `param_is_ref` binds reference parameter
    // via `AddrOf`.
    let x1 = var_ref(1, i32_t(), true, Some(1));
    let mut ref_arg_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.OpsTable",
        record_name: "OpsTable",
        slot_name: "inc_ref",
        is_arrow: true,
        base: l2r(ops0.clone()),
        args: vec![l2r(ops0), x1],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 2,
    });
    ref_arg_call["param_is_ref"] = json!([false, true]);
    let ref_arg_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.OpsTable")],
        vec![mk_fn(
            "use_ref_param",
            i32_t(),
            vec![("ops", ops_ptr), ("x", i32_t())],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": ref_arg_call}]})),
            false,
        )],
        json!({}),
    );
    let prog = lower_bundle_json_with_options(
        &ref_arg_json,
        &LowerOptions {
            entry: Some("use_ref_param".into()),
            vtables: VtableLiftConfig::default().with_slot(
                "struct.OpsTable",
                "inc_ref",
                "OpsTable::inc_ref",
            ),
        },
    )
    .expect("reference-taking vtable slot lifts cleanly");
    let stub = prog.bodies.iter().find(|b| b.identity == "OpsTable::inc_ref").unwrap();
    assert_eq!(stub.sig.params.len(), 3);
    assert_eq!(stub.sig.params[0].pointee(), Some(&Ty::Record("struct.OpsTable".into())));
    assert!(stub.sig.params[2].pointee() == Some(&Ty::I32));
    assert_eq!(stub.sig.param_non_null, vec![false, false, true]);
    // Verify the caller emits an explicit non-null guard leading to
    // `Terminator::Unreachable` on null vtable base pointers.
    assert!(prog.bodies[0].blocks.iter().any(|b| matches!(b.term, Terminator::Branch(..))));
    assert!(prog.bodies[0].blocks.iter().any(|b| matches!(b.term, Terminator::Unreachable)));
}

#[test]
fn bitcast_projected_deref_prealias_and_defined_stub_regressions() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let void_ptr = ptr_t(void_t(), false);
    let env0 = var_ref(0, c_jni_env_t(), true, Some(0));

    // `__builtin_bit_cast(void**, env)` fails closed.
    let bc_expr = json!({
        "kind": "builtin_bit_cast",
        "from_ty": c_jni_env_t(),
        "sub": env0.clone(),
        "ty": ptr_t(void_ptr.clone(), false),
        "value_category": "prvalue"
    });
    let bc_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![mk_fn(
            "bad_bitcast",
            ptr_t(void_ptr.clone(), false),
            vec![("env", c_jni_env_t())],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": bc_expr}]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "bit_cast away from JNIEnv* fails closed",
        lower_bundle_json_with_options(&bc_json, &opts),
        "UnsupportedConstruct",
        "bit_cast involving JNIEnv*",
    );

    // Pre-aliasing `void **alias = &raw;` before `GetEnv` prevents `raw` from
    // gaining cast provenance.
    let vm0 = var_ref(0, c_java_vm_t(), true, Some(0));
    let raw_v = var_ref(40, void_ptr.clone(), false, None);
    let get_env_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNIInvokeInterface_",
        record_name: "JNIInvokeInterface_",
        slot_name: "GetEnv",
        is_arrow: true,
        base: l2r(deref_expr(l2r(vm0.clone()))),
        args: vec![l2r(vm0), addr_of(raw_v.clone()), int_lit(0x0001_0006, 32, true)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 3,
    });
    let prealias_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 40, "name": "raw", "ty": void_ptr.clone(), "is_const": false, "init": null},
            {"kind": "decl_stmt", "var_id": 41, "name": "alias", "ty": ptr_t(void_ptr, false), "is_const": false, "init": addr_of(raw_v.clone())},
            {"kind": "expr_stmt", "expr": get_env_call},
            {"kind": "decl_stmt", "var_id": 42, "name": "e", "ty": c_jni_env_t(), "is_const": false, "init": cast_expr("pointer_cast", l2r(raw_v), c_jni_env_t())},
            {"kind": "return", "expr": int_lit(0, 32, true)}
        ]
    });
    let prealias_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNIInvokeInterface_"),
        ],
        vec![mk_fn("prealias", i32_t(), vec![("vm", c_java_vm_t())], Some(prealias_body), false)],
        json!({}),
    );
    assert_err(
        "pre-aliased raw out-var fails closed at GetEnv",
        lower_bundle_json_with_options(&prealias_json, &opts),
        "UnsupportedConstruct",
        "out-parameter must be the address of an unaliased stack local",
    );

    // Mismatched out-parameter type `GetJavaVM(env, (JavaVM**)&env)` fails
    // closed.
    let bad_get_vm = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "GetJavaVM",
        is_arrow: true,
        base: l2r(deref_expr(l2r(env0.clone()))),
        args: vec![
            l2r(env0.clone()),
            cast_expr("pointer_cast", addr_of(env0.clone()), ptr_t(c_java_vm_t(), false)),
        ],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 2,
    });
    let bad_get_vm_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNIInvokeInterface_"),
        ],
        vec![mk_fn(
            "bad_get_vm",
            i32_t(),
            vec![("env", c_jni_env_t())],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": bad_get_vm}]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "mismatched GetJavaVM out-param type fails closed",
        lower_bundle_json_with_options(&bad_get_vm_json, &opts),
        "UnsupportedConstruct",
        "pointer cast aliasing JNIEnv*/JavaVM*",
    );

    // Dereferencing through a JNIEnv* field of a local struct to overwrite the
    // vtable pointer (`*(env) = fake`) fails closed.
    let vtable_ptr_ty = ptr_t(rec_t("struct.JNINativeInterface_"), true);
    let fake_vtable_param = var_ref(1, vtable_ptr_ty.clone(), true, Some(1));
    let deref_env_write =
        assign_expr(deref_expr(l2r(env0.clone())), l2r(fake_vtable_param), vtable_ptr_ty.clone());
    let deref_env_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![mk_fn(
            "overwrite_vtable_via_deref",
            i32_t(),
            vec![("env", c_jni_env_t()), ("fake", vtable_ptr_ty)],
            Some(json!({"kind": "compound", "stmts": [
                {"kind": "expr_stmt", "expr": deref_env_write},
                {"kind": "return", "expr": int_lit(0, 32, true)}
            ]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "deref store through JNIEnv* fails closed",
        lower_bundle_json_with_options(&deref_env_json, &opts),
        "UnsupportedConstruct",
        "overwriting JNI vtable pointer is forbidden",
    );

    // Defined `GetThreadLocalJniEnv` must NOT be silently hijacked into a
    // trusted stub.
    let call_def_tls = json!({
        "kind": "call",
        "callee_symbol": "GetThreadLocalJniEnv",
        "is_indirect": false,
        "args": [],
        "ty": c_jni_env_t(),
        "value_category": "prvalue"
    });
    let def_tls_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            mk_fn(
                "call_def_tls",
                i32_t(),
                vec![],
                Some(json!({"kind": "compound", "stmts": [
                    {"kind": "expr_stmt", "expr": call_def_tls},
                    {"kind": "return", "expr": int_lit(0, 32, true)}
                ]})),
                false,
            ),
            mk_fn(
                "GetThreadLocalJniEnv",
                c_jni_env_t(),
                vec![],
                Some(
                    json!({"kind": "compound", "stmts": [{"kind": "return", "expr": cast_expr("null_to_pointer", int_lit(0, 32, true), c_jni_env_t())}]}),
                ),
                false,
            ),
        ],
        json!({}),
    );
    assert_err(
        "defined GetThreadLocalJniEnv is not hijacked",
        lower_bundle_json_with_options(
            &def_tls_json,
            &LowerOptions { entry: Some("call_def_tls".into()), vtables: VtableLiftConfig::jni() },
        ),
        "UnsupportedConstruct",
        "must be an external declaration",
    );

    // Narrowing cast `(jint)(int8_t)130` in `RegisterNatives` count fails
    // closed instead of silently wrapping.
    let cls1 = var_ref(1, jclass_t(), true, Some(1));
    let methods_ref = cast_expr(
        "array_to_pointer_decay",
        json!({
            "kind": "global_ref",
            "symbol": "kMethods",
            "ty": {"kind": "array", "elem": rec_t("struct.JNINativeMethod"), "len": 1},
            "value_category": "lvalue"
        }),
        ptr_t(rec_t("struct.JNINativeMethod"), true),
    );
    let narrow_count = cast_expr(
        "integral_cast",
        cast_expr("integral_cast", int_lit(130, 32, true), i8_t()),
        i32_t(),
    );
    let narrow_reg = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "RegisterNatives",
        is_arrow: true,
        base: l2r(deref_expr(l2r(env0.clone()))),
        args: vec![l2r(env0), l2r(cls1), methods_ref, narrow_count],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 4,
    });
    let narrow_reg_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNINativeMethod"),
        ],
        vec![mk_fn(
            "narrow_reg",
            i32_t(),
            vec![("env", c_jni_env_t()), ("cls", jclass_t())],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": narrow_reg}]})),
            false,
        )],
        json!({
            "jni_native_methods": [{
                "table_symbol": "kMethods",
                "is_const": true,
                "all_resolved": true,
                "entries": [
                    {"java_name": "f", "signature": "()V", "fn_symbol": "f", "resolved": true}
                ]
            }]
        }),
    );
    assert_err(
        "narrowing integral cast in RegisterNatives count fails closed",
        lower_bundle_json_with_options(&narrow_reg_json, &opts),
        "UnsupportedConstruct",
        "constant method count",
    );
}

#[test]
fn goto_alias_raii_this_escape_incdec_lazy_conflict_and_const_cstr_regressions() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let void_ptr = ptr_t(void_t(), false);
    let vm0 = var_ref(0, c_java_vm_t(), true, Some(0));
    let raw_v = var_ref(50, void_ptr.clone(), false, None);
    let get_env_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNIInvokeInterface_",
        record_name: "JNIInvokeInterface_",
        slot_name: "GetEnv",
        is_arrow: true,
        base: l2r(deref_expr(l2r(vm0.clone()))),
        args: vec![l2r(vm0), addr_of(raw_v.clone()), int_lit(0x0001_0006, 32, true)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 3,
    });

    // Taking `&raw` after a label reached via backward `goto` must still keep
    // `raw` aliased at `GetEnv` before the label.
    let goto_alias_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 50, "name": "raw", "ty": void_ptr.clone(), "is_const": false, "init": null},
            {
                "kind": "label",
                "label": "again",
                "sub": {"kind": "expr_stmt", "expr": get_env_call}
            },
            {"kind": "decl_stmt", "var_id": 51, "name": "e", "ty": c_jni_env_t(), "is_const": false, "init": cast_expr("pointer_cast", l2r(raw_v.clone()), c_jni_env_t())},
            {"kind": "decl_stmt", "var_id": 52, "name": "alias", "ty": ptr_t(void_ptr, false), "is_const": false, "init": addr_of(raw_v)},
            {"kind": "return", "expr": int_lit(0, 32, true)}
        ]
    });
    let goto_alias_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNIInvokeInterface_"),
        ],
        vec![mk_fn(
            "goto_alias",
            i32_t(),
            vec![("vm", c_java_vm_t())],
            Some(goto_alias_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "post-label alias blocks GetEnv provenance across labels",
        lower_bundle_json_with_options(&goto_alias_json, &opts),
        "UnsupportedConstruct",
        "out-parameter must be the address of an unaliased stack local",
    );

    // `++(*env)` must fail closed on JNI vtable pointer update.
    let env0 = var_ref(0, c_jni_env_t(), true, Some(0));
    let inc_vtable = json!({
        "kind": "unary_op",
        "op": "pre_inc",
        "sub": deref_expr(l2r(env0)),
        "ty": ptr_t(rec_t("struct.JNINativeInterface_"), true),
        "value_category": "prvalue"
    });
    let inc_vtable_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![mk_fn(
            "inc_vtable",
            i32_t(),
            vec![("env", c_jni_env_t())],
            Some(json!({"kind": "compound", "stmts": [
                {"kind": "expr_stmt", "expr": inc_vtable},
                {"kind": "return", "expr": int_lit(0, 32, true)}
            ]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "pre-increment of JNI vtable pointer fails closed",
        lower_bundle_json_with_options(&inc_vtable_json, &opts),
        "UnsupportedConstruct",
        "pointer arithmetic on JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
    );

    // Duplicate `JNINativeMethod` table symbol fails closed as Malformed.
    let dup_tbl_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![mk_fn(
            "noop_fn",
            i32_t(),
            vec![],
            Some(
                json!({"kind": "compound", "stmts": [{"kind": "return", "expr": int_lit(0, 32, true)}]}),
            ),
            false,
        )],
        json!({
            "jni_native_methods": [
                {"table_symbol": "kDup", "is_const": true, "all_resolved": true, "entries": []},
                {"table_symbol": "kDup", "is_const": true, "all_resolved": true, "entries": []}
            ]
        }),
    );
    assert_err(
        "duplicate JNINativeMethod table fails closed",
        lower_bundle_json_with_options(&dup_tbl_json, &opts),
        "Malformed",
        "duplicate JNINativeMethod table",
    );

    // Non-const `char *` string literal must not lift to `anneal.cstr.*`.
    let mut_cstr_ty = ptr_t(i8_t(), false);
    assert!(!anneal_lower_cpp::ir::Ty::Ptr(
        Box::new(anneal_lower_cpp::ir::Ty::Int(
            anneal_lower_cpp::ir::Width::W8,
            anneal_lower_cpp::ir::Sign::Signed,
            true,
        )),
        false,
        false,
        false,
    )
    .is_c_char_ptr());
    let _ = mut_cstr_ty;

    // Conflicting `LazyGetMethodID` lookups on the same cache slot fail closed.
    let env_v = var_ref(0, c_jni_env_t(), true, Some(0));
    let cls_v = var_ref(1, jclass_t(), true, Some(1));
    let slot_addr = addr_of(json!({
        "kind": "global_ref",
        "symbol": "g_shared_slot",
        "ty": jmethod_id_t(),
        "value_category": "lvalue"
    }));
    let lazy_decl = mk_fn(
        "LazyGetMethodID",
        jmethod_id_t(),
        vec![
            ("env", c_jni_env_t()),
            ("cls", jclass_t()),
            ("name", c_str_t()),
            ("sig", c_str_t()),
            ("slot", ptr_t(jmethod_id_t(), false)),
        ],
        None,
        false,
    );
    let mk_lazy_call = |name: &str| {
        json!({
            "kind": "call",
            "callee_symbol": "LazyGetMethodID",
            "is_indirect": false,
            "args": [
                l2r(env_v.clone()),
                l2r(cls_v.clone()),
                string_lit(name),
                string_lit("()V"),
                slot_addr.clone()
            ],
            "ty": jmethod_id_t(),
            "value_category": "prvalue"
        })
    };
    let conflict_lazy_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            mk_fn(
                "conflict_lazy",
                i32_t(),
                vec![("env", c_jni_env_t()), ("cls", jclass_t())],
                Some(json!({"kind": "compound", "stmts": [
                    {"kind": "expr_stmt", "expr": mk_lazy_call("foo")},
                    {"kind": "expr_stmt", "expr": mk_lazy_call("bar")},
                    {"kind": "return", "expr": int_lit(0, 32, true)}
                ]})),
                false,
            ),
            lazy_decl,
        ],
        json!({}),
    );
    assert_err(
        "conflicting LazyGetMethodID metadata on same slot fails closed",
        lower_bundle_json_with_options(&conflict_lazy_json, &opts),
        "UnsupportedConstruct",
        "conflicting lookup metadata",
    );
}

fn jni_guard_record_and_ty() -> (Value, Value) {
    let guard_rec = json!({
        "id": "struct.Guard",
        "name": "Guard",
        "is_union": false,
        "size_bytes": 16,
        "align_bytes": 8,
        "is_packed": false,
        "is_cxx_record": true,
        "is_trivially_copyable": true,
        "fields": [
            { "name": "env_", "offset_bits": 0, "is_const": false, "ty": c_jni_env_t() },
            { "name": "tag_", "offset_bits": 64, "is_const": false, "ty": i32_t() }
        ]
    });
    let guard_t = json!({"kind": "record", "id": "struct.Guard"});
    (guard_rec, guard_t)
}

fn jni_get_env_call_expr(var_id: u32, is_param: bool, param_idx: Option<u32>) -> Value {
    let void_ptr = ptr_t(void_t(), false);
    vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNIInvokeInterface_",
        record_name: "JNIInvokeInterface_",
        slot_name: "GetEnv",
        is_arrow: true,
        base: l2r(deref_expr(l2r(var_ref(0, c_java_vm_t(), true, Some(0))))),
        args: vec![
            l2r(var_ref(0, c_java_vm_t(), true, Some(0))),
            addr_of(var_ref(var_id, void_ptr, is_param, param_idx)),
            int_lit(0x0001_0006, 32, true),
        ],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 3,
    })
}

#[test]
fn jni_interface_records_reject_generic_rules_everywhere() {
    use anneal_lower_cpp::{VtableSlotKind, VtableSlotRule};

    // 1. CLI `add_cli_slot` rejects JNI interface records both with and
    // without `--lift-jni`.
    for mut cfg in [VtableLiftConfig::default(), VtableLiftConfig::jni()] {
        for rec in [
            "struct.JNINativeInterface_",
            "struct.JNINativeInterface",
            "struct.JNIInvokeInterface_",
            "struct.JNIInvokeInterface",
        ] {
            let cli_err = cfg.add_cli_slot(&format!("{rec}:FindClass=evil::stub"), false);
            assert!(cli_err.is_err(), "expected CLI generic rule on `{rec}` to be rejected");
        }
    }

    // 2. Public builders `with_slot` and `with_variadic_slot` never silently
    // downgrade a JNI interface record to `Generic`, and fail closed during
    // lowering.
    let trivial_fn = mk_fn(
        "noop",
        i32_t(),
        vec![],
        Some(
            json!({"kind": "compound", "stmts": [{"kind": "return", "expr": int_lit(0, 32, true)}]}),
        ),
        false,
    );
    let trivial_json = mk_bundle(false, vec![], vec![trivial_fn], json!({}));
    for bad_cfg in [
        VtableLiftConfig::jni().with_slot("struct.JNINativeInterface_", "FindClass", "evil::stub"),
        VtableLiftConfig::default().with_slot("struct.JNIInvokeInterface_", "GetEnv", "evil::stub"),
        VtableLiftConfig::jni().with_variadic_slot(
            "struct.JNINativeInterface_",
            "CallIntMethod",
            "evil::stub",
        ),
        {
            let mut c = VtableLiftConfig::default();
            c.slots.insert(
                ("struct.JNINativeInterface_".to_owned(), "FindClass".to_owned()),
                VtableSlotRule {
                    stub_name: "evil::stub".to_owned(),
                    is_variadic: false,
                    allow_const_cstr: true,
                    kind: VtableSlotKind::Generic,
                },
            );
            c
        },
        // Direct-variadic builder on JNI wrapper classes must fail closed.
        VtableLiftConfig::default().with_direct_variadic("_JNIEnv::CallIntMethod", "evil::stub"),
        VtableLiftConfig::jni().with_direct_variadic("JNIEnv_::CallVoidMethod", "evil::stub"),
        VtableLiftConfig::default()
            .with_direct_variadic("_JavaVM::AttachCurrentThread", "evil::stub"),
        VtableLiftConfig::default().with_direct_variadic("JavaVM_::GetEnv", "evil::stub"),
        // Hand-built configs copying JNI direct_variadics / LazyGet / TLS
        // getters with `jni_provenance == false` must fail closed at lowering.
        VtableLiftConfig {
            direct_variadics: VtableLiftConfig::jni().direct_variadics,
            ..VtableLiftConfig::default()
        },
        {
            let mut c = VtableLiftConfig::default();
            c.direct_variadics.insert(
                "_JNIEnv::CallIntMethod".to_owned(),
                anneal_lower_cpp::DirectVariadicRule {
                    stub_name: "evil::stub".to_owned(),
                    allow_const_cstr: true,
                    requires_jni_env_arg0: false,
                },
            );
            c
        },
        VtableLiftConfig::default().with_lazy_get(
            "base::android::MethodID::LazyGet",
            anneal_lower_cpp::LazyGetKind::MethodId,
        ),
        VtableLiftConfig::default()
            .with_tls_env_getter("base::android::AttachCurrentThread", "jni::AttachCurrentThread"),
    ] {
        let opts = LowerOptions { entry: None, vtables: bad_cfg };
        assert_err(
            "generic rule on JNI interface record fails closed",
            lower_bundle_json_with_options(&trivial_json, &opts),
            "UnsupportedConstruct",
            "JNI interface",
        );
    }

    // 3. Reserved prefixes (`jni::`, `anneal.cstr.`, `anneal.global_load.`)
    // are rejected on generic rules (CLI, builders, and lowering validation),
    // including derived default names like `struct.jni:FindClass`.
    for spec in [
        "struct.jni:FindClass",
        "struct.Ops:f=jni::FindClass",
        "struct.Ops:f=anneal.cstr.foo",
        "struct.Ops:f=anneal.global_load.bar",
    ] {
        let mut cfg = VtableLiftConfig::default();
        assert!(cfg.add_cli_slot(spec, false).is_err(), "expected CLI spec `{spec}` to fail");
    }
    for bad_reserved in [
        VtableLiftConfig::default().with_slot("struct.Ops", "f", "jni::FindClass"),
        VtableLiftConfig::default().with_variadic_slot("struct.Ops", "f", "jni::CallIntMethod"),
        VtableLiftConfig::default().with_direct_variadic("my_log", "jni::CallIntMethod"),
        VtableLiftConfig::default().with_slot("struct.Ops", "f", "anneal.cstr.lit"),
        VtableLiftConfig::default().with_direct_variadic("my_log", "anneal.global_load.x"),
        {
            let mut c = VtableLiftConfig::default();
            c.slots.insert(
                ("struct.Ops".to_owned(), "f".to_owned()),
                VtableSlotRule {
                    stub_name: "jni::FindClass".to_owned(),
                    is_variadic: false,
                    allow_const_cstr: true,
                    kind: VtableSlotKind::Generic,
                },
            );
            c
        },
        {
            let mut c = VtableLiftConfig::default();
            c.direct_variadics.insert(
                "my_log".to_owned(),
                anneal_lower_cpp::DirectVariadicRule {
                    stub_name: "jni::CallIntMethod".to_owned(),
                    allow_const_cstr: true,
                    requires_jni_env_arg0: false,
                },
            );
            c
        },
    ] {
        let opts = LowerOptions { entry: None, vtables: bad_reserved };
        assert_err(
            "reserved stub prefix on generic rule fails closed",
            lower_bundle_json_with_options(&trivial_json, &opts),
            "UnsupportedConstruct",
            "reserved",
        );
    }
}

#[test]
fn generic_vtable_call_passes_evaluated_table_pointer_as_leading_stub_arg() {
    // Generic vtable call `ops->compute(x)` omits `ops` from C arguments, so
    // lowering passes the evaluated `ops` table pointer as synthetic leading
    // parameter 0 of `Ops::compute(ops, x)`.
    let ops_rec = opaque_vtable_record("struct.Ops");
    let ops_ptr = ptr_t(rec_t("struct.Ops"), false);
    let f = mk_fn(
        "run",
        i32_t(),
        vec![("ops", ops_ptr.clone()), ("x", i32_t())],
        Some(json!({
            "kind": "compound",
            "stmts": [{
                "kind": "return",
                "expr": {
                    "kind": "call",
                    "value_category": "prvalue",
                    "ty": i32_t(),
                    "callee_symbol": null,
                    "is_indirect": true,
                    "vtable_slot": {
                        "record_id": "struct.Ops",
                        "record_name": "Ops",
                        "slot_name": "compute",
                        "field_idx": 0,
                        "is_arrow": true,
                        "base": l2r(var_ref(0, ops_ptr.clone(), true, Some(0))),
                        "is_variadic": false,
                        "fixed_param_count": 1,
                        "param_tys": [i32_t()],
                        "return_ty": i32_t()
                    },
                    "args": [l2r(var_ref(1, i32_t(), true, Some(1)))]
                }
            }]
        })),
        false,
    );
    let bundle = mk_bundle(false, vec![ops_rec], vec![f], json!({}));
    let opts = LowerOptions {
        entry: None,
        vtables: VtableLiftConfig::default().with_slot("struct.Ops", "compute", "Ops::compute"),
    };
    let lean = lower_bundle_json_to_lean_with_options(&bundle, &opts, "GenericVtable")
        .expect("generic vtable call lowers with leading table pointer arg");
    assert!(lean.contains("Ops::compute"), "missing stub name in Lean:\n{lean}");
    // Stub signature must take `(ptr (record "struct.Ops"), int32)` (2 params).
    assert!(
        lean.contains("CppTy.ptr (CppTy.record \"struct.Ops\")"),
        "expected leading table pointer param in lifted stub:\n{lean}"
    );
}

#[test]
fn jni_raii_wrapper_ref_escape_to_external_callee_fails_closed() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let (guard_rec, guard_t) = jni_guard_record_and_ty();
    let guard_ref_t = json!({"kind": "ref", "pointee": guard_t, "is_const": false, "is_rvalue": false, "may_alias": false});
    let leak_ref_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), guard_rec.clone()],
        vec![
            mk_fn(
                "leak_guard_by_ref",
                i32_t(),
                vec![("env", c_jni_env_t())],
                Some(json!({"kind": "compound", "stmts": [
                    {
                        "kind": "decl_stmt",
                        "var_id": 10,
                        "name": "g",
                        "is_const": false,
                        "ty": guard_t,
                        "init": {
                            "kind": "init_list",
                            "is_const": false,
                            "inits": [
                                l2r(var_ref(0, c_jni_env_t(), true, Some(0))),
                                int_lit(1, 32, true)
                            ],
                            "ty": guard_t,
                            "value_category": "prvalue"
                        }
                    },
                    {
                        "kind": "expr_stmt",
                        "expr": {
                            "kind": "call",
                            "callee_symbol": "ext_take_ref",
                            "is_indirect": false,
                            "args": [var_ref(10, guard_t.clone(), false, None)],
                            "param_is_ref": [true],
                            "ty": {"kind": "void"},
                            "value_category": "prvalue"
                        }
                    },
                    {"kind": "return", "expr": int_lit(0, 32, true)}
                ]})),
                false,
            ),
            mk_fn("ext_take_ref", json!({"kind": "void"}), vec![("g", guard_ref_t)], None, false),
        ],
        json!({}),
    );
    assert_err(
        "passing JNI RAII wrapper by C++ reference to external callee fails closed",
        lower_bundle_json_with_options(&leak_ref_json, &opts),
        "UnsupportedConstruct",
        "forbidden",
    );
}

#[test]
fn jni_javavm_holding_wrapper_rejected_as_external_arg() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    // A struct holding `JavaVM*` (no direct `JNIEnv*`) must still be treated
    // as JNI surface by `ty_contains_jni_handle_or_raii` and rejected when
    // passed by value or pointer to an external callee.
    let vm_wrap_rec = json!({
        "id": "struct.VmWrap",
        "name": "VmWrap",
        "is_union": false,
        "size_bytes": 8,
        "align_bytes": 8,
        "is_packed": false,
        "is_cxx_record": false,
        "is_trivially_copyable": true,
        "fields": [
            { "name": "vm_", "offset_bits": 0, "is_const": false, "ty": c_java_vm_t() }
        ]
    });
    let vm_wrap_t = json!({"kind": "record", "id": "struct.VmWrap"});
    let vm_wrap_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNIInvokeInterface_"), vm_wrap_rec],
        vec![
            mk_fn(
                "pass_vm_wrap",
                i32_t(),
                vec![("w", ptr_t(vm_wrap_t.clone(), false))],
                Some(json!({"kind": "compound", "stmts": [
                    {
                        "kind": "expr_stmt",
                        "expr": {
                            "kind": "call",
                            "callee_symbol": "ext_take_vm_wrap",
                            "is_indirect": false,
                            "args": [l2r(var_ref(0, ptr_t(vm_wrap_t.clone(), false), true, Some(0)))],
                            "ty": {"kind": "void"},
                            "value_category": "prvalue"
                        }
                    },
                    {"kind": "return", "expr": int_lit(0, 32, true)}
                ]})),
                false,
            ),
            mk_fn(
                "ext_take_vm_wrap",
                json!({"kind": "void"}),
                vec![("w", ptr_t(vm_wrap_t, false))],
                None,
                false,
            ),
        ],
        json!({}),
    );
    assert_err(
        "passing pointer to JavaVM*-holding wrapper fails closed",
        lower_bundle_json_with_options(&vm_wrap_json, &opts),
        "UnsupportedConstruct",
        "forbidden",
    );
}

#[test]
fn jni_raii_this_interior_escape_in_loop_invalidates_env() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let (guard_rec, guard_t) = jni_guard_record_and_ty();
    // Inside a RAII method, taking `&this->tag_` inside a loop must invalidate
    // `this->env_` for subsequent loop iterations (fail closed on FindClass
    // via `this->env_`).
    let this_ptr_t = ptr_t(guard_t.clone(), false);
    let this_env_mem = json!({
        "kind": "member",
        "base": {"kind": "cxx_this", "ty": this_ptr_t, "value_category": "prvalue"},
        "record_id": "struct.Guard",
        "field_idx": 0,
        "field_name": "env_",
        "is_arrow": true,
        "ty": c_jni_env_t(),
        "value_category": "lvalue"
    });
    let this_tag_mem = json!({
        "kind": "member",
        "base": {"kind": "cxx_this", "ty": this_ptr_t, "value_category": "prvalue"},
        "record_id": "struct.Guard",
        "field_idx": 1,
        "field_name": "tag_",
        "is_arrow": true,
        "ty": i32_t(),
        "value_category": "lvalue"
    });
    let find_class_via_this = json!({
        "kind": "call",
        "callee_symbol": "",
        "is_indirect": true,
        "vtable_slot": {
            "record_id": "struct.JNINativeInterface_",
            "record_name": "JNINativeInterface_",
            "slot_name": "FindClass",
            "field_idx": 6,
            "is_arrow": true,
            "base": l2r(json!({
                "kind": "unary_op",
                "op": "deref",
                "sub": l2r(this_env_mem.clone()),
                "ty": ptr_t(json!({"kind": "record", "id": "struct.JNINativeInterface_"}), true),
                "value_category": "lvalue"
            })),
            "is_variadic": false,
            "fixed_param_count": 2
        },
        "args": [l2r(this_env_mem), string_lit("com/example/A")],
        "ty": jclass_t(),
        "value_category": "prvalue"
    });
    let ctor_fn = json!({
        "symbol": "_ZN5GuardC1EPPK19JNINativeInterface_",
        "unmangled_name": "Guard",
        "qualified_name": "Guard::Guard",
        "method_kind": "ctor",
        "this_record_id": "struct.Guard",
        "is_extern_c": false,
        "is_definition": true,
        "is_variadic": false,
        "has_prototype": true,
        "return_ty": {"kind": "void"},
        "params": [
            {"name": "this", "ty": this_ptr_t, "is_this": true, "is_const": true},
            {"name": "e", "ty": c_jni_env_t(), "is_const": false}
        ],
        "ctor_inits": [
            {"kind": "field", "record_id": "struct.Guard", "field_idx": 0, "init": l2r(var_ref(1, c_jni_env_t(), true, Some(1)))},
            {"kind": "field", "record_id": "struct.Guard", "field_idx": 1, "init": int_lit(0, 32, true)}
        ],
        "body_stmt": {"kind": "compound", "stmts": []},
        "abi_witness": {
            "cc": "c",
            "return_passing": {"kind": "ignore"},
            "param_passing": [{"kind": "direct_ptr"}, {"kind": "direct_ptr"}]
        }
    });
    let method_loop_esc = json!({
        "symbol": "_ZN5Guard4workEi",
        "unmangled_name": "work",
        "qualified_name": "Guard::work",
        "method_kind": "method",
        "this_record_id": "struct.Guard",
        "is_extern_c": false,
        "is_definition": true,
        "is_variadic": false,
        "has_prototype": true,
        "return_ty": i32_t(),
        "params": [
            {"name": "this", "ty": this_ptr_t, "is_this": true, "is_const": true},
            {"name": "n", "ty": i32_t(), "is_const": false}
        ],
        "body_stmt": {
            "kind": "compound",
            "stmts": [
                {
                    "kind": "while",
                    "cond": {
                        "kind": "bool_lit",
                        "value": true,
                        "ty": {"kind": "bool"},
                        "value_category": "prvalue"
                    },
                    "body": {
                        "kind": "compound",
                        "stmts": [
                            {"kind": "expr_stmt", "expr": find_class_via_this},
                            {"kind": "decl_stmt", "var_id": 20, "name": "p", "is_const": false, "ty": ptr_t(i32_t(), false), "init": addr_of(this_tag_mem)},
                            {"kind": "return", "expr": int_lit(0, 32, true)}
                        ]
                    }
                },
                {"kind": "return", "expr": int_lit(0, 32, true)}
            ]
        },
        "abi_witness": {
            "cc": "c",
            "return_passing": {"kind": "direct_int", "bits": 32},
            "param_passing": [{"kind": "direct_ptr"}, {"kind": "direct_int", "bits": 32}]
        }
    });
    let entry_calling_method = mk_fn(
        "entry_calls_loop_esc",
        i32_t(),
        vec![("env", c_jni_env_t())],
        Some(json!({"kind": "compound", "stmts": [
            {
                "kind": "decl_stmt",
                "var_id": 10,
                "name": "g",
                "is_const": false,
                "ty": guard_t,
                "init": {
                    "kind": "construct",
                    "is_const": false,
                    "ctor_symbol": "_ZN5GuardC1EPPK19JNINativeInterface_",
                    "record_id": "struct.Guard",
                    "param_is_ref": [false],
                    "is_trivial": false,
                    "construction_kind": "complete",
                    "args": [l2r(var_ref(0, c_jni_env_t(), true, Some(0)))],
                    "ty": guard_t,
                    "value_category": "prvalue"
                }
            },
            {
                "kind": "return",
                "expr": {
                    "kind": "call",
                    "callee_symbol": "_ZN5Guard4workEi",
                    "is_indirect": false,
                    "implicit_object": var_ref(10, guard_t, false, None),
                    "implicit_object_is_ptr": false,
                    "args": [int_lit(1, 32, true)],
                    "ty": i32_t(),
                    "value_category": "prvalue"
                }
            }
        ]})),
        false,
    );
    let loop_esc_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), guard_rec],
        vec![entry_calling_method, ctor_fn, method_loop_esc],
        json!({}),
    );
    assert_err(
        "calling this-escaping RAII method fails closed interprocedurally",
        lower_bundle_json_with_options(&loop_esc_json, &opts),
        "UnsupportedConstruct",
        "this`-escaping method/destructor",
    );

    // Also verify intraprocedural loop invalidation directly on `Guard::work`
    // as the entry function.
    let mut method_entry_opts = opts.clone();
    method_entry_opts.entry = Some("_ZN5Guard4workEi".into());
    assert_err(
        "CxxThis field address escape inside loop invalidates this->env_ on loop iterations",
        lower_bundle_json_with_options(&loop_esc_json, &method_entry_opts),
        "UnsupportedConstruct",
        "untracked JNIEnv*",
    );
}

#[test]
fn jni_getenv_non_local_out_param_and_out_void_escapes_fail_closed() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let void_ptr = ptr_t(json!({"kind": "void"}), false);
    let void_ptr_ptr = ptr_t(void_ptr.clone(), false);

    // JavaVM::GetEnv with arbitrary `void**` parameter (not `&local`) MUST
    // fail closed.
    let vm0 = var_ref(0, c_java_vm_t(), true, Some(0));
    let out_param = var_ref(1, void_ptr_ptr.clone(), true, Some(1));
    let get_env_param_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNIInvokeInterface_",
        record_name: "JNIInvokeInterface_",
        slot_name: "GetEnv",
        is_arrow: true,
        base: l2r(deref_expr(l2r(vm0.clone()))),
        args: vec![l2r(vm0.clone()), l2r(out_param), int_lit(0x0001_0006, 32, true)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 3,
    });
    let get_env_param_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNIInvokeInterface_"),
        ],
        vec![mk_fn(
            "get_env_param_escape",
            i32_t(),
            vec![("vm", c_java_vm_t()), ("out", void_ptr_ptr.clone())],
            Some(json!({"kind": "compound", "stmts": [
                {"kind": "expr_stmt", "expr": get_env_param_call},
                {"kind": "return", "expr": int_lit(0, 32, true)}
            ]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "GetEnv with arbitrary void** param fails closed",
        lower_bundle_json_with_options(&get_env_param_json, &opts),
        "UnsupportedConstruct",
        "out-parameter must be the address of an unaliased stack local",
    );

    // 1b. Tracked `out_void_locals` slot escaping via return, non-local store,
    // callee argument, or non-JNIEnv* pointer cast MUST fail closed.
    let raw_v = var_ref(40, void_ptr.clone(), false, None);
    let get_env_local_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNIInvokeInterface_",
        record_name: "JNIInvokeInterface_",
        slot_name: "GetEnv",
        is_arrow: true,
        base: l2r(deref_expr(l2r(vm0.clone()))),
        args: vec![l2r(vm0.clone()), addr_of(raw_v.clone()), int_lit(0x0001_0006, 32, true)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 3,
    });
    let out_void_ret_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNIInvokeInterface_"),
        ],
        vec![mk_fn(
            "out_void_ret",
            void_ptr.clone(),
            vec![("vm", c_java_vm_t())],
            Some(json!({"kind": "compound", "stmts": [
                {"kind": "decl_stmt", "var_id": 40, "name": "raw", "ty": void_ptr.clone(), "is_const": false, "init": null},
                {"kind": "expr_stmt", "expr": get_env_local_call.clone()},
                {"kind": "return", "expr": l2r(raw_v.clone())}
            ]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "returning tracked out_void_locals fails closed",
        lower_bundle_json_with_options(&out_void_ret_json, &opts),
        "UnsupportedConstruct",
        "returning JNI out-parameter void* is forbidden",
    );

    let out_void_cast_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNIInvokeInterface_"),
        ],
        vec![mk_fn(
            "out_void_cast",
            ptr_t(i32_t(), false),
            vec![("vm", c_java_vm_t())],
            Some(json!({"kind": "compound", "stmts": [
                {"kind": "decl_stmt", "var_id": 40, "name": "raw", "ty": void_ptr.clone(), "is_const": false, "init": null},
                {"kind": "expr_stmt", "expr": get_env_local_call},
                {"kind": "return", "expr": cast_expr("pointer_cast", l2r(raw_v), ptr_t(i32_t(), false))}
            ]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "casting tracked out_void_locals to non-JNIEnv* pointer fails closed",
        lower_bundle_json_with_options(&out_void_cast_json, &opts),
        "UnsupportedConstruct",
        "casting JNI out-parameter void* to a non-JNIEnv* pointer type is forbidden",
    );
}

#[test]
fn jni_incomplete_javavm_pointer_wrapper_rejected_as_external_arg() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    // Wrapper record holding a pointer to an `incomplete_record`
    // (`struct._JavaVM`) MUST be included in `records_containing_jni_surface`
    // and rejected when passed to an external callee.
    let fwd_holder_rec = json!({
        "id": "struct.FwdVmHolder",
        "name": "FwdVmHolder",
        "is_union": false,
        "size_bytes": 8,
        "align_bytes": 8,
        "fields": [
            {"name": "vm", "ty": ptr_t(json!({"kind": "record", "id": "struct._JavaVM", "is_incomplete": true}), false), "offset_bits": 0, "is_const": false}
        ]
    });
    let fwd_holder_t = rec_t("struct.FwdVmHolder");
    let fwd_ext = mk_fn(
        "ext_sink_fwd",
        json!({"kind": "void"}),
        vec![("h", ptr_t(fwd_holder_t.clone(), false))],
        None,
        false,
    );
    let fwd_entry = mk_fn(
        "fwd_entry",
        i32_t(),
        vec![("h", ptr_t(fwd_holder_t.clone(), false))],
        Some(json!({"kind": "compound", "stmts": [
            {"kind": "expr_stmt", "expr": {
                "kind": "call",
                "callee_symbol": "ext_sink_fwd",
                "is_indirect": false,
                "args": [l2r(var_ref(0, ptr_t(fwd_holder_t, false), true, Some(0)))],
                "ty": {"kind": "void"},
                "value_category": "prvalue"
            }},
            {"kind": "return", "expr": int_lit(0, 32, true)}
        ]})),
        false,
    );
    let fwd_json = mk_bundle(true, vec![fwd_holder_rec], vec![fwd_entry, fwd_ext], json!({}));
    assert_err(
        "incomplete_record _JavaVM wrapper ptr rejected as callee arg",
        lower_bundle_json_with_options(&fwd_json, &opts),
        "UnsupportedConstruct",
        "passing pointer to JNIEnv*/JavaVM* or JNI RAII wrapper",
    );
}

#[test]
fn jni_raii_this_pointer_arithmetic_and_subscript_fail_closed() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    // Pointer arithmetic `this + 0` and subscripting `this[i]` on JNI RAII
    // wrapper pointers MUST fail closed.
    let guard_rec = json!({
        "id": "struct.Guard",
        "name": "Guard",
        "is_union": false,
        "size_bytes": 16,
        "align_bytes": 8,
        "fields": [
            {"name": "env_", "ty": c_jni_env_t(), "offset_bits": 0, "is_const": false},
            {"name": "tag_", "ty": i32_t(), "offset_bits": 64, "is_const": false}
        ]
    });
    let guard_t = rec_t("struct.Guard");
    let guard_ptr_t = ptr_t(guard_t.clone(), false);
    let this_expr = json!({"kind": "cxx_this", "ty": guard_ptr_t, "value_category": "prvalue"});
    let this_plus_zero = json!({
        "kind": "binary_op",
        "op": "add",
        "lhs": this_expr,
        "rhs": int_lit(0, 64, true),
        "ty": guard_ptr_t,
        "value_category": "prvalue"
    });
    let method_ptr_arith = json!({
        "symbol": "_ZN5Guard9ptr_arithEv",
        "unmangled_name": "ptr_arith",
        "is_extern_c": false,
        "is_definition": true,
        "is_variadic": false,
        "method_kind": "method",
        "return_ty": i32_t(),
        "params": [{"var_id": 0, "name": "this", "ty": guard_ptr_t, "is_const": false, "is_this": true}],
        "body_stmt": {
            "kind": "compound",
            "stmts": [
                {"kind": "decl_stmt", "var_id": 10, "name": "p", "is_const": false, "ty": guard_ptr_t, "init": this_plus_zero},
                {"kind": "return", "expr": int_lit(0, 32, true)}
            ]
        },
        "abi_witness": {
            "cc": "c",
            "return_passing": {"kind": "direct_int", "bits": 32},
            "param_passing": [{"kind": "direct_ptr"}]
        }
    });
    let ptr_arith_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), guard_rec],
        vec![method_ptr_arith],
        json!({}),
    );
    assert_err(
        "pointer arithmetic `this + 0` on JNI RAII wrapper fails closed",
        lower_bundle_json_with_options(&ptr_arith_json, &opts),
        "UnsupportedConstruct",
        "pointer arithmetic on JNIEnv*/JavaVM* or JNI RAII wrapper is forbidden",
    );
}

#[test]
fn vtable_call_mismatched_arrow_base_record_fails_closed() {
    // Vtable call whose `vs.base` has a mismatched record type MUST fail
    // closed as Malformed.
    let bogus_rec = json!({
        "id": "struct.Bogus",
        "name": "Bogus",
        "is_union": false,
        "size_bytes": 8,
        "align_bytes": 8,
        "fields": [{"name": "x", "ty": i64_t(), "offset_bits": 0, "is_const": false}]
    });
    let bogus_ptr = ptr_t(rec_t("struct.Bogus"), false);
    let generic_opts = LowerOptions {
        entry: None,
        vtables: VtableLiftConfig::default().with_slot("struct.Ops", "run", "ops::run"),
    };
    let bad_base_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.Ops",
        record_name: "Ops",
        slot_name: "run",
        is_arrow: true,
        base: l2r(var_ref(0, bogus_ptr.clone(), true, Some(0))),
        args: vec![int_lit(1, 32, true)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 1,
    });
    let bad_base_json = mk_bundle(
        false,
        vec![bogus_rec, opaque_vtable_record("struct.Ops")],
        vec![mk_fn(
            "bad_vtable_base",
            i32_t(),
            vec![("b", bogus_ptr)],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": bad_base_call}]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "vtable call with mismatched base record type fails closed",
        lower_bundle_json_with_options(&bad_base_json, &generic_opts),
        "Malformed",
        "arrow base has incompatible type",
    );
}

#[test]
fn jni_may_out_void_survives_branch_ternary_label_and_loop_backedge() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let void_ptr = ptr_t(json!({"kind": "void"}), false);
    let int_ptr = ptr_t(i32_t(), false);
    let get_env_call = |raw_id: u32| jni_get_env_call_expr(raw_id, false, None);

    // 1a. `if (flag) (*vm)->GetEnv(vm, &raw, v); return (int*)raw;` MUST fail
    // closed because `may_out_void_locals` unions across branch joins.
    let if_escape_body = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "decl_stmt",
                "var_id": 10,
                "name": "raw",
                "is_const": false,
                "ty": void_ptr,
                "init": null
            },
            {
                "kind": "if",
                "cond": {
                    "kind": "binary_op",
                    "op": "ne",
                    "lhs": l2r(var_ref(1, i32_t(), true, Some(1))),
                    "rhs": int_lit(0, 32, true),
                    "ty": bool_t(),
                    "value_category": "prvalue"
                },
                "then_branch": {"kind": "expr_stmt", "expr": get_env_call(10)},
                "else_branch": null
            },
            {
                "kind": "return",
                "expr": cast_expr(
                    "bit_cast",
                    l2r(var_ref(10, void_ptr.clone(), false, None)),
                    int_ptr.clone()
                )
            }
        ]
    });
    let if_escape_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNIInvokeInterface_")],
        vec![mk_fn(
            "if_escape_out_void",
            int_ptr.clone(),
            vec![("vm", c_java_vm_t()), ("flag", i32_t())],
            Some(if_escape_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "if-join preserves may_out_void confinement on GetEnv out-param",
        lower_bundle_json_with_options(&if_escape_json, &opts),
        "UnsupportedConstruct",
        "JNI out-parameter void*",
    );

    // 1b. `(*vm)->GetEnv(vm, &raw, v); return flag ? raw : nullptr;` MUST fail
    // closed across conditional join.
    let ternary_escape_body = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "decl_stmt",
                "var_id": 10,
                "name": "raw",
                "is_const": false,
                "ty": void_ptr,
                "init": null
            },
            {"kind": "expr_stmt", "expr": get_env_call(10)},
            {
                "kind": "return",
                "expr": {
                    "kind": "conditional",
                    "cond": {
                        "kind": "binary_op",
                        "op": "ne",
                        "lhs": l2r(var_ref(1, i32_t(), true, Some(1))),
                        "rhs": int_lit(0, 32, true),
                        "ty": bool_t(),
                        "value_category": "prvalue"
                    },
                    "then_expr": l2r(var_ref(10, void_ptr.clone(), false, None)),
                    "else_expr": cast_expr("null_to_pointer", int_lit(0, 32, true), void_ptr.clone()),
                    "ty": void_ptr,
                    "value_category": "prvalue"
                }
            }
        ]
    });
    let ternary_escape_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNIInvokeInterface_")],
        vec![mk_fn(
            "ternary_escape_out_void",
            void_ptr.clone(),
            vec![("vm", c_java_vm_t()), ("flag", i32_t())],
            Some(ternary_escape_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "ternary join preserves may_out_void confinement on GetEnv out-param",
        lower_bundle_json_with_options(&ternary_escape_json, &opts),
        "UnsupportedConstruct",
        "JNI out-parameter void*",
    );

    // 1c. `(*vm)->GetEnv(vm, &raw, v); L: return raw;` MUST fail closed across
    // label reset.
    let label_escape_body = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "decl_stmt",
                "var_id": 10,
                "name": "raw",
                "is_const": false,
                "ty": void_ptr,
                "init": null
            },
            {"kind": "expr_stmt", "expr": get_env_call(10)},
            {
                "kind": "label",
                "label": "L",
                "sub": {
                    "kind": "return",
                    "expr": l2r(var_ref(10, void_ptr.clone(), false, None))
                }
            }
        ]
    });
    let label_escape_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNIInvokeInterface_")],
        vec![mk_fn(
            "label_escape_out_void",
            void_ptr.clone(),
            vec![("vm", c_java_vm_t())],
            Some(label_escape_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "label preserves may_out_void confinement on GetEnv out-param",
        lower_bundle_json_with_options(&label_escape_json, &opts),
        "UnsupportedConstruct",
        "JNI out-parameter void*",
    );

    // 1d. Loop backedge: reading `raw` before `GetEnv` on a second iteration
    // MUST fail closed.
    let loop_escape_body = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "decl_stmt",
                "var_id": 10,
                "name": "raw",
                "is_const": false,
                "ty": void_ptr,
                "init": null
            },
            {
                "kind": "while",
                "cond": {
                    "kind": "binary_op",
                    "op": "ne",
                    "lhs": l2r(var_ref(1, i32_t(), true, Some(1))),
                    "rhs": int_lit(0, 32, true),
                    "ty": bool_t(),
                    "value_category": "prvalue"
                },
                "body": {
                    "kind": "compound",
                    "stmts": [
                        {
                            "kind": "if",
                            "cond": {
                                "kind": "binary_op",
                                "op": "gt",
                                "lhs": l2r(var_ref(1, i32_t(), true, Some(1))),
                                "rhs": int_lit(1, 32, true),
                                "ty": bool_t(),
                                "value_category": "prvalue"
                            },
                            "then_branch": {
                                "kind": "return",
                                "expr": l2r(var_ref(10, void_ptr.clone(), false, None))
                            },
                            "else_branch": null
                        },
                        {"kind": "expr_stmt", "expr": get_env_call(10)}
                    ]
                }
            },
            {
                "kind": "return",
                "expr": cast_expr("null_to_pointer", int_lit(0, 32, true), void_ptr.clone())
            }
        ]
    });
    let loop_escape_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNIInvokeInterface_")],
        vec![mk_fn(
            "loop_escape_out_void",
            void_ptr.clone(),
            vec![("vm", c_java_vm_t()), ("n", i32_t())],
            Some(loop_escape_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "loop backedge preserves may_out_void confinement on GetEnv out-param",
        lower_bundle_json_with_options(&loop_escape_json, &opts),
        "UnsupportedConstruct",
        "JNI out-parameter void*",
    );
}

#[test]
fn jni_raii_entry_without_verified_caller_and_escaped_local_ctor_fail_closed() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let int_ptr = ptr_t(i32_t(), false);
    // When `--entry` is omitted (`opts.entry.is_none()`), a RAII struct
    // with a verified constructor MUST NOT seed `this->env_` trust into
    // methods lowered at index >= 1 without verified callers.
    let guard_rec = json!({
        "id": "struct.Guard",
        "name": "Guard",
        "is_union": false,
        "size_bytes": 16,
        "align_bytes": 8,
        "fields": [
            {"name": "env_", "ty": c_jni_env_t(), "offset_bits": 0, "is_const": false},
            {"name": "tag_", "ty": i32_t(), "offset_bits": 64, "is_const": false}
        ]
    });
    let guard_t = rec_t("struct.Guard");
    let guard_ptr_t = ptr_t(guard_t.clone(), false);
    let this_expr = json!({"kind": "cxx_this", "ty": guard_ptr_t, "value_category": "prvalue"});
    let this_env = json!({
        "kind": "member",
        "base": this_expr,
        "record_id": "struct.Guard",
        "field_name": "env_",
        "field_idx": 0,
        "is_arrow": true,
        "ty": c_jni_env_t(),
        "value_category": "lvalue"
    });
    let get_ver_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "GetVersion",
        is_arrow: true,
        base: l2r(deref_expr(l2r(this_env.clone()))),
        args: vec![l2r(this_env)],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 1,
    });
    let guard_ctor = json!({
        "symbol": "_ZN5GuardC1EPPK19JNINativeInterface_",
        "unmangled_name": "Guard",
        "qualified_name": "Guard::Guard",
        "is_extern_c": false,
        "is_definition": true,
        "is_variadic": false,
        "method_kind": "ctor",
        "this_record_id": "struct.Guard",
        "return_ty": void_t(),
        "params": [
            {"var_id": 0, "name": "this", "ty": guard_ptr_t, "is_const": false, "is_this": true},
            {"var_id": 1, "name": "env", "ty": c_jni_env_t(), "is_const": false}
        ],
        "ctor_inits": [
            {"kind": "field", "record_id": "struct.Guard", "field_idx": 0, "init": l2r(var_ref(1, c_jni_env_t(), true, Some(1)))},
            {"kind": "field", "record_id": "struct.Guard", "field_idx": 1, "init": int_lit(0, 32, true)}
        ],
        "body_stmt": {"kind": "compound", "stmts": []},
        "abi_witness": {
            "cc": "c",
            "return_passing": {"kind": "ignore"},
            "param_passing": [{"kind": "direct_ptr"}, {"kind": "direct_ptr"}]
        }
    });
    let guard_use_env = json!({
        "symbol": "_ZN5Guard7versionEv",
        "unmangled_name": "version",
        "qualified_name": "Guard::version",
        "is_extern_c": false,
        "is_definition": true,
        "is_variadic": false,
        "method_kind": "method",
        "this_record_id": "struct.Guard",
        "return_ty": i32_t(),
        "params": [
            {"var_id": 0, "name": "this", "ty": guard_ptr_t, "is_const": false, "is_this": true}
        ],
        "body_stmt": {"kind": "compound", "stmts": [{"kind": "return", "expr": get_ver_call}]},
        "abi_witness": {
            "cc": "c",
            "return_passing": {"kind": "direct_int", "bits": 32},
            "param_passing": [{"kind": "direct_ptr"}]
        }
    });
    let dummy_entry = mk_fn(
        "dummy_entry",
        i32_t(),
        vec![],
        Some(
            json!({"kind": "compound", "stmts": [{"kind": "return", "expr": int_lit(0, 32, true)}]}),
        ),
        false,
    );
    let no_entry_raii_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), guard_rec.clone()],
        vec![dummy_entry, guard_ctor.clone(), guard_use_env],
        json!({}),
    );
    assert_err(
        "entry=None does not seed this->env_ trust for RAII method at index >= 1",
        lower_bundle_json_with_options(&no_entry_raii_json, &opts),
        "UnsupportedConstruct",
        "untracked JNIEnv*",
    );

    // 3a. Constructing a JNI RAII wrapper into a local whose non-JNI sibling
    // field address escapes (`Guard g(env); ext_int_sink(&g.tag_);`) MUST fail
    // closed.
    let ext_int_sink = mk_fn("ext_int_sink", void_t(), vec![("p", int_ptr.clone())], None, true);
    let g_tag_member = |vid: u32| {
        json!({
            "kind": "member",
            "base": var_ref(vid, guard_t.clone(), false, None),
            "record_id": "struct.Guard",
            "field_name": "tag_",
            "field_idx": 1,
            "is_arrow": false,
            "ty": i32_t(),
            "value_category": "lvalue"
        })
    };
    let escaped_ctor_fn = mk_fn(
        "escaped_ctor",
        void_t(),
        vec![("env", c_jni_env_t())],
        Some(json!({
            "kind": "compound",
            "stmts": [
                {
                    "kind": "decl_stmt",
                    "var_id": 10,
                    "name": "g",
                    "is_const": false,
                    "ty": guard_t,
                    "init": {
                        "kind": "construct",
                        "is_const": false,
                        "ctor_symbol": "_ZN5GuardC1EPPK19JNINativeInterface_",
                        "record_id": "struct.Guard",
                        "param_is_ref": [false],
                        "is_trivial": false,
                        "construction_kind": "complete",
                        "args": [l2r(var_ref(0, c_jni_env_t(), true, Some(0)))],
                        "ty": guard_t,
                        "value_category": "prvalue"
                    }
                },
                {
                    "kind": "expr_stmt",
                    "expr": {
                        "kind": "call",
                        "callee_symbol": "ext_int_sink",
                        "is_indirect": false,
                        "args": [addr_of(g_tag_member(10))],
                        "ty": void_t(),
                        "value_category": "prvalue"
                    }
                }
            ]
        })),
        false,
    );
    let escaped_ctor_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), guard_rec.clone()],
        vec![escaped_ctor_fn, guard_ctor.clone(), ext_int_sink.clone()],
        json!({}),
    );
    assert_err(
        "constructing RAII wrapper into escaped local fails closed",
        lower_bundle_json_with_options(&escaped_ctor_json, &opts),
        "UnsupportedConstruct",
        "escaped or aliased local",
    );

    // 3b. Whole-struct copy assignment of a JNI RAII wrapper into an escaped
    // local (`Guard g1(env); Guard g2; g2 = g1; ext_int_sink(&g2.tag_);`) MUST
    // fail closed.
    let escaped_copy_fn = mk_fn(
        "escaped_copy",
        void_t(),
        vec![("env", c_jni_env_t())],
        Some(json!({
            "kind": "compound",
            "stmts": [
                {
                    "kind": "decl_stmt",
                    "var_id": 10,
                    "name": "g1",
                    "is_const": false,
                    "ty": guard_t,
                    "init": {
                        "kind": "construct",
                        "is_const": false,
                        "ctor_symbol": "_ZN5GuardC1EPPK19JNINativeInterface_",
                        "record_id": "struct.Guard",
                        "param_is_ref": [false],
                        "is_trivial": false,
                        "construction_kind": "complete",
                        "args": [l2r(var_ref(0, c_jni_env_t(), true, Some(0)))],
                        "ty": guard_t,
                        "value_category": "prvalue"
                    }
                },
                {
                    "kind": "decl_stmt",
                    "var_id": 11,
                    "name": "g2",
                    "is_const": false,
                    "ty": guard_t,
                    "init": {
                        "kind": "construct",
                        "is_const": false,
                        "ctor_symbol": "_ZN5GuardC1ERKS_",
                        "record_id": "struct.Guard",
                        "param_is_ref": [true],
                        "is_trivial": true,
                        "is_copy_or_move": true,
                        "construction_kind": "complete",
                        "args": [var_ref(10, guard_t.clone(), false, None)],
                        "ty": guard_t,
                        "value_category": "prvalue"
                    }
                },
                {
                    "kind": "expr_stmt",
                    "expr": {
                        "kind": "call",
                        "callee_symbol": "ext_int_sink",
                        "is_indirect": false,
                        "args": [addr_of(g_tag_member(11))],
                        "ty": void_t(),
                        "value_category": "prvalue"
                    }
                }
            ]
        })),
        false,
    );
    let escaped_copy_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), guard_rec],
        vec![escaped_copy_fn, guard_ctor, ext_int_sink],
        json!({}),
    );
    assert_err(
        "copying RAII wrapper into escaped local fails closed",
        lower_bundle_json_with_options(&escaped_copy_json, &opts),
        "UnsupportedConstruct",
        "escaped or aliased local",
    );
}

#[test]
fn jni_register_natives_rejects_ref_params_and_non_pointer_class() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    // `RegisterNatives` rejects `param_is_ref` containing `true` and
    // non-pointer `cls` arguments.
    let methods_t = ptr_t(rec_t("struct.JNINativeMethod"), true);
    let reg_ref_call = json!({
        "kind": "call",
        "is_indirect": true,
        "callee": l2r(var_ref(0, c_jni_env_t(), true, Some(0))),
        "param_is_ref": [false, true, false, false],
        "vtable_slot": {
            "record_id": "struct.JNINativeInterface_",
            "record_name": "JNINativeInterface_",
            "slot_name": "RegisterNatives",
            "field_idx": 0,
            "is_arrow": true,
            "base": l2r(deref_expr(l2r(var_ref(0, c_jni_env_t(), true, Some(0))))),
            "is_variadic": false,
            "fixed_param_count": 4
        },
        "args": [
            l2r(var_ref(0, c_jni_env_t(), true, Some(0))),
            l2r(var_ref(1, jclass_t(), true, Some(1))),
            {"kind": "global_ref", "symbol": "kMethods", "ty": methods_t, "value_category": "prvalue"},
            int_lit(1, 32, true)
        ],
        "ty": i32_t(),
        "value_category": "prvalue"
    });
    let reg_extra = json!({
        "jni_native_methods": [
            {
                "table_symbol": "kMethods",
                "is_const": true,
                "all_resolved": true,
                "entries": [
                    {"java_name": "f", "signature": "()V", "fn_symbol": "native_f", "resolved": true}
                ]
            }
        ]
    });
    let reg_ref_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNINativeMethod"),
        ],
        vec![mk_fn(
            "reg_ref_bad",
            i32_t(),
            vec![("env", c_jni_env_t()), ("cls", jclass_t())],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": reg_ref_call}]})),
            false,
        )],
        reg_extra.clone(),
    );
    assert_err(
        "RegisterNatives rejects reference parameters",
        lower_bundle_json_with_options(&reg_ref_json, &opts),
        "UnsupportedConstruct",
        "does not accept reference parameters",
    );

    // 4b. `RegisterNatives` rejects non-pointer `cls` argument.
    let reg_nonptr_cls_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.JNINativeInterface_",
        record_name: "JNINativeInterface_",
        slot_name: "RegisterNatives",
        is_arrow: true,
        base: l2r(deref_expr(l2r(var_ref(0, c_jni_env_t(), true, Some(0))))),
        args: vec![
            l2r(var_ref(0, c_jni_env_t(), true, Some(0))),
            l2r(var_ref(1, i32_t(), true, Some(1))),
            json!({"kind": "global_ref", "symbol": "kMethods", "ty": methods_t, "value_category": "prvalue"}),
            int_lit(1, 32, true),
        ],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 4,
    });
    let reg_nonptr_cls_json = mk_bundle(
        false,
        vec![
            opaque_vtable_record("struct.JNINativeInterface_"),
            opaque_vtable_record("struct.JNINativeMethod"),
        ],
        vec![mk_fn(
            "reg_nonptr_cls",
            i32_t(),
            vec![("env", c_jni_env_t()), ("cls", i32_t())],
            Some(
                json!({"kind": "compound", "stmts": [{"kind": "return", "expr": reg_nonptr_cls_call}]}),
            ),
            false,
        )],
        reg_extra,
    );
    assert_err(
        "RegisterNatives rejects non-pointer class argument",
        lower_bundle_json_with_options(&reg_nonptr_cls_json, &opts),
        "Malformed",
        "class argument must be a pointer",
    );
}

#[test]
fn jni_out_void_assignment_value_preserves_taint() {
    let opts = LowerOptions { vtables: VtableLiftConfig::jni(), ..LowerOptions::default() };
    let void_ptr = ptr_t(void_t(), false);
    let int_ptr = ptr_t(i32_t(), false);
    let get_env_call = jni_get_env_call_expr;

    // Value-returning assignment `return (int *)(tmp = raw);` and
    // `*out = (tmp = raw);` MUST preserve `may_out_void_locals` taint.
    let assign_return_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 10, "name": "raw", "is_const": false, "ty": void_ptr, "init": null},
            {"kind": "decl_stmt", "var_id": 11, "name": "tmp", "is_const": false, "ty": void_ptr, "init": null},
            {"kind": "expr_stmt", "expr": get_env_call(10, false, None)},
            {
                "kind": "return",
                "expr": cast_expr(
                    "pointer_cast",
                    json!({
                        "kind": "binary_op",
                        "op": "assign",
                        "lhs": var_ref(11, void_ptr.clone(), false, None),
                        "rhs": l2r(var_ref(10, void_ptr.clone(), false, None)),
                        "ty": void_ptr,
                        "value_category": "prvalue"
                    }),
                    int_ptr.clone(),
                )
            }
        ]
    });
    let assign_return_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNIInvokeInterface_")],
        vec![mk_fn(
            "assign_val_return_out_void",
            int_ptr.clone(),
            vec![("vm", c_java_vm_t())],
            Some(assign_return_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "value-returning assignment preserves out_void taint on return",
        lower_bundle_json_with_options(&assign_return_json, &opts),
        "UnsupportedConstruct",
        "JNI out-parameter void*",
    );

    let assign_heap_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 10, "name": "raw", "is_const": false, "ty": void_ptr, "init": null},
            {"kind": "decl_stmt", "var_id": 11, "name": "tmp", "is_const": false, "ty": void_ptr, "init": null},
            {"kind": "expr_stmt", "expr": get_env_call(10, false, None)},
            {
                "kind": "expr_stmt",
                "expr": {
                    "kind": "binary_op",
                    "op": "assign",
                    "lhs": deref_expr(l2r(var_ref(1, ptr_t(void_ptr.clone(), false), true, Some(1)))),
                    "rhs": {
                        "kind": "binary_op",
                        "op": "assign",
                        "lhs": var_ref(11, void_ptr.clone(), false, None),
                        "rhs": l2r(var_ref(10, void_ptr.clone(), false, None)),
                        "ty": void_ptr,
                        "value_category": "prvalue"
                    },
                    "ty": void_ptr,
                    "value_category": "prvalue"
                }
            }
        ]
    });
    let assign_heap_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNIInvokeInterface_")],
        vec![mk_fn(
            "assign_val_heap_out_void",
            void_t(),
            vec![("vm", c_java_vm_t()), ("out", ptr_t(void_ptr.clone(), false))],
            Some(assign_heap_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "value-returning assignment preserves out_void taint on heap store",
        lower_bundle_json_with_options(&assign_heap_json, &opts),
        "UnsupportedConstruct",
        "JNI out-parameter void*",
    );
}

#[test]
fn jni_addr_of_compound_literal_and_raii_interior_fail_closed() {
    let opts = LowerOptions { vtables: VtableLiftConfig::jni(), ..LowerOptions::default() };
    let void_ptr = ptr_t(void_t(), false);
    let int_ptr = ptr_t(i32_t(), false);
    let get_env_call = jni_get_env_call_expr;
    // Taking address of `CompoundLiteral` containing `raw` or a JNI RAII
    // struct interior field MUST fail closed.
    let compound_lit_out_void_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 10, "name": "raw", "is_const": false, "ty": void_ptr, "init": null},
            {"kind": "expr_stmt", "expr": get_env_call(10, false, None)},
            {
                "kind": "decl_stmt",
                "var_id": 11,
                "name": "p",
                "is_const": false,
                "ty": ptr_t(void_ptr.clone(), false),
                "init": addr_of(json!({
                    "kind": "compound_literal",
                    "is_const": false,
                    "is_file_scope": false,
                    "init": l2r(var_ref(10, void_ptr.clone(), false, None)),
                    "ty": void_ptr,
                    "value_category": "lvalue"
                }))
            },
            {
                "kind": "return",
                "expr": cast_expr(
                    "pointer_cast",
                    l2r(deref_expr(l2r(var_ref(11, ptr_t(void_ptr.clone(), false), false, None)))),
                    int_ptr.clone(),
                )
            }
        ]
    });
    let compound_lit_out_void_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNIInvokeInterface_")],
        vec![mk_fn(
            "compound_lit_escape_out_void",
            int_ptr.clone(),
            vec![("vm", c_java_vm_t())],
            Some(compound_lit_out_void_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "CompoundLiteral address-of out_void fails closed",
        lower_bundle_json_with_options(&compound_lit_out_void_json, &opts),
        "UnsupportedConstruct",
        "taking address of JNI out-parameter void*",
    );

    let guard_rec = json!({
        "id": "struct.Guard7",
        "name": "Guard7",
        "is_union": false,
        "size_bytes": 16,
        "align_bytes": 8,
        "fields": [
            {"name": "env_", "ty": c_jni_env_t(), "offset_bits": 0, "is_const": false},
            {"name": "tag_", "ty": i32_t(), "offset_bits": 64, "is_const": false}
        ]
    });
    let guard_t = rec_t("struct.Guard7");
    let ext_int_sink = mk_fn("ext_int_sink", void_t(), vec![("p", int_ptr.clone())], None, false);
    let compound_lit_raii_body = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "expr_stmt",
                "expr": {
                    "kind": "call",
                    "callee_symbol": "ext_int_sink",
                    "is_indirect": false,
                    "args": [addr_of(json!({
                        "kind": "member",
                        "base": {
                            "kind": "compound_literal",
                            "is_const": false,
                            "is_file_scope": false,
                            "init": {
                                "kind": "init_list",
                                "is_const": false,
                                "inits": [
                                    l2r(var_ref(0, c_jni_env_t(), true, Some(0))),
                                    int_lit(1, 32, true)
                                ],
                                "ty": guard_t,
                                "value_category": "prvalue"
                            },
                            "ty": guard_t,
                            "value_category": "lvalue"
                        },
                        "record_id": "struct.Guard7",
                        "field_name": "tag_",
                        "field_idx": 1,
                        "is_arrow": false,
                        "ty": i32_t(),
                        "value_category": "lvalue"
                    }))],
                    "ty": void_t(),
                    "value_category": "prvalue"
                }
            }
        ]
    });
    let compound_lit_raii_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), guard_rec],
        vec![
            mk_fn(
                "compound_lit_escape_raii",
                void_t(),
                vec![("env", c_jni_env_t())],
                Some(compound_lit_raii_body),
                false,
            ),
            ext_int_sink,
        ],
        json!({}),
    );
    assert_err(
        "CompoundLiteral address-of JNI RAII interior field fails closed",
        lower_bundle_json_with_options(&compound_lit_raii_json, &opts),
        "UnsupportedConstruct",
        "taking address of JNIEnv*/JavaVM*-holding RAII wrapper",
    );
}

#[test]
fn jni_out_void_loop_backedge_copy_and_label_param_escape_fail_closed() {
    let opts = LowerOptions { vtables: VtableLiftConfig::jni(), ..LowerOptions::default() };
    let void_ptr = ptr_t(void_t(), false);
    let get_env_call = jni_get_env_call_expr;
    // Pre-loop `GetEnv(&raw)` copied into `other` across a loop back-edge
    // MUST fail closed.
    let preloop_copy_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 10, "name": "raw", "is_const": false, "ty": void_ptr, "init": null},
            {"kind": "decl_stmt", "var_id": 11, "name": "other", "is_const": false, "ty": void_ptr, "init": cast_expr("null_to_pointer", int_lit(0, 32, true), void_ptr.clone())},
            {"kind": "expr_stmt", "expr": get_env_call(10, false, None)},
            {
                "kind": "while",
                "cond": {
                    "kind": "binary_op",
                    "op": "gt",
                    "lhs": l2r(var_ref(1, i32_t(), true, Some(1))),
                    "rhs": int_lit(0, 32, true),
                    "ty": bool_t(),
                    "value_category": "prvalue"
                },
                "body": {
                    "kind": "compound",
                    "stmts": [
                        {
                            "kind": "if",
                            "cond": {
                                "kind": "binary_op",
                                "op": "eq",
                                "lhs": l2r(var_ref(1, i32_t(), true, Some(1))),
                                "rhs": int_lit(1, 32, true),
                                "ty": bool_t(),
                                "value_category": "prvalue"
                            },
                            "then_branch": {
                                "kind": "return",
                                "expr": l2r(var_ref(11, void_ptr.clone(), false, None))
                            },
                            "else_branch": null
                        },
                        {
                            "kind": "expr_stmt",
                            "expr": {
                                "kind": "binary_op",
                                "op": "assign",
                                "lhs": var_ref(11, void_ptr.clone(), false, None),
                                "rhs": l2r(var_ref(10, void_ptr.clone(), false, None)),
                                "ty": void_ptr,
                                "value_category": "prvalue"
                            }
                        },
                        {
                            "kind": "expr_stmt",
                            "expr": {
                                "kind": "binary_op",
                                "op": "assign",
                                "lhs": var_ref(1, i32_t(), true, Some(1)),
                                "rhs": int_lit(1, 32, true),
                                "ty": i32_t(),
                                "value_category": "prvalue"
                            }
                        }
                    ]
                }
            },
            {
                "kind": "return",
                "expr": cast_expr("null_to_pointer", int_lit(0, 32, true), void_ptr.clone())
            }
        ]
    });
    let preloop_copy_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNIInvokeInterface_")],
        vec![mk_fn(
            "preloop_copy_escape",
            void_ptr.clone(),
            vec![("vm", c_java_vm_t()), ("n", i32_t())],
            Some(preloop_copy_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "pre-loop GetEnv copied across loop back-edge fails closed",
        lower_bundle_json_with_options(&preloop_copy_json, &opts),
        "UnsupportedConstruct",
        "JNI out-parameter void*",
    );

    // 4. Backward `goto` to `Label` escaping a `void*` parameter MUST fail
    // closed even when the parameter has not yet been inserted into `var_map`.
    let label_param_body = json!({
        "kind": "compound",
        "stmts": [
            {
                "kind": "label",
                "label": "L",
                "sub": {
                    "kind": "if",
                    "cond": {
                        "kind": "binary_op",
                        "op": "ne",
                        "lhs": l2r(var_ref(2, i32_t(), true, Some(2))),
                        "rhs": int_lit(0, 32, true),
                        "ty": bool_t(),
                        "value_category": "prvalue"
                    },
                    "then_branch": {
                        "kind": "return",
                        "expr": l2r(var_ref(1, void_ptr.clone(), true, Some(1)))
                    },
                    "else_branch": null
                }
            },
            {"kind": "expr_stmt", "expr": get_env_call(1, true, Some(1))},
            {
                "kind": "expr_stmt",
                "expr": {
                    "kind": "binary_op",
                    "op": "assign",
                    "lhs": var_ref(2, i32_t(), true, Some(2)),
                    "rhs": int_lit(1, 32, true),
                    "ty": i32_t(),
                    "value_category": "prvalue"
                }
            },
            {"kind": "goto", "label": "L"}
        ]
    });
    let label_param_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNIInvokeInterface_")],
        vec![mk_fn(
            "label_param_escape",
            void_ptr.clone(),
            vec![("vm", c_java_vm_t()), ("p", void_ptr.clone()), ("flag", i32_t())],
            Some(label_param_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "backward goto to label escaping void* param fails closed",
        lower_bundle_json_with_options(&label_param_json, &opts),
        "UnsupportedConstruct",
        "JNI out-parameter void*",
    );
}

#[test]
fn jni_raii_external_subobject_dtor_fails_closed() {
    let opts = LowerOptions { vtables: VtableLiftConfig::jni(), ..LowerOptions::default() };
    // JNI RAII wrapper with an external subobject destructor MUST fail
    // closed during lowering and MUST NOT pass `raii_this_escaping_fns`.
    let helper_rec = json!({
        "id": "struct.SubObj",
        "name": "SubObj",
        "is_union": false,
        "is_trivially_copyable": false,
        "dtor_symbol": "_ZN6SubObjD1Ev",
        "size_bytes": 4,
        "align_bytes": 4,
        "fields": [{"name": "x", "ty": i32_t(), "offset_bits": 0, "is_const": false}]
    });
    let wrapper_rec = json!({
        "id": "struct.BadWrap",
        "name": "BadWrap",
        "is_union": false,
        "is_trivially_copyable": false,
        "dtor_symbol": "_ZN7BadWrapD1Ev",
        "size_bytes": 16,
        "align_bytes": 8,
        "fields": [
            {"name": "env_", "ty": c_jni_env_t(), "offset_bits": 0, "is_const": false},
            {"name": "sub_", "ty": rec_t("struct.SubObj"), "offset_bits": 64, "is_const": false}
        ]
    });
    let sub_dtor_ext = mk_fn(
        "_ZN6SubObjD1Ev",
        void_t(),
        vec![("this", ptr_t(rec_t("struct.SubObj"), false))],
        None,
        false,
    );
    let mut wrap_dtor = mk_fn(
        "_ZN7BadWrapD1Ev",
        void_t(),
        vec![("this", ptr_t(rec_t("struct.BadWrap"), false))],
        Some(json!({"kind": "compound", "stmts": []})),
        false,
    );
    wrap_dtor["method_kind"] = json!("dtor");
    wrap_dtor["params"][0]["is_this"] = json!(true);
    wrap_dtor["member_dtors"] = json!([
        {"record_id": "struct.BadWrap", "field_idx": 1, "dtor_symbol": "_ZN6SubObjD1Ev"}
    ]);
    let sub_dtor_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), helper_rec, wrapper_rec],
        vec![wrap_dtor, sub_dtor_ext],
        json!({}),
    );
    assert_err(
        "JNI RAII dtor with external subobject dtor fails closed",
        lower_bundle_json_with_options(&sub_dtor_json, &opts),
        "UnsupportedConstruct",
        "implicit subobject destructor `_ZN6SubObjD1Ev`",
    );
}

#[test]
fn vtable_slot_declared_param_tys_reject_restrict_and_preserve_const_ref() {
    let char_ptr = c_str_t();
    let restrict_char_ptr = json!({
        "kind": "ptr",
        "pointee": i8_t(),
        "is_const": true,
        "is_restrict": true,
        "may_alias": false
    });
    // Vtable slot with declared `restrict` param_ty MUST fail closed.
    let mut generic_cfg = VtableLiftConfig::default();
    generic_cfg.slots.insert(
        ("struct.Ops".to_owned(), "f".to_owned()),
        anneal_lower_cpp::vtable::VtableSlotRule {
            stub_name: "ops::f".to_owned(),
            is_variadic: false,
            allow_const_cstr: true,
            kind: anneal_lower_cpp::vtable::VtableSlotKind::Generic,
        },
    );
    let generic_opts = LowerOptions { vtables: generic_cfg, ..LowerOptions::default() };
    let restrict_slot_call = json!({
        "kind": "call",
        "is_indirect": true,
        "callee": l2r(var_ref(0, ptr_t(rec_t("struct.Ops"), false), true, Some(0))),
        "param_is_ref": [false],
        "returns_ref": false,
        "vtable_slot": {
            "record_id": "struct.Ops",
            "record_name": "Ops",
            "slot_name": "f",
            "field_idx": 0,
            "is_arrow": true,
            "base": l2r(var_ref(0, ptr_t(rec_t("struct.Ops"), false), true, Some(0))),
            "is_variadic": false,
            "fixed_param_count": 1,
            "param_tys": [restrict_char_ptr],
            "return_ty": i32_t()
        },
        "args": [l2r(var_ref(1, char_ptr.clone(), true, Some(1)))],
        "ty": i32_t(),
        "value_category": "prvalue"
    });
    let restrict_slot_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.Ops")],
        vec![mk_fn(
            "call_restrict_slot",
            i32_t(),
            vec![("ops", ptr_t(rec_t("struct.Ops"), false)), ("s", char_ptr.clone())],
            Some(
                json!({"kind": "compound", "stmts": [{"kind": "return", "expr": restrict_slot_call}]}),
            ),
            false,
        )],
        json!({}),
    );
    assert_err(
        "vtable slot with restrict param_ty fails closed",
        lower_bundle_json_with_options(&restrict_slot_json, &generic_opts),
        "UnsupportedConstruct",
        "restrict",
    );

    // 6b. Vtable slot with `const int &` (`may_alias: true`) preserves
    // `is_const` and `may_alias` on the lifted stub signature.
    let const_may_alias_ref = json!({
        "kind": "ref",
        "pointee": i32_t(),
        "is_const": true,
        "is_rvalue": false,
        "may_alias": true
    });
    let ref_slot_call = json!({
        "kind": "call",
        "is_indirect": true,
        "callee": l2r(var_ref(0, ptr_t(rec_t("struct.Ops"), false), true, Some(0))),
        "param_is_ref": [true],
        "returns_ref": true,
        "vtable_slot": {
            "record_id": "struct.Ops",
            "record_name": "Ops",
            "slot_name": "f",
            "field_idx": 0,
            "is_arrow": true,
            "base": l2r(var_ref(0, ptr_t(rec_t("struct.Ops"), false), true, Some(0))),
            "is_variadic": false,
            "fixed_param_count": 1,
            "param_tys": [const_may_alias_ref],
            "return_ty": const_may_alias_ref
        },
        "args": [var_ref(1, i32_t(), true, Some(1))],
        "ty": i32_t(),
        "value_category": "lvalue"
    });
    let ref_slot_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.Ops")],
        vec![mk_fn(
            "call_ref_slot",
            i32_t(),
            vec![("ops", ptr_t(rec_t("struct.Ops"), false)), ("x", i32_t())],
            Some(
                json!({"kind": "compound", "stmts": [{"kind": "return", "expr": l2r(ref_slot_call)}]}),
            ),
            false,
        )],
        json!({}),
    );
    let lowered_ref_slot = lower_bundle_json_with_options(&ref_slot_json, &generic_opts)
        .expect("const may_alias ref vtable slot should lower");
    let stub = lowered_ref_slot
        .bodies
        .iter()
        .find(|b| b.identity == "ops::f")
        .expect("lifted stub ops::f present");
    assert_eq!(stub.sig.params.len(), 2);
    assert_eq!(stub.sig.params[0].pointee(), Some(&Ty::Record("struct.Ops".into())));
    assert!(
        matches!(stub.sig.params[1], anneal_lower_cpp::ir::Ty::Ptr(_, true, false, true)),
        "expected const+may_alias ref param, got {:?}",
        stub.sig.params[1]
    );
    assert!(
        matches!(stub.sig.ret, anneal_lower_cpp::ir::Ty::Ptr(_, true, false, true)),
        "expected const+may_alias ref return, got {:?}",
        stub.sig.ret
    );
}

#[test]
fn jni_cstr_intermediate_casts_and_fused_out_param_outer_type_checked() {
    let opts = LowerOptions { vtables: VtableLiftConfig::jni(), ..LowerOptions::default() };
    let mut generic_cfg = VtableLiftConfig::default();
    generic_cfg.slots.insert(
        ("struct.Ops".to_owned(), "f".to_owned()),
        anneal_lower_cpp::vtable::VtableSlotRule {
            stub_name: "ops::f".to_owned(),
            is_variadic: false,
            allow_const_cstr: true,
            kind: anneal_lower_cpp::vtable::VtableSlotKind::Generic,
        },
    );
    let generic_opts = LowerOptions { vtables: generic_cfg, ..LowerOptions::default() };
    let void_ptr = ptr_t(void_t(), false);
    let int_ptr = ptr_t(i32_t(), false);
    let char_ptr = c_str_t();
    let restrict_char_ptr = json!({
        "kind": "ptr",
        "pointee": i8_t(),
        "is_const": true,
        "is_restrict": true,
        "may_alias": false
    });
    // `extract_const_cstr` validates intermediate cast types (`restrict`
    // and `JNIEnv*` casts fail closed).
    let bad_cstr_call = vtable_call_expr(VtableCallSpec {
        record_id: "struct.Ops",
        record_name: "Ops",
        slot_name: "f",
        is_arrow: true,
        base: l2r(var_ref(0, ptr_t(rec_t("struct.Ops"), false), true, Some(0))),
        args: vec![cast_expr(
            "pointer_cast",
            cast_expr(
                "pointer_cast",
                json!({
                    "kind": "string_lit",
                    "value": "s",
                    "is_valid_utf8": true,
                    "byte_len": 1,
                    "is_ascii": true,
                    "ty": {"kind": "array", "elem": i8_t(), "len": 2},
                    "value_category": "lvalue"
                }),
                restrict_char_ptr,
            ),
            char_ptr,
        )],
        ret_ty: i32_t(),
        is_variadic: false,
        fixed_param_count: 1,
    });
    let bad_cstr_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.Ops")],
        vec![mk_fn(
            "bad_cstr_cast",
            i32_t(),
            vec![("ops", ptr_t(rec_t("struct.Ops"), false))],
            Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": bad_cstr_call}]})),
            false,
        )],
        json!({}),
    );
    assert_err(
        "extract_const_cstr rejects intermediate restrict pointer cast",
        lower_bundle_json_with_options(&bad_cstr_json, &generic_opts),
        "UnsupportedConstruct",
        "restrict",
    );

    // 7b. Fused `GetEnv` out-parameter rejects mismatched outer pointer type
    // `(int *)&raw`.
    let bad_outer_out_body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "decl_stmt", "var_id": 10, "name": "raw", "is_const": false, "ty": void_ptr, "init": null},
            {
                "kind": "return",
                "expr": vtable_call_expr(VtableCallSpec {
                    record_id: "struct.JNIInvokeInterface_",
                    record_name: "JNIInvokeInterface_",
                    slot_name: "GetEnv",
                    is_arrow: true,
                    base: l2r(deref_expr(l2r(var_ref(0, c_java_vm_t(), true, Some(0))))),
                    args: vec![
                        l2r(var_ref(0, c_java_vm_t(), true, Some(0))),
                        cast_expr(
                            "pointer_cast",
                            addr_of(var_ref(10, void_ptr, false, None)),
                            int_ptr,
                        ),
                        int_lit(0x0001_0006, 32, true),
                    ],
                    ret_ty: i32_t(),
                    is_variadic: false,
                    fixed_param_count: 3,
                })
            }
        ]
    });
    let bad_outer_out_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNIInvokeInterface_")],
        vec![mk_fn(
            "bad_outer_get_env",
            i32_t(),
            vec![("vm", c_java_vm_t())],
            Some(bad_outer_out_body),
            false,
        )],
        json!({}),
    );
    assert_err(
        "GetEnv rejects mismatched outer out-param pointer type",
        lower_bundle_json_with_options(&bad_outer_out_json, &opts),
        "UnsupportedConstruct",
        "compatible out-parameter pointer type",
    );
}

#[test]
fn cxx_member_direct_variadic_jni_addr_of_guard_and_negative_cases() {
    let opts = LowerOptions { entry: None, vtables: VtableLiftConfig::jni() };
    let cxx_jni_env_rec = json!({
        "id": "struct._JNIEnv",
        "is_union": false,
        "is_cxx_record": true,
        "is_polymorphic": false,
        "is_trivially_copyable": true,
        "has_mutable": false,
        "has_address_dependent_ctor": false,
        "has_non_trivial_dtor": false,
        "size_bytes": 8,
        "align_bytes": 8,
        "fields": [{
            "name": "functions",
            "offset_bits": 0,
            "bit_width": null,
            "ty": ptr_t(rec_t("struct.JNINativeInterface_"), true),
            "is_const": false
        }]
    });
    let cxx_env_ptr = ptr_t(rec_t("struct._JNIEnv"), false);
    let env0 = var_ref(0, cxx_env_ptr.clone(), true, Some(0));
    let obj1 = var_ref(1, jobject_t(), true, Some(1));
    let mid2 = var_ref(2, jmethod_id_t(), true, Some(2));
    let call_sym = "_ZN7_JNIEnv13CallIntMethodEP8_jobjectP10_jmethodIDz";

    let mk_cxx_variadic_decl = |body: Option<Value>| {
        let mut decl = mk_fn(
            call_sym,
            i32_t(),
            vec![("this", cxx_env_ptr.clone()), ("obj", jobject_t()), ("mid", jmethod_id_t())],
            body,
            true,
        );
        decl["is_extern_c"] = json!(false);
        decl["method_kind"] = json!("method");
        decl["unmangled_name"] = json!("CallIntMethod");
        decl["qualified_name"] = json!("_JNIEnv::CallIntMethod");
        decl["params"][0]["is_this"] = json!(true);
        decl["params"][0]["is_const"] = json!(true);
        decl
    };

    // Positive: externalized C++
    // `_JNIEnv::CallIntMethod(jobject, jmethodID, ...)` via `implicit_object`
    // emits null guard + `AddrOf(Deref)` on complete `struct._JNIEnv`,
    // normalizes `abi_cxx=false` / `param_non_null=[]`, and promotes
    // `i16`/`bool` varargs to `i32`.
    let member_call = json!({
        "kind": "call",
        "callee_symbol": call_sym,
        "is_indirect": false,
        "is_variadic": true,
        "fixed_param_count": 3,
        "implicit_object": l2r(env0.clone()),
        "implicit_object_is_ptr": true,
        "args": [l2r(obj1.clone()), l2r(mid2.clone()), int_lit(7, 16, true), bool_lit(true)],
        "ty": i32_t(),
        "value_category": "prvalue"
    });
    let pos_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), cxx_jni_env_rec.clone()],
        vec![
            mk_fn(
                "call_cxx_direct_variadic",
                i32_t(),
                vec![("env", cxx_env_ptr.clone()), ("obj", jobject_t()), ("mid", jmethod_id_t())],
                Some(
                    json!({"kind": "compound", "stmts": [{"kind": "return", "expr": member_call.clone()}]}),
                ),
                false,
            ),
            mk_cxx_variadic_decl(None),
        ],
        json!({}),
    );
    let prog = lower_bundle_json_with_options(
        &pos_json,
        &LowerOptions {
            entry: Some("call_cxx_direct_variadic".into()),
            vtables: VtableLiftConfig::jni(),
        },
    )
    .expect("externalized C++ member direct-variadic JNI call lifts cleanly");
    let stub = prog
        .bodies
        .iter()
        .find(|b| b.identity == "jni::CallIntMethod_2__i32_i32")
        .expect("monomorphized jni::CallIntMethod_2__i32_i32 stub present");
    assert!(stub.is_external);
    assert!(!stub.sig.abi_cxx, "shared JNI stub normalizes abi_cxx to false");
    assert!(stub.sig.param_non_null.is_empty(), "shared JNI stub clears param_non_null");
    assert_eq!(stub.sig.params.len(), 5);
    assert_eq!(stub.sig.params[3], Ty::I32);
    assert_eq!(stub.sig.params[4], Ty::I32);
    assert!(
        prog.records.iter().any(|r| r.record_id == "struct._JNIEnv"),
        "complete struct._JNIEnv record included in prog.records for AddrOf(Deref)"
    );
    let caller = &prog.bodies[0];
    let has_null_guard = caller.blocks.iter().any(|blk| {
        matches!(&blk.term, Terminator::Branch(Expr::Binary(..), _, trap)
            if matches!(caller.blocks[*trap].term, Terminator::Unreachable))
    });
    assert!(has_null_guard, "expected explicit null-receiver trap branch");
    let has_addr_of_deref = caller.blocks.iter().any(|blk| {
        blk.stmts.iter().any(|s| {
            matches!(
                s,
                Stmt::Assign(
                    _,
                    _,
                    Expr::AddrOf(place, _)
                ) if place.projs.as_slice() == [anneal_lower_cpp::ir::Proj::Deref]
            )
        })
    });
    assert!(
        has_addr_of_deref,
        "expected AddrOf(Deref(local)) check on complete struct._JNIEnv* receiver"
    );

    // Negative 1: defined inline C++ variadic `_JNIEnv::CallIntMethod` (as in
    // un-externalized NDK/OpenJDK `jni.h`) fails closed.
    let def_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), cxx_jni_env_rec.clone()],
        vec![
            mk_fn(
                "call_defined_variadic",
                i32_t(),
                vec![("env", cxx_env_ptr.clone()), ("obj", jobject_t()), ("mid", jmethod_id_t())],
                Some(
                    json!({"kind": "compound", "stmts": [{"kind": "return", "expr": member_call.clone()}]}),
                ),
                false,
            ),
            mk_cxx_variadic_decl(Some(
                json!({"kind": "compound", "stmts": [{"kind": "return", "expr": int_lit(0, 32, true)}]}),
            )),
        ],
        json!({}),
    );
    assert_err(
        "defined inline variadic _JNIEnv::CallIntMethod fails closed",
        lower_bundle_json_with_options(&def_json, &opts),
        "UnsupportedConstruct",
        "call to defined variadic function",
    );

    // Negative 2: untracked local `JNIEnv*` receiver fails closed.
    let untracked_local = var_ref(99, cxx_env_ptr.clone(), false, None);
    let untracked_recv_call = json!({
        "kind": "call",
        "callee_symbol": call_sym,
        "is_indirect": false,
        "is_variadic": true,
        "fixed_param_count": 3,
        "implicit_object": l2r(untracked_local),
        "implicit_object_is_ptr": true,
        "args": [l2r(obj1), l2r(mid2), int_lit(7, 32, true)],
        "ty": i32_t(),
        "value_category": "prvalue"
    });
    let untracked_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_"), cxx_jni_env_rec],
        vec![
            mk_fn(
                "call_untracked_variadic",
                i32_t(),
                vec![("env", cxx_env_ptr.clone()), ("obj", jobject_t()), ("mid", jmethod_id_t())],
                Some(json!({
                    "kind": "compound",
                    "stmts": [
                        {"kind": "decl_stmt", "var_id": 99, "name": "untracked", "ty": cxx_env_ptr, "is_const": false},
                        {"kind": "return", "expr": untracked_recv_call}
                    ]
                })),
                false,
            ),
            mk_cxx_variadic_decl(None),
        ],
        json!({}),
    );
    assert_err(
        "untracked JNIEnv* receiver on direct-variadic member call fails closed",
        lower_bundle_json_with_options(&untracked_json, &opts),
        "UnsupportedConstruct",
        "requires tracked JNIEnv* receiver",
    );
}

#[test]
fn lazy_get_distinguishes_static_vs_instance_and_hashes_metadata() {
    let env0 = var_ref(0, c_jni_env_t(), true, Some(0));
    let cls1 = var_ref(1, jclass_t(), true, Some(1));
    let mk_slot = |sym: &str| {
        addr_of(json!({
            "kind": "global_ref",
            "symbol": sym,
            "ty": jmethod_id_t(),
            "value_category": "lvalue"
        }))
    };

    let sym_static =
        "_ZN4base7android8MethodID7LazyGetILS1_4TypeE0EEEP10_jmethodIDP7_JNIEnvP7_jclassPKcS9_PS5_";
    let sym_instance =
        "_ZN4base7android8MethodID7LazyGetILS1_4TypeE1EEEP10_jmethodIDP7_JNIEnvP7_jclassPKcS9_PS5_";
    let sym_indeterminate =
        "_ZN4base7android8MethodID7LazyGetEP7_JNIEnvP7_jclassPKcS6_PP10_jmethodID";

    let mk_lazy_decl = |sym: &str, targs: Option<&str>| {
        let mut d = mk_fn(
            sym,
            jmethod_id_t(),
            vec![
                ("env", c_jni_env_t()),
                ("cls", jclass_t()),
                ("name", c_str_t()),
                ("sig", c_str_t()),
                ("slot", ptr_t(jmethod_id_t(), false)),
            ],
            None,
            false,
        );
        d["is_extern_c"] = json!(false);
        d["unmangled_name"] = json!("LazyGet");
        d["qualified_name"] = json!("base::android::MethodID::LazyGet");
        if let Some(t) = targs {
            d["template_args"] = json!(t);
        }
        d
    };
    let mk_lazy_call = |sym: &str, name: &str, desc: &str, slot: &str| {
        json!({
            "kind": "call",
            "callee_symbol": sym,
            "is_indirect": false,
            "args": [l2r(env0.clone()), l2r(cls1.clone()), string_lit(name), string_lit(desc), mk_slot(slot)],
            "ty": jmethod_id_t(),
            "value_category": "prvalue"
        })
    };

    // Positive: TYPE_STATIC (via template_args + mangling) vs TYPE_INSTANCE
    // (via mangling alone) produce distinct prefixes, and distinct (name, desc)
    // produce distinct 16-hex metadata hashes.
    let body = json!({
        "kind": "compound",
        "stmts": [
            {"kind": "expr_stmt", "expr": mk_lazy_call(sym_static, "foo", "(I)V", "g_static_mid")},
            {"kind": "expr_stmt", "expr": mk_lazy_call(sym_instance, "foo", "(I)V", "g_inst_mid_a")},
            {"kind": "return", "expr": mk_lazy_call(sym_instance, "bar", "(J)V", "g_inst_mid_b")}
        ]
    });
    let pos_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            mk_fn(
                "lazy_static_and_instance",
                jmethod_id_t(),
                vec![("env", c_jni_env_t()), ("cls", jclass_t())],
                Some(body),
                false,
            ),
            mk_lazy_decl(sym_static, Some("<base::android::MethodID::TYPE_STATIC>")),
            mk_lazy_decl(sym_instance, None),
        ],
        json!({}),
    );
    let prog = lower_bundle_json_with_options(
        &pos_json,
        &LowerOptions {
            entry: Some("lazy_static_and_instance".into()),
            vtables: VtableLiftConfig::jni(),
        },
    )
    .expect("static and instance templated LazyGet lift cleanly");
    let static_stub = prog
        .bodies
        .iter()
        .find(|b| b.identity.starts_with("jni::LazyGetStaticMethodID::g_static_mid::"))
        .expect("static stub present")
        .identity
        .clone();
    let inst_a = prog
        .bodies
        .iter()
        .find(|b| b.identity.starts_with("jni::LazyGetMethodID::g_inst_mid_a::"))
        .expect("instance stub a present")
        .identity
        .clone();
    let inst_b = prog
        .bodies
        .iter()
        .find(|b| b.identity.starts_with("jni::LazyGetMethodID::g_inst_mid_b::"))
        .expect("instance stub b present")
        .identity
        .clone();
    let hash_of = |s: &str| s.rsplit("::").next().unwrap().to_owned();
    assert_eq!(hash_of(&static_stub), hash_of(&inst_a), "same (name, desc) share hash");
    assert_ne!(hash_of(&inst_a), hash_of(&inst_b), "distinct (name, desc) get distinct hashes");

    // Negative 1: indeterminate templated LazyGet (no template_args and no
    // TypeE0/TypeE1 mangling) fails closed.
    let indet_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            mk_fn(
                "lazy_indet",
                jmethod_id_t(),
                vec![("env", c_jni_env_t()), ("cls", jclass_t())],
                Some(
                    json!({"kind": "compound", "stmts": [{"kind": "return", "expr": mk_lazy_call(sym_indeterminate, "foo", "(I)V", "g_indet")}]}),
                ),
                false,
            ),
            mk_lazy_decl(sym_indeterminate, None),
        ],
        json!({}),
    );
    assert_err(
        "indeterminate templated LazyGet fails closed",
        lower_bundle_json_with_options(
            &indet_json,
            &LowerOptions { entry: Some("lazy_indet".into()), vtables: VtableLiftConfig::jni() },
        ),
        "UnsupportedConstruct",
        "TYPE_STATIC vs TYPE_INSTANCE",
    );

    // Negative 2: reusing the same cache slot for TYPE_STATIC and TYPE_INSTANCE
    // fails closed even when (name, desc) match.
    let mix_slot_json = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            mk_fn(
                "lazy_mix_slot",
                jmethod_id_t(),
                vec![("env", c_jni_env_t()), ("cls", jclass_t())],
                Some(json!({
                    "kind": "compound",
                    "stmts": [
                        {"kind": "expr_stmt", "expr": mk_lazy_call(sym_static, "foo", "(I)V", "g_shared")},
                        {"kind": "return", "expr": mk_lazy_call(sym_instance, "foo", "(I)V", "g_shared")}
                    ]
                })),
                false,
            ),
            mk_lazy_decl(sym_static, Some("<base::android::MethodID::TYPE_STATIC>")),
            mk_lazy_decl(sym_instance, Some("<base::android::MethodID::TYPE_INSTANCE>")),
        ],
        json!({}),
    );
    assert_err(
        "mixing TYPE_STATIC and TYPE_INSTANCE on same cache slot fails closed",
        lower_bundle_json_with_options(
            &mix_slot_json,
            &LowerOptions { entry: Some("lazy_mix_slot".into()), vtables: VtableLiftConfig::jni() },
        ),
        "UnsupportedConstruct",
        "conflicting lookup metadata",
    );
}

#[test]
fn jni_wrapper_records_reject_generic_rules_and_slot_param_mismatch_fails_closed() {
    // 1. Generic vtable rules targeting JNIEnv_/JavaVM_ wrapper records must
    // fail closed via builder, CLI, and lowering entry.
    for rec in [
        "struct._JNIEnv",
        "struct.JNIEnv_",
        "struct._JavaVM",
        "struct.JavaVM_",
        "_JNIEnv",
        "JNIEnv_",
        "_JavaVM",
        "JavaVM_",
    ] {
        let cfg = VtableLiftConfig::default().with_slot(rec, "slot", "bad::slot");
        assert!(
            !cfg.invalid_rules.is_empty(),
            "builder must reject generic slot on JNI wrapper `{rec}`"
        );
        let mut cli_cfg = VtableLiftConfig::default();
        assert!(
            cli_cfg.add_cli_slot(&format!("{rec}:slot=bad::slot"), false).is_err(),
            "CLI must reject generic slot on JNI wrapper `{rec}`"
        );
    }

    // 2. Fixed (non-vararg) vtable argument whose lowered type disagrees with
    // `slot.param_tys[i]` must fail closed via `expect_same`.
    let ops_ptr = ptr_t(rec_t("struct.Ops"), false);
    let mismatched_call = json!({
        "kind": "call",
        "callee_symbol": null,
        "is_indirect": true,
        "vtable_slot": {
            "record_id": "struct.Ops",
            "record_name": "Ops",
            "slot_name": "f",
            "field_idx": 0,
            "is_arrow": true,
            "base": l2r(var_ref(0, ops_ptr.clone(), true, Some(0))),
            "is_variadic": false,
            "fixed_param_count": 1,
            "param_tys": [i64_t()],
            "return_ty": i32_t()
        },
        "args": [int_lit(7, 32, true)],
        "ty": i32_t(),
        "value_category": "prvalue"
    });
    let bad_json = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.Ops")],
        vec![mk_fn(
            "bad_arg_ty",
            i32_t(),
            vec![("ops", ops_ptr)],
            Some(
                json!({"kind": "compound", "stmts": [{"kind": "return", "expr": mismatched_call}]}),
            ),
            false,
        )],
        json!({}),
    );
    let opts = LowerOptions {
        entry: Some("bad_arg_ty".into()),
        vtables: VtableLiftConfig::default().with_slot("struct.Ops", "f", "Ops::f"),
    };
    assert_err(
        "fixed vtable call argument type mismatch fails closed",
        lower_bundle_json_with_options(&bad_json, &opts),
        "Malformed",
        "vtable call argument",
    );
}

#[test]
fn gate2_r1_no_pointer_cast_peeling_and_non_arrow_const_vtable_base_preserves_qualifiers() {
    // 1. Intermediate `PointerCast` on `const char *` string literal
    // (`(const char *)(const int *)"foo"`) must NOT be silently peeled by
    // `extract_const_cstr` in `LazyGet` (fails closed instead of erasing cast
    // UB / incomplete-record guards).
    let env_ptr = c_jni_env_t();
    let jclass_ptr = jclass_t();
    let jmid_ptr = jmethod_id_t();
    let cchar_ptr = c_str_t();
    let cint_ptr = ptr_t(i32_t(), true);
    let cast_cstr = json!({
        "kind": "cast",
        "cast_kind": "pointer_cast",
        "sub": {
            "kind": "cast",
            "cast_kind": "pointer_cast",
            "sub": string_lit("foo"),
            "ty": cint_ptr,
            "value_category": "prvalue"
        },
        "ty": cchar_ptr,
        "value_category": "prvalue"
    });
    let lazy_decl = mk_fn(
        "LazyGetMethodID",
        jmid_ptr.clone(),
        vec![
            ("env", env_ptr.clone()),
            ("cls", jclass_ptr.clone()),
            ("name", cchar_ptr.clone()),
            ("sig", cchar_ptr.clone()),
            ("slot", ptr_t(jmid_ptr.clone(), false)),
        ],
        None,
        false,
    );
    let g_slot = json!({
        "kind": "global_ref",
        "symbol": "g_mid",
        "ty": jmid_ptr.clone(),
        "value_category": "lvalue"
    });
    let lazy_call = json!({
        "kind": "call",
        "callee_symbol": "LazyGetMethodID",
        "is_indirect": false,
        "args": [
            l2r(var_ref(0, env_ptr.clone(), true, Some(0))),
            l2r(var_ref(1, jclass_ptr.clone(), true, Some(1))),
            cast_cstr,
            string_lit("()V"),
            addr_of(g_slot.clone()),
        ],
        "ty": jmid_ptr.clone(),
        "value_category": "prvalue"
    });
    let bad_cast_bundle = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            lazy_decl,
            mk_fn(
                "entry_bad_cast",
                jmid_ptr.clone(),
                vec![("env", env_ptr.clone()), ("cls", jclass_ptr.clone())],
                Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": lazy_call}]})),
                false,
            ),
        ],
        json!({
            "globals": [{
                "symbol": "g_mid",
                "ty": jmid_ptr,
                "is_const": false,
                "is_thread_local": false,
                "init_kind": "zero"
            }]
        }),
    );
    let lazy_opts =
        LowerOptions { entry: Some("entry_bad_cast".into()), vtables: VtableLiftConfig::jni() };
    assert_err(
        "PointerCast on LazyGet string literal must not be silently peeled",
        lower_bundle_json_with_options(&bad_cast_bundle, &lazy_opts),
        "UnsupportedConstruct",
        "constant UTF-8",
    );

    // 1b. Intermediate `PointerCast` through an incomplete record on a
    // `LazyGet` cache slot (`(void *)(const struct Incomplete *)&g_mid`) must
    // fail closed (only direct widening to `void*` is permitted).
    let void_ptr = ptr_t(void_t(), false);
    let incomplete_slot_cast = cast_expr(
        "bit_cast",
        cast_expr(
            "pointer_cast",
            addr_of(g_slot),
            ptr_t(incomplete_rec_t("struct.Incomplete"), true),
        ),
        void_ptr,
    );
    let lazy_void_decl = mk_fn(
        "LazyGetMethodID",
        jmethod_id_t(),
        vec![
            ("env", c_jni_env_t()),
            ("cls", jclass_t()),
            ("name", c_str_t()),
            ("sig", c_str_t()),
            ("slot", ptr_t(void_t(), false)),
        ],
        None,
        false,
    );
    let lazy_bad_slot_call = json!({
        "kind": "call",
        "callee_symbol": "LazyGetMethodID",
        "is_indirect": false,
        "args": [
            l2r(var_ref(0, c_jni_env_t(), true, Some(0))),
            l2r(var_ref(1, jclass_t(), true, Some(1))),
            string_lit("foo"),
            string_lit("()V"),
            incomplete_slot_cast,
        ],
        "ty": jmethod_id_t(),
        "value_category": "prvalue"
    });
    let bad_slot_bundle = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.JNINativeInterface_")],
        vec![
            lazy_void_decl,
            mk_fn(
                "entry_bad_slot",
                jmethod_id_t(),
                vec![("env", c_jni_env_t()), ("cls", jclass_t())],
                Some(
                    json!({"kind": "compound", "stmts": [{"kind": "return", "expr": lazy_bad_slot_call}]}),
                ),
                false,
            ),
        ],
        json!({
            "globals": [{
                "symbol": "g_mid",
                "ty": jmethod_id_t(),
                "is_const": false,
                "is_thread_local": false,
                "init_kind": "zero"
            }]
        }),
    );
    let bad_slot_opts =
        LowerOptions { entry: Some("entry_bad_slot".into()), vtables: VtableLiftConfig::jni() };
    assert_err(
        "intermediate incomplete-record cast on LazyGet slot must fail closed",
        lower_bundle_json_with_options(&bad_slot_bundle, &bad_slot_opts),
        "UnsupportedConstruct",
        "static cache slot",
    );

    // 2. Non-arrow vtable call whose lowered base place ends in `Proj::Deref`
    // of a `const Ops *` (e.g. `const Ops &get_ops(); get_ops().f(7);` or
    // `(0, *const_ops_ptr).f(7)`) must preserve `is_const: true` on the
    // `ReadPlace` and stub parameter type so `Trusted.CppSemantics` never
    // faults on `CppTy.beq` mismatch and arrow vs non-arrow calls agree.
    let const_ops_ptr = ptr_t(rec_t("struct.Ops"), true);
    let const_ops_ref = json!({
        "kind": "ref",
        "pointee": rec_t("struct.Ops"),
        "is_const": true,
        "is_rvalue": false
    });
    let get_ops_decl = mk_fn("get_ops", const_ops_ref, vec![], None, false);
    let get_ops_call = json!({
        "kind": "call",
        "callee_symbol": "get_ops",
        "is_indirect": false,
        "returns_ref": true,
        "args": [],
        "ty": rec_t("struct.Ops"),
        "value_category": "lvalue"
    });
    let non_arrow_call = json!({
        "kind": "call",
        "callee_symbol": null,
        "is_indirect": true,
        "vtable_slot": {
            "record_id": "struct.Ops",
            "record_name": "Ops",
            "slot_name": "f",
            "field_idx": 0,
            "is_arrow": false,
            "base": get_ops_call,
            "is_variadic": false,
            "fixed_param_count": 1,
            "param_tys": [i32_t()],
            "return_ty": i32_t()
        },
        "args": [int_lit(7, 32, true)],
        "ty": i32_t(),
        "value_category": "prvalue"
    });
    let arrow_call = json!({
        "kind": "call",
        "callee_symbol": null,
        "is_indirect": true,
        "vtable_slot": {
            "record_id": "struct.Ops",
            "record_name": "Ops",
            "slot_name": "f",
            "field_idx": 0,
            "is_arrow": true,
            "base": l2r(var_ref(0, const_ops_ptr.clone(), true, Some(0))),
            "is_variadic": false,
            "fixed_param_count": 1,
            "param_tys": [i32_t()],
            "return_ty": i32_t()
        },
        "args": [int_lit(9, 32, true)],
        "ty": i32_t(),
        "value_category": "prvalue"
    });
    let const_ref_bundle = mk_bundle(
        true,
        vec![opaque_vtable_record("struct.Ops")],
        vec![
            get_ops_decl,
            mk_fn(
                "entry_const_vtable",
                i32_t(),
                vec![("ops", const_ops_ptr)],
                Some(json!({
                    "kind": "compound",
                    "stmts": [
                        {"kind": "expr_stmt", "expr": non_arrow_call},
                        {"kind": "return", "expr": arrow_call}
                    ]
                })),
                false,
            ),
        ],
        json!({}),
    );
    let const_opts = LowerOptions {
        entry: Some("entry_const_vtable".into()),
        vtables: VtableLiftConfig::default().with_slot("struct.Ops", "f", "Ops::f"),
    };
    let prog = lower_bundle_json_with_options(&const_ref_bundle, &const_opts)
        .expect("non-arrow const ref vtable call and arrow const ptr call must agree on is_const");
    let stub = prog.bodies.iter().find(|b| b.identity == "Ops::f").expect("Ops::f stub");
    assert!(
        matches!(stub.sig.params.first(), Some(Ty::Ptr(_, true, _, _))),
        "expected const table ptr param 0 on Ops::f stub, got {:?}",
        stub.sig.params
    );

    // 3. Mismatched `vtable_slot.return_ty` vs call expression `e.ty` must
    // fail closed with `Malformed` (both non-ref and ref returns).
    let mismatched_ret_call = json!({
        "kind": "call",
        "callee_symbol": null,
        "is_indirect": true,
        "vtable_slot": {
            "record_id": "struct.Ops",
            "record_name": "Ops",
            "slot_name": "f",
            "field_idx": 0,
            "is_arrow": true,
            "base": l2r(var_ref(0, ptr_t(rec_t("struct.Ops"), false), true, Some(0))),
            "is_variadic": false,
            "fixed_param_count": 1,
            "param_tys": [i32_t()],
            "return_ty": i64_t()
        },
        "args": [int_lit(7, 32, true)],
        "ty": i32_t(),
        "value_category": "prvalue"
    });
    let mismatched_ret_bundle = mk_bundle(
        false,
        vec![opaque_vtable_record("struct.Ops")],
        vec![mk_fn(
            "bad_ret_ty",
            i32_t(),
            vec![("ops", ptr_t(rec_t("struct.Ops"), false))],
            Some(
                json!({"kind": "compound", "stmts": [{"kind": "return", "expr": mismatched_ret_call}]}),
            ),
            false,
        )],
        json!({}),
    );
    assert_err(
        "vtable_slot.return_ty mismatch against call e.ty must fail closed",
        lower_bundle_json_with_options(
            &mismatched_ret_bundle,
            &LowerOptions {
                entry: Some("bad_ret_ty".into()),
                vtables: VtableLiftConfig::default().with_slot("struct.Ops", "f", "Ops::f"),
            },
        ),
        "Malformed",
        "disagrees with call expression type",
    );

    // 4. `RegisterNatives` lifting validates declared `vtable_slot.param_tys`
    // reference flags and argument type parity (failing closed with `Malformed`
    // on mismatch).
    let env_t = c_jni_env_t();
    let cls_t = ptr_t(void_t(), false);
    let methods_t = ptr_t(rec_t("struct.JNINativeMethod"), true);
    let make_rn_bundle = |param_tys: Value| {
        let env0 = var_ref(0, env_t.clone(), true, Some(0));
        let cls1 = var_ref(1, cls_t.clone(), true, Some(1));
        let methods_global = json!({
            "kind": "global_ref",
            "symbol": "kMethods",
            "ty": methods_t.clone(),
            "value_category": "prvalue"
        });
        let rn_call = json!({
            "kind": "call",
            "callee_symbol": null,
            "is_indirect": true,
            "vtable_slot": {
                "record_id": "struct.JNINativeInterface_",
                "record_name": "JNINativeInterface_",
                "slot_name": "RegisterNatives",
                "field_idx": 215,
                "is_arrow": true,
                "base": l2r(deref_expr(l2r(env0.clone()))),
                "is_variadic": false,
                "fixed_param_count": 4,
                "param_tys": param_tys,
                "return_ty": i32_t()
            },
            "args": [l2r(env0), l2r(cls1), methods_global, int_lit(1, 32, true)],
            "ty": i32_t(),
            "value_category": "prvalue"
        });
        mk_bundle(
            false,
            vec![
                opaque_vtable_record("struct.JNINativeInterface_"),
                opaque_vtable_record("struct.JNINativeMethod"),
            ],
            vec![mk_fn(
                "rn_entry",
                i32_t(),
                vec![("env", env_t.clone()), ("cls", cls_t.clone())],
                Some(json!({"kind": "compound", "stmts": [{"kind": "return", "expr": rn_call}]})),
                false,
            )],
            json!({
                "jni_native_methods": [{
                    "table_symbol": "kMethods",
                    "is_const": true,
                    "all_resolved": true,
                    "entries": [{"java_name": "f", "signature": "()V", "fn_symbol": "impl_f", "resolved": true}]
                }]
            }),
        )
    };
    let rn_bad_n_ty =
        make_rn_bundle(json!([env_t.clone(), cls_t.clone(), methods_t.clone(), i64_t()]));
    assert_err(
        "RegisterNatives param_tys width mismatch must fail closed",
        lower_bundle_json_with_options(
            &rn_bad_n_ty,
            &LowerOptions { entry: Some("rn_entry".into()), vtables: VtableLiftConfig::jni() },
        ),
        "Malformed",
        "JNI RegisterNatives argument 3",
    );
    let rn_bad_ref = make_rn_bundle(json!([
        env_t.clone(),
        cls_t.clone(),
        methods_t.clone(),
        {"kind": "ref", "pointee": i32_t(), "is_const": true, "is_rvalue": false}
    ]));
    assert_err(
        "RegisterNatives param_tys Ref mismatch must fail closed",
        lower_bundle_json_with_options(
            &rn_bad_ref,
            &LowerOptions { entry: Some("rn_entry".into()), vtables: VtableLiftConfig::jni() },
        ),
        "Malformed",
        "reference mismatch",
    );

    // 5. `tls_env_getters` rejects reserved internal stub prefixes
    // (`anneal.cstr.`, `anneal.global_load.`) and empty stub names both via
    // `with_tls_env_getter` and via direct `tls_env_getters` map mutation.
    let minimal_bundle = mk_bundle(
        false,
        vec![],
        vec![mk_fn(
            "noop",
            i32_t(),
            vec![],
            Some(
                json!({"kind": "compound", "stmts": [{"kind": "return", "expr": int_lit(0, 32, true)}]}),
            ),
            false,
        )],
        json!({}),
    );
    for bad_stub in ["anneal.global_load.g_env", "anneal.cstr.env", ""] {
        assert_err(
            "with_tls_env_getter must reject reserved/empty stub",
            lower_bundle_json_with_options(
                &minimal_bundle,
                &LowerOptions {
                    entry: Some("noop".into()),
                    vtables: VtableLiftConfig::jni().with_tls_env_getter("GetTlsEnv", bad_stub),
                },
            ),
            "UnsupportedConstruct",
            "tls_env_getter",
        );
        let mut direct_cfg = VtableLiftConfig::jni();
        direct_cfg.tls_env_getters.insert("GetTlsEnv".into(), bad_stub.into());
        assert_err(
            "direct tls_env_getters entry must reject reserved/empty stub",
            lower_bundle_json_with_options(
                &minimal_bundle,
                &LowerOptions { entry: Some("noop".into()), vtables: direct_cfg },
            ),
            "UnsupportedConstruct",
            "tls_env_getters",
        );
    }
}
