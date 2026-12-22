// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-lower-cpp` vtable builder/CLI guards,
//! `Ty::monomorph_key` and JNI pointer predicates, CLI `--lift-vtable-variadic`
//! handling, C-variadic default argument promotions, and incomplete-record
//! rejections.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_lower_common::digest;
use anneal_lower_cpp::{
    ir::{Expr, Sign, Terminator, Ty, Width},
    lower_bundle_json_to_lean_with_options, lower_bundle_json_with_options, DirectVariadicRule,
    LazyGetKind, LowerError, LowerOptions, VtableLiftConfig,
};
use serde_json::{json, Value};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);
impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir()
            .canonicalize()
            .unwrap()
            .join(format!("anneal-cpp-t1-{tag}-{}-{id}", std::process::id()));
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn void_t() -> Value {
    json!({"kind": "void"})
}
fn int_t(bits: u64, signed: bool, is_char_like: bool) -> Value {
    json!({"kind": "int", "bits": bits, "signed": signed, "is_char_like": is_char_like})
}
fn i32_t() -> Value {
    int_t(32, true, false)
}
fn ptr_t(pointee: Value, is_const: bool) -> Value {
    json!({"kind": "ptr", "pointee": pointee, "is_const": is_const,
           "is_restrict": false, "may_alias": false})
}
fn incomp_t(id: &str) -> Value {
    json!({"kind": "record", "id": id, "is_incomplete": true})
}
fn var_ref(id: u32, ty: Value, param_idx: Option<u32>) -> Value {
    json!({"kind": "var_ref", "var_id": id, "is_param": param_idx.is_some(),
           "param_idx": param_idx, "ty": ty, "value_category": "lvalue"})
}
fn l2r(sub: Value) -> Value {
    let ty = sub["ty"].clone();
    json!({"kind": "cast", "cast_kind": "lvalue_to_rvalue",
           "sub": sub, "ty": ty, "value_category": "prvalue"})
}
fn int_lit(val: i64, bits: u64, signed: bool) -> Value {
    json!({"kind": "int_lit", "value_str": val.to_string(), "bits": bits,
           "signed": signed, "ty": int_t(bits, signed, false), "value_category": "prvalue"})
}
fn bool_lit(val: bool) -> Value {
    json!({"kind": "bool_lit", "value": val, "ty": {"kind": "bool"}, "value_category": "prvalue"})
}
fn deref_expr(sub: Value, ty: Value) -> Value {
    json!({"kind": "unary_op", "op": "deref", "sub": sub, "ty": ty, "value_category": "lvalue"})
}
fn direct_call(sym: &str, args: Vec<Value>, ty: Value) -> Value {
    json!({"kind": "call", "callee_symbol": sym, "args": args,
           "is_indirect": false, "is_builtin": false, "ty": ty, "value_category": "prvalue"})
}
fn empty_body() -> Option<Value> {
    Some(json!({"kind": "compound", "stmts": []}))
}
fn ret_body(expr: Value) -> Option<Value> {
    Some(json!({"kind": "return", "expr": expr}))
}
fn abi_passing(ty: &Value) -> Value {
    match ty["kind"].as_str().unwrap() {
        "void" => json!({"kind": "ignore"}),
        "bool" => json!({"kind": "extend_int", "bits": 1}),
        "int" if ty["bits"].as_u64().unwrap() < 32 => {
            json!({"kind": "extend_int", "bits": ty["bits"]})
        }
        "int" => json!({"kind": "direct_int", "bits": ty["bits"]}),
        _ => json!({"kind": "direct_ptr"}),
    }
}
fn mk_fn(
    sym: &str,
    ret: Value,
    params: Vec<(&str, Value)>,
    body: Option<Value>,
    var: bool,
) -> Value {
    let pp: Vec<Value> = params.iter().map(|(_, t)| abi_passing(t)).collect();
    let ps: Vec<Value> =
        params.into_iter().map(|(n, t)| json!({"name": n, "ty": t, "is_const": false})).collect();
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true,
        "is_definition": body.is_some(), "is_variadic": var, "return_ty": ret, "params": ps,
        "abi_witness": {"cc": "c", "return_passing": abi_passing(&ret), "param_passing": pp},
        "body_stmt": body
    })
}
fn mk_bundle(cxx: bool, records: Vec<Value>, functions: Vec<Value>) -> String {
    json!({
        "schema_version": 1, "tu_main_file": if cxx { "sample.cc" } else { "sample.c" },
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": cxx, "lang_standard": if cxx { "c++20" } else { "c11" },
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "exceptions_enabled": false,
            "fast_math": false, "little_endian": true
        },
        "records": records, "functions": functions
    })
    .to_string()
}
fn c_fn(sym: &str, ret: Value, params: Vec<(&str, Value)>, body: Option<Value>) -> Value {
    mk_fn(sym, ret, params, body, false)
}
fn c_bundle(records: Vec<Value>, functions: Vec<Value>) -> String {
    mk_bundle(false, records, functions)
}
fn simple_rec(id: &str, field: &str, ty: Value, size: u64) -> Value {
    json!({"id": id, "is_union": false, "size_bytes": size, "align_bytes": size,
           "fields": [{"name": field, "offset_bits": 0, "bit_width": null,
                       "ty": ty, "is_const": false}]})
}
fn trivial_bundle() -> String {
    c_bundle(vec![], vec![c_fn("entry", void_t(), vec![], empty_body())])
}
fn assert_unsupported(bundle: &str, opts: &LowerOptions, needle: &str) {
    let err = lower_bundle_json_with_options(bundle, opts).unwrap_err();
    assert!(
        matches!(err, LowerError::UnsupportedConstruct { ref detail } if detail.contains(needle)),
        "expected UnsupportedConstruct containing `{needle}`, got {err:?}"
    );
}

#[test]
fn vtable_config_builders_cli_slots_and_reserved_name_guards() {
    use LazyGetKind as L;
    assert_eq!(L::MethodId.stub_prefix(), Some("jni::LazyGetMethodID::"));
    assert_eq!(L::StaticMethodId.stub_prefix(), Some("jni::LazyGetStaticMethodID::"));
    assert_eq!(L::FieldId.stub_prefix(), Some("jni::LazyGetFieldID::"));
    assert_eq!(L::StaticFieldId.stub_prefix(), Some("jni::LazyGetStaticFieldID::"));
    assert_eq!(L::TemplatedMethodId.stub_prefix(), None);
    assert_eq!(L::TemplatedFieldId.stub_prefix(), None);

    let mut cfg = VtableLiftConfig::default();
    assert!(!cfg.has_record("union.OpsU"));
    cfg.add_cli_slot("union.OpsU:dispatch", false).unwrap();
    cfg.add_cli_slot("BareOps:run", true).unwrap();
    assert!(cfg.has_record("union.OpsU"));
    assert_eq!(cfg.lookup_slot("union.OpsU", "dispatch").unwrap().stub_name, "OpsU::dispatch");
    assert_eq!(cfg.lookup_slot("BareOps", "run").unwrap().stub_name, "BareOps::run");
    assert!(cfg.lookup_slot("BareOps", "run").unwrap().is_variadic);
    for bad in ["struct.Ops:a::b", "struct.Ops:"] {
        assert!(cfg.add_cli_slot(bad, false).unwrap_err().contains("invalid record_id"));
    }

    let tb = trivial_bundle();
    let d = VtableLiftConfig::default;
    for bad_cfg in [
        d().with_slot("struct.Ops", "f", "jni::Bad"),
        d().with_slot("struct.Ops", "f", "anneal.cstr.bad"),
        d().with_slot("struct.Ops", "f", "anneal.global_load.bad"),
        d().with_variadic_slot("struct.Ops", "f", "anneal.cstr.bad"),
        d().with_variadic_slot("struct.Ops", "f", "anneal.global_load.bad"),
        d().with_direct_variadic("f", "anneal.cstr.bad"),
        d().with_direct_variadic("f", "jni::Bad"),
    ] {
        let o = LowerOptions { vtables: bad_cfg, ..LowerOptions::default() };
        assert!(!o.vtables.invalid_rules.is_empty());
        assert_unsupported(&tb, &o, "reserved stub name");
    }

    for sym in [
        "::_JNIEnv::CallIntMethod",
        "_ZNK7_JNIEnv3fooEv",
        "_ZN7JNIEnv_3fooEv",
        "_ZN7_JavaVM3fooEv",
        "_ZN7JavaVM_3fooEv",
        "_ZN19JNINativeInterface_3fooEv",
        "_ZN18JNINativeInterface3fooEv",
        "_ZN19JNIInvokeInterface_3fooEv",
        "_ZN18JNIInvokeInterface3fooEv",
    ] {
        let bad = d().with_direct_variadic(sym, "custom::stub");
        assert!(bad.invalid_rules.iter().any(|m| m.contains("JNI interface member")), "{sym}");
    }
    let empty_tls = VtableLiftConfig::jni().with_tls_env_getter("", "custom::env");
    assert!(empty_tls.invalid_rules.iter().any(|m| m.contains("empty symbol")));
}

#[test]
fn ir_ty_monomorph_key_and_jni_ptr_predicates() {
    assert_eq!(
        (Ty::Void.monomorph_key(), Ty::Bool.monomorph_key()),
        ("void".into(), "bool".into())
    );
    assert_eq!(Ty::Int(Width::W8, Sign::Signed, true).monomorph_key(), "i8c");
    assert_eq!(Ty::Int(Width::W8, Sign::Unsigned, true).monomorph_key(), "u8c");
    assert_eq!(Ty::Array(Box::new(Ty::U32), 4).monomorph_key(), "arr4_u32");
    assert_eq!(Ty::Ptr(Box::new(Ty::I32), true, true, true).monomorph_key(), "pcra_i32");
    assert_eq!(
        Ty::Record("struct.ns::Rec<1>".into()).monomorph_key(),
        "rec17_struct_2e_ns_3a__3a_Rec_3c_1_3e_"
    );

    let cchar = Ty::Ptr(Box::new(Ty::Int(Width::W8, Sign::Signed, true)), true, false, false);
    let mchar = Ty::Ptr(Box::new(Ty::Int(Width::W8, Sign::Signed, true)), false, false, false);
    let nonch = Ty::Ptr(Box::new(Ty::Int(Width::W8, Sign::Signed, false)), true, false, false);
    assert!(cchar.is_c_char_ptr() && !mchar.is_c_char_ptr() && !nonch.is_c_char_ptr());

    let p = |t: Ty| Ty::Ptr(Box::new(t), false, false, false);
    for r in ["struct._JNIEnv", "struct.JNIEnv_"] {
        assert!(p(Ty::Record(r.into())).is_jni_env_ptr());
    }
    assert!(p(p(Ty::Record("struct.JNINativeInterface".into()))).is_jni_env_ptr());
    assert!(!p(Ty::Record("struct._JavaVM".into())).is_jni_env_ptr());
    for r in ["struct._JavaVM", "struct.JavaVM_"] {
        assert!(p(Ty::Record(r.into())).is_java_vm_ptr());
    }
    assert!(p(p(Ty::Record("struct.JNIInvokeInterface_".into()))).is_java_vm_ptr());
    assert!(p(p(Ty::Record("struct.JNIInvokeInterface".into()))).is_java_vm_ptr());
    assert!(!p(Ty::Record("struct._JNIEnv".into())).is_java_vm_ptr());
}

#[test]
fn lean_emit_rejects_bad_namespace_and_cli_lifts_variadic_vtable() {
    let ns_err = lower_bundle_json_to_lean_with_options(
        &trivial_bundle(),
        &LowerOptions::default(),
        "bad-ns",
    );
    assert!(
        matches!(ns_err, Err(LowerError::Malformed { detail }) if detail.contains("Lean namespace"))
    );

    let ops_rec = simple_rec("struct.OpsV", "log", json!({"kind": "unsupported", "desc": "fn"}), 8);
    let ops_ptr = ptr_t(json!({"kind": "record", "id": "struct.OpsV"}), true);
    let call = json!({
        "kind": "call", "callee_symbol": null,
        "args": [int_lit(1, 32, true), bool_lit(true), int_lit(9, 16, false)],
        "is_indirect": true, "is_builtin": false,
        "vtable_slot": {
            "record_id": "struct.OpsV", "record_name": "OpsV", "slot_name": "log",
            "field_idx": 0, "is_arrow": true, "base": l2r(var_ref(10, ops_ptr.clone(), Some(0))),
            "is_variadic": true, "fixed_param_count": 1
        },
        "ty": void_t(), "value_category": "prvalue"
    });
    let body = Some(json!({
        "kind": "compound",
        "stmts": [{"kind": "expr_stmt", "expr": call}, {"kind": "return", "expr": null}]
    }));
    let bundle =
        c_bundle(vec![ops_rec], vec![c_fn("caller", void_t(), vec![("ops", ops_ptr)], body)]);

    let tmp = TempDir::new("cli");
    let (bpath, opath) = (tmp.0.join("bundle.json"), tmp.0.join("Out.lean"));
    fs::write(&bpath, &bundle).unwrap();
    let bin = env!("CARGO_BIN_EXE_anneal-lower-cpp");
    let ok = Command::new(bin)
        .args(["--lift-vtable-variadic", "struct.OpsV:log=ops::log_v", "--entry", "caller", "-o"])
        .arg(&opath)
        .arg(&bpath)
        .output()
        .unwrap();
    assert!(ok.status.success(), "stderr: {}", String::from_utf8_lossy(&ok.stderr));
    let lean = fs::read_to_string(&opath).unwrap();
    assert!(lean.contains("ops::log_v_2__i32_i32"), "{lean}");
    let sha = digest::sha256sum_line(lean.as_bytes(), "Out.lean");
    assert_eq!(fs::read_to_string(format!("{}.sha256", opath.display())).unwrap(), sha);

    for (flag, arg, needle) in [
        ("--lift-vtable", "missing_colon", "expected RECORD_ID:SLOT_NAME"),
        ("--lift-vtable-variadic", "struct.Ops:s=", "empty stub name"),
        ("--lift-vtable", "struct.JNINativeInterface_:GetVersion", "cannot register JNI interface"),
    ] {
        let bad = Command::new(bin).args([flag, arg]).arg(&bpath).output().unwrap();
        assert_eq!(bad.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&bad.stderr).contains(needle));
    }
}

#[test]
fn direct_variadic_promotions_and_failure_edges() {
    let args = vec![
        int_lit(6, 32, true),
        bool_lit(true),
        json!({"kind": "int_lit", "value_str": "-2", "bits": 8, "signed": true,
               "ty": int_t(8, true, true), "value_category": "prvalue"}),
        json!({"kind": "int_lit", "value_str": "200", "bits": 8, "signed": false,
               "ty": int_t(8, false, false), "value_category": "prvalue"}),
        int_lit(-300, 16, true),
        int_lit(400, 16, false),
        int_lit(99, 64, true),
    ];
    let vd = mk_fn("vsum", i32_t(), vec![("n", i32_t())], None, true);
    let caller = c_fn("caller", i32_t(), vec![], ret_body(direct_call("vsum", args, i32_t())));
    let mut opts = LowerOptions { entry: Some("caller".into()), ..LowerOptions::default() };
    opts.vtables = VtableLiftConfig::default().with_direct_variadic("vsum", "host::vsum");
    let prog =
        lower_bundle_json_with_options(&c_bundle(vec![], vec![vd.clone(), caller]), &opts).unwrap();
    let body = prog.bodies.iter().find(|b| b.identity == "caller").unwrap();
    let call_args = body
        .blocks
        .iter()
        .find_map(|b| match &b.term {
            Terminator::Call(s, a, ..) if s == "host::vsum_6__i32_i32_i32_i32_i32_i64" => Some(a),
            _ => None,
        })
        .expect("monomorphized stub call");
    let (a, b16, b32) = (call_args, Width::from_bits(16).unwrap(), Width::from_bits(32).unwrap());
    assert!(matches!(a[1], Expr::BoolToInt(w, Sign::Signed, _) if w == b32));
    assert!(matches!(a[2], Expr::IntCast(Width::W8, Sign::Signed, d, ..) if d == b32));
    assert!(matches!(a[3], Expr::IntCast(Width::W8, Sign::Unsigned, d, ..) if d == b32));
    assert!(matches!(a[4], Expr::IntCast(s, Sign::Signed, d, ..) if (s, d) == (b16, b32)));
    assert!(matches!(a[5], Expr::IntCast(s, Sign::Unsigned, d, ..) if (s, d) == (b16, b32)));

    let rec_ty = json!({"kind": "record", "id": "struct.Pair"});
    let rec_ptr = ptr_t(rec_ty.clone(), false);
    let rec_d = deref_expr(l2r(var_ref(1, rec_ptr.clone(), Some(0))), rec_ty);
    let rec_c = direct_call("vsum", vec![int_lit(1, 32, true), l2r(rec_d)], i32_t());
    let rec_fn = c_fn("caller", i32_t(), vec![("p", rec_ptr)], ret_body(rec_c));
    let pair = simple_rec("struct.Pair", "x", i32_t(), 4);
    assert_unsupported(&c_bundle(vec![pair], vec![vd.clone(), rec_fn]), &opts, "unsupported type");

    let def_v = mk_fn("vsum", i32_t(), vec![("n", i32_t())], ret_body(int_lit(0, 32, true)), true);
    let one_fn = c_fn(
        "caller",
        i32_t(),
        vec![],
        ret_body(direct_call("vsum", vec![int_lit(0, 32, true)], i32_t())),
    );
    assert_unsupported(&c_bundle(vec![], vec![def_v, one_fn.clone()]), &opts, "defined variadic");

    let few_fn = c_fn("caller", i32_t(), vec![], ret_body(direct_call("vsum", vec![], i32_t())));
    assert!(matches!(
        lower_bundle_json_with_options(&c_bundle(vec![], vec![vd.clone(), few_fn]), &opts),
        Err(LowerError::Malformed { detail }) if detail.contains("fewer than")
    ));

    let mut jni_opts = LowerOptions { entry: Some("caller".into()), ..LowerOptions::default() };
    jni_opts.vtables.jni_provenance = true;
    let r = DirectVariadicRule {
        stub_name: "custom::jni_v".into(),
        allow_const_cstr: false,
        requires_jni_env_arg0: true,
    };
    jni_opts.vtables.direct_variadics.insert("vsum".into(), r);
    assert_unsupported(&c_bundle(vec![], vec![vd, one_fn]), &jni_opts, "tracked JNIEnv* receiver");
}

#[test]
fn incomplete_record_array_ref_deref_and_ptr_add_rejections() {
    let op_ptr = ptr_t(incomp_t("struct.Opaque"), false);
    let def_opts = LowerOptions::default();
    let arr_ty = json!({"kind": "array", "elem": incomp_t("struct.Opaque"), "len": 2});
    let ref_ty = json!({"kind": "ref", "pointee": incomp_t("struct.Opaque"),
                        "is_const": true, "is_rvalue": false, "may_alias": false});
    let deref = deref_expr(l2r(var_ref(1, op_ptr.clone(), Some(0))), incomp_t("struct.Opaque"));
    let deref_b =
        Some(json!({"kind": "compound", "stmts": [{"kind": "expr_stmt", "expr": deref}]}));
    let add = json!({
        "kind": "binary_op", "op": "add", "lhs": l2r(var_ref(1, op_ptr.clone(), Some(0))),
        "rhs": int_lit(1, 64, true), "ty": op_ptr.clone(), "value_category": "prvalue"
    });
    for (cxx, ret, params, body, needle) in [
        (false, void_t(), vec![("a", ptr_t(arr_ty, false))], empty_body(), "value or reference"),
        (true, void_t(), vec![("r", ref_ty)], empty_body(), "value or reference"),
        (false, void_t(), vec![("p", op_ptr.clone())], deref_b, "value or reference"),
        (false, op_ptr.clone(), vec![("p", op_ptr)], ret_body(add), "requires a complete layout"),
    ] {
        let f = c_fn("f", ret, params, body);
        assert_unsupported(&mk_bundle(cxx, vec![], vec![f]), &def_opts, needle);
    }
}
