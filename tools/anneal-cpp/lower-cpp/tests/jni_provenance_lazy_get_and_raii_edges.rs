// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `LazyGet` template resolution and `JNIEnv*` / `JavaVM*` /
//! RAII provenance and confinement failure paths in `anneal_lower_cpp`.

#![forbid(unsafe_code)]

use anneal_lower_cpp::{
    lower_bundle_json_with_options, LazyGetKind, LowerError, LowerOptions, VtableLiftConfig,
};
use serde_json::{json, Value};

fn pr(mut v: Value) -> Value {
    v["value_category"] = json!("prvalue");
    v
}
fn ptr(pt: Value, c: bool) -> Value {
    json!({"kind": "ptr", "pointee": pt, "is_const": c, "is_restrict": false, "may_alias": false})
}
fn env_t() -> Value {
    ptr(ptr(json!({"kind": "record", "id": "struct.JNINativeInterface_"}), true), false)
}
fn vm_t() -> Value {
    ptr(ptr(json!({"kind": "record", "id": "struct.JNIInvokeInterface_"}), true), false)
}
fn cstr_t() -> Value {
    ptr(json!({"kind": "int", "bits": 8, "signed": true, "is_char_like": true}), true)
}
fn inc_ptr(id: &str) -> Value {
    ptr(json!({"kind": "record", "id": id, "is_incomplete": true}), false)
}
fn void_t() -> Value {
    json!({"kind": "void"})
}
fn i32_t() -> Value {
    json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false})
}
fn pv(id: u32, ty: Value) -> Value {
    json!({
        "kind": "var_ref", "var_id": id, "is_param": true,
        "param_idx": id, "ty": ty, "value_category": "lvalue"
    })
}
fn lv(id: u32, ty: Value) -> Value {
    json!({
        "kind": "var_ref", "var_id": id, "is_param": false,
        "param_idx": null, "ty": ty, "value_category": "lvalue"
    })
}
fn l2r(sub: Value) -> Value {
    let ty = sub["ty"].clone();
    pr(json!({"kind": "cast", "cast_kind": "lvalue_to_rvalue", "sub": sub, "ty": ty}))
}
fn pcast(sub: Value, ty: Value) -> Value {
    pr(json!({"kind": "cast", "cast_kind": "pointer_cast", "sub": sub, "ty": ty}))
}
fn null_ptr(ty: Value) -> Value {
    let np = pr(json!({"kind": "nullptr_lit", "ty": {"kind": "nullptr_t"}}));
    pr(json!({"kind": "cast", "cast_kind": "null_to_pointer", "sub": np, "ty": ty}))
}
fn addr_of(sub: Value) -> Value {
    let ty = ptr(sub["ty"].clone(), false);
    pr(json!({"kind": "unary_op", "op": "addr_of", "sub": sub, "ty": ty}))
}
fn deref(sub: Value) -> Value {
    let ty = sub["ty"]["pointee"].clone();
    json!({"kind": "unary_op", "op": "deref", "sub": sub, "ty": ty, "value_category": "lvalue"})
}
fn int_lit(val: i64) -> Value {
    let s = val.to_string();
    pr(json!({"kind": "int_lit", "value_str": s, "bits": 32, "signed": true, "ty": i32_t()}))
}
fn str_lit(s: &str) -> Value {
    pr(json!({
        "kind": "string_lit", "value": s, "is_valid_utf8": true,
        "byte_len": s.len(), "is_ascii": s.is_ascii(), "ty": cstr_t()
    }))
}
fn gref(sym: &str, ty: Value) -> Value {
    json!({"kind": "global_ref", "symbol": sym, "ty": ty, "value_category": "lvalue"})
}
fn call(sym: &str, args: Vec<Value>, ty: Value) -> Value {
    pr(json!({"kind": "call", "callee_symbol": sym, "is_indirect": false, "args": args, "ty": ty}))
}
fn ret_s(expr: Value) -> Value {
    json!({"kind": "return", "expr": expr})
}
fn expr_s(expr: Value) -> Value {
    json!({"kind": "expr_stmt", "expr": expr})
}
fn decl_s(id: u32, name: &str, ty: Value) -> Value {
    json!({"kind": "decl_stmt", "var_id": id, "name": name, "ty": ty, "is_const": false})
}
fn abi(ty: &Value) -> Value {
    match ty["kind"].as_str().unwrap() {
        "void" => json!({"kind": "ignore"}),
        "int" => json!({"kind": "direct_int", "bits": 32}),
        _ => json!({"kind": "direct_ptr"}),
    }
}
fn mk_fn(sym: &str, ret: Value, params: Vec<(&str, Value)>, stmts: Option<Vec<Value>>) -> Value {
    let pp: Vec<Value> = params.iter().map(|(_, t)| abi(t)).collect();
    let ps: Vec<Value> =
        params.into_iter().map(|(n, t)| json!({"name": n, "ty": t, "is_const": false})).collect();
    let aw = json!({"cc": "c", "return_passing": abi(&ret), "param_passing": pp});
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true,
        "is_definition": stmts.is_some(), "is_variadic": false, "return_ty": ret, "params": ps,
        "abi_witness": aw, "body_stmt": stmts.map(|s| json!({"kind": "compound", "stmts": s}))
    })
}
fn vtable_rec(id: &str) -> Value {
    let u = json!({"kind": "unsupported", "desc": "fn"});
    let f = json!({"name": "s", "offset_bits": 0, "ty": u, "is_const": false});
    json!({"id": id, "is_union": false, "size_bytes": 64, "align_bytes": 8, "fields": [f]})
}
fn bundle(cxx: bool, recs: Vec<Value>, fns: Vec<Value>) -> String {
    let lp = json!({
        "is_cplusplus": cxx, "lang_standard": if cxx { "c++20" } else { "c11" },
        "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
        "signed_overflow": "iso_ub", "exceptions_enabled": false,
        "fast_math": false, "little_endian": true
    });
    json!({
        "schema_version": 1, "tu_main_file": "t.cc",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": lp, "records": recs, "functions": fns
    })
    .to_string()
}

fn bad_opts(
    ctx: &str,
    cxx: bool,
    recs: Vec<Value>,
    fns: Vec<Value>,
    opts: &LowerOptions,
    needle: &str,
) {
    match lower_bundle_json_with_options(&bundle(cxx, recs, fns), opts) {
        Ok(_) => panic!("{ctx}: expected UnsupportedConstruct `{needle}`, got Ok"),
        Err(LowerError::UnsupportedConstruct { detail }) => {
            assert!(detail.contains(needle), "{ctx}: expected `{needle}`, got `{detail}`");
        }
        Err(other) => panic!("{ctx}: expected UnsupportedConstruct `{needle}`, got {other:?}"),
    }
}
fn bad(ctx: &str, cxx: bool, recs: Vec<Value>, fns: Vec<Value>, needle: &str) {
    let opts = LowerOptions { entry: Some("entry".into()), vtables: VtableLiftConfig::jni() };
    bad_opts(ctx, cxx, recs, fns, &opts, needle);
}
fn bad_ret(ctx: &str, recs: &[Value], ret: Value, ps: Vec<(&str, Value)>, e: Value, n: &str) {
    bad(ctx, true, recs.to_vec(), vec![mk_fn("entry", ret, ps, Some(vec![ret_s(e)]))], n);
}

fn lazy_ps(slot_pt: Value) -> Vec<(&'static str, Value)> {
    let (e, c, s) = (env_t(), inc_ptr("struct._jclass"), cstr_t());
    vec![("env", e), ("cls", c), ("name", s.clone()), ("sig", s), ("slot", ptr(slot_pt, false))]
}
fn lazy_decl(sym: &str, qual: &str, ret: Value, targs: Option<&str>) -> Value {
    let mut d = mk_fn(sym, ret.clone(), lazy_ps(ret), None);
    d["is_extern_c"] = json!(false);
    d["unmangled_name"] = json!("LazyGet");
    d["qualified_name"] = json!(qual);
    if let Some(t) = targs {
        d["template_args"] = json!(t);
    }
    d
}
fn lazy_args(name: Value, slot: Value) -> Vec<Value> {
    let (ev, cv) = (l2r(pv(0, env_t())), l2r(pv(1, inc_ptr("struct._jclass"))));
    vec![ev, cv, name, str_lit("()V"), slot]
}
fn lazy_entry(sym: &str, ret: Value, slot: &str) -> Value {
    let ps = vec![("env", env_t()), ("cls", inc_ptr("struct._jclass"))];
    let expr = call(sym, lazy_args(str_lit("m"), addr_of(gref(slot, ret.clone()))), ret.clone());
    mk_fn("entry", ret, ps, Some(vec![ret_s(expr)]))
}

#[test]
fn templated_lazy_get_kind_resolution_and_rejections() {
    let meth = "base::android::MethodID::LazyGet";
    let fld = "jni_zero::FieldID::LazyGet";
    let (jm, jf) = (inc_ptr("struct._jmethodID"), inc_ptr("struct._jfieldID"));
    let recs = vec![vtable_rec("struct.JNINativeInterface_")];
    let cases = [
        (meth, jm.clone(), "<TYPE_STATIC>", "jni::LazyGetStaticMethodID::"),
        (meth, jm.clone(), "<ns::TYPE_INSTANCE>", "jni::LazyGetMethodID::"),
        (meth, jm.clone(), "<(ns::Type)0>", "jni::LazyGetStaticMethodID::"),
        (meth, jm, "<(ns::Type)1>", "jni::LazyGetMethodID::"),
        (fld, jf.clone(), "<TYPE_STATIC>", "jni::LazyGetStaticFieldID::"),
        (fld, jf.clone(), "<ns::TYPE_INSTANCE>", "jni::LazyGetFieldID::"),
        (fld, jf.clone(), "<(ns::Type)0>", "jni::LazyGetStaticFieldID::"),
        (fld, jf.clone(), "<(ns::Type)1>", "jni::LazyGetFieldID::"),
    ];
    for (i, (qual, ret, targs, prefix)) in cases.iter().enumerate() {
        let sym = format!("_Z7LazyGet_{i}");
        let fns = vec![
            lazy_entry(&sym, ret.clone(), &format!("g_{i}")),
            lazy_decl(&sym, qual, ret.clone(), Some(targs)),
        ];
        let opts = LowerOptions { entry: Some("entry".into()), vtables: VtableLiftConfig::jni() };
        let prog =
            lower_bundle_json_with_options(&bundle(true, recs.clone(), fns), &opts).expect(targs);
        assert!(prog.bodies.iter().any(|b| b.identity.starts_with(prefix)));
    }

    let tm = Some(LazyGetKind::TemplatedMethodId);
    let plain = "_ZN8jni_zero7FieldID7LazyGetEv";
    let errs = [
        ("bad targs", "_Z3badv", meth, None, Some("<bogus>"), "unrecognized template_args"),
        ("ambig", "_ZN3foo7LazyGetIL4TypeE0EL4TypeE1EEEv", meth, tm, None, "ambiguous static"),
        ("disagree", "_ZN3foo7LazyGetIL4TypeE1EEEv", meth, tm, Some("<TYPE_STATIC>"), "disagrees"),
        ("indet", plain, fld, None, None, "TYPE_STATIC vs TYPE_INSTANCE"),
    ];
    for (ctx, sym, qual, kind, targs, needle) in errs {
        let mut vtables = VtableLiftConfig::jni();
        if let Some(k) = kind {
            vtables = vtables.with_lazy_get(sym, k);
        }
        let fns =
            vec![lazy_entry(sym, jf.clone(), "g_bad"), lazy_decl(sym, qual, jf.clone(), targs)];
        let opts = LowerOptions { entry: Some("entry".into()), vtables };
        bad_opts(ctx, true, recs.clone(), fns, &opts, needle);
    }
}

#[test]
fn lift_lazy_get_call_rejection_paths() {
    let recs = vec![vtable_rec("struct.JNINativeInterface_")];
    let (lg, jm, jc) = ("LazyGetMethodID", inc_ptr("struct._jmethodID"), inc_ptr("struct._jclass"));

    // 1. Defined helper, 2. dynamic name, 3. local slot, 4. JNIEnv* slot alias.
    let def_h = mk_fn(lg, jm.clone(), lazy_ps(jm.clone()), Some(vec![ret_s(null_ptr(jm.clone()))]));
    bad("defined", true, recs.clone(), vec![lazy_entry(lg, jm.clone(), "g_d"), def_h], "external");

    let dyn_ps = vec![("env", env_t()), ("cls", jc.clone()), ("s", cstr_t())];
    let dyn_args = lazy_args(l2r(pv(2, cstr_t())), addr_of(gref("g_y", jm.clone())));
    let dyn_e =
        mk_fn("entry", jm.clone(), dyn_ps, Some(vec![ret_s(call(lg, dyn_args, jm.clone()))]));
    let decl_std = mk_fn(lg, jm.clone(), lazy_ps(jm.clone()), None);
    bad("dynamic", false, recs.clone(), vec![dyn_e, decl_std.clone()], "constant UTF-8 name");

    let std_ps = vec![("env", env_t()), ("cls", jc)];
    let loc_c = call(lg, lazy_args(str_lit("m"), addr_of(lv(10, jm.clone()))), jm.clone());
    let loc_e = mk_fn(
        "entry",
        jm.clone(),
        std_ps.clone(),
        Some(vec![decl_s(10, "s", jm.clone()), ret_s(loc_c)]),
    );
    bad("local", false, recs.clone(), vec![loc_e, decl_std], "static cache slot");

    let es_c = call(lg, lazy_args(str_lit("m"), addr_of(gref("g_e", env_t()))), jm.clone());
    let es_e = mk_fn("entry", jm.clone(), std_ps, Some(vec![ret_s(es_c)]));
    bad("env slot", false, recs, vec![es_e, mk_fn(lg, jm, lazy_ps(env_t()), None)], "cannot alias");
}

#[test]
fn check_jni_ptr_cast_edges() {
    let (vp, epp) = (ptr(void_t(), false), ptr(env_t(), false));
    let recs = [vtable_rec("struct.JNINativeInterface_"), vtable_rec("struct.JNIInvokeInterface_")];
    let to_vm = pcast(l2r(pv(0, vp.clone())), vm_t());
    bad_ret("to JavaVM*", &recs, vm_t(), vec![("p", vp.clone())], to_vm, "cast to JavaVM*");
    let from_vm = pcast(l2r(pv(0, vm_t())), vp.clone());
    bad_ret("from JavaVM*", &recs, vp.clone(), vec![("v", vm_t())], from_vm, "from JavaVM*");
    let alias_e = pcast(l2r(pv(0, epp.clone())), ptr(vp.clone(), false));
    bad_ret("alias JNIEnv**", &recs, ptr(vp, false), vec![("e", epp)], alias_e, "aliasing");
}

#[test]
fn check_jni_addr_of_and_call_arg_edges() {
    let vp = ptr(void_t(), false);
    let wrap_f = json!({"name": "env", "ty": env_t(), "offset_bits": 0, "is_const": false});
    let wrap_rec = json!({
        "id": "struct.Wrap", "name": "Wrap", "is_union": false,
        "size_bytes": 8, "align_bytes": 8, "fields": [wrap_f]
    });
    let wt = json!({"kind": "record", "id": "struct.Wrap"});
    let wp = ptr(wt.clone(), false);
    let recs = vec![
        vtable_rec("struct.JNINativeInterface_"),
        vtable_rec("struct.JNIInvokeInterface_"),
        wrap_rec,
    ];

    let addr_cases = [
        ("&env", ptr(env_t(), false), vec![("e", env_t())], addr_of(pv(0, env_t())), "JNIEnv*"),
        ("&vm", ptr(vm_t(), false), vec![("v", vm_t())], addr_of(pv(0, vm_t())), "JavaVM*"),
        ("&raii", wp.clone(), vec![("w", wt.clone())], addr_of(pv(0, wt.clone())), "RAII wrapper"),
    ];
    for (ctx, ret, ps, expr, needle) in addr_cases {
        bad_ret(ctx, &recs, ret, ps, expr, needle);
    }

    let get_env = pr(json!({
        "kind": "call", "callee_symbol": null, "is_indirect": true,
        "vtable_slot": {
            "record_id": "struct.JNIInvokeInterface_", "record_name": "JNIInvokeInterface_",
            "slot_name": "GetEnv", "field_idx": 6, "is_arrow": true,
            "base": l2r(deref(l2r(pv(0, vm_t())))), "is_variadic": false,
            "fixed_param_count": 3, "return_ty": i32_t()
        },
        "args": [l2r(pv(0, vm_t())), addr_of(lv(10, vp.clone())), int_lit(0x10006)],
        "ty": i32_t()
    }));
    // `UserDefinedConversion` lvalue hits `retype_lvalue_place` ->
    // `check_jni_addr_of` without pre-scan marking `raw` aliased.
    let qual_lv = json!({
        "kind": "cast", "cast_kind": "user_defined_conversion",
        "sub": lv(10, vp.clone()), "ty": ptr(void_t(), true), "value_category": "lvalue"
    });
    let out_addr = mk_fn(
        "entry",
        ptr(void_t(), true),
        vec![("vm", vm_t())],
        Some(vec![decl_s(10, "raw", vp.clone()), expr_s(get_env.clone()), ret_s(l2r(qual_lv))]),
    );
    bad("&out_void", true, recs.clone(), vec![out_addr], "JNI out-parameter void*");

    let ret0 = ret_s(int_lit(0));
    let call_case = |ctx: &str, pt: Value, ps: Vec<(&str, Value)>, arg: Value, needle: &str| {
        let sink = mk_fn("s", void_t(), vec![("x", pt)], None);
        let stmts = vec![expr_s(call("s", vec![arg], void_t())), ret0.clone()];
        bad(ctx, true, recs.clone(), vec![sink, mk_fn("entry", i32_t(), ps, Some(stmts))], needle);
    };
    call_case("untracked vm", vm_t(), vec![], null_ptr(vm_t()), "untracked JavaVM*");
    call_case(
        "by-val",
        wt.clone(),
        vec![("w", wt.clone())],
        l2r(pv(0, wt)),
        "`struct.Wrap` by value",
    );
    call_case("Wrap* arg", wp.clone(), vec![("p", wp.clone())], l2r(pv(0, wp.clone())), "JNI RAII");

    let sink_void = mk_fn("s_void", void_t(), vec![("p", vp.clone())], None);
    let out_stmts = vec![
        decl_s(10, "raw", vp.clone()),
        expr_s(get_env),
        expr_s(call("s_void", vec![l2r(lv(10, vp))], void_t())),
        ret0.clone(),
    ];
    let out_fn = mk_fn("entry", i32_t(), vec![("vm", vm_t())], Some(out_stmts));
    bad(
        "out_void",
        false,
        recs.clone(),
        vec![sink_void, out_fn],
        "escaping JNI out-parameter void*",
    );

    let sink_ptr = mk_fn("s_ptr", void_t(), vec![("p", wp.clone())], None);
    let this_e = pr(json!({"kind": "cxx_this", "ty": wp.clone()}));
    let mut m = mk_fn(
        "_ZN4Wrap3badEv",
        i32_t(),
        vec![("this", wp)],
        Some(vec![expr_s(call("s_ptr", vec![this_e], void_t())), ret0]),
    );
    m["method_kind"] = json!("method");
    m["params"][0]["is_this"] = json!(true);
    let this_opts =
        LowerOptions { entry: Some("_ZN4Wrap3badEv".into()), vtables: VtableLiftConfig::jni() };
    bad_opts("escape this", true, recs, vec![sink_ptr, m], &this_opts, "RAII wrapper `this`");
}
