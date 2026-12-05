// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Positive and negative-control tests for generalized `RustAbi`,
//! `PanicStrategy`, `TargetOs`, and `anneal-ffi-check --jni`.

use crate::{
    check_ffi, check_jni, extract_rust_jni_exports_from_source, jni_long_symbol,
    jni_mangle_component, jni_short_symbol, parse_cpp_bundle, parse_jni_manifest_json,
    parse_jvm_field_descriptor, parse_jvm_method_descriptor, parse_rust_descriptor_json,
    parse_rust_jni_exports_json, verify_jni_inputs, Diagnostic, DiagnosticCode, JvmType,
    PanicStrategy, TargetOs, WarningCode,
};

fn has_code(diags: &[Diagnostic], code: DiagnosticCode) -> bool {
    diags.iter().any(|d| d.code == code)
}

#[test]
fn jni_spec_section_2_mangling_and_descriptors() {
    // `_` -> `_1`, `;` -> `_2`, `[` -> `_3`, `/` -> `_`, `$` -> `_00024`.
    assert_eq!(
        jni_mangle_component("com/example/Foo_Bar$Inner"),
        "com_example_Foo_1Bar_00024Inner"
    );
    assert_eq!(
        jni_short_symbol("com/example/Math", "native_add"),
        "Java_com_example_Math_native_1add"
    );
    assert_eq!(
        jni_long_symbol("com/example/Math", "compute", "(I[BLjava/lang/String;)Ljava/lang/Object;")
            .unwrap(),
        "Java_com_example_Math_compute__I_3BLjava_lang_String_2"
    );
    // BMP non-ASCII (`é` U+00E9) and supplementary Unicode (`😀` U+1F600 ->
    // UTF-16 surrogate pair 0xD83D 0xDE00).
    assert_eq!(jni_mangle_component("café"), "caf_000e9");
    assert_eq!(jni_mangle_component("a\u{1F600}b"), "a_0d83d_0de00b");

    // Valid field and method descriptors.
    assert_eq!(
        parse_jvm_field_descriptor("[[Ljava/lang/String;").unwrap(),
        JvmType::Array(Box::new(JvmType::Array(Box::new(JvmType::Object(
            "java/lang/String".to_owned()
        )))))
    );
    let md = parse_jvm_method_descriptor("(ZBCISJFDLjava/lang/String;[I)V").unwrap();
    assert_eq!(md.params.len(), 10);
    assert_eq!(md.return_ty, JvmType::Void);

    // Malformed descriptors fail closed.
    assert!(parse_jvm_method_descriptor("(V)V").is_err());
    assert!(parse_jvm_method_descriptor("(I)Iextra").is_err());
    assert!(parse_jvm_method_descriptor("(Ljava/lang/String)V").is_err());
    assert!(parse_jvm_field_descriptor("V").is_err());
}

#[test]
fn target_os_classifies_android_before_linux() {
    assert_eq!(TargetOs::from_triple("aarch64-linux-android"), TargetOs::Android);
    assert_eq!(TargetOs::from_triple("armv7-linux-androideabi"), TargetOs::Android);
    assert_eq!(TargetOs::from_triple("x86_64-linux-android"), TargetOs::Android);
    assert_eq!(TargetOs::from_triple("x86_64-unknown-linux-gnu"), TargetOs::Linux);
    assert_eq!(TargetOs::from_triple("aarch64-unknown-linux-musl"), TargetOs::Linux);
    assert!(matches!(TargetOs::from_triple("x86_64-pc-windows-msvc"), TargetOs::Other(_)));
}

#[test]
fn instance_receiver_jclass_mismatch_and_jboolean_bool_conflation_rejected() {
    // Simulates an instance native class with multiple instance methods where
    // the Rust exports erroneously declare `JClass` instead of `JObject` AND
    // use Rust `bool` instead of `jboolean`.
    let manifest_json = r#"{
      "schema_version": 1,
      "classes": [
        {
          "internal_name": "com/example/SensorBridge",
          "methods": [
            { "name": "nativeInit", "descriptor": "(J)V", "is_static": false, "is_native": true },
            { "name": "nativeOnReading", "descriptor": "(JZD)Z", "is_static": false, "is_native": true },
            { "name": "nativeVersion", "descriptor": "()I", "is_static": true, "is_native": true }
          ],
          "fields": []
        }
      ],
      "native_methods": [
        {
          "class_internal_name": "com/example/SensorBridge",
          "method_name": "nativeInit",
          "jvm_descriptor": "(J)V",
          "is_static": false,
          "is_overloaded": false,
          "jni_short_symbol": "Java_com_example_SensorBridge_nativeInit",
          "jni_long_symbol": "Java_com_example_SensorBridge_nativeInit__J"
        },
        {
          "class_internal_name": "com/example/SensorBridge",
          "method_name": "nativeOnReading",
          "jvm_descriptor": "(JZD)Z",
          "is_static": false,
          "is_overloaded": false,
          "jni_short_symbol": "Java_com_example_SensorBridge_nativeOnReading",
          "jni_long_symbol": "Java_com_example_SensorBridge_nativeOnReading__JZD"
        },
        {
          "class_internal_name": "com/example/SensorBridge",
          "method_name": "nativeVersion",
          "jvm_descriptor": "()I",
          "is_static": true,
          "is_overloaded": false,
          "jni_short_symbol": "Java_com_example_SensorBridge_nativeVersion",
          "jni_long_symbol": "Java_com_example_SensorBridge_nativeVersion__"
        }
      ]
    }"#;

    let rust_bad_json = r#"{
      "schema_version": 1,
      "target_triple": "aarch64-linux-android",
      "panic_strategy": "immediate-abort",
      "exports": [
        {
          "rust_name": "Java_com_example_SensorBridge_nativeInit",
          "abi": "system",
          "env_param": "EnvUnowned",
          "receiver_param": "JClass",
          "params": [ { "name": "handle", "ty": "jlong" } ],
          "return_ty": "void",
          "panic_analysis": { "guard": "with_env", "has_reachable_panic": false }
        },
        {
          "rust_name": "Java_com_example_SensorBridge_nativeOnReading",
          "abi": "system",
          "env_param": "EnvUnowned",
          "receiver_param": "JObject",
          "params": [
            { "name": "handle", "ty": "jlong" },
            { "name": "valid", "ty": "bool" },
            { "name": "value", "ty": "jdouble" }
          ],
          "return_ty": "bool",
          "panic_analysis": { "guard": "with_env", "has_reachable_panic": false }
        },
        {
          "rust_name": "Java_com_example_SensorBridge_nativeVersion",
          "abi": "system",
          "env_param": "EnvUnowned",
          "receiver_param": "JObject",
          "params": [],
          "return_ty": "jint",
          "panic_analysis": { "guard": "none", "has_reachable_panic": false }
        }
      ]
    }"#;

    let outcome = verify_jni_inputs(manifest_json, Some(rust_bad_json), None, None).unwrap();
    assert!(!outcome.report.ok);
    let recv_errs = outcome
        .report
        .diagnostics
        .iter()
        .filter(|d| d.code == DiagnosticCode::JniReceiverMismatch)
        .count();
    assert_eq!(recv_errs, 2, "must catch both instance->JClass and static->JObject mismatches");
    let bool_errs = outcome
        .report
        .diagnostics
        .iter()
        .filter(|d| d.code == DiagnosticCode::BoolU8Conflation)
        .count();
    assert_eq!(bool_errs, 2, "must catch Rust `bool` in both param and return positions");
}

#[test]
fn panic_strategy_unwind_vs_immediate_abort_and_with_env_no_catch() {
    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [],
          "native_methods": [
            {
              "class_internal_name": "com/example/Bridge",
              "method_name": "compute",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_Bridge_compute",
              "jni_long_symbol": "Java_com_example_Bridge_compute__I"
            }
          ]
        }"#,
    )
    .unwrap();

    // Case 1 (Linux `-Cpanic=unwind`): `with_env_no_catch` MUST fail closed.
    let src_no_catch = r#"
        #[no_mangle]
        pub extern "system" fn Java_com_example_Bridge_compute(
            env: jni::EnvUnowned<'_>,
            _cls: jni::objects::JClass<'_>,
            x: jni::sys::jint,
        ) -> jni::sys::jint {
            env.with_env_no_catch(|_| Ok(x)).resolve()
        }
    "#;
    let exp_no_catch = extract_rust_jni_exports_from_source(
        src_no_catch,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    let out_no_catch = check_jni(&manifest, Some(&exp_no_catch), None);
    assert!(!out_no_catch.report.ok);
    assert!(has_code(&out_no_catch.report.diagnostics, DiagnosticCode::NonCatchingPanicGuard));

    // Case 2 (Linux `-Cpanic=unwind`): unguarded export fails with
    // `MissingPanicGuard`.
    let src_unguarded = r#"
        #[no_mangle]
        pub extern "system" fn Java_com_example_Bridge_compute(
            _env: jni::EnvUnowned<'_>,
            _cls: jni::objects::JClass<'_>,
            x: jni::sys::jint,
        ) -> jni::sys::jint {
            x.checked_add(1).unwrap()
        }
    "#;
    let exp_unguarded = extract_rust_jni_exports_from_source(
        src_unguarded,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    let out_unguarded = check_jni(&manifest, Some(&exp_unguarded), None);
    assert!(!out_unguarded.report.ok);
    assert!(has_code(&out_unguarded.report.diagnostics, DiagnosticCode::MissingPanicGuard));

    // Case 3 (Linux `-Cpanic=unwind`): `with_env` wrapping a `.unwrap()`
    // inside the guard passes, while a `.unwrap()` BEFORE `with_env` fails.
    let src_guarded_ok = r#"
        #[no_mangle]
        pub extern "system" fn Java_com_example_Bridge_compute(
            env: jni::EnvUnowned<'_>,
            _cls: jni::objects::JClass<'_>,
            x: jni::sys::jint,
        ) -> jni::sys::jint {
            env.with_env(|_| Ok(x.checked_add(1).unwrap())).resolve()
        }
    "#;
    let exp_guarded_unwind = extract_rust_jni_exports_from_source(
        src_guarded_ok,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    let out_guarded_unwind = check_jni(&manifest, Some(&exp_guarded_unwind), None);
    assert!(out_guarded_unwind.report.ok, "{:?}", out_guarded_unwind.report.diagnostics);

    let src_outside_guard = r#"
        #[no_mangle]
        pub extern "system" fn Java_com_example_Bridge_compute(
            env: jni::EnvUnowned<'_>,
            _cls: jni::objects::JClass<'_>,
            x: jni::sys::jint,
        ) -> jni::sys::jint {
            let y = x.checked_add(1).unwrap();
            env.with_env(|_| Ok(y)).resolve()
        }
    "#;
    let exp_outside = extract_rust_jni_exports_from_source(
        src_outside_guard,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    let out_outside = check_jni(&manifest, Some(&exp_outside), None);
    assert!(!out_outside.report.ok);
    assert!(has_code(&out_outside.report.diagnostics, DiagnosticCode::FallibleOutsidePanicGuard));

    // Case 4 (Android `-Cpanic=immediate-abort`): the EXACT same `with_env`
    // body containing `.unwrap()` MUST FAIL because `with_env` is
    // runtime-inert under `-Cpanic=immediate-abort`!
    let exp_android_panics = extract_rust_jni_exports_from_source(
        src_guarded_ok,
        "aarch64-linux-android",
        PanicStrategy::ImmediateAbort,
    )
    .unwrap();
    let out_android_panics = check_jni(&manifest, Some(&exp_android_panics), None);
    assert!(!out_android_panics.report.ok);
    assert!(has_code(
        &out_android_panics.report.diagnostics,
        DiagnosticCode::PanicFreedomViolation
    ));

    // Case 5 (Android `-Cpanic=immediate-abort`): syntactic source scan MUST
    // NOT certify panic-freedom (fails closed with `PanicFreedomUnattested`),
    // while explicit compiler/MIR-attested `has_reachable_panic: false` in
    // `rust_jni_exports.json` passes with `InertPanicGuardUnderAbort`.
    let src_android_clean = r#"
        #[no_mangle]
        pub extern "system" fn Java_com_example_Bridge_compute(
            env: jni::EnvUnowned<'_>,
            _cls: jni::objects::JClass<'_>,
            x: jni::sys::jint,
        ) -> jni::sys::jint {
            env.with_env(|_| Ok(x.wrapping_add(1))).resolve()
        }
    "#;
    let exp_android_src = extract_rust_jni_exports_from_source(
        src_android_clean,
        "aarch64-linux-android",
        PanicStrategy::ImmediateAbort,
    )
    .unwrap();
    let out_android_src = check_jni(&manifest, Some(&exp_android_src), None);
    assert!(!out_android_src.report.ok);
    assert!(has_code(&out_android_src.report.diagnostics, DiagnosticCode::PanicFreedomUnattested));

    let exp_android_attested = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "aarch64-linux-android",
          "panic_strategy": "immediate-abort",
          "exports": [
            {
              "rust_name": "Java_com_example_Bridge_compute",
              "abi": "system",
              "env_param": "EnvUnowned",
              "receiver_param": "JClass",
              "params": [ { "name": "x", "ty": "jint" } ],
              "return_ty": "jint",
              "panic_analysis": { "guard": "with_env", "has_reachable_panic": false }
            }
          ]
        }"#,
    )
    .unwrap();
    let out_android_clean = check_jni(&manifest, Some(&exp_android_attested), None);
    assert!(out_android_clean.report.ok, "{:?}", out_android_clean.report.diagnostics);
    assert!(out_android_clean
        .report
        .warnings
        .iter()
        .any(|w| w.code == WarningCode::InertPanicGuardUnderAbort));

    // Case 6 (Android `-Cpanic=immediate-abort`): unattested panic-freedom
    // fails closed (`PanicFreedomUnattested`).
    let exp_unattested = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "aarch64-linux-android",
          "panic_strategy": "immediate-abort",
          "exports": [
            {
              "rust_name": "Java_com_example_Bridge_compute",
              "abi": "system",
              "env_param": "EnvUnowned",
              "receiver_param": "JClass",
              "params": [ { "name": "x", "ty": "jint" } ],
              "return_ty": "jint",
              "panic_analysis": { "guard": "with_env" }
            }
          ]
        }"#,
    )
    .unwrap();
    let out_unattested = check_jni(&manifest, Some(&exp_unattested), None);
    assert!(!out_unattested.report.ok);
    assert!(has_code(&out_unattested.report.diagnostics, DiagnosticCode::PanicFreedomUnattested));

    // Case 7: `extern "system-unwind"` is ALWAYS refused on JNI exports.
    let src_unwind_abi = r#"
        #[no_mangle]
        pub extern "system-unwind" fn Java_com_example_Bridge_compute(
            env: jni::EnvUnowned<'_>,
            _cls: jni::objects::JClass<'_>,
            x: jni::sys::jint,
        ) -> jni::sys::jint {
            env.with_env(|_| Ok(x)).resolve()
        }
    "#;
    let exp_unwind_abi = extract_rust_jni_exports_from_source(
        src_unwind_abi,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    let out_unwind_abi = check_jni(&manifest, Some(&exp_unwind_abi), None);
    assert!(!out_unwind_abi.report.ok);
    assert!(has_code(&out_unwind_abi.report.diagnostics, DiagnosticCode::UnwindAbiMismatch));
}

#[test]
fn overloaded_short_symbol_and_orphan_export_rejected() {
    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [],
          "native_methods": [
            {
              "class_internal_name": "com/example/Calc",
              "method_name": "eval",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": true,
              "jni_short_symbol": "Java_com_example_Calc_eval",
              "jni_long_symbol": "Java_com_example_Calc_eval__I"
            },
            {
              "class_internal_name": "com/example/Calc",
              "method_name": "eval",
              "jvm_descriptor": "(II)I",
              "is_static": true,
              "is_overloaded": true,
              "jni_short_symbol": "Java_com_example_Calc_eval",
              "jni_long_symbol": "Java_com_example_Calc_eval__II"
            }
          ]
        }"#,
    )
    .unwrap();

    // Only short symbol provided for overloaded method -> must fail closed.
    let rust_short = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "Java_com_example_Calc_eval",
              "abi": "system",
              "env_param": "JNIEnv",
              "receiver_param": "JClass",
              "params": [ { "name": "a", "ty": "jint" } ],
              "return_ty": "jint",
              "panic_analysis": { "guard": "with_env", "has_reachable_panic": false }
            },
            {
              "rust_name": "Java_com_example_Calc_typo",
              "abi": "system",
              "env_param": "JNIEnv",
              "receiver_param": "JClass",
              "params": [],
              "return_ty": "void",
              "panic_analysis": { "guard": "with_env", "has_reachable_panic": false }
            }
          ]
        }"#,
    )
    .unwrap();

    let out = check_jni(&manifest, Some(&rust_short), None);
    assert!(!out.report.ok);
    assert!(has_code(&out.report.diagnostics, DiagnosticCode::JniOverloadedShortSymbol));
    assert!(has_code(&out.report.diagnostics, DiagnosticCode::JniOrphanNativeExport));

    // Long symbols for both overloads pass cleanly.
    let rust_long = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "Java_com_example_Calc_eval__I",
              "abi": "system",
              "env_param": "JNIEnv",
              "receiver_param": "JClass",
              "params": [ { "name": "a", "ty": "jint" } ],
              "return_ty": "jint",
              "panic_analysis": { "guard": "with_env", "has_fallible_outside_guard": false, "has_reachable_panic": false }
            },
            {
              "rust_name": "Java_com_example_Calc_eval__II",
              "abi": "system",
              "env_param": "JNIEnv",
              "receiver_param": "JClass",
              "params": [
                { "name": "a", "ty": "jint" },
                { "name": "b", "ty": "jint" }
              ],
              "return_ty": "jint",
              "panic_analysis": { "guard": "with_env", "has_fallible_outside_guard": false, "has_reachable_panic": false }
            }
          ]
        }"#,
    )
    .unwrap();
    let out_ok = check_jni(&manifest, Some(&rust_long), None);
    assert!(out_ok.report.ok, "{:?}", out_ok.report.diagnostics);
}

#[test]
fn register_natives_and_static_get_method_id_lazy_get_resolution() {
    let manifest_json = r#"{
      "schema_version": 1,
      "classes": [
        {
          "internal_name": "com/example/CallbackHost",
          "keep_annotations": ["Landroidx/annotation/Keep;"],
          "methods": [
            { "name": "nativeRegisterMe", "descriptor": "(I)I", "is_static": true, "is_native": true },
            { "name": "onEvent", "descriptor": "(I)V", "is_static": false, "is_native": false },
            { "name": "staticReset", "descriptor": "()V", "is_static": true, "is_native": false }
          ],
          "fields": [
            { "name": "nativePtr", "descriptor": "J", "is_static": false }
          ]
        }
      ],
      "native_methods": [
        {
          "class_internal_name": "com/example/CallbackHost",
          "method_name": "nativeRegisterMe",
          "jvm_descriptor": "(I)I",
          "is_static": true,
          "is_overloaded": false,
          "jni_short_symbol": "Java_com_example_CallbackHost_nativeRegisterMe",
          "jni_long_symbol": "Java_com_example_CallbackHost_nativeRegisterMe__I"
        }
      ]
    }"#;

    let cpp_ok_json = r#"{
      "schema_version": 1,
      "tu_main_file": "bridge_jni.cc",
      "target_triple": "aarch64-linux-android",
      "lang_policy": {
        "char_is_signed": false,
        "exceptions_enabled": false,
        "fast_math": false,
        "is_cplusplus": true,
        "lang_standard": "c++20",
        "pointer_width_bits": 64,
        "signed_overflow": "iso_ub",
        "strict_aliasing": true
      },
      "records": [],
      "functions": [
        {
          "symbol": "impl_register_me",
          "unmangled_name": "impl_register_me",
          "is_extern_c": true,
          "is_definition": true,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "int", "bits": 32, "signed": true },
          "params": [
            { "name": "env", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct._JNIEnv" }, "is_const": false, "is_restrict": false, "may_alias": false } },
            { "name": "cls", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "class._jclass" }, "is_const": false, "is_restrict": false, "may_alias": false } },
            { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "direct_int", "bits": 32 },
            "param_passing": [
              { "kind": "direct_ptr" },
              { "kind": "direct_ptr" },
              { "kind": "direct_int", "bits": 32 }
            ]
          },
          "body_stmt": {
            "kind": "compound",
            "stmts": [
              {
                "kind": "call",
                "callee_symbol": "base::android::MethodID::LazyGet",
                "is_static": false,
                "args": [
                  { "kind": "string_lit", "value": "com/example/CallbackHost" },
                  { "kind": "string_lit", "value": "onEvent" },
                  { "kind": "string_lit", "value": "(I)V" }
                ]
              }
            ]
          }
        },
        {
          "symbol": "base::android::MethodID::LazyGet",
          "unmangled_name": "LazyGet",
          "is_extern_c": false,
          "is_definition": true,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "void" },
          "params": [],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "ignore" },
            "param_passing": []
          },
          "body_stmt": { "kind": "compound", "stmts": [] }
        }
      ],
      "jni_registrations": [
        {
          "class_name": "com/example/CallbackHost",
          "source_function": "JNI_OnLoad",
          "methods": [
            { "name": "nativeRegisterMe", "signature": "(I)I", "fn_ptr": "impl_register_me" }
          ]
        }
      ],
      "jni_lookups": [
        {
          "kind": "find_class",
          "class_name": "com/example/CallbackHost",
          "source_function": "JNI_OnLoad"
        },
        {
          "kind": "get_static_method_id",
          "class_name": "com/example/CallbackHost",
          "member_name": "staticReset",
          "descriptor": "()V",
          "source_function": "JNI_OnLoad"
        },
        {
          "kind": "get_field_id",
          "class_name": "com/example/CallbackHost",
          "member_name": "nativePtr",
          "descriptor": "J",
          "source_function": "JNI_OnLoad"
        }
      ]
    }"#;

    let ok = verify_jni_inputs(manifest_json, None, None, Some(cpp_ok_json)).unwrap();
    assert!(ok.report.ok, "{:?}", ok.report.diagnostics);
    assert_eq!(ok.register_natives_checked, 1);
    assert_eq!(ok.lookups_checked, 4);

    // Negative controls: wrong staticness on `GetStaticMethodID`, missing
    // descriptor, and dynamic runtime-computed lookup string all fail closed.
    let cpp_bad_json = r#"{
      "schema_version": 1,
      "tu_main_file": "bridge_bad.cc",
      "target_triple": "aarch64-linux-android",
      "lang_policy": {
        "char_is_signed": false,
        "exceptions_enabled": false,
        "fast_math": false,
        "is_cplusplus": true,
        "lang_standard": "c++20",
        "pointer_width_bits": 64,
        "signed_overflow": "iso_ub",
        "strict_aliasing": true
      },
      "records": [],
      "functions": [],
      "jni_registrations": [
        {
          "class_name": "com/example/CallbackHost",
          "source_function": "JNI_OnLoad",
          "methods": [
            { "name": "nativeRegisterMe", "signature": "(J)I", "fn_ptr": "impl_register_me" }
          ]
        }
      ],
      "jni_lookups": [
        {
          "kind": "get_static_method_id",
          "class_name": "com/example/CallbackHost",
          "member_name": "onEvent",
          "descriptor": "(I)V",
          "source_function": "bad_lookup"
        },
        {
          "kind": "lazy_get_method_id",
          "class_name": "com/example/CallbackHost",
          "member_name": "onEvent",
          "descriptor": "(J)V",
          "is_static": false,
          "source_function": "bad_lazy"
        },
        {
          "kind": "get_method_id",
          "is_dynamic": true,
          "source_function": "dyn_lookup"
        }
      ]
    }"#;

    let bad = verify_jni_inputs(manifest_json, None, None, Some(cpp_bad_json)).unwrap();
    assert!(!bad.report.ok);
    assert!(has_code(&bad.report.diagnostics, DiagnosticCode::JniRegisterNativesMismatch));
    assert!(has_code(&bad.report.diagnostics, DiagnosticCode::JniLookupStaticMismatch));
    assert!(has_code(&bad.report.diagnostics, DiagnosticCode::JniLookupTargetMissing));
    assert!(has_code(&bad.report.diagnostics, DiagnosticCode::JniDynamicLookupUnsupported));
}

#[test]
fn general_ffi_check_admits_system_abi_and_panic_strategy_on_android_and_linux() {
    let cpp = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "api.h",
          "target_triple": "aarch64-linux-android",
          "lang_policy": {
            "char_is_signed": false,
            "c_long_bits": 64,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": false,
            "lang_standard": "c11",
            "little_endian": true,
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "enums": [],
          "functions": [
            {
              "symbol": "rust_sys_export",
              "unmangled_name": "rust_sys_export",
              "is_extern_c": true,
              "is_definition": false,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [ { "kind": "direct_int", "bits": 32 } ]
              },
              "body_stmt": null
            }
          ]
        }"#,
    )
    .unwrap();

    // Android `extern "system"` export with `-Cpanic=immediate-abort` and
    // attested panic-freedom passes cleanly.
    let rust_ok = parse_rust_descriptor_json(
        r#"{
          "schema_version": 1,
          "target_triple": "aarch64-linux-android",
          "pointer_width_bits": 64,
          "c_char_is_signed": false,
          "c_long_bits": 64,
          "panic_strategy": "immediate-abort",
          "functions": [
            {
              "rust_name": "rust_sys_export",
              "direction": "export",
              "abi": "system",
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "panic_analysis": {
                "guard": "catch_unwind",
                "has_reachable_panic": false
              }
            }
          ]
        }"#,
    )
    .unwrap();
    let out_ok = check_ffi(&cpp, &rust_ok);
    assert!(out_ok.report.ok, "{:?}", out_ok.report.diagnostics);

    // Same export with reachable panic under `-Cpanic=immediate-abort` fails.
    let rust_bad = parse_rust_descriptor_json(
        r#"{
          "schema_version": 1,
          "target_triple": "aarch64-linux-android",
          "pointer_width_bits": 64,
          "c_char_is_signed": false,
          "c_long_bits": 64,
          "panic_strategy": "immediate-abort",
          "functions": [
            {
              "rust_name": "rust_sys_export",
              "direction": "export",
              "abi": "system",
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "panic_analysis": {
                "guard": "catch_unwind",
                "has_reachable_panic": true,
                "panic_sites": [".unwrap()"]
              }
            }
          ]
        }"#,
    )
    .unwrap();
    let out_bad = check_ffi(&cpp, &rust_bad);
    assert!(!out_bad.report.ok);
    assert!(has_code(&out_bad.report.diagnostics, DiagnosticCode::PanicFreedomViolation));

    // Omitting `panic_analysis` when `panic_strategy` is set fails closed.
    let rust_missing_analysis = parse_rust_descriptor_json(
        r#"{
          "schema_version": 1,
          "target_triple": "aarch64-linux-android",
          "pointer_width_bits": 64,
          "c_char_is_signed": false,
          "c_long_bits": 64,
          "panic_strategy": "immediate-abort",
          "functions": [
            {
              "rust_name": "rust_sys_export",
              "direction": "export",
              "abi": "system",
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ]
            }
          ]
        }"#,
    )
    .unwrap();
    let out_missing = check_ffi(&cpp, &rust_missing_analysis);
    assert!(!out_missing.report.ok);
    assert!(has_code(&out_missing.report.diagnostics, DiagnosticCode::PanicFreedomUnattested));

    // Providing `panic_analysis` without top-level `panic_strategy` fails.
    let rust_no_strategy = parse_rust_descriptor_json(
        r#"{
          "schema_version": 1,
          "target_triple": "aarch64-linux-android",
          "pointer_width_bits": 64,
          "c_char_is_signed": false,
          "c_long_bits": 64,
          "functions": [
            {
              "rust_name": "rust_sys_export",
              "direction": "export",
              "abi": "system",
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "panic_analysis": {
                "guard": "with_env_no_catch",
                "has_reachable_panic": true
              }
            }
          ]
        }"#,
    )
    .unwrap();
    let out_no_strat = check_ffi(&cpp, &rust_no_strategy);
    assert!(!out_no_strat.report.ok);
    assert!(has_code(&out_no_strat.report.diagnostics, DiagnosticCode::MissingAbiField));

    // Contradictory `has_reachable_panic: false` with non-empty `panic_sites`
    // is rejected at schema parse time.
    let contradictory = parse_rust_descriptor_json(
        r#"{
          "schema_version": 1,
          "target_triple": "aarch64-linux-android",
          "pointer_width_bits": 64,
          "c_char_is_signed": false,
          "panic_strategy": "immediate-abort",
          "functions": [
            {
              "rust_name": "rust_sys_export",
              "direction": "export",
              "abi": "system",
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [],
              "panic_analysis": {
                "guard": "catch_unwind",
                "has_reachable_panic": false,
                "panic_sites": ["panic!"]
              }
            }
          ]
        }"#,
    );
    assert!(contradictory.is_err());
}

#[test]
fn strict_rust_type_normalization_primitive_array_turbofish_and_utf8() {
    use crate::{RustJniEnvKind, RustJniReceiver, RustJniType};

    // Strict env parsing: accept `*mut jni::sys::JNIEnv` and `jni::EnvUnowned`,
    // reject `&mut JNIEnv`, `*const JNIEnv`, and by-value `jni::sys::JNIEnv`.
    assert_eq!(RustJniEnvKind::parse("*mut jni::sys::JNIEnv"), RustJniEnvKind::RawJniEnvPtr);
    assert_eq!(RustJniEnvKind::parse("jni::EnvUnowned<'local>"), RustJniEnvKind::EnvUnowned);
    assert!(!RustJniEnvKind::parse("&mut JNIEnv").is_valid());
    assert!(!RustJniEnvKind::parse("*const jni::sys::JNIEnv").is_valid());
    assert!(!RustJniEnvKind::parse("jni::sys::JNIEnv").is_valid());
    assert!(!RustJniEnvKind::parse("jni_sys::JNIEnv").is_valid());

    // Strict receiver and parameter parsing: reject references, raw pointers,
    // and function pointers.
    assert!(matches!(RustJniReceiver::parse("&JClass<'_>"), RustJniReceiver::Other(_)));
    assert!(matches!(RustJniType::parse("&jint"), RustJniType::Other(_)));
    assert!(matches!(RustJniType::parse("*const jni::sys::jint"), RustJniType::Other(_)));
    assert!(matches!(RustJniType::parse("*mut jni::sys::jlong"), RustJniType::Other(_)));
    assert!(matches!(RustJniType::parse("fn() -> jni::sys::jint"), RustJniType::Other(_)));

    // `JPrimitiveArray<'_, T>` maps to the exact primitive array variant, never
    // `JObjectArray`.
    assert_eq!(
        RustJniType::parse("jni::objects::JPrimitiveArray<'_, jint>"),
        RustJniType::JIntArray
    );
    assert_eq!(
        RustJniType::parse("JPrimitiveArray<'local, jni::sys::jbyte>"),
        RustJniType::JByteArray
    );
    assert!(matches!(RustJniType::parse("JPrimitiveArray<'_>"), RustJniType::Other(_)));

    // Source extraction with `*mut jni::sys::JNIEnv`, turbofish
    // `with_env_no_catch::<_, _, Error>`, UTF-8 char literals `'é'` / `'—'`,
    // and `c"..."` / `b"..."` strings must not panic and must catch turbofish
    // guards and raw `*mut JNIEnv`.
    let src = r#"
        #[no_mangle]
        pub extern "system" fn Java_com_example_U_f(
            env: *mut jni::sys::JNIEnv,
            _cls: jni::objects::JClass<'_>,
            arr: jni::objects::JPrimitiveArray<'_, jni::sys::jint>,
        ) -> jni::sys::jint {
            let _ch = 'é';
            let _dash = '—';
            let _s = c"ok";
            let _b = b"ok";
            let _ = arr;
            env.with_env_no_catch::<_, _, ()>(|_| Ok(1)).resolve()
        }
    "#;
    let exps = extract_rust_jni_exports_from_source(
        src,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(exps.exports.len(), 1);
    assert_eq!(exps.exports[0].env_param, RustJniEnvKind::RawJniEnvPtr);
    assert_eq!(exps.exports[0].params[0].ty, RustJniType::JIntArray);
    assert_eq!(
        exps.exports[0].panic_analysis.guard,
        crate::PanicGuardKind::EnvUnownedWithEnvNoCatch
    );
}

#[test]
fn overloaded_short_symbol_shadowing_duplicate_manifest_and_cpp_abi_hardening() {
    // Duplicate `classes` or `native_methods` entries fail closed on parse.
    assert!(parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            { "internal_name": "com/example/A", "methods": [], "fields": [] },
            { "internal_name": "com/example/A", "methods": [], "fields": [] }
          ],
          "native_methods": []
        }"#
    )
    .is_err());

    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/Ov",
              "methods": [
                { "name": "f", "descriptor": "(I)I", "is_static": true, "is_native": true },
                { "name": "f", "descriptor": "(II)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/Ov",
              "method_name": "f",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": true,
              "jni_short_symbol": "Java_com_example_Ov_f",
              "jni_long_symbol": "Java_com_example_Ov_f__I"
            },
            {
              "class_internal_name": "com/example/Ov",
              "method_name": "f",
              "jvm_descriptor": "(II)I",
              "is_static": true,
              "is_overloaded": true,
              "jni_short_symbol": "Java_com_example_Ov_f",
              "jni_long_symbol": "Java_com_example_Ov_f__II"
            }
          ]
        }"#,
    )
    .unwrap();

    // Exporting short symbol ALONGSIDE both long symbols still shadows long
    // overloads and MUST fail with `JniOverloadedShortSymbol`; an unmatched
    // non-`Java_*` export with `"stdcall"` ABI MUST fail with
    // `CallingConvMismatch`.
    let rust = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "Java_com_example_Ov_f",
              "abi": "system",
              "env_param": "EnvUnowned",
              "receiver_param": "JClass",
              "params": [ { "name": "a", "ty": "jint" } ],
              "return_ty": "jint",
              "panic_analysis": { "guard": "with_env" }
            },
            {
              "rust_name": "Java_com_example_Ov_f__I",
              "abi": "system",
              "env_param": "EnvUnowned",
              "receiver_param": "JClass",
              "params": [ { "name": "a", "ty": "jint" } ],
              "return_ty": "jint",
              "panic_analysis": { "guard": "with_env" }
            },
            {
              "rust_name": "Java_com_example_Ov_f__II",
              "abi": "system",
              "env_param": "EnvUnowned",
              "receiver_param": "JClass",
              "params": [ { "name": "a", "ty": "jint" }, { "name": "b", "ty": "jint" } ],
              "return_ty": "jint",
              "panic_analysis": { "guard": "with_env" }
            },
            {
              "rust_name": "helper_bad_abi",
              "abi": "stdcall",
              "env_param": "EnvUnowned",
              "receiver_param": "JClass",
              "params": [],
              "return_ty": "void",
              "panic_analysis": { "guard": "with_env" }
            }
          ]
        }"#,
    )
    .unwrap();
    let out = check_jni(&manifest, Some(&rust), None);
    assert!(!out.report.ok);
    assert!(has_code(&out.report.diagnostics, DiagnosticCode::JniOverloadedShortSymbol));
    assert!(has_code(&out.report.diagnostics, DiagnosticCode::CallingConvMismatch));

    // C/C++ `body_stmt` `RegisterNatives` with `anneal-clang-dump`'s `"inits"`
    // and `"unary_op"`, plus `exceptions_enabled: true`, `long double`
    // rejection, and contradictory `is_static` on `get_static_method_id`.
    let cpp = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "jni_bad.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": true,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "functions": [
            {
              "symbol": "JNI_OnLoad",
              "unmangled_name": "JNI_OnLoad",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": []
              },
              "body_stmt": {
                "kind": "call",
                "callee_symbol": "_JNIEnv::RegisterNatives",
                "jni_class_name": "com/example/Ov",
                "args": [
                  {
                    "kind": "init_list",
                    "inits": [
                      {
                        "kind": "init_list",
                        "inits": [
                          { "kind": "string_lit", "value": "f" },
                          { "kind": "string_lit", "value": "(I)I" },
                          { "kind": "unary_op", "op": "&", "sub": { "kind": "fn_ref", "symbol": "impl_f" } }
                        ]
                      }
                    ]
                  },
                  { "kind": "int_lit", "value_str": "1" }
                ]
              }
            },
            {
              "symbol": "impl_f",
              "unmangled_name": "impl_f",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "env", "ty": { "kind": "ptr", "pointee": { "kind": "int", "bits": 32, "signed": true }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "cls", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "class._jclass" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 32 }
                ]
              },
              "body_stmt": null
            }
          ],
          "jni_lookups": [
            {
              "kind": "get_static_method_id",
              "class_name": "com/example/Ov",
              "member_name": "f",
              "descriptor": "(I)I",
              "is_static": false
            }
          ]
        }"#,
    )
    .unwrap();
    assert_eq!(cpp.jni_registrations.len(), 1);
    assert!(!cpp.jni_registrations[0].is_dynamic);
    let out_cpp = check_jni(&manifest, None, Some(&cpp));
    assert!(!out_cpp.report.ok);
    assert!(has_code(&out_cpp.report.diagnostics, DiagnosticCode::UnwindAbiMismatch));
    assert!(has_code(&out_cpp.report.diagnostics, DiagnosticCode::JniEnvParamMismatch));
    assert!(has_code(&out_cpp.report.diagnostics, DiagnosticCode::JniLookupStaticMismatch));
}

#[test]
fn catch_unwind_patterns_non_extern_no_mangle_ndk_env_and_orphan_cpp() {
    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/Bridge2",
              "methods": [
                { "name": "calc", "descriptor": "(I)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/Bridge2",
              "method_name": "calc",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_Bridge2_calc",
              "jni_long_symbol": "Java_com_example_Bridge2_calc__I"
            }
          ]
        }"#,
    )
    .unwrap();

    // Value-returning `catch_unwind` with `match Ok(v)/Err(_)`,
    // `.unwrap_or_default()`, body `#[allow(...)]`, and keyword-preceded
    // array literal (`for v in [1, 2]`) passes cleanly under `-Cpanic=unwind`.
    let src_catch_ok = r#"
        #[no_mangle]
        pub extern "system" fn Java_com_example_Bridge2_calc(
            _env: jni::JNIEnv<'_>,
            _cls: jni::objects::JClass<'_>,
            x: jni::sys::jint,
        ) -> jni::sys::jint {
            #[allow(unused_variables)]
            let res = std::panic::catch_unwind(|| {
                let mut acc = x;
                for v in [1, 2] {
                    acc = acc.wrapping_add(v);
                }
                acc
            });
            match res {
                Ok(v) => v,
                Err(_) => -1,
            }
        }
    "#;
    let exp_ok = extract_rust_jni_exports_from_source(
        src_catch_ok,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert!(exp_ok.exports[0].panic_analysis.panic_sites.is_empty());
    let out_ok = check_jni(&manifest, Some(&exp_ok), None);
    assert!(out_ok.report.ok, "{:?}", out_ok.report.diagnostics);

    // `#[no_mangle]` omitting `extern` must be parsed with `"Rust"` ABI and
    // rejected with `CallingConvMismatch`.
    let src_non_extern = r#"
        #[no_mangle]
        pub fn Java_com_example_Bridge2_calc(
            _env: jni::JNIEnv<'_>,
            _cls: jni::objects::JClass<'_>,
            x: jni::sys::jint,
        ) -> jni::sys::jint {
            std::panic::catch_unwind(|| x).unwrap_or(0)
        }
    "#;
    let exp_non_ext = extract_rust_jni_exports_from_source(
        src_non_extern,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    let out_non_ext = check_jni(&manifest, Some(&exp_non_ext), None);
    assert!(!out_non_ext.report.ok);
    assert!(has_code(&out_non_ext.report.diagnostics, DiagnosticCode::CallingConvMismatch));

    // Unrecognized `PanicGuardKind::Other` under `immediate-abort` fails closed
    // even when `has_reachable_panic: false`.
    let exp_bad_guard = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "aarch64-linux-android",
          "panic_strategy": "immediate-abort",
          "exports": [
            {
              "rust_name": "Java_com_example_Bridge2_calc",
              "abi": "system",
              "env_param": "EnvUnowned",
              "receiver_param": "JClass",
              "params": [ { "name": "x", "ty": "jint" } ],
              "return_ty": "jint",
              "panic_analysis": { "guard": "with_env_nocatch", "has_reachable_panic": false }
            }
          ]
        }"#,
    )
    .unwrap();
    let out_bad_guard = check_jni(&manifest, Some(&exp_bad_guard), None);
    assert!(!out_bad_guard.report.ok);
    assert!(has_code(&out_bad_guard.report.diagnostics, DiagnosticCode::MissingPanicGuard));

    // OpenJDK C `<jni.h>` double-pointer `JNINativeInterface**` + incomplete
    // `struct _jobject*` passes in C mode; declaration-only C JNI function,
    // single-pointer `JNINativeInterface_*`, orphan `Java_*` C definition, and
    // `LazyGet` without `is_static` all fail closed.
    let c_ok = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "c_jni.c",
          "target_triple": "aarch64-linux-android",
          "lang_policy": {
            "char_is_signed": false,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": false,
            "lang_standard": "c11",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "functions": [
            {
              "symbol": "Java_com_example_Bridge2_calc",
              "unmangled_name": "Java_com_example_Bridge2_calc",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                {
                  "name": "env",
                  "ty": {
                    "kind": "ptr",
                    "pointee": {
                      "kind": "ptr",
                      "pointee": { "kind": "record", "id": "struct.JNINativeInterface" },
                      "is_const": true, "is_restrict": false, "may_alias": false
                    },
                    "is_const": false, "is_restrict": false, "may_alias": false
                  }
                },
                {
                  "name": "cls",
                  "ty": {
                    "kind": "ptr",
                    "pointee": { "kind": "unsupported", "desc": "struct _jobject" },
                    "is_const": false, "is_restrict": false, "may_alias": false
                  }
                },
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 32 }
                ]
              },
              "body_stmt": { "kind": "compound", "stmts": [] }
            }
          ]
        }"#,
    )
    .unwrap();
    let out_c_ok = check_jni(&manifest, None, Some(&c_ok));
    assert!(out_c_ok.report.ok, "{:?}", out_c_ok.report.diagnostics);

    let c_bad = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "c_jni_bad.c",
          "target_triple": "aarch64-linux-android",
          "lang_policy": {
            "char_is_signed": false,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": false,
            "lang_standard": "c11",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "functions": [
            {
              "symbol": "Java_com_example_Bridge2_calc",
              "unmangled_name": "Java_com_example_Bridge2_calc",
              "is_extern_c": true,
              "is_definition": false,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                {
                  "name": "env",
                  "ty": {
                    "kind": "ptr",
                    "pointee": { "kind": "record", "id": "struct.JNINativeInterface_" },
                    "is_const": true, "is_restrict": false, "may_alias": false
                  }
                },
                {
                  "name": "cls",
                  "ty": {
                    "kind": "ptr",
                    "pointee": { "kind": "unsupported", "desc": "struct _jobject" },
                    "is_const": false, "is_restrict": false, "may_alias": false
                  }
                },
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 32 }
                ]
              },
              "body_stmt": null
            },
            {
              "symbol": "Java_com_example_Bridge2_orphan",
              "unmangled_name": "Java_com_example_Bridge2_orphan",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "void" },
              "params": [],
              "abi_witness": { "cc": "c", "return_passing": { "kind": "ignore" }, "param_passing": [] },
              "body_stmt": null
            }
          ],
          "jni_lookups": [
            {
              "kind": "lazy_get_method_id",
              "class_name": "com/example/Bridge2",
              "member_name": "calc",
              "descriptor": "(I)I"
            }
          ]
        }"#,
    )
    .unwrap();
    let out_c_bad = check_jni(&manifest, None, Some(&c_bad));
    assert!(!out_c_bad.report.ok);
    assert!(has_code(&out_c_bad.report.diagnostics, DiagnosticCode::UnwindAbiMismatch));
    assert!(has_code(&out_c_bad.report.diagnostics, DiagnosticCode::JniEnvParamMismatch));
    assert!(has_code(&out_c_bad.report.diagnostics, DiagnosticCode::JniOrphanNativeExport));
    assert!(has_code(&out_c_bad.report.diagnostics, DiagnosticCode::MissingAbiField));
}

#[test]
fn target_os_strictness_guard_dominance_mangled_cpp_and_overload_collisions() {
    // `TargetOs::from_triple` rejects short triples and non-Linux/Android OS
    // markers even when `linux`/`android` appears in a vendor slot.
    assert!(matches!(TargetOs::from_triple("i686-android-windows-msvc"), TargetOs::Other(_)));
    assert!(matches!(TargetOs::from_triple("i686-linux-windows-msvc"), TargetOs::Other(_)));
    assert!(matches!(TargetOs::from_triple("linux"), TargetOs::Other(_)));
    assert!(matches!(TargetOs::from_triple("android"), TargetOs::Other(_)));
    assert_eq!(TargetOs::from_triple("aarch64-linux-android29"), TargetOs::Android);

    // Invalid empty `/`-segments and `)` inside `L...;` descriptors.
    assert!(parse_jvm_field_descriptor("L/;").is_err());
    assert!(parse_jvm_field_descriptor("La//b;").is_err());
    assert_eq!(
        jni_long_symbol("com/example/C", "m", "(Lcom/example/A)B;)V").unwrap(),
        "Java_com_example_C_m__Lcom_example_A_00029B_2"
    );

    // `panic_analysis` on `direction: "import"` fails closed on parse.
    assert!(parse_rust_descriptor_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "pointer_width_bits": 64,
          "c_char_is_signed": true,
          "functions": [
            {
              "rust_name": "imp",
              "abi": "C",
              "return_ty": { "kind": "void" },
              "params": [],
              "panic_analysis": { "guard": "catch_unwind" }
            }
          ]
        }"#
    )
    .is_err());

    // `#[attr(with_env())]` or a dead closure containing `with_env()` MUST NOT
    // satisfy guard dominance, and tuple-field indexing `t.0[idx]` MUST be
    // flagged as a panic site.
    let src_fake_guard = r#"
        #[no_mangle]
        pub extern "system" fn Java_com_example_G_f(
            _env: jni::EnvUnowned<'_>,
            _cls: jni::objects::JClass<'_>,
            x: jni::sys::jint,
        ) -> jni::sys::jint {
            #[cfg_attr(all(), allow(unused_variables))]
            let _fake = || { _env.with_env(|_| Ok(0)); };
            let t = ([1, 2],);
            let _ = t.0[x as usize];
            let _ = _env.find_class(jni::jni_str!["com/example/G"]);
            x
        }
    "#;
    let exps = extract_rust_jni_exports_from_source(
        src_fake_guard,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(exps.exports[0].panic_analysis.guard, crate::PanicGuardKind::None);
    assert!(exps.exports[0].panic_analysis.panic_sites.contains(&"[idx]".to_owned()));
    assert_eq!(exps.exports[0].lookups.len(), 1);
    assert!(!exps.exports[0].lookups[0].is_dynamic);

    // Return-type-only native overloads collide on `jni_long_symbol` and reject
    // static `Java_*` bindings.
    let ret_overload_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/R",
              "methods": [
                { "name": "foo", "descriptor": "(I)Ljava/lang/String;", "is_static": true, "is_native": true },
                { "name": "foo", "descriptor": "(I)Ljava/lang/Integer;", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/R",
              "method_name": "foo",
              "jvm_descriptor": "(I)Ljava/lang/String;",
              "is_static": true,
              "is_overloaded": true,
              "jni_short_symbol": "Java_com_example_R_foo",
              "jni_long_symbol": "Java_com_example_R_foo__I"
            },
            {
              "class_internal_name": "com/example/R",
              "method_name": "foo",
              "jvm_descriptor": "(I)Ljava/lang/Integer;",
              "is_static": true,
              "is_overloaded": true,
              "jni_short_symbol": "Java_com_example_R_foo",
              "jni_long_symbol": "Java_com_example_R_foo__I"
            }
          ]
        }"#,
    )
    .unwrap();
    let static_rust = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "Java_com_example_R_foo__I",
              "abi": "system",
              "env_param": "EnvUnowned",
              "receiver_param": "JClass",
              "params": [ { "name": "x", "ty": "jint" } ],
              "return_ty": "JObject",
              "panic_analysis": { "guard": "with_env" }
            }
          ]
        }"#,
    )
    .unwrap();
    let out_coll = check_jni(&ret_overload_manifest, Some(&static_rust), None);
    assert!(!out_coll.report.ok);
    assert!(has_code(&out_coll.report.diagnostics, DiagnosticCode::JniAmbiguousBinding));

    // Itanium-mangled `_ZN7_JNIEnv9FindClassEPKc` in `ctor_inits` is extracted,
    // while unrelated `Foo::LazyGet` is ignored; a `javac -h` forward
    // declaration (`is_definition: false`) paired with a single Rust export
    // passes without false `JniAmbiguousBinding` or `UnwindAbiMismatch`.
    let single_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/Pair",
              "methods": [
                { "name": "add", "descriptor": "(II)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/Pair",
              "method_name": "add",
              "jvm_descriptor": "(II)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_Pair_add",
              "jni_long_symbol": "Java_com_example_Pair_add__II"
            }
          ]
        }"#,
    )
    .unwrap();
    let pair_rust = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "Java_com_example_Pair_add",
              "abi": "system",
              "env_param": "EnvUnowned",
              "receiver_param": "JClass",
              "params": [
                { "name": "a", "ty": "jint" },
                { "name": "b", "ty": "jint" }
              ],
              "return_ty": "jint",
              "panic_analysis": { "guard": "with_env", "has_fallible_outside_guard": false }
            }
          ]
        }"#,
    )
    .unwrap();
    let pair_cpp = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "pair.h",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "functions": [
            {
              "symbol": "Java_com_example_Pair_add",
              "unmangled_name": "Java_com_example_Pair_add",
              "is_extern_c": true,
              "is_definition": false,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "env", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct.JNIEnv_" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "cls", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "class._jclass" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "a", "ty": { "kind": "int", "bits": 32, "signed": true } },
                { "name": "b", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 32 },
                  { "kind": "direct_int", "bits": 32 }
                ]
              },
              "body_stmt": null,
              "ctor_inits": [
                {
                  "kind": "call",
                  "callee_symbol": "_ZN7_JNIEnv9FindClassEPKc",
                  "args": [ { "kind": "string_lit", "value": "com/example/Pair" } ]
                },
                {
                  "kind": "call",
                  "callee_symbol": "my_cache::Foo::LazyGet",
                  "args": []
                }
              ]
            }
          ]
        }"#,
    )
    .unwrap();
    assert_eq!(pair_cpp.jni_lookups.len(), 1);
    let out_pair = check_jni(&single_manifest, Some(&pair_rust), Some(&pair_cpp));
    assert!(out_pair.report.ok, "{:?}", out_pair.report.diagnostics);
}

#[test]
fn null_keys_guard_dominance_itanium_header_and_manifest_parity() {
    // 1. Explicit JSON `null` on `jni_op`/`callee_symbol`/`symbol`/`inits` must
    // fall through to `member`/`name`/`elems`, and Itanium wrapper taking
    // `_JNIEnv*` as a parameter must NOT be misclassified as `JNIEnv::*`.
    let mut cpp = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "null_fallback.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": true,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "functions": [
            {
              "symbol": "Java_com_example_Pair_add",
              "unmangled_name": "Java_com_example_Pair_add",
              "is_extern_c": true,
              "is_definition": false,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "env", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct.JNIEnv_" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "cls", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "class._jclass" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "a", "ty": { "kind": "int", "bits": 32, "signed": true } },
                { "name": "b", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 32 },
                  { "kind": "direct_int", "bits": 32 }
                ]
              },
              "body_stmt": {
                "kind": "compound",
                "stmts": [
                  {
                    "kind": "call",
                    "jni_op": null,
                    "callee_symbol": null,
                    "member": "FindClass",
                    "args": [ { "kind": "string_lit", "value": "com/example/Pair" } ]
                  },
                  {
                    "kind": "call",
                    "callee_symbol": "_ZN7android15RegisterNativesEP7_JNIEnv",
                    "args": []
                  },
                  {
                    "kind": "call",
                    "callee_symbol": "_ZN7_JNIEnv15RegisterNativesEP7_jclassPK15JNINativeMethodi",
                    "jni_class_name": "com/example/Pair",
                    "args": [
                      {
                        "kind": "init_list",
                        "inits": null,
                        "elems": [
                          {
                            "kind": "init_list",
                            "inits": null,
                            "elems": [
                              { "kind": "string_lit", "value": "add" },
                              { "kind": "string_lit", "value": "(II)I" },
                              { "kind": "fn_ref", "symbol": null, "name": "Java_com_example_Pair_add" }
                            ]
                          }
                        ]
                      },
                      { "kind": "int_lit", "value_str": "1" }
                    ]
                  }
                ]
              }
            }
          ]
        }"#,
    )
    .unwrap();
    assert_eq!(cpp.jni_lookups.len(), 1);
    assert_eq!(cpp.jni_lookups[0].class_name.as_deref(), Some("com/example/Pair"));
    assert_eq!(cpp.jni_registrations.len(), 1);
    assert!(!cpp.jni_registrations[0].is_dynamic);
    assert_eq!(cpp.jni_registrations[0].methods[0].fn_ptr, "Java_com_example_Pair_add");
    // Clear the synthetic `RegisterNatives` entry before pairing with the
    // static `Java_*` export so `add` is bound unambiguously by `Java_*`.
    cpp.jni_registrations.clear();

    // 2. C++ declaration-only prototype in an `-fexceptions` header paired with
    // a Rust export must NOT fail with `UnwindAbiMismatch`.
    let pair_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/Pair",
              "methods": [
                { "name": "add", "descriptor": "(II)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/Pair",
              "method_name": "add",
              "jvm_descriptor": "(II)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_Pair_add",
              "jni_long_symbol": "Java_com_example_Pair_add__II"
            }
          ]
        }"#,
    )
    .unwrap();
    let rust_leading_colons = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Pair_add(
    _env: *mut ::jni::sys::JNIEnv,
    _cls: ::jni::objects::JClass,
    a: ::jni::sys::jint,
    b: ::jni::sys::jint,
) -> ::jni::sys::jint {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || { a + b })).unwrap_or(0)
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    let ok_out = check_jni(&pair_manifest, Some(&rust_leading_colons), Some(&cpp));
    assert!(ok_out.report.ok, "{:?}", ok_out.report.diagnostics);

    // 3. Eager argument setup inside `with_env(...)`, braceless depth-0 dead
    // closures, short-circuiting `&&`/`||`, post-`return` dead guards, and
    // nested `with_env_no_catch` must all fail closed under `-Cpanic=unwind`.
    let bad_guards = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Bad_eagerBlock(
    env: EnvUnowned,
    _cls: JClass,
    x: jint,
) -> jint {
    env.with_env({ let y = x.checked_add(1).unwrap(); move |_| Ok(y) }).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_Bad_eagerCall(
    env: EnvUnowned,
    _cls: JClass,
) -> jint {
    env.with_env(make_closure(may_panic())).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_Bad_deadClosure(
    env: EnvUnowned,
    _cls: JClass,
    x: jint,
) -> jint {
    let _dead = || env.with_env(|_| Ok(0));
    x
}

#[no_mangle]
pub extern "system" fn Java_com_example_Bad_deadParamClosure(
    env: EnvUnowned,
    _cls: JClass,
    x: jint,
) -> jint {
    let _dead = |a: jint| env.with_env(|_| Ok(a));
    x
}

#[no_mangle]
pub extern "system" fn Java_com_example_Bad_shortCircuitAnd(
    env: EnvUnowned,
    _cls: JClass,
    flag: jboolean,
) -> jboolean {
    let _ = flag != 0 && env.with_env(|_| Ok(true)).resolve();
    flag
}

#[no_mangle]
pub extern "system" fn Java_com_example_Bad_nestedNoCatch(
    env: EnvUnowned,
    _cls: JClass,
) -> jint {
    env.with_env(|_| { let _ = env.with_env_no_catch(|_| Ok(0)); Ok(0) }).resolve()
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    for exp in &bad_guards.exports {
        let pa = &exp.panic_analysis;
        assert!(
            matches!(
                pa.guard,
                crate::rust_desc::PanicGuardKind::None
                    | crate::rust_desc::PanicGuardKind::EnvUnownedWithEnvNoCatch
            ),
            "export `{}` must not forge catching guard dominance: {:?}",
            exp.rust_name,
            pa
        );
    }

    // 4. Bare function path passed to `catch_unwind(helper_fn)` is accepted.
    let bare_fn_guard = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Pair_add(
    _env: *mut ::jni::sys::JNIEnv,
    _cls: JClass,
    _a: jint,
    _b: jint,
) -> jint {
    std::panic::catch_unwind(crate::impl_add).unwrap_or(0)
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(
        bare_fn_guard.exports[0].panic_analysis.guard,
        crate::rust_desc::PanicGuardKind::CatchUnwind
    );

    // 5. Manifest `classes[].methods` vs `native_methods[]` consistency checks.
    assert!(parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/M",
              "methods": [
                { "name": "f", "descriptor": "()V", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": []
        }"#,
    )
    .is_err());
    assert!(parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/M",
              "methods": [
                { "name": "f", "descriptor": "()V", "is_static": false, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/M",
              "method_name": "f",
              "jvm_descriptor": "()V",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_M_f",
              "jni_long_symbol": "Java_com_example_M_f__"
            }
          ]
        }"#,
    )
    .is_err());
    assert!(parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/M",
              "methods": [
                { "name": "f", "descriptor": "()V", "is_static": true, "is_native": false }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/M",
              "method_name": "f",
              "jvm_descriptor": "()V",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_M_f",
              "jni_long_symbol": "Java_com_example_M_f__"
            }
          ]
        }"#,
    )
    .is_err());
}

#[test]
fn char_float_async_turbofish_method_with_env_and_escapes() {
    // 1. Byte-char, char, trailing-dot float before `&&`, `async |a|`, and
    // non-method `with_env(...)` must NOT forge catching-guard dominance.
    let bad = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_R5_byteChar(
    env: EnvUnowned,
    _cls: JClass,
    flag: jbyte,
) -> jbyte {
    let _ = flag as u8 != b'\0' && env.with_env(|_| Ok(true)).resolve();
    flag
}

#[no_mangle]
pub extern "system" fn Java_com_example_R5_charLit(
    env: EnvUnowned,
    _cls: JClass,
    ch: jchar,
) -> jchar {
    let _ = char::from(ch as u8) == 'a' && env.with_env(|_| Ok(true)).resolve();
    ch
}

#[no_mangle]
pub extern "system" fn Java_com_example_R5_trailingFloat(
    env: EnvUnowned,
    _cls: JClass,
    x: jdouble,
) -> jdouble {
    let _ = x != 1. && env.with_env(|_| Ok(true)).resolve();
    x
}

#[no_mangle]
pub extern "system" fn Java_com_example_R5_asyncClosure(
    env: EnvUnowned,
    _cls: JClass,
    x: jint,
) -> jint {
    let _dead = async |a: jint| env.with_env(|_| Ok(a)).resolve();
    x
}

#[no_mangle]
pub extern "system" fn Java_com_example_R5_freeWithEnv(
    _env: EnvUnowned,
    _cls: JClass,
) -> jint {
    with_env(|_| Ok(0))
}

#[no_mangle]
pub extern "system" fn Java_com_example_R5_pathWithEnv(
    _env: EnvUnowned,
    _cls: JClass,
) -> jint {
    my_mod::with_env(|_| Ok(0))
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    for exp in &bad.exports {
        assert_eq!(
            exp.panic_analysis.guard,
            crate::rust_desc::PanicGuardKind::None,
            "export `{}` must not forge guard dominance: {:?}",
            exp.rust_name,
            exp.panic_analysis
        );
    }

    // 2. Braceless guard closures with turbofish `::<_, E>` must be accepted.
    let good_turbofish = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_R5_okTurbo(
    env: EnvUnowned,
    _cls: JClass,
    x: jint,
) -> jint {
    env.with_env(|_| Ok::<_, jni::errors::Error>(x)).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_R5_catchTurbo(
    _env: *mut ::jni::sys::JNIEnv,
    _cls: JClass,
    x: jint,
) -> jint {
    std::panic::catch_unwind(|| helper::<jint, jint>(x)).unwrap_or(0)
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(
        good_turbofish.exports[0].panic_analysis.guard,
        crate::rust_desc::PanicGuardKind::EnvUnownedWithEnv
    );
    assert_eq!(
        good_turbofish.exports[1].panic_analysis.guard,
        crate::rust_desc::PanicGuardKind::CatchUnwind
    );

    // 3. `RegisterNatives` binding alongside a `javac -h` declaration-only
    // `Java_*` prototype (`is_definition: false`) must NOT emit spurious
    // `UnwindAbiMismatch`.
    let reg_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/Dyn",
              "methods": [
                { "name": "work", "descriptor": "(I)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/Dyn",
              "method_name": "work",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_Dyn_work",
              "jni_long_symbol": "Java_com_example_Dyn_work__I"
            }
          ]
        }"#,
    )
    .unwrap();
    let reg_cpp = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "dyn_bridge.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "functions": [
            {
              "symbol": "Java_com_example_Dyn_work",
              "unmangled_name": "Java_com_example_Dyn_work",
              "is_extern_c": true,
              "is_definition": false,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "env", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct.JNIEnv_" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "cls", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "class._jclass" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 32 }
                ]
              }
            },
            {
              "symbol": "impl_dyn_work",
              "unmangled_name": "impl_dyn_work",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "env", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct.JNIEnv_" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "cls", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "class._jclass" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 32 }
                ]
              },
              "body_stmt": { "kind": "compound", "stmts": [] }
            }
          ],
          "jni_registrations": [
            {
              "class_name": "com/example/Dyn",
              "source_function": "JNI_OnLoad",
              "methods": [
                { "name": "work", "signature": "(I)I", "fn_ptr": "impl_dyn_work" }
              ]
            }
          ]
        }"#,
    )
    .unwrap();
    let reg_out = check_jni(&reg_manifest, None, Some(&reg_cpp));
    assert!(reg_out.report.ok, "{:?}", reg_out.report.diagnostics);

    // 4. Rust string escapes (`\\\n`, `\xNN`, `\u{...}`, `\0`) decode
    // accurately and unsupported escapes fail closed.
    let escaped = extract_rust_jni_exports_from_source(
        "#[export_name = \"Java_com_\\\n    example_\\x41_\\u{0042}\"]\n\
         pub extern \"system\" fn f(env: EnvUnowned, _cls: JClass) {\n\
             let _ = env.find_class(\"com/example/\\x41\");\n\
             let _ = env.with_env(|_| Ok(())).resolve();\n\
         }\n",
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(escaped.exports[0].export_symbol, "Java_com_example_A_B");
    assert_eq!(escaped.exports[0].lookups[0].class_name.as_deref(), Some("com/example/A"));

    assert!(extract_rust_jni_exports_from_source(
        "#[export_name = \"bad\\z\"]\npub extern \"system\" fn f(env: EnvUnowned, _cls: JClass) {}\n",
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .is_err());
}

#[test]
fn guard_dominance_catch_unwind_block_index_delim_paren_and_bool_enum() {
    use crate::rust_desc::PanicGuardKind;

    // 1. Block-terminated early-return with `||` does NOT poison subsequent
    // dominating `env.with_env(...)`, whereas `else if env.with_env(...)` and
    // closure-block `.with_env(...)` fail closed (`PanicGuardKind::None`).
    let early_ret = extract_rust_jni_exports_from_source(
        "#[no_mangle]\n\
         pub extern \"system\" fn Java_com_example_G_ok(env: EnvUnowned, _cls: JClass, a: jboolean, b: jboolean) -> jint {\n\
             let cond = match (a, b) { (0, 0) => false, _ => true };\n\
             if cond || false { return -1; }\n\
             env.with_env(|_| Ok(0)).resolve()\n\
         }\n",
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(early_ret.exports.len(), 1);
    assert_eq!(early_ret.exports[0].panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnv);
    assert_eq!(early_ret.exports[0].panic_analysis.has_fallible_outside_guard, Some(false));

    let else_if_guard = extract_rust_jni_exports_from_source(
        "#[no_mangle]\n\
         pub extern \"system\" fn Java_com_example_G_elseif(env: EnvUnowned, _cls: JClass, c: jboolean) -> jint {\n\
             if c != 0 { 0 } else if env.with_env(|_| Ok(1)).resolve() == 1 { 1 } else { 2 }\n\
         }\n",
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(else_if_guard.exports[0].panic_analysis.guard, PanicGuardKind::None);

    let closure_block_guard = extract_rust_jni_exports_from_source(
        "#[no_mangle]\n\
         pub extern \"system\" fn Java_com_example_G_clos(env: EnvUnowned, _cls: JClass) -> jint {\n\
             let _dead = |x| { env }.with_env(|_| Ok(x)).resolve();\n\
             0\n\
         }\n",
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(closure_block_guard.exports[0].panic_analysis.guard, PanicGuardKind::None);

    // 2. Method-call and non-std `catch_unwind` paths cannot forge dominance;
    // `std::panic::catch_unwind`, `::std::panic::catch_unwind`, and
    // `panic::catch_unwind` are accepted.
    let bad_catch = extract_rust_jni_exports_from_source(
        "#[no_mangle]\n\
         pub extern \"system\" fn Java_com_example_G_m1(env: EnvUnowned, _cls: JClass) -> jint {\n\
             wrapper.catch_unwind(|| panic!()).unwrap_or(0)\n\
         }\n\
         #[no_mangle]\n\
         pub extern \"system\" fn Java_com_example_G_m2(env: EnvUnowned, _cls: JClass) -> jint {\n\
             my_mod::catch_unwind(|| panic!()).unwrap_or(0)\n\
         }\n\
         #[no_mangle]\n\
         pub extern \"system\" fn Java_com_example_G_ok1(env: EnvUnowned, _cls: JClass) -> jint {\n\
             ::std::panic::catch_unwind(|| 1).unwrap_or(0)\n\
         }\n\
         #[no_mangle]\n\
         pub extern \"system\" fn Java_com_example_G_ok2(env: EnvUnowned, _cls: JClass) -> jint {\n\
             panic::catch_unwind(|| 2).unwrap_or(0)\n\
         }\n",
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(bad_catch.exports.len(), 4);
    assert_eq!(bad_catch.exports[0].panic_analysis.guard, PanicGuardKind::None);
    assert_eq!(bad_catch.exports[1].panic_analysis.guard, PanicGuardKind::None);
    assert_eq!(bad_catch.exports[2].panic_analysis.guard, PanicGuardKind::CatchUnwind);
    assert_eq!(bad_catch.exports[3].panic_analysis.guard, PanicGuardKind::CatchUnwind);

    // 3. Block-expression indexing `unsafe { TABLE }[idx]` outside a guard is
    // flagged as `[idx]` + `has_fallible_outside_guard`.
    let block_idx = extract_rust_jni_exports_from_source(
        "#[no_mangle]\n\
         pub extern \"system\" fn Java_com_example_G_idx(env: EnvUnowned, _cls: JClass, idx: jint) -> jint {\n\
             let v = unsafe { TABLE }[idx as usize];\n\
             env.with_env(|_| Ok(v)).resolve()\n\
         }\n",
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(block_idx.exports[0].panic_analysis.has_fallible_outside_guard, Some(true));
    assert!(block_idx.exports[0].panic_analysis.panic_sites.iter().any(|s| s == "[idx]"));

    // 4. Array return types `[u8; 4]` and `where` clauses containing `[T; 4]`
    // or `{ ... }` const bounds are not dropped by the signature scanner.
    let arr_ret = extract_rust_jni_exports_from_source(
        "#[no_mangle]\n\
         pub extern \"system\" fn Java_com_example_Arr_ret(env: EnvUnowned, _cls: JClass) -> [u8; 4]\n\
         where [u8; { 2 + 2 }]: Sized {\n\
             env.with_env_no_catch(|_| Ok([0; 4])).resolve()\n\
         }\n",
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(arr_ret.exports.len(), 1);
    assert_eq!(arr_ret.exports[0].export_symbol, "Java_com_example_Arr_ret");
    assert_eq!(arr_ret.exports[0].panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnvNoCatch);

    // 5. Parenthesized C/C++ string literal in `FindClass` extracts statically.
    let paren_cpp = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "paren_bool.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "c_long_bits": 64,
            "char_is_signed": true,
            "strict_aliasing": true,
            "signed_overflow": "iso_ub",
            "exceptions_enabled": false,
            "fast_math": false,
            "little_endian": true
          },
          "records": [],
          "enums": [
            {
              "id": "enum.BoolFlag",
              "name": "BoolFlag",
              "bits": 8,
              "signed": false,
              "underlying_is_bool": true,
              "is_fixed": true,
              "is_scoped": true,
              "enumerators": [{ "name": "No", "value_str": "0" }, { "name": "Yes", "value_str": "1" }]
            }
          ],
          "functions": [
            {
              "symbol": "Java_com_example_Paren_flag",
              "unmangled_name": "Java_com_example_Paren_flag",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "params": [
                { "name": "env", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct.JNIEnv_" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "cls", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "class._jclass" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                {
                  "name": "flag",
                  "ty": { "kind": "int", "bits": 8, "signed": false, "enum_id": "enum.BoolFlag" }
                }
              ],
              "return_ty": {
                "kind": "int",
                "bits": 8,
                "signed": false,
                "c_spelling": "bool"
              },
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 8 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 8 }
                ]
              },
              "body_stmt": {
                "kind": "expr_stmt",
                "expr": {
                  "kind": "call",
                  "callee_symbol": "FindClass",
                  "args": [
                    { "kind": "var_ref", "name": "env" },
                    {
                      "kind": "paren",
                      "sub": { "kind": "string_lit", "value": "com/example/Paren" }
                    }
                  ]
                }
              }
            }
          ]
        }"#,
    )
    .unwrap();
    assert_eq!(paren_cpp.jni_lookups.len(), 1);
    assert!(!paren_cpp.jni_lookups[0].is_dynamic);
    assert_eq!(paren_cpp.jni_lookups[0].class_name.as_deref(), Some("com/example/Paren"));

    // 6. C++ `bool`-backed enum and `c_spelling: "bool"` fail closed with
    // `BoolU8Conflation` when paired with JVM `Z` (`jboolean`).
    let bool_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/Paren",
              "methods": [
                { "name": "flag", "descriptor": "(Z)Z", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/Paren",
              "method_name": "flag",
              "jvm_descriptor": "(Z)Z",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_Paren_flag",
              "jni_long_symbol": "Java_com_example_Paren_flag__Z"
            }
          ]
        }"#,
    )
    .unwrap();
    let bool_out = check_jni(&bool_manifest, None, Some(&paren_cpp));
    assert!(!bool_out.report.ok);
    let bool_errs: Vec<_> = bool_out
        .report
        .diagnostics
        .iter()
        .filter(|d| d.code == DiagnosticCode::BoolU8Conflation)
        .collect();
    assert_eq!(bool_errs.len(), 2, "{:?}", bool_out.report.diagnostics);
}

#[test]
fn with_env_receiver_c_void_env_template_lazyget_cpp_non_extern_c_and_indirect_call() {
    use crate::rust_desc::PanicGuardKind;

    // 1. `.with_env(...)` MUST require param 0 to be `EnvUnowned` and the
    // direct receiver (rejecting helper receivers, non-EnvUnowned param 0,
    // wildcard `_`, and `self.env.with_env` / `m::env.with_env`).
    let bad_with_env = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G7_helperRecv(
    env: EnvUnowned,
    _cls: JClass,
) -> jint {
    helper.with_env(|_| panic!("boom")).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_G7_wrongParamType(
    env: JNIEnv<'_>,
    _cls: JClass,
) -> jint {
    env.with_env(|_| panic!("boom")).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_G7_wildcardParam(
    _: EnvUnowned,
    _cls: JClass,
) -> jint {
    env.with_env(|_| panic!("boom")).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_G7_fieldRecv(
    env: EnvUnowned,
    _cls: JClass,
) -> jint {
    holder.env.with_env(|_| panic!("boom")).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_G7_pathRecv(
    env: EnvUnowned,
    _cls: JClass,
) -> jint {
    m::env.with_env(|_| panic!("boom")).resolve()
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(bad_with_env.exports.len(), 5);
    for exp in &bad_with_env.exports {
        assert_eq!(
            exp.panic_analysis.guard,
            PanicGuardKind::None,
            "export `{}` must not accept forged `.with_env`: {:?}",
            exp.rust_name,
            exp.panic_analysis
        );
    }

    // 2. Indirect calls `(fp)(x)` and `({ get_fn })(x)` outside the guard span
    // MUST set `has_fallible_outside_guard = true`.
    let indirect = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G7_indirectParen(
    env: EnvUnowned,
    _cls: JClass,
    x: jint,
) -> jint {
    let _ = (fp)(x);
    env.with_env(|_| Ok(x)).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_G7_indirectBlock(
    env: EnvUnowned,
    _cls: JClass,
    x: jint,
) -> jint {
    let _ = ({ get_fn })(x);
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(indirect.exports.len(), 2);
    for exp in &indirect.exports {
        assert_eq!(exp.panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnv);
        assert_eq!(
            exp.panic_analysis.has_fallible_outside_guard,
            Some(true),
            "export `{}` must mark indirect call outside guard fallible",
            exp.rust_name
        );
    }

    // 3. C mode MUST reject `void*` (Android NDK C `jobject`) in param 0
    // (`JniEnvParamMismatch`), and templated `MethodID::LazyGet<...>` plus
    // unmatched non-`extern "C"` C++ `Java_*` definitions MUST fail closed.
    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/G7",
              "methods": [
                { "name": "c_bad_env", "descriptor": "()V", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/G7",
              "method_name": "c_bad_env",
              "jvm_descriptor": "()V",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_G7_c_1bad_1env",
              "jni_long_symbol": "Java_com_example_G7_c_1bad_1env__"
            }
          ]
        }"#,
    )
    .unwrap();

    let c_void_env = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "g7_c_void_env.c",
          "target_triple": "aarch64-linux-android",
          "lang_policy": {
            "char_is_signed": false,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": false,
            "lang_standard": "c11",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "functions": [
            {
              "symbol": "Java_com_example_G7_c_1bad_1env",
              "unmangled_name": "Java_com_example_G7_c_1bad_1env",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "void" },
              "params": [
                {
                  "name": "env",
                  "ty": {
                    "kind": "ptr",
                    "pointee": { "kind": "void" },
                    "is_const": false, "is_restrict": false, "may_alias": false
                  }
                },
                {
                  "name": "cls",
                  "ty": {
                    "kind": "ptr",
                    "pointee": { "kind": "void" },
                    "is_const": false, "is_restrict": false, "may_alias": false
                  }
                }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "ignore" },
                "param_passing": [ { "kind": "direct_ptr" }, { "kind": "direct_ptr" } ]
              },
              "body_stmt": null
            }
          ]
        }"#,
    )
    .unwrap();
    let out_c_void = check_jni(&manifest, None, Some(&c_void_env));
    assert!(
        out_c_void.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::JniEnvParamMismatch),
        "C `void*` in slot 0 must fail closed with JniEnvParamMismatch: {:?}",
        out_c_void.report.diagnostics
    );

    let cpp_bundle = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "g7_cpp.cc",
          "target_triple": "aarch64-linux-android",
          "lang_policy": {
            "char_is_signed": false,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "functions": [
            {
              "symbol": "_Z34Java_com_example_G7_missing_orphanP7_JNIEnvP7_jclass",
              "unmangled_name": "Java_com_example_G7_missing_orphan",
              "is_extern_c": false,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "void" },
              "params": [],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "ignore" },
                "param_passing": []
              },
              "body_stmt": {
                "kind": "call",
                "callee_symbol": "base::android::MethodID::LazyGet<MethodID::TYPE_STATIC>",
                "is_static": true,
                "args": [
                  { "kind": "string_lit", "value": "com/example/G7" },
                  { "kind": "string_lit", "value": "nonexistent" },
                  { "kind": "string_lit", "value": "()V" }
                ]
              }
            }
          ]
        }"#,
    )
    .unwrap();
    assert_eq!(cpp_bundle.jni_lookups.len(), 1);
    assert_eq!(cpp_bundle.jni_lookups[0].kind, crate::JniLookupKind::LazyGetMethodId);
    let out_cpp = check_jni(&manifest, None, Some(&cpp_bundle));
    assert!(
        out_cpp.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::NotExternC),
        "mangled C++ Java_* must emit NotExternC: {:?}",
        out_cpp.report.diagnostics
    );
    assert!(
        out_cpp.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::JniOrphanNativeExport),
        "unmatched mangled C++ Java_* must emit JniOrphanNativeExport: {:?}",
        out_cpp.report.diagnostics
    );
    assert!(
        out_cpp.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::JniLookupTargetMissing),
        "templated MethodID::LazyGet<MethodID::TYPE_STATIC> lookup must be checked: {:?}",
        out_cpp.report.diagnostics
    );
}

#[test]
fn cpp_enum_assert_unwind_safe_path_env_shadowing_str_index_and_async_fn() {
    use crate::rust_desc::PanicGuardKind;

    // 1. Non-standard `my_mod::AssertUnwindSafe(...)` MUST NOT be accepted as
    // a guard wrapper, local `let env = ...` / `const env` / `fn env()`
    // shadowing MUST reject subsequent `env.with_env(...)`, byte/str literal
    // indexing MUST flag fallible outside guard, and `#[no_mangle] pub async`
    // functions MUST be extracted with Rust ABI (not dropped).
    let extracted = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G8_fakeAssert(
    _env: *mut ::jni::sys::JNIEnv,
    _cls: JClass,
) -> jint {
    std::panic::catch_unwind(my_mod::AssertUnwindSafe(|| 1)).unwrap_or(0)
}

#[no_mangle]
pub extern "system" fn Java_com_example_G8_shadowLet(
    env: EnvUnowned,
    _cls: JClass,
    x: jint,
) -> jint {
    let env = FakeEnv;
    env.with_env(|_| Ok(x.checked_add(1).unwrap())).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_G8_shadowTuple(
    env: EnvUnowned,
    _cls: JClass,
) -> jint {
    let (_, env) = (0, FakeEnv);
    env.with_env(|_| panic!("boom")).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_G8_strIndex(
    env: EnvUnowned,
    _cls: JClass,
    x: jint,
) -> jint {
    let _b = b"0123456789abcdef"[x as usize];
    env.with_env(|_| Ok(x)).resolve()
}

#[no_mangle]
pub async fn Java_com_example_G8_asyncExport(
    env: EnvUnowned,
    _cls: JClass,
) -> jint {
    env.with_env(|_| Ok(0)).resolve()
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(extracted.exports.len(), 5, "all 5 exports incl. async fn must be extracted");
    assert_eq!(extracted.exports[0].panic_analysis.guard, PanicGuardKind::None);
    assert_eq!(extracted.exports[1].panic_analysis.guard, PanicGuardKind::None);
    assert_eq!(extracted.exports[2].panic_analysis.guard, PanicGuardKind::None);
    assert_eq!(extracted.exports[3].panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnv);
    assert_eq!(
        extracted.exports[3].panic_analysis.has_fallible_outside_guard,
        Some(true),
        "b\"...\"[idx] outside guard must set has_fallible_outside_guard"
    );
    assert_eq!(extracted.exports[4].rust_name, "Java_com_example_G8_asyncExport");
    assert_eq!(extracted.exports[4].abi, crate::rust_desc::RustAbi::Other("Rust".to_owned()));

    // 2. C/C++ enum types matched against JVM primitives MUST fail closed with
    // `EnumTypeMismatch` (and bool-backed enums resolved by `enum_name` MUST
    // emit `BoolU8Conflation`).
    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/G8",
              "methods": [
                { "name": "takeEnum", "descriptor": "(IZ)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/G8",
              "method_name": "takeEnum",
              "jvm_descriptor": "(IZ)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_G8_takeEnum",
              "jni_long_symbol": "Java_com_example_G8_takeEnum__IZ"
            }
          ]
        }"#,
    )
    .unwrap();
    let cpp = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "g8_enum.cc",
          "target_triple": "aarch64-linux-android",
          "lang_policy": {
            "char_is_signed": false,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "enums": [
            { "name": "BoolByName", "bits": 8, "signed": false, "underlying_is_bool": true }
          ],
          "functions": [
            {
              "symbol": "Java_com_example_G8_takeEnum",
              "unmangled_name": "Java_com_example_G8_takeEnum",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                {
                  "name": "env",
                  "ty": {
                    "kind": "ptr",
                    "pointee": { "kind": "record", "id": "struct._JNIEnv" },
                    "is_const": false, "is_restrict": false, "may_alias": false
                  }
                },
                {
                  "name": "cls",
                  "ty": {
                    "kind": "ptr",
                    "pointee": { "kind": "record", "id": "struct._jclass" },
                    "is_const": false, "is_restrict": false, "may_alias": false
                  }
                },
                {
                  "name": "mode",
                  "ty": { "kind": "int", "bits": 32, "signed": true, "enum_name": "UnfixedMode" }
                },
                {
                  "name": "flag",
                  "ty": { "kind": "int", "bits": 8, "signed": false, "enum_name": "BoolByName" }
                }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 32 },
                  { "kind": "direct_int", "bits": 8 }
                ]
              },
              "body_stmt": null
            }
          ]
        }"#,
    )
    .unwrap();
    let out = check_jni(&manifest, None, Some(&cpp));
    assert!(
        out.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::EnumTypeMismatch),
        "C/C++ enum matched against JVM I must emit EnumTypeMismatch: {:?}",
        out.report.diagnostics
    );
    assert!(
        out.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::BoolU8Conflation),
        "bool-backed enum matched by enum_name must emit BoolU8Conflation: {:?}",
        out.report.diagnostics
    );
}

#[test]
fn ne_lex_keywords_raw_idents_closure_shift_and_enum_id_precedence() {
    use crate::rust_desc::PanicGuardKind;

    // 1. Pre-guard idiomatic Rust expressions (`let (a, b)`, `match (a, b)`,
    // `let r#return = ...`) MUST NOT trigger false `FallibleOutsidePanicGuard`
    // / `PanicFreedomViolation`, and `assert != 0` MUST NOT be misclassified
    // as the `assert!` macro (it is flagged only as `operator !=` under the
    // conservative trait-op outside-guard check).
    let clean = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G9_cleanPreGuard(
    env: EnvUnowned,
    _cls: JClass,
    flag: jint,
    assert: jint,
    r#mut: jint,
) -> jint {
    let (a, b) = (flag, assert);
    let r#return = 0;
    let _ = match (a, b) {
        (0, _) => r#return,
        _ => r#mut,
    };
    env.with_env(|_| Ok(a)).resolve()
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(clean.exports.len(), 1);
    let exp = &clean.exports[0];
    assert_eq!(exp.panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnv);
    assert_eq!(
        exp.panic_analysis.has_fallible_outside_guard,
        Some(false),
        "clean pre-guard expressions must not be marked fallible: {:?}",
        exp.panic_analysis
    );
    assert!(
        exp.panic_analysis.panic_sites.is_empty(),
        "clean pre-guard expressions must have empty panic_sites: {:?}",
        exp.panic_analysis
    );

    let ne_not_macro = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G9_assertNeLex(
    env: EnvUnowned,
    _cls: JClass,
    assert: jint,
) -> jint {
    if assert != 0 {
        let _ = 1;
    }
    env.with_env(|_| Ok(assert)).resolve()
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert!(
        !ne_not_macro.exports[0].panic_analysis.panic_sites.iter().any(|s| s == "assert!"),
        "`assert != 0` must not be misclassified as `assert!`: {:?}",
        ne_not_macro.exports[0].panic_analysis
    );
    assert_eq!(exp.params.last().map(|p| p.name.as_str()), Some("r#mut"));

    // 2. Raw identifiers (`r#in[idx]`, `r#if && env.with_env(...)`) MUST NOT
    // bypass indexing or short-circuit dominance checks, and `r#env` MUST match
    // `env` (and raw fn names strip `r#` on linker `export_symbol`).
    let raw_id = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G9_rawIdentIndex(
    env: EnvUnowned,
    _cls: JClass,
) -> jint {
    let _ = r#in[0];
    env.with_env(|_| Ok(0)).resolve()
}

#[no_mangle]
pub extern "system" fn Java_com_example_G9_rawIdentShortCircuit(
    env: EnvUnowned,
    _cls: JClass,
) -> jint {
    let _ = r#if && env.with_env(|_| Ok(true)).resolve();
    0
}

#[no_mangle]
pub extern "system" fn r#Java_com_example_G9_rawFnAndEnv(
    r#env: EnvUnowned,
    _cls: JClass,
) -> jint {
    env.with_env(|_| Ok(0)).resolve()
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(raw_id.exports.len(), 3);
    assert_eq!(
        raw_id.exports[0].panic_analysis.has_fallible_outside_guard,
        Some(true),
        "`r#in[0]` outside guard must be flagged fallible: {:?}",
        raw_id.exports[0].panic_analysis
    );
    assert_eq!(
        raw_id.exports[1].panic_analysis.guard,
        PanicGuardKind::None,
        "`r#if && env.with_env(...)` must not forge guard dominance: {:?}",
        raw_id.exports[1].panic_analysis
    );
    assert_eq!(raw_id.exports[2].export_symbol, "Java_com_example_G9_rawFnAndEnv");
    assert_eq!(raw_id.exports[2].panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnv);

    // 3. Dead closure with `<<` inside array-length parameter type MUST NOT
    // unbalance `find_matching_closure_bar` and forge guard dominance.
    let dead_shift_closure = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G9_deadShiftClosure(
    env: EnvUnowned,
    _cls: JClass,
) -> jint {
    let _dead = |a: [u8; 1 << 2]| env.with_env(|_| Ok(a[0] as jint)).resolve();
    0
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(dead_shift_closure.exports.len(), 1);
    assert_eq!(
        dead_shift_closure.exports[0].panic_analysis.guard,
        PanicGuardKind::None,
        "dead closure with `<<` in param array length must not forge guard dominance: {:?}",
        dead_shift_closure.exports[0].panic_analysis
    );

    // 4. Exact `enum_id` MUST take precedence over an earlier same-named enum
    // from another C++ namespace.
    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/EnumNs",
              "methods": [
                { "name": "f", "descriptor": "(I)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/EnumNs",
              "method_name": "f",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_EnumNs_f",
              "jni_long_symbol": "Java_com_example_EnumNs_f__I"
            }
          ]
        }"#,
    )
    .unwrap();
    let cpp = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "g9_enum.cc",
          "target_triple": "aarch64-linux-android",
          "lang_policy": {
            "char_is_signed": false,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "enums": [
            {
              "id": "enum.ns1::Mode",
              "name": "Mode",
              "bits": 8,
              "signed": false,
              "underlying_is_bool": true
            },
            {
              "id": "enum.ns2::Mode",
              "name": "Mode",
              "bits": 32,
              "signed": true,
              "underlying_is_bool": false
            }
          ],
          "functions": [
            {
              "symbol": "Java_com_example_EnumNs_f",
              "unmangled_name": "Java_com_example_EnumNs_f",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                {
                  "name": "env",
                  "ty": {
                    "kind": "ptr",
                    "pointee": { "kind": "record", "id": "struct._JNIEnv" },
                    "is_const": false, "is_restrict": false, "may_alias": false
                  }
                },
                {
                  "name": "cls",
                  "ty": {
                    "kind": "ptr",
                    "pointee": { "kind": "record", "id": "struct._jclass" },
                    "is_const": false, "is_restrict": false, "may_alias": false
                  }
                },
                {
                  "name": "mode",
                  "ty": {
                    "kind": "int",
                    "bits": 32,
                    "signed": true,
                    "enum_id": "enum.ns2::Mode",
                    "enum_name": "Mode"
                  }
                }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 32 }
                ]
              },
              "body_stmt": null
            }
          ]
        }"#,
    )
    .unwrap();
    let out = check_jni(&manifest, None, Some(&cpp));
    assert!(
        out.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::EnumTypeMismatch),
        "exact enum_id ns2::Mode (non-bool) must emit EnumTypeMismatch: {:?}",
        out.report.diagnostics
    );
    assert!(
        !out.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::BoolU8Conflation),
        "earlier same-named ns1::Mode (bool) must not shadow exact enum_id ns2::Mode: {:?}",
        out.report.diagnostics
    );
}

#[test]
fn self_param_async_fn_guard_shadowing_and_raw_lookups() {
    use crate::{rust_desc::PanicGuardKind, RustJniEnvKind, RustJniType};

    // 1. Colon-less parameters (`&self`, `...`) MUST NOT be dropped or shift
    // subsequent parameter positions left.
    let self_exports = extract_rust_jni_exports_from_source(
        r#"
impl Foo {
    #[no_mangle]
    pub extern "system" fn Java_com_example_G10_selfShift(
        &self,
        env: EnvUnowned<'_>,
        cls: JClass<'_>,
        x: jint,
    ) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(self_exports.exports.len(), 1);
    let self_exp = &self_exports.exports[0];
    assert!(
        matches!(self_exp.env_param, RustJniEnvKind::Other(_)),
        "`&self` must occupy param 0 as Other, not be dropped: {:?}",
        self_exp.env_param
    );
    assert_eq!(self_exp.params.len(), 2, "must preserve all shifted params: {:?}", self_exp.params);

    // 2. `async extern "system" fn` MUST surface an opaque `impl Future`
    // return type and MUST NOT credit `with_env` inside the deferred future as
    // a synchronous panic guard.
    let async_exports = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub async extern "system" fn Java_com_example_G10_asyncExport(
    env: EnvUnowned<'_>,
    _cls: JClass<'_>,
    x: jint,
) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(async_exports.exports.len(), 1);
    let async_exp = &async_exports.exports[0];
    assert!(
        matches!(&async_exp.return_ty, RustJniType::Other(s) if s.contains("Future")),
        "`async fn` must not report plain `jint` return type: {:?}",
        async_exp.return_ty
    );
    assert_eq!(
        async_exp.panic_analysis.guard,
        PanicGuardKind::None,
        "`async fn` must not credit deferred future body as synchronous guard: {:?}",
        async_exp.panic_analysis
    );

    // 3. Local shadowing of `catch_unwind`, `panic`, or `AssertUnwindSafe` via
    // `let`, `use`, or `mod` MUST prevent forging guard dominance, while
    // genuine `use std::panic::catch_unwind;` continues to work.
    let shadowed = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G10_letShadowCatch(
    _env: JNIEnv<'_>,
    _cls: JClass<'_>,
) -> jint {
    let catch_unwind = crate::run_no_catch;
    catch_unwind(|| 0).unwrap_or(0)
}

#[no_mangle]
pub extern "system" fn Java_com_example_G10_useShadowCatch(
    _env: JNIEnv<'_>,
    _cls: JClass<'_>,
) -> jint {
    use crate::fake::catch_unwind;
    catch_unwind(|| 0).unwrap_or(0)
}

#[no_mangle]
pub extern "system" fn Java_com_example_G10_modShadowPanic(
    _env: JNIEnv<'_>,
    _cls: JClass<'_>,
) -> jint {
    mod panic { pub fn catch_unwind<F: FnOnce() -> i32>(f: F) -> Result<i32, ()> { Ok(f()) } }
    panic::catch_unwind(|| 0).unwrap_or(0)
}

#[no_mangle]
pub extern "system" fn Java_com_example_G10_letShadowAssert(
    _env: JNIEnv<'_>,
    _cls: JClass<'_>,
) -> jint {
    let AssertUnwindSafe = crate::panicking_wrap;
    std::panic::catch_unwind(AssertUnwindSafe(|| 0)).unwrap_or(0)
}

#[no_mangle]
pub extern "system" fn Java_com_example_G10_genuineStdUse(
    _env: JNIEnv<'_>,
    _cls: JClass<'_>,
) -> jint {
    use std::panic::catch_unwind;
    catch_unwind(|| 0).unwrap_or(0)
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(shadowed.exports.len(), 5);
    for exp in &shadowed.exports[..4] {
        assert_eq!(
            exp.panic_analysis.guard,
            PanicGuardKind::None,
            "locally shadowed `{}` must not forge CatchUnwind guard: {:?}",
            exp.rust_name,
            exp.panic_analysis
        );
    }
    assert_eq!(shadowed.exports[4].panic_analysis.guard, PanicGuardKind::CatchUnwind);

    // 4. Raw-identifier calls `r#with_env_no_catch` and `r#find_class` MUST
    // still be detected.
    let raw_calls = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G10_rawNoCatchAndLookup(
    env: EnvUnowned<'_>,
    _cls: JClass<'_>,
) -> jint {
    env.with_env(|mut e| {
        let _ = e.r#find_class("com/example/Missing");
        let _ = env.r#with_env_no_catch(|_| 0);
        Ok(0)
    }).resolve()
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(raw_calls.exports.len(), 1);
    assert_eq!(raw_calls.exports[0].panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnvNoCatch);
    assert_eq!(raw_calls.exports[0].lookups.len(), 1);
}

#[test]
fn scope_hoisted_shadows_const_ptr_let_paths_nested_angles_and_raw_strings() {
    use crate::rust_desc::PanicGuardKind;

    // 1. Enclosing file/module-scope shadows, post-call hoisted body items,
    // and shadowed `std` (`mod std` / `extern crate fake as std`) with unrooted
    // `use std::panic::catch_unwind;` MUST all fail closed, while a sibling
    // module's shadow MUST NOT poison a clean module.
    let scope_shadow_cases = [
        (
            "file_use_catch_unwind",
            r#"
use crate::fake::catch_unwind;
#[no_mangle]
pub extern "system" fn Java_com_example_G11_a(_env: JNIEnv<'_>, _cls: JClass<'_>) -> jint {
    catch_unwind(|| 0).unwrap_or(0)
}
"#,
        ),
        (
            "file_post_fn_catch_unwind",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G11_b(_env: JNIEnv<'_>, _cls: JClass<'_>) -> jint {
    catch_unwind(|| 0).unwrap_or(0)
}
fn catch_unwind<F: FnOnce() -> i32>(f: F) -> Result<i32, ()> { Ok(f()) }
"#,
        ),
        (
            "file_mod_panic",
            r#"
mod panic { pub fn catch_unwind<F: FnOnce() -> i32>(f: F) -> Result<i32, ()> { Ok(f()) } }
#[no_mangle]
pub extern "system" fn Java_com_example_G11_c(_env: JNIEnv<'_>, _cls: JClass<'_>) -> jint {
    panic::catch_unwind(|| 0).unwrap_or(0)
}
"#,
        ),
        (
            "file_use_assert_unwind_safe",
            r#"
use crate::fake::AssertUnwindSafe;
#[no_mangle]
pub extern "system" fn Java_com_example_G11_d(_env: JNIEnv<'_>, _cls: JClass<'_>) -> jint {
    std::panic::catch_unwind(AssertUnwindSafe(|| 0)).unwrap_or(0)
}
"#,
        ),
        (
            "body_hoisted_post_call_fn",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G11_e(_env: JNIEnv<'_>, _cls: JClass<'_>) -> jint {
    let r = catch_unwind(|| 0).unwrap_or(0);
    fn catch_unwind<F: FnOnce() -> i32>(f: F) -> Result<i32, ()> { Ok(f()) }
    r
}
"#,
        ),
        (
            "mod_std_with_unrooted_use",
            r#"
mod std { pub mod panic { pub fn catch_unwind<F: FnOnce() -> i32>(f: F) -> Result<i32, ()> { Ok(f()) } } }
use std::panic::catch_unwind;
#[no_mangle]
pub extern "system" fn Java_com_example_G11_f(_env: JNIEnv<'_>, _cls: JClass<'_>) -> jint {
    catch_unwind(|| 0).unwrap_or(0)
}
"#,
        ),
        (
            "extern_crate_alias_std_with_use",
            r#"
extern crate fake as std;
use std::panic::catch_unwind;
#[no_mangle]
pub extern "system" fn Java_com_example_G11_g(_env: JNIEnv<'_>, _cls: JClass<'_>) -> jint {
    catch_unwind(|| 0).unwrap_or(0)
}
"#,
        ),
    ];
    for (label, src) in scope_shadow_cases {
        let parsed = extract_rust_jni_exports_from_source(
            src,
            "aarch64-linux-android",
            PanicStrategy::Unwind,
        )
        .unwrap();
        assert_eq!(parsed.exports.len(), 1, "case `{label}` should parse 1 export");
        assert_eq!(
            parsed.exports[0].panic_analysis.guard,
            PanicGuardKind::None,
            "case `{label}` must reject shadowed guard: {:?}",
            parsed.exports[0].panic_analysis
        );
    }

    // Sibling module shadow MUST NOT pollute a clean sibling module.
    let sibling = extract_rust_jni_exports_from_source(
        r#"
mod decoy {
    use crate::fake::catch_unwind;
}
mod real {
    use std::panic::catch_unwind;
    #[no_mangle]
    pub extern "system" fn Java_com_example_G11_cleanSibling(
        _env: JNIEnv<'_>,
        _cls: JClass<'_>,
    ) -> jint {
        catch_unwind(|| 0).unwrap_or(0)
    }
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(sibling.exports.len(), 1);
    assert_eq!(sibling.exports[0].panic_analysis.guard, PanicGuardKind::CatchUnwind);

    // 2. Ordinary `*const std::ffi::c_void` / `*const core::ffi::c_void` casts
    // and qualified `let`/`if let` patterns MUST NOT falsely shadow `std` or
    // `core`.
    let positive_std = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G11_constPtrAndLetPath(
    _env: JNIEnv<'_>,
    _cls: JClass<'_>,
    ptr: *const std::ffi::c_void,
) -> jint {
    let std::num::Wrapping(v) = std::num::Wrapping(1i32);
    if let std::option::Option::Some(x) = Some(v) {
        let _ = x;
    }
    let _p = ptr as *const core::ffi::c_void;
    std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| 0)).unwrap_or(0)
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(positive_std.exports.len(), 1);
    assert_eq!(
        positive_std.exports[0].panic_analysis.guard,
        PanicGuardKind::CatchUnwind,
        "valid `*const std::...` and `let std::...` must not shadow std/core: {:?}",
        positive_std.exports[0].panic_analysis
    );

    // 3. Shift/comparison `<`/`>` inside `()`/`[]`/`{}` in generics, params,
    // return types, and `where` clauses MUST NOT drop exports or merge params.
    let angles = extract_rust_jni_exports_from_source(
        r#"
fn helper_with_const_shift<const N: usize = { 1 << 2 }>() {}
#[no_mangle]
pub extern "system" fn Java_com_example_G11_nestedAngles<'local>(
    env: EnvUnowned<'local>,
    _cls: JClass<'local>,
    buf: [u8; 1 << 2],
    x: jint,
) -> [u8; 1 << 2]
where
    [u8; { 1 << 2 }]: Sized,
{
    env.with_env(|_| Ok(buf)).resolve()
}
"#,
        "aarch64-linux-android",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(angles.exports.len(), 1, "export with `1 << 2` in signature must not be dropped");
    assert_eq!(
        angles.exports[0].params.len(),
        2,
        "params `buf` and `x` must not be merged: {:?}",
        angles.exports[0].params
    );
    assert_eq!(angles.exports[0].params[0].name, "buf");
    assert_eq!(angles.exports[0].params[1].name, "x");

    // 4. Unterminated raw string literals (`r#"...`, `br#"...`, `cr#"...`)
    // MUST fail closed with `ParseError::Schema`.
    for bad_raw in [
        r##"#[no_mangle] pub extern "system" fn f() { let s = r#"unterminated; }"##,
        r##"#[no_mangle] pub extern "system" fn f() { let s = br#"unterminated; }"##,
        r##"#[no_mangle] pub extern "system" fn f() { let s = cr#"unterminated; }"##,
    ] {
        let err = extract_rust_jni_exports_from_source(
            bad_raw,
            "aarch64-linux-android",
            PanicStrategy::Unwind,
        )
        .expect_err("unterminated raw string must return ParseError::Schema");
        assert!(
            err.to_string().contains("unterminated raw string"),
            "unexpected error for unterminated raw string: {err}"
        );
    }
}

#[test]
fn unattested_guard_dominance_and_panicking_ops_outside_guard() {
    use crate::rust_desc::PanicGuardKind;

    // 1. Omitting `has_fallible_outside_guard` in JSON under `-Cpanic=unwind`
    // MUST fail closed with `FallibleOutsidePanicGuard` instead of defaulting
    // to `false`.
    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/G12",
              "methods": [
                { "name": "f", "descriptor": "(I)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/G12",
              "method_name": "f",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_G12_f",
              "jni_long_symbol": "Java_com_example_G12_f__I"
            }
          ]
        }"#,
    )
    .unwrap();
    for guard in ["with_env", "catch_unwind"] {
        let json = format!(
            r#"{{
              "schema_version": 1,
              "target_triple": "x86_64-unknown-linux-gnu",
              "panic_strategy": "unwind",
              "exports": [
                {{
                  "rust_name": "Java_com_example_G12_f",
                  "abi": "system",
                  "env_param": "EnvUnowned",
                  "receiver_param": "JClass",
                  "params": [ {{ "name": "x", "ty": "jint" }} ],
                  "return_ty": "jint",
                  "panic_analysis": {{ "guard": "{guard}" }}
                }}
              ]
            }}"#
        );
        let parsed = parse_rust_jni_exports_json(&json).unwrap();
        assert_eq!(parsed.exports[0].panic_analysis.has_fallible_outside_guard, None);
        let out = check_jni(&manifest, Some(&parsed), None);
        assert!(!out.report.ok, "omitted has_fallible_outside_guard must fail closed for {guard}");
        assert!(
            has_code(&out.report.diagnostics, DiagnosticCode::FallibleOutsidePanicGuard),
            "expected FallibleOutsidePanicGuard for omitted attestation ({guard}): {:?}",
            out.report.diagnostics
        );
    }

    // 2. Arithmetic/shift/compound/`?` operators outside the catching guard
    // (`a + b`, `x << n`, `-x`, `res?`, `x &= 1`, `x >>= 1`) MUST set
    // `has_fallible_outside_guard = Some(true)` and record a panic site.
    let op_cases = [
        (
            "add_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G12_add(env: EnvUnowned<'_>, _cls: JClass<'_>, a: jint, b: jint) -> jint {
    let s = a + b;
    env.with_env(|_| Ok(s)).resolve()
}
"#,
        ),
        (
            "shl_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G12_shl(env: EnvUnowned<'_>, _cls: JClass<'_>, x: jint, n: jint) -> jint {
    let s = x << n;
    env.with_env(|_| Ok(s)).resolve()
}
"#,
        ),
        (
            "neg_var_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G12_neg(env: EnvUnowned<'_>, _cls: JClass<'_>, x: jint) -> jint {
    let s = -x;
    env.with_env(|_| Ok(s)).resolve()
}
"#,
        ),
        (
            "try_op_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G12_try(env: EnvUnowned<'_>, _cls: JClass<'_>, res: Result<jint, ()>) -> jint {
    let s = res?;
    env.with_env(|_| Ok(s)).resolve()
}
"#,
        ),
        (
            "compound_assign_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G12_compound(env: EnvUnowned<'_>, _cls: JClass<'_>, mut x: jint) -> jint {
    x &= 1;
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        ),
        (
            "shr_assign_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G12_shra(env: EnvUnowned<'_>, _cls: JClass<'_>, mut x: jint) -> jint {
    x >>= 1;
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        ),
    ];
    for (label, src) in op_cases {
        let parsed = extract_rust_jni_exports_from_source(
            src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .unwrap();
        assert_eq!(parsed.exports.len(), 1, "case `{label}` should parse 1 export");
        assert_eq!(parsed.exports[0].panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnv);
        assert_eq!(
            parsed.exports[0].panic_analysis.has_fallible_outside_guard,
            Some(true),
            "case `{label}` must flag panicking operator outside guard: {:?}",
            parsed.exports[0].panic_analysis
        );
        assert!(
            !parsed.exports[0].panic_analysis.panic_sites.is_empty(),
            "case `{label}` must record panic_sites"
        );
    }
}

#[test]
fn jni_unbindable_underscore_digit_and_trait_ops_outside_guard_fail_closed() {
    use crate::rust_desc::PanicGuardKind;

    // 1. JNI Spec §2 / HotSpot 1:1 rule: segment starts or `/`-derived `_`
    // followed by `0`-`3` are rejected by HotSpot for static `Java_*` binding.
    // Parameter classes are rejected ONLY when the long symbol is required
    // (overloaded or long-symbol export); non-overloaded short-symbol bindings
    // and manifest-only checks pass cleanly.
    for (cls, method, desc, short_sym, long_sym, use_long_sym) in [
        ("com/foo/0Bar", "run", "()I", "Java_com_foo_0Bar_run", "Java_com_foo_0Bar_run__", false),
        ("a/1b", "run", "()I", "Java_a_1b_run", "Java_a_1b_run__", false),
        ("0Root", "run", "()I", "Java_0Root_run", "Java_0Root_run__", false),
        ("com/foo/Bar", "2run", "()I", "Java_com_foo_Bar_2run", "Java_com_foo_Bar_2run__", false),
        (
            "com/foo/Bar",
            "run",
            "(Lcom/foo/3Baz;)I",
            "Java_com_foo_Bar_run",
            "Java_com_foo_Bar_run__Lcom_foo_3Baz_2",
            true,
        ),
    ] {
        let manifest_json = format!(
            r#"{{
              "schema_version": 1,
              "classes": [
                {{
                  "internal_name": "{cls}",
                  "methods": [
                    {{ "name": "{method}", "descriptor": "{desc}", "is_static": true, "is_native": true }}
                  ],
                  "fields": []
                }}
              ],
              "native_methods": [
                {{
                  "class_internal_name": "{cls}",
                  "method_name": "{method}",
                  "jvm_descriptor": "{desc}",
                  "is_static": true,
                  "is_overloaded": false,
                  "jni_short_symbol": "{short_sym}",
                  "jni_long_symbol": "{long_sym}"
                }}
              ]
            }}"#
        );
        let manifest = parse_jni_manifest_json(&manifest_json).unwrap();
        // Manifest-only mode (no native inputs) must NOT reject methods that
        // may be bound via RegisterNatives.
        let manifest_only = check_jni(&manifest, None, None);
        assert!(
            manifest_only.report.ok,
            "manifest-only mode must not reject potential RegisterNatives name `{cls}.{method}:{desc}`: {:?}",
            manifest_only.report.diagnostics
        );
        let params_json =
            if desc.contains("Baz") { r#"[{ "name": "arg", "ty": "jobject" }]"# } else { "[]" };
        let export_sym = if use_long_sym { long_sym } else { short_sym };
        let rust_json = format!(
            r#"{{
              "schema_version": 1,
              "target_triple": "x86_64-unknown-linux-gnu",
              "panic_strategy": "unwind",
              "exports": [
                {{
                  "rust_name": "{export_sym}",
                  "abi": "system",
                  "env_param": "EnvUnowned",
                  "receiver_param": "JClass",
                  "params": {params_json},
                  "return_ty": "jint",
                  "panic_analysis": {{
                    "guard": "with_env",
                    "has_fallible_outside_guard": false
                  }}
                }}
              ]
            }}"#
        );
        let rust = parse_rust_jni_exports_json(&rust_json).unwrap();
        let out = check_jni(&manifest, Some(&rust), None);
        assert!(
            !out.report.ok,
            "unbindable static JNI name `{cls}.{method}:{desc}` (sym `{export_sym}`) must fail closed"
        );
        assert!(
            has_code(&out.report.diagnostics, DiagnosticCode::JniManglingMismatch),
            "expected JniManglingMismatch for `{cls}.{method}:{desc}`, got {:?}",
            out.report.diagnostics
        );
    }
    // Non-overloaded short-symbol binding with digit-after-slash parameter
    // class binds cleanly in HotSpot (short symbol resolves before long name).
    let short_param_digit_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/foo/Bar",
              "methods": [
                { "name": "run", "descriptor": "(Lcom/foo/3Baz;)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/foo/Bar",
              "method_name": "run",
              "jvm_descriptor": "(Lcom/foo/3Baz;)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_foo_Bar_run",
              "jni_long_symbol": "Java_com_foo_Bar_run__Lcom_foo_3Baz_2"
            }
          ]
        }"#,
    )
    .unwrap();
    let short_param_digit_rust = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "Java_com_foo_Bar_run",
              "abi": "system",
              "env_param": "EnvUnowned",
              "receiver_param": "JClass",
              "params": [{ "name": "arg", "ty": "jobject" }],
              "return_ty": "jint",
              "panic_analysis": {
                "guard": "with_env",
                "has_fallible_outside_guard": false
              }
            }
          ]
        }"#,
    )
    .unwrap();
    let short_param_digit_out =
        check_jni(&short_param_digit_manifest, Some(&short_param_digit_rust), None);
    assert!(
        short_param_digit_out.report.ok,
        "non-overloaded short-symbol binding with digit-after-slash param class must pass: {:?}",
        short_param_digit_out.report.diagnostics
    );

    // 2. Trait-overloadable comparisons, unary `!`, binary `&`/`|`/`^`, and
    // `for` loops outside the catching guard must set
    // `has_fallible_outside_guard = Some(true)`.
    let trait_op_cases = [
        (
            "for_loop_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_forLoop(env: EnvUnowned<'_>, _cls: JClass<'_>, x: jint) -> jint {
    for _ in Boom {}
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        ),
        (
            "eq_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_eq(env: EnvUnowned<'_>, _cls: JClass<'_>, a: jint, b: jint) -> jint {
    let _c = a == b;
    env.with_env(|_| Ok(a)).resolve()
}
"#,
        ),
        (
            "ne_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_ne(env: EnvUnowned<'_>, _cls: JClass<'_>, a: jint, b: jint) -> jint {
    let _c = a != b;
    env.with_env(|_| Ok(a)).resolve()
}
"#,
        ),
        (
            "lt_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_lt(env: EnvUnowned<'_>, _cls: JClass<'_>, a: jint, b: jint) -> jint {
    let _c = a < b;
    env.with_env(|_| Ok(a)).resolve()
}
"#,
        ),
        (
            "le_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_le(env: EnvUnowned<'_>, _cls: JClass<'_>, a: jint, b: jint) -> jint {
    let _c = a <= b;
    env.with_env(|_| Ok(a)).resolve()
}
"#,
        ),
        (
            "gt_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_gt(env: EnvUnowned<'_>, _cls: JClass<'_>, a: jint, b: jint) -> jint {
    let _c = a > b;
    env.with_env(|_| Ok(a)).resolve()
}
"#,
        ),
        (
            "ge_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_ge(env: EnvUnowned<'_>, _cls: JClass<'_>, a: jint, b: jint) -> jint {
    let _c = a >= b;
    env.with_env(|_| Ok(a)).resolve()
}
"#,
        ),
        (
            "not_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_not(env: EnvUnowned<'_>, _cls: JClass<'_>, a: jint) -> jint {
    let _c = !a;
    env.with_env(|_| Ok(a)).resolve()
}
"#,
        ),
        (
            "bitand_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_bitand(env: EnvUnowned<'_>, _cls: JClass<'_>, a: jint, b: jint) -> jint {
    let _c = a & b;
    env.with_env(|_| Ok(a)).resolve()
}
"#,
        ),
        (
            "bitor_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_bitor(env: EnvUnowned<'_>, _cls: JClass<'_>, a: jint, b: jint) -> jint {
    let _c = a | b;
    env.with_env(|_| Ok(a)).resolve()
}
"#,
        ),
        (
            "bitxor_outside",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_bitxor(env: EnvUnowned<'_>, _cls: JClass<'_>, a: jint, b: jint) -> jint {
    let _c = a ^ b;
    env.with_env(|_| Ok(a)).resolve()
}
"#,
        ),
    ];
    for (label, src) in trait_op_cases {
        let parsed = extract_rust_jni_exports_from_source(
            src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .unwrap();
        assert_eq!(parsed.exports.len(), 1, "case `{label}` should parse 1 export");
        assert_eq!(parsed.exports[0].panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnv);
        assert_eq!(
            parsed.exports[0].panic_analysis.has_fallible_outside_guard,
            Some(true),
            "case `{label}` must flag fallible op/loop outside guard: {:?}",
            parsed.exports[0].panic_analysis
        );
    }

    // 3. Positive control: generic type annotation `Option<i32>`, unary borrow
    // `&mut env`, and closure pipes `|_|` outside/around the guard must not
    // false-positive as fallible operators.
    let clean_src = r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G13_clean(
    mut env: EnvUnowned<'_>,
    _cls: JClass<'_>,
    x: jint,
) -> jint {
    let _opt: Option<i32> = None;
    let _ref = &mut env;
    env.with_env(|_| Ok(x)).resolve()
}
"#;
    let clean = extract_rust_jni_exports_from_source(
        clean_src,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(clean.exports.len(), 1);
    assert_eq!(clean.exports[0].panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnv);
    assert_eq!(clean.exports[0].panic_analysis.has_fallible_outside_guard, Some(false));
}

#[test]
fn jboolean_attestation_jni_mangle_fail_closed_and_drop_deref_outside_guard() {
    use crate::rust_desc::PanicGuardKind;

    // 1. `bool` vs unattested `jboolean` vs `u8` vs attested
    // `jboolean_is_u8: true`.
    let bool_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/BoolGate",
              "methods": [
                { "name": "flip", "descriptor": "(Z)Z", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/BoolGate",
              "method_name": "flip",
              "jvm_descriptor": "(Z)Z",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_BoolGate_flip",
              "jni_long_symbol": "Java_com_example_BoolGate_flip__Z"
            }
          ]
        }"#,
    )
    .unwrap();
    let mk_bool_rust = |ty: &str, attest: &str| {
        parse_rust_jni_exports_json(&format!(
            r#"{{
              "schema_version": 1,
              "target_triple": "x86_64-unknown-linux-gnu",
              "panic_strategy": "unwind",{attest}
              "exports": [
                {{
                  "rust_name": "Java_com_example_BoolGate_flip",
                  "abi": "system",
                  "env_param": "EnvUnowned",
                  "receiver_param": "JClass",
                  "params": [ {{ "name": "v", "ty": "{ty}" }} ],
                  "return_ty": "{ty}",
                  "panic_analysis": {{ "guard": "with_env", "has_fallible_outside_guard": false }}
                }}
              ]
            }}"#
        ))
        .unwrap()
    };

    // `u8` is unconditionally safe regardless of `jni-sys` version.
    let u8_out = check_jni(&bool_manifest, Some(&mk_bool_rust("u8", "")), None);
    assert!(u8_out.report.ok, "u8 must pass unconditionally: {:?}", u8_out.report.diagnostics);

    // Unattested `jboolean` (default for jni-sys >= 0.4) fails closed.
    let unattested_jbool = check_jni(&bool_manifest, Some(&mk_bool_rust("jboolean", "")), None);
    assert!(!unattested_jbool.report.ok);
    assert_eq!(
        unattested_jbool
            .report
            .diagnostics
            .iter()
            .filter(|d| d.code == DiagnosticCode::BoolU8Conflation)
            .count(),
        2,
        "unattested jboolean must emit BoolU8Conflation on param & return: {:?}",
        unattested_jbool.report.diagnostics
    );

    // Explicitly `jboolean_is_u8: false` also fails closed.
    let jni_sys_04 = check_jni(
        &bool_manifest,
        Some(&mk_bool_rust("jboolean", r#" "jboolean_is_u8": false,"#)),
        None,
    );
    assert!(!jni_sys_04.report.ok);
    assert!(has_code(&jni_sys_04.report.diagnostics, DiagnosticCode::BoolU8Conflation));

    // Attested `jboolean_is_u8: true` (`jni-sys <= 0.3`) passes for `jboolean`,
    // while Rust `bool` still fails closed with updated `u8` remediation.
    let attested_jbool = check_jni(
        &bool_manifest,
        Some(&mk_bool_rust("jboolean", r#" "jboolean_is_u8": true,"#)),
        None,
    );
    assert!(
        attested_jbool.report.ok,
        "attested jboolean_is_u8: true must pass: {:?}",
        attested_jbool.report.diagnostics
    );
    let attested_bool =
        check_jni(&bool_manifest, Some(&mk_bool_rust("bool", r#" "jboolean_is_u8": true,"#)), None);
    assert!(!attested_bool.report.ok);
    let bool_diag = attested_bool
        .report
        .diagnostics
        .iter()
        .find(|d| d.code == DiagnosticCode::BoolU8Conflation)
        .expect("bool must still fail with BoolU8Conflation");
    assert!(
        bool_diag.remediation.contains("jni-sys >= 0.4"),
        "remediation must warn about jni-sys >= 0.4: {}",
        bool_diag.remediation
    );

    // 2. `#[jni_mangle(...)]` fails closed instead of misparsing as
    // `#[no_mangle]`.
    for bad_mangle in [
        r#"
#[jni_mangle("com.example.Foo")]
pub fn run(env: EnvUnowned<'_>, _cls: JClass<'_>) -> jint {
    env.with_env(|_| Ok(1)).resolve()
}
"#,
        r#"
#[jni::jni_mangle("com.example.Foo")]
pub extern "system" fn run(env: EnvUnowned<'_>, _cls: JClass<'_>) -> jint {
    env.with_env(|_| Ok(1)).resolve()
}
"#,
        r#"
#[jni_mangle]
pub extern "system" fn Java_com_example_Foo_run(env: EnvUnowned<'_>, _cls: JClass<'_>) -> jint {
    env.with_env(|_| Ok(1)).resolve()
}
"#,
    ] {
        let err = extract_rust_jni_exports_from_source(
            bad_mangle,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .expect_err("`#[jni_mangle]` must fail closed in source-extraction mode");
        assert!(err.to_string().contains("jni_mangle"), "error should mention jni_mangle: {err}");
    }
    // Mentioning `jni_mangle` in a doc attribute does not false-positive.
    let doc_ok = extract_rust_jni_exports_from_source(
        r#"
#[doc = "Avoid jni_mangle here"]
#[no_mangle]
pub extern "system" fn Java_com_example_Foo_run(env: EnvUnowned<'_>, _cls: JClass<'_>) -> jint {
    env.with_env(|_| Ok(1)).resolve()
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .expect("doc attr mentioning jni_mangle must parse cleanly");
    assert_eq!(doc_ok.exports.len(), 1);

    // 3. Implicit `Drop` (struct literal, unit struct, path const, shadowed
    // struct literal) and `Deref` (field/tuple-field access) outside the
    // catching guard must set `has_fallible_outside_guard = Some(true)`.
    let drop_deref_cases = [
        (
            "struct_literal_outside_guard",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G14_s(env: EnvUnowned<'_>, _cls: JClass<'_>) -> jint {
    let _g = PanicOnDrop { x: 1 };
    env.with_env(|_| Ok(0)).resolve()
}
"#,
        ),
        (
            "unit_struct_outside_guard",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G14_u(env: EnvUnowned<'_>, _cls: JClass<'_>) -> jint {
    let _g = PanicOnDrop;
    env.with_env(|_| Ok(0)).resolve()
}
"#,
        ),
        (
            "qualified_unit_struct_outside_guard",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G14_q(env: EnvUnowned<'_>, _cls: JClass<'_>) -> jint {
    let _g = crate::PanicOnDrop;
    env.with_env(|_| Ok(0)).resolve()
}
"#,
        ),
        (
            "shadowed_struct_literal_outside_guard",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G14_sh(env: EnvUnowned<'_>, _cls: JClass<'_>, x: jint) -> jint {
    let _g = x { a: 1 };
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        ),
        (
            "field_deref_outside_guard",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G14_f(env: EnvUnowned<'_>, _cls: JClass<'_>, x: jint) -> jint {
    let _v = x.field;
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        ),
        (
            "tuple_field_deref_outside_guard",
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G14_t(env: EnvUnowned<'_>, _cls: JClass<'_>, x: jint) -> jint {
    let _v = x.0;
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        ),
    ];
    for (label, src) in drop_deref_cases {
        let parsed = extract_rust_jni_exports_from_source(
            src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .unwrap();
        assert_eq!(parsed.exports.len(), 1, "case `{label}`");
        assert_eq!(parsed.exports[0].panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnv);
        assert_eq!(
            parsed.exports[0].panic_analysis.has_fallible_outside_guard,
            Some(true),
            "case `{label}` must flag implicit Drop/Deref outside guard: {:?}",
            parsed.exports[0].panic_analysis
        );
    }

    // Positive control: primitive `as` cast and known-param binding outside
    // guard remain clean.
    let clean_cast = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_G14_ok(env: EnvUnowned<'_>, _cls: JClass<'_>, x: jint) -> jint {
    let y = x as i64;
    env.with_env(|_| Ok(y as jint)).resolve()
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(clean_cast.exports[0].panic_analysis.guard, PanicGuardKind::EnvUnownedWithEnv);
    assert_eq!(clean_cast.exports[0].panic_analysis.has_fallible_outside_guard, Some(false));
}

#[test]
fn unattributed_c_indirect_jni_unwind_panic_free_and_jni_reflective_lookups() {
    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/Refl",
              "methods": [
                { "name": "<init>", "descriptor": "(I)V", "is_static": false, "is_native": false },
                { "name": "ping", "descriptor": "(I)I", "is_static": true, "is_native": false },
                { "name": "run", "descriptor": "()I", "is_static": true, "is_native": true }
              ],
              "fields": [
                { "name": "count", "descriptor": "I", "is_static": true }
              ]
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/Refl",
              "method_name": "run",
              "jvm_descriptor": "()I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_Refl_run",
              "jni_long_symbol": "Java_com_example_Refl_run__"
            }
          ]
        }"#,
    )
    .unwrap();

    // 1. Real producer C indirect function-table call shape
    // (`callee_symbol: null, is_indirect: true` with `JNIEnv*` arg0 and no
    // `vtable_slot`/`jni_op`) must fail closed with
    // `JniDynamicLookupUnsupported`.
    let c_indirect_cpp = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "native.c",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "is_cplusplus": false,
            "lang_standard": "c11",
            "pointer_width_bits": 64,
            "char_is_signed": true,
            "strict_aliasing": true,
            "signed_overflow": "iso_ub",
            "exceptions_enabled": false,
            "fast_math": false,
            "little_endian": true
          },
          "records": [],
          "functions": [
            {
              "symbol": "Java_com_example_Refl_run",
              "unmangled_name": "Java_com_example_Refl_run",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "return_ty": { "kind": "int", "bits": 32, "signed": true, "is_char_like": false },
              "params": [
                {
                  "name": "env",
                  "ty": {
                    "kind": "ptr",
                    "pointee": {
                      "kind": "ptr",
                      "pointee": { "kind": "record", "id": "struct.JNINativeInterface_" },
                      "is_const": true, "is_restrict": false, "may_alias": false
                    },
                    "is_const": false, "is_restrict": false, "may_alias": false
                  }
                },
                {
                  "name": "cls",
                  "ty": {
                    "kind": "ptr",
                    "pointee": { "kind": "record", "id": "struct._jclass" },
                    "is_const": false, "is_restrict": false, "may_alias": false
                  }
                }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [ { "kind": "direct_ptr" }, { "kind": "direct_ptr" } ]
              },
              "body_stmt": {
                "kind": "compound",
                "stmts": [
                  {
                    "kind": "expr_stmt",
                    "expr": {
                      "kind": "call",
                      "callee_symbol": null,
                      "is_indirect": true,
                      "args": [
                        {
                          "kind": "var_ref",
                          "ty": {
                            "kind": "ptr",
                            "pointee": {
                              "kind": "ptr",
                              "pointee": { "kind": "record", "id": "struct.JNINativeInterface_" },
                              "is_const": true, "is_restrict": false, "may_alias": false
                            },
                            "is_const": false, "is_restrict": false, "may_alias": false
                          }
                        }
                      ]
                    }
                  }
                ]
              }
            }
          ]
        }"#,
    )
    .unwrap();
    let indirect_out = check_jni(&manifest, None, Some(&c_indirect_cpp));
    assert!(!indirect_out.report.ok);
    assert!(
        has_code(&indirect_out.report.diagnostics, DiagnosticCode::JniDynamicLookupUnsupported),
        "unattributed C indirect JNIEnv* call must fail closed: {:?}",
        indirect_out.report.diagnostics
    );

    // 2. Under `-Cpanic=unwind`, `guard: "none"` with attested
    // `has_reachable_panic: false` is accepted cleanly.
    let unwind_panic_free = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "Java_com_example_Refl_run",
              "abi": "system",
              "env_param": "EnvUnowned",
              "receiver_param": "JClass",
              "params": [],
              "return_ty": "jint",
              "panic_analysis": { "guard": "none", "has_reachable_panic": false }
            }
          ]
        }"#,
    )
    .unwrap();
    let pf_out = check_jni(&manifest, Some(&unwind_panic_free), None);
    assert!(
        pf_out.report.ok,
        "unwind + guard none + has_reachable_panic:false must pass: {:?}",
        pf_out.report.diagnostics
    );

    // 3. Rust `jni`-crate reflective lookup calls (`call_static_method`,
    // `get_static_field`, `new_object`, and dynamic `call_method`) are
    // extracted and checked against the manifest.
    let refl_ok = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Refl_run(
    env: EnvUnowned<'_>,
    _cls: JClass<'_>,
) -> jint {
    env.with_env(|env| {
        let _ = env.call_static_method("com/example/Refl", "ping", "(I)I", &[]);
        let _ = env.get_static_field("com/example/Refl", "count", "I");
        let _ = env.new_object("com/example/Refl", "(I)V", &[]);
        Ok(0)
    }).resolve()
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(refl_ok.exports[0].lookups.len(), 3);
    let refl_ok_out = check_jni(&manifest, Some(&refl_ok), None);
    assert!(
        refl_ok_out.report.ok,
        "valid reflective jni calls must pass: {:?}",
        refl_ok_out.report.diagnostics
    );

    let refl_bad = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Refl_run(
    env: EnvUnowned<'_>,
    obj: JClass<'_>,
) -> jint {
    env.with_env(|env| {
        let dyn_name = get_name();
        let _ = env.call_method(&obj, dyn_name, "(I)I", &[]);
        Ok(0)
    }).resolve()
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    let refl_bad_out = check_jni(&manifest, Some(&refl_bad), None);
    assert!(!refl_bad_out.report.ok);
    assert!(
        has_code(&refl_bad_out.report.diagnostics, DiagnosticCode::JniDynamicLookupUnsupported),
        "dynamic call_method must fail closed: {:?}",
        refl_bad_out.report.diagnostics
    );
}

#[test]
fn register_natives_count_and_rust_registrations_fail_closed() {
    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/Reg",
              "binary_name": "com.example.Reg",
              "methods": [
                { "name": "a", "descriptor": "(I)I", "is_static": true, "is_native": true },
                { "name": "b", "descriptor": "(I)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/Reg",
              "method_name": "a",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_Reg_a",
              "jni_long_symbol": "Java_com_example_Reg_a__I"
            },
            {
              "class_internal_name": "com/example/Reg",
              "method_name": "b",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_Reg_b",
              "jni_long_symbol": "Java_com_example_Reg_b__I"
            }
          ]
        }"#,
    )
    .unwrap();

    // 1. Inline `RegisterNatives` table with 2 rows and `nMethods = 1` must
    // register ONLY the first row (`a`), leaving `b` unbound so
    // `JniMissingNativeImpl` fires.
    let make_cpp_reg = |count_json: &str| {
        parse_cpp_bundle(&format!(
            r#"{{
              "schema_version": 1,
              "tu_main_file": "reg.cc",
              "target_triple": "x86_64-unknown-linux-gnu",
              "lang_policy": {{
                "char_is_signed": true,
                "exceptions_enabled": false,
                "fast_math": false,
                "is_cplusplus": true,
                "lang_standard": "c++20",
                "pointer_width_bits": 64,
                "signed_overflow": "iso_ub",
                "strict_aliasing": true
              }},
              "records": [],
              "enums": [],
              "functions": [
                {{
                  "symbol": "JNI_OnLoad",
                  "unmangled_name": "JNI_OnLoad",
                  "is_extern_c": true,
                  "is_definition": true,
                  "is_variadic": false,
                  "has_prototype": true,
                  "return_ty": {{ "kind": "int", "bits": 32, "signed": true }},
                  "params": [],
                  "abi_witness": {{
                    "cc": "c",
                    "return_passing": {{ "kind": "direct_int", "bits": 32 }},
                    "param_passing": []
                  }},
                  "body_stmt": {{
                    "kind": "call",
                    "callee_symbol": "_JNIEnv::RegisterNatives",
                    "jni_class_name": "com/example/Reg",
                    "args": [
                      {{
                        "kind": "init_list",
                        "inits": [
                          {{
                            "kind": "init_list",
                            "inits": [
                              {{ "kind": "string_lit", "value": "a" }},
                              {{ "kind": "string_lit", "value": "(I)I" }},
                              {{ "kind": "fn_ref", "symbol": "impl_a" }}
                            ]
                          }},
                          {{
                            "kind": "init_list",
                            "inits": [
                              {{ "kind": "string_lit", "value": "b" }},
                              {{ "kind": "string_lit", "value": "(I)I" }},
                              {{ "kind": "fn_ref", "symbol": "impl_b" }}
                            ]
                          }}
                        ]
                      }}{count_json}
                    ]
                  }}
                }},
                {{
                  "symbol": "impl_a",
                  "unmangled_name": "impl_a",
                  "is_extern_c": true,
                  "is_definition": true,
                  "is_variadic": false,
                  "has_prototype": true,
                  "return_ty": {{ "kind": "int", "bits": 32, "signed": true }},
                  "params": [
                    {{ "name": "env", "ty": {{ "kind": "ptr", "pointee": {{ "kind": "record", "id": "struct._JNIEnv" }}, "is_const": false, "is_restrict": false, "may_alias": false }} }},
                    {{ "name": "cls", "ty": {{ "kind": "ptr", "pointee": {{ "kind": "record", "id": "class._jclass" }}, "is_const": false, "is_restrict": false, "may_alias": false }} }},
                    {{ "name": "x", "ty": {{ "kind": "int", "bits": 32, "signed": true }} }}
                  ],
                  "abi_witness": {{
                    "cc": "c",
                    "return_passing": {{ "kind": "direct_int", "bits": 32 }},
                    "param_passing": [
                      {{ "kind": "direct_ptr" }},
                      {{ "kind": "direct_ptr" }},
                      {{ "kind": "direct_int", "bits": 32 }}
                    ]
                  }},
                  "body_stmt": {{ "kind": "compound", "stmts": [] }}
                }},
                {{
                  "symbol": "impl_b",
                  "unmangled_name": "impl_b",
                  "is_extern_c": true,
                  "is_definition": true,
                  "is_variadic": false,
                  "has_prototype": true,
                  "return_ty": {{ "kind": "int", "bits": 32, "signed": true }},
                  "params": [
                    {{ "name": "env", "ty": {{ "kind": "ptr", "pointee": {{ "kind": "record", "id": "struct._JNIEnv" }}, "is_const": false, "is_restrict": false, "may_alias": false }} }},
                    {{ "name": "cls", "ty": {{ "kind": "ptr", "pointee": {{ "kind": "record", "id": "class._jclass" }}, "is_const": false, "is_restrict": false, "may_alias": false }} }},
                    {{ "name": "x", "ty": {{ "kind": "int", "bits": 32, "signed": true }} }}
                  ],
                  "abi_witness": {{
                    "cc": "c",
                    "return_passing": {{ "kind": "direct_int", "bits": 32 }},
                    "param_passing": [
                      {{ "kind": "direct_ptr" }},
                      {{ "kind": "direct_ptr" }},
                      {{ "kind": "direct_int", "bits": 32 }}
                    ]
                  }},
                  "body_stmt": {{ "kind": "compound", "stmts": [] }}
                }}
              ]
            }}"#
        ))
        .unwrap()
    };

    let cpp_partial = make_cpp_reg(r#", { "kind": "int_lit", "value_str": "1" }"#);
    assert_eq!(cpp_partial.jni_registrations.len(), 1);
    assert!(!cpp_partial.jni_registrations[0].is_dynamic);
    assert_eq!(cpp_partial.jni_registrations[0].methods.len(), 1);
    let partial_out = check_jni(&manifest, None, Some(&cpp_partial));
    assert!(!partial_out.report.ok);
    assert!(
        has_code(&partial_out.report.diagnostics, DiagnosticCode::JniMissingNativeImpl),
        "entry past nMethods=1 must remain unbound: {:?}",
        partial_out.report.diagnostics
    );

    // Out-of-bounds (`3 > 2`) and missing `nMethods` fail closed as dynamic.
    let cpp_oob = make_cpp_reg(r#", { "kind": "int_lit", "value_str": "3" }"#);
    assert!(cpp_oob.jni_registrations[0].is_dynamic);
    let cpp_missing_count = make_cpp_reg("");
    assert!(cpp_missing_count.jni_registrations[0].is_dynamic);
    let oob_out = check_jni(&manifest, None, Some(&cpp_oob));
    assert!(has_code(&oob_out.report.diagnostics, DiagnosticCode::JniDynamicLookupUnsupported));

    // Exact count `2` registers both methods and passes cleanly.
    let cpp_exact = make_cpp_reg(r#", { "kind": "int_lit", "value_str": "2" }"#);
    let exact_out = check_jni(&manifest, None, Some(&cpp_exact));
    assert!(exact_out.report.ok, "exact nMethods=2 must pass: {:?}", exact_out.report.diagnostics);

    // 2. Rust source extraction detects `register_native_methods` (both inside
    // exported `JNI_OnLoad` and inside non-exported helper functions) and fails
    // closed with `JniDynamicLookupUnsupported`.
    let rust_src_dyn = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Reg_a(
    env: EnvUnowned<'_>,
    _cls: JClass<'_>,
    x: jint,
) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
#[no_mangle]
pub extern "system" fn Java_com_example_Reg_b(
    env: EnvUnowned<'_>,
    _cls: JClass<'_>,
    x: jint,
) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
fn register_helper(env: &mut JNIEnv<'_>, cls: JClass<'_>) {
    let _ = env.register_native_methods(cls, &[]);
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(rust_src_dyn.registrations.len(), 1);
    assert!(rust_src_dyn.registrations[0].is_dynamic);
    let rust_dyn_out = check_jni(&manifest, Some(&rust_src_dyn), None);
    assert!(!rust_dyn_out.report.ok);
    assert!(
        has_code(&rust_dyn_out.report.diagnostics, DiagnosticCode::JniDynamicLookupUnsupported),
        "Rust register_native_methods must fail closed: {:?}",
        rust_dyn_out.report.diagnostics
    );

    // 3. `rust_jni_exports.json` optional `registrations` flags double binding
    // (`JniAmbiguousBinding`) when combined with a static `Java_*` export, and
    // verifies target parity when exclusively bound.
    let rust_double = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "Java_com_example_Reg_a",
              "abi": "system",
              "env_param": "env_unowned",
              "receiver_param": "jclass",
              "params": [{ "name": "x", "ty": "i32" }],
              "return_ty": "i32",
              "panic_analysis": { "guard": "env_unowned_with_env", "has_fallible_outside_guard": false }
            },
            {
              "rust_name": "Java_com_example_Reg_b",
              "abi": "system",
              "env_param": "env_unowned",
              "receiver_param": "jclass",
              "params": [{ "name": "x", "ty": "i32" }],
              "return_ty": "i32",
              "panic_analysis": { "guard": "env_unowned_with_env", "has_fallible_outside_guard": false }
            },
            {
              "rust_name": "reg_a_impl",
              "abi": "system",
              "env_param": "env_unowned",
              "receiver_param": "jclass",
              "params": [{ "name": "x", "ty": "i32" }],
              "return_ty": "i32",
              "panic_analysis": { "guard": "env_unowned_with_env", "has_fallible_outside_guard": false }
            }
          ],
          "registrations": [
            {
              "class_name": "com/example/Reg",
              "source_function": "JNI_OnLoad",
              "methods": [
                { "name": "a", "signature": "(I)I", "fn_ptr": "reg_a_impl" }
              ]
            }
          ]
        }"#,
    )
    .unwrap();
    let double_out = check_jni(&manifest, Some(&rust_double), None);
    assert!(!double_out.report.ok);
    assert!(
        has_code(&double_out.report.diagnostics, DiagnosticCode::JniAmbiguousBinding),
        "static Java_* + Rust registration double binding must fail with JniAmbiguousBinding: {:?}",
        double_out.report.diagnostics
    );

    let rust_reg_only = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "reg_a_impl",
              "abi": "system",
              "env_param": "env_unowned",
              "receiver_param": "jclass",
              "params": [{ "name": "x", "ty": "i32" }],
              "return_ty": "i32",
              "panic_analysis": { "guard": "env_unowned_with_env", "has_fallible_outside_guard": false }
            },
            {
              "rust_name": "Java_com_example_Reg_b",
              "abi": "system",
              "env_param": "env_unowned",
              "receiver_param": "jclass",
              "params": [{ "name": "x", "ty": "i32" }],
              "return_ty": "i32",
              "panic_analysis": { "guard": "env_unowned_with_env", "has_fallible_outside_guard": false }
            }
          ],
          "registrations": [
            {
              "class_name": "com/example/Reg",
              "source_function": "JNI_OnLoad",
              "methods": [
                { "name": "a", "signature": "(I)I", "fn_ptr": "reg_a_impl" }
              ]
            }
          ]
        }"#,
    )
    .unwrap();
    let reg_only_out = check_jni(&manifest, Some(&rust_reg_only), None);
    assert!(
        reg_only_out.report.ok,
        "valid Rust-side registration without static duplicate must pass: {:?}",
        reg_only_out.report.diagnostics
    );
}

#[test]
fn cpp_jni_transitive_unwind_closure_and_inherited_lookup_hierarchy() {
    // 1. C/C++ JNI definitions enforce transitive unwind closure:
    // - declaration-only callee fails closed (`UnwindAbiMismatch`)
    // - indirect non-JNI call fails closed (`UnwindAbiMismatch`)
    // - missing `body_stmt` fails closed (`UnwindAbiMismatch`)
    // - in-TU defined `-fno-exceptions` helper + JNIEnv table calls PASS.
    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/Iface",
              "super_name": "java/lang/Object",
              "interfaces": [],
              "methods": [
                { "name": "fromIface", "descriptor": "()I", "is_static": false, "is_native": false }
              ],
              "fields": [
                { "name": "IFACE_CONST", "descriptor": "I", "is_static": true }
              ]
            },
            {
              "internal_name": "com/example/Base",
              "super_name": "java/lang/Object",
              "interfaces": [],
              "methods": [
                { "name": "<init>", "descriptor": "(I)V", "is_static": false, "is_native": false },
                { "name": "fromBase", "descriptor": "(I)I", "is_static": false, "is_native": false }
              ],
              "fields": [
                { "name": "baseField", "descriptor": "I", "is_static": false }
              ]
            },
            {
              "internal_name": "com/example/Sub",
              "super_name": "com/example/Base",
              "interfaces": ["com/example/Iface"],
              "methods": [
                { "name": "work", "descriptor": "(I)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            },
            {
              "internal_name": "com/example/PartialSub",
              "super_name": "com/example/MissingParent",
              "interfaces": [],
              "methods": [],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/Sub",
              "method_name": "work",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_Sub_work",
              "jni_long_symbol": "Java_com_example_Sub_work__I"
            }
          ]
        }"#,
    )
    .unwrap();

    let mk_cpp = |body_json: &str, extra_fns: &str, lookups: &str| {
        parse_cpp_bundle(&format!(
            r#"{{
              "schema_version": 1,
              "tu_main_file": "sub.cc",
              "target_triple": "x86_64-unknown-linux-gnu",
              "lang_policy": {{
                "char_is_signed": true,
                "exceptions_enabled": false,
                "fast_math": false,
                "is_cplusplus": true,
                "lang_standard": "c++20",
                "pointer_width_bits": 64,
                "signed_overflow": "iso_ub",
                "strict_aliasing": true
              }},
              "records": [],
              "enums": [],
              "functions": [
                {{
                  "symbol": "Java_com_example_Sub_work",
                  "unmangled_name": "Java_com_example_Sub_work",
                  "is_extern_c": true,
                  "is_definition": true,
                  "is_variadic": false,
                  "has_prototype": true,
                  "return_ty": {{ "kind": "int", "bits": 32, "signed": true }},
                  "params": [
                    {{ "name": "env", "ty": {{ "kind": "ptr", "pointee": {{ "kind": "record", "id": "struct._JNIEnv" }}, "is_const": false, "is_restrict": false, "may_alias": false }} }},
                    {{ "name": "cls", "ty": {{ "kind": "ptr", "pointee": {{ "kind": "record", "id": "class._jclass" }}, "is_const": false, "is_restrict": false, "may_alias": false }} }},
                    {{ "name": "x", "ty": {{ "kind": "int", "bits": 32, "signed": true }} }}
                  ],
                  "abi_witness": {{
                    "cc": "c",
                    "return_passing": {{ "kind": "direct_int", "bits": 32 }},
                    "param_passing": [
                      {{ "kind": "direct_ptr" }},
                      {{ "kind": "direct_ptr" }},
                      {{ "kind": "direct_int", "bits": 32 }}
                    ]
                  }},
                  "body_stmt": {body_json}
                }}{extra_fns}
              ],
              "jni_lookups": [{lookups}]
            }}"#
        ))
        .unwrap()
    };

    // Declaration-only callee must fail closed with `UnwindAbiMismatch`.
    let cpp_decl_callee = mk_cpp(
        r#"{ "kind": "call", "callee_symbol": "external_helper", "args": [] }"#,
        r#", {
          "symbol": "external_helper",
          "unmangled_name": "external_helper",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "void" },
          "params": [],
          "abi_witness": { "cc": "c", "return_passing": { "kind": "ignore" }, "param_passing": [] },
          "body_stmt": null
        }"#,
        "",
    );
    let out_decl = check_jni(&manifest, None, Some(&cpp_decl_callee));
    assert!(!out_decl.report.ok);
    assert!(
        has_code(&out_decl.report.diagnostics, DiagnosticCode::UnwindAbiMismatch),
        "declaration-only callee from C/C++ JNI fn must fail closed: {:?}",
        out_decl.report.diagnostics
    );

    // Missing `body_stmt` on a C/C++ JNI definition must fail closed.
    let cpp_no_body = mk_cpp("null", "", "");
    let out_no_body = check_jni(&manifest, None, Some(&cpp_no_body));
    assert!(!out_no_body.report.ok);
    assert!(has_code(&out_no_body.report.diagnostics, DiagnosticCode::UnwindAbiMismatch));

    // Indirect non-JNI call must fail closed.
    let cpp_indirect = mk_cpp(
        r#"{ "kind": "call", "callee_symbol": null, "is_indirect": true, "args": [] }"#,
        "",
        "",
    );
    let out_indirect = check_jni(&manifest, None, Some(&cpp_indirect));
    assert!(!out_indirect.report.ok);
    assert!(has_code(&out_indirect.report.diagnostics, DiagnosticCode::UnwindAbiMismatch));

    // Defined in-TU helper + non-throwing JNIEnv table call + inherited method
    // and field lookups across superclass and interface all PASS.
    let cpp_ok = mk_cpp(
        r#"{
          "kind": "compound",
          "stmts": [
            { "kind": "call", "callee_symbol": "local_helper", "args": [] },
            {
              "kind": "call",
              "callee_symbol": "_ZN7_JNIEnv9FindClassEPKc",
              "args": [{ "kind": "string_lit", "value": "com/example/Sub" }]
            }
          ]
        }"#,
        r#", {
          "symbol": "local_helper",
          "unmangled_name": "local_helper",
          "is_extern_c": true,
          "is_definition": true,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "void" },
          "params": [],
          "abi_witness": { "cc": "c", "return_passing": { "kind": "ignore" }, "param_passing": [] },
          "body_stmt": { "kind": "compound", "stmts": [] }
        }"#,
        r#"
          { "kind": "get_method_id", "class_name": "com/example/Sub", "member_name": "fromBase", "descriptor": "(I)I" },
          { "kind": "get_field_id", "class_name": "com/example/Sub", "member_name": "baseField", "descriptor": "I" },
          { "kind": "get_method_id", "class_name": "com/example/Sub", "member_name": "fromIface", "descriptor": "()I" },
          { "kind": "get_static_field_id", "class_name": "com/example/Sub", "member_name": "IFACE_CONST", "descriptor": "I" }
        "#,
    );
    let out_ok = check_jni(&manifest, None, Some(&cpp_ok));
    assert!(
        out_ok.report.ok,
        "in-TU helper + JNIEnv call + inherited lookups must pass: {:?}",
        out_ok.report.diagnostics
    );

    // Constructors (`<init>`) are never inherited from a superclass.
    let cpp_ctor = mk_cpp(
        r#"{ "kind": "compound", "stmts": [] }"#,
        "",
        r#"{ "kind": "get_method_id", "class_name": "com/example/Sub", "member_name": "<init>", "descriptor": "(I)V" }"#,
    );
    let out_ctor = check_jni(&manifest, None, Some(&cpp_ctor));
    assert!(!out_ctor.report.ok);
    assert!(has_code(&out_ctor.report.diagnostics, DiagnosticCode::JniLookupTargetMissing));

    // Missing ancestor in `jni_manifest.json` fails closed with clear message.
    let cpp_missing_anc = mk_cpp(
        r#"{ "kind": "compound", "stmts": [] }"#,
        "",
        r#"{ "kind": "get_method_id", "class_name": "com/example/PartialSub", "member_name": "inherited", "descriptor": "()V" }"#,
    );
    let out_missing_anc = check_jni(&manifest, None, Some(&cpp_missing_anc));
    assert!(!out_missing_anc.report.ok);
    let anc_diag = out_missing_anc
        .report
        .diagnostics
        .iter()
        .find(|d| d.code == DiagnosticCode::JniLookupTargetMissing)
        .expect("expected JniLookupTargetMissing");
    assert!(
        anc_diag.message.contains("MissingParent"),
        "diagnostic should identify absent ancestor: {}",
        anc_diag.message
    );

    // 2. Indirect non-JNI callback taking `JNIEnv*` (even with a non-JNI
    // `vtable_slot`) must NOT be exempted from `check_cpp_jni_unwind_closure`.
    let cpp_cb_with_env = mk_cpp(
        r#"{
          "kind": "call",
          "callee_symbol": null,
          "is_indirect": true,
          "vtable_slot": { "record_id": "struct.UserCb", "slot_name": "invoke" },
          "args": [
            { "kind": "var_ref", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct._JNIEnv" } } }
          ]
        }"#,
        "",
        "",
    );
    let out_cb = check_jni(&manifest, None, Some(&cpp_cb_with_env));
    assert!(!out_cb.report.ok);
    assert!(
        has_code(&out_cb.report.diagnostics, DiagnosticCode::UnwindAbiMismatch),
        "indirect non-JNI callback taking JNIEnv* must fail closed: {:?}",
        out_cb.report.diagnostics
    );

    // 3. `RegisterNatives` binding the exact same `Java_*` symbol as the
    // static export must NOT produce a false `JniAmbiguousBinding`.
    let same_sym_rust = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "Java_com_example_Sub_work",
              "abi": "system",
              "env_param": "env_unowned",
              "receiver_param": "jclass",
              "params": [{ "name": "x", "ty": "i32" }],
              "return_ty": "i32",
              "panic_analysis": { "guard": "env_unowned_with_env", "has_fallible_outside_guard": false }
            }
          ],
          "registrations": [
            {
              "class_name": "com/example/Sub",
              "source_function": "JNI_OnLoad",
              "methods": [
                { "name": "work", "signature": "(I)I", "fn_ptr": "Java_com_example_Sub_work" }
              ]
            }
          ]
        }"#,
    )
    .unwrap();
    let same_sym_out = check_jni(&manifest, Some(&same_sym_rust), None);
    assert!(
        same_sym_out.report.ok,
        "registering the same Java_* symbol must not fail as ambiguous: {:?}",
        same_sym_out.report.diagnostics
    );

    // 4. Static interface methods are NOT inherited by implementing classes
    // (nor matched for instance lookups via superinterfaces).
    let iface_static_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/IfaceStatic",
              "super_name": "java/lang/Object",
              "interfaces": [],
              "methods": [
                { "name": "helper", "descriptor": "()I", "is_static": true, "is_native": false }
              ],
              "fields": []
            },
            {
              "internal_name": "com/example/ImplCls",
              "super_name": "java/lang/Object",
              "interfaces": ["com/example/IfaceStatic"],
              "methods": [],
              "fields": []
            }
          ],
          "native_methods": [],
          "static_lookups": [
            {
              "kind": "get_static_method_id",
              "class_name": "com/example/ImplCls",
              "member_name": "helper",
              "descriptor": "()I"
            },
            {
              "kind": "get_method_id",
              "class_name": "com/example/ImplCls",
              "member_name": "helper",
              "descriptor": "()I"
            }
          ]
        }"#,
    )
    .unwrap();
    let iface_static_out = check_jni(&iface_static_manifest, None, None);
    assert!(!iface_static_out.report.ok);
    assert_eq!(
        iface_static_out
            .report
            .diagnostics
            .iter()
            .filter(|d| d.code == DiagnosticCode::JniLookupTargetMissing)
            .count(),
        2,
        "static interface method must not resolve through implementing class: {:?}",
        iface_static_out.report.diagnostics
    );

    // 5. Unresolved callee diagnostic interpolates the actual callee symbol.
    let cpp_unresolved =
        mk_cpp(r#"{ "kind": "call", "callee_symbol": "mystery_fn", "args": [] }"#, "", "");
    let out_unres = check_jni(&manifest, None, Some(&cpp_unresolved));
    let unres_diag = out_unres
        .report
        .diagnostics
        .iter()
        .find(|d| d.code == DiagnosticCode::UnwindAbiMismatch)
        .expect("expected UnwindAbiMismatch");
    assert!(
        unres_diag.remediation.contains("mystery_fn")
            && !unres_diag.remediation.contains("{callee_sym}"),
        "remediation must interpolate callee_sym: {}",
        unres_diag.remediation
    );

    // 6. Duplicate identical `(class, name, signature, fn_ptr)` registration
    // across `body_stmt` and explicit `jni_registrations` does NOT trigger a
    // false `JniAmbiguousBinding`.
    let dup_reg_rust = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "reg_work",
              "abi": "system",
              "env_param": "env_unowned",
              "receiver_param": "jclass",
              "params": [{ "name": "x", "ty": "i32" }],
              "return_ty": "i32",
              "panic_analysis": { "guard": "env_unowned_with_env", "has_fallible_outside_guard": false }
            }
          ],
          "registrations": [
            {
              "class_name": "com/example/Sub",
              "source_function": "JNI_OnLoad",
              "methods": [
                { "name": "work", "signature": "(I)I", "fn_ptr": "reg_work" }
              ]
            },
            {
              "class_name": "com/example/Sub",
              "source_function": "JNI_OnLoad",
              "methods": [
                { "name": "work", "signature": "(I)I", "fn_ptr": "reg_work" }
              ]
            }
          ]
        }"#,
    )
    .unwrap();
    let dup_reg_out = check_jni(&manifest, Some(&dup_reg_rust), None);
    assert!(
        dup_reg_out.report.ok,
        "identical duplicate registration entry must deduplicate cleanly: {:?}",
        dup_reg_out.report.diagnostics
    );

    // 7. Conditional `#[cfg(...)]` / `#[cfg_attr(...)]` on exported functions
    // or enclosing inline modules fails closed in `--rust-jni-src` mode, while
    // Rust 2024 `#[unsafe(no_mangle)]` continues to parse cleanly.
    for cfg_src in [
        r#"
#[cfg(target_os = "android")]
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        r#"
#[cfg_attr(feature = "jni", no_mangle)]
pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        r#"
#[cfg(feature = "jni")]
mod gated {
    #[no_mangle]
    pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
}
"#,
    ] {
        let err = extract_rust_jni_exports_from_source(
            cfg_src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .expect_err("conditional cfg/cfg_attr must fail closed in --rust-jni-src");
        assert!(err.to_string().contains("cfg"), "error should mention cfg: {err}");
    }
    let unsafe_nm = extract_rust_jni_exports_from_source(
        r#"
#[unsafe(no_mangle)]
pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(unsafe_nm.exports.len(), 1);

    // 8. Out-of-TU C/C++ registration wrapper (`jniRegisterNativeMethods`)
    // passing a `JNINativeMethod*` argument fails closed as a dynamic
    // registration even alongside a valid static Rust `Java_*` export.
    let cpp_wrapper_reg = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "onload.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "enums": [],
          "functions": [
            {
              "symbol": "JNI_OnLoad",
              "unmangled_name": "JNI_OnLoad",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": []
              },
              "body_stmt": {
                "kind": "call",
                "callee_symbol": "jniRegisterNativeMethods",
                "args": [
                  { "kind": "var_ref", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct.JNINativeMethod" } } }
                ]
              }
            }
          ]
        }"#,
    )
    .unwrap();
    assert_eq!(cpp_wrapper_reg.jni_registrations.len(), 1);
    assert!(cpp_wrapper_reg.jni_registrations[0].is_dynamic);
    let wrapper_out = check_jni(&manifest, Some(&unsafe_nm), Some(&cpp_wrapper_reg));
    assert!(!wrapper_out.report.ok);
    assert!(
        has_code(&wrapper_out.report.diagnostics, DiagnosticCode::JniDynamicLookupUnsupported),
        "out-of-TU jniRegisterNativeMethods wrapper must fail closed: {:?}",
        wrapper_out.report.diagnostics
    );

    // 9. Shadowed JNI types (`type jint = i64`, `use jni::sys::jlong as jint`,
    // `struct JClass(u64)`) fail closed as `Other` in `--rust-jni-src`, while
    // genuine unaliased `use jni::sys::jint;` still succeeds.
    for shadowed_src in [
        r#"
type jint = i64;
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> i32 {
    env.with_env(|_| Ok(x as i32)).resolve()
}
"#,
        r#"
use jni::sys::jlong as jint;
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> i32 {
    env.with_env(|_| Ok(x as i32)).resolve()
}
"#,
        r#"
struct JClass(u64);
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass, x: i32) -> i32 {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
    ] {
        let extracted = extract_rust_jni_exports_from_source(
            shadowed_src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .unwrap();
        let out = check_jni(&manifest, Some(&extracted), None);
        assert!(
            !out.report.ok,
            "shadowed JNI type must fail closed in --rust-jni-src: {:?}",
            out.report.diagnostics
        );
    }
    let unaliased_ok = extract_rust_jni_exports_from_source(
        r#"
use jni::objects::JClass;
use jni::sys::jint;
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    let unaliased_out = check_jni(&manifest, Some(&unaliased_ok), None);
    assert!(
        unaliased_out.report.ok,
        "genuine unaliased use jni::... must pass: {:?}",
        unaliased_out.report.diagnostics
    );

    // 10. `#[cfg(...)]` on enclosing `impl`, `const _: () = { ... }`, and
    // non-exported `fn` blocks containing JNI exports fails closed.
    for cfg_enclosing in [
        r#"
#[cfg(test)]
impl Dummy {
    #[no_mangle]
    pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
}
"#,
        r#"
#[cfg(feature = "jni")]
const _: () = {
    #[no_mangle]
    pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
};
"#,
        r#"
#[cfg(feature = "jni")]
fn outer_wrapper() {
    #[no_mangle]
    pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
}
"#,
    ] {
        let err = extract_rust_jni_exports_from_source(
            cfg_enclosing,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .expect_err("cfg on enclosing impl/const/fn must fail closed in --rust-jni-src");
        assert!(err.to_string().contains("cfg"), "error should mention cfg: {err}");
    }

    // 11. `macro_rules!` and item-level macro invocations containing JNI
    // export or registration tokens fail closed (preventing false passes from
    // uninvoked or `#[cfg]`-invoked macros), while benign helper macros skip
    // cleanly.
    for macro_src in [
        r#"
macro_rules! gen_jni {
    () => {
        #[no_mangle]
        pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
            env.with_env(|_| Ok(x)).resolve()
        }
    };
}
"#,
        r#"
cfg_if::cfg_if! {
    if #[cfg(target_os = "android")] {
        #[no_mangle]
        pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
            env.with_env(|_| Ok(x)).resolve()
        }
    }
}
"#,
    ] {
        let err = extract_rust_jni_exports_from_source(
            macro_src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .expect_err("macro_rules!/macro invocation with export tokens must fail closed");
        assert!(err.to_string().contains("macro"), "error should mention macro: {err}");
    }
    let benign_macro = extract_rust_jni_exports_from_source(
        r#"
macro_rules! add_one {
    ($v:expr) => { $v + 1 };
}
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
    env.with_env(|_| Ok(add_one!(x))).resolve()
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(benign_macro.exports.len(), 1);

    // 12. Type/const-generic `#[no_mangle]` fns, trait default methods, and
    // generic `impl<T>` methods are not emitted by rustc and must not be
    // counted as live exports (producing `JniMissingNativeImpl`), while
    // lifetime-only generics `<'local>` and nested non-generic items inside a
    // generic `fn` body still export.
    for non_emitted_src in [
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work<T>(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work<const N: usize>(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        r#"
trait NativeHooks {
    #[no_mangle]
    extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
}
"#,
        r#"
impl<T> GenericBox<T> {
    #[no_mangle]
    pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
}
"#,
    ] {
        let extracted = extract_rust_jni_exports_from_source(
            non_emitted_src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .unwrap();
        assert!(
            extracted.exports.is_empty(),
            "non-monomorphic/trait #[no_mangle] must not be counted as exported: {:?}",
            extracted.exports
        );
        let out = check_jni(&manifest, Some(&extracted), None);
        assert!(!out.report.ok);
        assert!(
            has_code(&out.report.diagnostics, DiagnosticCode::JniMissingNativeImpl),
            "expected JniMissingNativeImpl for unemitted symbol: {:?}",
            out.report.diagnostics
        );
    }
    let lifetime_generic = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work<'local>(env: EnvUnowned<'local>, _c: JClass<'local>, x: jint) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(lifetime_generic.exports.len(), 1);
    assert!(check_jni(&manifest, Some(&lifetime_generic), None).report.ok);
    let nested_in_generic = extract_rust_jni_exports_from_source(
        r#"
fn generic_outer<T>() {
    #[no_mangle]
    pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(
        nested_in_generic.exports.len(),
        1,
        "nested non-generic #[no_mangle] inside generic fn IS emitted by rustc"
    );
    assert!(check_jni(&manifest, Some(&nested_in_generic), None).report.ok);

    // 13. Benign `#[cfg(test)] mod tests { ... }` (no export/registration
    // tokens) parses cleanly alongside live exports (consistent with other
    // cfg-gated blocks).
    let cfg_test_mod = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}

#[cfg(test)]
mod tests {
    #[test]
    fn unit_smoke() {
        assert_eq!(2 + 2, 4);
    }
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(cfg_test_mod.exports.len(), 1);
    assert!(check_jni(&manifest, Some(&cfg_test_mod), None).report.ok);

    // 14. Canonical `jni` 0.22 `.resolve::<ThrowRuntimeExAndDefault>()`
    // turbofish (with `mut unowned_env` and a typed closure return) passes
    // cleanly without false `FallibleOutsidePanicGuard`.
    let resolve_turbofish = extract_rust_jni_exports_from_source(
        r#"
use jni::errors::ThrowRuntimeExAndDefault;
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(
    mut unowned_env: EnvUnowned<'_>,
    _c: JClass<'_>,
    x: jint,
) -> jint {
    unowned_env
        .with_env(|_env| -> jni::errors::Result<jint> { Ok(x) })
        .resolve::<ThrowRuntimeExAndDefault>()
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    let resolve_out = check_jni(&manifest, Some(&resolve_turbofish), None);
    assert!(
        resolve_out.report.ok,
        "canonical `.resolve::<ThrowRuntimeExAndDefault>()` must pass: {:?}",
        resolve_out.report.diagnostics
    );

    // 15. Single-file `--rust-jni-src` fails closed on `include!(...)`,
    // out-of-line `mod foo;`, and `#[path = ...]`.
    for out_of_file_src in [
        r#"include!("other.rs");"#,
        r#"mod extra_regs;"#,
        r#"#[path = "other.rs"] mod extra_regs {}"#,
    ] {
        extract_rust_jni_exports_from_source(
            out_of_file_src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .expect_err("out-of-file include!/mod;/#[path] must fail closed in --rust-jni-src");
    }

    // 16. Dumped `jni.h` inline `_JNIEnv::FindClass` wrapper definitions
    // delegating to `functions->FindClass(this, name)` do not emit spurious
    // dynamic lookups (call sites remain the authoritative lookup boundary).
    let cpp_jni_wrapper_body = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "jni_wrap.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "enums": [],
          "functions": [
            {
              "symbol": "_ZN7_JNIEnv9FindClassEPKc",
              "unmangled_name": "FindClass",
              "is_extern_c": false,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "ptr", "pointee": { "kind": "void" }, "is_const": false, "is_restrict": false, "may_alias": false },
              "params": [],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_ptr" },
                "param_passing": []
              },
              "body_stmt": {
                "kind": "call",
                "callee_symbol": null,
                "is_indirect": true,
                "args": [
                  { "kind": "var_ref", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct._JNIEnv" } } },
                  { "kind": "var_ref", "ty": { "kind": "ptr", "pointee": { "kind": "int", "bits": 8, "signed": true } } }
                ]
              }
            }
          ]
        }"#,
    )
    .unwrap();
    assert!(
        cpp_jni_wrapper_body.jni_lookups.is_empty(),
        "jni.h inline _JNIEnv wrapper must not emit spurious dynamic lookups: {:?}",
        cpp_jni_wrapper_body.jni_lookups
    );

    // 17. C++ `static` (non-`extern "C"`) free function bound via
    // `RegisterNatives` passes (calling convention checked via
    // `abi_witness.cc == "c"`), while static `Java_*` still requires
    // `extern "C"`.
    let cpp_static_reg = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "reg_cxx.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "enums": [],
          "functions": [
            {
              "symbol": "_ZL10sub_work_cP7_JNIEnvP7_jclassi",
              "unmangled_name": "sub_work_c",
              "is_extern_c": false,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "env", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct._JNIEnv" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "cls", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct._jclass" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 32 }
                ]
              },
              "body_stmt": { "kind": "return", "expr": { "kind": "int_lit", "value": 0 } }
            }
          ],
          "jni_registrations": [
            {
              "class_name": "com/example/Sub",
              "is_dynamic": false,
              "methods": [
                { "name": "work", "signature": "(I)I", "fn_ptr": "_ZL10sub_work_cP7_JNIEnvP7_jclassi" }
              ]
            }
          ]
        }"#,
    )
    .unwrap();
    let static_reg_out = check_jni(&manifest, None, Some(&cpp_static_reg));
    assert!(
        static_reg_out.report.ok,
        "C++ static RegisterNatives target must pass: {:?}",
        static_reg_out.report.diagnostics
    );

    // 18. HotSpot superclass-chain-first lookup: (a) superclass static method
    // shadows an interface default instance method (producing a static-ness
    // mismatch on `GetMethodID`), and (b) an absent non-Object superclass fails
    // closed even when an interface declares a matching method.
    let hier_order_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "native_methods": [],
          "classes": [
            {
              "internal_name": "com/example/IfaceDef",
              "super_name": "java/lang/Object",
              "interfaces": [],
              "native_methods": [],
              "methods": [{ "name": "ping", "descriptor": "()V", "is_static": false }],
              "fields": []
            },
            {
              "internal_name": "com/example/SuperStatic",
              "super_name": "java/lang/Object",
              "interfaces": [],
              "native_methods": [],
              "methods": [{ "name": "ping", "descriptor": "()V", "is_static": true }],
              "fields": []
            },
            {
              "internal_name": "com/example/ChildShadowed",
              "super_name": "com/example/SuperStatic",
              "interfaces": ["com/example/IfaceDef"],
              "native_methods": [],
              "methods": [],
              "fields": []
            },
            {
              "internal_name": "com/example/ChildMissingSup",
              "super_name": "com/example/AbsentSuper",
              "interfaces": ["com/example/IfaceDef"],
              "native_methods": [],
              "methods": [],
              "fields": []
            }
          ]
        }"#,
    )
    .unwrap();
    for cls in ["com/example/ChildShadowed", "com/example/ChildMissingSup"] {
        let lookup_bundle = parse_cpp_bundle(&format!(
            r#"{{
              "schema_version": 1,
              "tu_main_file": "hier.cc",
              "target_triple": "x86_64-unknown-linux-gnu",
              "lang_policy": {{
                "char_is_signed": true,
                "exceptions_enabled": false,
                "fast_math": false,
                "is_cplusplus": true,
                "lang_standard": "c++20",
                "pointer_width_bits": 64,
                "signed_overflow": "iso_ub",
                "strict_aliasing": true
              }},
              "records": [],
              "enums": [],
              "functions": [],
              "jni_lookups": [
                {{
                  "kind": "get_method_id",
                  "class_name": "{cls}",
                  "member_name": "ping",
                  "descriptor": "()V",
                  "is_dynamic": false
                }}
              ]
            }}"#
        ))
        .unwrap();
        let out = check_jni(&hier_order_manifest, None, Some(&lookup_bundle));
        assert!(
            !out.report.ok,
            "superclass-first HotSpot lookup must fail closed for {cls}: {:?}",
            out.report.diagnostics
        );
    }

    // 19. Hidden nested `#[no_mangle]` short symbol inside an exported
    // long-symbol function body is still extracted and caught as
    // `JniOverloadedShortSymbol`.
    let overloaded_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "native_methods": [
            {
              "class_internal_name": "com/example/Over",
              "method_name": "f",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": true,
              "jni_short_symbol": "Java_com_example_Over_f",
              "jni_long_symbol": "Java_com_example_Over_f__I"
            },
            {
              "class_internal_name": "com/example/Over",
              "method_name": "f",
              "jvm_descriptor": "(J)J",
              "is_static": true,
              "is_overloaded": true,
              "jni_short_symbol": "Java_com_example_Over_f",
              "jni_long_symbol": "Java_com_example_Over_f__J"
            }
          ],
          "classes": []
        }"#,
    )
    .unwrap();
    let nested_in_exported = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Over_f__I(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
    #[no_mangle]
    pub extern "system" fn Java_com_example_Over_f(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
    env.with_env(|_| Ok(x)).resolve()
}
#[no_mangle]
pub extern "system" fn Java_com_example_Over_f__J(env: EnvUnowned<'_>, _c: JClass<'_>, x: jlong) -> jlong {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert_eq!(
        nested_in_exported.exports.len(),
        3,
        "hidden nested #[no_mangle] inside exported fn body must be extracted"
    );
    let nested_out = check_jni(&overloaded_manifest, Some(&nested_in_exported), None);
    assert!(!nested_out.report.ok);
    assert!(
        has_code(&nested_out.report.diagnostics, DiagnosticCode::JniOverloadedShortSymbol),
        "hidden nested short symbol must trigger JniOverloadedShortSymbol: {:?}",
        nested_out.report.diagnostics
    );

    // 20. Class initializer (`<clinit>`) is never inherited from a superclass.
    let clinit_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "native_methods": [],
          "classes": [
            {
              "internal_name": "com/example/BaseInit",
              "super_name": "java/lang/Object",
              "interfaces": [],
              "native_methods": [],
              "methods": [{ "name": "<clinit>", "descriptor": "()V", "is_static": true }],
              "fields": []
            },
            {
              "internal_name": "com/example/SubInit",
              "super_name": "com/example/BaseInit",
              "interfaces": [],
              "native_methods": [],
              "methods": [],
              "fields": []
            }
          ]
        }"#,
    )
    .unwrap();
    let clinit_bundle = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "clinit.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "enums": [],
          "functions": [],
          "jni_lookups": [
            {
              "kind": "get_static_method_id",
              "class_name": "com/example/SubInit",
              "member_name": "<clinit>",
              "descriptor": "()V",
              "is_dynamic": false
            }
          ]
        }"#,
    )
    .unwrap();
    let clinit_out = check_jni(&clinit_manifest, None, Some(&clinit_bundle));
    assert!(
        !clinit_out.report.ok,
        "<clinit> must not be inherited from superclass: {:?}",
        clinit_out.report.diagnostics
    );
    assert!(
        has_code(&clinit_out.report.diagnostics, DiagnosticCode::JniLookupTargetMissing),
        "expected JniLookupTargetMissing for inherited <clinit>: {:?}",
        clinit_out.report.diagnostics
    );

    // 21. HotSpot/ART field lookup order (`InstanceKlass::find_field`):
    // skip opposite-static fields when walking the hierarchy and search
    // superinterfaces before superclass for static lookups only:
    // (a) `GetFieldID(Sub, "x", "I")` resolves `Base.x` (instance) even when
    //     `Sub` shadows `x` with a `static` field;
    // (b) `GetStaticFieldID(Sub, "tag", "I")` resolves `Iface.tag` (static)
    //     even when `Base` declares an instance `tag:I`;
    // (c) `GetFieldID(Sub, "onlyStatic", "I")` still fails with
    //     `JniLookupStaticMismatch` when no instance field exists in the
    //     complete hierarchy.
    let field_shadow_manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "native_methods": [],
          "classes": [
            {
              "internal_name": "com/example/IfaceTag",
              "super_name": "java/lang/Object",
              "interfaces": [],
              "native_methods": [],
              "methods": [],
              "fields": [{ "name": "tag", "descriptor": "I", "is_static": true }]
            },
            {
              "internal_name": "com/example/BaseFields",
              "super_name": "java/lang/Object",
              "interfaces": [],
              "native_methods": [],
              "methods": [],
              "fields": [
                { "name": "x", "descriptor": "I", "is_static": false },
                { "name": "tag", "descriptor": "I", "is_static": false }
              ]
            },
            {
              "internal_name": "com/example/SubFields",
              "super_name": "com/example/BaseFields",
              "interfaces": ["com/example/IfaceTag"],
              "native_methods": [],
              "methods": [],
              "fields": [
                { "name": "x", "descriptor": "I", "is_static": true },
                { "name": "onlyStatic", "descriptor": "I", "is_static": true }
              ]
            }
          ]
        }"#,
    )
    .unwrap();
    let field_shadow_ok = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "fields_ok.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "enums": [],
          "functions": [],
          "jni_lookups": [
            {
              "kind": "get_field_id",
              "class_name": "com/example/SubFields",
              "member_name": "x",
              "descriptor": "I",
              "is_dynamic": false
            },
            {
              "kind": "get_static_field_id",
              "class_name": "com/example/SubFields",
              "member_name": "tag",
              "descriptor": "I",
              "is_dynamic": false
            }
          ]
        }"#,
    )
    .unwrap();
    let field_shadow_ok_out = check_jni(&field_shadow_manifest, None, Some(&field_shadow_ok));
    assert!(
        field_shadow_ok_out.report.ok,
        "valid shadowed instance/static field lookups must pass: {:?}",
        field_shadow_ok_out.report.diagnostics
    );
    let field_shadow_bad = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "fields_bad.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "enums": [],
          "functions": [],
          "jni_lookups": [
            {
              "kind": "get_field_id",
              "class_name": "com/example/SubFields",
              "member_name": "onlyStatic",
              "descriptor": "I",
              "is_dynamic": false
            }
          ]
        }"#,
    )
    .unwrap();
    let field_shadow_bad_out = check_jni(&field_shadow_manifest, None, Some(&field_shadow_bad));
    assert!(!field_shadow_bad_out.report.ok);
    assert!(
        has_code(&field_shadow_bad_out.report.diagnostics, DiagnosticCode::JniLookupStaticMismatch),
        "onlyStatic looked up via GetFieldID must still emit JniLookupStaticMismatch: {:?}",
        field_shadow_bad_out.report.diagnostics
    );

    // 22. Arbitrary `jni_op` tags must NOT suppress C/C++ unwind-closure
    // tracking on direct calls to non-JNI symbols or indirect calls lacking a
    // JNI interface `vtable_slot`.
    let fake_jni_op_bundle = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "fake_jni_op.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "enums": [],
          "functions": [
            {
              "symbol": "Java_com_example_Sub_work",
              "unmangled_name": "Java_com_example_Sub_work",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [
                { "name": "env", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct._JNIEnv" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "cls", "ty": { "kind": "ptr", "pointee": { "kind": "record", "id": "struct._jclass" }, "is_const": false, "is_restrict": false, "may_alias": false } },
                { "name": "x", "ty": { "kind": "int", "bits": 32, "signed": true } }
              ],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": [
                  { "kind": "direct_ptr" },
                  { "kind": "direct_ptr" },
                  { "kind": "direct_int", "bits": 32 }
                ]
              },
              "body_stmt": {
                "kind": "call",
                "jni_op": "FindClass",
                "callee_symbol": "may_throw_helper",
                "args": []
              }
            }
          ]
        }"#,
    )
    .unwrap();
    let fake_jni_op_out = check_jni(&manifest, None, Some(&fake_jni_op_bundle));
    assert!(!fake_jni_op_out.report.ok);
    assert!(
        has_code(&fake_jni_op_out.report.diagnostics, DiagnosticCode::UnwindAbiMismatch),
        "non-JNI callee tagged with arbitrary jni_op must still trigger UnwindAbiMismatch: {:?}",
        fake_jni_op_out.report.diagnostics
    );

    // 23. `parse_rust_jni_exports_json` fails closed when `return_ty` is
    // omitted rather than silently defaulting to `void`.
    let missing_ret_err = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "Java_com_example_Sub_work",
              "abi": "system",
              "env_param": "env_unowned",
              "receiver_param": "jclass",
              "params": [{ "name": "x", "ty": "i32" }]
            }
          ]
        }"#,
    )
    .expect_err("omitting return_ty in rust_jni_exports.json must fail closed");
    assert!(
        missing_ret_err.to_string().contains("return_ty"),
        "error should mention missing return_ty: {missing_ret_err}"
    );

    // 24. Defined C/C++ `JNI_OnLoad` / `JNI_OnUnload` entrypoints are audited
    // for `extern "C"`, calling convention, `-fno-exceptions`, and transitive
    // unwind closure (catching a declaration-only callee that may throw into
    // the JVM).
    let onload_unwind_bundle = parse_cpp_bundle(
        r#"{
          "schema_version": 1,
          "tu_main_file": "onload_unwind.cc",
          "target_triple": "x86_64-unknown-linux-gnu",
          "lang_policy": {
            "char_is_signed": true,
            "exceptions_enabled": false,
            "fast_math": false,
            "is_cplusplus": true,
            "lang_standard": "c++20",
            "pointer_width_bits": 64,
            "signed_overflow": "iso_ub",
            "strict_aliasing": true
          },
          "records": [],
          "enums": [],
          "functions": [
            {
              "symbol": "external_init_may_throw",
              "unmangled_name": "external_init_may_throw",
              "is_extern_c": true,
              "is_definition": false,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "void" },
              "params": [],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "ignore" },
                "param_passing": []
              }
            },
            {
              "symbol": "JNI_OnLoad",
              "unmangled_name": "JNI_OnLoad",
              "is_extern_c": true,
              "is_definition": true,
              "is_variadic": false,
              "has_prototype": true,
              "return_ty": { "kind": "int", "bits": 32, "signed": true },
              "params": [],
              "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "direct_int", "bits": 32 },
                "param_passing": []
              },
              "body_stmt": {
                "kind": "call",
                "callee_symbol": "external_init_may_throw",
                "args": []
              }
            }
          ]
        }"#,
    )
    .unwrap();
    let empty_manifest =
        parse_jni_manifest_json(r#"{ "schema_version": 1, "native_methods": [], "classes": [] }"#)
            .unwrap();
    let onload_unwind_out = check_jni(&empty_manifest, None, Some(&onload_unwind_bundle));
    assert!(!onload_unwind_out.report.ok);
    assert!(
        has_code(&onload_unwind_out.report.diagnostics, DiagnosticCode::UnwindAbiMismatch),
        "JNI_OnLoad calling declaration-only callee must trigger UnwindAbiMismatch: {:?}",
        onload_unwind_out.report.diagnostics
    );

    // 25. `JNIEnv` import provenance in `--rust-jni-src`:
    // (a) `use jni::sys::JNIEnv;` / `use jni_sys::*;` with by-value `JNIEnv`
    //     fails closed (`JniEnvParamMismatch`), while `*mut JNIEnv` passes;
    // (b) `use jni::JNIEnv;` with `*mut JNIEnv` fails closed, while by-value
    //     `JNIEnv<'_>` passes;
    // (c) importing both `jni::JNIEnv` and `jni::sys::JNIEnv` fails closed as
    //     ambiguous.
    for bad_env_src in [
        r#"
use jni::sys::JNIEnv;
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(_env: JNIEnv, _c: JClass<'_>, x: jint) -> jint {
    std::panic::catch_unwind(|| x).unwrap_or(0)
}
"#,
        r#"
use jni_sys::*;
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(_env: JNIEnv, _c: JClass<'_>, x: jint) -> jint {
    std::panic::catch_unwind(|| x).unwrap_or(0)
}
"#,
        r#"
use jni::JNIEnv;
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(_env: *mut JNIEnv, _c: JClass<'_>, x: jint) -> jint {
    std::panic::catch_unwind(|| x).unwrap_or(0)
}
"#,
        r#"
use jni::{JNIEnv, sys::JNIEnv};
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(_env: *mut JNIEnv, _c: JClass<'_>, x: jint) -> jint {
    std::panic::catch_unwind(|| x).unwrap_or(0)
}
"#,
    ] {
        let extracted = extract_rust_jni_exports_from_source(
            bad_env_src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .unwrap();
        let out = check_jni(&manifest, Some(&extracted), None);
        assert!(
            !out.report.ok,
            "mismatched/ambiguous JNIEnv import indirection must fail closed: {:?}",
            out.report.diagnostics
        );
        assert!(
            has_code(&out.report.diagnostics, DiagnosticCode::JniEnvParamMismatch),
            "expected JniEnvParamMismatch for JNIEnv provenance mismatch: {:?}",
            out.report.diagnostics
        );
    }
    let raw_ptr_ok = extract_rust_jni_exports_from_source(
        r#"
use jni::sys::JNIEnv;
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(_env: *mut JNIEnv, _c: JClass<'_>, x: jint) -> jint {
    std::panic::catch_unwind(|| x).unwrap_or(0)
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert!(
        check_jni(&manifest, Some(&raw_ptr_ok), None).report.ok,
        "use jni::sys::JNIEnv with *mut JNIEnv must pass"
    );

    // 26. Android NDK Clang triples with `-none-` vendor slot classify as
    // `TargetOs::Android`, while bare-metal `*-unknown-none` / `*-none-elf`
    // remain `TargetOs::Other`.
    for android_ndk_triple in [
        "aarch64-none-linux-android21",
        "armv7-none-linux-androideabi21",
        "x86_64-none-linux-android21",
    ] {
        assert_eq!(
            crate::rust_desc::TargetOs::from_triple(android_ndk_triple),
            crate::rust_desc::TargetOs::Android,
            "NDK triple {android_ndk_triple} must classify as Android"
        );
    }
    for bare_metal in
        ["aarch64-unknown-none", "thumbv7em-none-eabihf", "riscv32imac-unknown-none-elf"]
    {
        assert!(
            matches!(
                crate::rust_desc::TargetOs::from_triple(bare_metal),
                crate::rust_desc::TargetOs::Other(_)
            ),
            "bare-metal triple {bare_metal} must classify as Other"
        );
    }

    // 27. Leading-pipe `match` arms outside the panic guard must NOT be
    // skipped as a closure parameter list.
    let leading_pipe_src = extract_rust_jni_exports_from_source(
        r#"
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(env: EnvUnowned<'_>, _c: JClass<'_>, x: jint) -> jint {
    let v = match x {
        | 0 => may_panic(x),
        | _ => 0,
    };
    env.with_env(|_| Ok(v)).resolve()
}
"#,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    let leading_pipe_out = check_jni(&manifest, Some(&leading_pipe_src), None);
    assert!(!leading_pipe_out.report.ok);
    assert!(
        has_code(&leading_pipe_out.report.diagnostics, DiagnosticCode::FallibleOutsidePanicGuard),
        "leading-pipe match arm call outside guard must trigger FallibleOutsidePanicGuard: {:?}",
        leading_pipe_out.report.diagnostics
    );

    // 28. Raw `jni-sys` function-table `RegisterNatives` and `FindClass` calls
    // in `--rust-jni-src` fail closed as dynamic registrations / lookups.
    for raw_table_src in [
        r#"
use jni::sys::JNIEnv;
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(env: *mut JNIEnv, _c: JClass<'_>, x: jint) -> jint {
    let _ = std::panic::catch_unwind(|| unsafe { ((**env).RegisterNatives.unwrap())(env, _c, std::ptr::null(), 0) });
    x
}
"#,
        r#"
use jni::sys::JNIEnv;
#[no_mangle]
pub extern "system" fn Java_com_example_Sub_work(env: *mut JNIEnv, _c: JClass<'_>, x: jint) -> jint {
    let _ = std::panic::catch_unwind(|| unsafe { ((**env).FindClass.unwrap())(env, std::ptr::null()) });
    x
}
"#,
    ] {
        let extracted = extract_rust_jni_exports_from_source(
            raw_table_src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .unwrap();
        let out = check_jni(&manifest, Some(&extracted), None);
        assert!(!out.report.ok);
        assert!(
            has_code(&out.report.diagnostics, DiagnosticCode::JniDynamicLookupUnsupported),
            "raw jni-sys table RegisterNatives/FindClass must fail closed: {:?}",
            out.report.diagnostics
        );
    }

    // 29. Under `-Cpanic=unwind`, an export carrying both a catching guard and
    // attested panic-freedom (`has_reachable_panic: false`, without
    // `has_fallible_outside_guard`) passes consistently with `guard: "none"`.
    let panic_free_with_guard = parse_rust_jni_exports_json(
        r#"{
          "schema_version": 1,
          "target_triple": "x86_64-unknown-linux-gnu",
          "panic_strategy": "unwind",
          "exports": [
            {
              "rust_name": "Java_com_example_Sub_work",
              "abi": "system",
              "env_param": "env_unowned",
              "receiver_param": "jclass",
              "params": [{ "name": "x", "ty": "i32" }],
              "return_ty": "i32",
              "panic_analysis": {
                "guard": "with_env",
                "has_reachable_panic": false
              }
            }
          ]
        }"#,
    )
    .unwrap();
    let panic_free_out = check_jni(&manifest, Some(&panic_free_with_guard), None);
    assert!(
        panic_free_out.report.ok,
        "attested panic-free export with catching guard must pass under -Cpanic=unwind: {:?}",
        panic_free_out.report.diagnostics
    );
}

#[test]
fn chained_logical_or_and_trailing_dot_after_guard_remain_fail_closed() {
    let manifest = parse_jni_manifest_json(
        r#"{
          "schema_version": 1,
          "classes": [
            {
              "internal_name": "com/example/OrScan",
              "super_name": "java/lang/Object",
              "interfaces": [],
              "methods": [
                { "name": "work", "descriptor": "(I)I", "is_static": true, "is_native": true }
              ],
              "fields": []
            }
          ],
          "native_methods": [
            {
              "class_internal_name": "com/example/OrScan",
              "method_name": "work",
              "jvm_descriptor": "(I)I",
              "is_static": true,
              "is_overloaded": false,
              "jni_short_symbol": "Java_com_example_OrScan_work",
              "jni_long_symbol": "Java_com_example_OrScan_work__I"
            }
          ]
        }"#,
    )
    .unwrap();

    // Chained `||` and `|| ... |` outside a catching guard must scan the middle
    // operand and flag `FallibleOutsidePanicGuard` under `-Cpanic=unwind`.
    for (label, expr) in [
        ("chained_or_call", "false || may_panic() || false"),
        ("or_then_bitor_call", "false || may_panic() | false"),
        ("try_then_bitor_call", "x? | may_panic() | false"),
    ] {
        let src = format!(
            r#"
#[no_mangle]
pub extern "system" fn Java_com_example_OrScan_work(
    mut env: EnvUnowned<'_>,
    _cls: JClass<'_>,
    x: jint,
) -> jint {{
    let _ = {expr};
    env.with_env(|_| Ok(x)).resolve()
}}
"#
        );
        let extracted = extract_rust_jni_exports_from_source(
            &src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .unwrap();
        assert_eq!(extracted.exports.len(), 1, "case `{label}`");
        assert_eq!(
            extracted.exports[0].panic_analysis.guard,
            crate::rust_desc::PanicGuardKind::EnvUnownedWithEnv,
            "case `{label}`"
        );
        assert_eq!(
            extracted.exports[0].panic_analysis.has_fallible_outside_guard,
            Some(true),
            "case `{label}` must detect fallible middle operand"
        );
        let out = check_jni(&manifest, Some(&extracted), None);
        assert!(!out.report.ok, "case `{label}` must fail under -Cpanic=unwind");
        assert!(
            has_code(&out.report.diagnostics, DiagnosticCode::FallibleOutsidePanicGuard),
            "case `{label}` must emit FallibleOutsidePanicGuard: {:?}",
            out.report.diagnostics
        );
    }

    // Lookups and dynamic registrations in the middle operand of chained `||`
    // inside a catching guard must still be extracted (not skipped as closure
    // parameters).
    let lookup_in_or_src = r#"
#[no_mangle]
pub extern "system" fn Java_com_example_OrScan_work(
    mut env: EnvUnowned<'_>,
    _cls: JClass<'_>,
    x: jint,
) -> jint {
    env.with_env(|e| {
        let _ = false || e.find_class("com/example/Missing").is_ok() || false;
        Ok(x)
    })
    .resolve()
}
"#;
    let lookup_extracted = extract_rust_jni_exports_from_source(
        lookup_in_or_src,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert!(
        lookup_extracted.exports[0]
            .lookups
            .iter()
            .any(|l| l.class_name.as_deref() == Some("com/example/Missing")),
        "find_class in middle operand of chained `||` must be extracted: {:?}",
        lookup_extracted.exports[0].lookups
    );
    let lookup_out = check_jni(&manifest, Some(&lookup_extracted), None);
    assert!(
        has_code(&lookup_out.report.diagnostics, DiagnosticCode::JniLookupTargetMissing),
        "extracted missing find_class inside chained `||` must fail check_jni: {:?}",
        lookup_out.report.diagnostics
    );

    let reg_in_or_src = r#"
#[no_mangle]
pub extern "system" fn Java_com_example_OrScan_work(
    mut env: EnvUnowned<'_>,
    cls: JClass<'_>,
    x: jint,
) -> jint {
    env.with_env(|e| {
        let _ = false || e.register_native_methods(cls, &[]).is_ok() || false;
        Ok(x)
    })
    .resolve()
}
"#;
    let reg_extracted = extract_rust_jni_exports_from_source(
        reg_in_or_src,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .unwrap();
    assert!(
        !reg_extracted.registrations.is_empty(),
        "register_native_methods in middle operand of chained `||` must be extracted"
    );

    // Malformed body ending in `.` immediately after a recognized guard must
    // not panic with index-out-of-bounds.
    let trailing_dot_src = r#"
#[no_mangle]
pub extern "system" fn Java_com_example_OrScan_work(
    mut env: EnvUnowned<'_>,
    _cls: JClass<'_>,
    x: jint,
) -> jint {
    env.with_env(|_| Ok(x)).
}
"#;
    let dot_res = extract_rust_jni_exports_from_source(
        trailing_dot_src,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    );
    match dot_res {
        Ok(parsed) => {
            assert_eq!(parsed.exports.len(), 1);
            assert_eq!(parsed.exports[0].panic_analysis.has_fallible_outside_guard, Some(true));
        }
        Err(err) => {
            assert!(!err.to_string().is_empty(), "expected non-empty ParseError message: {err:?}");
        }
    }
}

#[test]
fn rust_jni_src_rejects_unknown_attributes_and_accepts_inert_allowlist() {
    // 1. Unknown/proc-macro attributes on exported functions or enclosing items
    // containing export/registration tokens must fail closed with
    // `ParseError::Schema`.
    let rejected_cases = [
        (
            "unknown_before_no_mangle",
            r#"
#[tracing::instrument(skip_all)]
#[no_mangle]
pub extern "system" fn Java_com_example_Attr_work(
    mut env: EnvUnowned<'_>,
    _cls: JClass<'_>,
    x: jint,
) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        ),
        (
            "unknown_after_no_mangle",
            r#"
#[no_mangle]
#[tracing::instrument(skip_all)]
pub extern "system" fn Java_com_example_Attr_work(
    mut env: EnvUnowned<'_>,
    _cls: JClass<'_>,
    x: jint,
) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
"#,
        ),
        (
            "unknown_on_enclosing_mod",
            r#"
#[custom_macro]
mod inner {
    #[no_mangle]
    pub extern "system" fn Java_com_example_Attr_work(
        mut env: EnvUnowned<'_>,
        _cls: JClass<'_>,
        x: jint,
    ) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
}
"#,
        ),
        (
            "unknown_on_enclosing_impl",
            r#"
struct Holder;
#[custom_macro]
impl Holder {
    #[no_mangle]
    pub extern "system" fn Java_com_example_Attr_work(
        mut env: EnvUnowned<'_>,
        _cls: JClass<'_>,
        x: jint,
    ) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
}
"#,
        ),
        (
            "unknown_on_enclosing_trait_with_reg",
            r#"
#[custom_macro]
trait Reg {
    fn init(env: &mut JNIEnv<'_>, cls: JClass<'_>) {
        let _ = env.register_native_methods(cls, &[]);
    }
}
"#,
        ),
        (
            "unknown_on_enclosing_const_block",
            r#"
#[custom_macro]
const _: () = {
    #[no_mangle]
    pub extern "system" fn Java_com_example_Attr_work(
        mut env: EnvUnowned<'_>,
        _cls: JClass<'_>,
        x: jint,
    ) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
};
"#,
        ),
        (
            "unknown_on_enclosing_fn",
            r#"
#[custom_macro]
fn outer() {
    #[no_mangle]
    pub extern "system" fn Java_com_example_Attr_work(
        mut env: EnvUnowned<'_>,
        _cls: JClass<'_>,
        x: jint,
    ) -> jint {
        env.with_env(|_| Ok(x)).resolve()
    }
}
"#,
        ),
    ];

    for (label, src) in rejected_cases {
        let err = extract_rust_jni_exports_from_source(
            src,
            "x86_64-unknown-linux-gnu",
            PanicStrategy::Unwind,
        )
        .expect_err(&format!("case `{label}` must fail closed with ParseError::Schema"));
        assert!(
            matches!(err, crate::report::ParseError::Schema(_)),
            "case `{label}` expected ParseError::Schema, got {err:?}"
        );
        assert!(
            err.to_string().contains("unsupported attribute"),
            "case `{label}` expected unsupported attribute diagnostic, got: {err}"
        );
    }

    // 2. Allowlisted inert built-in attributes and unrelated attributed items
    // preceding an export must succeed.
    let allowed_src = r#"
#[derive(Debug, Clone)]
struct Helper {
    val: i32,
}

#[derive(Debug)]
struct Unit;

#[doc = "JNI entry point"]
#[allow(non_snake_case)]
#[warn(unused_variables)]
#[deny(clippy::unwrap_used)]
#[forbid(unsafe_op_in_unsafe_fn)]
#[expect(dead_code)]
#[inline(always)]
#[cold]
#[must_use]
#[deprecated(note = "legacy")]
#[link_section = ".text.jni"]
#[rustfmt::skip]
#[clippy::allow(unused)]
#[no_mangle]
pub extern "system" fn Java_com_example_Attr_work(
    mut env: EnvUnowned<'_>,
    _cls: JClass<'_>,
    x: jint,
) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}

#[unsafe(link_section = ".text.jni")]
#[unsafe(export_name = "Java_com_example_Attr_work2")]
pub extern "system" fn renamed(
    mut env: EnvUnowned<'_>,
    _cls: JClass<'_>,
    x: jint,
) -> jint {
    env.with_env(|_| Ok(x)).resolve()
}
"#;
    let parsed = extract_rust_jni_exports_from_source(
        allowed_src,
        "x86_64-unknown-linux-gnu",
        PanicStrategy::Unwind,
    )
    .expect("allowlisted inert attributes must pass");
    assert_eq!(parsed.exports.len(), 2);
    assert_eq!(parsed.exports[0].export_symbol, "Java_com_example_Attr_work");
    assert_eq!(parsed.exports[1].export_symbol, "Java_com_example_Attr_work2");
}
