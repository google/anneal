// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema, callee-walker, ABI passing, and Rust descriptor edge-case tests for
//! `anneal_ffi_check::{cpp_bundle, rust_desc}`.

#![forbid(unsafe_code)]

use anneal_ffi_check::{
    cpp_bundle::{parse_abi_passing, parse_cpp_bundle, AbiPassing, CppMethodKind, CppType},
    report::ParseError,
    rust_desc::{
        parse_rust_descriptor_json, ByteRange, FfiDirection, RustAbi, RustFfiDescriptor, RustType,
    },
};
use serde_json::{json, Value};

fn base_bundle() -> Value {
    json!({
        "schema_version": 1, "tu_main_file": "unit.cc",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": true, "lang_standard": "c++20", "pointer_width_bits": 64,
            "c_long_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "ub", "exceptions_enabled": true, "fast_math": false,
            "little_endian": true
        },
        "records": [], "functions": []
    })
}

fn base_cpp_fn(sym: &str, body: Value) -> Value {
    json!({
        "symbol": sym, "unmangled_name": sym, "is_extern_c": true, "is_definition": true,
        "is_variadic": false, "return_ty": { "kind": "void" }, "params": [],
        "abi_witness": {
            "cc": "c", "return_passing": { "kind": "ignore" }, "param_passing": []
        },
        "body_stmt": body
    })
}

fn base_rust_desc() -> Value {
    json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "pointer_width_bits": 64, "c_char_is_signed": true, "c_long_bits": 64,
        "records": [], "enums": [], "functions": []
    })
}

fn assert_bundle_schema_err(val: &Value, needle: &str) {
    match parse_cpp_bundle(&val.to_string()) {
        Err(ParseError::Schema(msg)) => assert!(msg.contains(needle), "got `{msg}`"),
        other => panic!("expected Schema({needle}), got {other:?}"),
    }
}

fn assert_rust_schema_err(val: &Value, needle: &str) {
    match parse_rust_descriptor_json(&val.to_string()) {
        Err(ParseError::Schema(msg)) => assert!(msg.contains(needle), "got `{msg}`"),
        other => panic!("expected Schema({needle}), got {other:?}"),
    }
}

type Mutator = fn(&mut Value);

fn check_bad_cases(base: &Value, cases: &[(Mutator, &str)], check: fn(&Value, &str)) {
    for &(mutate, needle) in cases {
        let mut bad = base.clone();
        mutate(&mut bad);
        check(&bad, needle);
    }
}

#[test]
fn cpp_bundle_schema_enums_records_and_type_variants() {
    assert!(matches!(parse_cpp_bundle("{bad"), Err(ParseError::Json(_))));
    assert_bundle_schema_err(&json!([]), "bundle: expected JSON object");

    let mut bad_ver = base_bundle();
    bad_ver["schema_version"] = json!(2);
    assert_bundle_schema_err(&bad_ver, "schema_version 2");

    let mut good = base_bundle();
    good["enums"] = json!([
        {
            "id": "E1", "name": "Mode", "qualified_name": "ns::Mode",
            "is_anonymous_typedef": true, "bits": 8, "signed": false,
            "underlying_is_bool": true, "is_fixed": true, "is_scoped": false,
            "enumerators": [{ "name": "Ok", "value_str": "1" }]
        },
        { "name": "Bare", "bits": 32, "signed": true }
    ]);
    good["records"] = json!([
        {
            "id": "R1", "name": "CFields", "is_union": false, "size_bytes": 16, "align_bytes": 8,
            "fields": [
                { "name": "bits", "offset_bits": 0, "bit_width": 5, "ty": { "kind": "bool" } },
                { "name": "np", "offset_bits": 64, "ty": { "kind": "nullptr_t" } },
                {
                    "name": "arr", "offset_bits": 128,
                    "ty": {
                        "kind": "array",
                        "elem": { "kind": "unsupported", "desc": "vec" },
                        "len": 2
                    }
                }
            ]
        },
        {
            "id": "R2", "name": "Derived", "is_union": false, "size_bytes": 24, "align_bytes": 8,
            "is_cxx_record": true, "is_polymorphic": false, "is_trivially_copyable": false,
            "has_non_trivial_dtor": true, "dtor_symbol": "_ZN7DerivedD1Ev", "has_mutable": false,
            "bases": [
                { "record_id": "BaseA", "is_virtual": false, "offset_bytes": 0 },
                { "record_id": "BaseV", "is_virtual": true }
            ],
            "fields": [
                {
                    "name": "rref", "offset_bits": 64,
                    "ty": {
                        "kind": "ref", "pointee": { "kind": "record", "id": "R1" },
                        "is_const": true, "is_rvalue": true
                    }
                },
                {
                    "name": "alias_ref", "offset_bits": 128,
                    "ty": {
                        "kind": "ref", "pointee": { "kind": "void" },
                        "is_const": false, "is_rvalue": false, "may_alias": true
                    }
                }
            ]
        }
    ]);
    let bundle = parse_cpp_bundle(&good.to_string()).expect("valid bundle");
    assert_eq!(bundle.enums.len(), 2);
    assert!(bundle.enums[0].is_anonymous_typedef && bundle.enums[0].underlying_is_bool);
    assert!(!bundle.enums[1].is_anonymous_typedef && !bundle.enums[1].underlying_is_bool);
    assert_eq!(bundle.enums[1].enumerators, None);
    let r0 = &bundle.records[0];
    let r1 = &bundle.records[1];
    assert!(!r0.is_polymorphic && r0.is_trivially_copyable && r0.fields[0].bit_width == Some(5));
    assert_eq!(r0.fields[1].ty, CppType::NullPtrT);
    assert_eq!(
        r0.fields[2].ty,
        CppType::Array { elem: Box::new(CppType::Unsupported { desc: "vec".into() }), len: 2 }
    );
    assert_eq!((r1.bases[0].offset_bytes, r1.bases[1].offset_bytes), (Some(0), None));
    assert_eq!(
        r1.fields[0].ty,
        CppType::Ref {
            pointee: Box::new(CppType::Record { id: "R1".into() }),
            is_const: true,
            is_rvalue: true,
            may_alias: false,
        }
    );
    assert!(matches!(r1.fields[1].ty, CppType::Ref { may_alias: true, .. }));

    let bad_cases: &[(Mutator, &str)] = &[
        (|v| v["enums"] = json!({}), "field `enums` must be an array"),
        (|v| v["enums"][0]["enumerators"] = json!(12), "field `enumerators` must be an array"),
        (|v| v["enums"][0]["qualified_name"] = json!(123), "must be a string or null"),
        (|v| v["enums"][0]["is_fixed"] = json!("yes"), "must be a bool or null"),
        (|v| v["records"][0]["fields"][0]["bit_width"] = json!(-1), "field `bit_width`"),
        (|v| v["records"][0]["fields"][0]["ty"] = json!({ "kind": "bogus" }), "kind `bogus`"),
        (
            |v| {
                v["records"][1].as_object_mut().unwrap().remove("is_polymorphic");
            },
            "is_polymorphic",
        ),
        (|v| v["records"][1]["bases"] = json!("nope"), "`bases` must be an array"),
        (|v| v["records"][1]["bases"][0]["offset_bytes"] = json!("bad"), "base `offset_bytes`"),
    ];
    check_bad_cases(&good, bad_cases, assert_bundle_schema_err);
}

#[test]
fn cpp_bundle_body_callee_walkers_and_abi_passing_edges() {
    let mut bundle_val = base_bundle();
    let mut fn_triv = base_cpp_fn(
        "f_clean",
        json!([
            { "kind": "call", "trivial_assign": true, "callee_symbol": "must_skip" },
            { "kind": "call", "is_builtin": true, "callee_symbol": "__builtin_expect" },
            { "kind": "construct", "is_trivial": true, "ctor_symbol": "triv_ctor" },
            { "kind": "construct", "is_trivial": false, "ctor_symbol": "real_ctor" },
            {
                "kind": "var", "dtor_symbol": "local_dtor",
                "ty": { "kind": "unsupported", "dtor_symbol": "ty_dtor" }
            }
        ]),
    );
    fn_triv["ctor_inits"] = json!([{ "kind": "call", "callee_symbol": "init_cal" }]);
    fn_triv["member_dtors"] = json!([{ "dtor_symbol": "mem_dtor" }]);
    fn_triv["base_dtors"] = json!([{ "dtor_symbol": "base_dtor" }]);
    fn_triv["params"] = json!([{ "name": "p", "ty": { "kind": "void" }, "dtor_symbol": "p_dtor" }]);

    let mut fns = vec![fn_triv];
    let opaque_specs = [
        (
            "f_builtin",
            json!({ "kind": "call", "is_builtin": true, "callee_symbol": "abort" }),
            "method",
        ),
        ("f_indir", json!({ "kind": "call", "is_indirect": true, "callee_symbol": "s" }), "ctor"),
        ("f_virt", json!({ "kind": "call", "is_virtual": true, "callee_symbol": "s" }), "dtor"),
        ("f_unk", json!({ "kind": "unsupported_expr" }), "free"),
    ];
    for (sym, body, mk) in opaque_specs {
        let mut item = base_cpp_fn(sym, body);
        item["method_kind"] = json!(mk);
        if sym == "f_unk" {
            item["abi_witness"] = json!({ "cc": "unknown" });
        }
        fns.push(item);
    }
    bundle_val["functions"] = Value::Array(fns);
    let parsed = parse_cpp_bundle(&bundle_val.to_string()).expect("functions parse");
    let clean = &parsed.functions[0];
    assert!(!clean.has_opaque_call && clean.method_kind == CppMethodKind::Free);
    assert_eq!(
        clean.direct_callees,
        ["base_dtor", "init_cal", "local_dtor", "mem_dtor", "p_dtor", "real_ctor"]
    );
    let kinds =
        [CppMethodKind::Method, CppMethodKind::Ctor, CppMethodKind::Dtor, CppMethodKind::Free];
    for (idx, kind) in kinds.into_iter().enumerate() {
        let f = &parsed.functions[idx + 1];
        assert!(f.has_opaque_call && f.method_kind == kind && f.direct_callees.is_empty());
    }
    assert!(parsed.functions[4].abi_witness.return_passing.is_none());

    let mut bad_mk = bundle_val;
    bad_mk["functions"][0]["method_kind"] = json!("coro");
    assert_bundle_schema_err(&bad_mk, "unknown method_kind `coro`");

    // Verify all AbiPassing variants and unknown passing kind error.
    for (raw, expected) in [
        (json!({ "kind": "direct_int", "bits": 32 }), AbiPassing::DirectInt { bits: 32 }),
        (
            json!({ "kind": "extend_int", "bits": 1, "sign_ext": false }),
            AbiPassing::ExtendInt { bits: 1, sign_ext: false },
        ),
        (json!({ "kind": "direct_ptr" }), AbiPassing::DirectPtr),
        (
            json!({ "kind": "direct_other", "desc": "x" }),
            AbiPassing::DirectOther { desc: "x".into() },
        ),
        (json!({ "kind": "ignore" }), AbiPassing::Ignore),
        (json!({ "kind": "indirect", "byval": true }), AbiPassing::Indirect { byval: true }),
        (json!({ "kind": "other", "desc": "y" }), AbiPassing::Other { desc: "y".into() }),
    ] {
        assert_eq!(parse_abi_passing(&raw, "arg").unwrap(), expected);
    }
    match parse_abi_passing(&json!({ "kind": "vec" }), "arg") {
        Err(ParseError::Schema(msg)) => {
            assert!(msg.contains("unknown abi_witness passing kind `vec`"))
        }
        other => panic!("expected unknown passing error, got {other:?}"),
    }
}

#[test]
fn rust_desc_records_enums_padding_and_schema_guards() {
    assert!(matches!(parse_rust_descriptor_json("{"), Err(ParseError::Json(_))));
    let mut bad_ver = base_rust_desc();
    bad_ver["schema_version"] = json!(2);
    assert_rust_schema_err(&bad_ver, "schema_version 2");

    for key in ["records", "enums", "functions"] {
        let mut bad = base_rust_desc();
        bad[key] = json!("not_arr");
        assert_rust_schema_err(&bad, &format!("`{key}` must be an array"));
    }

    let mut good = base_rust_desc();
    good["records"] = json!([{
        "rust_name": "Pair", "cpp_record": "Pair", "repr": "C", "size_bytes": 8, "align_bytes": 4,
        "fields": [{ "name": "hi", "offset_bits": 8 }],
        "unread_padding_ranges": [{ "start_byte": 4, "end_byte": 8 }]
    }]);
    good["enums"] = json!([
        {
            "rust_name": "Mode", "cpp_name": "Mode", "repr_bits": 64, "repr_signed": true,
            "discriminants": ["-2", -1, u64::MAX]
        },
        { "rust_name": "Open", "cpp_name": "Open", "repr_bits": 8, "repr_signed": false }
    ]);
    let desc: RustFfiDescriptor =
        parse_rust_descriptor_json(&good.to_string()).expect("valid desc");
    assert_eq!(desc.records[0].fields[0].offset_bits, 8);
    assert_eq!(desc.records[0].unread_padding_ranges, [ByteRange { start_byte: 4, end_byte: 8 }]);
    assert_eq!(desc.enums[0].discriminants.as_ref().unwrap(), &["-2", "-1", &u64::MAX.to_string()]);
    assert_eq!(desc.enums[1].discriminants, None);

    let bad_cases: &[(Mutator, &str)] = &[
        (
            |v| {
                v["records"][0]["fields"][0].as_object_mut().unwrap().remove("offset_bits");
            },
            "missing required `offset_bytes` or `offset_bits`",
        ),
        (|v| v["records"][0]["unread_padding_ranges"] = json!(1), "must be an array"),
        (
            |v| v["records"][0]["unread_padding_ranges"][0]["end_byte"] = json!(4),
            "invalid unread_padding_ranges [4..4)",
        ),
        (|v| v["enums"][0]["discriminants"] = json!({}), "`discriminants` must be an array"),
        (|v| v["enums"][0]["discriminants"] = json!([true]), "each entry in `discriminants`"),
    ];
    check_bad_cases(&good, bad_cases, assert_rust_schema_err);
}

#[test]
fn rust_desc_function_directions_abis_and_type_variants() {
    let mut desc = base_rust_desc();
    desc["functions"] = json!([
        {
            "rust_name": "f_imp", "abi": "C", "return_ty": { "kind": "void" },
            "params": [
                { "name": "a", "ty": { "kind": "c_char" } },
                { "name": "b", "ty": { "kind": "c_ulong" } },
                {
                    "name": "c",
                    "ty": { "kind": "c_enum", "name": "E", "bits": 32, "signed": false }
                },
                {
                    "name": "d",
                    "ty": { "kind": "ptr", "pointee": { "kind": "opaque", "name": "Ctx" } }
                }
            ]
        },
        {
            "rust_name": "f_exp", "direction": "export", "abi": "C-unwind",
            "return_ty": { "kind": "c_long" },
            "params": [
                { "name": "x", "ty": { "kind": "bool" } },
                { "name": "y", "ty": { "kind": "int", "bits": 16, "signed": true } },
                { "name": "z", "ty": { "kind": "enum", "name": "M", "bits": 8, "signed": false } },
                { "name": "arr", "ty": { "kind": "array", "elem": { "kind": "unit" }, "len": 4 } },
                { "name": "rec", "ty": { "kind": "record", "name": "Pair" } },
                { "name": "pad", "ty": { "kind": "maybe_uninit_bytes", "len": 4 } }
            ],
            "abi_witness": {
                "cc": "c",
                "return_passing": { "kind": "extend_int", "bits": 64, "sign_ext": true },
                "param_passing": []
            }
        },
        {
            "rust_name": "f_sys", "direction": "import", "abi": "system",
            "return_ty": { "kind": "unit" }, "params": []
        },
        {
            "rust_name": "f_sys_u", "direction": "import", "abi": "system-unwind",
            "return_ty": { "kind": "unit" }, "params": []
        },
        {
            "rust_name": "f_stdcall", "direction": "import", "abi": "stdcall",
            "return_ty": { "kind": "unit" }, "params": []
        }
    ]);
    let parsed = parse_rust_descriptor_json(&desc.to_string()).expect("valid funcs");
    let f0 = &parsed.functions[0];
    let f1 = &parsed.functions[1];
    let f2 = &parsed.functions[2];
    let f3 = &parsed.functions[3];
    let f4 = &parsed.functions[4];
    assert_eq!(f0.direction, FfiDirection::Import);
    assert_eq!((&f0.abi, f0.abi.as_str()), (&RustAbi::C, "C"));
    assert_eq!(f0.params[0].ty, RustType::CChar);
    assert_eq!(f0.params[1].ty, RustType::CULong);
    assert_eq!(f0.params[2].ty, RustType::CEnum { name: "E".into(), bits: 32, signed: false });
    let oq = Box::new(RustType::Opaque { name: "Ctx".into() });
    assert_eq!(f0.params[3].ty, RustType::Ptr { pointee: oq, is_const: false, non_null: false });
    assert_eq!(f1.direction, FfiDirection::Export);
    assert_eq!((&f1.abi, f1.abi.as_str()), (&RustAbi::CUnwind, "C-unwind"));
    assert_eq!(f1.return_ty, RustType::CLong);
    assert!(f1.abi_witness.is_some());
    assert_eq!((&f2.abi, f2.abi.as_str()), (&RustAbi::System, "system"));
    assert_eq!((&f3.abi, f3.abi.as_str()), (&RustAbi::SystemUnwind, "system-unwind"));
    assert_eq!((&f4.abi, f4.abi.as_str()), (&RustAbi::Other("stdcall".into()), "stdcall"));

    check_bad_cases(
        &desc,
        &[
            (
                |v| v["functions"][0]["direction"] = json!("sideways"),
                "unknown direction `sideways`",
            ),
            (
                |v| v["functions"][0]["return_ty"] = json!({ "kind": "f128" }),
                "unknown rust type `f128`",
            ),
        ],
        assert_rust_schema_err,
    );
}
