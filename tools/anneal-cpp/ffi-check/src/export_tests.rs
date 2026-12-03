// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Positive and negative-control tests for Track 1 export ABI coupling:
//! - `direction: import | export` and reversed unwind checks,
//! - fail-closed rejection of unprototyped C declarations
//!   (`FunctionNoProtoType`),
//! - typed enum & prototype parity (`c_enum`, closed `enum`, enum-vs-int drift,
//!   cross-enum drift, discriminant set parity),
//! - `lang_policy.c_long_bits` validation,
//! - `const`-consistency checks vs `safety_pre_requires_write`,
//! - non-fatal export validity disclosure warnings with baseline caveat, and
//! - `--emit-c-asserts` header generation verified against a real C/C++
//!   compiler.

use std::process::Command;

use crate::{
    check_ffi, emit_c_asserts, parse_cpp_bundle, parse_rust_descriptor_json, Diagnostic,
    DiagnosticCode, WarningCode,
};

fn has_code(diags: &[Diagnostic], code: DiagnosticCode) -> bool {
    diags.iter().any(|d| d.code == code)
}

#[test]
fn export_direction_reverses_unwind_check_and_rejects_definitions_and_variadics() {
    // C++ header compiled WITH `-fexceptions` declaring a non-unwinding
    // `extern "C"` Rust export, plus a second function that is a definition
    // and a third that is variadic.
    let cpp = r#"{
      "schema_version": 1,
      "tu_main_file": "exports.h",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
        "c_long_bits": 64,
        "exceptions_enabled": true,
        "fast_math": false,
        "is_cplusplus": true,
        "lang_standard": "c++20",
        "little_endian": true,
        "pointer_width_bits": 64,
        "signed_overflow": "iso_ub",
        "strict_aliasing": true
      },
      "records": [],
      "enums": [],
      "functions": [
        {
          "symbol": "rust_parse_header",
          "unmangled_name": "rust_parse_header",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "int", "bits": 32, "signed": true, "is_char_like": false },
          "params": [
            { "name": "len", "ty": { "kind": "int", "bits": 64, "signed": false, "is_char_like": false } }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "direct_int", "bits": 32 },
            "param_passing": [ { "kind": "direct_int", "bits": 64 } ]
          },
          "body_stmt": null
        },
        {
          "symbol": "defined_in_cpp",
          "unmangled_name": "defined_in_cpp",
          "is_extern_c": true,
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
        },
        {
          "symbol": "variadic_export",
          "unmangled_name": "variadic_export",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": true,
          "has_prototype": true,
          "return_ty": { "kind": "int", "bits": 32, "signed": true, "is_char_like": false },
          "params": [
            { "name": "n", "ty": { "kind": "int", "bits": 32, "signed": true, "is_char_like": false } }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "direct_int", "bits": 32 },
            "param_passing": [ { "kind": "direct_int", "bits": 32 } ]
          },
          "body_stmt": null
        }
      ]
    }"#;
    let bundle = parse_cpp_bundle(cpp).unwrap();

    // Positive: `direction: "export"` + `abi: "C"` passes even when
    // `exceptions_enabled == true` and `is_definition == false`.
    let rust_ok = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "c_long_bits": 64,
      "functions": [
        {
          "rust_name": "rust_parse_header",
          "cpp_symbol": "rust_parse_header",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "int", "bits": 32, "signed": true },
          "params": [
            { "name": "len", "ty": { "kind": "int", "bits": 64, "signed": false } }
          ]
        }
      ]
    }"#;
    let ok = check_ffi(&bundle, &parse_rust_descriptor_json(rust_ok).unwrap());
    assert!(ok.report.ok, "unexpected diagnostics: {:?}", ok.report.diagnostics);
    assert!(ok.report.warnings.is_empty());
    assert_eq!(ok.matched_exports.len(), 1);

    // Negative 1: `direction: "export"` + `abi: "C-unwind"` is refused.
    let rust_unwind = rust_ok.replace(r#""abi": "C""#, r#""abi": "C-unwind""#);
    let bad_unwind = check_ffi(&bundle, &parse_rust_descriptor_json(&rust_unwind).unwrap());
    assert!(!bad_unwind.report.ok);
    assert!(has_code(&bad_unwind.report.diagnostics, DiagnosticCode::UnwindAbiMismatch));
    assert!(bad_unwind.matched_exports.is_empty());

    // Negative 2: `direction: "export"` matching a C/C++ definition fails
    // closed.
    let rust_def = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "functions": [
        {
          "rust_name": "defined_in_cpp",
          "cpp_symbol": "defined_in_cpp",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "void" },
          "params": []
        }
      ]
    }"#;
    let bad_def = check_ffi(&bundle, &parse_rust_descriptor_json(rust_def).unwrap());
    assert!(!bad_def.report.ok);
    assert!(has_code(&bad_def.report.diagnostics, DiagnosticCode::ExportDefinedInCpp));

    // Negative 3: C-variadic Rust export is refused even when both sides agree.
    let rust_var = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "functions": [
        {
          "rust_name": "variadic_export",
          "cpp_symbol": "variadic_export",
          "direction": "export",
          "abi": "C",
          "is_variadic": true,
          "return_ty": { "kind": "int", "bits": 32, "signed": true },
          "params": [
            { "name": "n", "ty": { "kind": "int", "bits": 32, "signed": true } }
          ]
        }
      ]
    }"#;
    let bad_var = check_ffi(&bundle, &parse_rust_descriptor_json(rust_var).unwrap());
    assert!(!bad_var.report.ok);
    assert!(has_code(&bad_var.report.diagnostics, DiagnosticCode::VariadicMismatch));

    // Negative 4: invalid `direction` value fails closed at schema parse time.
    let rust_bad_dir = rust_ok.replace(r#""direction": "export""#, r#""direction": "both""#);
    assert!(parse_rust_descriptor_json(&rust_bad_dir).is_err());
}

#[test]
fn rejects_unprototyped_c_declarations_and_missing_has_prototype_on_c_exports() {
    let cpp = r#"{
      "schema_version": 1,
      "tu_main_file": "noproto.h",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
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
          "symbol": "kr_decl",
          "unmangled_name": "kr_decl",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": false,
          "return_ty": { "kind": "int", "bits": 32, "signed": true, "is_char_like": false },
          "params": [],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "direct_int", "bits": 32 },
            "param_passing": []
          },
          "body_stmt": null
        },
        {
          "symbol": "legacy_no_flag",
          "unmangled_name": "legacy_no_flag",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "return_ty": { "kind": "void" },
          "params": [],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "ignore" },
            "param_passing": []
          },
          "body_stmt": null
        },
        {
          "symbol": "strict_void",
          "unmangled_name": "strict_void",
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
          },
          "body_stmt": null
        }
      ]
    }"#;
    let bundle = parse_cpp_bundle(cpp).unwrap();

    // Negative 1: `has_prototype: false` fails closed with
    // `UnprototypedDeclaration`.
    let rust_kr = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "functions": [
        {
          "rust_name": "kr_decl",
          "cpp_symbol": "kr_decl",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "int", "bits": 32, "signed": true },
          "params": []
        }
      ]
    }"#;
    let res_kr = check_ffi(&bundle, &parse_rust_descriptor_json(rust_kr).unwrap());
    assert!(!res_kr.report.ok);
    assert!(has_code(&res_kr.report.diagnostics, DiagnosticCode::UnprototypedDeclaration));

    // Negative 2: C export omitting `has_prototype` fails closed with
    // `MissingAbiField`.
    let rust_missing = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "functions": [
        {
          "rust_name": "legacy_no_flag",
          "cpp_symbol": "legacy_no_flag",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "void" },
          "params": []
        }
      ]
    }"#;
    let res_missing = check_ffi(&bundle, &parse_rust_descriptor_json(rust_missing).unwrap());
    assert!(!res_missing.report.ok);
    assert!(has_code(&res_missing.report.diagnostics, DiagnosticCode::MissingAbiField));

    // Positive: `has_prototype: true` with `(void)` passes.
    let rust_ok = rust_missing.replace("legacy_no_flag", "strict_void");
    let res_ok = check_ffi(&bundle, &parse_rust_descriptor_json(&rust_ok).unwrap());
    assert!(res_ok.report.ok, "unexpected: {:?}", res_ok.report.diagnostics);
}

#[test]
fn typed_enum_parity_catches_drift_and_emits_export_validity_warnings_with_caveat() {
    let cpp = r#"{
      "schema_version": 1,
      "tu_main_file": "enums.h",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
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
      "enums": [
        {
          "id": "enum.Color",
          "name": "Color",
          "bits": 32,
          "signed": false,
          "is_fixed": false,
          "is_scoped": false,
          "enumerators": [
            { "name": "COLOR_RED", "value_str": "0" },
            { "name": "COLOR_GREEN", "value_str": "1" }
          ]
        },
        {
          "id": "enum.Status",
          "name": "Status",
          "bits": 32,
          "signed": true,
          "is_fixed": false,
          "is_scoped": false,
          "enumerators": [
            { "name": "STATUS_ERR", "value_str": "-1" },
            { "name": "STATUS_OK", "value_str": "0" }
          ]
        }
      ],
      "functions": [
        {
          "symbol": "map_color",
          "unmangled_name": "map_color",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": {
            "kind": "int",
            "bits": 32,
            "signed": true,
            "is_char_like": false,
            "enum_id": "enum.Status",
            "enum_name": "Status"
          },
          "params": [
            {
              "name": "c",
              "ty": {
                "kind": "int",
                "bits": 32,
                "signed": false,
                "is_char_like": false,
                "enum_id": "enum.Color",
                "enum_name": "Color"
              }
            },
            {
              "name": "flag",
              "ty": { "kind": "bool" }
            }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "direct_int", "bits": 32 },
            "param_passing": [
              { "kind": "direct_int", "bits": 32 },
              { "kind": "extend_int", "bits": 1, "sign_ext": false }
            ]
          },
          "body_stmt": null
        }
      ]
    }"#;
    let bundle = parse_cpp_bundle(cpp).unwrap();

    // Positive 1: `c_enum` parameter + closed `enum` return passes with only
    // the `bool` parameter validity warning (and explicit non-omission caveat).
    let rust_c_enum = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "enums": [
        {
          "rust_name": "Color",
          "cpp_name": "enum.Color",
          "repr_bits": 32,
          "repr_signed": false,
          "is_transparent_wrapper": true,
          "discriminants": ["0", "1"]
        },
        {
          "rust_name": "Status",
          "cpp_name": "enum.Status",
          "repr_bits": 32,
          "repr_signed": true,
          "discriminants": ["-1", "0"]
        }
      ],
      "functions": [
        {
          "rust_name": "map_color",
          "cpp_symbol": "map_color",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "enum", "name": "Status", "bits": 32, "signed": true },
          "params": [
            { "name": "c", "ty": { "kind": "c_enum", "name": "Color", "bits": 32, "signed": false } },
            { "name": "flag", "ty": { "kind": "bool" } }
          ]
        }
      ]
    }"#;
    let ok = check_ffi(&bundle, &parse_rust_descriptor_json(rust_c_enum).unwrap());
    assert!(ok.report.ok, "unexpected: {:?}", ok.report.diagnostics);
    assert_eq!(ok.report.warnings.len(), 1);
    assert_eq!(ok.report.warnings[0].code, WarningCode::ExportValidityObligation);
    assert!(ok.report.warnings[0].baseline_validity_caveat.contains("NOT validity-free"));
    assert!(ok.report.warnings[0].baseline_validity_caveat.contains("initialized"));

    // Positive 2: closed Rust `enum` in Export param position passes with
    // warnings for BOTH the closed enum param and the bool param.
    let rust_closed_enum = rust_c_enum
        .replace(r#""is_transparent_wrapper": true,"#, "")
        .replace(r#""kind": "c_enum""#, r#""kind": "enum""#);
    let ok_warn = check_ffi(&bundle, &parse_rust_descriptor_json(&rust_closed_enum).unwrap());
    assert!(ok_warn.report.ok, "unexpected: {:?}", ok_warn.report.diagnostics);
    assert_eq!(ok_warn.report.warnings.len(), 2);
    assert!(ok_warn.report.warnings.iter().all(|w| {
        w.code == WarningCode::ExportValidityObligation
            && w.baseline_validity_caveat.contains("MaybeUninit<T>")
    }));

    // Negative 1 (enum-vs-integer drift): Rust plain `u32` vs C `enum Color`.
    let rust_int_drift = rust_c_enum.replace(
        r#"{ "kind": "c_enum", "name": "Color", "bits": 32, "signed": false }"#,
        r#"{ "kind": "int", "bits": 32, "signed": false }"#,
    );
    let bad_drift = check_ffi(&bundle, &parse_rust_descriptor_json(&rust_int_drift).unwrap());
    assert!(!bad_drift.report.ok);
    assert!(has_code(&bad_drift.report.diagnostics, DiagnosticCode::EnumTypeMismatch));

    // Negative 2 (cross-enum CFI drift): Rust `OtherEnum` vs C `enum Color`.
    let rust_wrong_enum = rust_c_enum.replace(
        r#"{ "kind": "c_enum", "name": "Color", "bits": 32, "signed": false }"#,
        r#"{ "kind": "c_enum", "name": "OtherEnum", "bits": 32, "signed": false }"#,
    );
    let bad_cross = check_ffi(&bundle, &parse_rust_descriptor_json(&rust_wrong_enum).unwrap());
    assert!(!bad_cross.report.ok);
    assert!(has_code(&bad_cross.report.diagnostics, DiagnosticCode::EnumTypeMismatch));

    // Negative 3: discriminant set drift against C `enumerators`.
    let rust_bad_disc = rust_c_enum.replace(r#"["0", "1"]"#, r#"["0", "1", "2"]"#);
    let bad_disc = check_ffi(&bundle, &parse_rust_descriptor_json(&rust_bad_disc).unwrap());
    assert!(!bad_disc.report.ok);
    assert!(has_code(&bad_disc.report.diagnostics, DiagnosticCode::EnumDiscriminantMismatch));

    // Negative 4: explicit `enum_id` missing from `RawCppBundle.enums` must
    // fail closed with `MissingAbiField` rather than falling back to a
    // different same-named enum.
    let cpp_stale_id =
        cpp.replace(r#""enum_id": "enum.Color","#, r#""enum_id": "enum.other::Color","#);
    let bad_stale_id = check_ffi(
        &parse_cpp_bundle(&cpp_stale_id).unwrap(),
        &parse_rust_descriptor_json(rust_c_enum).unwrap(),
    );
    assert!(!bad_stale_id.report.ok);
    assert!(has_code(&bad_stale_id.report.diagnostics, DiagnosticCode::MissingAbiField));

    // Negative 4b: closed Rust `enum` crossing the boundary without explicit
    // `rust_ffi.enums[].discriminants` (or with `rust_ffi.enums` omitted)
    // must fail closed with `MissingAbiField` so a C caller passing an extra
    // declared enumerator cannot silently trigger Rust UB, whereas `c_enum`
    // does NOT require `discriminants`.
    let rust_closed_no_disc =
        rust_closed_enum.replace(r#""discriminants": ["0", "1"]"#, r#""discriminants": null"#);
    let bad_closed_no_disc =
        check_ffi(&bundle, &parse_rust_descriptor_json(&rust_closed_no_disc).unwrap());
    assert!(!bad_closed_no_disc.report.ok);
    assert!(has_code(&bad_closed_no_disc.report.diagnostics, DiagnosticCode::MissingAbiField));

    let mut desc_no_enums = parse_rust_descriptor_json(&rust_closed_enum).unwrap();
    desc_no_enums.enums.clear();
    let bad_closed_no_enums = check_ffi(&bundle, &desc_no_enums);
    assert!(!bad_closed_no_enums.report.ok);
    assert!(has_code(&bad_closed_no_enums.report.diagnostics, DiagnosticCode::MissingAbiField));

    // Transparent `c_enum` on both param and return passes without
    // `discriminants` because every underlying integer bit pattern is valid.
    let rust_c_enum_no_disc = rust_c_enum
        .replace(
            r#""return_ty": { "kind": "enum", "name": "Status", "bits": 32, "signed": true },"#,
            r#""return_ty": { "kind": "c_enum", "name": "Status", "bits": 32, "signed": true },"#,
        )
        .replace(
            r#""rust_name": "Status","#,
            r#""rust_name": "Status", "is_transparent_wrapper": true,"#,
        )
        .replace(r#""discriminants": ["0", "1"]"#, r#""discriminants": null"#)
        .replace(r#""discriminants": ["-1", "0"]"#, r#""discriminants": null"#);
    let ok_c_enum_no_disc =
        check_ffi(&bundle, &parse_rust_descriptor_json(&rust_c_enum_no_disc).unwrap());
    assert!(ok_c_enum_no_disc.report.ok, "unexpected: {:?}", ok_c_enum_no_disc.report.diagnostics);

    // Negative 4c: mixing binding kinds (`c_enum` against a closed-enum entry,
    // or closed `enum` against an `is_transparent_wrapper: true` entry) fails
    // closed with `EnumTypeMismatch`.
    let rust_c_enum_with_closed_entry =
        rust_c_enum.replace(r#""is_transparent_wrapper": true,"#, "");
    let bad_kind_mix_1 =
        check_ffi(&bundle, &parse_rust_descriptor_json(&rust_c_enum_with_closed_entry).unwrap());
    assert!(!bad_kind_mix_1.report.ok);
    assert!(has_code(&bad_kind_mix_1.report.diagnostics, DiagnosticCode::EnumTypeMismatch));

    let rust_closed_with_transparent_entry =
        rust_c_enum.replace(r#""kind": "c_enum""#, r#""kind": "enum""#);
    let bad_kind_mix_2 = check_ffi(
        &bundle,
        &parse_rust_descriptor_json(&rust_closed_with_transparent_entry).unwrap(),
    );
    assert!(!bad_kind_mix_2.report.ok);
    assert!(has_code(&bad_kind_mix_2.report.diagnostics, DiagnosticCode::EnumTypeMismatch));

    // Positive 3 + Negative 4d: renamed `c_enum` wrapper (`RustColor` ->
    // `enum.Color` with `is_transparent_wrapper: true`) composes cleanly with
    // `--rust-type-sizes` (`Struct` layout), and rejects mismatched `Enum`
    // kind in `print-type-sizes`.
    let rust_renamed_c_enum = rust_c_enum_no_disc
        .replace(r#""rust_name": "Color""#, r#""rust_name": "RustColor""#)
        .replace(r#""name": "Color""#, r#""name": "RustColor""#);
    let renamed_desc = parse_rust_descriptor_json(&rust_renamed_c_enum).unwrap();
    let ok_renamed = check_ffi(&bundle, &renamed_desc);
    assert!(ok_renamed.report.ok, "unexpected: {:?}", ok_renamed.report.diagnostics);
    let pts_ok = crate::parse_print_type_sizes(
        "print-type-size type: `RustColor`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.0`: 4 bytes\n\
         print-type-size type: `Status`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.0`: 4 bytes\n",
    )
    .unwrap();
    let pts_diags_ok = crate::cross_check_print_type_sizes(&renamed_desc, &pts_ok);
    assert!(pts_diags_ok.is_empty(), "unexpected print-type-sizes diags: {pts_diags_ok:?}");
    let pts_wrong_kind = crate::parse_print_type_sizes(
        "print-type-size type: `RustColor`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     discriminant: 4 bytes\n\
         print-type-size     variant `Red`: 0 bytes\n\
         print-type-size type: `Status`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.0`: 4 bytes\n",
    )
    .unwrap();
    let pts_diags_bad = crate::cross_check_print_type_sizes(&renamed_desc, &pts_wrong_kind);
    assert!(has_code(&pts_diags_bad, DiagnosticCode::PrintTypeSizesMismatch));

    // Negative 5: closed Rust `enum` in a struct field (`TypeRole::Field`)
    // remains fail-closed with `EnumValidityUnverified`, whereas `c_enum`
    // passes cleanly.
    let cpp_rec_enum = r#"{
      "schema_version": 1,
      "tu_main_file": "rec_enum.h",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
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
      "records": [
        {
          "id": "struct.ColorWrap",
          "name": "ColorWrap",
          "is_union": false,
          "size_bytes": 4,
          "align_bytes": 4,
          "fields": [
            {
              "name": "c",
              "offset_bits": 0,
              "bit_width": null,
              "is_const": false,
              "ty": {
                "kind": "int",
                "bits": 32,
                "signed": false,
                "is_char_like": false,
                "enum_id": "enum.Color",
                "enum_name": "Color"
              }
            }
          ]
        }
      ],
      "enums": [
        {
          "id": "enum.Color",
          "name": "Color",
          "bits": 32,
          "signed": false,
          "is_fixed": false,
          "is_scoped": false,
          "enumerators": [
            { "name": "COLOR_RED", "value_str": "0" },
            { "name": "COLOR_GREEN", "value_str": "1" }
          ]
        }
      ],
      "functions": []
    }"#;
    let rust_rec_closed = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "records": [
        {
          "rust_name": "ColorWrap",
          "cpp_record": "struct.ColorWrap",
          "repr": "C",
          "size_bytes": 4,
          "align_bytes": 4,
          "fields": [
            {
              "name": "c",
              "offset_bytes": 0,
              "size_bytes": 4,
              "ty": { "kind": "enum", "name": "Color", "bits": 32, "signed": false }
            }
          ]
        }
      ]
    }"#;
    let rec_bundle = parse_cpp_bundle(cpp_rec_enum).unwrap();
    let bad_rec_enum =
        check_ffi(&rec_bundle, &parse_rust_descriptor_json(rust_rec_closed).unwrap());
    assert!(!bad_rec_enum.report.ok);
    assert!(has_code(&bad_rec_enum.report.diagnostics, DiagnosticCode::EnumValidityUnverified));

    // Negative 5b: `c_enum` WITHOUT a `rust_ffi.enums` entry fails closed in
    // `check_ffi` (`MissingAbiField`) AND is caught as `PrintTypeSizesMismatch`
    // in `--rust-type-sizes` when `rustc` reports a closed Rust `Enum`.
    let rust_rec_c_enum_unlisted =
        rust_rec_closed.replace(r#""kind": "enum""#, r#""kind": "c_enum""#);
    let unlisted_desc = parse_rust_descriptor_json(&rust_rec_c_enum_unlisted).unwrap();
    let bad_unlisted_c_enum = check_ffi(&rec_bundle, &unlisted_desc);
    assert!(!bad_unlisted_c_enum.report.ok);
    assert!(has_code(&bad_unlisted_c_enum.report.diagnostics, DiagnosticCode::MissingAbiField));
    let pts_closed_as_c_enum = crate::parse_print_type_sizes(
        "print-type-size type: `ColorWrap`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.c`: 4 bytes\n\
         print-type-size type: `Color`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     discriminant: 4 bytes\n\
         print-type-size     variant `Red`: 0 bytes\n",
    )
    .unwrap();
    let pts_unlisted_diags =
        crate::cross_check_print_type_sizes(&unlisted_desc, &pts_closed_as_c_enum);
    assert!(has_code(&pts_unlisted_diags, DiagnosticCode::PrintTypeSizesMismatch));

    // Listing `Color` with `is_transparent_wrapper: true` passes cleanly.
    let rust_rec_c_enum = rust_rec_c_enum_unlisted.replace(
        r#""records": ["#,
        r#""enums": [
        {
          "rust_name": "Color",
          "cpp_name": "enum.Color",
          "repr_bits": 32,
          "repr_signed": false,
          "is_transparent_wrapper": true
        }
      ],
      "records": ["#,
    );
    let ok_rec_enum =
        check_ffi(&rec_bundle, &parse_rust_descriptor_json(&rust_rec_c_enum).unwrap());
    assert!(ok_rec_enum.report.ok, "unexpected: {:?}", ok_rec_enum.report.diagnostics);

    // Negative 6: ambiguous C++ short enum name across namespaces (`a::Mode`
    // and `b::Mode`) fails closed when `rust_ffi.enums` omits an explicit
    // disambiguating mapping.
    let cpp_ambig_ns = r#"{
      "schema_version": 1,
      "tu_main_file": "ambig_ns.hpp",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
        "c_long_bits": 64,
        "exceptions_enabled": false,
        "fast_math": false,
        "is_cplusplus": true,
        "lang_standard": "c++20",
        "little_endian": true,
        "pointer_width_bits": 64,
        "signed_overflow": "iso_ub",
        "strict_aliasing": true
      },
      "records": [],
      "enums": [
        { "id": "enum.a::Mode", "name": "Mode", "qualified_name": "a::Mode", "bits": 32, "signed": false, "is_fixed": true, "is_scoped": true, "enumerators": [] },
        { "id": "enum.b::Mode", "name": "Mode", "qualified_name": "b::Mode", "bits": 32, "signed": false, "is_fixed": true, "is_scoped": true, "enumerators": [] }
      ],
      "functions": [
        {
          "symbol": "use_mode",
          "unmangled_name": "use_mode",
          "qualified_name": "use_mode",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "void" },
          "params": [
            {
              "name": "m",
              "ty": {
                "kind": "int",
                "bits": 32,
                "signed": false,
                "is_char_like": false,
                "enum_id": "enum.b::Mode",
                "enum_name": "Mode"
              }
            }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "ignore" },
            "param_passing": [ { "kind": "direct_int", "bits": 32 } ]
          },
          "body_stmt": null
        }
      ]
    }"#;
    let rust_ambig = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "functions": [
        {
          "rust_name": "use_mode",
          "cpp_symbol": "use_mode",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "void" },
          "params": [
            { "name": "m", "ty": { "kind": "c_enum", "name": "Mode", "bits": 32, "signed": false } }
          ]
        }
      ]
    }"#;
    let ambig_bundle = parse_cpp_bundle(cpp_ambig_ns).unwrap();
    let bad_ambig = check_ffi(&ambig_bundle, &parse_rust_descriptor_json(rust_ambig).unwrap());
    assert!(!bad_ambig.report.ok);
    assert!(has_code(&bad_ambig.report.diagnostics, DiagnosticCode::EnumTypeMismatch));

    // Disambiguating via `rust_ffi.enums` to `b::Mode` passes; mapping to
    // `a::Mode` still fails closed against `b::Mode`.
    let rust_disambig_b = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "enums": [
        {
          "rust_name": "Mode",
          "cpp_name": "b::Mode",
          "repr_bits": 32,
          "repr_signed": false,
          "is_transparent_wrapper": true
        }
      ],
      "functions": [
        {
          "rust_name": "use_mode",
          "cpp_symbol": "use_mode",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "void" },
          "params": [
            { "name": "m", "ty": { "kind": "c_enum", "name": "Mode", "bits": 32, "signed": false } }
          ]
        }
      ]
    }"#;
    let ok_b = check_ffi(&ambig_bundle, &parse_rust_descriptor_json(rust_disambig_b).unwrap());
    assert!(ok_b.report.ok, "unexpected: {:?}", ok_b.report.diagnostics);
    let rust_disambig_a = rust_disambig_b.replace("b::Mode", "a::Mode");
    let bad_a = check_ffi(&ambig_bundle, &parse_rust_descriptor_json(&rust_disambig_a).unwrap());
    assert!(!bad_a.report.ok);
    assert!(has_code(&bad_a.report.diagnostics, DiagnosticCode::EnumTypeMismatch));

    // Negative 7: duplicate `rust_name` entries in `rust_ffi.enums` mapping
    // one Rust type to multiple C++ enums (`a::Mode` and `b::Mode`) must fail
    // closed with `EnumTypeMismatch`.
    let rust_dup_enum = rust_disambig_b.replace(
        r#""is_transparent_wrapper": true
        }"#,
        r#""is_transparent_wrapper": true
        },
        {
          "rust_name": "Mode",
          "cpp_name": "a::Mode",
          "repr_bits": 32,
          "repr_signed": false,
          "is_transparent_wrapper": true
        }"#,
    );
    let bad_dup = check_ffi(&ambig_bundle, &parse_rust_descriptor_json(&rust_dup_enum).unwrap());
    assert!(!bad_dup.report.ok);
    assert!(has_code(&bad_dup.report.diagnostics, DiagnosticCode::EnumTypeMismatch));
}

#[test]
fn const_consistency_and_c_long_bits_fail_closed() {
    let cpp = r#"{
      "schema_version": 1,
      "tu_main_file": "const_check.h",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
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
          "symbol": "mutate_buf",
          "unmangled_name": "mutate_buf",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "int", "bits": 64, "signed": true, "is_char_like": false },
          "params": [
            {
              "name": "readonly_in",
              "ty": {
                "kind": "ptr",
                "is_const": true,
                "is_restrict": false,
                "may_alias": false,
                "pointee": { "kind": "int", "bits": 8, "signed": false, "is_char_like": false }
              }
            },
            {
              "name": "writable_out",
              "ty": {
                "kind": "ptr",
                "is_const": false,
                "is_restrict": false,
                "may_alias": false,
                "pointee": { "kind": "int", "bits": 8, "signed": false, "is_char_like": false }
              }
            }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "direct_int", "bits": 64 },
            "param_passing": [
              { "kind": "direct_ptr" },
              { "kind": "direct_ptr" }
            ]
          },
          "body_stmt": null
        }
      ]
    }"#;
    let bundle = parse_cpp_bundle(cpp).unwrap();

    // Positive: `safety_pre_requires_write: true` on mutable `writable_out`.
    let rust_ok = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "c_long_bits": 64,
      "functions": [
        {
          "rust_name": "mutate_buf",
          "cpp_symbol": "mutate_buf",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "c_long" },
          "params": [
            {
              "name": "readonly_in",
              "ty": { "kind": "ptr", "is_const": true, "pointee": { "kind": "int", "bits": 8, "signed": false } }
            },
            {
              "name": "writable_out",
              "safety_pre_requires_write": true,
              "ty": { "kind": "ptr", "is_const": false, "pointee": { "kind": "int", "bits": 8, "signed": false } }
            }
          ]
        }
      ]
    }"#;
    let ok = check_ffi(&bundle, &parse_rust_descriptor_json(rust_ok).unwrap());
    assert!(ok.report.ok, "unexpected: {:?}", ok.report.diagnostics);

    // Negative 1: `safety_pre_requires_write: true` on
    // `const uint8_t *readonly_in` fails closed even though pointer constness
    // matches `*const u8`.
    let rust_const_violation = rust_ok.replace(
        r#""name": "readonly_in","#,
        r#""name": "readonly_in", "safety_pre_requires_write": true,"#,
    );
    let bad_const = check_ffi(&bundle, &parse_rust_descriptor_json(&rust_const_violation).unwrap());
    assert!(!bad_const.report.ok);
    assert!(has_code(&bad_const.report.diagnostics, DiagnosticCode::ConstConsistencyViolation));

    // Negative 2: `lang_policy.c_long_bits` mismatch against target triple.
    let cpp_bad_long = cpp.replace(r#""c_long_bits": 64"#, r#""c_long_bits": 32"#);
    let bad_long = check_ffi(
        &parse_cpp_bundle(&cpp_bad_long).unwrap(),
        &parse_rust_descriptor_json(rust_ok).unwrap(),
    );
    assert!(!bad_long.report.ok);
    assert!(has_code(&bad_long.report.diagnostics, DiagnosticCode::CLongWidthMismatch));

    // Negative 3: when the target triple is not in the inference table and the
    // Rust descriptor omits `c_long_bits`, the Rust side must NOT borrow
    // `lang_policy.c_long_bits` from the C bundle (which would turn the
    // Rust-vs-C `c_long` check into a vacuous self-comparison); fail closed
    // with `MissingAbiField`.
    let cpp_unknown_triple = cpp.replace("x86_64-unknown-linux-gnu", "x86_64-pc-cygwin");
    let rust_unknown_no_long = rust_ok
        .replace("x86_64-unknown-linux-gnu", "x86_64-pc-cygwin")
        .replace(r#""c_long_bits": 64,"#, "");
    let bad_unattested_long = check_ffi(
        &parse_cpp_bundle(&cpp_unknown_triple).unwrap(),
        &parse_rust_descriptor_json(&rust_unknown_no_long).unwrap(),
    );
    assert!(!bad_unattested_long.report.ok);
    assert!(has_code(&bad_unattested_long.report.diagnostics, DiagnosticCode::MissingAbiField));
}

fn find_c_compilers() -> Vec<String> {
    let mut found = Vec::new();
    let mut seen_canon = std::collections::BTreeSet::new();
    for candidate in ["clang", "clang-19", "gcc", "cc"] {
        if Command::new(candidate).arg("--version").output().is_ok_and(|o| o.status.success()) {
            let key = Command::new("which")
                .arg(candidate)
                .output()
                .ok()
                .and_then(|o| String::from_utf8(o.stdout).ok())
                .and_then(|p| std::fs::canonicalize(p.trim()).ok())
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_else(|| candidate.to_owned());
            if seen_canon.insert(key) {
                found.push(candidate.to_owned());
            }
        }
    }
    found
}

fn c_incompat_fn_ptr_flag(cc: &str) -> &'static str {
    let ok = Command::new(cc)
        .args([
            "-Werror=incompatible-function-pointer-types",
            "-fsyntax-only",
            "-x",
            "c",
            "/dev/null",
        ])
        .output()
        .is_ok_and(|o| o.status.success());
    if ok {
        "-Werror=incompatible-function-pointer-types"
    } else {
        "-Werror=incompatible-pointer-types"
    }
}

fn find_cxx_compilers() -> Vec<String> {
    let mut found = Vec::new();
    let mut seen_canon = std::collections::BTreeSet::new();
    for candidate in ["clang++", "clang++-19", "g++", "c++"] {
        if Command::new(candidate).arg("--version").output().is_ok_and(|o| o.status.success()) {
            let key = Command::new("which")
                .arg(candidate)
                .output()
                .ok()
                .and_then(|o| String::from_utf8(o.stdout).ok())
                .and_then(|p| std::fs::canonicalize(p.trim()).ok())
                .map(|p| p.to_string_lossy().into_owned())
                .unwrap_or_else(|| candidate.to_owned());
            if seen_canon.insert(key) {
                found.push(candidate.to_owned());
            }
        }
    }
    found
}

#[test]
fn emit_c_asserts_compiles_with_real_c_and_cxx_compilers_and_catches_flag_drift() {
    let cpp = r#"{
      "schema_version": 1,
      "tu_main_file": "av1_like.h",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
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
      "records": [
        {
          "id": "struct.ObuHeader",
          "name": "ObuHeader",
          "is_union": false,
          "size_bytes": 8,
          "align_bytes": 4,
          "fields": [
            { "name": "kind", "offset_bits": 0, "bit_width": null, "is_const": false, "ty": { "kind": "int", "bits": 8, "signed": false, "is_char_like": false } },
            { "name": "size", "offset_bits": 32, "bit_width": null, "is_const": false, "ty": { "kind": "int", "bits": 32, "signed": false, "is_char_like": false } }
          ]
        },
        {
          "id": "struct.AnonCfg",
          "name": "AnonCfg",
          "is_anonymous_typedef": true,
          "is_union": false,
          "size_bytes": 4,
          "align_bytes": 4,
          "fields": [
            { "name": "flags", "offset_bits": 0, "bit_width": null, "is_const": false, "ty": { "kind": "int", "bits": 32, "signed": false, "is_char_like": false } }
          ]
        }
      ],
      "enums": [
        {
          "id": "enum.SmallColor",
          "name": "SmallColor",
          "bits": 32,
          "signed": false,
          "is_fixed": false,
          "is_scoped": false,
          "enumerators": [
            { "name": "SMALL_RED", "value_str": "0" },
            { "name": "SMALL_BLUE", "value_str": "1" }
          ]
        }
      ],
      "functions": [
        {
          "symbol": "parse_obu",
          "unmangled_name": "parse_obu",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "int", "bits": 32, "signed": true, "is_char_like": false },
          "params": [
            {
              "name": "data",
              "ty": {
                "kind": "ptr",
                "is_const": true,
                "is_restrict": false,
                "may_alias": false,
                "pointee": { "kind": "int", "bits": 8, "signed": false, "is_char_like": false }
              }
            },
            {
              "name": "len",
              "ty": { "kind": "int", "bits": 64, "signed": false, "is_char_like": false }
            },
            {
              "name": "color",
              "ty": {
                "kind": "int",
                "bits": 32,
                "signed": false,
                "is_char_like": false,
                "enum_id": "enum.SmallColor",
                "enum_name": "SmallColor"
              }
            },
            {
              "name": "cfg",
              "ty": {
                "kind": "ptr",
                "is_const": true,
                "is_restrict": false,
                "may_alias": false,
                "pointee": { "kind": "record", "id": "struct.AnonCfg" }
              }
            },
            {
              "name": "out",
              "ty": {
                "kind": "ptr",
                "is_const": false,
                "is_restrict": false,
                "may_alias": false,
                "pointee": { "kind": "record", "id": "struct.ObuHeader" }
              }
            }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "direct_int", "bits": 32 },
            "param_passing": [
              { "kind": "direct_ptr" },
              { "kind": "direct_int", "bits": 64 },
              { "kind": "direct_int", "bits": 32 },
              { "kind": "direct_ptr" },
              { "kind": "direct_ptr" }
            ]
          },
          "body_stmt": null
        },
        {
          "symbol": "reset_state",
          "unmangled_name": "reset_state",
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
          },
          "body_stmt": null
        }
      ]
    }"#;

    let rust = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "c_long_bits": 64,
      "records": [
        {
          "rust_name": "ObuHeader",
          "cpp_record": "struct.ObuHeader",
          "repr": "C",
          "size_bytes": 8,
          "align_bytes": 4,
          "fields": [
            { "name": "kind", "offset_bytes": 0, "size_bytes": 1, "ty": { "kind": "int", "bits": 8, "signed": false } },
            { "name": "size", "offset_bytes": 4, "size_bytes": 4, "ty": { "kind": "int", "bits": 32, "signed": false } }
          ],
          "unread_padding_ranges": [ { "start_byte": 1, "end_byte": 4 } ]
        },
        {
          "rust_name": "AnonCfg",
          "cpp_record": "struct.AnonCfg",
          "repr": "C",
          "size_bytes": 4,
          "align_bytes": 4,
          "fields": [
            { "name": "flags", "offset_bytes": 0, "size_bytes": 4, "ty": { "kind": "int", "bits": 32, "signed": false } }
          ]
        }
      ],
      "enums": [
        {
          "rust_name": "SmallColor",
          "cpp_name": "enum.SmallColor",
          "repr_bits": 32,
          "repr_signed": false,
          "is_transparent_wrapper": true
        }
      ],
      "functions": [
        {
          "rust_name": "parse_obu",
          "cpp_symbol": "parse_obu",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "int", "bits": 32, "signed": true },
          "params": [
            { "name": "data", "ty": { "kind": "ptr", "is_const": true, "pointee": { "kind": "int", "bits": 8, "signed": false } } },
            { "name": "len", "ty": { "kind": "int", "bits": 64, "signed": false } },
            { "name": "color", "ty": { "kind": "c_enum", "name": "SmallColor", "bits": 32, "signed": false } },
            { "name": "cfg", "ty": { "kind": "ptr", "is_const": true, "pointee": { "kind": "record", "name": "AnonCfg" } } },
            { "name": "out", "safety_pre_requires_write": true, "ty": { "kind": "ptr", "is_const": false, "pointee": { "kind": "record", "name": "ObuHeader" } } }
          ]
        },
        {
          "rust_name": "reset_state",
          "cpp_symbol": "reset_state",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "void" },
          "params": []
        }
      ]
    }"#;

    let outcome =
        check_ffi(&parse_cpp_bundle(cpp).unwrap(), &parse_rust_descriptor_json(rust).unwrap());
    assert!(outcome.report.ok, "unexpected: {:?}", outcome.report.diagnostics);

    let asserts_hdr = emit_c_asserts(&outcome).expect("emit_c_asserts");
    assert!(asserts_hdr.contains("CHAR_MIN < 0"));
    assert!(asserts_hdr.contains("sizeof(long) * CHAR_BIT == 64"));
    assert!(asserts_hdr.contains("sizeof(struct ObuHeader) == 8"));
    assert!(asserts_hdr.contains("ANNEAL_ALIGNOF(struct ObuHeader) == 4"));
    assert!(asserts_hdr.contains("offsetof(struct ObuHeader, size) == 4"));
    assert!(asserts_hdr.contains("sizeof(AnonCfg) == 4"));
    assert!(asserts_hdr.contains("sizeof(enum SmallColor) == 4"));
    assert!(asserts_hdr.contains(
        "static int32_t (*const ANNEAL_MAYBE_UNUSED anneal_proto_parse_obu)(\
         const uint8_t *, uint64_t, enum SmallColor, const AnonCfg *, struct ObuHeader *) = &parse_obu;"
    ));
    assert!(asserts_hdr.contains(
        "static void (*const ANNEAL_MAYBE_UNUSED anneal_proto_reset_state)(void) = &reset_state;"
    ));

    // Negative: refuse to emit for a failing outcome.
    let mut bad_outcome = outcome.clone();
    bad_outcome.report.ok = false;
    assert!(emit_c_asserts(&bad_outcome).is_err());

    // Trigraph-injection safety: crafted `??/` inside a record id must be
    // escaped (`\?\?/`) so `-std=c11 -trigraphs` cannot break out of string
    // literals, and `??` in `target_triple` is rejected outright.
    let mut trigraph_outcome = outcome.clone();
    trigraph_outcome.matched_records[0].cpp.id = r#"struct.Obu??/""#.to_owned();
    let trigraph_hdr = emit_c_asserts(&trigraph_outcome).expect("escape trigraph in label");
    assert!(!trigraph_hdr.contains("??/"), "raw trigraph leaked: {trigraph_hdr}");
    assert!(trigraph_hdr.contains(r#"\?\?/\""#));
    let mut bad_triple_outcome = outcome.clone();
    bad_triple_outcome.target_policy.target_triple = "x86_64-??/-linux-gnu".to_owned();
    assert!(emit_c_asserts(&bad_triple_outcome).is_err());

    // Real C compiler checks (run on x86_64-linux against every installed C
    // compiler, covering both GCC and Clang).
    if !(cfg!(target_arch = "x86_64") && cfg!(target_os = "linux")) {
        return;
    }
    let c_compilers = find_c_compilers();
    if c_compilers.is_empty() {
        return;
    }

    let base_header = r#"
#include <stdint.h>

struct ObuHeader {
  uint8_t kind;
  uint32_t size;
};

typedef struct {
  uint32_t flags;
} AnonCfg;

enum SmallColor {
  SMALL_RED = 0,
  SMALL_BLUE = 1,
};

#ifdef __cplusplus
extern "C" {
#endif
int32_t parse_obu(const uint8_t *data, uint64_t len, enum SmallColor color,
                  const AnonCfg *cfg, struct ObuHeader *out);
void reset_state(void);
#ifdef __cplusplus
}
#endif
"#;

    let tmp_dir = std::env::temp_dir().join(format!(
        "anneal_ffi_check_c_asserts_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let _cleanup = TempDirGuard(tmp_dir.clone());

    let asserts_path = tmp_dir.join("anneal_asserts.h");
    std::fs::write(&asserts_path, &asserts_hdr).unwrap();

    let good_c = tmp_dir.join("good.c");
    // Include the emitted header twice in one TU to verify include-guard
    // idempotence (no duplicate `static anneal_proto_*` redefinitions).
    std::fs::write(
        &good_c,
        format!("{base_header}\n#include \"anneal_asserts.h\"\n#include \"anneal_asserts.h\"\n"),
    )
    .unwrap();
    let kr_c = tmp_dir.join("kr.c");
    std::fs::write(
        &kr_c,
        format!(
            "{}\n#include \"anneal_asserts.h\"\n",
            base_header.replace("void reset_state(void);", "void reset_state();")
        ),
    )
    .unwrap();
    let bad_const_c = tmp_dir.join("bad_const.c");
    std::fs::write(
        &bad_const_c,
        format!(
            "{}\n#include \"anneal_asserts.h\"\n",
            base_header.replace("const uint8_t *data", "uint8_t *data")
        ),
    )
    .unwrap();
    let missing_fn_c = tmp_dir.join("missing_fn.c");
    std::fs::write(
        &missing_fn_c,
        format!(
            "{}\n#include \"anneal_asserts.h\"\n",
            base_header.replace("void reset_state(void);", "")
        ),
    )
    .unwrap();

    for cc in &c_compilers {
        let incompat_flag = c_incompat_fn_ptr_flag(cc);
        let run_cc = |src: &std::path::Path, extra_flags: &[&str]| {
            let mut cmd = Command::new(cc);
            cmd.args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Wpedantic",
                "-Werror",
                "-Werror=strict-prototypes",
                incompat_flag,
                "-fsyntax-only",
            ]);
            cmd.args(extra_flags);
            cmd.arg(src);
            cmd.output().expect("invoke C compiler")
        };

        // Positive C11 compilation with strict warnings as errors.
        let ok_out = run_cc(&good_c, &[]);
        assert!(
            ok_out.status.success(),
            "expected C11 assert header to compile cleanly with {cc}, stderr:\n{}",
            String::from_utf8_lossy(&ok_out.stderr)
        );

        // Negative control 1: `-funsigned-char` breaks `CHAR_MIN < 0`.
        let unsign_out = run_cc(&good_c, &["-funsigned-char"]);
        assert!(
            !unsign_out.status.success(),
            "expected -funsigned-char to fail static_assert under {cc}"
        );

        // Negative control 2: `-fshort-enums` breaks `sizeof(enum SmallColor)`.
        let short_enum_out = run_cc(&good_c, &["-fshort-enums"]);
        assert!(
            !short_enum_out.status.success(),
            "expected -fshort-enums to fail static_assert under {cc}"
        );

        // Negative control 3: `-fpack-struct=1` breaks `_Alignof`/`sizeof`.
        let packed_out = run_cc(&good_c, &["-fpack-struct=1"]);
        assert!(
            !packed_out.status.success(),
            "expected -fpack-struct=1 to fail static_assert under {cc}"
        );

        // Negative control 4: unprototyped `void reset_state();` fails
        // `-Werror=strict-prototypes`.
        let kr_out = run_cc(&kr_c, &[]);
        assert!(
            !kr_out.status.success(),
            "expected unprototyped declaration to fail strict-prototypes under {cc}"
        );

        // Negative control 5: constness mismatch in C header fails pointer
        // compatibility check both with strict `-Werror` flags and with plain
        // `-std=c11 -fsyntax-only` (zero `-Werror` flags, enforced by the
        // emitted prototype redeclaration and diagnostic-error pragmas).
        let const_out = run_cc(&bad_const_c, &[]);
        assert!(
            !const_out.status.success(),
            "expected const mismatch to fail pointer compatibility under {cc}"
        );
        let const_no_werror = Command::new(cc)
            .args(["-std=c11", "-fsyntax-only"])
            .arg(&bad_const_c)
            .output()
            .expect("invoke C compiler");
        assert!(
            !const_no_werror.status.success(),
            "expected const mismatch to be a hard error without -Werror under {cc}"
        );

        // Negative control 6: omitting/deleting an exported function
        // declaration from the C header must fail immediately (must NOT be
        // silently synthesized by a leading prototype redeclaration).
        let missing_out = run_cc(&missing_fn_c, &[]);
        assert!(
            !missing_out.status.success(),
            "expected missing export declaration to fail compilation under {cc}"
        );
        let missing_no_werror = Command::new(cc)
            .args(["-std=c11", "-fsyntax-only"])
            .arg(&missing_fn_c)
            .output()
            .expect("invoke C compiler");
        assert!(
            !missing_no_werror.status.success(),
            "expected missing export declaration to fail without -Werror under {cc}"
        );
    }

    // Positive C++17 double-include compilation of the exact same header.
    for cxx in find_cxx_compilers() {
        let good_cc = tmp_dir.join("good.cc");
        std::fs::write(
            &good_cc,
            format!(
                "{base_header}\n#include \"anneal_asserts.h\"\n#include \"anneal_asserts.h\"\n"
            ),
        )
        .unwrap();
        let cxx_out = Command::new(&cxx)
            .args(["-std=c++17", "-Wall", "-Wextra", "-Wpedantic", "-Werror", "-fsyntax-only"])
            .arg(&good_cc)
            .output()
            .expect("invoke C++ compiler");
        assert!(
            cxx_out.status.success(),
            "expected C++17 assert header to compile cleanly with {cxx}, stderr:\n{}",
            String::from_utf8_lossy(&cxx_out.stderr)
        );
    }
}

#[test]
fn c_spelling_long_long_and_cxx_namespaced_types_and_nested_bool_warnings() {
    // 1) C `long long` <-> Rust `i64` (on LP64 Linux `int64_t` is `long`, so
    // `c_spelling: "long long"` must be used for prototype witness parity),
    // plus a by-value `#[repr(C)]` struct containing a `bool` field that must
    // trigger an `ExportValidityObligation` warning.
    let cpp_c = r#"{
      "schema_version": 1,
      "tu_main_file": "ll_and_struct.h",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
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
      "records": [
        {
          "id": "struct.FlagBox",
          "name": "FlagBox",
          "is_union": false,
          "size_bytes": 1,
          "align_bytes": 1,
          "fields": [
            { "name": "enabled", "offset_bits": 0, "bit_width": null, "is_const": false, "ty": { "kind": "bool" } }
          ]
        }
      ],
      "enums": [],
      "functions": [
        {
          "symbol": "take_ll_and_box",
          "unmangled_name": "take_ll_and_box",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "int", "bits": 64, "signed": true, "is_char_like": false, "c_spelling": "long long" },
          "params": [
            { "name": "v", "ty": { "kind": "int", "bits": 64, "signed": true, "is_char_like": false, "c_spelling": "long long" } },
            { "name": "b", "ty": { "kind": "record", "id": "struct.FlagBox" } }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "direct_int", "bits": 64 },
            "param_passing": [
              { "kind": "direct_int", "bits": 64 },
              { "kind": "direct_int", "bits": 8 }
            ]
          },
          "body_stmt": null
        }
      ]
    }"#;
    let rust_c = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "c_long_bits": 64,
      "records": [
        {
          "rust_name": "FlagBox",
          "cpp_record": "struct.FlagBox",
          "repr": "C",
          "size_bytes": 1,
          "align_bytes": 1,
          "fields": [
            { "name": "enabled", "offset_bytes": 0, "size_bytes": 1, "ty": { "kind": "bool" } }
          ]
        }
      ],
      "functions": [
        {
          "rust_name": "take_ll_and_box",
          "cpp_symbol": "take_ll_and_box",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "int", "bits": 64, "signed": true },
          "params": [
            { "name": "v", "ty": { "kind": "int", "bits": 64, "signed": true } },
            { "name": "b", "ty": { "kind": "record", "name": "FlagBox" } }
          ]
        }
      ]
    }"#;
    let out_c =
        check_ffi(&parse_cpp_bundle(cpp_c).unwrap(), &parse_rust_descriptor_json(rust_c).unwrap());
    assert!(out_c.report.ok, "unexpected: {:?}", out_c.report.diagnostics);
    assert_eq!(out_c.report.warnings.len(), 1);
    assert_eq!(out_c.report.warnings[0].code, WarningCode::ExportValidityObligation);
    assert!(out_c.report.warnings[0].subject.contains("enabled"));

    let hdr_c = emit_c_asserts(&out_c).unwrap();
    assert!(hdr_c.contains(
        "static long long (*const ANNEAL_MAYBE_UNUSED anneal_proto_take_ll_and_box)(\
         long long, struct FlagBox) = &take_ll_and_box;"
    ));

    // 2) C++ namespaced record and scoped enum emit qualified names.
    let cpp_ns = r#"{
      "schema_version": 1,
      "tu_main_file": "ns.hpp",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
        "c_long_bits": 64,
        "exceptions_enabled": false,
        "fast_math": false,
        "is_cplusplus": true,
        "lang_standard": "c++20",
        "little_endian": true,
        "pointer_width_bits": 64,
        "signed_overflow": "iso_ub",
        "strict_aliasing": true
      },
      "records": [
        {
          "id": "struct.api::Vec2",
          "name": "Vec2",
          "qualified_name": "api::Vec2",
          "is_union": false,
          "size_bytes": 8,
          "align_bytes": 4,
          "is_cxx_record": true,
          "is_polymorphic": false,
          "is_trivially_copyable": true,
          "has_non_trivial_dtor": false,
          "dtor_symbol": null,
          "has_mutable": false,
          "bases": [],
          "fields": [
            { "name": "x", "offset_bits": 0, "bit_width": null, "is_const": false, "ty": { "kind": "int", "bits": 32, "signed": true, "is_char_like": false } },
            { "name": "y", "offset_bits": 32, "bit_width": null, "is_const": false, "ty": { "kind": "int", "bits": 32, "signed": true, "is_char_like": false } }
          ]
        },
        {
          "id": "struct.api::AnonCfg",
          "name": "AnonCfg",
          "qualified_name": "api::AnonCfg",
          "is_anonymous_typedef": true,
          "is_union": false,
          "size_bytes": 4,
          "align_bytes": 4,
          "is_cxx_record": true,
          "is_polymorphic": false,
          "is_trivially_copyable": true,
          "has_non_trivial_dtor": false,
          "dtor_symbol": null,
          "has_mutable": false,
          "bases": [],
          "fields": [
            { "name": "flags", "offset_bits": 0, "bit_width": null, "is_const": false, "ty": { "kind": "int", "bits": 32, "signed": false, "is_char_like": false } }
          ]
        }
      ],
      "enums": [
        {
          "id": "enum.api::Mode",
          "name": "Mode",
          "qualified_name": "api::Mode",
          "bits": 16,
          "signed": false,
          "is_fixed": true,
          "is_scoped": true,
          "enumerators": [
            { "name": "Fast", "value_str": "0" },
            { "name": "Safe", "value_str": "1" }
          ]
        },
        {
          "id": "enum.api::AnonKind",
          "name": "AnonKind",
          "qualified_name": "api::AnonKind",
          "is_anonymous_typedef": true,
          "bits": 32,
          "signed": false,
          "is_fixed": false,
          "is_scoped": false,
          "enumerators": [
            { "name": "KIND_A", "value_str": "0" },
            { "name": "KIND_B", "value_str": "1" }
          ]
        }
      ],
      "functions": [
        {
          "symbol": "apply_mode",
          "unmangled_name": "apply_mode",
          "qualified_name": "api::apply_mode",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "void" },
          "params": [
            {
              "name": "v",
              "ty": {
                "kind": "ptr",
                "is_const": false,
                "is_restrict": false,
                "may_alias": false,
                "pointee": { "kind": "record", "id": "struct.api::Vec2" }
              }
            },
            {
              "name": "cfg",
              "ty": {
                "kind": "ptr",
                "is_const": true,
                "is_restrict": false,
                "may_alias": false,
                "pointee": { "kind": "record", "id": "struct.api::AnonCfg" }
              }
            },
            {
              "name": "m",
              "ty": {
                "kind": "int",
                "bits": 16,
                "signed": false,
                "is_char_like": false,
                "enum_id": "enum.api::Mode",
                "enum_name": "Mode"
              }
            },
            {
              "name": "k",
              "ty": {
                "kind": "int",
                "bits": 32,
                "signed": false,
                "is_char_like": false,
                "enum_id": "enum.api::AnonKind",
                "enum_name": "AnonKind"
              }
            }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "ignore" },
            "param_passing": [
              { "kind": "direct_ptr" },
              { "kind": "direct_ptr" },
              { "kind": "extend_int", "bits": 16, "sign_ext": false },
              { "kind": "direct_int", "bits": 32 }
            ]
          },
          "body_stmt": null
        }
      ]
    }"#;
    let rust_ns = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "c_long_bits": 64,
      "records": [
        {
          "rust_name": "Vec2",
          "cpp_record": "struct.api::Vec2",
          "repr": "C",
          "size_bytes": 8,
          "align_bytes": 4,
          "fields": [
            { "name": "x", "offset_bytes": 0, "size_bytes": 4, "ty": { "kind": "int", "bits": 32, "signed": true } },
            { "name": "y", "offset_bytes": 4, "size_bytes": 4, "ty": { "kind": "int", "bits": 32, "signed": true } }
          ]
        },
        {
          "rust_name": "AnonCfg",
          "cpp_record": "struct.api::AnonCfg",
          "repr": "C",
          "size_bytes": 4,
          "align_bytes": 4,
          "fields": [
            { "name": "flags", "offset_bytes": 0, "size_bytes": 4, "ty": { "kind": "int", "bits": 32, "signed": false } }
          ]
        }
      ],
      "enums": [
        {
          "rust_name": "Mode",
          "cpp_name": "enum.api::Mode",
          "repr_bits": 16,
          "repr_signed": false,
          "is_transparent_wrapper": true
        },
        {
          "rust_name": "AnonKind",
          "cpp_name": "enum.api::AnonKind",
          "repr_bits": 32,
          "repr_signed": false,
          "is_transparent_wrapper": true
        }
      ],
      "functions": [
        {
          "rust_name": "apply_mode",
          "cpp_symbol": "apply_mode",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "void" },
          "params": [
            { "name": "v", "ty": { "kind": "ptr", "is_const": false, "pointee": { "kind": "record", "name": "Vec2" } } },
            { "name": "cfg", "ty": { "kind": "ptr", "is_const": true, "pointee": { "kind": "record", "name": "AnonCfg" } } },
            { "name": "m", "ty": { "kind": "c_enum", "name": "Mode", "bits": 16, "signed": false } },
            { "name": "k", "ty": { "kind": "c_enum", "name": "AnonKind", "bits": 32, "signed": false } }
          ]
        }
      ]
    }"#;
    let out_ns = check_ffi(
        &parse_cpp_bundle(cpp_ns).unwrap(),
        &parse_rust_descriptor_json(rust_ns).unwrap(),
    );
    assert!(out_ns.report.ok, "unexpected: {:?}", out_ns.report.diagnostics);
    let hdr_ns = emit_c_asserts(&out_ns).unwrap();
    assert!(hdr_ns.contains("sizeof(api::Vec2) == 8"));
    assert!(hdr_ns.contains("offsetof(api::Vec2, y) == 4"));
    assert!(hdr_ns.contains("sizeof(api::AnonCfg) == 4"));
    assert!(hdr_ns.contains("sizeof(api::Mode) == 2"));
    assert!(hdr_ns.contains("sizeof(api::AnonKind) == 4"));
    assert!(hdr_ns.contains(
        "static void (*const ANNEAL_MAYBE_UNUSED anneal_proto_apply_mode)(\
         api::Vec2 *, const api::AnonCfg *, api::Mode, api::AnonKind) = &api::apply_mode;"
    ));

    // 3) Non-null C++ reference (`&FlagBox`) export parameter must warn BOTH
    // about the reference itself (including valid pointee value) AND recurse
    // into the pointee struct to disclose nested `bool` field `enabled`.
    let cpp_ref_bool = r#"{
      "schema_version": 1,
      "tu_main_file": "ref_bool.hpp",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
        "c_long_bits": 64,
        "exceptions_enabled": false,
        "fast_math": false,
        "is_cplusplus": true,
        "lang_standard": "c++17",
        "little_endian": true,
        "pointer_width_bits": 64,
        "signed_overflow": "iso_ub",
        "strict_aliasing": true
      },
      "records": [
        {
          "id": "struct.FlagBox",
          "name": "FlagBox",
          "qualified_name": "FlagBox",
          "is_union": false,
          "size_bytes": 1,
          "align_bytes": 1,
          "is_polymorphic": false,
          "has_non_trivial_dtor": false,
          "is_trivially_copyable": true,
          "has_mutable": false,
          "fields": [
            {
              "name": "enabled",
              "offset_bits": 0,
              "bit_width": null,
              "is_const": false,
              "ty": { "kind": "bool" }
            }
          ]
        }
      ],
      "enums": [],
      "functions": [
        {
          "symbol": "check_ref_box",
          "unmangled_name": "check_ref_box",
          "qualified_name": "check_ref_box",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "void" },
          "params": [
            {
              "name": "r",
              "ty": {
                "kind": "ref",
                "is_const": true,
                "is_rvalue": false,
                "may_alias": false,
                "pointee": { "kind": "record", "id": "struct.FlagBox" }
              }
            }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "ignore" },
            "param_passing": [{ "kind": "direct_ptr" }]
          },
          "body_stmt": null
        }
      ]
    }"#;
    let rust_ref_bool = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "c_long_bits": 64,
      "records": [
        {
          "rust_name": "FlagBox",
          "cpp_record": "struct.FlagBox",
          "repr": "C",
          "size_bytes": 1,
          "align_bytes": 1,
          "fields": [
            { "name": "enabled", "offset_bytes": 0, "size_bytes": 1, "ty": { "kind": "bool" } }
          ]
        }
      ],
      "functions": [
        {
          "rust_name": "check_ref_box",
          "cpp_symbol": "check_ref_box",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "void" },
          "params": [
            {
              "name": "r",
              "ty": {
                "kind": "ptr",
                "is_const": true,
                "non_null": true,
                "pointee": { "kind": "record", "name": "FlagBox" }
              }
            }
          ]
        }
      ]
    }"#;
    let out_ref_bool = check_ffi(
        &parse_cpp_bundle(cpp_ref_bool).unwrap(),
        &parse_rust_descriptor_json(rust_ref_bool).unwrap(),
    );
    assert!(out_ref_bool.report.ok, "unexpected: {:?}", out_ref_bool.report.diagnostics);
    assert_eq!(
        out_ref_bool.report.warnings.len(),
        2,
        "expected both reference and referent bool warnings: {:?}",
        out_ref_bool.report.warnings
    );
    assert!(
        out_ref_bool
            .report
            .warnings
            .iter()
            .any(|w| w.message.contains("valid value of its pointee type")),
        "missing pointee validity disclosure: {:?}",
        out_ref_bool.report.warnings
    );
    assert!(
        out_ref_bool
            .report
            .warnings
            .iter()
            .any(|w| w.message.contains("*r.enabled") && w.message.contains("`bool`")),
        "missing nested referent bool warning: {:?}",
        out_ref_bool.report.warnings
    );

    if !(cfg!(target_arch = "x86_64") && cfg!(target_os = "linux")) {
        return;
    }
    let tmp_dir = std::env::temp_dir().join(format!(
        "anneal_ffi_check_ll_ns_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let _cleanup = TempDirGuard(tmp_dir.clone());

    std::fs::write(tmp_dir.join("ll_asserts.h"), &hdr_c).unwrap();
    let ll_src = tmp_dir.join("ll.c");
    std::fs::write(
        &ll_src,
        "#include <stdbool.h>\n\
         struct FlagBox { bool enabled; };\n\
         long long take_ll_and_box(long long v, struct FlagBox b);\n\
         #include \"ll_asserts.h\"\n",
    )
    .unwrap();
    for cc in find_c_compilers() {
        let incompat = c_incompat_fn_ptr_flag(&cc);
        let res = Command::new(&cc)
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Wpedantic",
                "-Werror",
                "-Werror=strict-prototypes",
                incompat,
                "-fsyntax-only",
            ])
            .arg(&ll_src)
            .output()
            .expect("invoke C compiler");
        assert!(
            res.status.success(),
            "long long witness failed under {cc}:\n{}",
            String::from_utf8_lossy(&res.stderr)
        );
    }

    std::fs::write(tmp_dir.join("ns_asserts.h"), &hdr_ns).unwrap();
    let ns_src = tmp_dir.join("ns.cc");
    std::fs::write(
        &ns_src,
        "#include <cstdint>\n\
         namespace api {\n\
           class Vec2 { public: int32_t x; int32_t y; };\n\
           typedef struct { uint32_t flags; } AnonCfg;\n\
           enum class Mode : uint16_t { Fast = 0, Safe = 1 };\n\
           typedef enum { KIND_A = 0, KIND_B = 1 } AnonKind;\n\
           extern \"C\" void apply_mode(Vec2 *v, const AnonCfg *cfg, Mode m, AnonKind k);\n\
         }\n\
         #include \"ns_asserts.h\"\n\
         #include \"ns_asserts.h\"\n",
    )
    .unwrap();
    for cxx in find_cxx_compilers() {
        let res = Command::new(&cxx)
            .args(["-std=c++17", "-Wall", "-Wextra", "-Wpedantic", "-Werror", "-fsyntax-only"])
            .arg(&ns_src)
            .output()
            .expect("invoke C++ compiler");
        assert!(
            res.status.success(),
            "namespaced C++ asserts failed under {cxx}:\n{}",
            String::from_utf8_lossy(&res.stderr)
        );
    }
}

#[test]
fn rejects_bool_backed_cpp_enums_for_c_enum_and_plain_int() {
    // Defense in depth: C++ `enum class Flag : bool` must fail closed with
    // `BoolU8Conflation` whether attested via `underlying_is_bool: true` on
    // `RawCppBundle.enums[]` or via `c_spelling: "bool"` / `"_Bool"` on the
    // signature `int` node (legacy/hand-crafted bundles).
    let cpp_bool_enum = r#"{
      "schema_version": 1,
      "tu_main_file": "bool_enum.hpp",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
        "c_long_bits": 64,
        "exceptions_enabled": false,
        "fast_math": false,
        "is_cplusplus": true,
        "lang_standard": "c++20",
        "little_endian": true,
        "pointer_width_bits": 64,
        "signed_overflow": "iso_ub",
        "strict_aliasing": true
      },
      "records": [],
      "enums": [
        {
          "id": "enum.Flag",
          "name": "Flag",
          "qualified_name": "Flag",
          "bits": 8,
          "signed": false,
          "underlying_is_bool": true,
          "is_fixed": true,
          "is_scoped": true,
          "enumerators": [
            { "name": "Off", "value_str": "0" },
            { "name": "On", "value_str": "1" }
          ]
        }
      ],
      "functions": [
        {
          "symbol": "set_flag",
          "unmangled_name": "set_flag",
          "qualified_name": "set_flag",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "void" },
          "params": [
            {
              "name": "f",
              "ty": {
                "kind": "int",
                "bits": 8,
                "signed": false,
                "is_char_like": false,
                "c_spelling": "bool",
                "enum_id": "enum.Flag",
                "enum_name": "Flag"
              }
            }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "ignore" },
            "param_passing": [{ "kind": "extend_int", "bits": 8, "sign_ext": false }]
          },
          "body_stmt": null
        }
      ]
    }"#;
    let rust_c_enum = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "c_long_bits": 64,
      "enums": [
        {
          "rust_name": "Flag",
          "cpp_name": "enum.Flag",
          "repr_bits": 8,
          "repr_signed": false,
          "is_transparent_wrapper": true
        }
      ],
      "functions": [
        {
          "rust_name": "set_flag",
          "cpp_symbol": "set_flag",
          "direction": "export",
          "abi": "C",
          "return_ty": { "kind": "void" },
          "params": [
            { "name": "f", "ty": { "kind": "c_enum", "name": "Flag", "bits": 8, "signed": false } }
          ]
        }
      ]
    }"#;

    let res1 = check_ffi(
        &parse_cpp_bundle(cpp_bool_enum).unwrap(),
        &parse_rust_descriptor_json(rust_c_enum).unwrap(),
    );
    assert!(!res1.report.ok);
    assert!(has_code(&res1.report.diagnostics, DiagnosticCode::BoolU8Conflation));

    // Legacy bundle without `underlying_is_bool`, only `c_spelling: "bool"`.
    let cpp_spelling_only = cpp_bool_enum.replace(r#""underlying_is_bool": true,"#, "");
    let res2 = check_ffi(
        &parse_cpp_bundle(&cpp_spelling_only).unwrap(),
        &parse_rust_descriptor_json(rust_c_enum).unwrap(),
    );
    assert!(!res2.report.ok);
    assert!(has_code(&res2.report.diagnostics, DiagnosticCode::BoolU8Conflation));

    // Legacy bundle with `underlying_is_bool: true` and no `c_spelling`.
    let cpp_flag_only = cpp_bool_enum.replace(r#""c_spelling": "bool","#, "");
    let res3 = check_ffi(
        &parse_cpp_bundle(&cpp_flag_only).unwrap(),
        &parse_rust_descriptor_json(rust_c_enum).unwrap(),
    );
    assert!(!res3.report.ok);
    assert!(has_code(&res3.report.diagnostics, DiagnosticCode::BoolU8Conflation));

    // Plain Rust `u8` against `c_spelling: "_Bool"` also fails closed.
    let cpp_c_bool_spelling =
        cpp_spelling_only.replace(r#""c_spelling": "bool""#, r#""c_spelling": "_Bool""#);
    let rust_plain_u8 = rust_c_enum.replace(
        r#"{ "kind": "c_enum", "name": "Flag", "bits": 8, "signed": false }"#,
        r#"{ "kind": "int", "bits": 8, "signed": false }"#,
    );
    let res4 = check_ffi(
        &parse_cpp_bundle(&cpp_c_bool_spelling).unwrap(),
        &parse_rust_descriptor_json(&rust_plain_u8).unwrap(),
    );
    assert!(!res4.report.ok);
    assert!(has_code(&res4.report.diagnostics, DiagnosticCode::BoolU8Conflation));
}

#[test]
fn emit_c_asserts_preserves_nested_restrict_pointers_in_c11_and_cxx17() {
    let cpp = r#"{
      "schema_version": 1,
      "tu_main_file": "restrict_api.h",
      "target_triple": "x86_64-unknown-linux-gnu",
      "lang_policy": {
        "char_is_signed": true,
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
          "symbol": "write_buf2",
          "unmangled_name": "write_buf2",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": {
            "kind": "ptr",
            "is_const": false,
            "is_restrict": false,
            "may_alias": false,
            "pointee": {
              "kind": "ptr",
              "is_const": false,
              "is_restrict": true,
              "may_alias": false,
              "pointee": {
                "kind": "int",
                "bits": 8,
                "signed": false,
                "is_char_like": false,
                "c_spelling": "unsigned char"
              }
            }
          },
          "params": [
            {
              "name": "out",
              "ty": {
                "kind": "ptr",
                "is_const": false,
                "is_restrict": false,
                "may_alias": false,
                "pointee": {
                  "kind": "ptr",
                  "is_const": false,
                  "is_restrict": true,
                  "may_alias": false,
                  "pointee": {
                    "kind": "int",
                    "bits": 8,
                    "signed": false,
                    "is_char_like": false,
                    "c_spelling": "unsigned char"
                  }
                }
              }
            },
            {
              "name": "arr",
              "ty": {
                "kind": "ptr",
                "is_const": false,
                "is_restrict": false,
                "may_alias": false,
                "pointee": {
                  "kind": "array",
                  "len": 4,
                  "elem": {
                    "kind": "ptr",
                    "is_const": true,
                    "is_restrict": true,
                    "may_alias": false,
                    "pointee": {
                      "kind": "int",
                      "bits": 8,
                      "signed": false,
                      "is_char_like": false,
                      "c_spelling": "unsigned char"
                    }
                  }
                }
              }
            }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "direct_ptr" },
            "param_passing": [{ "kind": "direct_ptr" }, { "kind": "direct_ptr" }]
          },
          "body_stmt": null
        }
      ]
    }"#;
    let rust = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "c_long_bits": 64,
      "functions": [
        {
          "rust_name": "write_buf2",
          "cpp_symbol": "write_buf2",
          "direction": "export",
          "abi": "C",
          "return_ty": {
            "kind": "ptr",
            "is_const": false,
            "pointee": {
              "kind": "ptr",
              "is_const": false,
              "pointee": { "kind": "int", "bits": 8, "signed": false }
            }
          },
          "params": [
            {
              "name": "out",
              "ty": {
                "kind": "ptr",
                "is_const": false,
                "pointee": {
                  "kind": "ptr",
                  "is_const": false,
                  "pointee": { "kind": "int", "bits": 8, "signed": false }
                }
              }
            },
            {
              "name": "arr",
              "ty": {
                "kind": "ptr",
                "is_const": false,
                "pointee": {
                  "kind": "array",
                  "len": 4,
                  "elem": {
                    "kind": "ptr",
                    "is_const": true,
                    "pointee": { "kind": "int", "bits": 8, "signed": false }
                  }
                }
              }
            }
          ]
        }
      ]
    }"#;
    let outcome =
        check_ffi(&parse_cpp_bundle(cpp).unwrap(), &parse_rust_descriptor_json(rust).unwrap());
    assert!(outcome.report.ok, "unexpected: {:?}", outcome.report.diagnostics);
    let hdr = emit_c_asserts(&outcome).expect("emit nested restrict header");
    assert!(hdr.contains("unsigned char *ANNEAL_RESTRICT *"), "missing nested restrict: {hdr}");
    assert!(
        hdr.contains("const unsigned char *ANNEAL_RESTRICT (*)[4]"),
        "missing array-of-restrict-ptr: {hdr}"
    );

    if !(cfg!(target_arch = "x86_64") && cfg!(target_os = "linux")) {
        return;
    }
    let tmp_dir = std::env::temp_dir().join(format!(
        "anneal_ffi_check_restrict_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    std::fs::create_dir_all(&tmp_dir).unwrap();
    let _cleanup = TempDirGuard(tmp_dir.clone());
    std::fs::write(tmp_dir.join("restrict_asserts.h"), &hdr).unwrap();

    let good_c = tmp_dir.join("good_restrict.c");
    std::fs::write(
        &good_c,
        "#include <stdint.h>\n\
         uint8_t * restrict *write_buf2(uint8_t * restrict *out, const uint8_t * restrict (*arr)[4]);\n\
         #include \"restrict_asserts.h\"\n",
    )
    .unwrap();
    let bad_c = tmp_dir.join("bad_restrict.c");
    std::fs::write(
        &bad_c,
        "#include <stdint.h>\n\
         uint8_t **write_buf2(uint8_t **out, const uint8_t *(*arr)[4]);\n\
         #include \"restrict_asserts.h\"\n",
    )
    .unwrap();

    for cc in find_c_compilers() {
        let ok = Command::new(&cc)
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Wpedantic",
                "-Wredundant-decls",
                "-Werror",
                "-fsyntax-only",
            ])
            .arg(&good_c)
            .output()
            .expect("compile good_restrict.c");
        assert!(
            ok.status.success(),
            "nested restrict witness failed under {cc}:\n{}",
            String::from_utf8_lossy(&ok.stderr)
        );
        let bad = Command::new(&cc)
            .args(["-std=c11", "-fsyntax-only"])
            .arg(&bad_c)
            .output()
            .expect("compile bad_restrict.c");
        assert!(
            !bad.status.success(),
            "expected missing nested restrict qualifier to fail under {cc}"
        );
    }

    let good_cc = tmp_dir.join("good_restrict.cc");
    std::fs::write(
        &good_cc,
        "#include <cstdint>\n\
         extern \"C\" uint8_t * __restrict__ *write_buf2(uint8_t * __restrict__ *out, const uint8_t * __restrict__ (*arr)[4]);\n\
         #include \"restrict_asserts.h\"\n",
    )
    .unwrap();
    for cxx in find_cxx_compilers() {
        let ok = Command::new(&cxx)
            .args(["-std=c++17", "-Wall", "-Wextra", "-Wpedantic", "-Werror", "-fsyntax-only"])
            .arg(&good_cc)
            .output()
            .expect("compile good_restrict.cc");
        assert!(
            ok.status.success(),
            "nested __restrict__ witness failed under {cxx}:\n{}",
            String::from_utf8_lossy(&ok.stderr)
        );
    }
}

struct TempDirGuard(std::path::PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
