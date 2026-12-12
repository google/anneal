// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_ffi_check`: clearing matched enums/exports when
//! `print-type-sizes` cross-checks fail, transparent enum discriminant checks,
//! `emit_c_asserts` opaque void and qualified enum/union naming, enum width /
//! closed return / `is_this` / variadic checks, and target triple inference.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use anneal_ffi_check::{
    check::{check_ffi, inferred_target_c_long_bits, inferred_target_pointer_width_bits},
    cpp_bundle::{CppParam, CppType},
    cross_check_print_type_sizes, emit_c_asserts, parse_cpp_bundle, parse_print_type_sizes,
    parse_rust_descriptor_json,
    report::DiagnosticCode,
    rust_desc::{RustParam, RustType},
    verify_ffi_inputs, CheckOutcome,
};

fn base_pair(is_cxx: bool, triple: &str, cpp_extra: &str, rust_extra: &str) -> (String, String) {
    let std = if is_cxx { "c++20" } else { "c11" };
    let cpp = format!(
        r#"{{"schema_version":1,"tu_main_file":"u.h","target_triple":"{triple}",
"lang_policy":{{"char_is_signed":true,"c_long_bits":64,"exceptions_enabled":false,
"fast_math":false,"is_cplusplus":{is_cxx},"lang_standard":"{std}","little_endian":true,
"pointer_width_bits":64,"signed_overflow":"iso_ub","strict_aliasing":true}},{cpp_extra}}}"#
    );
    let rust = format!(
        r#"{{"schema_version":1,"target_triple":"{triple}","pointer_width_bits":64,
"c_char_is_signed":true,"c_long_bits":64,{rust_extra}}}"#
    );
    (cpp, rust)
}

fn check_pair(is_cxx: bool, triple: &str, cpp_extra: &str, rust_extra: &str) -> CheckOutcome {
    let (c, r) = base_pair(is_cxx, triple, cpp_extra, rust_extra);
    check_ffi(&parse_cpp_bundle(&c).unwrap(), &parse_rust_descriptor_json(&r).unwrap())
}

#[test]
fn verify_ffi_inputs_clears_matched_enums_and_exports_on_cross_diag() {
    let cpp_extra = r#""records":[{"id":"struct.S","name":"S","is_union":false,"size_bytes":4,
"align_bytes":4,"fields":[{"name":"v","offset_bits":0,"bit_width":null,"is_const":false,
"ty":{"kind":"int","bits":32,"signed":false,"is_char_like":false}}]}],
"enums":[{"id":"enum.Mode","name":"Mode","is_fixed":false,"is_scoped":false,"bits":32,
"signed":false,"enumerators":[{"name":"M0","value_str":"0"}]}],
"functions":[{"symbol":"use_mode","unmangled_name":"use_mode","is_extern_c":true,
"is_definition":false,"is_variadic":false,"has_prototype":true,"return_ty":{"kind":"void"},
"params":[{"name":"m","ty":{"kind":"int","bits":32,"signed":false,"is_char_like":false,
"enum_id":"enum.Mode","enum_name":"Mode"}}],
"abi_witness":{"cc":"c","return_passing":{"kind":"ignore"},
"param_passing":[{"kind":"direct_int","bits":32}]}}]"#;
    let rust_extra = r#""records":[{"rust_name":"S","cpp_record":"struct.S","repr":"C",
"size_bytes":4,"align_bytes":4,"fields":[{"name":"v","offset_bytes":0,"size_bytes":4,
"ty":{"kind":"int","bits":32,"signed":false}}]}],
"enums":[{"rust_name":"Mode","cpp_name":"enum.Mode","repr_bits":32,"repr_signed":false,
"is_transparent_wrapper":true}],
"functions":[{"rust_name":"use_mode","cpp_symbol":"use_mode","direction":"export",
"abi":"C","return_ty":{"kind":"void"},"params":[{"name":"m","ty":{"kind":"c_enum",
"name":"Mode","bits":32,"signed":false,"c_name":"enum.Mode"}}],
"abi_witness":{"return_passing":{"kind":"ignore"},
"param_passing":[{"kind":"direct_int","bits":32}]}}]"#;
    let (cpp_j, rust_j) = base_pair(false, "x86_64-unknown-linux-gnu", cpp_extra, rust_extra);
    // Sanity check: standalone check succeeds with matched enum and export.
    let ok = check_ffi(
        &parse_cpp_bundle(&cpp_j).unwrap(),
        &parse_rust_descriptor_json(&rust_j).unwrap(),
    );
    assert!(ok.report.ok && ok.matched_enums.len() == 1 && ok.matched_exports.len() == 1);

    let ts = "print-type-size type: `S`: 8 bytes, alignment: 4 bytes\n\
        print-type-size     field `.v`: 4 bytes, offset: 0 bytes\n\
        print-type-size     end padding: 4 bytes\n\
        print-type-size type: `Mode`: 4 bytes, alignment: 4 bytes\n\
        print-type-size     field `.0`: 4 bytes, offset: 0 bytes\n";
    let out = verify_ffi_inputs(&cpp_j, Some(&rust_j), Some(ts), &BTreeMap::new()).unwrap();
    assert!(!out.report.ok);
    assert!(out.matched_records.is_empty());
    assert!(out.matched_enums.is_empty());
    assert!(out.matched_exports.is_empty());
}

#[test]
fn print_type_sizes_transparent_enum_discriminant_rejected() {
    let (_, rj_wrap) = base_pair(
        false,
        "x86_64-unknown-linux-gnu",
        "",
        r#""records":[],"enums":[{"rust_name":"Wrap","cpp_name":"enum.Wrap",
"repr_bits":32,"repr_signed":false,"is_transparent_wrapper":true}],"functions":[]"#,
    );
    let ts_wrap = parse_print_type_sizes(
        "print-type-size type: `Wrap`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     discriminant: 4 bytes\n\
         print-type-size     variant `A`: 4 bytes\n",
    )
    .unwrap();
    let d1 = cross_check_print_type_sizes(&parse_rust_descriptor_json(&rj_wrap).unwrap(), &ts_wrap);
    assert!(
        d1.iter().any(|d| {
            d.code == DiagnosticCode::PrintTypeSizesMismatch
                && d.message.contains("discriminant=Some(4)")
        }),
        "{d1:?}"
    );
}

#[test]
fn emit_c_asserts_opaque_void_qualified_enum_and_stripped_union_edges() {
    let cpp_extra = r#""records":[{"id":"union.ns::Pair","name":"Pair","is_union":true,
"size_bytes":4,"align_bytes":4,"fields":[{"name":"v","offset_bits":0,"bit_width":null,
"is_const":false,"ty":{"kind":"int","bits":32,"signed":false,"is_char_like":false}}]}],
"enums":[{"id":"enum.Mode","name":"Mode","qualified_name":"ns::Mode","is_fixed":true,
"is_scoped":true,"bits":32,"signed":false,"enumerators":[{"name":"A","value_str":"0"}]}],
"functions":[{"symbol":"fn_edge","unmangled_name":"fn_edge","qualified_name":"ns::fn_edge",
"is_extern_c":true,"is_definition":false,"is_variadic":false,"has_prototype":true,
"return_ty":{"kind":"void"},"params":[],
"abi_witness":{"cc":"c","return_passing":{"kind":"ignore"},"param_passing":[]}}]"#;
    let rust_extra = r#""records":[{"rust_name":"Pair","cpp_record":"union.ns::Pair",
"repr":"C","is_union":true,"size_bytes":4,"align_bytes":4,"fields":[{"name":"v",
"offset_bytes":0,"size_bytes":4,"ty":{"kind":"int","bits":32,"signed":false}}]}],
"enums":[{"rust_name":"Mode","cpp_name":"enum.Mode","repr_bits":32,"repr_signed":false,
"is_transparent_wrapper":true}],
"functions":[{"rust_name":"fn_edge","cpp_symbol":"fn_edge","direction":"export",
"abi":"C","return_ty":{"kind":"void"},"params":[],
"abi_witness":{"return_passing":{"kind":"ignore"},"param_passing":[]}}]"#;
    let mut out = check_pair(true, "x86_64-unknown-linux-gnu", cpp_extra, rust_extra);
    assert!(out.report.ok, "got {:?}", out.report.diagnostics);
    out.matched_exports[0].rust.params.push(RustParam {
        name: "p".into(),
        ty: RustType::Ptr {
            pointee: Box::new(RustType::Opaque { name: "Opaque".into() }),
            is_const: true,
            non_null: false,
        },
        safety_pre_requires_write: false,
    });
    out.matched_exports[0].cpp.params.push(CppParam {
        name: "p".into(),
        ty: CppType::Ptr {
            pointee: Box::new(CppType::Void),
            is_const: true,
            is_restrict: false,
            may_alias: false,
        },
        is_this: false,
        dtor_symbol: None,
    });
    out.matched_exports[0].rust.params.push(RustParam {
        name: "m".into(),
        ty: RustType::CEnum { name: "Mode".into(), bits: 32, signed: false },
        safety_pre_requires_write: false,
    });
    out.matched_exports[0].cpp.params.push(CppParam {
        name: "m".into(),
        ty: CppType::Int {
            bits: 32,
            signed: false,
            is_char_like: false,
            enum_id: Some("enum.Mode".into()),
            enum_name: Some("Mode".into()),
            c_spelling: None,
        },
        is_this: false,
        dtor_symbol: None,
    });
    let hdr = emit_c_asserts(&out).expect("emit_c_asserts");
    assert!(hdr.contains("const void *") && !hdr.contains("Opaque"), "{hdr}");
    assert!(hdr.contains(", ns::Mode)"), "{hdr}");
    assert!(hdr.contains("sizeof(ns::Pair)"), "{hdr}");
}

#[test]
fn enum_width_closed_return_and_is_this_free_fn_diagnostics() {
    let cpp_extra = r#""records":[{"id":"struct.S","name":"S","is_union":false,"size_bytes":4,
"align_bytes":4,"fields":[{"name":"v","offset_bits":0,"bit_width":null,"is_const":false,
"ty":{"kind":"int","bits":32,"signed":false,"is_char_like":false}}]}],
"enums":[{"id":"enum.E","name":"E","is_fixed":false,"is_scoped":false,"bits":32,
"signed":false,"enumerators":[{"name":"A","value_str":"0"}]}],
"functions":[
{"symbol":"bad_w","unmangled_name":"bad_w","is_extern_c":true,"is_definition":false,
"is_variadic":false,"has_prototype":true,"return_ty":{"kind":"void"},
"params":[{"name":"e","ty":{"kind":"int","bits":16,"signed":false,"is_char_like":false,
"enum_id":"enum.E","enum_name":"E"}}],
"abi_witness":{"cc":"c","return_passing":{"kind":"ignore"},
"param_passing":[{"kind":"direct_int","bits":16}]}},
{"symbol":"ret_e","unmangled_name":"ret_e","is_extern_c":true,"is_definition":false,
"is_variadic":false,"has_prototype":true,
"return_ty":{"kind":"int","bits":32,"signed":false,"is_char_like":false,
"enum_id":"enum.E","enum_name":"E"},"params":[],
"abi_witness":{"cc":"c","return_passing":{"kind":"direct_int","bits":32},"param_passing":[]}},
{"symbol":"bad_this","unmangled_name":"bad_this","is_extern_c":true,"is_definition":false,
"is_variadic":false,"has_prototype":true,"method_kind":"free","return_ty":{"kind":"void"},
"params":[{"name":"self","is_this":true,"ty":{"kind":"ptr","is_const":false,
"is_restrict":false,"may_alias":false,"pointee":{"kind":"record","id":"struct.S"}}}],
"abi_witness":{"cc":"c","return_passing":{"kind":"ignore"},
"param_passing":[{"kind":"direct_ptr"}]}},
{"symbol":"var_exp","unmangled_name":"var_exp","is_extern_c":true,"is_definition":false,
"is_variadic":true,"has_prototype":true,"return_ty":{"kind":"void"},"params":[],
"abi_witness":{"cc":"c","return_passing":{"kind":"ignore"},"param_passing":[]}}
]"#;
    let rust_extra = r#""records":[{"rust_name":"S","cpp_record":"struct.S","repr":"C",
"size_bytes":4,"align_bytes":4,"fields":[{"name":"v","offset_bytes":0,"size_bytes":4,
"ty":{"kind":"int","bits":32,"signed":false}}]}],
"enums":[],
"functions":[
{"rust_name":"bad_w","cpp_symbol":"bad_w","direction":"export","abi":"C",
"return_ty":{"kind":"void"},"params":[{"name":"e","ty":{"kind":"c_enum","name":"E",
"bits":16,"signed":false,"c_name":"enum.E"}}],
"abi_witness":{"return_passing":{"kind":"ignore"},
"param_passing":[{"kind":"direct_int","bits":16}]}},
{"rust_name":"ret_e","cpp_symbol":"ret_e","direction":"export","abi":"C",
"return_ty":{"kind":"enum","name":"E","bits":32,"signed":false,"c_name":"enum.E"},
"params":[],"abi_witness":{"return_passing":{"kind":"direct_int","bits":32},"param_passing":[]}},
{"rust_name":"bad_this","cpp_symbol":"bad_this","direction":"export","abi":"C",
"return_ty":{"kind":"void"},"params":[{"name":"s","ty":{"kind":"ptr","is_const":false,
"non_null":false,"pointee":{"kind":"record","name":"S"}}}],
"abi_witness":{"return_passing":{"kind":"ignore"},"param_passing":[{"kind":"direct_ptr"}]}},
{"rust_name":"var_exp","cpp_symbol":"var_exp","direction":"export","abi":"C",
"is_variadic":false,"return_ty":{"kind":"void"},"params":[],
"abi_witness":{"return_passing":{"kind":"ignore"},"param_passing":[]}}
]"#;
    let out = check_pair(true, "x86_64-unknown-linux-gnu", cpp_extra, rust_extra);
    let codes: Vec<_> =
        out.report.diagnostics.iter().map(|d| (d.code, d.subject.as_str())).collect();
    let e_sub = "fn:bad_w<->bad_w.param[0:e]";
    assert!(codes.contains(&(DiagnosticCode::EnumWidthMismatch, e_sub)), "{codes:?}");
    assert!(
        codes.contains(&(DiagnosticCode::MissingAbiField, "fn:ret_e<->ret_e.return")),
        "{codes:?}"
    );
    assert!(
        codes.contains(&(DiagnosticCode::CxxMethodAsExternC, "fn:bad_this<->bad_this")),
        "{codes:?}"
    );
    assert!(
        out.report.diagnostics.iter().any(|d| {
            d.code == DiagnosticCode::VariadicMismatch
                && d.message.contains("C-variadic Rust export")
        }),
        "{:?}",
        out.report.diagnostics
    );
}

#[test]
fn target_triple_inference_and_cygwin_sysv_exclusion_edges() {
    assert_eq!(inferred_target_pointer_width_bits("riscv32gc-unknown-linux-gnu"), Some(32));
    assert_eq!(inferred_target_pointer_width_bits("s390x-unknown-linux-gnu"), Some(64));
    assert_eq!(inferred_target_c_long_bits("x86_64-unknown-linux-cygwin"), None);
    assert_eq!(inferred_target_c_long_bits("wasm32-unknown-unknown"), Some(32));
    assert_eq!(inferred_target_c_long_bits("s390x-unknown-linux-gnu"), Some(64));
    assert_eq!(inferred_target_c_long_bits("aarch64-unknown-elf"), Some(64));

    let cpp_extra = r#""records":[{"id":"struct.P","name":"P","is_union":false,"size_bytes":8,
"align_bytes":8,"fields":[{"name":"v","offset_bits":0,"bit_width":null,"is_const":false,
"ty":{"kind":"int","bits":64,"signed":false,"is_char_like":false}}]}],
"enums":[],
"functions":[{"symbol":"pass_p","unmangled_name":"pass_p","is_extern_c":true,
"is_definition":false,"is_variadic":false,"has_prototype":true,"return_ty":{"kind":"void"},
"params":[{"name":"p","ty":{"kind":"record","id":"struct.P"}}],
"abi_witness":{"cc":"c","return_passing":{"kind":"ignore"},
"param_passing":[{"kind":"direct_int","bits":64}]}}]"#;
    let rust_extra = r#""records":[{"rust_name":"P","cpp_record":"struct.P","repr":"C",
"size_bytes":8,"align_bytes":8,"fields":[{"name":"v","offset_bytes":0,"size_bytes":8,
"ty":{"kind":"int","bits":64,"signed":false}}]}],
"enums":[],
"functions":[{"rust_name":"pass_p","cpp_symbol":"pass_p","direction":"export","abi":"C",
"return_ty":{"kind":"void"},"params":[{"name":"p","ty":{"kind":"record","name":"P"}}]}]"#;
    // Cygwin must never infer System V x86-64 by-value record passing.
    let out = check_pair(false, "x86_64-unknown-none-cygwin", cpp_extra, rust_extra);
    assert!(
        out.report.diagnostics.iter().any(|d| {
            d.code == DiagnosticCode::MissingAbiField && d.message.contains("System V x86-64")
        }),
        "{:?}",
        out.report.diagnostics
    );
}
