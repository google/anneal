// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end integration tests for `anneal-clang-dump` (`--decl-roots`,
//! `FunctionNoProtoType` / `has_prototype`, `enums[]`, incomplete by-value ABI
//! guards, and `lang_policy.c_long_bits`) paired with `anneal-ffi-check` and a
//! host C11 compiler.
//!
//! These tests execute when `ANNEAL_CLANG_DUMP` points to a compiled
//! `anneal-clang-dump` binary (or when `anneal-clang-dump` is on `PATH`). When
//! no `anneal-clang-dump` binary is available (such as in CI runners that do
//! not build LLVM/Clang 22), each test returns early without failing.

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use serde_json::Value;

static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "anneal_clang_dump_e2e_{tag}_{}_{}",
            std::process::id(),
            id
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn find_clang_dump() -> Option<PathBuf> {
    if let Ok(env_bin) = std::env::var("ANNEAL_CLANG_DUMP") {
        if !env_bin.is_empty() {
            let p = PathBuf::from(&env_bin);
            assert!(p.is_file(), "ANNEAL_CLANG_DUMP={env_bin:?} does not point to a regular file");
            return Some(p);
        }
    }
    let out = Command::new("which").arg("anneal-clang-dump").output().ok()?;
    if out.status.success() {
        let s = String::from_utf8_lossy(&out.stdout).trim().to_owned();
        if !s.is_empty() {
            return Some(PathBuf::from(s));
        }
    }
    None
}

fn run_dump(bin: &Path, src: &Path, dump_args: &[&str], clang_args: &[&str]) -> Output {
    let mut cmd = Command::new(bin);
    cmd.args(dump_args);
    cmd.arg(src);
    cmd.arg("--");
    cmd.args(clang_args);
    cmd.output().expect("invoke anneal-clang-dump")
}

fn parse_json(out: &Output) -> Value {
    assert!(
        out.status.success(),
        "anneal-clang-dump failed (status {:?}):\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("valid JSON bundle")
}

fn by_key<'a>(arr: &'a [Value], key: &str) -> BTreeMap<&'a str, &'a Value> {
    arr.iter().filter_map(|item| item.get(key)?.as_str().map(|k| (k, item))).collect()
}

fn find_c_compiler() -> Option<String> {
    for cc in ["clang", "clang-19", "gcc", "cc"] {
        if Command::new(cc).arg("--version").output().is_ok_and(|o| o.status.success()) {
            return Some(cc.to_owned());
        }
    }
    None
}

#[test]
fn default_mode_rejects_declaration_only_tu() {
    let Some(bin) = find_clang_dump() else {
        return;
    };
    let tmp = TempDirGuard::new("default_rejects");
    let src = tmp.path().join("only_decls.h");
    std::fs::write(&src, "int add_one(int x);\n").unwrap();

    let out = run_dump(&bin, &src, &[], &["-std=c11", "--target=x86_64-unknown-linux-gnu"]);
    assert!(!out.status.success(), "default mode must reject declaration-only TU");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("no function definitions"), "unexpected stderr: {stderr}");
}

#[test]
fn decl_roots_extracts_c_prototypes_and_no_proto() {
    let Some(bin) = find_clang_dump() else {
        return;
    };
    let tmp = TempDirGuard::new("proto_and_noproto");
    let src = tmp.path().join("decls.h");
    std::fs::write(
        &src,
        "\
#include <stdint.h>

struct NamedPoint {
  int32_t x;
  int32_t y;
};

typedef struct {
  uint32_t tag;
} AnonPacket;

int no_proto_fn();
int proto_void_fn(void);
int typed_fn(const struct NamedPoint *p, AnonPacket *out);

int merged_fn();
int merged_fn(int a);
",
    )
    .unwrap();

    let out =
        run_dump(&bin, &src, &["--decl-roots"], &["-std=c11", "--target=x86_64-unknown-linux-gnu"]);
    let bundle = parse_json(&out);
    assert_eq!(bundle["lang_policy"]["c_long_bits"], 64);

    let fns = by_key(bundle["functions"].as_array().unwrap(), "symbol");
    assert!(!fns["no_proto_fn"]["is_definition"].as_bool().unwrap());
    assert!(!fns["no_proto_fn"]["has_prototype"].as_bool().unwrap());

    assert!(!fns["proto_void_fn"]["is_definition"].as_bool().unwrap());
    assert!(fns["proto_void_fn"]["has_prototype"].as_bool().unwrap());
    assert!(fns["proto_void_fn"]["params"].as_array().unwrap().is_empty());

    assert!(!fns["typed_fn"]["is_definition"].as_bool().unwrap());
    assert!(fns["typed_fn"]["has_prototype"].as_bool().unwrap());
    assert_eq!(fns["typed_fn"]["params"].as_array().unwrap().len(), 2);
    assert!(fns["typed_fn"]["params"][0]["ty"]["is_const"].as_bool().unwrap());
    assert!(!fns["typed_fn"]["params"][1]["ty"]["is_const"].as_bool().unwrap());

    // Redeclaration with prototype merges onto the canonical decl.
    assert!(fns["merged_fn"]["has_prototype"].as_bool().unwrap());
    assert_eq!(fns["merged_fn"]["params"].as_array().unwrap().len(), 1);

    let recs = by_key(bundle["records"].as_array().unwrap(), "id");
    assert!(recs.contains_key("struct.NamedPoint"));
    assert!(!recs["struct.NamedPoint"]["is_anonymous_typedef"].as_bool().unwrap_or(false));
    assert!(recs.contains_key("struct.AnonPacket"));
    assert!(recs["struct.AnonPacket"]["is_anonymous_typedef"].as_bool().unwrap());
}

#[test]
fn decl_roots_entry_from_included_header() {
    let Some(bin) = find_clang_dump() else {
        return;
    };
    let tmp = TempDirGuard::new("entry_included");
    let hdr = tmp.path().join("api.h");
    std::fs::write(&hdr, "int exported_api(int x);\nint ignored_api(int y);\n").unwrap();
    let tu = tmp.path().join("shim.c");
    std::fs::write(&tu, "#include \"api.h\"\n").unwrap();

    let inc = format!("-I{}", tmp.path().display());
    let out = run_dump(
        &bin,
        &tu,
        &["--decl-roots", "--entry", "exported_api"],
        &["-std=c11", &inc, "--target=x86_64-unknown-linux-gnu"],
    );
    let bundle = parse_json(&out);
    let syms: Vec<&str> = bundle["functions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| f["symbol"].as_str().unwrap())
        .collect();
    assert_eq!(syms, vec!["exported_api"]);
    assert!(bundle["functions"][0]["has_prototype"].as_bool().unwrap());
    assert!(!bundle["functions"][0]["is_definition"].as_bool().unwrap());
}

#[test]
fn enums_extraction_c_and_short_enums() {
    let Some(bin) = find_clang_dump() else {
        return;
    };
    let tmp = TempDirGuard::new("enums_c");
    let src = tmp.path().join("enums.h");
    std::fs::write(
        &src,
        "\
enum SignedStatus {
  ST_ERR = -1,
  ST_OK = 0,
  ST_MORE = 2,
};

typedef enum {
  COLOR_RED = 0,
  COLOR_GREEN = 1,
  COLOR_BLUE = 2,
} AnonColor;

enum SignedStatus map_color(AnonColor c);
",
    )
    .unwrap();

    let out =
        run_dump(&bin, &src, &["--decl-roots"], &["-std=c11", "--target=x86_64-unknown-linux-gnu"]);
    let bundle = parse_json(&out);
    let enums = by_key(bundle["enums"].as_array().unwrap(), "id");

    let st = enums["enum.SignedStatus"];
    assert_eq!(st["name"], "SignedStatus");
    assert_eq!(st["bits"], 32);
    assert!(st["signed"].as_bool().unwrap());
    assert!(!st["is_fixed"].as_bool().unwrap());
    assert!(!st["is_scoped"].as_bool().unwrap());
    assert_eq!(
        st["enumerators"],
        serde_json::json!([
            { "name": "ST_ERR", "value_str": "-1" },
            { "name": "ST_OK", "value_str": "0" },
            { "name": "ST_MORE", "value_str": "2" },
        ])
    );

    let col = enums["enum.AnonColor"];
    assert_eq!(col["name"], "AnonColor");
    assert!(col["is_anonymous_typedef"].as_bool().unwrap());
    assert_eq!(col["bits"], 32);
    assert!(!col["signed"].as_bool().unwrap());
    assert_eq!(
        col["enumerators"],
        serde_json::json!([
            { "name": "COLOR_RED", "value_str": "0" },
            { "name": "COLOR_GREEN", "value_str": "1" },
            { "name": "COLOR_BLUE", "value_str": "2" },
        ])
    );

    let fn0 = &bundle["functions"][0];
    assert_eq!(fn0["return_ty"]["kind"], "int");
    assert_eq!(fn0["return_ty"]["enum_id"], "enum.SignedStatus");
    assert_eq!(fn0["return_ty"]["enum_name"], "SignedStatus");
    assert_eq!(fn0["params"][0]["ty"]["kind"], "int");
    assert_eq!(fn0["params"][0]["ty"]["enum_id"], "enum.AnonColor");
    assert_eq!(fn0["params"][0]["ty"]["enum_name"], "AnonColor");

    // Under -fshort-enums, small enums shrink to 8 bits.
    let out_short = run_dump(
        &bin,
        &src,
        &["--decl-roots"],
        &["-std=c11", "-fshort-enums", "--target=x86_64-unknown-linux-gnu"],
    );
    let short_bundle = parse_json(&out_short);
    let short_enums = by_key(short_bundle["enums"].as_array().unwrap(), "id");
    assert_eq!(short_enums["enum.SignedStatus"]["bits"], 8);
    assert!(short_enums["enum.SignedStatus"]["signed"].as_bool().unwrap());
    assert_eq!(short_enums["enum.AnonColor"]["bits"], 8);
    assert!(!short_enums["enum.AnonColor"]["signed"].as_bool().unwrap());
}

#[test]
fn cxx_scoped_fixed_enum_and_extern_c_decl_roots() {
    let Some(bin) = find_clang_dump() else {
        return;
    };
    let tmp = TempDirGuard::new("cxx_decls");
    let src = tmp.path().join("cxx_decls.cc");
    std::fs::write(
        &src,
        "\
#include <cstdint>

namespace api {
struct Vec2 {
  int32_t x;
  int32_t y;
};

typedef struct {
  uint32_t flags;
} AnonCfg;

enum class Mode : uint16_t {
  Fast = 0,
  Safe = 1,
};

typedef enum {
  KIND_A = 0,
  KIND_B = 1,
} AnonKind;
}

extern \"C\" {
  int32_t run_mode(api::Vec2 *v, const api::AnonCfg *cfg, api::Mode m,
                   api::AnonKind k);
}
",
    )
    .unwrap();

    let out = run_dump(
        &bin,
        &src,
        &["--decl-roots"],
        &["-std=c++20", "-fno-exceptions", "--target=x86_64-unknown-linux-gnu"],
    );
    let bundle = parse_json(&out);
    assert!(bundle["lang_policy"]["is_cplusplus"].as_bool().unwrap());
    assert_eq!(bundle["lang_policy"]["c_long_bits"], 64);

    let recs = by_key(bundle["records"].as_array().unwrap(), "id");
    assert_eq!(recs["struct.api::Vec2"]["qualified_name"], "api::Vec2");
    assert_eq!(recs["struct.api::AnonCfg"]["qualified_name"], "api::AnonCfg");
    assert!(recs["struct.api::AnonCfg"]["is_anonymous_typedef"].as_bool().unwrap());

    let enums = by_key(bundle["enums"].as_array().unwrap(), "id");
    let mode = enums["enum.api::Mode"];
    assert_eq!(mode["bits"], 16);
    assert!(!mode["signed"].as_bool().unwrap());
    assert!(mode["is_fixed"].as_bool().unwrap());
    assert!(mode["is_scoped"].as_bool().unwrap());
    assert_eq!(mode["qualified_name"], "api::Mode");

    let kind = enums["enum.api::AnonKind"];
    assert_eq!(kind["qualified_name"], "api::AnonKind");
    assert!(kind["is_anonymous_typedef"].as_bool().unwrap());

    let fn0 = &bundle["functions"][0];
    assert_eq!(fn0["symbol"], "run_mode");
    assert!(fn0["is_extern_c"].as_bool().unwrap());
    assert!(!fn0["is_definition"].as_bool().unwrap());
    assert!(fn0["has_prototype"].as_bool().unwrap());
    assert_eq!(fn0["params"][2]["ty"]["enum_id"], "enum.api::Mode");
    assert_eq!(fn0["params"][3]["ty"]["enum_id"], "enum.api::AnonKind");
}

#[test]
fn c_long_bits_lp64_vs_llp64_and_ilp32() {
    let Some(bin) = find_clang_dump() else {
        return;
    };
    let tmp = TempDirGuard::new("c_long_bits");
    let src = tmp.path().join("long_api.h");
    std::fs::write(&src, "long take_long(long x);\n").unwrap();

    for (triple, expected_bits) in [
        ("x86_64-unknown-linux-gnu", 64u64),
        ("x86_64-pc-windows-msvc", 32u64),
        ("i686-unknown-linux-gnu", 32u64),
    ] {
        let tgt = format!("--target={triple}");
        let out = run_dump(&bin, &src, &["--decl-roots"], &["-std=c11", &tgt]);
        let bundle = parse_json(&out);
        assert_eq!(bundle["lang_policy"]["c_long_bits"], expected_bits, "triple={triple}");
        assert_eq!(bundle["functions"][0]["return_ty"]["bits"], expected_bits, "triple={triple}");
    }
}

#[test]
fn decl_roots_incomplete_by_value_type_fails_closed() {
    let Some(bin) = find_clang_dump() else {
        return;
    };
    let tmp = TempDirGuard::new("incomplete_by_val");
    let src = tmp.path().join("incomplete_decls.h");
    std::fs::write(
        &src,
        "\
struct Opaque;

void take_opaque(struct Opaque x);
struct Opaque make_opaque(void);
void take_opaque_ptr(struct Opaque *p);
int take_ok(int x);
",
    )
    .unwrap();

    let out =
        run_dump(&bin, &src, &["--decl-roots"], &["-std=c11", "--target=x86_64-unknown-linux-gnu"]);
    let bundle = parse_json(&out);
    let fns = by_key(bundle["functions"].as_array().unwrap(), "symbol");

    assert_eq!(fns["take_opaque"]["params"][0]["ty"]["kind"], "unsupported");
    assert_eq!(fns["take_opaque"]["abi_witness"]["cc"], "unknown");

    assert_eq!(fns["make_opaque"]["return_ty"]["kind"], "unsupported");
    assert_eq!(fns["make_opaque"]["abi_witness"]["cc"], "unknown");

    // Pointers to incomplete records remain complete pointer ABI types and
    // emit `{kind: "record", is_incomplete: true}` with no `records[]` entry;
    // `anneal-ffi-check` admits them strictly behind opaque pointers and emits
    // a valid `struct Opaque` C assertion prototype.
    assert_eq!(fns["take_opaque_ptr"]["abi_witness"]["cc"], "c");
    assert_eq!(fns["take_opaque_ptr"]["abi_witness"]["param_passing"][0]["kind"], "direct_ptr");
    let ptr_ty = &fns["take_opaque_ptr"]["params"][0]["ty"];
    assert_eq!(ptr_ty["kind"], "ptr");
    assert_eq!(ptr_ty["pointee"]["kind"], "record");
    assert_eq!(ptr_ty["pointee"]["id"], "struct.Opaque");
    assert_eq!(ptr_ty["pointee"]["is_incomplete"], true);

    let rust_opaque_json = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "records": [],
      "enums": [],
      "functions": [
        {
          "rust_name": "take_opaque_ptr",
          "direction": "export",
          "abi": "C",
          "params": [
            {
              "name": "p",
              "ty": {
                "kind": "ptr",
                "pointee": { "kind": "opaque", "name": "Opaque" },
                "is_mut": true,
                "non_null": false
              }
            }
          ],
          "return_ty": { "kind": "void" }
        }
      ]
    }"#;
    let bundle_str = std::str::from_utf8(&out.stdout).expect("valid utf-8 bundle json");
    let outcome = anneal_ffi_check::verify_ffi_inputs(
        bundle_str,
        Some(rust_opaque_json),
        None,
        &std::collections::BTreeMap::new(),
    )
    .expect("verify_ffi_inputs parses incomplete-record pointer bundle");
    assert!(
        outcome.report.ok,
        "opaque pointer to incomplete record must pass: {:?}",
        outcome.report.diagnostics
    );
    let asserts = anneal_ffi_check::emit_c_asserts(&outcome)
        .expect("emit_c_asserts handles incomplete opaque pointee");
    assert!(
        asserts.contains("struct Opaque *"),
        "expected `struct Opaque *` in C assertions:\n{asserts}"
    );

    assert_eq!(fns["take_ok"]["abi_witness"]["cc"], "c");
}

#[test]
fn incomplete_record_pointer_accepted_only_as_opaque_and_emits_c_asserts() {
    let bundle_json = r#"{
      "schema_version": 1,
      "tu_main_file": "opaque.h",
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
          "symbol": "take_opaque_ptr",
          "unmangled_name": "take_opaque_ptr",
          "is_extern_c": true,
          "is_definition": false,
          "is_variadic": false,
          "has_prototype": true,
          "return_ty": { "kind": "void" },
          "params": [
            {
              "name": "p",
              "ty": {
                "kind": "ptr",
                "pointee": { "kind": "record", "id": "struct.Opaque", "is_incomplete": true },
                "is_const": false,
                "is_restrict": false,
                "may_alias": false
              }
            }
          ],
          "abi_witness": {
            "cc": "c",
            "return_passing": { "kind": "ignore" },
            "param_passing": [ { "kind": "direct_ptr" } ]
          },
          "body_stmt": null
        }
      ]
    }"#;
    let rust_ok = r#"{
      "schema_version": 1,
      "target_triple": "x86_64-unknown-linux-gnu",
      "pointer_width_bits": 64,
      "c_char_is_signed": true,
      "records": [],
      "enums": [],
      "functions": [
        {
          "rust_name": "take_opaque_ptr",
          "direction": "export",
          "abi": "C",
          "params": [
            {
              "name": "p",
              "ty": {
                "kind": "ptr",
                "pointee": { "kind": "opaque", "name": "Opaque" },
                "is_mut": true,
                "non_null": false
              }
            }
          ],
          "return_ty": { "kind": "void" }
        }
      ]
    }"#;
    let ok_out = anneal_ffi_check::verify_ffi_inputs(
        bundle_json,
        Some(rust_ok),
        None,
        &std::collections::BTreeMap::new(),
    )
    .expect("incomplete opaque pointee bundle parses");
    assert!(ok_out.report.ok, "{:?}", ok_out.report.diagnostics);
    let asserts = anneal_ffi_check::emit_c_asserts(&ok_out).expect("emit_c_asserts succeeds");
    assert!(asserts.contains("struct Opaque *"), "{asserts}");

    // Binding an incomplete record behind a non-opaque Rust record fails
    // closed.
    let rust_bad = rust_ok.replace(
        r#"{ "kind": "opaque", "name": "Opaque" }"#,
        r#"{ "kind": "record", "name": "Opaque" }"#,
    );
    let bad_out = anneal_ffi_check::verify_ffi_inputs(
        bundle_json,
        Some(&rust_bad),
        None,
        &std::collections::BTreeMap::new(),
    )
    .expect("bad bundle parses");
    assert!(!bad_out.report.ok, "non-opaque Rust record must fail closed against IncompleteRecord");

    // Binding C++ `const Incomplete&` to immutable Rust `&Opaque` or mutable
    // `Incomplete&` to `&mut Opaque` must fail closed (both `has_mutable`
    // unattested and pointer-only incomplete-record restriction). Mutate the
    // parsed JSON directly so multiline formatting cannot make the test
    // vacuous, and assert the exact diagnostic codes.
    let mut ref_bundle_val: serde_json::Value = serde_json::from_str(bundle_json).unwrap();
    ref_bundle_val["lang_policy"]["is_cplusplus"] = serde_json::json!(true);
    ref_bundle_val["lang_policy"]["lang_standard"] = serde_json::json!("c++20");
    ref_bundle_val["functions"][0]["params"][0]["ty"] = serde_json::json!({
        "kind": "ref",
        "pointee": { "kind": "record", "id": "struct.Opaque", "is_incomplete": true },
        "is_const": true,
        "is_rvalue": false
    });
    let cpp_const_ref_bundle = serde_json::to_string(&ref_bundle_val).unwrap();
    let mut rust_ref_val: serde_json::Value = serde_json::from_str(rust_ok).unwrap();
    rust_ref_val["functions"][0]["params"][0]["ty"] = serde_json::json!({
        "kind": "ptr",
        "pointee": { "kind": "opaque", "name": "Opaque" },
        "is_const": true,
        "non_null": true
    });
    let rust_shared_ref = serde_json::to_string(&rust_ref_val).unwrap();
    let const_ref_out = anneal_ffi_check::verify_ffi_inputs(
        &cpp_const_ref_bundle,
        Some(&rust_shared_ref),
        None,
        &std::collections::BTreeMap::new(),
    )
    .expect("const ref incomplete bundle parses");
    assert!(
        !const_ref_out.report.ok,
        "const Incomplete& bound to &Opaque must fail closed: {:?}",
        const_ref_out.report.diagnostics
    );
    assert!(
        const_ref_out
            .report
            .diagnostics
            .iter()
            .any(|d| d.code == anneal_ffi_check::DiagnosticCode::MissingAbiField),
        "const Incomplete& must report MissingAbiField (has_mutable unattested): {:?}",
        const_ref_out.report.diagnostics
    );
    assert!(
        const_ref_out
            .report
            .diagnostics
            .iter()
            .any(|d| d.code == anneal_ffi_check::DiagnosticCode::UnsupportedType),
        "const Incomplete& must report UnsupportedType (incomplete behind ref): {:?}",
        const_ref_out.report.diagnostics
    );

    ref_bundle_val["functions"][0]["params"][0]["ty"]["is_const"] = serde_json::json!(false);
    let cpp_mut_ref_bundle = serde_json::to_string(&ref_bundle_val).unwrap();
    rust_ref_val["functions"][0]["params"][0]["ty"]["is_const"] = serde_json::json!(false);
    let rust_mut_ref = serde_json::to_string(&rust_ref_val).unwrap();
    let mut_ref_out = anneal_ffi_check::verify_ffi_inputs(
        &cpp_mut_ref_bundle,
        Some(&rust_mut_ref),
        None,
        &std::collections::BTreeMap::new(),
    )
    .expect("mut ref incomplete bundle parses");
    assert!(
        !mut_ref_out.report.ok,
        "Incomplete& bound to &mut Opaque must fail closed: {:?}",
        mut_ref_out.report.diagnostics
    );
    assert!(
        mut_ref_out
            .report
            .diagnostics
            .iter()
            .any(|d| d.code == anneal_ffi_check::DiagnosticCode::UnsupportedType),
        "Incomplete& must report UnsupportedType (incomplete behind ref): {:?}",
        mut_ref_out.report.diagnostics
    );
    assert!(
        !mut_ref_out
            .report
            .diagnostics
            .iter()
            .any(|d| d.code == anneal_ffi_check::DiagnosticCode::PointerMutOrNullMismatch),
        "Incomplete& test must actually exercise CppType::Ref, not ptr nullability: {:?}",
        mut_ref_out.report.diagnostics
    );
}

#[test]
fn end_to_end_clang_dump_to_ffi_check_and_c_asserts() {
    let Some(bin) = find_clang_dump() else {
        return;
    };
    let ffi_check = PathBuf::from(env!("CARGO_BIN_EXE_anneal-ffi-check"));
    let Some(cc) = find_c_compiler() else {
        return;
    };

    let tmp = TempDirGuard::new("e2e_pipeline");
    let hdr = tmp.path().join("export_api.h");
    std::fs::write(
        &hdr,
        "\
#include <stdint.h>

typedef struct {
  uint8_t version;
  uint32_t length;
} FrameOut;

enum ColorSpace {
  CS_BT709 = 0,
  CS_BT2020 = 1,
};

int32_t parse_frame(const uint8_t *data, uint64_t len, enum ColorSpace cs,
                    FrameOut *out);
void reset_parser(void);
",
    )
    .unwrap();

    let dump_out =
        run_dump(&bin, &hdr, &["--decl-roots"], &["-std=c11", "--target=x86_64-unknown-linux-gnu"]);
    assert!(
        dump_out.status.success(),
        "anneal-clang-dump failed:\n{}",
        String::from_utf8_lossy(&dump_out.stderr)
    );
    let bundle_path = tmp.path().join("bundle.json");
    std::fs::write(&bundle_path, &dump_out.stdout).unwrap();

    let rust_desc = serde_json::json!({
        "schema_version": 1,
        "target_triple": "x86_64-unknown-linux-gnu",
        "pointer_width_bits": 64,
        "c_char_is_signed": true,
        "c_long_bits": 64,
        "records": [
            {
                "rust_name": "FrameOut",
                "cpp_record": "struct.FrameOut",
                "repr": "C",
                "size_bytes": 8,
                "align_bytes": 4,
                "fields": [
                    {
                        "name": "version",
                        "offset_bytes": 0,
                        "size_bytes": 1,
                        "ty": { "kind": "int", "bits": 8, "signed": false },
                    },
                    {
                        "name": "length",
                        "offset_bytes": 4,
                        "size_bytes": 4,
                        "ty": { "kind": "int", "bits": 32, "signed": false },
                    },
                ],
                "unread_padding_ranges": [
                    { "start_byte": 1, "end_byte": 4 },
                ],
            }
        ],
        "enums": [
            {
                "rust_name": "ColorSpace",
                "cpp_name": "enum.ColorSpace",
                "repr_bits": 32,
                "repr_signed": false,
                "is_transparent_wrapper": true,
            }
        ],
        "functions": [
            {
                "rust_name": "parse_frame",
                "cpp_symbol": "parse_frame",
                "direction": "export",
                "abi": "C",
                "return_ty": { "kind": "int", "bits": 32, "signed": true },
                "params": [
                    {
                        "name": "data",
                        "ty": {
                            "kind": "ptr",
                            "is_const": true,
                            "pointee": { "kind": "int", "bits": 8, "signed": false },
                        },
                    },
                    {
                        "name": "len",
                        "ty": { "kind": "int", "bits": 64, "signed": false },
                    },
                    {
                        "name": "cs",
                        "ty": {
                            "kind": "c_enum",
                            "name": "ColorSpace",
                            "bits": 32,
                            "signed": false,
                        },
                    },
                    {
                        "name": "out",
                        "safety_pre_requires_write": true,
                        "ty": {
                            "kind": "ptr",
                            "is_const": false,
                            "pointee": { "kind": "record", "name": "FrameOut" },
                        },
                    },
                ],
            },
            {
                "rust_name": "reset_parser",
                "cpp_symbol": "reset_parser",
                "direction": "export",
                "abi": "C",
                "return_ty": { "kind": "void" },
                "params": [],
            },
        ],
    });
    let rust_path = tmp.path().join("rust_ffi.json");
    std::fs::write(&rust_path, serde_json::to_string_pretty(&rust_desc).unwrap()).unwrap();

    let asserts_path = tmp.path().join("anneal_asserts.h");
    let check_out = Command::new(&ffi_check)
        .args(["--cpp-bundle"])
        .arg(&bundle_path)
        .args(["--rust-ffi"])
        .arg(&rust_path)
        .args(["--emit-c-asserts"])
        .arg(&asserts_path)
        .output()
        .expect("invoke anneal-ffi-check");
    assert!(
        check_out.status.success(),
        "anneal-ffi-check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&check_out.stdout),
        String::from_utf8_lossy(&check_out.stderr)
    );

    // The emitted assertion header encodes x86_64 Linux policy (`CHAR_MIN < 0`
    // and `sizeof(long) * CHAR_BIT == 64`), so compile it on matching hosts.
    if !(cfg!(target_arch = "x86_64") && cfg!(target_os = "linux")) {
        return;
    }

    let verify_c = tmp.path().join("verify.c");
    std::fs::write(&verify_c, "#include \"export_api.h\"\n#include \"anneal_asserts.h\"\n")
        .unwrap();
    let probe = Command::new(&cc)
        .args([
            "-Werror=incompatible-function-pointer-types",
            "-fsyntax-only",
            "-x",
            "c",
            "/dev/null",
        ])
        .output()
        .expect("probe compiler flags");
    let incompat_flag = if probe.status.success() {
        "-Werror=incompatible-function-pointer-types"
    } else {
        "-Werror=incompatible-pointer-types"
    };
    let cc_ok = Command::new(&cc)
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Wpedantic",
            "-Werror",
            "-Werror=strict-prototypes",
            incompat_flag,
            "-fsyntax-only",
        ])
        .arg(&verify_c)
        .output()
        .expect("compile verify.c");
    assert!(
        cc_ok.status.success(),
        "verify.c failed under {cc}:\n{}",
        String::from_utf8_lossy(&cc_ok.stderr)
    );

    // Negative control: -fshort-enums fails the sizeof(enum) assert.
    let cc_short = Command::new(&cc)
        .args(["-std=c11", "-fshort-enums", "-fsyntax-only"])
        .arg(&verify_c)
        .output()
        .expect("compile verify.c with -fshort-enums");
    assert!(!cc_short.status.success(), "expected -fshort-enums to fail static_assert under {cc}");
}

#[test]
fn bool_backed_enum_and_const_array_ptr_ref_fail_closed() {
    let Some(bin) = find_clang_dump() else {
        return;
    };
    let ffi_check = PathBuf::from(env!("CARGO_BIN_EXE_anneal-ffi-check"));
    let tmp = TempDirGuard::new("bool_enum_const_arr");

    // 1) C++ `enum class Flag : bool` must lower as `unsupported` in signatures
    //    and carry `underlying_is_bool: true` in `enums[]`, and
    //    `const uint8_t (&buf)[4]` / `const uint8_t (*p)[4]` must preserve
    //    `is_const: true` on `ref`/`ptr` nodes.
    let cxx_src = tmp.path().join("bool_and_arr.cc");
    std::fs::write(
        &cxx_src,
        "\
#include <cstdint>

enum class Flag : bool {
  Off = 0,
  On = 1,
};

extern \"C\" {
  void take_bool_enum(Flag f);
  void read_arr_ptr(const uint8_t (*buf)[4]);
  void read_arr_ref(const uint8_t (&buf)[4]);
}
",
    )
    .unwrap();
    let cxx_out = run_dump(
        &bin,
        &cxx_src,
        &["--decl-roots"],
        &["-std=c++20", "-fno-exceptions", "--target=x86_64-unknown-linux-gnu"],
    );
    let cxx_bundle = parse_json(&cxx_out);
    let cxx_enums = by_key(cxx_bundle["enums"].as_array().unwrap(), "id");
    assert!(cxx_enums["enum.Flag"]["underlying_is_bool"].as_bool().unwrap());

    let cxx_fns = by_key(cxx_bundle["functions"].as_array().unwrap(), "symbol");
    assert_eq!(cxx_fns["take_bool_enum"]["params"][0]["ty"]["kind"], "unsupported");
    assert!(cxx_fns["read_arr_ptr"]["params"][0]["ty"]["is_const"].as_bool().unwrap());
    assert!(cxx_fns["read_arr_ref"]["params"][0]["ty"]["is_const"].as_bool().unwrap());

    // 2) End-to-end check with `anneal-ffi-check`:
    //    - `const uint8_t (*buf)[4]` with `safety_pre_requires_write: true`
    //      must fail closed with `CONST_CONSISTENCY_VIOLATION`;
    //    - `const uint8_t (*buf)[4]` with `*const [u8; 4]` (read-only) passes.
    let c_src = tmp.path().join("const_arr.h");
    std::fs::write(&c_src, "#include <stdint.h>\nvoid read_arr(const uint8_t (*buf)[4]);\n")
        .unwrap();
    let c_out = run_dump(
        &bin,
        &c_src,
        &["--decl-roots"],
        &["-std=c11", "--target=x86_64-unknown-linux-gnu"],
    );
    assert!(c_out.status.success(), "{}", String::from_utf8_lossy(&c_out.stderr));
    let c_bundle_path = tmp.path().join("const_arr_bundle.json");
    std::fs::write(&c_bundle_path, &c_out.stdout).unwrap();

    let rust_readonly = serde_json::json!({
        "schema_version": 1,
        "target_triple": "x86_64-unknown-linux-gnu",
        "pointer_width_bits": 64,
        "c_char_is_signed": true,
        "c_long_bits": 64,
        "functions": [
            {
                "rust_name": "read_arr",
                "cpp_symbol": "read_arr",
                "direction": "export",
                "abi": "C",
                "return_ty": { "kind": "void" },
                "params": [
                    {
                        "name": "buf",
                        "ty": {
                            "kind": "ptr",
                            "is_const": true,
                            "pointee": {
                                "kind": "array",
                                "len": 4,
                                "elem": { "kind": "int", "bits": 8, "signed": false },
                            },
                        },
                    }
                ],
            }
        ],
    });
    let rust_ok_path = tmp.path().join("rust_arr_ok.json");
    std::fs::write(&rust_ok_path, serde_json::to_string_pretty(&rust_readonly).unwrap()).unwrap();
    let ok_res = Command::new(&ffi_check)
        .args(["--cpp-bundle"])
        .arg(&c_bundle_path)
        .args(["--rust-ffi"])
        .arg(&rust_ok_path)
        .output()
        .expect("invoke anneal-ffi-check");
    assert!(
        ok_res.status.success(),
        "expected read-only `*const [u8; 4]` to pass:\n{}\n{}",
        String::from_utf8_lossy(&ok_res.stdout),
        String::from_utf8_lossy(&ok_res.stderr)
    );

    let mut rust_bad_write = rust_readonly;
    rust_bad_write["functions"][0]["params"][0]["safety_pre_requires_write"] =
        serde_json::json!(true);
    let rust_bad_path = tmp.path().join("rust_arr_bad.json");
    std::fs::write(&rust_bad_path, serde_json::to_string_pretty(&rust_bad_write).unwrap()).unwrap();
    let bad_res = Command::new(&ffi_check)
        .args(["--cpp-bundle"])
        .arg(&c_bundle_path)
        .args(["--rust-ffi"])
        .arg(&rust_bad_path)
        .args(["--format", "json"])
        .output()
        .expect("invoke anneal-ffi-check");
    assert!(!bad_res.status.success(), "expected safety_pre_requires_write on const array to fail");
    let bad_stdout = String::from_utf8_lossy(&bad_res.stdout);
    assert!(
        bad_stdout.contains("CONST_CONSISTENCY_VIOLATION"),
        "expected CONST_CONSISTENCY_VIOLATION in:\n{bad_stdout}"
    );
}

fn contains_unsupported_stmt(v: &Value) -> bool {
    match v {
        Value::Object(m) => {
            if m.get("kind").and_then(Value::as_str) == Some("unsupported_stmt") {
                return true;
            }
            m.values().any(contains_unsupported_stmt)
        }
        Value::Array(a) => a.iter().any(contains_unsupported_stmt),
        _ => false,
    }
}

#[test]
fn attributed_stmt_allowlist_and_assume_rejection() {
    let Some(bin) = find_clang_dump() else {
        return;
    };
    let tmp = TempDirGuard::new("attr_stmt");

    // 1) C++20: `[[assume(...)]]` and `[[clang::assume(...)]]` (including when
    //    paired with an inert attribute) and other non-inert statement
    //    attributes must emit `unsupported_stmt`, while `[[likely]]`,
    //    `[[unlikely]]`, and `[[fallthrough]]` unwrap cleanly.
    let cxx_src = tmp.path().join("attrs.cc");
    std::fs::write(
        &cxx_src,
        "\
int with_std_assume(int x) {
  [[assume(x != 0)]];
  return x;
}

int with_clang_assume(int x) {
  [[clang::assume(false)]];
  return x;
}

int with_mixed_likely_and_assume(int x) {
  if (x > 0) [[likely, assume(x != 0)]];
  return x;
}

int helper(int x) { return x + 1; }

int with_clang_nomerge(int x) {
  [[clang::nomerge]] return helper(x);
}

int with_inert_attrs(int x) {
  switch (x) {
    case 0:
      [[fallthrough]];
    case 1:
      if (x == 1) [[likely]] {
        return 10;
      } else [[unlikely]] {
        return 20;
      }
    default:
      return 30;
  }
}
",
    )
    .unwrap();
    let cxx_out = run_dump(
        &bin,
        &cxx_src,
        &[],
        &["-std=c++20", "-fno-exceptions", "--target=x86_64-unknown-linux-gnu"],
    );
    let cxx_bundle = parse_json(&cxx_out);
    let cxx_fns = by_key(cxx_bundle["functions"].as_array().unwrap(), "unmangled_name");

    for rejected in [
        "with_std_assume",
        "with_clang_assume",
        "with_mixed_likely_and_assume",
        "with_clang_nomerge",
    ] {
        assert!(
            contains_unsupported_stmt(&cxx_fns[rejected]["body_stmt"]),
            "{rejected} must emit unsupported_stmt, got: {}",
            cxx_fns[rejected]["body_stmt"]
        );
    }
    assert!(
        !contains_unsupported_stmt(&cxx_fns["with_inert_attrs"]["body_stmt"]),
        "[[likely]]/[[unlikely]]/[[fallthrough]] must unwrap cleanly, got: {}",
        cxx_fns["with_inert_attrs"]["body_stmt"]
    );

    // 2) C11: statement attributes (such as GNU `__attribute__((fallthrough))`)
    //    must continue to fail closed as `unsupported_stmt`.
    let c_src = tmp.path().join("c_attrs.c");
    std::fs::write(
        &c_src,
        "\
int c_fallthrough(int x) {
  switch (x) {
    case 0:
      __attribute__((fallthrough));
    case 1:
      return 1;
    default:
      return 0;
  }
}
",
    )
    .unwrap();
    let c_out = run_dump(&bin, &c_src, &[], &["-std=c11", "--target=x86_64-unknown-linux-gnu"]);
    let c_bundle = parse_json(&c_out);
    let c_fns = by_key(c_bundle["functions"].as_array().unwrap(), "symbol");
    assert!(
        contains_unsupported_stmt(&c_fns["c_fallthrough"]["body_stmt"]),
        "C mode AttributedStmt must fail closed, got: {}",
        c_fns["c_fallthrough"]["body_stmt"]
    );
}

#[test]
fn const_int_array_pointer_and_ref_preserve_is_const() {
    let Some(bin) = find_clang_dump() else {
        return;
    };
    let tmp = TempDirGuard::new("const_int_arr");

    // C11: `const int (*p)[4]` preserves `is_const: true`; mutable control and
    // top-level const pointer to mutable array preserve `is_const: false` on
    // the pointee pointer type.
    let c_src = tmp.path().join("const_int_arr.h");
    std::fs::write(
        &c_src,
        "\
void take_const_arr(const int (*p)[4]);
void take_mut_arr(int (*p)[4]);
void take_const_ptr_to_mut_arr(int (* const p)[4]);
void take_const_2d_arr(const int (*p)[2][4]);
",
    )
    .unwrap();
    let c_out = run_dump(
        &bin,
        &c_src,
        &["--decl-roots"],
        &["-std=c11", "--target=x86_64-unknown-linux-gnu"],
    );
    let c_bundle = parse_json(&c_out);
    let c_fns = by_key(c_bundle["functions"].as_array().unwrap(), "symbol");

    assert!(c_fns["take_const_arr"]["params"][0]["ty"]["is_const"].as_bool().unwrap());
    assert!(c_fns["take_const_2d_arr"]["params"][0]["ty"]["is_const"].as_bool().unwrap());
    assert!(!c_fns["take_mut_arr"]["params"][0]["ty"]["is_const"].as_bool().unwrap());
    assert!(!c_fns["take_const_ptr_to_mut_arr"]["params"][0]["ty"]["is_const"].as_bool().unwrap());
    assert!(c_fns["take_const_ptr_to_mut_arr"]["params"][0]["is_const"].as_bool().unwrap());

    // C++20: both `const int (*p)[4]` and `const int (&r)[4]` preserve
    // `is_const: true`.
    let cxx_src = tmp.path().join("const_int_arr.cc");
    std::fs::write(
        &cxx_src,
        "\
extern \"C\" {
  void cxx_const_arr_ptr(const int (*p)[4]);
  void cxx_const_arr_ref(const int (&r)[4]);
  void cxx_mut_arr_ref(int (&r)[4]);
}
",
    )
    .unwrap();
    let cxx_out = run_dump(
        &bin,
        &cxx_src,
        &["--decl-roots"],
        &["-std=c++20", "-fno-exceptions", "--target=x86_64-unknown-linux-gnu"],
    );
    let cxx_bundle = parse_json(&cxx_out);
    let cxx_fns = by_key(cxx_bundle["functions"].as_array().unwrap(), "symbol");

    assert!(cxx_fns["cxx_const_arr_ptr"]["params"][0]["ty"]["is_const"].as_bool().unwrap());
    assert!(cxx_fns["cxx_const_arr_ref"]["params"][0]["ty"]["is_const"].as_bool().unwrap());
    assert!(!cxx_fns["cxx_mut_arr_ref"]["params"][0]["ty"]["is_const"].as_bool().unwrap());
}
