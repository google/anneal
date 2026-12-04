// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `fn` pointer ABI unicode escapes, char literal escapes,
//! compiler-only paren delimiters, `::` alias compatibility, impl-pattern
//! unification, monomorphic qualified trait headers, full-request validation,
//! correspondence relation provenance, and CLI input size bounds.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::PathBuf,
    process::Command,
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_obligations::{Discharge, Receipt, Request};
use serde_json::{json, Value};

fn inst_receipt(cen: &str, sel: &str, inst: &str, args: &[&str]) -> Value {
    json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "experimental": false,
        "spec_warnings": [],
        "scope": {
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": inst, "args": args}],
        },
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": [{
            "def_id": 1, "path": cen, "kind": "Fn", "has_body": true,
            "selected": false, "required": true,
        }],
        "selected": [{"def_id": 1, "path": sel, "body_index": 0}],
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true,
        },
    })
}

fn full_request() -> Value {
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "src",
            "crate_root": "src/lib.rs",
            "crate_name": "demo",
            "source_files": ["src/lib.rs"],
        },
        "scope": {
            "kind": "selected_unit",
            "roots": ["demo::a"],
            "instantiations": [{"path": "demo::g", "args": ["u8"]}],
        },
        "proof": {
            "source_root": "lean",
            "sources": [{"module": "Spec", "path": "Spec.lean", "role": "specification"}],
        },
    })
}

fn expect_receipt_err(val: &Value, needle: &str, ctx: &str) {
    let err = Receipt::from_json(val).expect_err(ctx);
    assert!(err.contains(needle), "{ctx}: expected `{needle}`, got `{err}`");
}

struct SparseTempDir(PathBuf);

impl SparseTempDir {
    fn new() -> Self {
        let nanos = SystemTime::now().duration_since(UNIX_EPOCH).unwrap_or_default().as_nanos();
        let dir =
            std::env::temp_dir().join(format!("anneal-ob-sparse-{}-{nanos}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
}

impl Drop for SparseTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn fn_ptr_unicode_escapes_and_compiler_only_tuple_paren_delim() {
    // 6-digit `\u{000043}` decodes to `C`; 7-digit or unclosed forms reject.
    Receipt::from_json(&inst_receipt(
        "demo::f",
        "demo::f::<extern \"\\u{000043}\" fn()>",
        "demo::f",
        &["extern \"C\" fn()"],
    ))
    .expect("6-digit unicode ABI escape should match C");

    for (bad_sel, ctx) in [
        ("demo::f::<extern \"\\u{0000043}\" fn()>", "7-digit unicode ABI"),
        ("demo::f::<extern \"\\u{zz}\" fn()>", "non-hex unicode ABI"),
        ("demo::f::<extern \"\\u{43\" fn()>", "unclosed brace unicode ABI"),
    ] {
        expect_receipt_err(
            &inst_receipt("demo::f", bad_sel, "demo::f", &["extern \"C\" fn()"]),
            "neither a selected census function",
            ctx,
        );
    }

    // Compiler-only expression inside tuple stops at enclosing `)`.
    Receipt::from_json(&inst_receipt(
        "demo::f",
        "demo::f::<(u8, dyn Fn(u8) -> u8)>",
        "demo::f",
        &["(u8, Placeholder)"],
    ))
    .expect("compiler-only expr should stop at enclosing tuple paren");
}

#[test]
fn char_literal_escapes_and_invalid_escape_rejections() {
    // Positive controls match each decoded char against its `\u{...}` spell.
    for (req_arg, sel_char, ctx) in [
        ("'\\u{a}'", "'\\n'", "newline escape"),
        ("'\\u{d}'", "'\\r'", "carriage return escape"),
        ("'\\u{9}'", "'\\t'", "tab escape"),
        ("'\\u{5c}'", "'\\\\'", "backslash escape"),
        ("'\\u{27}'", "'\\''", "single quote escape"),
        ("'\\u{22}'", "'\\\"'", "double quote escape"),
        ("'\\u{0}'", "'\\0'", "nul escape"),
        ("'\\x7f'", "'\\u{7f}'", "max ascii hex escape"),
        ("'\\u{000041}'", "'A'", "6-digit unicode char escape"),
    ] {
        let sel = format!("demo::f::<{sel_char}>");
        Receipt::from_json(&inst_receipt("demo::f", &sel, "demo::f", &[req_arg]))
            .unwrap_or_else(|err| panic!("{ctx}: expected match, got `{err}`"));
    }

    // Kill escape mutations where `'n'` becomes `'X'` or `\q` becomes `'?'`.
    for (req_arg, sel_char, ctx) in [
        ("'X'", "'\\n'", "newline must not decode as X"),
        ("'?'", "'\\q'", "unknown char escape must not decode as ?"),
        ("'\\q'", "'\\q'", "unknown char escape rejects in both sides"),
        ("'\\x80'", "'\\u{80}'", "non-ascii hex byte escape rejects"),
        ("'A'", "'\\u{0000041}'", "7-digit unicode char escape rejects"),
        ("'\\u{zz}'", "'A'", "non-hex unicode char escape rejects"),
    ] {
        let sel = format!("demo::f::<{sel_char}>");
        expect_receipt_err(
            &inst_receipt("demo::f", &sel, "demo::f", &[req_arg]),
            "neither a selected census function",
            ctx,
        );
    }
}

#[test]
fn compat_leading_colons_unify_mismatch_and_qualified_header_edges() {
    // Leading `::demo::LocalAlias` strips local crate; `::other::Ext` cannot.
    let mut alias_rec =
        inst_receipt("demo::f", "demo::f::<u8>", "demo::f", &["::demo::LocalAlias"]);
    alias_rec["census"] = json!([
        {"def_id": 1, "path": "demo::f", "kind": "Fn", "has_body": true,
         "selected": false, "required": true},
        {"def_id": 2, "path": "LocalAlias", "kind": "TyAlias", "has_body": false,
         "selected": false, "required": false},
        {"def_id": 3, "path": "other::ExtAlias", "kind": "TyAlias", "has_body": false,
         "selected": false, "required": false},
    ]);
    Receipt::from_json(&alias_rec).expect("::demo::LocalAlias should strip local crate prefix");

    alias_rec["scope"]["instantiations"] =
        json!([{"path": "demo::f", "args": ["::other::ExtAlias"]}]);
    expect_receipt_err(
        &alias_rec,
        "neither a selected census function",
        "::other::ExtAlias must not match local crate alias",
    );

    // Mismatched `CheckedArg` variants (`*const T` vs `&u8`) must not unify.
    let cen_ptr = "demo::<impl<T> (*const T, T)>::f";
    let cen_ref = "demo::<impl<T> (&T, T)>::f";
    let sel_ref = "demo::<impl (&u8, u8)>::f";
    Receipt::from_json(&inst_receipt(cen_ref, sel_ref, cen_ref, &["u8"]))
        .expect("matching &T impl pattern should unify");
    expect_receipt_err(
        &inst_receipt(cen_ptr, sel_ref, cen_ptr, &["u8"]),
        "neither a selected census function",
        "*const T must not unify with &u8",
    );

    // Monomorphic `<Self as Tr<Args>>::method` with method-only args.
    let cen_q = "demo::<u8 as demo::Tr<u16>>::m";
    let sel_q_ok = "demo::<u8 as demo::Tr<u16>>::m::<bool>";
    let sel_q_bad = "demo::<u8 as demo::Tr<u32>>::m::<bool>";
    Receipt::from_json(&inst_receipt(cen_q, sel_q_ok, cen_q, &["bool"]))
        .expect("matching QualifiedAs impl header should bind");
    expect_receipt_err(
        &inst_receipt(cen_q, sel_q_bad, cen_q, &["bool"]),
        "neither a selected census function",
        "mismatched QualifiedAs trait args must fail",
    );
}

#[test]
fn request_canonical_scope_instantiation_and_provenance_errors() {
    type RequestCase = (&'static str, fn(&mut Value));
    let cases: [RequestCase; 7] = [
        ("unknown field `/scope/extra` on crate request", |v| {
            v["scope"] = json!({"kind": "crate", "extra": 1});
        }),
        ("/scope/roots is not allowed on a crate request", |v| {
            v["scope"] = json!({"kind": "crate", "roots": []});
        }),
        ("/scope/instantiations is not allowed on a crate request", |v| {
            v["scope"] = json!({"kind": "crate", "instantiations": []});
        }),
        ("/scope/instantiations must be an array", |v| {
            v["scope"]["instantiations"] = json!(42);
        }),
        ("/scope/instantiations/0 must be an object", |v| {
            v["scope"]["instantiations"] = json!([42]);
        }),
        ("/scope/instantiations/0/args must be an array of strings", |v| {
            v["scope"]["instantiations"][0]["args"] = json!([123]);
        }),
        ("/proof/specification_module must be a string or null", |v| {
            v["proof"]["specification_module"] = json!(123);
        }),
    ];

    for (expected, mutate) in cases {
        let mut req = full_request();
        mutate(&mut req);
        let err = Request::from_json(&req).expect_err(expected);
        assert!(err.contains(expected), "expected `{expected}`, got `{err}`");
    }

    // Malformed `model_system_relation` inside provenance must fail closed.
    let mut rel_rec = inst_receipt("demo::a", "demo::a", "demo::a", &[]);
    rel_rec["scope"]["roots"] = json!(["demo::a"]);
    rel_rec["scope"]["instantiations"] = json!([]);
    rel_rec["census"][0]["selected"] = json!(true);
    rel_rec["correspondence_provenance"] = json!({
        "schema_version": 1,
        "model_system_relation": {"kind": "none"},
    });
    let parsed_rel = Receipt::from_json(&rel_rec).expect("valid correspondence relation");
    let Some(Discharge::Proven(conds)) = parsed_rel.discharge else {
        panic!("expected Proven discharge");
    };
    assert!(conds.contains("correspondence_model_system_relation:none"));
    rel_rec["correspondence_provenance"]["model_system_relation"] = json!(123);
    expect_receipt_err(
        &rel_rec,
        "/correspondence_provenance/model_system_relation must be an object",
        "non-object correspondence model_system_relation",
    );
}

#[test]
fn cli_rejects_oversized_input_exceeding_max_bytes() {
    let dir = SparseTempDir::new();
    let sparse_path = dir.0.join("oversized.json");
    let file = fs::File::create(&sparse_path).expect("create sparse file");
    file.set_len(512 * 1024 * 1024 + 1).expect("set sparse length");
    drop(file);

    let out = Command::new(env!("CARGO_BIN_EXE_cargo-anneal-obligations"))
        .arg("--receipt")
        .arg(&sparse_path)
        .output()
        .expect("run cargo-anneal-obligations");
    drop(dir);

    assert_eq!(out.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("exceeds 536870912 bytes"), "stderr: {stderr}");
}
