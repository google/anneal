// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for monomorphic path length matching, trait-dispatch argument
//! validation, `fn` pointer `impl` unification, monomorphic header argument
//! equality, and control-character escaping in CLI errors and baselines.

use std::process::Command;

use anneal_obligations::{Baseline, Receipt, SCHEMA};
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
            "instantiations": [{ "path": inst, "args": args }],
        },
        "configuration": { "crate_name": "demo" },
        "correspondence_provenance": { "schema_version": 1 },
        "census": [{
            "def_id": 1,
            "path": cen,
            "kind": "AssocFn",
            "has_body": true,
            "selected": false,
            "required": true,
        }],
        "selected": [{ "def_id": 1, "path": sel, "body_index": 0 }],
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true,
        },
    })
}

fn expect_receipt_err(val: &Value, needle: &str, ctx: &str) {
    let err = Receipt::from_json(val).expect_err(ctx);
    assert!(err.contains(needle), "{ctx}: expected `{needle}`, got `{err}`");
}

#[test]
fn same_monomorphic_def_length_and_trait_dispatch_args_edges() {
    // Prefix-matching path of a different segment count must not bind as the
    // same monomorphic definition, while lifetime-erased `::<'_>` matches.
    let mut free_ok = inst_receipt("demo::f", "demo::f::<'_>", "demo::f", &[]);
    free_ok["census"][0]["kind"] = json!("Fn");
    Receipt::from_json(&free_ok).expect("same length lifetime-only path should bind");

    let mut free_len = inst_receipt("demo::f", "demo::f::sub", "demo::f", &[]);
    free_len["census"][0]["kind"] = json!("Fn");
    expect_receipt_err(
        &free_len,
        "neither a selected census function",
        "longer prefix-matching path must not match monomorphic def",
    );

    // Trait dispatch with `m == 1` requires `1 + trait + m` args; passing only
    // `[Self]` (even when `Self == method_arg`) must fail.
    let cen_default = "demo::Tr::m";
    let sel_default = "<u8 as demo::Tr>::m::<u8>";
    Receipt::from_json(&inst_receipt(cen_default, sel_default, cen_default, &["u8", "u8"]))
        .expect("matching Self and method arg should bind default trait method");
    expect_receipt_err(
        &inst_receipt(cen_default, sel_default, cen_default, &["u8"]),
        "neither a selected census function",
        "missing method arg in trait dispatch must reject",
    );

    // Default trait method dispatch rejects mismatched trait generic args even
    // when `Self` and method args match.
    let sel_trait_arg = "<u8 as demo::Tr<u16>>::m::<bool>";
    Receipt::from_json(&inst_receipt(
        cen_default,
        sel_trait_arg,
        cen_default,
        &["u8", "u16", "bool"],
    ))
    .expect("matching trait arg should bind default trait method");
    expect_receipt_err(
        &inst_receipt(cen_default, sel_trait_arg, cen_default, &["u8", "u32", "bool"]),
        "neither a selected census function",
        "mismatched trait arg in trait dispatch must reject",
    );
}

#[test]
fn impl_pattern_fn_ptr_variadic_abi_and_arity_edges() {
    let cases = [
        (
            "demo::<impl<T> demo::Tr<unsafe extern \"C\" fn(u32, ...) -> u32> for demo::S<T>>::m",
            "demo::<demo::S<u8> as demo::Tr<unsafe extern \"C\" fn(u32, ...) -> u32>>::m",
            "demo::<demo::S<u8> as demo::Tr<unsafe extern \"C\" fn(u32) -> u32>>::m",
            "c_variadic mismatch on FnPtr impl pattern",
        ),
        (
            "demo::<impl<T> demo::Tr<extern \"C\" fn(u32)> for demo::S<T>>::m",
            "demo::<demo::S<u8> as demo::Tr<extern \"C\" fn(u32)>>::m",
            "demo::<demo::S<u8> as demo::Tr<extern \"C-unwind\" fn(u32)>>::m",
            "ABI mismatch on FnPtr impl pattern",
        ),
        (
            "demo::<impl<T> demo::Tr<fn(u32)> for demo::S<T>>::m",
            "demo::<demo::S<u8> as demo::Tr<fn(u32)>>::m",
            "demo::<demo::S<u8> as demo::Tr<fn(u32, u8)>>::m",
            "input arity mismatch on FnPtr impl pattern",
        ),
    ];

    for (cen, sel_ok, sel_bad, ctx) in cases {
        Receipt::from_json(&inst_receipt(cen, sel_ok, cen, &["u8"]))
            .unwrap_or_else(|err| panic!("{ctx} positive control failed: {err}"));
        expect_receipt_err(
            &inst_receipt(cen, sel_bad, cen, &["u8"]),
            "neither a selected census function",
            ctx,
        );
    }
}

#[test]
fn monomorphic_impl_header_const_array_and_fn_ptr_edges() {
    let cases = [
        ("true", "false", "ConstBool mismatch"),
        ("'a'", "'b'", "ConstChar mismatch"),
        ("-1", "1", "ConstInt sign mismatch"),
        ("[u8; N]", "[u8; M]", "ArrayLen param mismatch"),
        ("unsafe fn()", "fn()", "FnPtr unsafety mismatch"),
        ("extern \"C\" fn()", "fn()", "FnPtr ABI mismatch"),
        ("unsafe extern \"C\" fn(u32, ...)", "unsafe extern \"C\" fn(u32)", "FnPtr c_variadic"),
        ("fn(u8)", "fn(u8, u16)", "FnPtr input arity mismatch"),
    ];

    for (cen_arg, bad_arg, ctx) in cases {
        let cen = format!("demo::<impl demo::S<{cen_arg}>>::m");
        let sel_ok = format!("demo::<impl demo::S<{cen_arg}>>::m::<'_>");
        let sel_bad = format!("demo::<impl demo::S<{bad_arg}>>::m");
        Receipt::from_json(&inst_receipt(&cen, &sel_ok, &cen, &[]))
            .unwrap_or_else(|err| panic!("{ctx} positive control failed: {err}"));
        expect_receipt_err(
            &inst_receipt(&cen, &sel_bad, &cen, &[]),
            "neither a selected census function",
            ctx,
        );
    }
}

#[test]
fn cli_control_escape_and_baseline_from_json_edges() {
    let bin = env!("CARGO_BIN_EXE_cargo-anneal-obligations");

    let fmt_out = Command::new(bin)
        .args(["--format", "bad\u{1b}[31m", "--spec", "x.rs"])
        .output()
        .expect("spawn cargo-anneal-obligations for --format");
    assert_eq!(fmt_out.status.code(), Some(2));
    let fmt_err = String::from_utf8_lossy(&fmt_out.stderr);
    assert!(fmt_err.contains("unknown format `bad\\u{1b}[31m`"), "stderr: {fmt_err}");
    assert!(!fmt_err.contains('\u{1b}'), "raw ESC leaked in stderr: {fmt_err}");

    let io_out = Command::new(bin)
        .args(["--receipt", "/nonexistent/\u{1b}[31m.json"])
        .output()
        .expect("spawn cargo-anneal-obligations for --receipt");
    assert_eq!(io_out.status.code(), Some(2));
    let io_err = String::from_utf8_lossy(&io_out.stderr);
    assert!(io_err.contains("cannot read /nonexistent/\\u{1b}[31m.json"), "stderr: {io_err}");
    assert!(!io_err.contains('\u{1b}'), "raw ESC leaked in I/O stderr: {io_err}");

    let bad_baseline = json!({
        "schema": SCHEMA,
        "crate": null,
        "audit_assumptions": false,
        "items": [{ "id": "demo::f", "tier": "bad\u{1b}\u{202e}" }],
    });
    let err = Baseline::from_json(&bad_baseline).expect_err("invalid tier should fail");
    assert!(err.contains("unrecognized tier `bad\\u{1b}\\u{202e}`"), "err: {err}");
    assert!(!err.contains('\u{1b}') && !err.contains('\u{202e}'), "raw ctrl in err: {err}");
}
