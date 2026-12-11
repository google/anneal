// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering char-literal escapes, raw path segments, `extern`
//! ABI strings, `f16`/`f128`/`NonZero*`/array/integer arg parsing, and
//! module-scoped or stdlib trait/alias matching in `anneal-obligations`.

#![forbid(unsafe_code)]

use anneal_obligations::{build, Input, LabeledInput, Receipt, Request, SpecSource, ID_PREFIX};
use serde_json::{json, Value};

const ZERO_SHA256: &str = "0000000000000000000000000000000000000000000000000000000000000000";
const NO_MATCH_ERR: &str = "is neither a selected census function nor an instantiation";

fn build_receipt_json(
    crate_name: &str,
    req_path: &str,
    req_args: &[&str],
    census_path: &str,
    selected_path: &str,
    extra_census: Vec<Value>,
) -> Value {
    let census_kind =
        if census_path.contains("::") || census_path.starts_with('<') { "AssocFn" } else { "Fn" };
    let mut census = vec![json!({
        "def_id": 1,
        "path": census_path,
        "kind": census_kind,
        "has_body": true,
        "selected": false,
        "required": true,
    })];
    census.extend(extra_census);
    json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "experimental": false,
        "request_sha256": ZERO_SHA256,
        "spec_warnings": [],
        "correspondence_provenance": {"schema_version": 1},
        "scope": {
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": req_path, "args": req_args}],
        },
        "configuration": {"crate_name": crate_name},
        "census": census,
        "selected": [{"def_id": 1, "path": selected_path, "body_index": 0}],
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "axioms": ["Classical.choice"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true,
        },
    })
}

fn assert_receipt_outcome(label: &str, parsed: Result<Receipt, String>, expect_ok: bool) {
    if expect_ok {
        assert!(parsed.is_ok(), "case `{label}` failed: {parsed:?}");
    } else {
        let err = parsed.expect_err(&format!("case `{label}` unexpectedly succeeded"));
        assert!(err.contains(NO_MATCH_ERR), "case `{label}` wrong error: {err}");
    }
}

fn check_match(
    label: &str,
    req_path: &str,
    req_args: &[&str],
    census_path: &str,
    selected_path: &str,
    expect_ok: bool,
) {
    let json_val =
        build_receipt_json("demo", req_path, req_args, census_path, selected_path, Vec::new());
    assert_receipt_outcome(label, Receipt::from_json(&json_val), expect_ok);
}

fn check_crate_match(
    label: &str,
    crate_name: &str,
    req_arg: &str,
    extra_census: Vec<Value>,
    expect_ok: bool,
) {
    let json_val = build_receipt_json(crate_name, "f", &[req_arg], "f", "f::<u8>", extra_census);
    assert_receipt_outcome(label, Receipt::from_json(&json_val), expect_ok);
}

fn assert_arg_ok(label: &str, req_arg: &str, sel_arg: &str) {
    let sel_path = format!("f::<{sel_arg}>");
    check_match(label, "f", &[req_arg], "f", &sel_path, true);
}

fn assert_arg_err(label: &str, req_arg: &str, sel_arg: &str) {
    let sel_path = format!("f::<{sel_arg}>");
    check_match(label, "f", &[req_arg], "f", &sel_path, false);
}

fn assert_raw_path(label: &str, path: &str, expect_ok: bool) {
    check_match(label, path, &[], path, path, expect_ok);
}

#[test]
fn char_escape_decoding_and_rejections() {
    assert_arg_ok("char_lf", r"'\n'", r"'\u{a}'");
    assert_arg_ok("char_cr", r"'\r'", r"'\u{d}'");
    assert_arg_ok("char_tab", r"'\t'", r"'\u{9}'");
    assert_arg_ok("char_bslash", r"'\\'", r"'\u{5c}'");
    assert_arg_ok("char_squote", r"'\''", r"'\u{27}'");
    assert_arg_ok("char_dquote", r#"'\"'"#, r"'\u{22}'");
    assert_arg_ok("char_nul", r"'\0'", r"'\u{0}'");
    assert_arg_ok("char_x7f", r"'\x7f'", r"'\u{7f}'");
    assert_arg_ok("char_emoji", r"'\u{1f600}'", r"'\u{1F600}'");
    assert_arg_err("char_lf_vs_cr", r"'\n'", r"'\r'");
    assert_arg_err("char_empty", "''", "'a'");
    assert_arg_err("char_unescaped_quote", "'''", r"'\''");
    assert_arg_err("char_x80", r"'\x80'", r"'\u{80}'");
    assert_arg_err("char_u_no_brace", r"'\u1234'", "'a'");
    assert_arg_err("char_u_missing_open_brace", r"'\u1234}'", r"'\u{234}'");
    assert_arg_err("char_u_7digits", r"'\u{0012345}'", r"'\u{12345}'");
    assert_arg_err("char_u_nonhex", r"'\u{12g4}'", "'a'");
    assert_arg_err("char_u_empty", r"'\u{}'", "'a'");
    assert_arg_err("char_u_surrogate", r"'\u{d800}'", r"'\u{fffd}'");
    assert_arg_err("char_unknown_esc", r"'\q'", "'q'");
    assert_arg_err("char_unclosed_tail", "'ax", "'a'");
    assert_arg_err("char_two_chars", "'ab'", "'a'");
}

#[test]
fn raw_path_segments_impl_and_qualified_headers() {
    assert_raw_path("impl_header", "m::<impl Tr for S>::f", true);
    assert_raw_path("impl_char_gt_in_angle", "m::<impl Tr<'>'> for S>::f", true);
    assert_raw_path("qualified_as", "m::<S as Tr>::f", true);
    check_match(
        "impl_turbofish_method",
        "m::<impl Tr for S>::f",
        &["u8"],
        "m::<impl Tr for S>::f",
        "m::<impl Tr for S>::f::<u8>",
        true,
    );
    check_match(
        "qualified_turbofish_method",
        "m::<S as Tr>::f",
        &["u8"],
        "m::<S as Tr>::f",
        "m::<S as Tr>::f::<u8>",
        true,
    );
    assert_raw_path("leading_colons", "::foo::bar", false);
    assert_raw_path("trailing_colons", "foo::bar::", false);
    assert_raw_path("quad_colons", "a::::b", false);
    assert_raw_path("stray_gt", "foo>::bar", false);
}

#[test]
fn fn_ptr_abi_escapes_backtrack_and_variadics() {
    assert_arg_ok("abi_x43", r#"extern "\x43" fn()"#, r#"extern "C" fn()"#);
    assert_arg_ok("abi_u43", r#"extern "\u{43}" fn()"#, r#"extern "C" fn()"#);
    assert_arg_ok("abi_dash", r#"extern "C-unwind" fn(u8)"#, r#"extern "C-unwind" fn(u8)"#);
    assert_arg_ok("c_variadic_bare", "extern fn(u8, ...)", r#"extern "C" fn(u8, ...)"#);
    assert_arg_ok("for_path_backtrack", "crate::for::Item", "for::Item");
    assert_arg_ok("extern_path_backtrack", "crate::extern::Item", "extern::Item");
    assert_arg_err("variadic_rust_abi", "fn(u8, ...)", "fn(u8, ...)");
    assert_arg_err(
        "variadic_explicit_rust",
        r#"extern "Rust" fn(u8, ...)"#,
        r#"extern "Rust" fn(u8, ...)"#,
    );
    assert_arg_err(
        "variadic_trailing_arg",
        r#"extern "C" fn(u8, ..., u16)"#,
        r#"extern "C" fn(u8, u16, ...)"#,
    );
    assert_arg_err("abi_empty", r#"extern "" fn()"#, r#"extern "" fn()"#);
    assert_arg_err("abi_x80", r#"extern "\x80" fn()"#, r#"extern "C" fn()"#);
    assert_arg_err("abi_u_no_brace", r#"extern "\u943}" fn()"#, r#"extern "C" fn()"#);
    assert_arg_err("abi_u_empty", r#"extern "\u{}" fn()"#, r#"extern "C" fn()"#);
    assert_arg_err("abi_u_surrogate", r#"extern "\u{d800}" fn()"#, r#"extern "C" fn()"#);
    assert_arg_err("abi_esc_quote", r#"extern "\"" fn()"#, r#"extern "C" fn()"#);
    assert_arg_err("abi_esc_bslash", r#"extern "\\" fn()"#, r#"extern "C" fn()"#);
    assert_arg_err("abi_plus_invalid", r#"extern "C+1" fn()"#, r#"extern "C+1" fn()"#);
    assert_arg_err("abi_underscore_invalid", r#"extern "c_decl" fn()"#, r#"extern "c_decl" fn()"#);
    assert_arg_err("malformed_hrtb", "for<'a fn()", "fn()");
}

#[test]
fn primitives_nonzero_arrays_and_compiler_only_exprs() {
    assert_arg_ok("f16_prim", "f16", "f16");
    assert_arg_ok("f128_prim", "f128", "f128");
    assert_arg_err("f16_not_adt", "f16", "m::f16");
    assert_arg_err("f128_not_adt", "f128", "m::f128");
    struct NonZeroCase {
        req_alias: &'static str,
        prim_name: &'static str,
    }
    for case in [
        NonZeroCase { req_alias: "NonZeroI8", prim_name: "i8" },
        NonZeroCase { req_alias: "NonZeroI16", prim_name: "i16" },
        NonZeroCase { req_alias: "NonZeroI32", prim_name: "i32" },
        NonZeroCase { req_alias: "NonZeroI64", prim_name: "i64" },
        NonZeroCase { req_alias: "NonZeroI128", prim_name: "i128" },
        NonZeroCase { req_alias: "NonZeroIsize", prim_name: "isize" },
        NonZeroCase { req_alias: "NonZeroU16", prim_name: "u16" },
        NonZeroCase { req_alias: "NonZeroU32", prim_name: "u32" },
        NonZeroCase { req_alias: "std::num::NonZeroU64", prim_name: "u64" },
        NonZeroCase { req_alias: "NonZeroU128", prim_name: "u128" },
        NonZeroCase { req_alias: "NonZeroUsize", prim_name: "usize" },
    ] {
        let canonical_nonzero = format!("core::num::NonZero<{}>", case.prim_name);
        assert_arg_ok(case.req_alias, case.req_alias, &canonical_nonzero);
    }
    assert_arg_err("leading_colon_nonzero", "::NonZeroU8", "core::num::NonZero<u8>");

    assert_arg_ok("array_compiler_suffix", "[u8; 4]", "[u8; 4u8]");
    assert_arg_err("array_request_suffix_refused", "[u8; 4u8]", "[u8; 4]");
    assert_arg_ok("array_compiler_expr", "[u8; 3]", "[u8; {1 + 2}]");
    assert_arg_err("array_request_expr_refused", "[u8; {1 + 2}]", "[u8; 3]");
    assert_raw_path("array_const_param_sel", "m::<[u8; N]>::f", true);

    assert_arg_ok("neg_zero_norm", "-0", "0");
    assert_arg_err("neg_nonzero_distinct", "-1", "1");
    assert_arg_ok("bin_lit_underscore", "0b1010_0101", "165");
    assert_arg_ok("oct_lit_underscore", "0o7_7", "63");
    assert_arg_err("empty_bin_lit", "0b", "0");
    assert_arg_err("bad_uint_suffix", "4u9", "4");

    assert_arg_ok(
        "compiler_only_nested_expr",
        "0",
        "{ foo::<u8, fn(i32) -> (u8, [u16; 2], '>')>() }",
    );
    assert_arg_err("compiler_only_unbalanced", "0", "{ foo::<u8>( }");
}

#[test]
fn ty_aliases_stdlib_adts_and_module_prefix_recursion() {
    let census_item = |kind: &str, path: &str| {
        json!({
            "kind": kind,
            "path": path,
            "has_body": false,
            "selected": false,
        })
    };
    let std_alias = census_item("TyAlias", "std::vec::FakeAlias");
    let stripped_std_alias = census_item("TyAlias", "vec::FakeAlias");
    let local_alias = census_item("TyAlias", "LocalAlias");
    let concrete_other = census_item("Struct", "OtherConcrete");
    check_crate_match(
        "std_alias_ignored_in_demo",
        "demo",
        "std::vec::FakeAlias",
        vec![std_alias],
        false,
    );
    check_crate_match(
        "std_alias_allowed_in_std",
        "std",
        "std::vec::FakeAlias",
        vec![stripped_std_alias],
        true,
    );
    check_crate_match(
        "local_alias_allowed_in_demo",
        "demo",
        "demo::LocalAlias",
        vec![local_alias, concrete_other],
        true,
    );

    assert_arg_ok("alloc_to_std_adt", "alloc::vec::Vec<u8>", "std::vec::Vec<u8>");
    assert_arg_ok("std_to_alloc_adt", "std::vec::Vec<u8>", "alloc::vec::Vec<u8>");
    assert_arg_err("other_to_alloc_adt", "other::vec::Vec<u8>", "alloc::vec::Vec<u8>");

    struct PrefixCase {
        label: &'static str,
        sel_self: &'static str,
        expect_ok: bool,
    }
    let blanket_census = "m::<impl Tr for T>::g";
    for case in [
        PrefixCase { label: "prefix_tuple", sel_self: "(u8, m::Item)", expect_ok: true },
        PrefixCase { label: "prefix_array", sel_self: "[m::Item; 2]", expect_ok: true },
        PrefixCase { label: "prefix_slice", sel_self: "[m::Item]", expect_ok: true },
        PrefixCase { label: "prefix_ref", sel_self: "&m::Item", expect_ok: true },
        PrefixCase { label: "prefix_raw_ptr", sel_self: "*const m::Item", expect_ok: true },
        PrefixCase { label: "prefix_fn_input", sel_self: "fn(m::Item) -> u8", expect_ok: true },
        PrefixCase { label: "prefix_fn_output", sel_self: "fn(u8) -> m::Item", expect_ok: true },
        PrefixCase { label: "prefix_adt_arg", sel_self: "Wrap<m::Item>", expect_ok: true },
        PrefixCase { label: "prefix_wrong_mod", sel_self: "other::Item", expect_ok: false },
        PrefixCase { label: "prefix_leading_colon", sel_self: "::m::Item", expect_ok: false },
        PrefixCase { label: "prefix_exact_mod_only", sel_self: "m", expect_ok: false },
    ] {
        let sel_path = format!("<{} as Tr>::g", case.sel_self);
        check_match(
            case.label,
            blanket_census,
            &[case.sel_self],
            blanket_census,
            &sel_path,
            case.expect_ok,
        );
    }

    check_match(
        "alloc_std_trait_base_ok",
        "Borrow::m",
        &["u8", "u8"],
        "<S as alloc::borrow::Borrow<u8>>::m",
        "<u8 as std::borrow::Borrow<u8>>::m",
        true,
    );
    check_match(
        "alloc_core_trait_base_rejected",
        "Borrow::m",
        &["u8", "u8"],
        "<S as alloc::borrow::Borrow<u8>>::m",
        "<u8 as core::borrow::Borrow<u8>>::m",
        false,
    );
}

#[test]
fn ledger_build_tracks_trait_bound_request_contract() {
    let census = "m::<impl std::fmt::Display for T>::fmt";
    let selected = "<m::Msg as alloc::fmt::Display>::fmt";
    let receipt_val = build_receipt_json("demo", census, &["m::Msg"], census, selected, Vec::new());
    let request_val = json!({
        "schema_version": 1,
        "compilation": {"crate_name": "demo"},
        "scope": {
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": census, "args": ["m::Msg"]}],
        },
    });
    let receipt = Receipt::from_json(&receipt_val).unwrap();
    let request = Request::from_json(&request_val).unwrap();
    let inputs = [
        LabeledInput { label: "r.json".into(), input: Input::Receipt(receipt) },
        LabeledInput { label: "req.json".into(), input: Input::Request(request) },
    ];
    let ledger = build(&inputs, Some("demo"), false).unwrap();
    let key = format!("{ID_PREFIX}{selected}");
    assert!(ledger.items[&key].contracts.contains("request:req.json"));
    assert_eq!(SpecSource::targets([census]).target_paths(), &[census]);
}
