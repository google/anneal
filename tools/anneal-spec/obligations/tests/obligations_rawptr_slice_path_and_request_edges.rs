// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_obligations`: blanket `impl` unification for
//! raw pointers and slices, `direct_args_match_segments` header-kind checks,
//! `path_parse` delimiter and header rejections, unquoted `extern` ABIs,
//! `Request::parse` scope-kind validation, and canonical request hashing.

#![forbid(unsafe_code)]

use anneal_obligations::{build, Input, LabeledInput, Receipt, Request};
use serde_json::{json, Value};

const UNMATCHED: &str = "neither a selected census function nor an instantiation";

fn receipt_val(kind: &str, cen: &str, sel: &str, inst: &str, args: &[&str]) -> Value {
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
            "def_id": 1, "path": cen, "kind": kind, "has_body": true,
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

fn req_inst(path: &str, args: &[&str]) -> Request {
    let val = json!({
        "schema_version": 1,
        "compilation": {"crate_name": "demo"},
        "scope": {
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": path, "args": args}],
        },
    });
    Request::from_json(&val).expect("valid request")
}

fn full_request(insts: Value, scope_kind: &str) -> Value {
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "/tmp/src",
            "crate_root": "/tmp/src/lib.rs",
            "crate_name": "demo",
            "source_files": ["src/lib.rs"],
        },
        "scope": {
            "kind": scope_kind,
            "roots": [],
            "instantiations": insts,
        },
        "proof": {
            "source_root": "/tmp/proof",
            "sources": [{"module": "Proof", "path": "Proof.lean", "role": "proof"}],
        },
    })
}

#[test]
fn unify_raw_ptr_slice_and_segments_impl_mismatch_edges() {
    for (cen, sel, args) in [
        ("<impl Tr for *const T>::f", "<*const u8 as Tr>::f", &["u8"][..]),
        ("<impl Tr for &T>::f", "<&u8 as Tr>::f", &["u8"][..]),
        ("<impl Tr for [T]>::f", "<[u8] as Tr>::f", &["u8"][..]),
        ("<impl Tr for ([T; N], [T; N])>::f", "<([u8; 4], [u8; 4]) as Tr>::f", &["u8", "4"][..]),
        ("<impl Tr for (T, T)>::f", "<(u8, u8) as Tr>::f", &["u8"][..]),
        ("demo::g", "demo::g::<-0>", &["0"][..]),
        ("demo::h", "demo::h::<[u8]>", &["[u8]"][..]),
        ("demo::h", "demo::h::<*const u8>", &["*const u8"][..]),
    ] {
        let kind = if cen.starts_with('<') { "AssocFn" } else { "Fn" };
        let rec = Receipt::from_json(&receipt_val(kind, cen, sel, cen, args))
            .unwrap_or_else(|e| panic!("expected `{sel}` to match `{cen}`: {e}"));
        let req = req_inst(cen, args);
        let ledger = build(
            &[
                LabeledInput { label: "r.json".into(), input: Input::Receipt(rec) },
                LabeledInput { label: "q.json".into(), input: Input::Request(req) },
            ],
            None,
            false,
        )
        .unwrap();
        let id = format!("rust-path-v1::{sel}");
        assert!(ledger.items[&id].contracts.contains("request:q.json"), "item `{id}` unbound");
    }

    for (cen, sel, args, label) in [
        ("<impl Tr for *const T>::f", "<*mut u8 as Tr>::f", &["u8"][..], "*const vs *mut"),
        ("<impl Tr for *const T>::f", "<*const bool as Tr>::f", &["u8"][..], "*const T mismatch"),
        ("<impl Tr for &T>::f", "<&mut u8 as Tr>::f", &["u8"][..], "&T vs &mut"),
        ("<impl Tr for [T]>::f", "<[bool] as Tr>::f", &["u8"][..], "[T] mismatch"),
        (
            "<impl Tr for ([T; N], [T; N])>::f",
            "<([u8; 4], [u8; 5]) as Tr>::f",
            &["u8", "4"][..],
            "repeated N mismatch",
        ),
        ("<impl Tr for (T, T)>::f", "<(u8, bool) as Tr>::f", &["u8"][..], "(T, T) mismatch"),
        ("<impl Tr for (T, U)>::f", "<(u8,) as Tr>::f", &["u8", "bool"][..], "tuple len mismatch"),
        ("<impl Tr for Foo>::m", "<Foo as Tr>::m::<u8>", &["u8"][..], "ImplTrait vs QualifiedAs"),
        ("demo::h", "demo::h::<[bool]>", &["[u8]"][..], "compat [u8] vs [bool]"),
        ("demo::h", "demo::h::<*mut u8>", &["*const u8"][..], "compat *const vs *mut"),
    ] {
        let kind = if cen.starts_with('<') { "AssocFn" } else { "Fn" };
        let err = Receipt::from_json(&receipt_val(kind, cen, sel, cen, args)).expect_err(label);
        assert!(err.contains(UNMATCHED), "{label}: {err}");
    }
}

#[test]
fn path_parse_malformed_segments_headers_and_fn_ptr_unquoted_abi_edges() {
    for bad in [
        "<impl Foox::m",
        "<Foo as Tr>extra::m",
        "<impl  for Foo>::f",
        "<impl Tr for >::f",
        "< as Tr>::f",
        "<Foo as >::f",
        "a:b<u8>::f",
        "a>b<u8>::f",
        "a:b::f",
        "a>b::f",
        "<Foo as <impl Tr for Bar>>::f",
        "<Foo as Bar::<impl Tr for Baz>>::f",
        "<impl Tr for Foo>",
        "::foo",
        "a::::b",
        "foo::",
    ] {
        let err = Receipt::from_json(&receipt_val("AssocFn", bad, bad, bad, &[]))
            .expect_err(&format!("expected malformed path `{bad}` to fail"));
        assert!(err.contains(UNMATCHED), "path `{bad}`: {err}");
    }
    let empty_err = Receipt::from_json(&receipt_val("Fn", "", "", "demo::f", &[]))
        .expect_err("empty census/selected path must fail");
    assert!(empty_err.contains(UNMATCHED), "empty path: {empty_err}");

    let abi_err = Receipt::from_json(&receipt_val(
        "Fn",
        "demo::f",
        "demo::f::<extern \"C\" fn()>",
        "demo::f",
        &["extern C fn()"],
    ))
    .expect_err("unquoted extern C fn() must fail");
    assert!(abi_err.contains(UNMATCHED), "unquoted abi: {abi_err}");

    let ok_rec = Receipt::from_json(&receipt_val(
        "Fn",
        "demo::f",
        "demo::f::<extern \"C\" fn()>",
        "demo::f",
        &["extern \"C\" fn()"],
    ))
    .unwrap();
    let bad_req = req_inst("demo::f", &["extern C fn()"]);
    let ledger = build(
        &[
            LabeledInput { label: "r.json".into(), input: Input::Receipt(ok_rec) },
            LabeledInput { label: "q.json".into(), input: Input::Request(bad_req) },
        ],
        None,
        false,
    )
    .unwrap();
    assert!(!ledger.items["rust-path-v1::demo::f::<extern \"C\" fn()>"]
        .contracts
        .contains("request:q.json"));
}

#[test]
fn request_parse_scope_kind_minimal_stub_and_canonical_sha256_edges() {
    let bad_kind = full_request(json!([]), "bogus");
    let err_kind = Request::from_json(&bad_kind).expect_err("bogus scope kind");
    assert!(err_kind.contains("unrecognized request scope kind"), "unexpected error: {err_kind}");

    let minimal = Request::from_json(&json!({
        "schema_version": 1,
        "compilation": {"crate_name": "demo"},
        "scope": {"kind": "selected_unit", "roots": ["f"]},
        "proof": {"source_root": "/tmp", "sources": []},
    }))
    .expect("minimal stub without source_root must parse");
    assert_eq!(minimal.request_sha256, None);

    let r1 = Request::from_json(&full_request(
        json!([
            {"path": "demo::b", "args": ["u8"]},
            {"path": "demo::a", "args": ["u16"]},
            {"path": "demo::b", "args": ["u8"]},
        ]),
        "selected_unit",
    ))
    .expect("canonical request 1");
    let r2 = Request::from_json(&full_request(
        json!([
            {"path": "demo::a", "args": ["u16"]},
            {"path": "demo::b", "args": ["u8"]},
        ]),
        "selected_unit",
    ))
    .expect("canonical request 2");
    assert!(r1.request_sha256.is_some());
    assert_eq!(r1.request_sha256, r2.request_sha256);
}
