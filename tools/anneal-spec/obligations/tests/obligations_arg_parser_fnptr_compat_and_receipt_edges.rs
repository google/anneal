// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_obligations` ABI escape parsing, compiler-only
//! expression nesting, local ADT path compatibility, `impl` pattern
//! unification (`ConstBool`, `ConstChar`, `ConstInt`, `ArrayLen::Param`,
//! outer ADT, and extra selected args), monomorphic segment-kind matching,
//! inherent method `self_ty` equality, request canonicalization, and receipt
//! scope/envelope parsing.

#![forbid(unsafe_code)]

use anneal_obligations::{Discharge, Receipt, Request, ScopeKind};
use serde_json::{json, Value};

const ZERO_SHA256: &str = "0000000000000000000000000000000000000000000000000000000000000000";

fn complete_request(scope: Value) -> Value {
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "/src", "crate_root": "src/lib.rs",
            "crate_name": "demo", "source_files": ["src/lib.rs"],
        },
        "scope": scope,
        "proof": {"source_root": "/src", "sources": []},
    })
}

fn base_receipt(scope: Value, census: Value, selected: Value, envelope: Option<Value>) -> Value {
    let canonical_root = if envelope.is_some() {
        "Trusted.Framework.UnitMirEnvelopeTheorem"
    } else {
        "Trusted.MirSemantics.UnitTheorem"
    };
    let mut audit = json!({
        "canonicalRoot": canonical_root, "axioms": ["propext"],
        "sorryDeclarations": [], "replay": true, "exactType": true,
    });
    if let Some(env) = envelope {
        let obj = audit.as_object_mut().unwrap();
        obj.insert("specificationEnvelope".into(), env);
        obj.insert("mirProfileVersion".into(), json!(1));
    }
    let mut doc = json!({
        "schema_version": 3, "status": "selected_unit_verified", "taint_reasons": [],
        "experimental": false, "spec_warnings": [], "scope": scope,
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": census, "selected": selected, "audit": audit,
    });
    if envelope_present(&doc) {
        doc.as_object_mut().unwrap().insert("spec_closure_sha256".into(), json!(ZERO_SHA256));
    }
    doc
}

fn envelope_present(doc: &Value) -> bool {
    doc["audit"].get("specificationEnvelope").is_some()
}

fn inst_receipt(
    extra: &[Value],
    cen_path: &str,
    kind: &str,
    inst_args: &[&str],
    sel_path: &str,
) -> Result<Receipt, String> {
    let mut census = extra.to_vec();
    census.push(json!({
        "def_id": 1, "path": cen_path, "kind": kind,
        "has_body": true, "selected": false, "required": false,
    }));
    let scope = json!({
        "kind": "selected_unit", "roots": [],
        "instantiations": [{"path": cen_path, "args": inst_args}],
    });
    let selected = json!([{"def_id": 1, "path": sel_path, "body_index": 0}]);
    Receipt::from_json(&base_receipt(scope, Value::Array(census), selected, None))
}

#[test]
fn request_abi_escapes_stub_sha256_and_instantiation_arg_types() {
    // Valid `\u{43}` ABI escape succeeds while `\u043}` (missing `{`) fails.
    assert!(inst_receipt(
        &[],
        "demo::f",
        "Fn",
        &["extern \"\\u{43}\" fn()"],
        "demo::f::<extern \"C\" fn()>",
    )
    .is_ok());
    assert!(inst_receipt(
        &[],
        "demo::f",
        "Fn",
        &["extern \"\\u043}\" fn()"],
        "demo::f::<extern \"C\" fn()>",
    )
    .is_err());

    // Minimal stubs omitting `proof` or compilation keys return `None`.
    let no_proof = json!({
        "schema_version": 1,
        "compilation": {"crate_name": "demo"},
        "scope": {"kind": "crate"},
    });
    let stub_req = Request::from_json(&no_proof).unwrap();
    assert_eq!(stub_req.crate_name.as_deref(), Some("demo"));
    assert_eq!(stub_req.scope_kind, ScopeKind::Crate);
    assert_eq!(stub_req.request_sha256, None);

    let partial_comp = json!({
        "schema_version": 1,
        "compilation": {"crate_name": "demo"},
        "scope": {"kind": "crate"},
        "proof": {"source_root": "/src", "sources": []},
    });
    assert_eq!(Request::from_json(&partial_comp).unwrap().request_sha256, None);

    // Non-string `/scope/instantiations/0/args` and unknown fields fail closed.
    let bad_args = complete_request(json!({
        "kind": "selected_unit", "roots": [],
        "instantiations": [{"path": "demo::f", "args": [123]}],
    }));
    let err = Request::from_json(&bad_args).unwrap_err();
    assert!(err.contains("must be an array of strings"), "got {err}");

    let extra_inst_key = complete_request(json!({
        "kind": "selected_unit", "roots": [],
        "instantiations": [{"path": "demo::f", "args": ["u8"], "extra": true}],
    }));
    let inst_err = Request::from_json(&extra_inst_key).unwrap_err();
    assert!(inst_err.contains("unknown field `/scope/instantiations/0/extra`"), "got {inst_err}");

    let extra_scope_key = complete_request(json!({
        "kind": "selected_unit", "roots": ["demo::f"], "extra": 1,
    }));
    let scope_err = Request::from_json(&extra_scope_key).unwrap_err();
    assert!(scope_err.contains("unknown field `/scope/extra`"), "got {scope_err}");
}

#[test]
fn compiler_only_const_expr_parens_brackets_and_receipt_scope_envelope() {
    let census = json!([{
        "def_id": 1, "path": "demo::f", "kind": "Fn",
        "has_body": true, "selected": false, "required": false,
    }]);
    let scope = json!({
        "kind": "selected_unit", "roots": [],
        "instantiations": [{"path": "demo::f", "args": ["1usize"]}],
    });

    // Nested parentheses and brackets inside compiler-only `{...}` expressions.
    for sel_path in ["demo::f::<{((1))}>", "demo::f::<{[[1][0][0]]}>"] {
        let selected = json!([{"def_id": 1, "path": sel_path, "body_index": 0}]);
        let res = Receipt::from_json(&base_receipt(scope.clone(), census.clone(), selected, None));
        assert!(res.is_ok(), "expected `{sel_path}` to parse: {res:?}");
    }

    // Unrecognized `/scope/kind` fails even under `selected_unit_verified`.
    let bad_scope = json!({"kind": "unknown_kind", "roots": ["demo::g"]});
    let sel_census = json!([{
        "def_id": 1, "path": "demo::g", "kind": "Fn",
        "has_body": true, "selected": true, "required": true,
    }]);
    let sel = json!([{"def_id": 1, "path": "demo::g", "body_index": 0}]);
    let scope_err =
        Receipt::from_json(&base_receipt(bad_scope, sel_census.clone(), sel.clone(), None))
            .unwrap_err();
    assert!(scope_err.contains("unrecognized receipt scope kind"), "got {scope_err}");

    // `specificationEnvelope.gaps` `"rawLegacySpec"` -> `"raw_legacy_spec"`.
    let good_scope = json!({"kind": "selected_unit", "roots": ["demo::g"]});
    let raw_env = json!({"stubs": [], "entries": [], "refutations": [], "gaps": ["rawLegacySpec"]});
    let with_raw = Receipt::from_json(&base_receipt(
        good_scope.clone(),
        sel_census.clone(),
        sel.clone(),
        Some(raw_env),
    ))
    .unwrap();
    match with_raw.discharge {
        Some(Discharge::Proven(conds)) => assert!(conds.contains("raw_legacy_spec"), "{conds:?}"),
        other => panic!("unexpected discharge: {other:?}"),
    }

    let clean_env = json!({"stubs": [], "entries": [], "refutations": [], "gaps": []});
    let without_raw =
        Receipt::from_json(&base_receipt(good_scope, sel_census, sel, Some(clean_env))).unwrap();
    match without_raw.discharge {
        Some(Discharge::Proven(conds)) => assert!(!conds.contains("raw_legacy_spec"), "{conds:?}"),
        other => panic!("unexpected discharge: {other:?}"),
    }
}

#[test]
fn unify_impl_pattern_const_array_outer_adt_and_local_compat_edges() {
    // Distinct local ADTs sharing first and leaf segments (`a::x::Item` vs
    // `a::y::Item`) must not match when `a::x::Item` is a census ADT.
    let adts = [
        json!({"path": "a::x::Item", "kind": "Struct", "has_body": false, "selected": false}),
        json!({"path": "a::y::Item", "kind": "Struct", "has_body": false, "selected": false}),
    ];
    let ok = inst_receipt(&adts, "demo::f", "Fn", &["a::x::Item"], "demo::f::<a::x::Item>");
    let bad = inst_receipt(&adts, "demo::f", "Fn", &["a::x::Item"], "demo::f::<a::y::Item>");
    assert!(ok.is_ok() && bad.is_err());

    // `unify_impl_pattern` positive controls and targeted negative rows.
    let cases = [
        ("<impl Wrap<T, true>>::m", "<impl Wrap<u8, true>>::m", true),
        ("<impl Wrap<T, true>>::m", "<impl Wrap<u8, false>>::m", false),
        ("<impl Wrap<T, 'a'>>::m", "<impl Wrap<u8, 'a'>>::m", true),
        ("<impl Wrap<T, 'a'>>::m", "<impl Wrap<u8, 'b'>>::m", false),
        ("<impl Wrap<T, -1>>::m", "<impl Wrap<u8, -1>>::m", true),
        ("<impl Wrap<T, -1>>::m", "<impl Wrap<u8, 1>>::m", false),
        ("<impl Wrap<T, -1>>::m", "<impl Wrap<u8, -2>>::m", false),
        ("<impl [T; N]>::m", "<impl [u8; N]>::m", true),
        ("<impl [T; N]>::m", "<impl [u8; M]>::m", false),
        ("<impl Wrap<T, Outer<u8>>>::m", "<impl Wrap<u8, Outer<u8>>>::m", true),
        ("<impl Wrap<T, Outer<u8>>>::m", "<impl Wrap<u8, Other<u8>>>::m", false),
        ("<impl Wrap<T, Boxed<u8>>>::m", "<impl Wrap<u8, Boxed<u8>>>::m", true),
        ("<impl Wrap<T, Boxed<u8>>>::m", "<impl Wrap<u8, Boxed<u8, u16>>>::m", false),
    ];
    for (cen, sel, expect_ok) in cases {
        let got = inst_receipt(&[], cen, "AssocFn", &["u8"], sel);
        assert_eq!(got.is_ok(), expect_ok, "cen={cen} sel={sel}: {got:?}");
    }
}

#[test]
fn same_monomorphic_def_kind_and_inherent_method_self_eq_edges() {
    // `same_monomorphic_def` must reject segment-kind mismatch (`ImplInherent`
    // vs `QualifiedAs`).
    assert!(inst_receipt(&[], "<impl Wrap>::m", "AssocFn", &[], "<impl Wrap>::m").is_ok());
    assert!(inst_receipt(&[], "<impl Wrap>::m", "AssocFn", &[], "<Wrap as Tr>::m").is_err());

    // `direct_args_match_segments` enforces `monomorphic_arg_eq` on the
    // enclosing `ImplInherent` self type for method-only generic calls.
    let inh_ok = inst_receipt(&[], "<impl Wrap>::m", "AssocFn", &["u8"], "<impl Wrap>::m::<u8>");
    let inh_bad = inst_receipt(&[], "<impl Wrap>::m", "AssocFn", &["u8"], "<impl Other>::m::<u8>");
    assert!(inh_ok.is_ok() && inh_bad.is_err());
}
