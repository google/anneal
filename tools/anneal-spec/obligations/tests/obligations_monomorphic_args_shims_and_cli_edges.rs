// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for monomorphic def/arg equivalence, TCB shims and relation
//! conditions, crate unification, canonical request validation, and CLI errors.

use std::{collections::BTreeSet, process::Command};

use anneal_obligations::{build, escape_controls, Input, LabeledInput, Receipt, Request, Tier};
use serde_json::{json, Value};

fn base_receipt(crate_name: &str, census: Value, selected: Value, insts: Value) -> Value {
    json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "configuration": { "crate_name": crate_name },
        "scope": { "kind": "selected_unit", "roots": [], "instantiations": insts },
        "census": census,
        "selected": selected,
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "axioms": [],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true
        },
        "experimental": false,
        "spec_warnings": [],
        "correspondence_provenance": {}
    })
}

fn merge_json(dst: &mut Value, patch: &Value) {
    if let Some(dst_map) = dst.as_object_mut() {
        if let Some(src_map) = patch.as_object() {
            for (k, v) in src_map {
                dst_map.insert(k.clone(), v.clone());
            }
        }
    }
}

fn base_request(comp_extra: Value, proof_extra: Value) -> Value {
    let mut comp = json!({
        "source_root": "/src",
        "crate_root": "/src/lib.rs",
        "crate_name": "demo",
        "source_files": ["src/lib.rs"]
    });
    merge_json(&mut comp, &comp_extra);
    let mut proof = json!({ "source_root": "/proof", "sources": [] });
    merge_json(&mut proof, &proof_extra);
    json!({
        "schema_version": 1,
        "compilation": comp,
        "scope": { "kind": "selected_unit", "roots": ["f"], "instantiations": [] },
        "proof": proof
    })
}

fn census_item(def_id: u64, path: &str, kind: &str) -> Value {
    json!({
        "def_id": def_id, "path": path, "kind": kind, "has_body": true, "selected": false
    })
}

#[test]
fn monomorphic_arg_eq_paths_and_same_monomorphic_def_edges() {
    let c_complex = "<impl (String, &[String], [String; 2], [u8; N], &mut [u8; N + 1], \
        *const Option<Ordering>, unsafe extern \"C\" fn(String, ...) -> Infallible)>::m";
    let s_complex = "<impl (alloc::string::String, &[alloc::string::String], \
        [alloc::string::String; 2], [u8; N], &mut [u8; N + 1], \
        *const core::option::Option<core::cmp::Ordering>, \
        unsafe extern \"C\" fn(alloc::string::String, ...) -> core::convert::Infallible)>::m::<'_>";
    let c_consts = "<impl core::num::Wrap<true, 'a', -7>>::k";
    let s_consts = "<impl core::num::sub::Wrap<true, 'a', -7>>::k";
    let c_std = "<impl std::fmt::Formatter>::fmt";
    let s_std = "<impl core::fmt::Formatter>::fmt";
    let c_trait = "<String as core::convert::From<String>>::from";
    let s_trait = "<alloc::string::String as core::convert::From<alloc::string::String>>::from";
    let c_qual = "<String as core::ops::Deref>::deref";
    let s_qual = "<alloc::string::String as core::ops::deref::Deref>::deref";
    let c_impl_trait = "<impl core::ops::Deref for String>::deref";
    let s_impl_trait = "<impl core::ops::deref::Deref for alloc::string::String>::deref";

    let census = json!([
        census_item(1, c_complex, "AssocFn"),
        census_item(2, c_consts, "AssocFn"),
        census_item(3, c_std, "AssocFn"),
        census_item(4, c_trait, "AssocFn"),
        census_item(5, c_qual, "AssocFn"),
        census_item(6, "g", "Fn"),
        census_item(7, c_impl_trait, "AssocFn"),
    ]);
    let insts = json!([
        { "path": c_complex, "args": ["'_"] },
        { "path": c_consts, "args": [] },
        { "path": c_std, "args": [] },
        { "path": c_trait, "args": [] },
        { "path": c_qual, "args": [] },
        { "path": "g", "args": ["u8"] },
        { "path": c_impl_trait, "args": [] },
    ]);
    let selected = json!([
        { "def_id": 1, "path": s_complex },
        { "def_id": 2, "path": s_consts },
        { "def_id": 3, "path": s_std },
        { "def_id": 4, "path": s_trait },
        { "def_id": 5, "path": s_qual },
        { "def_id": 6, "path": "g::<u8>" },
        { "def_id": 7, "path": s_impl_trait },
    ]);
    let parsed = Receipt::from_json(&base_receipt("demo", census, selected, insts))
        .expect("monomorphic receipt should parse");
    // Equivalent monomorphic forms normalize to `census_path`.
    assert!(parsed.selected.contains(c_complex));
    assert!(parsed.selected.contains(c_consts));
    assert!(parsed.selected.contains(c_std));
    assert!(parsed.selected.contains(c_trait));
    assert!(parsed.selected.contains(c_qual));
    assert!(parsed.selected.contains(c_impl_trait));
    // Type-instantiated generic stays at its `selected_path`.
    assert!(parsed.selected.contains("g::<u8>"));
    assert!(!parsed.selected.contains("g"));
}

#[test]
fn tier_is_proven_unify_crate_shims_and_model_relation_edges() {
    assert!(!Tier::Uncontracted.is_proven() && !Tier::Deferred.is_proven());
    assert!(!Tier::Assumed.is_proven() && !Tier::EnvelopeMinted.is_proven());
    assert!(Tier::ProvenConditional.is_proven() && Tier::ProvenClosed.is_proven());

    let mut rec_val = base_receipt(
        "crate_a",
        json!([
            { "def_id": 1, "path": "f", "kind": "Fn", "has_body": true, "selected": true }
        ]),
        json!([{ "def_id": 1, "path": "f" }]),
        json!([]),
    );
    rec_val["scope"]["roots"] = json!(["f"]);
    rec_val["tcb_shims"] = json!([
        { "id": "ok_shim", "status": "proved" },
        { "id": "axiomatic_shim", "status": "assumed" }
    ]);
    rec_val["model_system_relation"] = json!({ "kind": "none" });
    rec_val["correspondence_provenance"]["tcb_shims"] =
        json!([{ "id": "corr_shim", "status": "waived" }]);

    let parsed = Receipt::from_json(&rec_val).expect("receipt with shims/relation parses");
    let ledger = build(
        &[LabeledInput { label: "r1".into(), input: Input::Receipt(parsed.clone()) }],
        None,
        false,
    )
    .expect("single-crate build succeeds");
    let entry = &ledger.items["rust-path-v1::f"];
    assert_eq!(entry.tier, Tier::ProvenConditional);
    assert_eq!(
        entry.conditions,
        BTreeSet::from([
            "correspondence_tcb_shim:waived:corr_shim".to_owned(),
            "model_system_relation:none".to_owned(),
            "selected_unit_scope".to_owned(),
            "tcb_shim:assumed:axiomatic_shim".to_owned(),
        ])
    );

    // Mismatched crate name fails unification against CLI flag and request.
    let err_flag = build(
        &[LabeledInput { label: "r1".into(), input: Input::Receipt(parsed.clone()) }],
        Some("crate_b"),
        false,
    )
    .unwrap_err();
    assert!(err_flag.contains("is for crate `crate_a`, but the ledger is for crate `crate_b`"));

    let mut req_b = base_request(json!({}), json!({}));
    req_b["compilation"]["crate_name"] = json!("crate_b");
    let parsed_req_b = Request::from_json(&req_b).expect("req_b parses");
    let err_req = build(
        &[
            LabeledInput { label: "r1".into(), input: Input::Receipt(parsed) },
            LabeledInput { label: "q1".into(), input: Input::Request(parsed_req_b) },
        ],
        None,
        false,
    )
    .unwrap_err();
    assert!(err_req.contains("is for crate `crate_b`"));

    // Malformed `tcb_shims` and `model_system_relation` fail closed.
    for (patch, needle) in [
        (json!({ "tcb_shims": "bad" }), "/tcb_shims must be an array"),
        (json!({ "tcb_shims": [1] }), "/tcb_shims/0 must be an object"),
        (json!({ "model_system_relation": 1 }), "/model_system_relation must be an object"),
    ] {
        let mut bad = rec_val.clone();
        merge_json(&mut bad, &patch);
        let err = Receipt::from_json(&bad).unwrap_err();
        assert!(err.contains(needle), "expected {needle:?} in {err}");
    }
}

#[test]
fn request_canonical_hashing_and_schema_error_edges() {
    // Empty `env`/`sources` vs populated `env`/`sources` hash differently.
    let empty_req = Request::from_json(&base_request(json!({}), json!({}))).unwrap();
    let rich_req = Request::from_json(&base_request(
        json!({ "env": { "CARGO_PKG": "demo" }, "stdlib_crate": "core" }),
        json!({
            "specification_module": "Spec",
            "theorem_module": "Proof",
            "spec_closure": "spec-surface.golden.json",
            "sources": [{ "module": "Spec", "path": "Spec.lean", "role": "specification" }]
        }),
    ))
    .unwrap();
    assert_eq!(
        empty_req.request_sha256.as_deref(),
        Some("8a1833af7c4d71a986a0ed934ffe03418a7e09ff730f6630f8a98fd8ea8f8002")
    );
    assert_eq!(
        rich_req.request_sha256.as_deref(),
        Some("adc97d81750ce3cc5dabec1ca9155e6fd77291173e89ce8fa58c4965f498f1d9")
    );
    assert_ne!(empty_req.request_sha256, rich_req.request_sha256);
    assert_eq!(escape_controls("a\nb"), "a\\nb");

    // Verify canonical hash binds both receipt and request via `build()`.
    let mut rec = base_receipt(
        "demo",
        json!([{ "def_id": 1, "path": "f", "kind": "Fn", "has_body": true, "selected": true }]),
        json!([{ "def_id": 1, "path": "f" }]),
        json!([]),
    );
    rec["scope"]["roots"] = json!(["f"]);
    rec["request_sha256"] = json!(rich_req.request_sha256.clone().unwrap());
    let bound = build(
        &[
            LabeledInput {
                label: "r".into(),
                input: Input::Receipt(Receipt::from_json(&rec).unwrap()),
            },
            LabeledInput { label: "q".into(), input: Input::Request(rich_req.clone()) },
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(bound.items["rust-path-v1::f"].tier, Tier::ProvenConditional);
    rec["request_sha256"] = json!(empty_req.request_sha256.clone().unwrap());
    let mismatched = build(
        &[
            LabeledInput {
                label: "r".into(),
                input: Input::Receipt(Receipt::from_json(&rec).unwrap()),
            },
            LabeledInput { label: "q".into(), input: Input::Request(rich_req) },
        ],
        None,
        false,
    )
    .unwrap();
    assert_eq!(mismatched.items["rust-path-v1::f"].tier, Tier::Deferred);

    // Reject bad request `/compilation` and `/proof` fields fail-closed.
    let bad_requests = [
        (json!({ "env": [] }), json!({}), "/compilation/env must be an object"),
        (json!({ "env": { "K": 1 } }), json!({}), "/compilation/env values must be strings"),
        (json!({ "stdlib_crate": 7 }), json!({}), "/compilation/stdlib_crate must be a string"),
        (json!({}), json!({ "extra": 1 }), "unknown field `/proof/extra`"),
        (
            json!({}),
            json!({ "specification_module": 1 }),
            "/proof/specification_module must be a string or null",
        ),
        (
            json!({}),
            json!({ "theorem_module": 1 }),
            "/proof/theorem_module must be a string or null",
        ),
        (json!({}), json!({ "spec_closure": 1 }), "/proof/spec_closure must be a string or null"),
        (json!({}), json!({ "sources": {} }), "/proof/sources must be an array"),
        (
            json!({}),
            json!({ "sources": [{ "module": "M", "path": "p", "role": "proof", "x": 1 }] }),
            "unknown field `/proof/sources/0/x`",
        ),
        (
            json!({}),
            json!({ "sources": [{ "module": "M", "path": "p", "role": "theory" }] }),
            "unrecognized `/proof/sources/0/role`",
        ),
    ];
    for (comp_extra, proof_extra, needle) in bad_requests {
        let err = Request::from_json(&base_request(comp_extra, proof_extra)).unwrap_err();
        assert!(err.contains(needle), "expected {needle:?} in {err}");
    }
}

#[test]
fn cli_spec_src_root_and_flag_validation_edges() {
    let bin = env!("CARGO_BIN_EXE_cargo-anneal-obligations");
    let dup_out = Command::new(bin)
        .args(["--spec-src-root", "/a", "--spec-src-root", "/b", "--spec", "x.rs"])
        .output()
        .expect("spawn cli");
    assert_eq!(dup_out.status.code(), Some(2));
    let dup_err = String::from_utf8_lossy(&dup_out.stderr);
    assert!(dup_err.contains("--spec-src-root may be given once"), "{dup_err}");

    let orphan_out = Command::new(bin)
        .args(["--spec-src-root", "/a", "--receipt", "r.json"])
        .output()
        .expect("spawn cli");
    assert_eq!(orphan_out.status.code(), Some(2));
    let orphan_err = String::from_utf8_lossy(&orphan_out.stderr);
    assert!(orphan_err.contains("--spec-src-root needs at least one --spec"), "{orphan_err}");
}
