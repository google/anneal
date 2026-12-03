// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal-obligations` receipt schema, scope, provenance,
//! `request` bindings, array arg parsing, `Baseline`/`ratchet`, and CLI.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_obligations::{
    build, ratchet, Baseline, Discharge, Input, LabeledInput, Receipt, Request, SCHEMA,
};
use serde_json::{json, Value};

const ZERO_SHA256: &str = "0000000000000000000000000000000000000000000000000000000000000000";
static NEXT_SCRATCH_ID: AtomicU64 = AtomicU64::new(0);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(prefix: &str) -> Self {
        let seq = NEXT_SCRATCH_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir()
            .join(format!("anneal-obligations-{prefix}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create scratch dir");
        Self(dir)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, text).expect("write fixture");
        path
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn base_unit_receipt() -> Value {
    json!({
        "schema_version": 3, "status": "selected_unit_verified", "taint_reasons": [],
        "experimental": false, "spec_warnings": [],
        "scope": {"kind": "selected_unit", "roots": ["demo::a"]},
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": [{"def_id": 1, "path": "demo::a", "kind": "Fn", "has_body": true,
                    "selected": true, "required": true}],
        "selected": [{"def_id": 1, "path": "demo::a", "body_index": 0}],
        "audit": {"canonicalRoot": "Trusted.MirSemantics.UnitTheorem", "axioms": ["propext"],
                  "sorryDeclarations": [], "replay": true, "exactType": true},
    })
}

fn full_unit_request() -> Value {
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "/src", "crate_root": "/src/lib.rs", "crate_name": "demo",
            "source_files": ["src/lib.rs"],
        },
        "scope": {"kind": "selected_unit", "roots": ["demo::a"]},
        "proof": {
            "source_root": "/proof", "specification": "DemoSpec", "theorem": "DemoThm",
            "specification_module": "Demo.Spec", "theorem_module": "Demo.Thm", "sources": [],
        },
    })
}

fn receipt_err(val: &Value, needle: &str, ctx: &str) {
    let err = Receipt::from_json(val).expect_err(&format!("{ctx}: expected Receipt error"));
    assert!(err.contains(needle), "{ctx}: missing `{needle}` in `{err}`");
}

fn request_err(val: &Value, needle: &str, ctx: &str) {
    let err = Request::from_json(val).expect_err(&format!("{ctx}: expected Request error"));
    assert!(err.contains(needle), "{ctx}: missing `{needle}` in `{err}`");
}

fn baseline_err(val: &Value, needle: &str, ctx: &str) {
    let err = Baseline::from_json(val).expect_err(&format!("{ctx}: expected Baseline error"));
    assert!(err.contains(needle), "{ctx}: missing `{needle}` in `{err}`");
}

fn run_cli<Iter, Arg>(args: Iter) -> Output
where
    Iter: IntoIterator<Item = Arg>,
    Arg: AsRef<std::ffi::OsStr>,
{
    Command::new(env!("CARGO_BIN_EXE_cargo-anneal-obligations")).args(args).output().unwrap()
}

#[test]
fn receipt_root_scope_envelope_and_provenance_edges() {
    receipt_err(&json!([]), "receipt root must be a JSON object", "array root");

    let mut blank_root = base_unit_receipt();
    blank_root["scope"]["roots"] = json!([""]);
    receipt_err(&blank_root, "/scope/roots entries must be non-empty", "empty root string");

    let mut dup_sel = base_unit_receipt();
    dup_sel["scope"] = json!({
        "kind": "selected_unit",
        "roots": [],
        "instantiations": [{"path": "demo::f", "args": ["u8"]}],
    });
    dup_sel["census"] = json!([
        {"def_id": 1, "path": "demo::f", "kind": "Fn", "has_body": true,
         "selected": false, "required": true},
    ]);
    dup_sel["selected"] = json!([
        {"def_id": 1, "path": "demo::f::<u8>", "body_index": 0},
        {"def_id": 1, "path": "demo::f::<u8>", "body_index": 1},
    ]);
    receipt_err(
        &dup_sel,
        "receipt `selected` lists more instantiations than `/scope/instantiations`",
        "selected count exceeds instantiations",
    );

    let mut omit_inst = base_unit_receipt();
    omit_inst["scope"] = json!({
        "kind": "selected_unit",
        "roots": ["demo::a"],
        "instantiations": [{"path": "demo::g", "args": ["u8"]}],
    });
    receipt_err(&omit_inst, "receipt `selected` omits `/scope/instantiations`", "omitted inst");

    let mut envelope = base_unit_receipt();
    envelope["spec_closure_sha256"] = json!(ZERO_SHA256);
    envelope["audit"]["canonicalRoot"] = json!("Trusted.Framework.UnitMirEnvelopeTheorem");
    envelope["audit"]["specificationEnvelope"] =
        json!({"refutations": [], "stubs": [], "entries": [], "gaps": []});
    envelope["audit"]["mirProfileVersion"] = json!(3);
    receipt_err(
        &envelope,
        "envelope receipt `audit.mirProfileVersion` must be 1 or 2",
        "invalid mirProfileVersion=3",
    );
    envelope["audit"]["mirProfileVersion"] = json!(1);
    let env_ok = Receipt::from_json(&envelope).expect("mirProfileVersion=1 valid");
    assert!(matches!(env_ok.discharge, Some(Discharge::Proven(_))));

    let mut bad_horizon = base_unit_receipt();
    bad_horizon["horizon"] = json!("bad");
    receipt_err(&bad_horizon, "/horizon must be an object", "non-object horizon");

    let mut bad_qualifiers = base_unit_receipt();
    bad_qualifiers["correspondence_provenance"]["qualifiers"] = json!([]);
    receipt_err(&bad_qualifiers, "/correspondence_provenance/qualifiers must be an object", "qual");

    let mut bad_claim = base_unit_receipt();
    bad_claim["correspondence_provenance"]["claim_kind"] = json!(123);
    receipt_err(&bad_claim, "/correspondence_provenance/claim_kind must be a string", "claim_kind");
}

#[test]
fn receipt_spec_warnings_tcb_shims_and_relation_edges() {
    for (warnings, needle, ctx) in [
        (json!({}), "/spec_warnings must be an array", "warnings non-array"),
        (json!(["bad"]), "/spec_warnings/0 must be an object", "warning non-object"),
        (json!([{"code": ""}]), "/spec_warnings/0/code must be non-empty", "warning empty code"),
    ] {
        let mut rec = base_unit_receipt();
        rec["spec_warnings"] = warnings;
        receipt_err(&rec, needle, ctx);
    }

    for (field, val, needle, ctx) in [
        ("tcb_shims", json!("bad"), "/tcb_shims must be an array", "tcb_shims non-array"),
        ("tcb_shims", json!([42]), "/tcb_shims/0 must be an object", "tcb_shims entry non-obj"),
        (
            "tcb_shims",
            json!([{"id": "s1"}]),
            "missing /tcb_shims/0/status",
            "tcb_shims missing status",
        ),
        (
            "tcb_shims",
            json!([{"status": "admitted"}]),
            "missing /tcb_shims/0/id",
            "tcb_shims missing id",
        ),
        ("model_system_relation", json!([]), "/model_system_relation must be an object", "rel"),
        (
            "model_system_relation",
            json!({}),
            "missing /model_system_relation/kind",
            "rel missing kind",
        ),
    ] {
        let mut rec = base_unit_receipt();
        rec[field] = val;
        receipt_err(&rec, needle, ctx);
    }
}

#[test]
fn request_binding_instantiation_and_array_parser_edges() {
    let mut top_extra = full_unit_request();
    top_extra["extra"] = json!(1);
    request_err(&top_extra, "unknown field `extra` in request", "unknown top field");

    let mut comp_extra = full_unit_request();
    comp_extra["compilation"]["extra"] = json!(1);
    request_err(&comp_extra, "unknown field `/compilation/extra` in request", "comp extra");

    let comp_cases = [
        ("crate_type", json!("cdylib"), "unrecognized `/compilation/crate_type` `cdylib`"),
        ("panic", json!("abort_bad"), "unrecognized `/compilation/panic` `abort_bad`"),
        ("overflow_checks", json!("yes"), "/compilation/overflow_checks must be a boolean"),
        ("cfg", json!([123]), "/compilation/cfg must be an array of strings"),
        ("env", json!([]), "/compilation/env must be an object"),
        ("env", json!({"KEY": 1}), "/compilation/env values must be strings"),
    ];
    for (field, val, needle) in comp_cases {
        let mut req = full_unit_request();
        req["compilation"][field] = val;
        request_err(&req, needle, field);
    }

    let mut scope_extra = full_unit_request();
    scope_extra["scope"]["extra"] = json!(1);
    request_err(&scope_extra, "unknown field `/scope/extra` in request", "unknown scope field");

    let mut inst_extra = full_unit_request();
    inst_extra["scope"]["instantiations"] =
        json!([{"path": "demo::f", "args": ["u8"], "extra": 1}]);
    let inst_err = "unknown field `/scope/instantiations/0/extra` in request";
    request_err(&inst_extra, inst_err, "unknown inst field");

    let mut bad_proof = full_unit_request();
    bad_proof["proof"] = json!(123);
    request_err(&bad_proof, "/proof must be an object", "non-object proof");

    let mut bad_source_role = full_unit_request();
    bad_source_role["proof"]["sources"] =
        json!([{"module": "Demo.Spec", "path": "spec.rs", "role": "other"}]);
    request_err(&bad_source_role, "unrecognized `/proof/sources/0/role` `other`", "source role");

    let mut extra_inst_rec = base_unit_receipt();
    extra_inst_rec["scope"] = json!({
        "kind": "selected_unit",
        "roots": ["demo::a"],
        "instantiations": [{"path": "demo::g", "args": ["u8"], "extra": 1}],
    });
    receipt_err(&extra_inst_rec, "unexpected field `/scope/instantiations/0/extra`", "extra");

    // Request mode rejects non-`usize` array suffixes (`4u8`), while Compiler
    // mode accepts them alongside valid request lengths (`4`, `4usize`).
    let make_arr_rec = |inst_arg: &str, selected_path: &str| {
        let mut rec = base_unit_receipt();
        rec["scope"] = json!({
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": "demo::arr", "args": [inst_arg]}],
        });
        rec["census"] = json!([
            {"def_id": 1, "path": "demo::arr", "kind": "Fn", "has_body": true,
             "selected": false, "required": true},
        ]);
        rec["selected"] = json!([{"def_id": 1, "path": selected_path, "body_index": 0}]);
        rec
    };
    assert!(Receipt::from_json(&make_arr_rec("[u8; 4]", "demo::arr::<[u8; 4u8]>")).is_ok());
    assert!(Receipt::from_json(&make_arr_rec("[u8; 4usize]", "demo::arr::<[u8; 4]>")).is_ok());
    for (arg_str, sel_str, ctx) in [
        ("[u8; 4u8]", "demo::arr::<[u8; 4]>", "request rejects 4u8"),
        ("[u8; 4]", "demo::arr::<[u8; 4>", "unclosed array syntax"),
    ] {
        let err_msg = "neither a selected census function nor an instantiation";
        receipt_err(&make_arr_rec(arg_str, sel_str), err_msg, ctx);
    }

    // Compiler mode parses `ArrayLen::Param` (`[u8; N]`) and fallback array
    // expressions (`[u8; N + 1]`) on monomorphic trait paths.
    for arr_ty in ["[u8; N]", "[u8; N + 1]"] {
        let census_path = format!("<{arr_ty} as std::ops::Deref>::deref");
        let selected_path = format!("<{arr_ty} as core::ops::deref::Deref>::deref");
        let mut mono_rec = base_unit_receipt();
        mono_rec["scope"] = json!({
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": census_path, "args": []}],
        });
        mono_rec["census"] = json!([
            {"def_id": 1, "path": census_path, "kind": "AssocFn", "has_body": true,
             "selected": false, "required": true},
        ]);
        mono_rec["selected"] = json!([{"def_id": 1, "path": selected_path, "body_index": 0}]);
        Receipt::from_json(&mono_rec)
            .unwrap_or_else(|err| panic!("compiler array expr {arr_ty} failed: {err}"));
    }
}

#[test]
fn baseline_ratchet_and_cli_edges() {
    baseline_err(&json!([]), "baseline root must be a JSON object", "baseline array");
    let valid_base = |crate_val: Value, items_val: Value, schema_val: &str| {
        json!({
            "schema": schema_val,
            "crate": crate_val,
            "audit_assumptions": false,
            "items": items_val,
        })
    };
    baseline_err(
        &valid_base(json!("demo"), json!([]), "wrong/1"),
        &format!("baseline schema must be `{SCHEMA}`"),
        "bad schema",
    );
    baseline_err(&valid_base(json!(42), json!([]), SCHEMA), "must be a string or null", "crate");
    baseline_err(
        &valid_base(json!("demo"), json!([{"id": "rust-path-v1::a", "tier": "bogus"}]), SCHEMA),
        "/items/0/tier: unrecognized tier `bogus`",
        "bad tier",
    );
    baseline_err(
        &valid_base(
            json!("demo"),
            json!([{"id": "rust-path-v1::a", "tier": "deferred"},
                   {"id": "rust-path-v1::a", "tier": "deferred"}]),
            SCHEMA,
        ),
        "baseline lists `rust-path-v1::a` twice",
        "dup baseline item",
    );

    let rec = Receipt::from_json(&base_unit_receipt()).expect("valid receipt");
    let ledger = build(
        &[LabeledInput { label: "r.json".into(), input: Input::Receipt(rec) }],
        Some("demo"),
        false,
    )
    .expect("build demo ledger");
    let mut other_json = ledger.to_json();
    other_json["crate"] = json!("other_crate");
    let other_base = Baseline::from_json(&other_json).expect("valid other baseline");
    let mis_err = ratchet(&other_base, &ledger).expect_err("crate mismatch should fail");
    assert!(mis_err.contains("baseline is for crate `other_crate`"), "{mis_err}");

    let scratch = ScratchDir::new("cli-edges");
    let rec_str = serde_json::to_string_pretty(&base_unit_receipt()).unwrap();
    let other_str = serde_json::to_string_pretty(&other_json).unwrap();
    let rec_path = scratch.write("r.json", &rec_str);
    let base_path = scratch.write("other.json", &other_str);
    let bad_base = scratch.write("bad.json", "{not-json");

    let dup_ratchet = run_cli([
        Path::new("--receipt"),
        &rec_path,
        Path::new("--ratchet"),
        &base_path,
        Path::new("--ratchet"),
        &base_path,
    ]);
    assert_eq!(dup_ratchet.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&dup_ratchet.stderr).contains("--ratchet may be given once"));

    let dup_src_root = run_cli(["--spec-src-root", "a", "--spec-src-root", "b", "--spec", "x.rs"]);
    assert_eq!(dup_src_root.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&dup_src_root.stderr).contains("--spec-src-root may be given once")
    );

    let bad_ratchet =
        run_cli([Path::new("--receipt"), &rec_path, Path::new("--ratchet"), &bad_base]);
    assert_eq!(bad_ratchet.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&bad_ratchet.stderr).contains("is not valid JSON"));

    let mis_cli = run_cli([Path::new("--receipt"), &rec_path, Path::new("--ratchet"), &base_path]);
    assert_eq!(mis_cli.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&mis_cli.stderr).contains("baseline is for crate `other_crate`")
    );
}
