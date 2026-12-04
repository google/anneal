// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal-obligations`: `ratchet` on `Assumed` baselines and
//! control-char escaping, `build` contract scope/evidence/SHA-256 matching,
//! generic arg/impl unification, and unsorted duplicate CLI `--spec` dedup.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_obligations::{
    build, ratchet, Baseline, Input, LabeledInput, Receipt, Request, Tier, SCHEMA,
};
use serde_json::{json, Value};

static NEXT_DIR_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_DIR_ID.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir()
            .join(format!("anneal-obl-edges-{tag}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, text).expect("write file");
        path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn unit_receipt() -> Value {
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

fn crate_receipt() -> Value {
    json!({
        "schema_version": 3, "status": "crate_verified", "taint_reasons": [],
        "experimental": false, "spec_warnings": [],
        "scope": {"kind": "crate"},
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": [{"def_id": 1, "path": "demo::a", "kind": "Fn", "has_body": true,
                    "selected": true, "required": true}],
        "selected": [{"def_id": 1, "path": "demo::a", "body_index": 0}],
        "audit": {"canonicalRoot": "Trusted.MirSemantics.CrateTheorem", "axioms": ["propext"],
                  "sorryDeclarations": [], "replay": true, "exactType": true},
    })
}

fn unit_request(spec_name: &str, scope: Value) -> Request {
    let val = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "/src", "crate_root": "/src/lib.rs", "crate_name": "demo",
            "source_files": ["src/lib.rs"],
        },
        "scope": scope,
        "proof": {
            "source_root": "/proof", "specification": spec_name, "theorem": "DemoThm",
            "specification_module": "Demo.Spec", "theorem_module": "Demo.Thm", "sources": [],
        },
    });
    Request::from_json(&val).expect("valid request")
}

fn build_with(inputs: Vec<(&str, Input)>, audit_assumptions: bool) -> anneal_obligations::Ledger {
    let labeled: Vec<LabeledInput> = inputs
        .into_iter()
        .map(|(label, input)| LabeledInput { label: label.into(), input })
        .collect();
    build(&labeled, Some("demo"), audit_assumptions).expect("build ledger")
}

#[test]
fn ratchet_assumed_weakening_and_control_escaping_edges() {
    let mut rec_assumed = unit_receipt();
    rec_assumed["spec_warnings"] = json!([{"code": "c2"}]);
    let ledger_assumed = build_with(
        vec![("r.json", Input::Receipt(Receipt::from_json(&rec_assumed).expect("receipt")))],
        true,
    );
    let base_assumed = Baseline::from_json(&json!({
        "schema": SCHEMA,
        "crate": "demo",
        "audit_assumptions": true,
        "items": [{"id": "rust-path-v1::demo::a", "tier": "assumed",
                   "conditions": ["selected_unit_scope"]}],
    }))
    .expect("assumed baseline");
    let findings = ratchet(&base_assumed, &ledger_assumed).expect("ratchet assumed");
    assert_eq!(findings.len(), 1, "got {findings:?}");
    assert!(findings[0].contains("weakened:") && findings[0].contains("spec_warning:c2"));

    let mut rec_ctrl = unit_receipt();
    rec_ctrl["spec_warnings"] = json!([{"code": "bad\n\x1b[31mcond"}]);
    let ledger_ctrl = build_with(
        vec![("r.json", Input::Receipt(Receipt::from_json(&rec_ctrl).expect("receipt")))],
        false,
    );
    let base_cond = Baseline::from_json(&json!({
        "schema": SCHEMA,
        "crate": "demo",
        "audit_assumptions": false,
        "items": [{"id": "rust-path-v1::demo::a", "tier": "proven_conditional",
                   "conditions": ["selected_unit_scope"]}],
    }))
    .expect("cond baseline");
    let ctrl_findings = ratchet(&base_cond, &ledger_ctrl).expect("ratchet ctrl");
    assert_eq!(ctrl_findings.len(), 1, "got {ctrl_findings:?}");
    assert!(
        !ctrl_findings[0].contains('\n')
            && !ctrl_findings[0].contains('\x1b')
            && ctrl_findings[0].contains("\\n")
            && ctrl_findings[0].contains("\\u{1b}"),
        "control chars must be escaped: {:?}",
        ctrl_findings[0]
    );

    let mut bad_crate = base_cond;
    bad_crate.crate_name = Some("evil\n\x1bname".to_owned());
    let err = ratchet(&bad_crate, &ledger_ctrl).expect_err("crate mismatch must fail");
    assert!(
        !err.contains('\n')
            && !err.contains('\x1b')
            && err.contains("\\n")
            && err.contains("\\u{1b}"),
        "crate mismatch error must escape controls: {err:?}"
    );
}

#[test]
fn ledger_scope_kind_weakest_proven_incomplete_evidence_and_sha_edges() {
    let req_unit = unit_request("SpecA", json!({"kind": "selected_unit", "roots": ["demo::a"]}));
    let req_unit_sha = req_unit.request_sha256.clone().expect("unit sha");
    let mut rec_crate_spoof = crate_receipt();
    rec_crate_spoof["request_sha256"] = json!(req_unit_sha);
    let ledger_spoof = build_with(
        vec![
            ("req.json", Input::Request(req_unit.clone())),
            ("rec.json", Input::Receipt(Receipt::from_json(&rec_crate_spoof).expect("crate rec"))),
        ],
        false,
    );
    assert_eq!(ledger_spoof.items["rust-path-v1::demo::a"].tier, Tier::Deferred);

    let mut rec_upper = unit_receipt();
    rec_upper["request_sha256"] = json!(req_unit_sha.to_ascii_uppercase());
    let ledger_upper = build_with(
        vec![
            ("req.json", Input::Request(req_unit)),
            ("rec.json", Input::Receipt(Receipt::from_json(&rec_upper).expect("upper rec"))),
        ],
        false,
    );
    assert_eq!(ledger_upper.items["rust-path-v1::demo::a"].tier, Tier::ProvenConditional);

    // Check both contract-key visit orders so `weakest_proven` retention and
    // conditional-receipt preference are both exercised.
    for first_closed in [true, false] {
        let req_closed = unit_request("Spec1", json!({"kind": "crate"}));
        let mut rec_closed = crate_receipt();
        rec_closed["request_sha256"] =
            json!(req_closed.request_sha256.clone().expect("closed sha"));
        let req_cond =
            unit_request("Spec2", json!({"kind": "selected_unit", "roots": ["demo::a"]}));
        let mut rec_cond = unit_receipt();
        rec_cond["request_sha256"] = json!(req_cond.request_sha256.clone().expect("cond sha"));
        let (r1, r2) = if first_closed { (req_closed, req_cond) } else { (req_cond, req_closed) };
        let ledger_weakest = build_with(
            vec![
                ("req1.json", Input::Request(r1)),
                ("req2.json", Input::Request(r2)),
                (
                    "r_closed.json",
                    Input::Receipt(Receipt::from_json(&rec_closed).expect("r_closed")),
                ),
                ("r_cond.json", Input::Receipt(Receipt::from_json(&rec_cond).expect("r_cond"))),
            ],
            false,
        );
        let entry = &ledger_weakest.items["rust-path-v1::demo::a"];
        assert_eq!(entry.tier, Tier::ProvenConditional, "first_closed={first_closed}");
        assert_eq!(entry.evidence.as_deref(), Some("r_cond.json"), "first_closed={first_closed}");
    }

    let tainted_for = |req: &Request| {
        let mut r = unit_receipt();
        r["status"] = json!("tainted_selected_unit_verified");
        r["taint_reasons"] = json!(["sorry_in_proof"]);
        r["request_sha256"] = json!(req.request_sha256.clone().expect("sha"));
        Input::Receipt(Receipt::from_json(&r).expect("tainted rec"))
    };
    // Exercise both `BTreeSet` visit orders (`"request:req_a.json"` first):
    // pairing `req_a` with `"b.json"` forces replacement by `"a.json"`.
    for (req_a_ev, req_b_ev) in [("b.json", "a.json"), ("a.json", "b.json")] {
        let req_a = unit_request("SpecA", json!({"kind": "selected_unit", "roots": ["demo::a"]}));
        let req_b = unit_request("SpecB", json!({"kind": "selected_unit", "roots": ["demo::a"]}));
        let ledger_inc = build_with(
            vec![
                (req_a_ev, tainted_for(&req_a)),
                (req_b_ev, tainted_for(&req_b)),
                ("req_b.json", Input::Request(req_b)),
                ("req_a.json", Input::Request(req_a)),
            ],
            false,
        );
        let inc_entry = &ledger_inc.items["rust-path-v1::demo::a"];
        assert_eq!(inc_entry.tier, Tier::Deferred, "order=({req_a_ev}, {req_b_ev})");
        assert_eq!(inc_entry.evidence.as_deref(), Some("a.json"), "order=({req_a_ev}, {req_b_ev})");
    }
}

fn inst_receipt_json(
    census: &str,
    inst_path: &str,
    args: &[&str],
    sel: &str,
    req_sha: Option<&str>,
) -> Value {
    let mut rec = unit_receipt();
    if let Some(sha) = req_sha {
        rec["request_sha256"] = json!(sha);
    }
    rec["scope"] = json!({
        "kind": "selected_unit",
        "roots": [],
        "instantiations": [{"path": inst_path, "args": args}],
    });
    rec["census"] = json!([{"def_id": 1, "path": census, "kind": "Fn", "has_body": true,
                            "selected": false, "required": true}]);
    rec["selected"] = json!([{"def_id": 1, "path": sel, "body_index": 0}]);
    rec
}

fn inst_match(
    census: &str,
    inst_path: &str,
    req_args: &[&str],
    rec_args: &[&str],
    sel: &str,
    bind_sha: bool,
) -> (Tier, bool) {
    let req = unit_request(
        "SpecInst",
        json!({
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": inst_path, "args": req_args}],
        }),
    );
    let sha = req.request_sha256.clone().expect("req sha");
    let rec = inst_receipt_json(census, inst_path, rec_args, sel, bind_sha.then_some(sha.as_str()));
    let ledger = build_with(
        vec![
            ("req.json", Input::Request(req)),
            ("rec.json", Input::Receipt(Receipt::from_json(&rec).expect("rec"))),
        ],
        false,
    );
    let entry = &ledger.items[&format!("rust-path-v1::{sel}")];
    (entry.tier, entry.contracts.contains("request:req.json"))
}

#[test]
fn binding_array_len_nonzero_stdlib_path_float_and_unify_edges() {
    assert_eq!(
        inst_match("demo::f", "demo::f", &["[u8; 4]"], &["[u8; 8]"], "demo::f::<[u8; 8]>", false),
        (Tier::ProvenConditional, false)
    );
    assert_eq!(
        inst_match(
            "demo::f",
            "demo::f",
            &["NonZeroU128"],
            &["NonZeroU128"],
            "demo::f::<core::num::NonZero<u128>>",
            true,
        ),
        (Tier::ProvenConditional, true)
    );
    assert_eq!(
        inst_match(
            "demo::f",
            "demo::f",
            &["std::collections::BTreeMap<u8>"],
            &["std::collections::BTreeMap<u8>"],
            "demo::f::<alloc::collections::btree::map::BTreeMap<u8>>",
            true,
        ),
        (Tier::ProvenConditional, true)
    );
    assert_eq!(
        inst_match(
            "<impl<T, String> demo::Tr for demo::Pair<T, String>>::m",
            "<impl<T, String> demo::Tr for demo::Pair<T, String>>::m",
            &["u8"],
            &["u8"],
            "<demo::Pair<u8, alloc::string::String> as demo::Tr>::m",
            true,
        ),
        (Tier::ProvenConditional, true)
    );
    for (census, inst, arg, sel) in [
        (
            "<[u8; 4] as demo::Tr>::m",
            "<[u8; 4] as demo::Tr>::m",
            "bool",
            "<[u8; 8] as demo::Tr>::m::<bool>",
        ),
        ("<impl demo::Tr for f16>::m", "<impl demo::Tr for f16>::m", "u8", "<u8 as demo::Tr>::m"),
        ("<impl demo::Tr for f128>::m", "<impl demo::Tr for f128>::m", "u8", "<u8 as demo::Tr>::m"),
        (
            "<impl<T> demo::Tr for demo::Wrap<T, true>>::m",
            "<impl<T> demo::Tr for demo::Wrap<T, true>>::m",
            "u8",
            "<demo::Wrap<u8, false> as demo::Tr>::m",
        ),
        (
            "<impl<T> demo::Tr for demo::Wrap<T, 'a'>>::m",
            "<impl<T> demo::Tr for demo::Wrap<T, 'a'>>::m",
            "u8",
            "<demo::Wrap<u8, 'b'> as demo::Tr>::m",
        ),
        (
            "<impl<T> demo::Tr for [T; 4]>::m",
            "<impl<T> demo::Tr for [T; 4]>::m",
            "u8",
            "<[u8; 8] as demo::Tr>::m",
        ),
        (
            "<impl<T> demo::Tr for [T; 4]>::m",
            "<impl<T> demo::Tr for [T; 4]>::m",
            "u8",
            "<[u8; N] as demo::Tr>::m",
        ),
    ] {
        let rec = inst_receipt_json(census, inst, &[arg], sel, None);
        let err = Receipt::from_json(&rec).unwrap_err();
        assert!(
            err.contains("is neither a selected census function nor an instantiation of")
                && err.contains(sel)
                && err.contains(census),
            "unexpected mismatch diagnostic for {census} vs {sel}: {err}"
        );
    }
}

#[test]
fn cli_unsorted_duplicate_specs_dedup_edges() {
    let bin = env!("CARGO_BIN_EXE_cargo-anneal-obligations");
    let tmp = TempDir::new("cli-dedup");
    let a = tmp.write(
        "a.rs",
        "#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))]\nfn a(x: u8) -> u8 { x }\n",
    );
    let b = tmp.write(
        "b.rs",
        "#[cfg_attr(anneal, anneal::spec(ensures(|r| r == y)))]\nfn b(y: u8) -> u8 { y }\n",
    );
    let out = Command::new(bin)
        .args(["--crate", "demo", "--format", "json", "--spec"])
        .arg(&b)
        .arg("--spec")
        .arg(&a)
        .arg("--spec")
        .arg(&b)
        .output()
        .expect("run cargo-anneal-obligations");
    assert!(
        out.status.success(),
        "expected exit 0 for unsorted duplicate --spec; stderr:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let ledger: Value = serde_json::from_slice(&out.stdout).expect("parse ledger JSON");
    let sources = ledger["sources"].as_array().expect("sources array");
    assert_eq!(sources.len(), 2, "expected 2 deduped sources, got {sources:?}");
}
