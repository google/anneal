// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering `inputs` file-type checks, `inspect --diff`
//! empty-string filtering, raw top-level receipt cross-checks, root manifest
//! loading, Lean comment/string/char/scope stripping, shell escaping, Rust
//! trait-impl normalization, artifact verification, and sidecar provenance.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{
    ProvenanceLabel, RenderInputs, build_statement, obtain_inspect_diff_tier_a,
    read_regular_string, sha256::sha256_hex,
};
use serde_json::{Value, json};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let p = format!("anneal-stmt-inputs-{tag}-{}-{id}", std::process::id());
        let dir = std::env::temp_dir().canonicalize().unwrap().join(p);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(unix)]
fn write_stub_bin(path: &Path, script: &str) {
    let args = ["-c", "printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"", "--", script];
    assert!(Command::new("/bin/sh").args(args).arg(path).status().unwrap().success());
}

fn fixture_pair() -> (Value, Value) {
    let r = serde_json::from_str(include_str!("fixtures/zerocopy_split_at/receipt.json")).unwrap();
    let i = serde_json::from_str(include_str!("fixtures/zerocopy_split_at/inspect.json")).unwrap();
    (r, i)
}

fn write_pair(dir: &Path, tag: &str, raw: &Value, mut insp: Value) -> (PathBuf, PathBuf) {
    let bytes = serde_json::to_vec_pretty(raw).unwrap();
    insp.as_object_mut().unwrap().insert("receipt_sha256".into(), json!(sha256_hex(&bytes)));
    let (rp, ip) = (dir.join(format!("{tag}_r.json")), dir.join(format!("{tag}_i.json")));
    fs::write(&rp, bytes).unwrap();
    fs::write(&ip, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();
    (rp, ip)
}

fn mk_inputs(rp: PathBuf, ip: Option<PathBuf>) -> RenderInputs {
    RenderInputs {
        receipt_path: rp,
        inspect_json_path: ip,
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    }
}

#[test]
fn read_regular_string_top_sorry_cross_check_and_root_manifest() {
    let tmp = TempDir::new("reg-top");
    let err = read_regular_string(&tmp.0, "dir_target").unwrap_err();
    assert!(err.contains("must be a regular file"), "{err}");

    let txt = tmp.0.join("ok.txt");
    fs::write(&txt, "hello").unwrap();
    assert_eq!(read_regular_string(&txt, "ok_target").unwrap(), "hello");

    let (mut raw_bad, insp_bad) = fixture_pair();
    raw_bad.as_object_mut().unwrap().insert("sorry_declarations".into(), json!(["bad_decl"]));
    let (rp_bad, ip_bad) = write_pair(&tmp.0, "top_bad", &raw_bad, insp_bad);
    let merr = build_statement(&mk_inputs(rp_bad, Some(ip_bad))).unwrap_err();
    assert!(merr.contains("top_sorry_declarations"), "{merr}");

    let (mut raw_ok, insp_ok) = fixture_pair();
    raw_ok.as_object_mut().unwrap().insert("sorry_declarations".into(), Value::Null);
    let (rp_ok, ip_ok) = write_pair(&tmp.0, "top_ok", &raw_ok, insp_ok);
    let rm = tmp.0.join("root-manifest.sha256");
    let sha_a = "0".repeat(64);
    fs::write(&rm, format!("# comment\n\n{sha_a}  trusted/Cargo.lock\n")).unwrap();
    let mut inp = mk_inputs(rp_ok, Some(ip_ok));
    inp.root_manifest_path = Some(rm);
    let stmt = build_statement(&inp).unwrap();
    assert_eq!(stmt.trusted_base.root_manifest_entries.len(), 1);
    assert_eq!(stmt.trusted_base.root_manifest_entries[0].path, "trusted/Cargo.lock");
    assert_eq!(
        stmt.field_provenance.get("trusted_base.root_manifest_entries"),
        Some(&ProvenanceLabel::SidecarUnbound)
    );
}

#[cfg(unix)]
#[test]
fn inspect_diff_tier_a_filters_empty_and_preserves_non_empty_values() {
    let tmp = TempDir::new("diff-tier-a");
    let base_r = tmp.0.join("base.json");
    let head_r = tmp.0.join("head.json");
    fs::write(&base_r, b"{}").unwrap();
    fs::write(&head_r, b"{}").unwrap();
    let bs = sha256_hex(b"{}");
    let payload = json!({
        "base_receipt_sha256": bs,
        "head_receipt_sha256": bs,
        "has_regressions": true,
        "changes": [
            {
                "tier": "tier_a",
                "field": "taint",
                "note": "became tainted",
                "base": "clean",
                "head": "tainted"
            },
            {
                "tier": "tier_a",
                "field": "scope",
                "note": null,
                "base": "",
                "head": ""
            }
        ]
    });
    let stub = tmp.0.join("cargo-anneal");
    write_stub_bin(&stub, &format!("#!/bin/sh\nprintf '%s' '{}'\n", payload));
    let (has_reg, entries) =
        obtain_inspect_diff_tier_a(&base_r, &head_r, Some(&stub), &bs, &bs).unwrap();
    assert!(has_reg);
    assert_eq!(entries.len(), 2);
    assert_eq!(entries[0].base_value.as_deref(), Some("clean"));
    assert_eq!(entries[0].head_value.as_deref(), Some("tainted"));
    assert!(entries[1].base_value.is_none());
    assert!(entries[1].head_value.is_none());
}

#[test]
fn lean_comment_string_char_and_scope_stripping_edges() {
    let tmp = TempDir::new("lean-strip");
    let (raw, insp) = fixture_pair();
    let (rp, ip) = write_pair(&tmp.0, "lean", &raw, insp);
    let lean_src = [
        "def anchor_ok : Nat := 0\n",
        "/- -/ def real_after_empty_block : Nat := 0\n",
        "/- outer /- inner -/\ndef hidden_nested_a : Nat := 0\n-/\n",
        "/- a /- b -/ -/\ndef real_after_nested : Nat := 1\n",
        "/- block\ndef hidden_multiline : Nat := 0\n-/\n",
        "def before_nl : Nat := 0 /-\n-/ def after_nl_split : Nat := 0\n",
        "def s_esc : String := \"a\\\" /- \"\n",
        "def after_esc_str : Nat := 0\n",
        "def s_plain : String := \"hello\"\n",
        "def after_str : Nat := 0\n",
        "def c_quote : Char := '\"'\n",
        "def after_c_quote : Nat := 0\n",
        "def hex_tok := '\\x0/-'\n/- ok -/\ndef after_hex : Nat := 0\n",
        "def nl_hex := '\\x0\n/-'\ndef hidden_in_nl_hex : Nat := 0\n-/\n",
        "def nl_char := '\n'\"'\ndef after_nl_char : Nat := 0\n",
        "def sl_q := '/-\ndef hidden_after_sl_q : Nat := 0\n-/\n",
        "namespace Outer\nsection Inner\ndef inside_both : Nat := 0\n",
        "end Outer\ndef after_end_outer : Nat := 0\n",
    ]
    .concat();
    let sl = tmp.0.join("Spec.lean");
    fs::write(&sl, lean_src).unwrap();
    let mut inp = mk_inputs(rp, Some(ip));
    inp.spec_lean_path = Some(sl);
    let stmt = build_statement(&inp).unwrap();
    let names = &stmt.claim.lean_names;
    for expected in [
        "anchor_ok",
        "real_after_empty_block",
        "real_after_nested",
        "after_nl_split",
        "after_esc_str",
        "after_str",
        "after_c_quote",
        "after_hex",
        "after_nl_char",
        "Outer.inside_both",
        "after_end_outer",
    ] {
        assert!(names.iter().any(|n| n == expected), "missing `{expected}` in {names:?}");
    }
    for hidden in [
        "hidden_nested_a",
        "hidden_multiline",
        "hidden_in_nl_hex",
        "hidden_after_sl_q",
        "Outer.after_end_outer",
    ] {
        assert!(!names.iter().any(|n| n == hidden), "unexpected `{hidden}` in {names:?}");
    }
}

#[cfg(unix)]
#[test]
fn shell_quote_empty_arg_and_artifact_verification_failure_edges() {
    let tmp = TempDir::new("art-shell");
    let (raw, mut insp) = fixture_pair();
    insp.as_object_mut()
        .unwrap()
        .insert("artifact_verification".into(), json!({"exact_match": true, "failures": []}));
    let (rp, ip_ok) = write_pair(&tmp.0, "ok", &raw, insp.clone());
    let stub_ok = tmp.0.join("cargo-anneal-ok");
    write_stub_bin(&stub_ok, &format!("#!/bin/sh\ncat '{}'\n", ip_ok.display()));
    let mut inp = mk_inputs(rp.clone(), None);
    inp.cargo_anneal_bin = Some(stub_ok);
    inp.artifacts_dir = Some(PathBuf::from(""));
    let stmt = build_statement(&inp).unwrap();
    assert!(stmt.reproduce.contains("--verify-artifacts ''"));
    assert!(stmt.reproduce.contains("--artifacts-dir ''"));

    insp.as_object_mut()
        .unwrap()
        .insert("artifact_verification".into(), json!({"exact_match": false, "failures": []}));
    let (_, ip_fail) = write_pair(&tmp.0, "fail", &raw, insp);
    let stub_fail = tmp.0.join("cargo-anneal-fail");
    write_stub_bin(&stub_fail, &format!("#!/bin/sh\ncat '{}'\n", ip_fail.display()));
    let mut inp_fail = mk_inputs(rp, None);
    inp_fail.cargo_anneal_bin = Some(stub_fail);
    inp_fail.artifacts_dir = Some(PathBuf::from("arts"));
    let err = build_statement(&inp_fail).unwrap_err();
    assert!(err.contains("artifact verification failed"), "{err}");
}

fn write_src_pair(dir: &Path, tag: &str, rust_src: &str, sel: &[&str]) -> RenderInputs {
    let (mut raw, mut insp) = fixture_pair();
    let root = dir.join(tag);
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/lib.rs"), rust_src).unwrap();
    let sha = sha256_hex(rust_src.as_bytes());
    let sj: Vec<Value> = sel
        .iter()
        .enumerate()
        .map(|(i, p)| json!({"def_id": i + 1, "path": p, "body_index": 0}))
        .collect();
    let srcs = json!([{"relative_path": "src/lib.rs", "sha256": sha}]);
    let rn = raw.as_object_mut().unwrap();
    rn.insert("spec_closure_sha256".into(), Value::Null);
    rn["audit"].as_object_mut().unwrap().insert("specificationEnvelope".into(), Value::Null);
    rn.insert("selected".into(), json!(sj));
    rn["scope"].as_object_mut().unwrap().insert("roots".into(), json!(sel));
    rn.insert("sources".into(), srcs.clone());
    let irn = insp.as_object_mut().unwrap()["receipt"].as_object_mut().unwrap();
    irn.insert("spec_closure_sha256".into(), Value::Null);
    irn.insert("specification_envelope".into(), Value::Null);
    irn.insert("selected".into(), json!(sj));
    irn.insert("scope_roots".into(), json!(sel));
    irn.insert("sources".into(), srcs);
    let (rp, ip) = write_pair(dir, tag, &raw, insp);
    let mut inp = mk_inputs(rp, Some(ip));
    inp.source_root = Some(root);
    inp
}

#[test]
fn trait_impl_generic_lifetime_and_normalization_matching_edges() {
    let tmp = TempDir::new("impl-edges");
    let sel_pos = [
        "<S1 as Tr<u8>>::m1",
        "<BoxG<T> as TrG<T>>::m2",
        "<&'a mut My_Type as TrL>::m3",
        "<&MyPtr as TrP>::m4",
        "<Vec<u8> as pkg::Trait26<u16>>::m5",
        "<S28 as Tr28<u8, u16>>::m6",
    ];
    let rust_pos = [
        "impl Tr<u8> for S1 { #[anneal::spec(ensures(true))] fn m1(&self) {} }\n",
        "impl<T: Ord<u8>> TrG<T> for BoxG<T> {",
        " #[anneal::spec(ensures(true))] fn m2(&self) {} }\n",
        "impl<'my_life> TrL for &'my_life mut mod_a::My_Type {",
        " #[anneal::spec(ensures(true))] fn m3(&self) {} }\n",
        "impl TrP for &crate::MyPtr {",
        " #[anneal::spec(ensures(true))] fn m4(&self) {} }\n",
        "impl pkg::Trait26<u16> for Vec<u8> {",
        " #[anneal::spec(ensures(true))] fn m5(&self) {} }\n",
        "impl Tr28<u8, u16> for S28 {",
        " #[anneal::spec(ensures(true))] fn m6(&self) {} }\n",
    ]
    .concat();
    let stmt = build_statement(&write_src_pair(&tmp.0, "pos", &rust_pos, &sel_pos)).unwrap();
    assert_eq!(stmt.claim.non_normative_kinds, vec!["functional (non-normative)"]);

    let neg_rust = "impl Tr24 for (X: B) { #[anneal::spec(ensures(true))] fn m24(&self) {} }\n";
    let inp_n = write_src_pair(&tmp.0, "neg24", neg_rust, &["<(A: B) as Tr24>::m24"]);
    assert!(build_statement(&inp_n).unwrap().claim.non_normative_kinds.is_empty());
}

#[test]
fn sidecar_provenance_post_return_choice_total_and_spec_warnings() {
    let tmp = TempDir::new("sidecar-qual");
    let (mut raw_b, mut insp_b) = fixture_pair();
    let sl_path = tmp.0.join("Spec.lean");
    let sl_bytes = b"def s_ok : Nat := 0\n";
    fs::write(&sl_path, sl_bytes).unwrap();
    let sc1 = json!({
        "root_spec_module": {"sha256": sha256_hex(sl_bytes)},
        "user_declarations": [],
        "non_normative_context": {"expanded_contracts": [{
            "identity": "rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
            "post_return": "fun _ => (True)"
        }]}
    });
    let sc1_bytes = serde_json::to_vec(&sc1).unwrap();
    let sc1_sha = sha256_hex(&sc1_bytes);
    let sc1_path = tmp.0.join("sc1.json");
    fs::write(&sc1_path, &sc1_bytes).unwrap();
    raw_b.as_object_mut().unwrap().insert("spec_closure_sha256".into(), json!(sc1_sha));
    let rb = insp_b.as_object_mut().unwrap()["receipt"].as_object_mut().unwrap();
    rb.insert("spec_closure_sha256".into(), json!(sc1_sha));
    let (rp_b, ip_b) = write_pair(&tmp.0, "bound_sl", &raw_b, insp_b);
    let mut inp_b = mk_inputs(rp_b, Some(ip_b));
    inp_b.spec_closure_path = Some(sc1_path);
    inp_b.spec_lean_path = Some(sl_path);
    let stmt_b = build_statement(&inp_b).unwrap();
    assert_eq!(
        stmt_b.field_provenance.get("claim.lean_names"),
        Some(&ProvenanceLabel::SidecarBound)
    );
    assert!(stmt_b.claim.non_normative_kinds.is_empty());

    let (mut raw_u, mut insp_u) = fixture_pair();
    let sc2_bytes =
        serde_json::to_vec(&json!({"user_declarations": [{"name": "Spec.user_ok"}]})).unwrap();
    let sc2_sha = sha256_hex(&sc2_bytes);
    let sc2_path = tmp.0.join("sc2.json");
    fs::write(&sc2_path, &sc2_bytes).unwrap();
    raw_u.as_object_mut().unwrap().insert("spec_closure_sha256".into(), json!(sc2_sha));
    insp_u["receipt"].as_object_mut().unwrap().insert("spec_closure_sha256".into(), json!(sc2_sha));
    let (rp_u, ip_u) = write_pair(&tmp.0, "bound_decls", &raw_u, insp_u);
    let mut inp_u = mk_inputs(rp_u, Some(ip_u));
    inp_u.spec_closure_path = Some(sc2_path);
    let prov_u = build_statement(&inp_u).unwrap().field_provenance;
    assert_eq!(prov_u.get("claim.lean_names"), Some(&ProvenanceLabel::SidecarBound));

    let (mut raw_q, mut insp_q) = fixture_pair();
    let sc3 = json!({"non_normative_context": {"expanded_contracts": [{
        "identity": "rust-path-v1::<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
        "post_return": "fun x => x = 1"
    }]}});
    let sc3_path = tmp.0.join("sc3.json");
    fs::write(&sc3_path, serde_json::to_vec(&sc3).unwrap()).unwrap();
    let quals = json!({"choice_total": false, "assumed_seams": [], "scope_kind": "full_gate"});
    let sw = json!([{"code": "VACUOUS_PRE", "message": "vacuous"}]);
    let rq = raw_q.as_object_mut().unwrap();
    rq.insert("spec_closure_sha256".into(), Value::Null);
    rq.insert("spec_warnings".into(), sw.clone());
    rq["audit"].as_object_mut().unwrap().insert("specWarnings".into(), sw.clone());
    rq.insert("correspondence_provenance".into(), json!({"applicable": true, "qualifiers": quals}));
    let rec_q = insp_q.as_object_mut().unwrap()["receipt"].as_object_mut().unwrap();
    rec_q.insert("spec_closure_sha256".into(), Value::Null);
    rec_q.insert("correspondence_applicable".into(), json!(true));
    rec_q.insert("correspondence_inapplicable_reason".into(), Value::Null);
    rec_q.insert("correspondence_qualifiers".into(), quals);
    rec_q.insert(
        "correspondence_provenance_sha256".into(),
        json!("043e74dc2e5148bf3362cea2097c7464987b9abc4c39ce2d8f6adaaa512b6253"),
    );
    rec_q.insert("spec_warnings".into(), sw);
    let (rp_q, ip_q) = write_pair(&tmp.0, "unbound_warn", &raw_q, insp_q);
    let mut inp_q = mk_inputs(rp_q, Some(ip_q));
    inp_q.spec_closure_path = Some(sc3_path);
    let stmt_q = build_statement(&inp_q).unwrap();
    assert!(stmt_q.claim.non_normative_kinds.is_empty());
    assert!(stmt_q.claim.kinds[0].contains("provenance qualified"), "{:?}", stmt_q.claim.kinds);
    assert_eq!(stmt_q.non_vacuity.status, "warnings-present");
}
