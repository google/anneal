// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-statement` covering `inputs.rs` trait-impl
//! matching, `build_statement` qualification/envelope/multi-kernel edges, and
//! `diff.rs` multiset, surface-spec, contract, and source-digest diffs.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{
    ProvenanceLabel, RenderInputs, ScrutinyLevel, VerificationStatement, build_statement,
    diff_statements_unverified,
    schema::{ExpandedContract, RustSurfaceSpec, SourceDigest},
    sha256::sha256_hex,
};
use serde_json::{Value, json};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let name = format!("anneal-stmt-match-{tag}-{}-{id}", std::process::id());
        let dir = std::env::temp_dir().canonicalize().unwrap().join(name);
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

fn fixture_pair() -> (Value, Value) {
    let raw = serde_json::from_str(include_str!("fixtures/zerocopy_split_at/receipt.json"))
        .expect("parse fixture receipt");
    let insp = serde_json::from_str(include_str!("fixtures/zerocopy_split_at/inspect.json"))
        .expect("parse fixture inspect");
    (raw, insp)
}

fn write_pair(dir: &Path, tag: &str, raw: &Value, mut insp: Value) -> (PathBuf, PathBuf) {
    let bytes = serde_json::to_vec_pretty(raw).unwrap();
    let rec = insp["receipt"].as_object_mut().unwrap();
    let corr_sha = sha256_hex(&serde_json::to_vec(&raw["correspondence_provenance"]).unwrap());
    rec.insert("correspondence_provenance_sha256".into(), json!(corr_sha));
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

fn set_source_lib(raw: &mut Value, insp: &mut Value, src_root: &Path, code: &str) {
    fs::create_dir_all(src_root.join("src")).unwrap();
    fs::write(src_root.join("src/lib.rs"), code).unwrap();
    let sha = sha256_hex(code.as_bytes());
    let src_entry = json!([{"relative_path": "src/lib.rs", "sha256": sha}]);
    raw["sources"] = src_entry.clone();
    insp["receipt"]["sources"] = src_entry;
}

fn set_selected(raw: &mut Value, insp: &mut Value, paths: &[&str]) {
    let mut sel = Vec::new();
    let mut roots = Vec::new();
    let mut cen = Vec::new();
    for (idx, path) in paths.iter().enumerate() {
        let id = idx + 1;
        sel.push(json!({"def_id": id, "path": path, "body_index": idx}));
        roots.push(json!(path));
        let mut obj = serde_json::Map::new();
        obj.insert("def_id".into(), json!(id));
        obj.insert("path".into(), json!(path));
        obj.insert("kind".into(), json!("fn"));
        obj.insert("has_body".into(), json!(true));
        obj.insert("selected".into(), json!(true));
        obj.insert("required".into(), json!(true));
        cen.push(Value::Object(obj));
    }
    raw["selected"] = json!(sel);
    raw["scope"]["roots"] = json!(roots);
    raw["census"] = json!(cen);
    insp["receipt"]["selected"] = json!(sel);
    insp["receipt"]["scope_roots"] = json!(roots);
    insp["receipt"]["census"] = json!(cen);
}

fn strip_envelope(raw: &mut Value, insp: &mut Value) {
    raw["audit"].as_object_mut().unwrap().remove("specificationEnvelope");
    insp["receipt"].as_object_mut().unwrap().remove("specification_envelope");
}

fn build_with_src(dir: &Path, tag: &str, code: &str, selected: &[&str]) -> VerificationStatement {
    let sub = dir.join(tag);
    fs::create_dir_all(&sub).unwrap();
    let (mut raw, mut insp) = fixture_pair();
    strip_envelope(&mut raw, &mut insp);
    set_source_lib(&mut raw, &mut insp, &sub, code);
    set_selected(&mut raw, &mut insp, selected);
    let (rp, ip) = write_pair(&sub, "s", &raw, insp);
    let mut inp = mk_inputs(rp, Some(ip));
    inp.source_root = Some(sub);
    build_statement(&inp).expect("build_statement with source_root")
}

#[test]
fn rust_spec_trait_impl_matching_and_normalize_edges() {
    let tmp = TempDir::new("match");
    // Exercise EOF lifetime normalization and trailing/leading/mid single ':'.
    let src_norm = r#"
impl Tr for &'a { #[anneal::spec(ensures(true))] fn lt_eof() {} }
impl Tr for T: { #[anneal::spec(ensures(true))] fn colon_eof() {} }
impl Tr for :T { #[anneal::spec(ensures(true))] fn colon_head() {} }
impl Tr for T:Copy { #[anneal::spec(ensures(true))] fn colon_mid() {} }
"#;
    let sel_norm = [
        "<&'a as Tr>::lt_eof",
        "<T: as Tr>::colon_eof",
        "<:T as Tr>::colon_head",
        "<T: Copy as Tr>::colon_mid",
    ];
    let st_norm = build_with_src(&tmp.0, "norm", src_norm, &sel_norm);
    assert_eq!(st_norm.claim.non_normative_kinds, vec!["functional (non-normative)"]);

    // Exercise '_' trait leaf, nested generics with internal ' for ', unclosed
    // '<', empty selected self type, and empty trait leaf fallback.
    let src_impl = r#"
impl my_trait for Foo { #[anneal::spec(ensures(true))] fn under() {} }
impl Tr<X<{ " for " }>> for Bar { #[anneal::spec(ensures(true))] fn nested_for() {} }
impl my_trait for 'a { #[anneal::spec(ensures(true))] fn empty_self() {} }
impl + for bar::S { #[anneal::spec(ensures(true))] fn empty_trait() {} }
"#;
    let sel_ok =
        ["<Foo as my_trait>::under", "<Bar as Tr<X<{ \" for \" }>>>::nested_for", "S::empty_trait"];
    let st_ok = build_with_src(&tmp.0, "impl_ok", src_impl, &sel_ok);
    assert_eq!(st_ok.claim.non_normative_kinds, vec!["functional (non-normative)"]);

    // Unclosed '<' and empty self type must fail closed without panicking.
    let st_bad1 = build_with_src(&tmp.0, "unclosed", src_impl, &["<Foo as my_trait::under"]);
    assert!(st_bad1.claim.non_normative_kinds.is_empty(), "unclosed angle path matched");
    let st_bad2 = build_with_src(&tmp.0, "empty_self", src_impl, &["< as my_trait>::empty_self"]);
    assert!(st_bad2.claim.non_normative_kinds.is_empty(), "empty self path matched");
}

#[test]
fn build_statement_qualifiers_envelope_and_spec_lean_edges() {
    let tmp = TempDir::new("qual");

    let set_quals = |raw: &mut Value, insp: &mut Value, seams: Value| {
        let cp = raw["correspondence_provenance"].as_object_mut().unwrap();
        cp.insert("applicable".into(), json!(true));
        cp.remove("reason");
        cp.insert("claim_kind".into(), json!("exact_refines"));
        let q = json!({"choice_total": true, "assumed_seams": seams, "scope_kind": "full_gate"});
        cp.insert("qualifiers".into(), q.clone());
        let rec = insp["receipt"].as_object_mut().unwrap();
        rec.insert("correspondence_applicable".into(), json!(true));
        rec.insert("correspondence_inapplicable_reason".into(), Value::Null);
        rec.insert("correspondence_claim_kind".into(), json!("exact_refines"));
        rec.insert("correspondence_qualifiers".into(), q);
    };

    // Empty warning declaration, --spec-lean matching only a proof entry
    // stays SidecarUnbound, assumed_seams qualifier, and sorry_declarations.
    let (mut raw1, mut insp1) = fixture_pair();
    raw1["spec_warnings"] = json!([{"code": "W1", "declaration": ""}]);
    raw1["audit"]["specWarnings"] = raw1["spec_warnings"].clone();
    insp1["receipt"]["spec_warnings"] = json!([{"code": "W1", "declaration": ""}]);
    set_quals(&mut raw1, &mut insp1, json!(["s1"]));
    raw1["audit"]["sorryDeclarations"] = json!(["proof_gap"]);
    raw1["audit"]["axioms"] = json!(["propext"]);
    insp1["receipt"]["sorry_declarations"] = json!(["proof_gap"]);
    insp1["receipt"]["axioms"] = json!(["propext"]);

    let lean_path = tmp.0.join("Spec.lean");
    let lean_src = "def my_spec : Nat := 0\n";
    fs::write(&lean_path, lean_src).unwrap();
    let lean_sha = sha256_hex(lean_src.as_bytes());
    raw1["audit"]["sources"][3]["sourceSha256"] = json!(lean_sha);
    insp1["receipt"]["audit_sources"][3]["source_sha256"] = json!(lean_sha);

    let (rp1, ip1) = write_pair(&tmp.0, "q1", &raw1, insp1);
    let mut in1 = mk_inputs(rp1, Some(ip1));
    in1.spec_lean_path = Some(lean_path);
    let st1 = build_statement(&in1).expect("build q1");
    assert_eq!(st1.assumptions.spec_warnings, vec!["W1"]);
    assert_eq!(
        st1.field_provenance.get("claim.lean_names"),
        Some(&ProvenanceLabel::SidecarUnbound)
    );
    assert!(st1.claim.qualification_tags.iter().any(|t| t == "provenance=qualified"));
    assert_eq!(st1.scrutiny, ScrutinyLevel::SorryDependent);

    // Clean full_gate qualifiers must NOT emit provenance=qualified, and empty
    // specificationEnvelope entries must not trigger panic/termination claims.
    let (mut raw2, mut insp2) = fixture_pair();
    set_quals(&mut raw2, &mut insp2, json!([]));
    raw2["audit"]["specificationEnvelope"]["entries"] = json!([]);
    insp2["receipt"]["specification_envelope"]["entries"] = json!([]);
    let (rp2, ip2) = write_pair(&tmp.0, "q2", &raw2, insp2);
    let st2 = build_statement(&mk_inputs(rp2, Some(ip2))).expect("build q2");
    assert!(!st2.claim.qualification_tags.iter().any(|t| t == "provenance=qualified"));
    assert!(
        !st2.claim
            .kinds
            .iter()
            .any(|k| k.starts_with("panic-freedom") || k.starts_with("termination"))
    );

    // Partial termination (1 of 2 entries terminates).
    let (mut raw3, mut insp3) = fixture_pair();
    let e0 = raw3["audit"]["specificationEnvelope"]["entries"][0].clone();
    let mut e1 = e0.clone();
    e1["identity"] = json!("second");
    e1["terminates"] = json!(false);
    raw3["audit"]["specificationEnvelope"]["entries"] = json!([e0, e1]);
    insp3["receipt"]["specification_envelope"]["entries"] =
        raw3["audit"]["specificationEnvelope"]["entries"].clone();
    let (rp3, ip3) = write_pair(&tmp.0, "q3", &raw3, insp3);
    let st3 = build_statement(&mk_inputs(rp3, Some(ip3))).expect("build q3");
    assert!(st3.claim.kinds.iter().any(|k| k.starts_with("termination (partial")));

    // Non-envelope Profile v1 via capture.json + unwind -> claim.kinds inherits
    // SidecarBound, and selected=[] leaves non_normative_kinds empty, while
    // partial ensures on 1 of 2 selected items produces partial functional.
    let mut st4_raw = fixture_pair().0;
    let mut st4_insp = fixture_pair().1;
    strip_envelope(&mut st4_raw, &mut st4_insp);
    st4_raw["audit"].as_object_mut().unwrap().remove("mirProfileVersion");
    st4_raw["configuration"]["panic"] = json!("unwind");
    st4_insp["receipt"]["panic"] = json!("unwind");
    let cap_path = tmp.0.join("capture.json");
    let cap_bytes = br#"{"program":{"mir_profile_version":1}}"#;
    fs::write(&cap_path, cap_bytes).unwrap();
    let cap_sha = sha256_hex(cap_bytes);
    st4_raw["capture_sha256"] = json!(cap_sha);
    st4_raw["audit"]["bindings"]["captureSha256"] = json!(cap_sha);
    st4_insp["receipt"]["capture_sha256"] = json!(cap_sha);
    let src_p = "#[anneal::spec(ensures(true))]\nfn f1() {}\nfn f2() {}\n";
    let sub4 = tmp.0.join("p4");
    fs::create_dir_all(&sub4).unwrap();
    set_source_lib(&mut st4_raw, &mut st4_insp, &sub4, src_p);
    set_selected(&mut st4_raw, &mut st4_insp, &[]);
    let (rp4, ip4) = write_pair(&sub4, "q4", &st4_raw, st4_insp.clone());
    let mut in4 = mk_inputs(rp4, Some(ip4));
    in4.source_root = Some(sub4.clone());
    in4.capture_json_path = Some(cap_path);
    let st4 = build_statement(&in4).expect("build q4");
    assert_eq!(st4.field_provenance.get("claim.kinds"), Some(&ProvenanceLabel::SidecarBound));
    assert!(
        st4.claim.non_normative_kinds.is_empty(),
        "empty selected should yield no functional claim"
    );

    set_selected(&mut st4_raw, &mut st4_insp, &["f1", "f2"]);
    let (rp5, ip5) = write_pair(&sub4, "q5", &st4_raw, st4_insp);
    let mut in5 = mk_inputs(rp5, Some(ip5));
    in5.source_root = Some(sub4);
    let st5 = build_statement(&in5).expect("build q5");
    assert_eq!(st5.claim.non_normative_kinds, vec!["functional (partial, non-normative)"]);
}

#[test]
fn build_statement_multi_kernel_audit_meta_edges() {
    let tmp = TempDir::new("mk");

    let clear_mk = |raw: &mut Value, insp: &mut Value| {
        let a = raw["audit"].as_object_mut().unwrap();
        a.remove("kernelsPassed");
        a.remove("kernelsSkipped");
        a.remove("auditMode");
        a.remove("paranoidQuorum");
        raw["audit"]["replay"] = json!(true);
        let r = insp["receipt"].as_object_mut().unwrap();
        r.insert("replay".into(), json!(true));
        r.insert("kernels_passed".into(), json!([]));
        r.insert("kernels_skipped".into(), json!([]));
        r.insert("audit_mode".into(), Value::Null);
        r.insert("paranoid_quorum".into(), Value::Null);
    };

    // Only kernelsPassed: null (others absent) -> has_multi_kernel_meta false.
    let (mut r0, mut i0) = fixture_pair();
    clear_mk(&mut r0, &mut i0);
    r0["audit"]["kernelsPassed"] = Value::Null;
    let (rp0, ip0) = write_pair(&tmp.0, "mk0", &r0, i0);
    let s0 = build_statement(&mk_inputs(rp0, Some(ip0))).expect("build mk0");
    assert_eq!(s0.scrutiny, ScrutinyLevel::KernelReplayed);

    // Any single non-null key with empty kernelsPassed caps at KernelChecked.
    for (tag, key, rval, ikey, ival) in [
        ("skip", "kernelsSkipped", json!(["nanoda"]), "kernels_skipped", json!(["nanoda"])),
        ("mode", "auditMode", json!("strict"), "audit_mode", json!("strict")),
        ("quorum", "paranoidQuorum", json!(false), "paranoid_quorum", json!(false)),
    ] {
        let (mut r, mut i) = fixture_pair();
        clear_mk(&mut r, &mut i);
        r["audit"][key] = rval;
        i["receipt"][ikey] = ival;
        let (rp, ip) = write_pair(&tmp.0, tag, &r, i);
        let s = build_statement(&mk_inputs(rp, Some(ip))).expect(tag);
        assert_eq!(s.scrutiny, ScrutinyLevel::KernelChecked, "key {key}");
    }
}

#[test]
fn diff_risk_multiset_surface_specs_contracts_and_sources_edges() {
    let tmp = TempDir::new("diff");
    let (raw, insp) = fixture_pair();
    let (rp, ip) = write_pair(&tmp.0, "base", &raw, insp);
    let mut base = build_statement(&mk_inputs(rp, Some(ip))).expect("base");
    base.field_provenance.insert("claim.rust_surface_specs".into(), ProvenanceLabel::SidecarBound);
    base.field_provenance.insert("claim.expanded_contracts".into(), ProvenanceLabel::SidecarBound);

    let spec = RustSurfaceSpec {
        source_path: "src/lib.rs".into(),
        item_name: "f".into(),
        context: None,
        ordinal: 0,
        attributes: vec!["#[anneal::spec(ensures(true))]".into()],
        spec_lines: 1,
        rust_code_lines: 1,
        spec_longer_than_code: false,
        provenance: ProvenanceLabel::SidecarBound,
    };
    let contract = ExpandedContract {
        identity: "crate::f".into(),
        signature: Some("fn f()".into()),
        safety_pre: None,
        behavior_pre: None,
        post_return: Some("true".into()),
        max_steps: None,
        terminates: true,
        no_unwind: true,
        no_abort: true,
        require_inhabited: true,
    };
    let src_digest = SourceDigest { relative_path: "src/extra.rs".into(), sha256: "a".repeat(64) };

    // 0 -> 1 multiset item omits '(count 0 -> 1)'; add spec/contract/source.
    let mut head_add = base.clone();
    head_add.assumptions.spec_warnings.push("Sw1".into());
    head_add.claim.rust_surface_specs.push(spec.clone());
    head_add.claim.expanded_contracts.push(contract.clone());
    head_add.subject.source_digests.push(src_digest.clone());
    let d_add = diff_statements_unverified(&base, &head_add);
    assert!(
        d_add
            .changes
            .iter()
            .any(|c| c.field == "assumptions.spec_warnings"
                && c.head_value.as_deref() == Some("Sw1"))
    );
    assert!(d_add.changes.iter().any(|c| c.summary == "added Rust surface spec"));
    assert!(d_add.changes.iter().any(|c| c.summary == "added expanded contract"));
    assert!(
        d_add
            .changes
            .iter()
            .any(|c| c.summary == "added source" && c.target.as_deref() == Some("src/extra.rs"))
    );

    // Identical contract emits zero changes; removals emit removal entries.
    let mut base_rich = base.clone();
    base_rich.claim.rust_surface_specs.push(spec);
    base_rich.claim.expanded_contracts.push(contract);
    base_rich.subject.source_digests.push(src_digest);

    let d_same = diff_statements_unverified(&base_rich, &base_rich);
    assert!(!d_same.changes.iter().any(|c| c.field == "claim.expanded_contracts"));

    let d_rem = diff_statements_unverified(&base_rich, &base);
    assert!(d_rem.changes.iter().any(|c| c.summary == "removed Rust surface spec"));
    assert!(d_rem.changes.iter().any(|c| c.summary == "removed expanded contract"));
    assert!(
        d_rem
            .changes
            .iter()
            .any(|c| c.summary == "removed source" && c.target.as_deref() == Some("src/extra.rs"))
    );
}
