// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering CLI help handling, schema qualifier predicates,
//! markdown rendering sanitization and fencing, diff ranking and provenance
//! selection, Rust spec block scanning, and receipt input edge cases.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{
    CorrespondenceQualifiers, DiffSeverity, HorizonRecord, ModelSystemRelation, ProvenanceLabel,
    RenderInputs, SpecBloatWarning, VerificationStatement, build_statement, diff_receipt_inputs,
    diff_statements_unverified, render_statement_markdown, rust_spec::extract_rust_surface_specs,
    sha256::sha256_hex,
};
use serde_json::{Value, json};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let p = format!("anneal-stmt-edges-{tag}-{}-{id}", std::process::id());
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

fn base_statement(dir: &Path) -> VerificationStatement {
    let (raw, insp) = fixture_pair();
    let (rp, ip) = write_pair(dir, "base", &raw, insp);
    build_statement(&mk_inputs(rp, Some(ip))).unwrap()
}

fn mk_rel(kind: &str, qualifier: Option<&str>) -> ModelSystemRelation {
    ModelSystemRelation {
        kind: kind.into(),
        direction: "bidirectional".into(),
        qualifier: qualifier.map(str::to_owned),
        anchored_at: None,
        licensed_claim_shapes: vec![],
        unmodeled_downstream: vec![],
    }
}

#[test]
fn cli_empty_and_help_flags_exit_zero_with_usage() {
    let bin = env!("CARGO_BIN_EXE_anneal-statement");
    for args in [&[][..], &["-h"][..], &["--help"][..]] {
        let out = Command::new(bin).args(args).output().unwrap();
        assert!(out.status.success(), "args {args:?}: {:?}", out.status);
        let stdout = String::from_utf8(out.stdout).unwrap();
        assert!(stdout.contains("Usage:"), "{args:?}: {stdout}");
    }
}

fn mk_qual(choice_total: bool, scope_kind: &str) -> CorrespondenceQualifiers {
    CorrespondenceQualifiers { choice_total, assumed_seams: vec![], scope_kind: scope_kind.into() }
}

#[test]
fn schema_horizon_and_correspondence_qualifier_predicates() {
    assert!(!HorizonRecord::Unbounded.is_restricted());
    assert!(HorizonRecord::Bounded { k: 4 }.is_restricted());
    assert!(HorizonRecord::Unknown { raw_kind: "ext".into() }.is_restricted());
    assert!(
        !mk_qual(true, "full_gate").is_qualified() && mk_qual(false, "full_gate").is_qualified()
    );
    assert!(mk_qual(true, "partial_gate").is_qualified());
}

#[test]
fn render_sanitization_backtick_fences_quorum_and_opt_level() {
    let tmp = TempDir::new("render");
    let mut s1 = base_statement(&tmp.0);
    s1.subject.crate_name = "x\x07y".into();
    s1.trusted_base.assurance_stage = Some("a\x07b".into());
    s1.assumptions.assumed_stubs = vec!["`lead".into(), "tail`".into()];
    s1.reproduce = "echo ```hi```".into();
    s1.trusted_base.audit_mode = Some("ndjson_comparator".into());
    s1.trusted_base.paranoid_quorum = Some(true);
    s1.trusted_base.kernels_passed = vec!["lean4".into(), "nanoda_bin".into()];
    s1.trusted_base.opt_level = 0;
    s1.trusted_base.mir_preserve_ub = true;
    s1.trusted_base.debug_assertions = false;
    s1.trusted_base.overflow_checks = false;

    let md1 = render_statement_markdown(&s1);
    assert!(!md1.contains('\x07') && md1.contains("`ab`") && md1.contains("`xy`"));
    assert!(md1.contains("`` `lead ``") && md1.contains("`` tail` ``"));
    assert!(md1.contains("````sh\necho ```hi```\n````"));
    assert!(md1.contains("| `[receipt-supplied \u{2014} NOT live-verified]` |"));
    assert!(md1.contains("quorum passed") && !md1.contains("Non-standard capture config:"));

    let mut s2 = s1.clone();
    s2.reproduce = "echo ok".into();
    s2.trusted_base.opt_level = 2;
    s2.trusted_base.audit_mode = Some("strict".into());
    let md2 = render_statement_markdown(&s2);
    assert!(md2.contains("```sh\necho ok\n```") && !md2.contains("quorum passed"));
    assert!(md2.contains("paranoid flag set") && md2.contains("Non-standard capture config:"));
    assert!(md2.contains("`opt_level=2`"));

    let mut s3 = s1;
    s3.trusted_base.kernels_passed = vec!["lean4".into()];
    assert!(!render_statement_markdown(&s3).contains("quorum passed"));
}

#[test]
fn diff_ranking_qualifiers_relations_and_claim_strength() {
    let tmp = TempDir::new("diff");
    let base = base_statement(&tmp.0);
    let d = diff_statements_unverified;
    let mut b = base.clone();
    b.field_provenance.insert("claim.lean_names".into(), ProvenanceLabel::SidecarBound);
    b.field_provenance.insert("claim.spec_bloat_warnings".into(), ProvenanceLabel::SidecarBound);
    b.trusted_base.assurance_stage = Some("stage1_audited".into());
    b.semantics.correspondence_qualifiers = Some(mk_qual(true, "full_gate"));
    b.semantics.correspondence_claim_kind = Some("exact_refines".into());
    b.semantics.model_system_relation = Some(mk_rel("embedding", None));
    b.semantics.correspondence_model_system_relation = Some(mk_rel("simulation", None));
    b.trusted_base.paranoid_quorum = Some(false);

    let mut h = b.clone();
    h.field_provenance.insert("claim.lean_names".into(), ProvenanceLabel::SidecarUnbound);
    h.trusted_base.assurance_stage = Some("stage0_alpha".into());
    h.semantics.correspondence_qualifiers = Some(mk_qual(false, "full_gate"));
    h.semantics.correspondence_claim_kind = Some("sound_refines".into());
    h.semantics.model_system_relation = Some(mk_rel("none", None));
    h.semantics.correspondence_model_system_relation = Some(mk_rel("abstraction", None));
    h.trusted_base.paranoid_quorum = Some(true);
    h.claim.spec_bloat_warnings.push(SpecBloatWarning {
        source_path: "src/lib.rs".into(),
        item_name: "f".into(),
        context: None,
        ordinal: 0,
        spec_lines: 4,
        rust_code_lines: 2,
    });

    let sev = |df: &anneal_statement::StatementDiff, f: &str| {
        df.changes.iter().find(|c| c.field == f).unwrap().severity
    };
    let d1 = d(&b, &h);
    for (f, exp) in [
        ("claim.lean_names", DiffSeverity::Regression),
        ("trusted_base.assurance_stage", DiffSeverity::Regression),
        ("semantics.correspondence_qualifiers", DiffSeverity::Regression),
        ("semantics.correspondence_claim_kind", DiffSeverity::Regression),
        ("semantics.model_system_relation", DiffSeverity::Regression),
        ("semantics.correspondence_model_system_relation", DiffSeverity::Regression),
        ("trusted_base.paranoid_quorum", DiffSeverity::Improvement),
        ("claim.spec_bloat_warnings", DiffSeverity::Regression),
    ] {
        assert_eq!(sev(&d1, f), exp, "{f}");
    }

    let mut eq = b.clone();
    let eq_q = eq.semantics.correspondence_qualifiers.as_mut().unwrap();
    (eq_q.scope_kind, eq_q.assumed_seams) = ("partial_gate".into(), vec!["s".into()]);
    eq.semantics.correspondence_claim_kind = Some("pure_spec_agreement".into());
    eq.semantics.model_system_relation = Some(mk_rel("abstraction", None));
    let mut eq_h = eq.clone();
    eq_h.semantics.correspondence_qualifiers.as_mut().unwrap().assumed_seams.clear();
    eq_h.semantics.correspondence_claim_kind = Some("other".into());
    eq_h.semantics.model_system_relation = Some(mk_rel("abstraction", Some("stutter")));
    assert!(!d(&eq, &eq_h).has_regressions);

    let mut up = b.clone();
    up.semantics.correspondence_qualifiers = Some(mk_qual(true, "partial_gate"));
    assert!(d(&b, &up).has_regressions);
    let d_up = d(&eq, &up);
    assert_eq!(sev(&d_up, "semantics.model_system_relation"), DiffSeverity::Regression);
    assert_eq!(sev(&d_up, "semantics.correspondence_claim_kind"), DiffSeverity::Improvement);

    let with_rel = |r| {
        let mut s = base.clone();
        s.semantics.model_system_relation = r;
        s
    };
    assert!(d(&with_rel(None), &with_rel(Some(mk_rel("none", None)))).has_regressions);
    let (s_st, s_no) = (mk_rel("simulation", Some("stutter")), mk_rel("simulation", None));
    assert!(d(&with_rel(Some(s_st)), &with_rel(Some(s_no))).has_regressions);

    let (mut ne0, mut ne2) = (base.clone(), base.clone());
    (ne0.claim.envelope_present, ne2.claim.envelope_present) = (false, false);
    (ne0.semantics.mir_profile_version, ne2.semantics.mir_profile_version) = (None, Some(2));
    let has_mis = |df: anneal_statement::StatementDiff| {
        df.changes.iter().any(|c| c.field == "claim.kinds" && c.summary.contains("mismatch"))
    };
    assert!(has_mis(d(&ne0, &ne2)));
    let mut ne2p = ne2.clone();
    ne2p.claim.kinds = vec!["UB-freedom".into(), "panic-freedom".into()];
    assert!(!has_mis(d(&ne2, &ne2p)));

    let mk = |k: &str| {
        let mut s = base.clone();
        s.claim.kinds = vec![k.into()];
        s
    };
    let (unk, bnd, unb) =
        (mk("UB-freedom (horizon unknown:ext)"), mk("UB-freedom (bounded k=4)"), mk("UB-freedom"));
    assert_eq!(d(&unk, &bnd).changes[0].severity, DiffSeverity::Improvement);
    assert_eq!(d(&bnd, &unk).changes[0].severity, DiffSeverity::Regression);
    assert_eq!(d(&bnd, &unb).changes[0].severity, DiffSeverity::Improvement);
    assert_eq!(d(&unb, &bnd).changes[0].severity, DiffSeverity::Regression);
    assert_eq!(d(&mk("UB-freedom (tainted)"), &unb).changes[0].severity, DiffSeverity::Improvement);
    assert!(d(&unb, &unb).changes.is_empty());
}

#[cfg(unix)]
#[test]
fn live_receipt_diff_tier_a_parity_and_weaker_provenance() {
    let tmp = TempDir::new("live");
    let (mut raw_b, mut insp_b) = fixture_pair();
    let (mut raw_h, mut insp_h) = fixture_pair();
    for (r, i) in [(&mut raw_b, &mut insp_b), (&mut raw_h, &mut insp_h)] {
        r["configuration"]["panic"] = json!("unwind");
        r["audit"]["specificationEnvelope"] = Value::Null;
        i["receipt"]["panic"] = json!("unwind");
        i["receipt"]["specification_envelope"] = Value::Null;
    }
    raw_b["audit"]["mirProfileVersion"] = Value::Null;
    raw_h["audit"]["mirProfileVersion"] = json!(2);
    let cap_bytes = br#"{"program":{"mir_profile_version":1}}"#;
    let cap_path = tmp.0.join("capture.json");
    fs::write(&cap_path, cap_bytes).unwrap();
    let cap_sha = sha256_hex(cap_bytes);
    raw_b["capture_sha256"] = json!(cap_sha);
    raw_b["audit"]["bindings"]["captureSha256"] = json!(cap_sha);
    insp_b["receipt"]["capture_sha256"] = json!(cap_sha);

    let (rb, ib) = write_pair(&tmp.0, "b", &raw_b, insp_b);
    let (rh, ih) = write_pair(&tmp.0, "h", &raw_h, insp_h);
    let (b_sha, h_sha) = (sha256_hex(&fs::read(&rb).unwrap()), sha256_hex(&fs::read(&rh).unwrap()));
    let diff_out = tmp.0.join("diff_out.json");
    let bin = tmp.0.join("cargo-anneal");
    let (dp, rp, bp, hp) = (diff_out.display(), rb.display(), ib.display(), ih.display());
    let script = format!(
        "#!/bin/sh\nif [ \"$3\" = --diff ]; then cat \"{dp}\"; exit 0; fi\n\
         [ \"$3\" = \"{rp}\" ] && cat \"{bp}\" || cat \"{hp}\"\nexit 0\n"
    );
    write_stub_bin(&bin, &script);

    let mut bi = mk_inputs(rb.clone(), None);
    bi.cargo_anneal_bin = Some(bin.clone());
    bi.capture_json_path = Some(cap_path);
    let mut hi = mk_inputs(rh.clone(), None);
    hi.cargo_anneal_bin = Some(bin.clone());

    let tier_a = json!([{"tier": "tier_a", "field": "k", "note": "n", "base": "1", "head": "0"}]);
    let mk_diff = |bs: &str, hs: &str| {
        json!({
            "base_receipt_sha256": bs, "head_receipt_sha256": hs,
            "base_invariant_violations": [], "head_invariant_violations": [],
            "base_unrecognized_fields": [], "head_unrecognized_fields": [],
            "has_regressions": false, "changes": tier_a,
        })
    };
    fs::write(&diff_out, serde_json::to_vec(&mk_diff(&b_sha, &h_sha)).unwrap()).unwrap();
    let d_entry = diff_receipt_inputs(&bi, &hi).expect("live receipt diff");
    let ck = d_entry.changes.iter().find(|c| c.field == "claim.kinds").unwrap();
    assert_eq!(ck.provenance, Some(ProvenanceLabel::SidecarBound));

    fs::write(&diff_out, serde_json::to_vec(&mk_diff(&h_sha, &h_sha)).unwrap()).unwrap();
    let d_ta = diff_receipt_inputs(&hi, &hi).expect("identical live receipt diff");
    assert!(d_ta.has_regressions && d_ta.changes.iter().any(|c| c.field == "inspect_diff.k"));

    // Mixed Live/Supplied pairs must not invoke `--diff`.
    fs::write(&diff_out, b"not json").unwrap();
    let mut hi_sup = mk_inputs(rh, Some(ih));
    hi_sup.cargo_anneal_bin = Some(bin.clone());
    assert!(!diff_receipt_inputs(&bi, &hi_sup).unwrap().verified_from_receipts);
    let mut bi_sup = mk_inputs(rb, Some(ib));
    bi_sup.cargo_anneal_bin = Some(bin);
    assert!(!diff_receipt_inputs(&bi_sup, &hi).unwrap().verified_from_receipts);
}

#[test]
fn rust_spec_bloat_threshold_impl_mod_and_arrow_headers() {
    let src = "\
#[anneal::spec(ensures(a))]
fn eq_len() {}
#[anneal::spec(ensures(a))]
#[anneal::spec(ensures(b))]
fn longer() {}
#[anneal::spec(ensures(true))]
impl<F: Fn() -> u8, const N: usize = { 1 }> Foo<F, N> {
    #[anneal::spec(ensures(true))]
    fn arrow_fn() {}
}
#[anneal::spec(ensures(true))]
impl<const A: usize = m!(x => 1), const B: usize = { 2 }> Bar<A, B> {
    #[anneal::spec(ensures(true))]
    fn fat_arrow_fn() {}
}
#[anneal::spec(ensures(true))]
mod submod {
    #[anneal::spec(ensures(true))]
    fn mod_fn() {}
}
";
    let specs = extract_rust_surface_specs("src/lib.rs", src, ProvenanceLabel::SidecarBound);
    let get = |name: &str| specs.iter().find(|s| s.item_name == name).unwrap();
    assert!(!get("eq_len").spec_longer_than_code && get("longer").spec_longer_than_code);
    assert!(get("arrow_fn").context.as_deref().unwrap().contains("Foo<F, N>"));
    assert!(get("fat_arrow_fn").context.as_deref().unwrap().contains("Bar<A, B>"));
    assert_eq!(get("mod_fn").context.as_deref(), Some("mod submod"));
}

#[test]
fn inputs_law_heads_spec_warnings_null_and_abort_panic_mode() {
    let tmp = TempDir::new("inputs");
    let (mut raw, mut insp) = fixture_pair();
    let law = json!([{"head": "Spec.law", "target_const": "Foo.bar"}]);
    raw["audit"]["specificationEnvelope"]["law_heads"] = law.clone();
    let (rp1, ip1) = write_pair(&tmp.0, "law_mis", &raw, insp.clone());
    assert!(build_statement(&mk_inputs(rp1, Some(ip1))).unwrap_err().contains("law_heads"));

    insp["receipt"]["specification_envelope"]["law_heads"] = law;
    raw["audit"]["specWarnings"] = Value::Null;
    raw["spec_warnings"] = json!([{"code": "w1"}]);
    insp["receipt"]["spec_warnings"] = json!([{"code": "w1"}]);
    raw["audit"]["specificationEnvelope"]["entries"][0]["no_unwind"] = json!(false);
    insp["receipt"]["specification_envelope"]["entries"][0]["no_unwind"] = json!(false);
    let (rp2, ip2) = write_pair(&tmp.0, "ok_abort", &raw, insp.clone());
    let stmt = build_statement(&mk_inputs(rp2, Some(ip2))).expect("abort + null specWarnings");
    assert!(stmt.claim.kinds.iter().any(|k| k.starts_with("panic-freedom")));

    raw["audit"]["specWarnings"] = json!([{"code": "w2"}]);
    let (rp3, ip3) = write_pair(&tmp.0, "sw_mis", &raw, insp);
    assert!(build_statement(&mk_inputs(rp3, Some(ip3))).unwrap_err().contains("specWarnings"));
}
