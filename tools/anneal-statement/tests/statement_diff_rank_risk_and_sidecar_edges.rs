// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-statement` diff logic covering live receipt
//! provenance preservation, qualifier and relation rankings, non-vacuity and
//! trusted-base transitions, sidecar parity and bloat edges, risk multiset
//! multiplicity tracking, and mixed-envelope horizon comparisons.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{
    CorrespondenceQualifiers, DiffEntry, DiffSeverity, InspectSource, ModelSystemRelation,
    ProvenanceLabel, RenderInputs, SpecBloatWarning, StatementDiff, VerificationStatement,
    build_statement, diff_receipt_inputs, diff_statements_unverified,
    rust_spec::extract_rust_surface_specs,
    schema::{ExpandedContract, SourceDigest},
    sha256::sha256_hex,
};
use serde_json::{Value, json};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let p = format!("anneal-diff-edges-{tag}-{}-{id}", std::process::id());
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

fn mk_inputs(rp: PathBuf, ip: Option<PathBuf>, bin: Option<PathBuf>) -> RenderInputs {
    RenderInputs {
        receipt_path: rp,
        inspect_json_path: ip,
        cargo_anneal_bin: bin,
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
    build_statement(&mk_inputs(rp, Some(ip), None)).unwrap()
}

fn find_entry<'a>(diff: &'a StatementDiff, field: &str) -> &'a DiffEntry {
    diff.changes.iter().find(|c| c.field == field).unwrap_or_else(|| panic!("missing `{field}`"))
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

#[cfg(unix)]
#[test]
fn live_receipt_diff_preserves_receipt_provenance_on_changed_fields() {
    let tmp = TempDir::new("live");
    let (raw_b, insp_b) = fixture_pair();
    let (mut raw_h, mut insp_h) = fixture_pair();
    raw_h["configuration"]["crate_name"] = json!("zerocopy_alt");
    insp_h["receipt"]["crate_name"] = json!("zerocopy_alt");

    let (rb, ib) = write_pair(&tmp.0, "b", &raw_b, insp_b);
    let (rh, ih) = write_pair(&tmp.0, "h", &raw_h, insp_h);
    let (b_sha, h_sha) = (sha256_hex(&fs::read(&rb).unwrap()), sha256_hex(&fs::read(&rh).unwrap()));
    let diff_out = tmp.0.join("diff_out.json");
    let diff_json = json!({
        "base_receipt_sha256": b_sha,
        "head_receipt_sha256": h_sha,
        "base_invariant_violations": [],
        "head_invariant_violations": [],
        "base_unrecognized_fields": [],
        "head_unrecognized_fields": [],
        "has_regressions": false,
        "changes": [],
    });
    fs::write(&diff_out, serde_json::to_vec(&diff_json).unwrap()).unwrap();

    let bin = tmp.0.join("cargo-anneal");
    let (dp, rp, bp, hp) = (diff_out.display(), rb.display(), ib.display(), ih.display());
    let script = format!(
        "#!/bin/sh\nif [ \"$3\" = --diff ]; then cat \"{dp}\"; exit 0; fi\n\
         [ \"$3\" = \"{rp}\" ] && cat \"{bp}\" || cat \"{hp}\"\nexit 0\n"
    );
    write_stub_bin(&bin, &script);

    let bi = mk_inputs(rb, None, Some(bin.clone()));
    let hi = mk_inputs(rh, None, Some(bin));
    let diff = diff_receipt_inputs(&bi, &hi).expect("live receipt diff");
    assert!(diff.verified_from_receipts);
    let entry = find_entry(&diff, "subject.crate_name");
    assert_eq!(entry.severity, DiffSeverity::Change);
    assert_eq!(entry.base_value.as_deref(), Some("zerocopy"));
    assert_eq!(entry.head_value.as_deref(), Some("zerocopy_alt"));
    assert_eq!(entry.provenance, Some(ProvenanceLabel::Receipt));
}

#[test]
fn diff_rank_qualifiers_relations_non_vacuity_and_trusted_base_edges() {
    let tmp = TempDir::new("rank");
    let base = base_statement(&tmp.0);
    let d = diff_statements_unverified;

    // Pair 1: absent label, assumed_seams, homomorphism -> embedding,
    // clean -> warnings-present, Supplied -> Live, sandbox, opt, replayed.
    let mut b1 = base.clone();
    b1.field_provenance.insert("claim.lean_names".into(), ProvenanceLabel::SidecarBound);
    b1.semantics.correspondence_qualifiers = Some(CorrespondenceQualifiers {
        choice_total: true,
        assumed_seams: vec!["seam_a".into()],
        scope_kind: "full_gate".into(),
    });
    b1.semantics.model_system_relation = Some(mk_rel("homomorphism", None));
    b1.non_vacuity.status = "clean".into();
    b1.inspect_source = InspectSource::Supplied;
    b1.trusted_base.elaboration_sandbox = "none".into();
    b1.trusted_base.opt_level = 2;
    b1.trusted_base.replayed_declarations = 1;

    let mut h1 = b1.clone();
    h1.field_provenance.remove("claim.lean_names");
    h1.semantics.correspondence_qualifiers.as_mut().unwrap().assumed_seams = vec!["seam_b".into()];
    h1.semantics.model_system_relation = Some(mk_rel("embedding", None));
    h1.non_vacuity.status = "warnings-present".into();
    h1.inspect_source = InspectSource::Live;
    h1.trusted_base.elaboration_sandbox = "seccomp".into();
    h1.trusted_base.opt_level = 0;
    h1.trusted_base.replayed_declarations = 2;

    let d1 = d(&b1, &h1);
    let lean_e = find_entry(&d1, "claim.lean_names");
    assert_eq!(lean_e.base_value.as_deref(), Some("sidecar-bound"));
    assert_eq!(lean_e.head_value.as_deref(), Some("absent"));
    for (f, exp) in [
        ("claim.lean_names", DiffSeverity::Regression),
        ("semantics.correspondence_qualifiers", DiffSeverity::Regression),
        ("semantics.model_system_relation", DiffSeverity::Regression),
        ("non_vacuity.status", DiffSeverity::Regression),
        ("inspect_source", DiffSeverity::Improvement),
        ("trusted_base.elaboration_sandbox", DiffSeverity::Improvement),
        ("trusted_base.opt_level", DiffSeverity::Improvement),
        ("trusted_base.replayed_declarations", DiffSeverity::Change),
    ] {
        assert_eq!(find_entry(&d1, f).severity, exp, "{f}");
    }

    // Pair 2: qualifier rank, claim_kind None -> exact_refines,
    // Live -> Supplied, selected_unit -> crate, custom -> no-warnings.
    let mut b2 = base.clone();
    b2.semantics.correspondence_claim_kind = None;
    b2.semantics.model_system_relation = Some(mk_rel("simulation", Some("wf_stutter")));
    b2.inspect_source = InspectSource::Live;
    b2.subject.scope_kind = "selected_unit".into();
    b2.non_vacuity.status = "custom".into();

    let mut h2 = b2.clone();
    h2.semantics.correspondence_claim_kind = Some("exact_refines".into());
    h2.semantics.model_system_relation = Some(mk_rel("simulation", Some("stutter")));
    h2.inspect_source = InspectSource::Supplied;
    h2.subject.scope_kind = "crate".into();
    h2.non_vacuity.status = "no-warnings".into();

    let d2 = d(&b2, &h2);
    for (f, exp) in [
        ("semantics.correspondence_claim_kind", DiffSeverity::Improvement),
        ("semantics.model_system_relation", DiffSeverity::Regression),
        ("inspect_source", DiffSeverity::Regression),
        ("subject.scope_kind", DiffSeverity::Improvement),
        ("non_vacuity.status", DiffSeverity::Improvement),
    ] {
        assert_eq!(find_entry(&d2, f).severity, exp, "{f}");
    }

    // Pair 3: custom -> warnings-present yields Change (not Regression).
    let mut b3 = base.clone();
    b3.non_vacuity.status = "custom".into();
    let mut h3 = base;
    h3.non_vacuity.status = "warnings-present".into();
    let d3 = d(&b3, &h3);
    assert_eq!(find_entry(&d3, "non_vacuity.status").severity, DiffSeverity::Change);
}

#[test]
fn diff_sidecar_parity_bloat_warnings_and_rust_surface_spec_edges() {
    let tmp = TempDir::new("sidecar");
    let base = base_statement(&tmp.0);
    let d = diff_statements_unverified;

    // Omitting provenance keys skips rust_surface_specs and expanded_contracts.
    let mut b_omit = base.clone();
    b_omit.field_provenance.remove("claim.rust_surface_specs");
    b_omit.field_provenance.remove("claim.expanded_contracts");
    let mut h_omit = b_omit.clone();
    let specs = extract_rust_surface_specs(
        "src/a.rs",
        "#[anneal::pure] fn f() {}",
        ProvenanceLabel::SidecarBound,
    );
    h_omit.claim.rust_surface_specs = specs.clone();
    h_omit.claim.expanded_contracts.push(ExpandedContract {
        identity: "id".into(),
        signature: None,
        safety_pre: None,
        behavior_pre: None,
        post_return: None,
        max_steps: None,
        terminates: true,
        no_unwind: true,
        no_abort: true,
        require_inhabited: true,
        is_unsafe: None,
        normative_verified: None,
    });
    let d_omit = d(&b_omit, &h_omit);
    assert!(d_omit.changes.iter().all(|c| c.field != "claim.rust_surface_specs"));
    assert!(d_omit.changes.iter().all(|c| c.field != "claim.expanded_contracts"));

    // Bound rust_surface_specs, bloat removal/parity/rust_code_lines, digests.
    let mk_warn = |rust_code_lines| SpecBloatWarning {
        source_path: "src/a.rs".into(),
        item_name: "f".into(),
        context: None,
        ordinal: 0,
        spec_lines: 4,
        rust_code_lines,
    };
    let mut b = base.clone();
    b.field_provenance.insert("claim.rust_surface_specs".into(), ProvenanceLabel::SidecarBound);
    b.field_provenance.insert("claim.spec_bloat_warnings".into(), ProvenanceLabel::SidecarBound);
    b.claim.rust_surface_specs = specs;
    b.claim.spec_bloat_warnings = vec![mk_warn(2)];

    let mut h_rem = b.clone();
    h_rem.claim.spec_bloat_warnings.clear();
    let dig = "a".repeat(64);
    h_rem.subject.source_digests =
        vec![SourceDigest { relative_path: "src/byte_slice.rs".into(), sha256: dig.clone() }];
    let d_rem = d(&b, &h_rem);
    assert!(d_rem.changes.iter().all(|c| c.field != "claim.rust_surface_specs"));
    let bw_rem = find_entry(&d_rem, "claim.spec_bloat_warnings");
    assert_eq!((bw_rem.severity, bw_rem.head_value.as_ref()), (DiffSeverity::Improvement, None));
    let sd_e = find_entry(&d_rem, "subject.source_digests");
    assert_eq!(
        (sd_e.severity, sd_e.head_value.as_deref()),
        (DiffSeverity::Change, Some(dig.as_str()))
    );

    let d_same = d(&b, &b);
    assert!(d_same.changes.iter().all(|c| c.field != "claim.spec_bloat_warnings"));

    let mut h_lines = b.clone();
    h_lines.claim.spec_bloat_warnings = vec![mk_warn(3)];
    let d_lines = d(&b, &h_lines);
    let bw_lines = find_entry(&d_lines, "claim.spec_bloat_warnings");
    assert_eq!(bw_lines.severity, DiffSeverity::Change);
    assert_eq!(bw_lines.head_value.as_deref(), Some("spec=4 lines > code=3 lines"));
}

#[test]
fn diff_monotonic_risk_multiset_add_remove_and_multiplicity_edges() {
    let tmp = TempDir::new("multiset");
    let base = base_statement(&tmp.0);
    let with_sw = |sw: &[&str]| {
        let mut s = base.clone();
        s.assumptions.spec_warnings = sw.iter().map(|w| (*w).to_owned()).collect();
        s
    };

    let d_rem = diff_statements_unverified(&with_sw(&["Sw1", "Sw2"]), &with_sw(&["Sw1"]));
    let e_rem = find_entry(&d_rem, "assumptions.spec_warnings");
    assert_eq!(e_rem.severity, DiffSeverity::Improvement);
    assert_eq!(e_rem.base_value.as_deref(), Some("Sw2"));

    assert!(diff_statements_unverified(&with_sw(&["Sw1"]), &with_sw(&["Sw1"])).changes.is_empty());

    let d_add2 = diff_statements_unverified(&with_sw(&[]), &with_sw(&["Sw1", "Sw1"]));
    let e_add2 = find_entry(&d_add2, "assumptions.spec_warnings");
    assert_eq!(e_add2.severity, DiffSeverity::Regression);
    assert_eq!(e_add2.base_value, None);
    assert_eq!(e_add2.head_value.as_deref(), Some("Sw1 (count 0 -> 2)"));

    let d_inc = diff_statements_unverified(&with_sw(&["Sw1"]), &with_sw(&["Sw1", "Sw1"]));
    let e_inc = find_entry(&d_inc, "assumptions.spec_warnings");
    assert_eq!(e_inc.severity, DiffSeverity::Regression);
    assert_eq!(e_inc.base_value.as_deref(), Some("1"));

    let d_rem2 = diff_statements_unverified(&with_sw(&["Sw1", "Sw1"]), &with_sw(&[]));
    let e_rem2 = find_entry(&d_rem2, "assumptions.spec_warnings");
    assert_eq!(e_rem2.severity, DiffSeverity::Improvement);
    assert_eq!(e_rem2.base_value.as_deref(), Some("Sw1 (count 2 -> 0)"));
    assert_eq!(e_rem2.head_value, None);

    let d_dec = diff_statements_unverified(&with_sw(&["Sw1", "Sw1"]), &with_sw(&["Sw1"]));
    let e_dec = find_entry(&d_dec, "assumptions.spec_warnings");
    assert_eq!(e_dec.severity, DiffSeverity::Improvement);
    assert_eq!(e_dec.head_value.as_deref(), Some("1"));
}

#[test]
fn diff_claim_kinds_mixed_envelope_horizon_k_and_added_kind_edges() {
    let tmp = TempDir::new("claims");
    let base = base_statement(&tmp.0);

    let mut b_mix = base.clone();
    b_mix.claim.envelope_present = true;
    b_mix.semantics.mir_profile_version = None;
    b_mix.claim.kinds = vec!["UB-freedom".into()];
    let mut h_mix = base.clone();
    h_mix.claim.envelope_present = false;
    h_mix.semantics.mir_profile_version = Some(1);
    h_mix.claim.kinds = vec!["UB-freedom".into(), "panic-freedom".into()];
    let d_mix = diff_statements_unverified(&b_mix, &h_mix);
    let ck_mix = find_entry(&d_mix, "claim.kinds");
    assert_eq!(ck_mix.severity, DiffSeverity::Improvement);
    assert_eq!(ck_mix.head_value.as_deref(), Some("panic-freedom"));

    let mk_ck = |kinds: &[&str]| {
        let mut s = base.clone();
        s.claim.kinds = kinds.iter().map(|k| (*k).to_owned()).collect();
        s
    };
    let d_k = diff_statements_unverified(
        &mk_ck(&["UB-freedom (bounded k=5)"]),
        &mk_ck(&["UB-freedom (bounded k=10)"]),
    );
    assert_eq!(find_entry(&d_k, "claim.kinds").severity, DiffSeverity::Improvement);

    let d_part = diff_statements_unverified(
        &mk_ck(&["UB-freedom (bounded k=5, partial)"]),
        &mk_ck(&["UB-freedom (bounded k=5)"]),
    );
    assert_eq!(find_entry(&d_part, "claim.kinds").severity, DiffSeverity::Improvement);
}
