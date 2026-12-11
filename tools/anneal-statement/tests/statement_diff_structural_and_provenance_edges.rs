// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-statement` diff binary-check,
//! mixed `inspect_source` provenance downgrade, scalar/trust-base severity
//! matrices, in-place sidecar diffs, and `is_relation_regression` edges.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{
    DiffEntry, DiffSeverity, ModelSystemRelation, ProvenanceLabel, RenderInputs, SpecBloatWarning,
    StatementDiff, VerificationStatement, build_statement, diff_receipt_inputs,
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
        let p = format!("anneal-stmt-diff-{tag}-{}-{id}", std::process::id());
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
fn write_stub_bin(path: &Path, json_path: &Path) {
    let body = format!("#!/bin/sh\ncat \"{}\"\nexit 0\n", json_path.display());
    fs::write(path, body).unwrap();
    assert!(Command::new("chmod").args(["0755"]).arg(path).status().unwrap().success());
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

fn find_entry<'a>(diff: &'a StatementDiff, field: &str) -> &'a DiffEntry {
    diff.changes.iter().find(|c| c.field == field).unwrap_or_else(|| panic!("missing `{field}`"))
}

fn find_target<'a>(diff: &'a StatementDiff, field: &str, target: &str) -> &'a DiffEntry {
    diff.changes
        .iter()
        .find(|c| c.field == field && c.target.as_deref() == Some(target))
        .unwrap_or_else(|| panic!("missing `{field}` target `{target}`"))
}

fn mk_contract(id: &str, max_steps: Option<&str>, terminates: bool) -> ExpandedContract {
    ExpandedContract {
        identity: id.into(),
        signature: None,
        safety_pre: None,
        behavior_pre: None,
        post_return: None,
        max_steps: max_steps.map(str::to_owned),
        terminates,
        no_unwind: true,
        no_abort: true,
        require_inhabited: true,
        is_unsafe: Some(false),
        normative_verified: Some(true),
    }
}

fn mk_rel(dir: &str, anch: Option<&str>, lic: &[&str], unm: &[&str]) -> ModelSystemRelation {
    ModelSystemRelation {
        kind: "simulation".into(),
        direction: dir.into(),
        qualifier: Some("lock_step".into()),
        anchored_at: anch.map(str::to_owned),
        licensed_claim_shapes: lic.iter().map(|s| (*s).to_owned()).collect(),
        unmodeled_downstream: unm.iter().map(|s| (*s).to_owned()).collect(),
    }
}

#[test]
fn diff_receipt_inputs_rejects_mismatched_bins_and_downgrades_mixed_inspect() {
    let tmp = TempDir::new("bins");
    let (raw_b, insp_b) = fixture_pair();
    let (mut raw_h, mut insp_h) = fixture_pair();
    raw_h["configuration"]["crate_name"] = json!("zerocopy_alt");
    insp_h["receipt"]["crate_name"] = json!("zerocopy_alt");
    let (rb, ib) = write_pair(&tmp.0, "b", &raw_b, insp_b);
    let (rh, ih) = write_pair(&tmp.0, "h", &raw_h, insp_h);

    let err = diff_receipt_inputs(
        &mk_inputs(rb.clone(), None, Some(tmp.0.join("bin_a"))),
        &mk_inputs(rh.clone(), None, Some(tmp.0.join("bin_b"))),
    )
    .expect_err("mismatched cargo_anneal_bin must fail closed");
    assert!(err.contains("must specify the same `cargo_anneal_bin`"), "{err}");

    #[cfg(unix)]
    {
        let bin_b = tmp.0.join("cargo-anneal-b");
        let bin_h = tmp.0.join("cargo-anneal-h");
        write_stub_bin(&bin_b, &ib);
        write_stub_bin(&bin_h, &ih);

        let d_live_to_sup = diff_receipt_inputs(
            &mk_inputs(rb.clone(), None, Some(bin_b)),
            &mk_inputs(rh.clone(), Some(ih), None),
        )
        .expect("Live -> Supplied receipt diff");
        assert!(!d_live_to_sup.verified_from_receipts);
        assert_eq!(find_entry(&d_live_to_sup, "inspect_source").severity, DiffSeverity::Regression);
        assert_eq!(find_entry(&d_live_to_sup, "subject.crate_name").severity, DiffSeverity::Change);
        assert!(
            d_live_to_sup
                .changes
                .iter()
                .all(|c| c.provenance == Some(ProvenanceLabel::SidecarUnbound))
        );

        let d_sup_to_live =
            diff_receipt_inputs(&mk_inputs(rb, Some(ib), None), &mk_inputs(rh, None, Some(bin_h)))
                .expect("Supplied -> Live receipt diff");
        assert!(!d_sup_to_live.verified_from_receipts);
        assert_eq!(
            find_entry(&d_sup_to_live, "inspect_source").severity,
            DiffSeverity::Improvement
        );
        assert!(
            d_sup_to_live
                .changes
                .iter()
                .all(|c| c.provenance == Some(ProvenanceLabel::SidecarUnbound))
        );
    }
}

fn base_statement(dir: &Path) -> VerificationStatement {
    let (raw, insp) = fixture_pair();
    let (rp, ip) = write_pair(dir, "base", &raw, insp);
    build_statement(&mk_inputs(rp, Some(ip), None)).unwrap()
}

#[test]
fn diff_scalar_and_trust_base_severity_matrix_covers_all_transitions() {
    let tmp = TempDir::new("scalars");
    let base = base_statement(&tmp.0);
    let d = diff_statements_unverified;

    let mut b_reg = base.clone();
    b_reg.subject.scope_kind = "crate".into();
    b_reg.trusted_base.experimental = false;
    b_reg.trusted_base.elaboration_sandbox = "linux_bwrap".into();
    b_reg.trusted_base.opt_level = 0;
    b_reg.trusted_base.debug_assertions = false;
    b_reg.trusted_base.overflow_checks = false;
    b_reg.trusted_base.replayed_declarations = 10;
    b_reg.trusted_base.paranoid_quorum = Some(true);
    b_reg.non_vacuity.spec_warning_count = 1;

    let mut h_reg = b_reg.clone();
    h_reg.subject.scope_kind = "selected_unit".into();
    h_reg.trusted_base.experimental = true;
    h_reg.trusted_base.elaboration_sandbox = "none".into();
    h_reg.trusted_base.opt_level = 2;
    h_reg.trusted_base.debug_assertions = true;
    h_reg.trusted_base.overflow_checks = true;
    h_reg.trusted_base.replayed_declarations = 0;
    h_reg.trusted_base.paranoid_quorum = None;
    h_reg.non_vacuity.spec_warning_count = 3;

    let (d_reg, d_imp) = (d(&b_reg, &h_reg), d(&h_reg, &b_reg));
    for (field, reg, imp) in [
        ("subject.scope_kind", DiffSeverity::Regression, DiffSeverity::Improvement),
        ("trusted_base.experimental", DiffSeverity::Regression, DiffSeverity::Improvement),
        ("trusted_base.elaboration_sandbox", DiffSeverity::Regression, DiffSeverity::Improvement),
        ("trusted_base.opt_level", DiffSeverity::Regression, DiffSeverity::Improvement),
        ("trusted_base.debug_assertions", DiffSeverity::Regression, DiffSeverity::Improvement),
        ("trusted_base.overflow_checks", DiffSeverity::Change, DiffSeverity::Change),
        ("trusted_base.replayed_declarations", DiffSeverity::Regression, DiffSeverity::Change),
        ("trusted_base.paranoid_quorum", DiffSeverity::Regression, DiffSeverity::Improvement),
        ("non_vacuity.spec_warning_count", DiffSeverity::Regression, DiffSeverity::Improvement),
    ] {
        assert_eq!(find_entry(&d_reg, field).severity, reg, "reg {field}");
        assert_eq!(find_entry(&d_imp, field).severity, imp, "imp {field}");
    }

    let mut b_chg = base.clone();
    b_chg.subject.scope_kind = "crate".into();
    b_chg.trusted_base.elaboration_sandbox = "linux_bwrap".into();
    b_chg.trusted_base.opt_level = 1;
    b_chg.trusted_base.replayed_declarations = 10;
    b_chg.trusted_base.paranoid_quorum = Some(false);
    b_chg.semantics.mir_profile_version = Some(1);
    b_chg.semantics.correspondence_inapplicable_reason = Some("reason_a".into());
    b_chg.semantics.upstream_repository = Some("repo_a".into());
    b_chg.semantics.upstream_commit = Some("aaa".into());
    b_chg.subject.spec_closure_sha256 = Some("0".repeat(64));

    let mut h_chg = b_chg.clone();
    h_chg.subject.scope_kind = "module_subset".into();
    h_chg.trusted_base.elaboration_sandbox = "linux_landlock_seccomp".into();
    h_chg.trusted_base.opt_level = 2;
    h_chg.trusted_base.replayed_declarations = 12;
    h_chg.trusted_base.paranoid_quorum = None;
    h_chg.claim.theorem = "AltTheorem".into();
    h_chg.claim.canonical_root = "alt::root".into();
    h_chg.claim.specification = "AltSpec".into();
    h_chg.semantics.mir_profile_version = Some(2);
    h_chg.semantics.profile_id = "profile_v2".into();
    h_chg.semantics.correspondence_inapplicable_reason = Some("reason_b".into());
    h_chg.semantics.upstream_repository = Some("repo_b".into());
    h_chg.semantics.upstream_commit = Some("bbb".into());
    h_chg.subject.spec_closure_sha256 = Some("1".repeat(64));

    let d_chg = d(&b_chg, &h_chg);
    for field in [
        "subject.scope_kind",
        "trusted_base.elaboration_sandbox",
        "trusted_base.opt_level",
        "trusted_base.replayed_declarations",
        "trusted_base.paranoid_quorum",
        "claim.theorem",
        "claim.canonical_root",
        "claim.specification",
        "semantics.mir_profile_version",
        "semantics.profile_id",
        "semantics.correspondence_inapplicable_reason",
        "semantics.upstream_repository",
        "semantics.upstream_commit",
        "subject.spec_closure_sha256",
    ] {
        assert_eq!(find_entry(&d_chg, field).severity, DiffSeverity::Change, "chg {field}");
    }
}

#[test]
fn diff_in_place_sidecars_and_relation_regression_edges() {
    let tmp = TempDir::new("sidecars");
    let mut b = base_statement(&tmp.0);
    for k in ["claim.spec_bloat_warnings", "claim.rust_surface_specs", "claim.expanded_contracts"] {
        b.field_provenance.insert(k.into(), ProvenanceLabel::SidecarBound);
    }
    let mk_bloat = |item: &str, ctx: Option<&str>, ord: usize, spec: usize| SpecBloatWarning {
        source_path: "src/a.rs".into(),
        item_name: item.into(),
        context: ctx.map(str::to_owned),
        ordinal: ord,
        spec_lines: spec,
        rust_code_lines: 3,
    };
    b.claim.spec_bloat_warnings = vec![mk_bloat("f", None, 0, 4)];
    let mk_spec = |item: &str, ctx: Option<&str>, attr: &str| RustSurfaceSpec {
        source_path: "src/a.rs".into(),
        item_name: item.into(),
        context: ctx.map(str::to_owned),
        ordinal: 0,
        attributes: vec![attr.into()],
        spec_lines: 1,
        rust_code_lines: 2,
        spec_longer_than_code: false,
        provenance: ProvenanceLabel::SidecarBound,
    };
    b.claim.rust_surface_specs =
        vec![mk_spec("g", Some("impl Foo"), "#[anneal::pure]"), mk_spec("old_fn", None, "#[a]")];
    b.claim.expanded_contracts =
        vec![mk_contract("fn_a", Some("10"), true), mk_contract("fn_old", None, false)];
    b.subject.source_digests = vec![
        SourceDigest { relative_path: "src/mod.rs".into(), sha256: "a".repeat(64) },
        SourceDigest { relative_path: "src/old.rs".into(), sha256: "b".repeat(64) },
    ];

    let mut h = b.clone();
    h.claim.spec_bloat_warnings =
        vec![mk_bloat("f", None, 0, 7), mk_bloat("g", Some("impl Foo"), 1, 9)];
    h.claim.rust_surface_specs =
        vec![mk_spec("g", Some("impl Foo"), "#[anneal::spec]"), mk_spec("new_fn", None, "#[b]")];
    h.claim.expanded_contracts =
        vec![mk_contract("fn_a", Some("25"), false), mk_contract("fn_new", None, true)];
    h.subject.source_digests = vec![
        SourceDigest { relative_path: "src/mod.rs".into(), sha256: "c".repeat(64) },
        SourceDigest { relative_path: "src/new.rs".into(), sha256: "d".repeat(64) },
    ];

    let diff = diff_statements_unverified(&b, &h);
    let bw = find_target(&diff, "claim.spec_bloat_warnings", "src/a.rs::f#0");
    assert_eq!(bw.severity, DiffSeverity::Change);
    assert_eq!(bw.head_value.as_deref(), Some("spec=7 lines > code=3 lines"));
    let bw_add = find_target(&diff, "claim.spec_bloat_warnings", "src/a.rs (impl Foo)::g#1");
    assert_eq!(bw_add.severity, DiffSeverity::Regression);

    for (field, target, summary) in [
        ("claim.rust_surface_specs", "src/a.rs (impl Foo)::g#0", "Rust surface spec changed"),
        ("claim.rust_surface_specs", "src/a.rs::new_fn#0", "added Rust surface spec"),
        ("claim.rust_surface_specs", "src/a.rs::old_fn#0", "removed Rust surface spec"),
        ("claim.expanded_contracts", "fn_a", "expanded contract changed"),
        ("claim.expanded_contracts", "fn_new", "added expanded contract"),
        ("claim.expanded_contracts", "fn_old", "removed expanded contract"),
        ("subject.source_digests", "src/mod.rs", "source digest changed"),
        ("subject.source_digests", "src/new.rs", "added source"),
        ("subject.source_digests", "src/old.rs", "removed source"),
    ] {
        let entry = find_target(&diff, field, target);
        assert_eq!((entry.severity, entry.summary.as_str()), (DiffSeverity::Change, summary));
    }

    let r = mk_rel;
    let chk_rel = |rb: ModelSystemRelation, rh: ModelSystemRelation, exp: DiffSeverity| {
        let (mut sb, mut sh) = (b.clone(), b.clone());
        sb.semantics.model_system_relation = Some(rb.clone());
        sh.semantics.model_system_relation = Some(rh.clone());
        sb.semantics.correspondence_model_system_relation = Some(rb);
        sh.semantics.correspondence_model_system_relation = Some(rh);
        let dr = diff_statements_unverified(&sb, &sh);
        assert_eq!(find_entry(&dr, "semantics.model_system_relation").severity, exp);
        assert_eq!(find_entry(&dr, "semantics.correspondence_model_system_relation").severity, exp);
    };
    let bi = "bidirectional";
    chk_rel(
        r(bi, Some("a"), &["s1"], &[]),
        r(bi, Some("b"), &["s1"], &[]),
        DiffSeverity::Regression,
    );
    chk_rel(r(bi, None, &["s1"], &[]), r(bi, Some("a"), &["s1"], &[]), DiffSeverity::Improvement);
    chk_rel(r(bi, None, &["s1", "s2"], &[]), r(bi, None, &["s1"], &[]), DiffSeverity::Regression);
    chk_rel(r(bi, None, &["s1"], &[]), r(bi, None, &["s1"], &["u1"]), DiffSeverity::Regression);
    chk_rel(r(bi, None, &["s1"], &[]), r("forward", None, &["s1"], &[]), DiffSeverity::Regression);
    chk_rel(
        r("forward", None, &["s1"], &[]),
        r("backward", None, &["s1"], &[]),
        DiffSeverity::Regression,
    );
    chk_rel(r("forward", None, &["s1"], &[]), r(bi, None, &["s1"], &[]), DiffSeverity::Improvement);
}
