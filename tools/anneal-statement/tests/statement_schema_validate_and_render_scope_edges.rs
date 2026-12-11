// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema validation, unknown-field rejection, and Markdown scope/diff edge
//! tests for `anneal-statement`.

#![forbid(unsafe_code)]

use anneal_statement::{
    render_diff_markdown, render_statement_markdown,
    schema::{
        DiffEntry, DiffSeverity, ExpandedContract, HorizonRecord, ProvenanceLabel,
        STATEMENT_DIFF_SCHEMA, STATEMENT_SCHEMA, StatementDiff, VerificationStatement,
    },
};

fn valid_contract(identity: &str) -> ExpandedContract {
    ExpandedContract {
        identity: identity.to_owned(),
        normative_verified: Some(true),
        is_unsafe: Some(false),
        signature: Some("fn f(x: u32) -> u32".to_owned()),
        safety_pre: None,
        behavior_pre: None,
        post_return: None,
        max_steps: None,
        terminates: true,
        no_unwind: true,
        no_abort: true,
        require_inhabited: true,
    }
}

fn valid_statement() -> VerificationStatement {
    let (h0, h1, h2) = ("0".repeat(64), "1".repeat(64), "2".repeat(64));
    let mut stmt: VerificationStatement = serde_json::from_value(serde_json::json!({
        "schema": STATEMENT_SCHEMA,
        "statement_sha256": "",
        "inspect_source": "live",
        "tainted": false,
        "subject": {
            "crate_name": "demo_crate", "scope_kind": "unit", "items": ["demo_crate::f"],
            "source_digests": [{"relative_path": "src/lib.rs", "sha256": h0}],
            "receipt_sha256": h0, "capture_sha256": h1, "request_sha256": h2,
            "specification_manifest_sha256": h0, "spec_closure_sha256": h1,
        },
        "claim": {
            "kinds": ["function"], "horizon": {"kind": "unbounded"}, "envelope_present": true,
            "theorem": "UnitTheoremV2", "canonical_root": "Trusted.CrateTheorem",
            "specification": "demo_crate::f", "claim_shapes": ["WellFormed"],
            "rust_surface_specs": [], "spec_bloat_warnings": [],
            "expanded_contracts": [valid_contract("demo_crate::f")],
            "lean_names": ["Spec.f"],
        },
        "assumptions": {
            "assumed_stubs": [], "external_contracts": [], "disclosed_gaps": [],
            "axioms": [], "permitted_axioms": [], "tcb_shims": [], "excluded_items": [],
            "scope_excluded_traits": [], "candidate_features": [],
            "observed_anneal_unstable_features": [], "correspondence_taint_reasons": [],
            "taint_reasons": [], "deferred": [], "spec_warnings": [],
        },
        "semantics": {
            "mir_profile_version": 3, "profile_id": "mir-v3",
            "profile_card_sha256": h0, "profile_card_declared_hash": h1,
            "correspondence_applicable": true, "correspondence_claim_kind": "full-gate",
            "correspondence_provenance_sha256": h2,
        },
        "trusted_base": {
            "root_manifest_sha256": h0,
            "root_manifest_entries": [{"path": "Cargo.toml", "sha256": h1}],
            "elaboration_sandbox": "bubblewrap", "experimental": false, "assurance_stage": "v2",
            "mir_preserve_ub": true, "opt_level": 0, "debug_assertions": true,
            "overflow_checks": true, "kernels_passed": ["lean4checker"],
            "kernels_skipped": [], "paranoid_quorum": true, "audit_mode": "strict",
            "replay": true, "exact_type": true, "replayed_declarations": 42,
            "capture_binary_sha256": h0, "model_manifest_sha256": h2,
        },
        "scrutiny": "multi-kernel-quorum",
        "non_vacuity": {
            "status": "inhabited", "spec_warning_count": 0,
            "waived_inhabitation_items": [], "refutations": [],
        },
        "reproduce": "cargo anneal inspect --receipt r.json",
        "field_provenance": {"claim.expanded_contracts": "receipt"},
    }))
    .expect("construct valid statement");
    stmt.statement_sha256 = stmt.compute_content_sha256().expect("compute hash");
    stmt
}

fn base_diff() -> StatementDiff {
    StatementDiff {
        schema: STATEMENT_DIFF_SCHEMA.to_owned(),
        verified_from_receipts: true,
        base_statement_sha256: "0".repeat(64),
        head_statement_sha256: "1".repeat(64),
        base_receipt_sha256: "2".repeat(64),
        head_receipt_sha256: "3".repeat(64),
        has_regressions: false,
        added_items: Vec::new(),
        removed_items: Vec::new(),
        unchanged_items: Vec::new(),
        changes: Vec::new(),
    }
}

fn diff_entry(
    severity: DiffSeverity,
    field: &str,
    summary: &str,
    target: Option<&str>,
    base_value: Option<&str>,
    head_value: Option<&str>,
    provenance: Option<ProvenanceLabel>,
) -> DiffEntry {
    DiffEntry {
        severity,
        field: field.to_owned(),
        summary: summary.to_owned(),
        target: target.map(str::to_owned),
        base_value: base_value.map(str::to_owned),
        head_value: head_value.map(str::to_owned),
        provenance,
    }
}

#[test]
fn validate_rejects_bad_schema_all_digest_fields_and_hash_drift() {
    let base = valid_statement();
    assert_eq!(base.validate(), Ok(()));

    let mut repro_changed = base.clone();
    repro_changed.reproduce = "/other/host/path/cargo anneal inspect".to_owned();
    assert_eq!(repro_changed.validate(), Ok(()));

    let mut bad_schema = base.clone();
    bad_schema.schema = "anneal-verification-statement/99".to_owned();
    let err = bad_schema.validate().expect_err("wrong schema must fail");
    assert!(err.contains("unsupported statement schema"), "unexpected err: {err}");

    let mut drifted = base.clone();
    drifted.subject.crate_name = "tampered_crate".to_owned();
    let err = drifted.validate().expect_err("mutated crate_name must fail");
    assert!(err.contains("statement_sha256 mismatch"), "unexpected err: {err}");

    let upper = "A".repeat(64);
    let short = "deadbeef".to_owned();
    let non_hex = format!("g{}", "0".repeat(63));
    type DigestSetter = fn(&mut VerificationStatement, String);
    let cases: [(&str, DigestSetter); 14] = [
        ("statement_sha256", |s, v| s.statement_sha256 = v),
        ("subject.receipt_sha256", |s, v| s.subject.receipt_sha256 = v),
        ("subject.capture_sha256", |s, v| s.subject.capture_sha256 = v),
        ("subject.request_sha256", |s, v| s.subject.request_sha256 = v),
        ("subject.specification_manifest_sha256", |s, v| {
            s.subject.specification_manifest_sha256 = v;
        }),
        ("subject.spec_closure_sha256", |s, v| s.subject.spec_closure_sha256 = Some(v)),
        ("subject.source_digests[].sha256", |s, v| s.subject.source_digests[0].sha256 = v),
        ("semantics.correspondence_provenance_sha256", |s, v| {
            s.semantics.correspondence_provenance_sha256 = v;
        }),
        ("semantics.profile_card_sha256", |s, v| s.semantics.profile_card_sha256 = Some(v)),
        ("semantics.profile_card_declared_hash", |s, v| {
            s.semantics.profile_card_declared_hash = Some(v);
        }),
        ("trusted_base.root_manifest_sha256", |s, v| {
            s.trusted_base.root_manifest_sha256 = Some(v);
        }),
        ("trusted_base.root_manifest_entries[].sha256", |s, v| {
            s.trusted_base.root_manifest_entries[0].sha256 = v;
        }),
        ("trusted_base.capture_binary_sha256", |s, v| s.trusted_base.capture_binary_sha256 = v),
        ("trusted_base.model_manifest_sha256", |s, v| s.trusted_base.model_manifest_sha256 = v),
    ];

    for (idx, (field, set_digest)) in cases.iter().enumerate() {
        let bad = match idx % 3 {
            0 => upper.clone(),
            1 => short.clone(),
            _ => non_hex.clone(),
        };
        let mut s = base.clone();
        set_digest(&mut s, bad);
        let err = s.validate().expect_err(field);
        let expected_prefix = format!("invalid SHA-256 digest in `{field}`:");
        assert!(err.starts_with(&expected_prefix), "field={field}, err={err}");
    }
}

fn reject_unknown<T: serde::Serialize + serde::de::DeserializeOwned>(val: &T, key: &str) {
    let mut obj = serde_json::to_value(val).expect("serialize to value");
    obj.as_object_mut().expect("object").insert(key.to_owned(), serde_json::json!(1));
    let json = serde_json::to_string(&obj).expect("serialize json");
    let Err(err) = serde_json::from_str::<T>(&json) else {
        panic!("unknown field `{key}` must fail");
    };
    assert!(err.to_string().contains("unknown field"), "unexpected err: {err}");
}

#[test]
fn serde_rejects_unknown_fields_on_statement_diff_and_expanded_contract() {
    reject_unknown(&valid_statement(), "extra_unknown");
    reject_unknown(&base_diff(), "extra_diff_field");
    reject_unknown(&valid_contract("demo::f"), "extra_contract_field");
}

#[test]
fn render_statement_markdown_unverified_qualified_tags_clauses_and_effects() {
    // 1. Unverified via normative_verified or SidecarUnbound provenance.
    let mut unverified_flag = valid_statement();
    let c = &mut unverified_flag.claim.expanded_contracts[0];
    c.normative_verified = Some(false);
    c.safety_pre = Some("x != 0".to_owned());
    c.behavior_pre = Some("x < 10".to_owned());
    c.post_return = Some("ret == x".to_owned());
    c.max_steps = Some("128".to_owned());
    let md_flag = render_statement_markdown(&unverified_flag);
    assert!(md_flag.contains("**Unverified non-normative entry:**"));
    assert!(md_flag.contains("Recorded non-normative safety precondition"));
    assert!(md_flag.contains("When `x < 10` holds, recorded postcondition `ret == x`."));
    assert!(!md_flag.contains("recorded step bound"));
    assert!(!md_flag.contains("Unconditional guarantee"));

    let mut unverified_prov = valid_statement();
    unverified_prov
        .field_provenance
        .insert("claim.expanded_contracts".to_owned(), ProvenanceLabel::SidecarUnbound);
    unverified_prov.claim.expanded_contracts[0].max_steps = Some("64".to_owned());
    let md_prov = render_statement_markdown(&unverified_prov);
    assert!(md_prov.contains("**Unverified non-normative entry:**"));
    assert!(!md_prov.contains("recorded step bound"));

    // 2. Qualified UB-freedom triggers and qualification tag dedup/filtering.
    let mut qual_stmt = valid_statement();
    qual_stmt.assumptions.assumed_stubs = vec!["stub::foo".to_owned()];
    qual_stmt.assumptions.external_contracts = vec!["ext::bar".to_owned()];
    qual_stmt.assumptions.disclosed_gaps = vec!["gap::baz".to_owned()];
    qual_stmt.non_vacuity.refutations = vec!["refute::x".to_owned()];
    qual_stmt.claim.horizon = Some(HorizonRecord::Bounded { k: 4 });
    qual_stmt.claim.qualification_tags =
        vec!["horizon=bounded(4)".to_owned(), "extra_tag".to_owned(), "extra_tag".to_owned()];
    let md_qual = render_statement_markdown(&qual_stmt);
    let scope = md_qual.split("**Plain-English contract scope**").nth(1).expect("scope section");
    assert!(scope.contains("**Qualified UB-freedom guarantee ("));
    assert!(!scope.contains("**Unconditional guarantee"));
    assert!(scope.contains("bounded horizon k=4"));
    assert!(scope.contains("assumed stubs, external contracts, disclosed gaps"));
    assert!(scope.contains("envelope refutations"));
    let ub_line = scope.lines().find(|l| l.contains("Qualified UB-freedom guarantee")).expect("ub");
    assert!(!ub_line.contains("`horizon=bounded(4)`"));
    assert_eq!(ub_line.matches("`extra_tag`").count(), 1);

    let mut unbounded_tag = valid_statement();
    unbounded_tag.claim.qualification_tags = vec!["horizon=unbounded".to_owned()];
    let md_unbounded = render_statement_markdown(&unbounded_tag);
    assert!(md_unbounded.contains("**Unconditional guarantee (qualified: `horizon=unbounded`):**"));

    // 3. Clause arms, step suppression on terminates=false, and effects.
    let mut arms = valid_statement();
    arms.claim.expanded_contracts = vec![
        ExpandedContract {
            behavior_pre: Some("a > 0".to_owned()),
            post_return: Some("ret == a".to_owned()),
            max_steps: Some("10".to_owned()),
            ..valid_contract("demo::arm1_both")
        },
        ExpandedContract {
            behavior_pre: Some("b > 0".to_owned()),
            max_steps: Some("20".to_owned()),
            ..valid_contract("demo::arm2_pre_only")
        },
        ExpandedContract {
            post_return: Some("ret == 0".to_owned()),
            max_steps: Some("30".to_owned()),
            terminates: false,
            no_unwind: true,
            no_abort: false,
            ..valid_contract("demo::arm3_post_unwind")
        },
        ExpandedContract {
            max_steps: Some("40".to_owned()),
            terminates: true,
            no_unwind: true,
            no_abort: true,
            ..valid_contract("demo::arm4_steps_only")
        },
        ExpandedContract {
            terminates: false,
            no_unwind: false,
            no_abort: true,
            ..valid_contract("demo::arm5_abort_only")
        },
        ExpandedContract {
            terminates: false,
            no_unwind: false,
            no_abort: false,
            ..valid_contract("demo::arm6_none")
        },
    ];
    let md_arms = render_statement_markdown(&arms);
    let arm1_pre = "When `a > 0` holds, recorded postcondition `ret == a`";
    let arm1_exp = format!("{arm1_pre} (recorded step bound: `10` steps).");
    assert!(md_arms.contains(&arm1_exp));
    assert!(md_arms.contains("Recorded precondition `b > 0` (recorded step bound: `20` steps)."));
    assert!(md_arms.contains("Recorded postcondition `ret == 0`."));
    assert!(md_arms.contains("Recorded step bound: `40` steps."));
    assert!(!md_arms.contains("`30` steps"));
    let beh = "When the `Spec.lean` behavioral precondition holds";
    assert!(md_arms.contains(&format!("{beh}, without unwinding.")));
    assert!(md_arms.contains(&format!("{beh}, without aborting.")));
    assert_eq!(md_arms.matches("**Envelope-verified effects:**").count(), 5);
    assert_eq!(md_arms.matches("**Recorded non-normative clause").count(), 4);
}

#[test]
fn render_diff_markdown_headers_value_arms_pipe_escape_and_unspecified() {
    let md_none = render_diff_markdown(&base_diff());
    assert!(md_none.contains("# Anneal Verification Statement Diff (NO CHANGES)"));

    let mut reg_diff = base_diff();
    reg_diff.has_regressions = true;
    reg_diff.changes.push(diff_entry(
        DiffSeverity::Regression,
        "claim.contract",
        "contract changed",
        Some("crate::f | g"),
        Some("old"),
        Some("new"),
        None,
    ));
    let md_reg = render_diff_markdown(&reg_diff);
    assert!(md_reg.contains("# Anneal Verification Statement Diff (REGRESSIONS DETECTED)"));
    assert!(md_reg.contains("| `[unspecified]` |"));
    assert!(md_reg.contains("on `crate::f \\| g`: `old` -> `new` |"));

    let mut arms_diff = base_diff();
    arms_diff.changes = vec![
        diff_entry(
            DiffSeverity::Change,
            "f1",
            "removed val",
            None,
            Some("only_base"),
            None,
            Some(ProvenanceLabel::Receipt),
        ),
        diff_entry(
            DiffSeverity::Improvement,
            "f2",
            "added val",
            None,
            None,
            Some("only_head"),
            Some(ProvenanceLabel::SidecarBound),
        ),
        diff_entry(
            DiffSeverity::Change,
            "f3",
            "bare marker",
            Some("item::x"),
            None,
            None,
            Some(ProvenanceLabel::ReceiptRaw),
        ),
    ];
    let md_arms = render_diff_markdown(&arms_diff);
    assert!(md_arms.contains("# Anneal Verification Statement Diff (NO REGRESSIONS)"));
    assert!(md_arms.contains("removed val: `only_base` |"));
    assert!(md_arms.contains("added val: `only_head` |"));
    assert!(md_arms.contains("bare marker on `item::x` |"));
}
