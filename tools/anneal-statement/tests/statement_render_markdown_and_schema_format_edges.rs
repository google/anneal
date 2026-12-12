// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-statement` Markdown rendering guards,
//! multi-kernel quorum summaries, fenced code blocks, and `schema` formatters.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use anneal_statement::{
    CorrespondenceQualifiers, HorizonRecord, InspectSource, ProvenanceLabel, STATEMENT_SCHEMA,
    ScrutinyLevel, VerificationStatement, render_statement_markdown,
    schema::{
        AssumptionsSection, ClaimSection, NonVacuitySection, SemanticsSection, SubjectSection,
        TrustedBaseSection,
    },
};

fn base_statement() -> VerificationStatement {
    VerificationStatement {
        schema: STATEMENT_SCHEMA.to_owned(),
        statement_sha256: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
            .to_owned(),
        inspect_source: InspectSource::Live,
        tainted: false,
        subject: SubjectSection {
            crate_name: "demo".to_owned(),
            scope_kind: "crate".to_owned(),
            items: vec!["demo::f".to_owned()],
            source_digests: Vec::new(),
            receipt_sha256: "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
                .to_owned(),
            capture_sha256: "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
                .to_owned(),
            request_sha256: "cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc"
                .to_owned(),
            specification_manifest_sha256:
                "dddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddddd".to_owned(),
            spec_closure_sha256: None,
        },
        claim: ClaimSection {
            kinds: vec!["UB-freedom".to_owned()],
            non_normative_kinds: Vec::new(),
            qualification_tags: Vec::new(),
            horizon: None,
            envelope_present: false,
            theorem: "Demo.crate_sound".to_owned(),
            canonical_root: "Demo.crate_sound".to_owned(),
            specification: "Demo.Spec".to_owned(),
            claim_shapes: Vec::new(),
            rust_surface_specs: Vec::new(),
            spec_bloat_warnings: Vec::new(),
            expanded_contracts: Vec::new(),
            lean_names: Vec::new(),
        },
        assumptions: AssumptionsSection {
            assumed_stubs: Vec::new(),
            external_contracts: Vec::new(),
            disclosed_gaps: Vec::new(),
            axioms: Vec::new(),
            permitted_axioms: Vec::new(),
            tcb_shims: Vec::new(),
            excluded_items: Vec::new(),
            scope_excluded_traits: Vec::new(),
            candidate_features: Vec::new(),
            observed_anneal_unstable_features: Vec::new(),
            correspondence_taint_reasons: Vec::new(),
            taint_reasons: Vec::new(),
            deferred: Vec::new(),
            spec_warnings: Vec::new(),
        },
        semantics: SemanticsSection {
            mir_profile_version: Some(1),
            profile_id: "mir-profile-v1".to_owned(),
            profile_card_sha256: None,
            profile_card_declared_hash: None,
            correspondence_applicable: true,
            correspondence_claim_kind: Some("sound_refines".to_owned()),
            correspondence_inapplicable_reason: None,
            correspondence_qualifiers: None,
            correspondence_provenance_sha256:
                "eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee".to_owned(),
            model_system_relation: None,
            correspondence_model_system_relation: None,
            upstream_repository: None,
            upstream_commit: None,
        },
        trusted_base: TrustedBaseSection {
            root_manifest_sha256: None,
            root_manifest_entries: Vec::new(),
            elaboration_sandbox: "none".to_owned(),
            experimental: false,
            assurance_stage: None,
            mir_preserve_ub: true,
            opt_level: 0,
            debug_assertions: false,
            overflow_checks: false,
            sorry_declarations: Vec::new(),
            unhashed: Vec::new(),
            kernels_passed: Vec::new(),
            kernels_skipped: Vec::new(),
            paranoid_quorum: None,
            audit_mode: None,
            replay: false,
            exact_type: true,
            replayed_declarations: 0,
            capture_binary_sha256:
                "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff".to_owned(),
            model_manifest_sha256:
                "1111111111111111111111111111111111111111111111111111111111111111".to_owned(),
        },
        scrutiny: ScrutinyLevel::KernelChecked,
        non_vacuity: NonVacuitySection {
            status: "no-warnings".to_owned(),
            spec_warning_count: 0,
            waived_inhabitation_items: Vec::new(),
            refutations: Vec::new(),
        },
        reproduce: "echo a\necho b".to_owned(),
        field_provenance: BTreeMap::new(),
    }
}

#[test]
fn render_fenced_sha_and_empty_collection_suppression_edges() {
    let stmt = base_statement();
    let md = render_statement_markdown(&stmt);

    // 12-char SHA prefix and preserved newline inside fenced `reproduce` block.
    assert!(md.contains("**Statement SHA-256:** `0123456789ab`"), "{md}");
    assert!(md.contains("```sh\necho a\necho b\n```"), "{md}");

    // Clean untainted statement suppresses warnings and empty sections.
    assert!(!md.contains("> [!WARNING]"), "{md}");
    assert!(!md.contains("Non-Normative Kind(s)"), "{md}");
    assert!(!md.contains("**Lean specification declarations**"), "{md}");
    assert!(!md.contains("**Envelope refutations:**"), "{md}");
    assert!(!md.contains("**Spec warnings:**"), "{md}");

    // Default single-kernel summary without multi-kernel metadata.
    assert!(md.contains("(single-kernel;"), "{md}");
    assert!(!md.contains("0 replay kernels passed"), "{md}");
}

#[test]
fn render_warning_callout_taint_deferred_and_scrutiny_edges() {
    // Untainted statement with deferred obligations emits `[!WARNING]` banner.
    let mut with_deferred = base_statement();
    with_deferred.assumptions.deferred = vec!["d1".to_owned()];
    let md_def = render_statement_markdown(&with_deferred);
    assert!(md_def.contains("> [!WARNING]\n> **Deferred obligations present**"), "{md_def}");

    // Tainted without deferred omits deferred line; scrutiny copy distinguishes
    // `SorryDependent` from `KernelChecked`.
    let mut tainted_kc = base_statement();
    tainted_kc.tainted = true;
    tainted_kc.assumptions.taint_reasons = vec!["stub_assumed".to_owned()];
    let md_kc = render_statement_markdown(&tainted_kc);
    assert!(md_kc.contains("> [!WARNING]"), "{md_kc}");
    assert!(md_kc.contains("scrutiny capped at `kernel-checked`"), "{md_kc}");
    assert!(!md_kc.contains("Deferred obligations present"), "{md_kc}");

    let mut tainted_sorry = tainted_kc;
    tainted_sorry.scrutiny = ScrutinyLevel::SorryDependent;
    tainted_sorry.assumptions.taint_reasons = vec!["sorry_in_proof".to_owned()];
    let md_sorry = render_statement_markdown(&tainted_sorry);
    assert!(md_sorry.contains("scrutiny downgraded to `sorry-dependent`"), "{md_sorry}");
}

#[test]
fn render_multi_kernel_quorum_summary_matrix() {
    // `audit_mode` alone with `paranoid_quorum = None` and 0 kernels reports 0.
    let mut audit_only = base_statement();
    audit_only.trusted_base.audit_mode = Some("strict".to_owned());
    let md0 = render_statement_markdown(&audit_only);
    assert!(md0.contains("(0 replay kernels passed;"), "{md0}");

    // `paranoid_quorum = Some(false)` with empty `kernels_passed` reports 0.
    let mut pq_false_empty = base_statement();
    pq_false_empty.trusted_base.paranoid_quorum = Some(false);
    let md1 = render_statement_markdown(&pq_false_empty);
    assert!(md1.contains("(0 replay kernels passed;"), "{md1}");

    // `kernels_skipped` alone triggers multi-kernel metadata with 0 passed.
    let mut skipped_only = base_statement();
    skipped_only.trusted_base.kernels_skipped = vec!["nanoda".to_owned()];
    let md2 = render_statement_markdown(&skipped_only);
    assert!(md2.contains("0 replay kernels passed"), "{md2}");
    assert!(md2.contains("skipped=`nanoda`"), "{md2}");

    // `paranoid_quorum = Some(true)` with empty `kernels_passed` reports 0.
    let mut pq_true_empty = base_statement();
    pq_true_empty.trusted_base.paranoid_quorum = Some(true);
    pq_true_empty.trusted_base.audit_mode = Some("ndjson_comparator".to_owned());
    let md3 = render_statement_markdown(&pq_true_empty);
    assert!(md3.contains("(0 replay kernels passed;"), "{md3}");

    // `paranoid_quorum = Some(false)` with `ndjson_comparator` + 1 kernel.
    let mut pq_false_ndjson = base_statement();
    pq_false_ndjson.trusted_base.paranoid_quorum = Some(false);
    pq_false_ndjson.trusted_base.audit_mode = Some("ndjson_comparator".to_owned());
    pq_false_ndjson.trusted_base.kernels_passed = vec!["lean4".to_owned()];
    let md4 = render_statement_markdown(&pq_false_ndjson);
    assert!(md4.contains("(paranoid quorum disabled;"), "{md4}");
    assert!(!md4.contains("paranoid quorum not enabled"), "{md4}");

    // `paranoid_quorum = None` with `ndjson_comparator` + 1 kernel.
    let mut single_ndjson = base_statement();
    single_ndjson.trusted_base.audit_mode = Some("ndjson_comparator".to_owned());
    single_ndjson.trusted_base.kernels_passed = vec!["lean4".to_owned()];
    let md5 = render_statement_markdown(&single_ndjson);
    assert!(md5.contains("(single-kernel;"), "{md5}");
    assert!(!md5.contains(">=2 kernels passed"), "{md5}");
    assert!(!md5.contains("0 replay kernels passed"), "{md5}");
}

#[test]
fn schema_enum_and_record_formatters_cover_all_variants() {
    assert_eq!(ScrutinyLevel::SorryDependent.as_str(), "sorry-dependent");
    assert_eq!(ScrutinyLevel::KernelChecked.as_str(), "kernel-checked");
    assert_eq!(ScrutinyLevel::KernelReplayed.as_str(), "kernel-replayed");
    assert_eq!(ScrutinyLevel::MultiKernelQuorum.as_str(), "multi-kernel-quorum");
    assert_eq!(ScrutinyLevel::BlindAudited.as_str(), "blind-audited");
    assert_eq!(ScrutinyLevel::ExternallyAudited.as_str(), "externally-audited");

    assert_eq!(HorizonRecord::Unbounded.format_summary(), "unbounded");
    assert_eq!(HorizonRecord::Bounded { k: 4 }.format_summary(), "bounded(4)");
    assert_eq!(HorizonRecord::Unknown { raw_kind: "ext".into() }.format_summary(), "unknown(ext)");

    let quals = CorrespondenceQualifiers {
        choice_total: true,
        assumed_seams: vec!["s1".to_owned()],
        scope_kind: "full_gate".to_owned(),
    };
    assert_eq!(
        quals.format_summary(),
        "scope_kind=full_gate, choice_total=true, assumed_seams=[s1]"
    );

    assert_eq!(InspectSource::Live.as_str(), "live");
    assert_eq!(InspectSource::Supplied.as_str(), "supplied");

    assert_eq!(ProvenanceLabel::Receipt.as_str(), "receipt");
    assert_eq!(ProvenanceLabel::ReceiptRaw.as_str(), "receipt-raw");
    assert_eq!(ProvenanceLabel::ReceiptSupplied.as_str(), "receipt-supplied");
    assert_eq!(ProvenanceLabel::SidecarBound.as_str(), "sidecar-bound");
    assert_eq!(ProvenanceLabel::SidecarUnbound.as_str(), "sidecar-unbound");
}
