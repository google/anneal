// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Structured diff between base and head `anneal-verification-statement/1`
//! documents (`--diff` mode).
//!
//! Every `DiffEntry.summary` is a fixed template string without untrusted
//! interpolation; untrusted identifiers and values are carried in `target`,
//! `base_value`, and `head_value` so renderers can quote them safely via
//! variable-length inline code spans.

use std::collections::{BTreeMap, BTreeSet};

use crate::{
    inputs::{RenderInputs, build_statement, obtain_inspect_diff_tier_a},
    schema::{
        CorrespondenceQualifiers, DiffEntry, DiffSeverity, ExpandedContract, HorizonRecord,
        InspectSource, ModelSystemRelation, ProvenanceLabel, RustSurfaceSpec,
        STATEMENT_DIFF_SCHEMA, SpecBloatWarning, StatementDiff, VerificationStatement,
    },
};

/// Merge live `cargo anneal inspect --diff` Tier-A assurance regressions into
/// a [`StatementDiff`] so live receipt-diff mode never reports
/// `has_regressions = false` when the trusted receipt differ flags a Tier-A
/// regression.
pub(crate) fn merge_inspect_diff_tier_a(
    diff: &mut StatementDiff,
    inspect_has_regressions: bool,
    tier_a_entries: Vec<DiffEntry>,
) {
    if inspect_has_regressions || !tier_a_entries.is_empty() {
        diff.has_regressions = true;
    }
    diff.changes.extend(tier_a_entries);
}

/// Build and diff base and head statements directly from validated Receipt v3
/// inputs.
///
/// This is the sole public entry point that can produce
/// `verified_from_receipts == true` (when both sides run live
/// `cargo-anneal anneal inspect`, in which case live
/// `cargo-anneal anneal inspect --diff` Tier-A regressions are also merged).
/// External callers cannot forge `verified_from_receipts == true` by passing
/// deserialized or hand-edited [`VerificationStatement`] JSON.
pub fn diff_receipt_inputs(
    base_inputs: &RenderInputs,
    head_inputs: &RenderInputs,
) -> Result<StatementDiff, String> {
    if base_inputs.inspect_json_path.is_none()
        && head_inputs.inspect_json_path.is_none()
        && base_inputs.cargo_anneal_bin != head_inputs.cargo_anneal_bin
    {
        return Err(
            "base_inputs and head_inputs must specify the same `cargo_anneal_bin` for live receipt-diff mode"
                .into(),
        );
    }
    let base = build_statement(base_inputs)?;
    let head = build_statement(head_inputs)?;
    let mut diff = diff_statements_inner(&base, &head, true);
    if base.inspect_source == InspectSource::Live && head.inspect_source == InspectSource::Live {
        let (inspect_has_reg, tier_a) = obtain_inspect_diff_tier_a(
            &base_inputs.receipt_path,
            &head_inputs.receipt_path,
            base_inputs.cargo_anneal_bin.as_deref(),
            &base.subject.receipt_sha256,
            &head.subject.receipt_sha256,
        )?;
        merge_inspect_diff_tier_a(&mut diff, inspect_has_reg, tier_a);
    }
    Ok(diff)
}

/// Compute a diff between pre-rendered or in-memory statement structs whose
/// inputs were not re-derived live from Receipt v3 files.
///
/// Always marks `verified_from_receipts = false` and downgrades every diff
/// entry's provenance to `sidecar-unbound` so unverified statement JSON is
/// never presented with `[receipt]` badges.
pub fn diff_statements_unverified(
    base: &VerificationStatement,
    head: &VerificationStatement,
) -> StatementDiff {
    diff_statements_inner(base, head, false)
}

fn prov_for(
    base: &VerificationStatement,
    head: &VerificationStatement,
    key: &str,
) -> Option<ProvenanceLabel> {
    head.field_provenance.get(key).or_else(|| base.field_provenance.get(key)).copied()
}

fn prov_label_str(p: Option<ProvenanceLabel>) -> &'static str {
    p.map_or("absent", ProvenanceLabel::as_str)
}

/// Compare sidecar provenance on `field`. Returns `true` if base and head have
/// matching coverage (safe to diff values), or emits a sidecar coverage
/// mismatch entry and returns `false` when coverage differs.
///
/// Only dropping a sidecar that base supplied (`Some(_) -> None`) or degrading
/// a bound sidecar to unbound (`SidecarBound -> SidecarUnbound`) is classified
/// as `Regression`; adding extra bound evidence on head (for example, passing
/// `--spec-lean` so `claim.lean_names` moves from `receipt` to `sidecar-bound`)
/// is a neutral `Change`, not a regression.
fn check_sidecar_parity(
    changes: &mut Vec<DiffEntry>,
    base: &VerificationStatement,
    head: &VerificationStatement,
    field: &str,
) -> bool {
    let bp = base.field_provenance.get(field).copied();
    let hp = head.field_provenance.get(field).copied();
    if bp == hp {
        return true;
    }
    let severity = match (bp, hp) {
        (Some(_), None) => DiffSeverity::Regression,
        (Some(ProvenanceLabel::SidecarBound), Some(ProvenanceLabel::SidecarUnbound)) => {
            DiffSeverity::Regression
        }
        _ => DiffSeverity::Change,
    };
    changes.push(DiffEntry {
        severity,
        field: field.to_owned(),
        summary: "sidecar coverage mismatch (skipping value diff)".into(),
        target: None,
        base_value: Some(prov_label_str(bp).to_owned()),
        head_value: Some(prov_label_str(hp).to_owned()),
        provenance: hp.or(bp),
    });
    false
}

fn stage_rank(stage: &str) -> u8 {
    match stage {
        "stage0_alpha" => 0,
        "stage1_audited" => 1,
        "stage2_hardened" => 2,
        _ => 0,
    }
}

fn is_stage_regression(base: Option<&str>, head: Option<&str>) -> bool {
    (base.is_some() && head.is_none())
        || matches!((base, head), (Some(b), Some(h)) if stage_rank(h) < stage_rank(b))
}

fn is_horizon_regression(base: Option<&HorizonRecord>, head: Option<&HorizonRecord>) -> bool {
    (base.is_some() && head.is_none())
        || matches!(
            (base, head),
            (None | Some(HorizonRecord::Unbounded), Some(HorizonRecord::Bounded { .. }))
                | (_, Some(HorizonRecord::Unknown { .. }))
        )
        || matches!(
            (base, head),
            (Some(HorizonRecord::Bounded { k: bk }), Some(HorizonRecord::Bounded { k: hk }))
                if hk < bk
        )
}

fn is_qualifiers_regression(
    base: Option<&CorrespondenceQualifiers>,
    head: Option<&CorrespondenceQualifiers>,
) -> bool {
    match (base, head) {
        (Some(_), None) => true,
        (None, Some(hq)) => hq.is_qualified(),
        (Some(bq), Some(hq)) => {
            (bq.choice_total && !hq.choice_total)
                || (bq.scope_kind == "full_gate" && hq.scope_kind != "full_gate")
                || hq.assumed_seams.iter().any(|s| !bq.assumed_seams.contains(s))
        }
        (None, None) => false,
    }
}

fn claim_kind_rank(ck: &str) -> u8 {
    match ck {
        "pure_spec_agreement" => 0,
        "sound_refines" => 1,
        "exact_refines" => 2,
        _ => 0,
    }
}

fn is_claim_kind_regression(base: Option<&str>, head: Option<&str>) -> bool {
    match (base, head) {
        (Some(b), Some(h)) => claim_kind_rank(h) < claim_kind_rank(b),
        (None, Some(h)) => claim_kind_rank(h) < claim_kind_rank("exact_refines"),
        (Some(_), None) => true,
        (None, None) => false,
    }
}

fn relation_kind_rank(kind: &str) -> u8 {
    match kind {
        "none" => 0,
        "embedding" => 1,
        "abstraction" => 2,
        "homomorphism" => 3,
        "simulation" => 4,
        _ => 0,
    }
}

fn qualifier_rank(qual: Option<&str>) -> u8 {
    match qual {
        None => 0,
        Some("stutter") => 1,
        Some("wf_stutter") => 2,
        Some("lock_step") => 3,
        _ => 0,
    }
}

fn is_direction_regression(base: &str, head: &str) -> bool {
    base != head && head != "bidirectional"
}

fn is_relation_regression(
    base: Option<&ModelSystemRelation>,
    head: Option<&ModelSystemRelation>,
) -> bool {
    let (Some(b), Some(h)) = (base, head) else {
        return match (base, head) {
            (Some(_), None) => true,
            (None, Some(h)) => h.kind == "none",
            _ => false,
        };
    };
    if relation_kind_rank(&h.kind) < relation_kind_rank(&b.kind) {
        return true;
    }
    if qualifier_rank(h.qualifier.as_deref()) < qualifier_rank(b.qualifier.as_deref()) {
        return true;
    }
    if is_direction_regression(&b.direction, &h.direction) {
        return true;
    }
    if b.anchored_at.is_some() && b.anchored_at != h.anchored_at {
        return true;
    }
    if b.licensed_claim_shapes.iter().any(|c| !h.licensed_claim_shapes.contains(c)) {
        return true;
    }
    h.unmodeled_downstream.iter().any(|u| !b.unmodeled_downstream.contains(u))
}

fn classify_non_vacuity_transition(base_status: &str, head_status: &str) -> DiffSeverity {
    match (base_status, head_status) {
        (_, "refutations-present" | "not-reported") => DiffSeverity::Regression,
        ("clean", _) => DiffSeverity::Regression,
        (_, "clean") => DiffSeverity::Improvement,
        ("no-warnings" | "not-reported", "warnings-present") => DiffSeverity::Regression,
        ("refutations-present", "warnings-present") => DiffSeverity::Improvement,
        ("not-reported" | "warnings-present" | "refutations-present", "no-warnings") => {
            DiffSeverity::Improvement
        }
        (_, "no-warnings") => DiffSeverity::Improvement,
        (_, "warnings-present") => DiffSeverity::Change,
        _ => DiffSeverity::Regression,
    }
}

fn diff_statements_inner(
    base: &VerificationStatement,
    head: &VerificationStatement,
    from_receipts: bool,
) -> StatementDiff {
    let verified_from_receipts = from_receipts
        && base.inspect_source == InspectSource::Live
        && head.inspect_source == InspectSource::Live;

    let base_items: BTreeSet<&str> = base.subject.items.iter().map(String::as_str).collect();
    let head_items: BTreeSet<&str> = head.subject.items.iter().map(String::as_str).collect();

    let added_items: Vec<String> =
        head_items.difference(&base_items).map(|s| (*s).to_owned()).collect();
    let removed_items: Vec<String> =
        base_items.difference(&head_items).map(|s| (*s).to_owned()).collect();
    let unchanged_items: Vec<String> =
        base_items.intersection(&head_items).map(|s| (*s).to_owned()).collect();

    let mut changes: Vec<DiffEntry> = Vec::new();

    if base.inspect_source != head.inspect_source {
        let severity = if base.inspect_source == InspectSource::Live
            && head.inspect_source == InspectSource::Supplied
        {
            DiffSeverity::Regression
        } else {
            DiffSeverity::Improvement
        };
        changes.push(DiffEntry {
            severity,
            field: "inspect_source".into(),
            summary: "inspect validation source changed".into(),
            target: None,
            base_value: Some(base.inspect_source.as_str().to_owned()),
            head_value: Some(head.inspect_source.as_str().to_owned()),
            provenance: Some(ProvenanceLabel::SidecarUnbound),
        });
    }

    // Subject identity & cryptographic digests (Tier B/A in
    // `cargo anneal inspect --diff`). Narrowing scope `crate -> selected_unit`
    // is a Tier-A assurance regression.
    diff_scalar_change(
        &mut changes,
        "subject.crate_name",
        "crate name changed",
        &base.subject.crate_name,
        &head.subject.crate_name,
        prov_for(base, head, "subject.crate_name"),
    );
    if base.subject.scope_kind != head.subject.scope_kind {
        let severity = match (base.subject.scope_kind.as_str(), head.subject.scope_kind.as_str()) {
            ("crate", "selected_unit") => DiffSeverity::Regression,
            ("selected_unit", "crate") => DiffSeverity::Improvement,
            _ => DiffSeverity::Change,
        };
        changes.push(DiffEntry {
            severity,
            field: "subject.scope_kind".into(),
            summary: "verification scope kind changed".into(),
            target: None,
            base_value: Some(base.subject.scope_kind.clone()),
            head_value: Some(head.subject.scope_kind.clone()),
            provenance: prov_for(base, head, "subject.scope_kind"),
        });
    }
    diff_scalar_change(
        &mut changes,
        "subject.specification_manifest_sha256",
        "[spec-manifest] specification manifest digest changed",
        &base.subject.specification_manifest_sha256,
        &head.subject.specification_manifest_sha256,
        prov_for(base, head, "subject.specification_manifest_sha256"),
    );
    diff_scalar_change(
        &mut changes,
        "trusted_base.model_manifest_sha256",
        "[trusted-model] trusted semantic model manifest digest changed",
        &base.trusted_base.model_manifest_sha256,
        &head.trusted_base.model_manifest_sha256,
        prov_for(base, head, "trusted_base.model_manifest_sha256"),
    );
    diff_scalar_change(
        &mut changes,
        "trusted_base.capture_binary_sha256",
        "[capture-binary] capture binary digest changed",
        &base.trusted_base.capture_binary_sha256,
        &head.trusted_base.capture_binary_sha256,
        prov_for(base, head, "trusted_base.capture_binary_sha256"),
    );
    diff_scalar_change(
        &mut changes,
        "subject.capture_sha256",
        "capture digest changed",
        &base.subject.capture_sha256,
        &head.subject.capture_sha256,
        prov_for(base, head, "subject.capture_sha256"),
    );
    diff_scalar_change(
        &mut changes,
        "subject.request_sha256",
        "request digest changed",
        &base.subject.request_sha256,
        &head.subject.request_sha256,
        prov_for(base, head, "subject.request_sha256"),
    );

    for item in &removed_items {
        changes.push(DiffEntry {
            severity: DiffSeverity::Regression,
            field: "subject.items".into(),
            summary: "removed verified item".into(),
            target: None,
            base_value: Some(item.clone()),
            head_value: None,
            provenance: prov_for(base, head, "subject.items"),
        });
    }
    for item in &added_items {
        changes.push(DiffEntry {
            severity: DiffSeverity::Improvement,
            field: "subject.items".into(),
            summary: "added verified item".into(),
            target: None,
            base_value: None,
            head_value: Some(item.clone()),
            provenance: prov_for(base, head, "subject.items"),
        });
    }

    // Claim kinds & claim shapes: diff normative receipt-derived `claim.kinds`
    // separately from sidecar-derived `claim.non_normative_kinds` so omitting
    // `--source-root`, `--spec-closure`, or `--capture-json` on one side never
    // fabricates spurious claim-kind additions/removals AND never masks a real
    // receipt-level `panic-freedom` / `termination` regression.
    diff_monotonic_bool(
        &mut changes,
        "claim.envelope_present",
        "specification envelope presence changed",
        base.claim.envelope_present,
        head.claim.envelope_present,
        prov_for(base, head, "claim.envelope_present"),
    );
    if base.claim.horizon != head.claim.horizon {
        let b = base.claim.horizon.as_ref();
        let h = head.claim.horizon.as_ref();
        let severity = if is_horizon_regression(b, h) {
            DiffSeverity::Regression
        } else if is_horizon_regression(h, b) {
            DiffSeverity::Improvement
        } else {
            DiffSeverity::Change
        };
        changes.push(DiffEntry {
            severity,
            field: "claim.horizon".into(),
            summary: "verification horizon changed".into(),
            target: None,
            base_value: b.map(HorizonRecord::format_summary),
            head_value: h.map(HorizonRecord::format_summary),
            provenance: prov_for(base, head, "claim.horizon").or(Some(ProvenanceLabel::Receipt)),
        });
    }
    diff_claim_kinds(&mut changes, base, head);
    diff_monotonic_risk_set(
        &mut changes,
        "claim.qualification_tags",
        "assurance qualification",
        &base.claim.qualification_tags,
        &head.claim.qualification_tags,
        prov_for(base, head, "claim.qualification_tags").or(Some(ProvenanceLabel::Receipt)),
    );
    diff_monotonic_benefit_set(
        &mut changes,
        "claim.claim_shapes",
        "claim shape",
        &base.claim.claim_shapes,
        &head.claim.claim_shapes,
        prov_for(base, head, "claim.claim_shapes"),
    );

    // Monotonic risk sets: additions are regressions, removals are
    // improvements.
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.assumed_stubs",
        "assumed stub",
        &base.assumptions.assumed_stubs,
        &head.assumptions.assumed_stubs,
        prov_for(base, head, "assumptions.assumed_stubs"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.external_contracts",
        "external contract stub",
        &base.assumptions.external_contracts,
        &head.assumptions.external_contracts,
        prov_for(base, head, "assumptions.external_contracts"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.axioms",
        "Lean axiom",
        &base.assumptions.axioms,
        &head.assumptions.axioms,
        prov_for(base, head, "assumptions.axioms"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.permitted_axioms",
        "permitted axiom",
        &base.assumptions.permitted_axioms,
        &head.assumptions.permitted_axioms,
        prov_for(base, head, "assumptions.permitted_axioms"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.tcb_shims",
        "TCB shim",
        &base.assumptions.tcb_shims,
        &head.assumptions.tcb_shims,
        prov_for(base, head, "assumptions.tcb_shims"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.excluded_items",
        "excluded item",
        &base.assumptions.excluded_items,
        &head.assumptions.excluded_items,
        prov_for(base, head, "assumptions.excluded_items"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.scope_excluded_traits",
        "scope-excluded trait",
        &base.assumptions.scope_excluded_traits,
        &head.assumptions.scope_excluded_traits,
        prov_for(base, head, "assumptions.scope_excluded_traits"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.candidate_features",
        "candidate feature",
        &base.assumptions.candidate_features,
        &head.assumptions.candidate_features,
        prov_for(base, head, "assumptions.candidate_features"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.observed_anneal_unstable_features",
        "observed unstable feature",
        &base.assumptions.observed_anneal_unstable_features,
        &head.assumptions.observed_anneal_unstable_features,
        prov_for(base, head, "assumptions.observed_anneal_unstable_features"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.correspondence_taint_reasons",
        "correspondence taint reason",
        &base.assumptions.correspondence_taint_reasons,
        &head.assumptions.correspondence_taint_reasons,
        prov_for(base, head, "assumptions.correspondence_taint_reasons"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.taint_reasons",
        "taint reason",
        &base.assumptions.taint_reasons,
        &head.assumptions.taint_reasons,
        prov_for(base, head, "assumptions.taint_reasons"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.deferred",
        "deferred obligation",
        &base.assumptions.deferred,
        &head.assumptions.deferred,
        prov_for(base, head, "assumptions.deferred"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "assumptions.disclosed_gaps",
        "disclosed gap",
        &base.assumptions.disclosed_gaps,
        &head.assumptions.disclosed_gaps,
        prov_for(base, head, "assumptions.disclosed_gaps"),
    );
    diff_monotonic_risk_multiset(
        &mut changes,
        "assumptions.spec_warnings",
        "spec warning",
        &base.assumptions.spec_warnings,
        &head.assumptions.spec_warnings,
        prov_for(base, head, "assumptions.spec_warnings"),
    );
    if base.non_vacuity.spec_warning_count != head.non_vacuity.spec_warning_count {
        let severity = if head.non_vacuity.spec_warning_count > base.non_vacuity.spec_warning_count
        {
            DiffSeverity::Regression
        } else {
            DiffSeverity::Improvement
        };
        changes.push(DiffEntry {
            severity,
            field: "non_vacuity.spec_warning_count".into(),
            summary: "spec warning count changed".into(),
            target: None,
            base_value: Some(base.non_vacuity.spec_warning_count.to_string()),
            head_value: Some(head.non_vacuity.spec_warning_count.to_string()),
            provenance: prov_for(base, head, "non_vacuity.spec_warning_count"),
        });
    }
    diff_monotonic_risk_set(
        &mut changes,
        "non_vacuity.waived_inhabitation_items",
        "waived inhabitation check",
        &base.non_vacuity.waived_inhabitation_items,
        &head.non_vacuity.waived_inhabitation_items,
        prov_for(base, head, "non_vacuity.waived_inhabitation_items"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "non_vacuity.refutations",
        "envelope refutation",
        &base.non_vacuity.refutations,
        &head.non_vacuity.refutations,
        prov_for(base, head, "non_vacuity.refutations"),
    );
    diff_monotonic_benefit_set(
        &mut changes,
        "trusted_base.kernels_passed",
        "passing replay kernel",
        &base.trusted_base.kernels_passed,
        &head.trusted_base.kernels_passed,
        prov_for(base, head, "trusted_base.kernels_passed"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "trusted_base.kernels_skipped",
        "skipped kernel",
        &base.trusted_base.kernels_skipped,
        &head.trusted_base.kernels_skipped,
        prov_for(base, head, "trusted_base.kernels_skipped"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "trusted_base.sorry_declarations",
        "sorry declaration",
        &base.trusted_base.sorry_declarations,
        &head.trusted_base.sorry_declarations,
        prov_for(base, head, "trusted_base.sorry_declarations"),
    );
    diff_monotonic_risk_set(
        &mut changes,
        "trusted_base.unhashed",
        "unhashed toolchain item",
        &base.trusted_base.unhashed,
        &head.trusted_base.unhashed,
        prov_for(base, head, "trusted_base.unhashed"),
    );

    // Sidecar-derived spec fields: enforce sidecar coverage parity first so
    // omitting `--source-root` or `--spec-closure` on head never reports
    // spurious removals as improvements.
    if check_sidecar_parity(&mut changes, base, head, "claim.spec_bloat_warnings")
        && base.field_provenance.contains_key("claim.spec_bloat_warnings")
    {
        diff_spec_bloat_warnings(
            &mut changes,
            &base.claim.spec_bloat_warnings,
            &head.claim.spec_bloat_warnings,
            prov_for(base, head, "claim.spec_bloat_warnings"),
        );
    }
    if check_sidecar_parity(&mut changes, base, head, "claim.rust_surface_specs")
        && base.field_provenance.contains_key("claim.rust_surface_specs")
    {
        diff_rust_surface_specs(
            &mut changes,
            &base.claim.rust_surface_specs,
            &head.claim.rust_surface_specs,
            prov_for(base, head, "claim.rust_surface_specs"),
        );
    }
    if check_sidecar_parity(&mut changes, base, head, "claim.expanded_contracts")
        && base.field_provenance.contains_key("claim.expanded_contracts")
    {
        diff_expanded_contracts(
            &mut changes,
            &base.claim.expanded_contracts,
            &head.claim.expanded_contracts,
            prov_for(base, head, "claim.expanded_contracts"),
        );
    }
    if check_sidecar_parity(&mut changes, base, head, "claim.lean_names") {
        diff_neutral_set(
            &mut changes,
            "claim.lean_names",
            "Lean declaration",
            &base.claim.lean_names,
            &head.claim.lean_names,
            prov_for(base, head, "claim.lean_names"),
        );
        diff_neutral_set(
            &mut changes,
            "claim.hint_lean_names",
            "Hints-module Lean declaration",
            &base.claim.hint_lean_names,
            &head.claim.hint_lean_names,
            prov_for(base, head, "claim.lean_names"),
        );
    }

    // Boolean trust/verification guarantees (`true -> false` is a regression).
    if base.tainted != head.tainted {
        let severity = if !base.tainted && head.tainted {
            DiffSeverity::Regression
        } else {
            DiffSeverity::Improvement
        };
        changes.push(DiffEntry {
            severity,
            field: "tainted".into(),
            summary: "tainted status changed".into(),
            target: None,
            base_value: Some(base.tainted.to_string()),
            head_value: Some(head.tainted.to_string()),
            provenance: prov_for(base, head, "tainted"),
        });
    }
    if base.trusted_base.experimental != head.trusted_base.experimental {
        let severity = if !base.trusted_base.experimental && head.trusted_base.experimental {
            DiffSeverity::Regression
        } else {
            DiffSeverity::Improvement
        };
        changes.push(DiffEntry {
            severity,
            field: "trusted_base.experimental".into(),
            summary: "experimental mode changed".into(),
            target: None,
            base_value: Some(base.trusted_base.experimental.to_string()),
            head_value: Some(head.trusted_base.experimental.to_string()),
            provenance: prov_for(base, head, "trusted_base.experimental"),
        });
    }
    if base.trusted_base.elaboration_sandbox != head.trusted_base.elaboration_sandbox {
        let severity = match (
            base.trusted_base.elaboration_sandbox.as_str(),
            head.trusted_base.elaboration_sandbox.as_str(),
        ) {
            (b, "none") if b != "none" => DiffSeverity::Regression,
            ("none", h) if h != "none" => DiffSeverity::Improvement,
            _ => DiffSeverity::Change,
        };
        changes.push(DiffEntry {
            severity,
            field: "trusted_base.elaboration_sandbox".into(),
            summary: "elaboration sandbox changed".into(),
            target: None,
            base_value: Some(base.trusted_base.elaboration_sandbox.clone()),
            head_value: Some(head.trusted_base.elaboration_sandbox.clone()),
            provenance: prov_for(base, head, "trusted_base.elaboration_sandbox"),
        });
    }
    diff_monotonic_bool(
        &mut changes,
        "trusted_base.mir_preserve_ub",
        "mir_preserve_ub changed",
        base.trusted_base.mir_preserve_ub,
        head.trusted_base.mir_preserve_ub,
        prov_for(base, head, "trusted_base.mir_preserve_ub"),
    );
    if base.trusted_base.opt_level != head.trusted_base.opt_level {
        let severity = match (base.trusted_base.opt_level, head.trusted_base.opt_level) {
            (0, _) => DiffSeverity::Regression,
            (_, 0) => DiffSeverity::Improvement,
            _ => DiffSeverity::Change,
        };
        changes.push(DiffEntry {
            severity,
            field: "trusted_base.opt_level".into(),
            summary: "opt_level changed".into(),
            target: None,
            base_value: Some(base.trusted_base.opt_level.to_string()),
            head_value: Some(head.trusted_base.opt_level.to_string()),
            provenance: prov_for(base, head, "trusted_base.opt_level"),
        });
    }
    if base.trusted_base.debug_assertions != head.trusted_base.debug_assertions {
        let severity = if !base.trusted_base.debug_assertions && head.trusted_base.debug_assertions
        {
            DiffSeverity::Regression
        } else {
            DiffSeverity::Improvement
        };
        changes.push(DiffEntry {
            severity,
            field: "trusted_base.debug_assertions".into(),
            summary: "debug_assertions changed".into(),
            target: None,
            base_value: Some(base.trusted_base.debug_assertions.to_string()),
            head_value: Some(head.trusted_base.debug_assertions.to_string()),
            provenance: prov_for(base, head, "trusted_base.debug_assertions"),
        });
    }
    if base.trusted_base.assurance_stage != head.trusted_base.assurance_stage {
        let b = base.trusted_base.assurance_stage.as_deref();
        let h = head.trusted_base.assurance_stage.as_deref();
        let severity = if is_stage_regression(b, h) {
            DiffSeverity::Regression
        } else if is_stage_regression(h, b) {
            DiffSeverity::Improvement
        } else {
            DiffSeverity::Change
        };
        changes.push(DiffEntry {
            severity,
            field: "trusted_base.assurance_stage".into(),
            summary: "assurance stage changed".into(),
            target: None,
            base_value: base.trusted_base.assurance_stage.clone(),
            head_value: head.trusted_base.assurance_stage.clone(),
            provenance: prov_for(base, head, "trusted_base.assurance_stage")
                .or(Some(ProvenanceLabel::Receipt)),
        });
    }
    if base.trusted_base.overflow_checks != head.trusted_base.overflow_checks {
        changes.push(DiffEntry {
            severity: DiffSeverity::Change,
            field: "trusted_base.overflow_checks".into(),
            summary: "overflow_checks compilation flag changed".into(),
            target: None,
            base_value: Some(base.trusted_base.overflow_checks.to_string()),
            head_value: Some(head.trusted_base.overflow_checks.to_string()),
            provenance: prov_for(base, head, "trusted_base.overflow_checks"),
        });
    }
    diff_monotonic_bool(
        &mut changes,
        "trusted_base.replay",
        "kernel replay changed",
        base.trusted_base.replay,
        head.trusted_base.replay,
        prov_for(base, head, "trusted_base.replay"),
    );
    diff_monotonic_bool(
        &mut changes,
        "trusted_base.exact_type",
        "exact theorem type check changed",
        base.trusted_base.exact_type,
        head.trusted_base.exact_type,
        prov_for(base, head, "trusted_base.exact_type"),
    );
    if base.trusted_base.paranoid_quorum != head.trusted_base.paranoid_quorum {
        let severity = match (base.trusted_base.paranoid_quorum, head.trusted_base.paranoid_quorum)
        {
            (Some(true), Some(false) | None) => DiffSeverity::Regression,
            (Some(false) | None, Some(true)) => DiffSeverity::Improvement,
            _ => DiffSeverity::Change,
        };
        changes.push(DiffEntry {
            severity,
            field: "trusted_base.paranoid_quorum".into(),
            summary: "paranoid quorum changed".into(),
            target: None,
            base_value: base.trusted_base.paranoid_quorum.map(|v| v.to_string()),
            head_value: head.trusted_base.paranoid_quorum.map(|v| v.to_string()),
            provenance: prov_for(base, head, "trusted_base.paranoid_quorum"),
        });
    }
    diff_opt_scalar_change(
        &mut changes,
        "trusted_base.audit_mode",
        "audit mode changed",
        base.trusted_base.audit_mode.as_deref(),
        head.trusted_base.audit_mode.as_deref(),
        prov_for(base, head, "trusted_base.audit_mode"),
    );
    if base.trusted_base.replayed_declarations != head.trusted_base.replayed_declarations {
        let severity = if base.trusted_base.replayed_declarations > 0
            && head.trusted_base.replayed_declarations == 0
        {
            DiffSeverity::Regression
        } else {
            DiffSeverity::Change
        };
        changes.push(DiffEntry {
            severity,
            field: "trusted_base.replayed_declarations".into(),
            summary: "replayed declaration count changed".into(),
            target: None,
            base_value: Some(base.trusted_base.replayed_declarations.to_string()),
            head_value: Some(head.trusted_base.replayed_declarations.to_string()),
            provenance: prov_for(base, head, "trusted_base.replayed_declarations"),
        });
    }
    diff_monotonic_bool(
        &mut changes,
        "semantics.correspondence_applicable",
        "correspondence applicability changed",
        base.semantics.correspondence_applicable,
        head.semantics.correspondence_applicable,
        prov_for(base, head, "semantics.correspondence_applicable"),
    );

    if base.scrutiny != head.scrutiny {
        let severity = if head.scrutiny < base.scrutiny {
            DiffSeverity::Regression
        } else {
            DiffSeverity::Improvement
        };
        changes.push(DiffEntry {
            severity,
            field: "scrutiny".into(),
            summary: "scrutiny level changed".into(),
            target: None,
            base_value: Some(base.scrutiny.as_str().to_owned()),
            head_value: Some(head.scrutiny.as_str().to_owned()),
            provenance: prov_for(base, head, "scrutiny"),
        });
    }

    // Structural / identity changes surfaced explicitly as `Change`.
    diff_scalar_change(
        &mut changes,
        "claim.theorem",
        "theorem name changed",
        &base.claim.theorem,
        &head.claim.theorem,
        prov_for(base, head, "claim.theorem"),
    );
    diff_scalar_change(
        &mut changes,
        "claim.canonical_root",
        "canonical root changed",
        &base.claim.canonical_root,
        &head.claim.canonical_root,
        prov_for(base, head, "claim.canonical_root"),
    );
    diff_scalar_change(
        &mut changes,
        "claim.specification",
        "specification symbol changed",
        &base.claim.specification,
        &head.claim.specification,
        prov_for(base, head, "claim.specification"),
    );
    if base.semantics.mir_profile_version != head.semantics.mir_profile_version {
        changes.push(DiffEntry {
            severity: DiffSeverity::Change,
            field: "semantics.mir_profile_version".into(),
            summary: "MIR profile version changed".into(),
            target: None,
            base_value: base.semantics.mir_profile_version.map(|v| v.to_string()),
            head_value: head.semantics.mir_profile_version.map(|v| v.to_string()),
            provenance: prov_for(base, head, "semantics.mir_profile_version"),
        });
    }
    diff_scalar_change(
        &mut changes,
        "semantics.profile_id",
        "MIR profile changed",
        &base.semantics.profile_id,
        &head.semantics.profile_id,
        prov_for(base, head, "semantics.profile_id"),
    );
    if base.semantics.correspondence_claim_kind != head.semantics.correspondence_claim_kind {
        let b = base.semantics.correspondence_claim_kind.as_deref();
        let h = head.semantics.correspondence_claim_kind.as_deref();
        let severity = if is_claim_kind_regression(b, h) {
            DiffSeverity::Regression
        } else if is_claim_kind_regression(h, b) {
            DiffSeverity::Improvement
        } else {
            DiffSeverity::Change
        };
        changes.push(DiffEntry {
            severity,
            field: "semantics.correspondence_claim_kind".into(),
            summary: "correspondence claim kind changed".into(),
            target: None,
            base_value: base.semantics.correspondence_claim_kind.clone(),
            head_value: head.semantics.correspondence_claim_kind.clone(),
            provenance: prov_for(base, head, "semantics.correspondence_claim_kind"),
        });
    }
    diff_opt_scalar_change(
        &mut changes,
        "semantics.correspondence_inapplicable_reason",
        "correspondence inapplicable reason changed",
        base.semantics.correspondence_inapplicable_reason.as_deref(),
        head.semantics.correspondence_inapplicable_reason.as_deref(),
        prov_for(base, head, "semantics.correspondence_inapplicable_reason"),
    );
    diff_scalar_change(
        &mut changes,
        "semantics.correspondence_provenance_sha256",
        "correspondence provenance digest changed",
        &base.semantics.correspondence_provenance_sha256,
        &head.semantics.correspondence_provenance_sha256,
        prov_for(base, head, "semantics.correspondence_provenance_sha256"),
    );
    if base.semantics.model_system_relation != head.semantics.model_system_relation {
        let b = base.semantics.model_system_relation.as_ref();
        let h = head.semantics.model_system_relation.as_ref();
        let severity = if is_relation_regression(b, h) {
            DiffSeverity::Regression
        } else if is_relation_regression(h, b) {
            DiffSeverity::Improvement
        } else {
            DiffSeverity::Change
        };
        changes.push(DiffEntry {
            severity,
            field: "semantics.model_system_relation".into(),
            summary: "model-system relation changed".into(),
            target: None,
            base_value: b.map(ModelSystemRelation::format_summary),
            head_value: h.map(ModelSystemRelation::format_summary),
            provenance: prov_for(base, head, "semantics.model_system_relation")
                .or(Some(ProvenanceLabel::Receipt)),
        });
    }
    if base.semantics.correspondence_model_system_relation
        != head.semantics.correspondence_model_system_relation
    {
        let b = base.semantics.correspondence_model_system_relation.as_ref();
        let h = head.semantics.correspondence_model_system_relation.as_ref();
        let severity = if is_relation_regression(b, h) {
            DiffSeverity::Regression
        } else if is_relation_regression(h, b) {
            DiffSeverity::Improvement
        } else {
            DiffSeverity::Change
        };
        changes.push(DiffEntry {
            severity,
            field: "semantics.correspondence_model_system_relation".into(),
            summary: "correspondence model-system relation changed".into(),
            target: None,
            base_value: b.map(ModelSystemRelation::format_summary),
            head_value: h.map(ModelSystemRelation::format_summary),
            provenance: prov_for(base, head, "semantics.correspondence_model_system_relation")
                .or(Some(ProvenanceLabel::Receipt)),
        });
    }
    if base.semantics.correspondence_qualifiers != head.semantics.correspondence_qualifiers {
        let b = base.semantics.correspondence_qualifiers.as_ref();
        let h = head.semantics.correspondence_qualifiers.as_ref();
        let severity = if is_qualifiers_regression(b, h) {
            DiffSeverity::Regression
        } else if is_qualifiers_regression(h, b) {
            DiffSeverity::Improvement
        } else {
            DiffSeverity::Change
        };
        changes.push(DiffEntry {
            severity,
            field: "semantics.correspondence_qualifiers".into(),
            summary: "correspondence qualifiers changed".into(),
            target: None,
            base_value: b.map(CorrespondenceQualifiers::format_summary),
            head_value: h.map(CorrespondenceQualifiers::format_summary),
            provenance: prov_for(base, head, "semantics.correspondence_qualifiers")
                .or(Some(ProvenanceLabel::Receipt)),
        });
    }
    diff_opt_scalar_change(
        &mut changes,
        "semantics.upstream_repository",
        "upstream reference repository changed",
        base.semantics.upstream_repository.as_deref(),
        head.semantics.upstream_repository.as_deref(),
        prov_for(base, head, "semantics.upstream_repository"),
    );
    diff_opt_scalar_change(
        &mut changes,
        "semantics.upstream_commit",
        "upstream reference commit changed",
        base.semantics.upstream_commit.as_deref(),
        head.semantics.upstream_commit.as_deref(),
        prov_for(base, head, "semantics.upstream_commit"),
    );
    diff_opt_scalar_change(
        &mut changes,
        "subject.spec_closure_sha256",
        "spec-closure digest changed",
        base.subject.spec_closure_sha256.as_deref(),
        head.subject.spec_closure_sha256.as_deref(),
        prov_for(base, head, "subject.spec_closure_sha256").or(Some(ProvenanceLabel::Receipt)),
    );
    diff_source_digests(&mut changes, base, head);

    if check_sidecar_parity(&mut changes, base, head, "semantics.profile_card_sha256") {
        diff_opt_scalar_change(
            &mut changes,
            "semantics.profile_card_sha256",
            "semantics profile card file digest changed (sidecar-unbound)",
            base.semantics.profile_card_sha256.as_deref(),
            head.semantics.profile_card_sha256.as_deref(),
            prov_for(base, head, "semantics.profile_card_sha256")
                .or(Some(ProvenanceLabel::SidecarUnbound)),
        );
    }
    if check_sidecar_parity(&mut changes, base, head, "semantics.profile_card_declared_hash") {
        diff_opt_scalar_change(
            &mut changes,
            "semantics.profile_card_declared_hash",
            "semantics profile card declared hash changed (sidecar-unbound)",
            base.semantics.profile_card_declared_hash.as_deref(),
            head.semantics.profile_card_declared_hash.as_deref(),
            prov_for(base, head, "semantics.profile_card_declared_hash")
                .or(Some(ProvenanceLabel::SidecarUnbound)),
        );
    }
    if check_sidecar_parity(&mut changes, base, head, "trusted_base.root_manifest_sha256") {
        diff_opt_scalar_change(
            &mut changes,
            "trusted_base.root_manifest_sha256",
            "root manifest digest changed (sidecar-unbound)",
            base.trusted_base.root_manifest_sha256.as_deref(),
            head.trusted_base.root_manifest_sha256.as_deref(),
            Some(ProvenanceLabel::SidecarUnbound),
        );
    }

    if base.non_vacuity.status != head.non_vacuity.status {
        let severity =
            classify_non_vacuity_transition(&base.non_vacuity.status, &head.non_vacuity.status);
        changes.push(DiffEntry {
            severity,
            field: "non_vacuity.status".into(),
            summary: "non-vacuity status changed".into(),
            target: None,
            base_value: Some(base.non_vacuity.status.clone()),
            head_value: Some(head.non_vacuity.status.clone()),
            provenance: prov_for(base, head, "non_vacuity.status"),
        });
    }

    // When diffing pre-rendered statement JSON files or supplied
    // `--*-inspect-json`, downgrade every diff entry to `sidecar-unbound`.
    if !verified_from_receipts {
        for ch in &mut changes {
            ch.provenance = Some(ProvenanceLabel::SidecarUnbound);
        }
    }

    let has_regressions = changes.iter().any(|c| c.severity == DiffSeverity::Regression);

    StatementDiff {
        schema: STATEMENT_DIFF_SCHEMA.to_owned(),
        verified_from_receipts,
        base_statement_sha256: base.statement_sha256.clone(),
        head_statement_sha256: head.statement_sha256.clone(),
        base_receipt_sha256: base.subject.receipt_sha256.clone(),
        head_receipt_sha256: head.subject.receipt_sha256.clone(),
        has_regressions,
        added_items,
        removed_items,
        unchanged_items,
        changes,
    }
}

fn weaker_provenance(
    a: Option<ProvenanceLabel>,
    b: Option<ProvenanceLabel>,
) -> Option<ProvenanceLabel> {
    let rank = |p: ProvenanceLabel| -> u8 {
        match p {
            ProvenanceLabel::SidecarUnbound => 0,
            ProvenanceLabel::ReceiptSupplied => 1,
            ProvenanceLabel::SidecarBound => 2,
            ProvenanceLabel::ReceiptRaw => 3,
            ProvenanceLabel::Receipt => 4,
        }
    };
    match (a, b) {
        (Some(x), Some(y)) => Some(if rank(x) <= rank(y) { x } else { y }),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

fn diff_spec_bloat_warnings(
    changes: &mut Vec<DiffEntry>,
    base_list: &[SpecBloatWarning],
    head_list: &[SpecBloatWarning],
    provenance: Option<ProvenanceLabel>,
) {
    let base_map: BTreeMap<RustSpecKey<'_>, &SpecBloatWarning> = base_list
        .iter()
        .map(|w| {
            ((w.source_path.as_str(), w.item_name.as_str(), w.context.as_deref(), w.ordinal), w)
        })
        .collect();
    let head_map: BTreeMap<RustSpecKey<'_>, &SpecBloatWarning> = head_list
        .iter()
        .map(|w| {
            ((w.source_path.as_str(), w.item_name.as_str(), w.context.as_deref(), w.ordinal), w)
        })
        .collect();
    let fmt_counts = |w: &SpecBloatWarning| {
        format!("spec={} lines > code={} lines", w.spec_lines, w.rust_code_lines)
    };
    let all_keys: BTreeSet<RustSpecKey<'_>> =
        base_map.keys().chain(head_map.keys()).copied().collect();
    for key in all_keys {
        let target = format_rust_spec_key(key);
        match (base_map.get(&key), head_map.get(&key)) {
            (None, Some(added)) => changes.push(DiffEntry {
                severity: DiffSeverity::Regression,
                field: "claim.spec_bloat_warnings".into(),
                summary: "added spec-longer-than-code warning".into(),
                target: Some(target),
                base_value: None,
                head_value: Some(fmt_counts(added)),
                provenance,
            }),
            (Some(removed), None) => changes.push(DiffEntry {
                severity: DiffSeverity::Improvement,
                field: "claim.spec_bloat_warnings".into(),
                summary: "removed spec-longer-than-code warning".into(),
                target: Some(target),
                base_value: Some(fmt_counts(removed)),
                head_value: None,
                provenance,
            }),
            (Some(b), Some(h))
                if b.spec_lines != h.spec_lines || b.rust_code_lines != h.rust_code_lines =>
            {
                changes.push(DiffEntry {
                    severity: DiffSeverity::Change,
                    field: "claim.spec_bloat_warnings".into(),
                    summary: "spec-longer-than-code line counts changed".into(),
                    target: Some(target),
                    base_value: Some(fmt_counts(b)),
                    head_value: Some(fmt_counts(h)),
                    provenance,
                });
            }
            _ => {}
        }
    }
}

fn diff_monotonic_risk_multiset(
    changes: &mut Vec<DiffEntry>,
    field: &str,
    label: &str,
    base_list: &[String],
    head_list: &[String],
    provenance: Option<ProvenanceLabel>,
) {
    let mut base_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for item in base_list {
        *base_counts.entry(item.as_str()).or_insert(0) += 1;
    }
    let mut head_counts: BTreeMap<&str, usize> = BTreeMap::new();
    for item in head_list {
        *head_counts.entry(item.as_str()).or_insert(0) += 1;
    }
    let all_keys: BTreeSet<&str> = base_counts.keys().chain(head_counts.keys()).copied().collect();
    for key in all_keys {
        let b = base_counts.get(key).copied().unwrap_or(0);
        let h = head_counts.get(key).copied().unwrap_or(0);
        if h > b {
            let val =
                if b == 0 && h == 1 { key.to_owned() } else { format!("{key} (count {b} -> {h})") };
            changes.push(DiffEntry {
                severity: DiffSeverity::Regression,
                field: field.to_owned(),
                summary: format!("added {label}"),
                target: None,
                base_value: (b > 0).then(|| format!("{b}")),
                head_value: Some(val),
                provenance,
            });
        } else if b > h {
            let val =
                if h == 0 && b == 1 { key.to_owned() } else { format!("{key} (count {b} -> {h})") };
            changes.push(DiffEntry {
                severity: DiffSeverity::Improvement,
                field: field.to_owned(),
                summary: format!("removed {label}"),
                target: None,
                base_value: Some(val),
                head_value: (h > 0).then(|| format!("{h}")),
                provenance,
            });
        }
    }
}

fn diff_claim_kinds(
    changes: &mut Vec<DiffEntry>,
    base: &VerificationStatement,
    head: &VerificationStatement,
) {
    // For non-envelope receipts (`envelope_present == false`), v1
    // `panic-freedom` depends on `mir_profile_version` (which may come from
    // `receipt-raw` or `sidecar-bound` `capture.json`). Skip diffing receipt
    // kinds only when both sides genuinely lack an envelope and one side
    // omitted `--capture-json` leaving `mir_profile_version` unknown.
    let both_non_envelope = !base.claim.envelope_present && !head.claim.envelope_present;
    let non_envelope_profile_mismatch = both_non_envelope
        && base.semantics.mir_profile_version.is_some()
            != head.semantics.mir_profile_version.is_some();
    if non_envelope_profile_mismatch {
        let bp = base.field_provenance.get("semantics.mir_profile_version").copied();
        let hp = head.field_provenance.get("semantics.mir_profile_version").copied();
        let severity = if base.semantics.mir_profile_version.is_some() {
            DiffSeverity::Regression
        } else {
            DiffSeverity::Change
        };
        changes.push(DiffEntry {
            severity,
            field: "claim.kinds".into(),
            summary:
                "sidecar coverage mismatch on profile-derived claim kinds (skipping value diff)"
                    .into(),
            target: None,
            base_value: Some(prov_label_str(bp).to_owned()),
            head_value: Some(prov_label_str(hp).to_owned()),
            provenance: hp.or(bp),
        });
    } else {
        let receipt_kinds_prov = if both_non_envelope {
            weaker_provenance(
                base.field_provenance.get("semantics.mir_profile_version").copied(),
                head.field_provenance.get("semantics.mir_profile_version").copied(),
            )
        } else {
            weaker_provenance(
                base.field_provenance.get("claim.kinds").copied(),
                head.field_provenance.get("claim.kinds").copied(),
            )
        };
        diff_ranked_claim_kinds(
            changes,
            "claim.kinds",
            "claim kind",
            &base.claim.kinds,
            &head.claim.kinds,
            receipt_kinds_prov,
        );
    }

    // Non-normative `functional` kinds are inferred from `--spec-closure` or
    // `--source-root`; diff them only when both sides have matching sidecar
    // coverage for those inputs.
    let base_sidecar_cov = (
        base.field_provenance.get("claim.expanded_contracts").copied(),
        base.field_provenance.get("claim.rust_surface_specs").copied(),
    );
    let head_sidecar_cov = (
        head.field_provenance.get("claim.expanded_contracts").copied(),
        head.field_provenance.get("claim.rust_surface_specs").copied(),
    );
    if base_sidecar_cov == head_sidecar_cov {
        diff_ranked_claim_kinds(
            changes,
            "claim.non_normative_kinds",
            "non-normative claim kind",
            &base.claim.non_normative_kinds,
            &head.claim.non_normative_kinds,
            Some(ProvenanceLabel::SidecarUnbound),
        );
    } else {
        changes.push(DiffEntry {
            severity: DiffSeverity::Change,
            field: "claim.non_normative_kinds".into(),
            summary: "sidecar coverage mismatch on non-normative claim kinds (skipping value diff)"
                .into(),
            target: None,
            base_value: Some(format!(
                "spec-closure={}, source-root={}",
                prov_label_str(base_sidecar_cov.0),
                prov_label_str(base_sidecar_cov.1)
            )),
            head_value: Some(format!(
                "spec-closure={}, source-root={}",
                prov_label_str(head_sidecar_cov.0),
                prov_label_str(head_sidecar_cov.1)
            )),
            provenance: Some(ProvenanceLabel::SidecarUnbound),
        });
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ClaimKindStrength {
    not_sorry: bool,
    not_tainted: bool,
    corr_applicable: bool,
    no_tcb_shims: bool,
    prov_unqualified: bool,
    no_excluded_traits: bool,
    stable_channel: bool,
    non_experimental: bool,
    /// `0 = unknown`, `1 = bounded`, `2 = unbounded`.
    horizon_rank: u8,
    horizon_k: u64,
    full_coverage: bool,
}

impl ClaimKindStrength {
    fn is_weaker_than(self, other: Self) -> bool {
        (!self.not_sorry && other.not_sorry)
            || (!self.not_tainted && other.not_tainted)
            || (!self.corr_applicable && other.corr_applicable)
            || (!self.no_tcb_shims && other.no_tcb_shims)
            || (!self.prov_unqualified && other.prov_unqualified)
            || (!self.no_excluded_traits && other.no_excluded_traits)
            || (!self.stable_channel && other.stable_channel)
            || (!self.non_experimental && other.non_experimental)
            || self.horizon_rank < other.horizon_rank
            || (self.horizon_rank == 1
                && other.horizon_rank == 1
                && self.horizon_k < other.horizon_k)
            || (!self.full_coverage && other.full_coverage)
    }
}

fn parse_claim_kind(raw: &str) -> (&str, ClaimKindStrength) {
    let mut strength = ClaimKindStrength {
        not_sorry: true,
        not_tainted: true,
        corr_applicable: true,
        no_tcb_shims: true,
        prov_unqualified: true,
        no_excluded_traits: true,
        stable_channel: true,
        non_experimental: true,
        horizon_rank: 2,
        horizon_k: u64::MAX,
        full_coverage: true,
    };
    let Some((base, rest)) = raw.split_once(" (") else {
        return (raw, strength);
    };
    let inner = rest.strip_suffix(')').unwrap_or(rest);
    for token in inner.split(',').map(str::trim) {
        if token == "partial" {
            strength.full_coverage = false;
        } else if token == "sorry-dependent" {
            strength.not_sorry = false;
            strength.not_tainted = false;
        } else if token == "tainted" {
            strength.not_tainted = false;
        } else if token == "correspondence inapplicable" {
            strength.corr_applicable = false;
        } else if token == "tcb shims" {
            strength.no_tcb_shims = false;
        } else if token == "provenance qualified" {
            strength.prov_unqualified = false;
        } else if token == "excluded traits" {
            strength.no_excluded_traits = false;
        } else if token == "unstable channel" {
            strength.stable_channel = false;
        } else if token == "experimental" {
            strength.non_experimental = false;
        } else if let Some(k_str) = token.strip_prefix("bounded k=") {
            strength.horizon_rank = 1;
            strength.horizon_k = k_str.parse::<u64>().unwrap_or(0);
        } else if token.starts_with("horizon unknown") {
            strength.horizon_rank = 0;
            strength.horizon_k = 0;
        }
    }
    (base, strength)
}

fn diff_ranked_claim_kinds(
    changes: &mut Vec<DiffEntry>,
    field: &str,
    label: &str,
    base_list: &[String],
    head_list: &[String],
    provenance: Option<ProvenanceLabel>,
) {
    let base_map: BTreeMap<&str, (&str, ClaimKindStrength)> = base_list
        .iter()
        .map(|s| {
            let (base, st) = parse_claim_kind(s);
            (base, (s.as_str(), st))
        })
        .collect();
    let head_map: BTreeMap<&str, (&str, ClaimKindStrength)> = head_list
        .iter()
        .map(|s| {
            let (base, st) = parse_claim_kind(s);
            (base, (s.as_str(), st))
        })
        .collect();
    let all_bases: BTreeSet<&str> = base_map.keys().chain(head_map.keys()).copied().collect();
    for base_kind in all_bases {
        match (base_map.get(base_kind), head_map.get(base_kind)) {
            (Some((b_raw, _)), None) => {
                changes.push(DiffEntry {
                    severity: DiffSeverity::Regression,
                    field: field.to_owned(),
                    summary: format!("removed {label}"),
                    target: None,
                    base_value: Some((*b_raw).to_owned()),
                    head_value: None,
                    provenance,
                });
            }
            (None, Some((h_raw, _))) => {
                changes.push(DiffEntry {
                    severity: DiffSeverity::Improvement,
                    field: field.to_owned(),
                    summary: format!("added {label}"),
                    target: None,
                    base_value: None,
                    head_value: Some((*h_raw).to_owned()),
                    provenance,
                });
            }
            (Some((b_raw, b_st)), Some((h_raw, h_st))) if b_raw != h_raw => {
                let (severity, summary) = if h_st.is_weaker_than(*b_st) {
                    (DiffSeverity::Regression, format!("weakened {label}"))
                } else if b_st.is_weaker_than(*h_st) {
                    (DiffSeverity::Improvement, format!("strengthened {label}"))
                } else {
                    (DiffSeverity::Change, format!("{label} changed"))
                };
                changes.push(DiffEntry {
                    severity,
                    field: field.to_owned(),
                    summary,
                    target: None,
                    base_value: Some((*b_raw).to_owned()),
                    head_value: Some((*h_raw).to_owned()),
                    provenance,
                });
            }
            _ => {}
        }
    }
}

type RustSpecKey<'a> = (&'a str, &'a str, Option<&'a str>, usize);

fn format_rust_spec_key((src, item, ctx, ord): RustSpecKey<'_>) -> String {
    match ctx {
        Some(c) => format!("{src} ({c})::{item}#{ord}"),
        None => format!("{src}::{item}#{ord}"),
    }
}

fn diff_rust_surface_specs(
    changes: &mut Vec<DiffEntry>,
    base_specs: &[RustSurfaceSpec],
    head_specs: &[RustSurfaceSpec],
    provenance: Option<ProvenanceLabel>,
) {
    let base_map: BTreeMap<RustSpecKey<'_>, String> = base_specs
        .iter()
        .map(|s| {
            (
                (s.source_path.as_str(), s.item_name.as_str(), s.context.as_deref(), s.ordinal),
                s.attributes.join("\n"),
            )
        })
        .collect();
    let head_map: BTreeMap<RustSpecKey<'_>, String> = head_specs
        .iter()
        .map(|s| {
            (
                (s.source_path.as_str(), s.item_name.as_str(), s.context.as_deref(), s.ordinal),
                s.attributes.join("\n"),
            )
        })
        .collect();
    let all_keys: BTreeSet<RustSpecKey<'_>> =
        base_map.keys().chain(head_map.keys()).copied().collect();
    for key in all_keys {
        let label = format_rust_spec_key(key);
        match (base_map.get(&key), head_map.get(&key)) {
            (Some(b), Some(h)) if b != h => changes.push(DiffEntry {
                severity: DiffSeverity::Change,
                field: "claim.rust_surface_specs".into(),
                summary: "Rust surface spec changed".into(),
                target: Some(label),
                base_value: Some(b.clone()),
                head_value: Some(h.clone()),
                provenance,
            }),
            (None, Some(h)) => changes.push(DiffEntry {
                severity: DiffSeverity::Change,
                field: "claim.rust_surface_specs".into(),
                summary: "added Rust surface spec".into(),
                target: Some(label),
                base_value: None,
                head_value: Some(h.clone()),
                provenance,
            }),
            (Some(b), None) => changes.push(DiffEntry {
                severity: DiffSeverity::Change,
                field: "claim.rust_surface_specs".into(),
                summary: "removed Rust surface spec".into(),
                target: Some(label),
                base_value: Some(b.clone()),
                head_value: None,
                provenance,
            }),
            _ => {}
        }
    }
}

fn contract_summary_string(c: &ExpandedContract) -> String {
    format!(
        "norm={:?}; unsafe={:?}; sig={:?}; safety={:?}; beh={:?}; post={:?}; max_steps={:?}; term={}; no_unwind={}; no_abort={}; req_inhab={}",
        c.normative_verified,
        c.is_unsafe,
        c.signature,
        c.safety_pre,
        c.behavior_pre,
        c.post_return,
        c.max_steps,
        c.terminates,
        c.no_unwind,
        c.no_abort,
        c.require_inhabited
    )
}

fn diff_expanded_contracts(
    changes: &mut Vec<DiffEntry>,
    base_contracts: &[ExpandedContract],
    head_contracts: &[ExpandedContract],
    provenance: Option<ProvenanceLabel>,
) {
    let base_map: BTreeMap<&str, String> =
        base_contracts.iter().map(|c| (c.identity.as_str(), contract_summary_string(c))).collect();
    let head_map: BTreeMap<&str, String> =
        head_contracts.iter().map(|c| (c.identity.as_str(), contract_summary_string(c))).collect();
    let all_ids: BTreeSet<&str> = base_map.keys().chain(head_map.keys()).copied().collect();
    for id in all_ids {
        match (base_map.get(id), head_map.get(id)) {
            (Some(b), Some(h)) if b != h => changes.push(DiffEntry {
                severity: DiffSeverity::Change,
                field: "claim.expanded_contracts".into(),
                summary: "expanded contract changed".into(),
                target: Some(id.to_owned()),
                base_value: Some(b.clone()),
                head_value: Some(h.clone()),
                provenance,
            }),
            (None, Some(h)) => changes.push(DiffEntry {
                severity: DiffSeverity::Change,
                field: "claim.expanded_contracts".into(),
                summary: "added expanded contract".into(),
                target: Some(id.to_owned()),
                base_value: None,
                head_value: Some(h.clone()),
                provenance,
            }),
            (Some(b), None) => changes.push(DiffEntry {
                severity: DiffSeverity::Change,
                field: "claim.expanded_contracts".into(),
                summary: "removed expanded contract".into(),
                target: Some(id.to_owned()),
                base_value: Some(b.clone()),
                head_value: None,
                provenance,
            }),
            _ => {}
        }
    }
}

fn diff_neutral_set(
    changes: &mut Vec<DiffEntry>,
    field: &str,
    label: &str,
    base_list: &[String],
    head_list: &[String],
    provenance: Option<ProvenanceLabel>,
) {
    let base_set: BTreeSet<&str> = base_list.iter().map(String::as_str).collect();
    let head_set: BTreeSet<&str> = head_list.iter().map(String::as_str).collect();
    for added in head_set.difference(&base_set) {
        changes.push(DiffEntry {
            severity: DiffSeverity::Change,
            field: field.to_owned(),
            summary: format!("added {label}"),
            target: None,
            base_value: None,
            head_value: Some((*added).to_owned()),
            provenance,
        });
    }
    for removed in base_set.difference(&head_set) {
        changes.push(DiffEntry {
            severity: DiffSeverity::Change,
            field: field.to_owned(),
            summary: format!("removed {label}"),
            target: None,
            base_value: Some((*removed).to_owned()),
            head_value: None,
            provenance,
        });
    }
}

fn diff_source_digests(
    changes: &mut Vec<DiffEntry>,
    base: &VerificationStatement,
    head: &VerificationStatement,
) {
    let base_map: BTreeMap<&str, &str> = base
        .subject
        .source_digests
        .iter()
        .map(|s| (s.relative_path.as_str(), s.sha256.as_str()))
        .collect();
    let head_map: BTreeMap<&str, &str> = head
        .subject
        .source_digests
        .iter()
        .map(|s| (s.relative_path.as_str(), s.sha256.as_str()))
        .collect();
    let all_paths: BTreeSet<&str> = base_map.keys().chain(head_map.keys()).copied().collect();
    let prov = prov_for(base, head, "subject.source_digests");
    for path in all_paths {
        match (base_map.get(path), head_map.get(path)) {
            (Some(b), Some(h)) if b != h => changes.push(DiffEntry {
                severity: DiffSeverity::Change,
                field: "subject.source_digests".into(),
                summary: "source digest changed".into(),
                target: Some(path.to_owned()),
                base_value: Some((*b).to_owned()),
                head_value: Some((*h).to_owned()),
                provenance: prov,
            }),
            (None, Some(h)) => changes.push(DiffEntry {
                severity: DiffSeverity::Change,
                field: "subject.source_digests".into(),
                summary: "added source".into(),
                target: Some(path.to_owned()),
                base_value: None,
                head_value: Some((*h).to_owned()),
                provenance: prov,
            }),
            (Some(b), None) => changes.push(DiffEntry {
                severity: DiffSeverity::Change,
                field: "subject.source_digests".into(),
                summary: "removed source".into(),
                target: Some(path.to_owned()),
                base_value: Some((*b).to_owned()),
                head_value: None,
                provenance: prov,
            }),
            _ => {}
        }
    }
}

fn diff_scalar_change(
    changes: &mut Vec<DiffEntry>,
    field: &str,
    summary: &str,
    base: &str,
    head: &str,
    provenance: Option<ProvenanceLabel>,
) {
    if base != head {
        changes.push(DiffEntry {
            severity: DiffSeverity::Change,
            field: field.to_owned(),
            summary: summary.to_owned(),
            target: None,
            base_value: Some(base.to_owned()),
            head_value: Some(head.to_owned()),
            provenance,
        });
    }
}

fn diff_opt_scalar_change(
    changes: &mut Vec<DiffEntry>,
    field: &str,
    summary: &str,
    base: Option<&str>,
    head: Option<&str>,
    provenance: Option<ProvenanceLabel>,
) {
    if base != head {
        changes.push(DiffEntry {
            severity: DiffSeverity::Change,
            field: field.to_owned(),
            summary: summary.to_owned(),
            target: None,
            base_value: base.map(str::to_owned),
            head_value: head.map(str::to_owned),
            provenance,
        });
    }
}

fn diff_monotonic_bool(
    changes: &mut Vec<DiffEntry>,
    field: &str,
    summary: &str,
    base: bool,
    head: bool,
    provenance: Option<ProvenanceLabel>,
) {
    if base != head {
        let severity =
            if base && !head { DiffSeverity::Regression } else { DiffSeverity::Improvement };
        changes.push(DiffEntry {
            severity,
            field: field.to_owned(),
            summary: summary.to_owned(),
            target: None,
            base_value: Some(base.to_string()),
            head_value: Some(head.to_string()),
            provenance,
        });
    }
}

fn diff_monotonic_benefit_set(
    changes: &mut Vec<DiffEntry>,
    field: &str,
    label: &str,
    base_list: &[String],
    head_list: &[String],
    provenance: Option<ProvenanceLabel>,
) {
    let base_set: BTreeSet<&str> = base_list.iter().map(String::as_str).collect();
    let head_set: BTreeSet<&str> = head_list.iter().map(String::as_str).collect();

    for removed in base_set.difference(&head_set) {
        changes.push(DiffEntry {
            severity: DiffSeverity::Regression,
            field: field.to_owned(),
            summary: format!("removed {label}"),
            target: None,
            base_value: Some((*removed).to_owned()),
            head_value: None,
            provenance,
        });
    }
    for added in head_set.difference(&base_set) {
        changes.push(DiffEntry {
            severity: DiffSeverity::Improvement,
            field: field.to_owned(),
            summary: format!("added {label}"),
            target: None,
            base_value: None,
            head_value: Some((*added).to_owned()),
            provenance,
        });
    }
}

fn diff_monotonic_risk_set(
    changes: &mut Vec<DiffEntry>,
    field: &str,
    label: &str,
    base_list: &[String],
    head_list: &[String],
    provenance: Option<ProvenanceLabel>,
) {
    let base_set: BTreeSet<&str> = base_list.iter().map(String::as_str).collect();
    let head_set: BTreeSet<&str> = head_list.iter().map(String::as_str).collect();

    for added in head_set.difference(&base_set) {
        changes.push(DiffEntry {
            severity: DiffSeverity::Regression,
            field: field.to_owned(),
            summary: format!("added {label}"),
            target: None,
            base_value: None,
            head_value: Some((*added).to_owned()),
            provenance,
        });
    }
    for removed in base_set.difference(&head_set) {
        changes.push(DiffEntry {
            severity: DiffSeverity::Improvement,
            field: field.to_owned(),
            summary: format!("removed {label}"),
            target: None,
            base_value: Some((*removed).to_owned()),
            head_value: None,
            provenance,
        });
    }
}
