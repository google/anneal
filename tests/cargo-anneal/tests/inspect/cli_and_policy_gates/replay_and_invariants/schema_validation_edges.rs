// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use cargo_anneal::core::inspect::{
    profile::{ArtifactAxis, AxiomAxis, ContainmentAxis, ReplayAxis, ScopeAxis, TaintAxis},
    schema::{
        InspectParseError, PolicyRequirements, ReceiptEnvelope, UNSTABLE_FEATURES_ASSUMPTION,
        UnknownFieldsPolicy, parse_and_validate_receipt, parse_and_validate_receipt_with_max_bytes,
    },
};
use serde_json::{Value, json};

use crate::sample_receipt_bundle;

fn parse_env(v: &Value) -> ReceiptEnvelope {
    parse_and_validate_receipt(&serde_json::to_vec(v).unwrap()).unwrap()
}

fn parse_op_err(v: &Value) -> String {
    match parse_and_validate_receipt(&serde_json::to_vec(v).unwrap()) {
        Err(InspectParseError::Operational(msg)) => msg,
        other => panic!("expected operational error, got: {other:?}"),
    }
}

fn assert_has_all(msgs: &[String], needles: &[&str]) {
    for needle in needles {
        assert!(msgs.iter().any(|m| m.contains(needle)), "missing {needle:?} in {msgs:?}");
    }
}

fn base_failure() -> Value {
    json!({
        "schema_version": 3,
        "status": "proof_failed",
        "taint_reasons": [],
        "elaboration_sandbox": "linux_bwrap",
        "phase": "audit",
        "reason": "heartbeat_limit_exceeded",
        "detail": "kernel heartbeat limit exceeded"
    })
}

fn with_field_v(base: &Value, key: &str, val: Value) -> Vec<String> {
    let mut r = base.clone();
    r[key] = val;
    parse_env(&r).invariant_violations
}

fn make_ndjson(base: &Value) -> Value {
    let mut r = base.clone();
    let audit = r["audit"].as_object_mut().unwrap();
    audit.remove("checkedAlternateProofs");
    let h = "b".repeat(64);
    let fields = json!({
        "auditMode": "ndjson_comparator", "kernelsPassed": ["nanoda_bin", "con-ron"],
        "paranoidQuorum": false, "expectedConeDeclarations": 5, "pinnedPrimitivesCount": 39,
        "sysrootPinnedDeclarations": 7, "expectedConeSha256": h, "proofNdjsonSha256": h,
        "initPrimitivesSha256": h, "sysrootPinsSha256": h, "leanexportSha256": h,
        "nanodaBinSha256": h, "conRonSha256": h,
        "timingMs": {
            "initPrimitives": 1, "targetConsts": 1, "sysrootPins": 1, "exportExpected": 1,
            "exportProof": 1, "rustCompare": 1, "nanoda": 1, "conRon": 1,
            "paranoidQuorum": 0, "total": 9
        }
    });
    audit.extend(fields.as_object().unwrap().clone());
    r
}

#[test]
fn evaluate_policy_gates_and_failure_envelope_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(tmp.path());

    // Envelope byte cap, root type, schema_version, and status rejections.
    let bytes = serde_json::to_vec(&clean).unwrap();
    let cap_err = parse_and_validate_receipt_with_max_bytes(&bytes, 16).unwrap_err();
    assert!(matches!(cap_err, InspectParseError::Operational(m) if m.contains("16-byte cap")));
    assert!(parse_op_err(&json!([])).contains("JSON object"));
    for ver in [2, 4] {
        let mut bad_ver = clean.clone();
        bad_ver["schema_version"] = json!(ver);
        assert!(parse_op_err(&bad_ver).contains("unsupported schema_version"));
    }
    let mut bad_st = clean.clone();
    bad_st["status"] = json!("weird_status");
    assert!(parse_op_err(&bad_st).contains("unrecognized Receipt v3 status"));

    // Failure receipt validations and taint_reasons ordering/atom gates.
    let fail = parse_env(&base_failure());
    assert!(fail.invariant_violations.is_empty(), "{:?}", fail.invariant_violations);
    assert!(fail.evaluate_policy(&PolicyRequirements::passive()).is_empty());
    assert_has_all(
        &fail.evaluate_policy(&PolicyRequirements::default()),
        &["status `proof_failed` in phase `audit` did not succeed"],
    );
    let p = PolicyRequirements::passive;
    for pol in [
        PolicyRequirements { require_untainted: true, ..p() },
        PolicyRequirements { require_crate_scope: true, ..p() },
        PolicyRequirements { require_containment: true, ..p() },
        PolicyRequirements { require_kernel_replay: Some(1), ..p() },
        PolicyRequirements { allowed_axioms: Some(BTreeSet::new()), ..p() },
        PolicyRequirements { allowed_unstable_features: Some(BTreeSet::new()), ..p() },
        PolicyRequirements { forbid_incomplete_unstable_features: true, ..p() },
    ] {
        assert_has_all(&fail.evaluate_policy(&pol), &["did not succeed"]);
    }

    let mut bad_fail = base_failure();
    bad_fail["elaboration_sandbox"] = json!("podman");
    bad_fail["phase"] = json!("");
    bad_fail["detail"] = json!("");
    bad_fail["reason"] = json!("oom");
    bad_fail["taint_reasons"] = json!(["unpinned_lean", "sorry_in_proof", "bogus_taint"]);
    assert_has_all(
        &parse_env(&bad_fail).invariant_violations,
        &[
            "unknown elaboration_sandbox `podman`",
            "failure receipt `phase` must be non-empty",
            "failure receipt `detail` must be non-empty",
            "unknown failure receipt `reason` `oom`",
            "unknown taint_reasons atom `bogus_taint`",
            "taint_reasons must be strictly sorted",
        ],
    );

    let mut uf = base_failure();
    uf["elaboration_sandbox"] = json!("none");
    uf["status"] = json!("tool_failed");
    uf["phase"] = json!("capture");
    assert_has_all(
        &parse_env(&uf).invariant_violations,
        &["requires `unsandboxed_elaboration`", "only valid for `proof_failed` in phase `audit`"],
    );

    // Success policy gates: unknown fields, unstable features, scope, replay.
    let mut with_ext = clean.clone();
    with_ext["extra_ext"] = json!(1);
    let ext_env = parse_env(&with_ext);
    assert!(ext_env.evaluate_policy(&p()).is_empty());
    assert_has_all(
        &ext_env.evaluate_policy(&PolicyRequirements::default()),
        &["unverified extensions"],
    );
    let deny_passive = PolicyRequirements { unknown_fields: UnknownFieldsPolicy::Deny, ..p() };
    assert_has_all(&ext_env.evaluate_policy(&deny_passive), &["rejected by --unknown-fields=deny"]);

    let mut unst = clean.clone();
    unst["status"] = json!("tainted_crate_verified");
    unst["taint_reasons"] = json!(["unmodeled_unstable_features"]);
    unst["unstable_features"] = json!({
        "allowed": ["adt_const_params"],
        "observed": ["adt_const_params"],
        "incomplete_observed": ["adt_const_params"]
    });
    unst["configuration"]["allowed_unstable_features"] = json!(["adt_const_params"]);
    unst["configuration"]["observed_unstable_features"] = json!(["adt_const_params"]);
    unst["configuration"]["incomplete_observed_unstable_features"] = json!(["adt_const_params"]);
    unst["assumptions"] = json!(["Rust MIR semantics", UNSTABLE_FEATURES_ASSUMPTION]);
    let unst_env = parse_env(&unst);
    let allow_adt = PolicyRequirements {
        allowed_unstable_features: Some(BTreeSet::from(["adt_const_params".to_owned()])),
        ..Default::default()
    };
    assert!(unst_env.evaluate_policy(&allow_adt).is_empty());
    let forbid_inc =
        PolicyRequirements { forbid_incomplete_unstable_features: true, ..allow_adt.clone() };
    assert_has_all(&unst_env.evaluate_policy(&forbid_inc), &["incomplete unstable feature"]);
    let wrong_set = PolicyRequirements {
        allowed_unstable_features: Some(BTreeSet::from(["other".to_owned()])),
        ..Default::default()
    };
    assert_has_all(&unst_env.evaluate_policy(&wrong_set), &["outside --allowed-unstable-features"]);

    let mut extra_taint = unst.clone();
    extra_taint["taint_reasons"] =
        json!(["unmodeled_unstable_features", "unsandboxed_elaboration"]);
    assert_has_all(
        &parse_env(&extra_taint).evaluate_policy(&allow_adt),
        &["tainted (unsandboxed_elaboration)"],
    );

    let mut unit_rec = clean.clone();
    unit_rec["status"] = json!("selected_unit_verified");
    unit_rec["scope"] = json!({"kind": "selected_unit", "roots": ["demo::zero"]});
    unit_rec["elaboration_sandbox"] = json!("none");
    unit_rec["taint_reasons"] = json!(["unsandboxed_elaboration"]);
    unit_rec["audit"]["kernelsPassed"] = json!(["lean4", "lean4", " "]);
    let strict_gates = PolicyRequirements {
        require_crate_scope: true,
        require_containment: true,
        require_kernel_replay: Some(2),
        allowed_axioms: Some(BTreeSet::from(["propext".to_owned()])),
        ..p()
    };
    assert_has_all(
        &parse_env(&unit_rec).evaluate_policy(&strict_gates),
        &[
            "expected whole-crate scope `crate`",
            "unsandboxed elaboration",
            "verified 1 replay kernel(s), below required 2",
            "outside --allowed-axioms allowlist",
        ],
    );
}

#[test]
fn structured_subparsers_stage_horizon_relation_shims_and_unstable() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(tmp.path());

    for st in ["stage0_alpha", "stage1_audited", "stage2_hardened"] {
        assert!(with_field_v(&clean, "assurance_stage", json!(st)).is_empty());
    }
    assert_has_all(
        &with_field_v(&clean, "assurance_stage", json!("stage9")),
        &["unknown assurance_stage `stage9`"],
    );

    assert_has_all(
        &with_field_v(&clean, "horizon", json!({"kind": "unbounded", "k": 1})),
        &["unbounded `horizon` must omit `k`"],
    );
    let mut bad_h = clean.clone();
    bad_h["horizon"] = json!({"kind": "bounded"});
    assert!(parse_op_err(&bad_h).contains("missing required field `/horizon/k`"));
    assert_has_all(
        &with_field_v(&clean, "horizon", json!({"kind": "weird"})),
        &["unknown horizon.kind `weird`"],
    );

    // Provenance relation, claim_kind, tcb_shims, and permitted_axioms checks.
    let mut prov_bad = clean.clone();
    prov_bad["correspondence_provenance"]["schema_version"] = json!(3);
    prov_bad["correspondence_provenance"]["claim_kind"] = json!("exact_refines");
    prov_bad["correspondence_provenance"]["taint_reasons"] = json!([]);
    prov_bad["correspondence_provenance"]["patched_files"] = json!([]);
    prov_bad["correspondence_provenance"]["qualifiers"] =
        json!({"choice_total": true, "assumed_seams": [], "scope_kind": "full_gate"});
    prov_bad["correspondence_provenance"]["permitted_axioms"] =
        json!(["BadAx", "propext", "Quot.sound"]);
    prov_bad["correspondence_provenance"]["model_system_relation"] = json!({
        "kind": "embedding", "qualifier": "wf_stutter", "direction": "forward",
        "anchored_at": " bad ", "licensed_claim_shapes": ["general_hyper", "termination"],
        "unmodeled_downstream": ["u", "u", ""]
    });
    prov_bad["correspondence_provenance"]["tcb_shims"] = json!([
        {
            "id": " s1 ", "kind": "bad_kind", "status": "bad_st",
            "sha256": "dead", "guards": ["", "g", "g"]
        },
        {"id": "s2", "kind": "assumed_seam", "commit": " c ", "status": "assumed"},
        {"id": "s2", "kind": "assumed_seam", "commit": "c2", "status": "proved"}
    ]);
    assert_has_all(
        &parse_env(&prov_bad).invariant_violations,
        &[
            "unexpected entry `BadAx`",
            "strictly sorted and duplicate-free",
            "kind `embedding` does not admit `wf_stutter`",
            "anchored_at must be trimmed and non-empty",
            "general_hyper` requires bidirectional lock_step",
            "must not contain empty strings",
            "duplicate guard `g`",
            "claim_kind `exact_refines` is incompatible",
            "64-character SHA-256 hex digest",
            "duplicate tcb_shims id `s2`",
            "unknown /correspondence_provenance/tcb_shims/0.kind",
            "unknown /correspondence_provenance/tcb_shims/0.status",
        ],
    );

    assert_has_all(
        &with_field_v(
            &clean,
            "tcb_shims",
            json!([{"id": "x", "kind": "assumed_seam", "status": "assumed"}]),
        ),
        &["must specify at least one of `commit` or `sha256`"],
    );

    // Unstable features validation & envelope cross-checks.
    let bad_unst = json!({
        "allowed": ["Bad-Feat"], "observed": ["extra_obs"], "incomplete_observed": ["missing_inc"]
    });
    assert_has_all(
        &with_field_v(&clean, "unstable_features", bad_unst),
        &[
            "invalid feature name `Bad-Feat`",
            "unstable_features.observed `extra_obs` is not allowed",
            "unstable_features.incomplete_observed `missing_inc` is not observed",
            "`unmodeled_unstable_features` taint must match presence",
            "unstable_features.allowed disagrees with the capture configuration",
        ],
    );
}

#[test]
fn ndjson_comparator_shards_and_profile_projection_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(tmp.path());

    // AssuranceProfile projections across crate, unit, and failure receipts.
    let ce = parse_env(&clean);
    assert_eq!(ce.profile.taint, TaintAxis::Untainted);
    assert_eq!(ce.profile.scope, ScopeAxis::WholeCrate { selected_bodies: 1, census_items: 1 });
    assert_eq!(ce.profile.containment, ContainmentAxis::Sandboxed { mode: "linux_bwrap".into() });
    assert!(matches!(ce.profile.replay, ReplayAxis::MultiKernel { replayed_declarations: 5, .. }));
    assert!(matches!(ce.profile.axioms, AxiomAxis::StrictFoundation { .. }));
    assert_eq!(ce.profile.artifacts, ArtifactAxis::Omitted);

    let mut su = clean.clone();
    su["status"] = json!("tainted_selected_unit_verified");
    su["taint_reasons"] = json!(["unsandboxed_elaboration"]);
    su["elaboration_sandbox"] = json!("none");
    su["artifacts"] = json!("art_out");
    su["scope"] = json!({"kind": "selected_unit", "roots": ["demo::zero"]});
    let sa = su["audit"].as_object_mut().unwrap();
    for k in ["auditMode", "kernelsPassed", "kernelsSkipped", "paranoidQuorum"] {
        sa.remove(k);
    }
    sa.insert("axioms".into(), json!(["Custom.rule"]));
    let su_env = parse_env(&su);
    assert_eq!(su_env.profile.containment, ContainmentAxis::Unsandboxed);
    assert_eq!(su_env.profile.replay, ReplayAxis::SingleKernel { replayed_declarations: 5 });
    assert!(matches!(su_env.profile.axioms, AxiomAxis::Unexpected { .. }));
    assert_eq!(
        su_env.profile.artifacts,
        ArtifactAxis::RetainedPathRecorded { path: "art_out".into() }
    );

    let mut fail_no_sb = base_failure();
    fail_no_sb.as_object_mut().unwrap().remove("elaboration_sandbox");
    let fn_env = parse_env(&fail_no_sb);
    assert_eq!(fn_env.profile.containment, ContainmentAxis::Unknown);
    assert_eq!(fn_env.profile.replay, ReplayAxis::NotReached);
    assert_eq!(fn_env.profile.axioms, AxiomAxis::NotReached);

    // NDJSON comparator invariants and skipped-kernel object format.
    let mut nd = make_ndjson(&clean);
    nd["audit"]["expectedConeDeclarations"] = json!(0);
    nd["audit"]["pinnedPrimitivesCount"] = json!(1);
    nd["audit"]["kernelsPassed"] = json!(["nanoda_bin", "bogus_k", "con-leche"]);
    nd["audit"]["kernelsSkipped"] = json!([{"kernel": "nanoda_bin", "reason": " "}]);
    assert_has_all(
        &parse_env(&nd).invariant_violations,
        &[
            "expectedConeDeclarations must be >= 1",
            "pinnedPrimitivesCount must be 39",
            "unknown NDJSON comparator kernel `bogus_k`",
            "recorded more than once",
            "reason` must be a non-empty string",
            "quorum kernels or digests are recorded without `paranoidQuorum`",
        ],
    );
    nd["audit"]["kernelsSkipped"] = json!([42]);
    assert!(parse_op_err(&nd).contains("must be a string or an object"));

    // Shards manifest invariants.
    let bad_shards = json!({
        "schema_version": 2, "scope": "bad_scope", "total_bodies": 2, "total_sccs": 1,
        "cyclic_sccs": 0, "total_shards": 2, "is_lean_module": false,
        "id_tree_sha256": "a".repeat(64),
        "shards": [{
            "shard_idx": 1, "capture_module": "Wrong.Cap", "proof_module": "Wrong.Proof",
            "capture_sha256": "bad", "num_bodies": 1, "ast_nodes": 3, "has_cycle": true,
            "oversized_scc": true, "scc_ids": [0, 2], "callee_shards": [0],
            "global_def_id_range": [1, 2], "identities": ["id0", ""]
        }]
    });
    assert_has_all(
        &with_field_v(&clean, "shards", bad_shards),
        &[
            "unsupported shards.schema_version 2",
            "unknown shards.scope `bad_scope`",
            "shards.is_lean_module must be true",
            "disagrees with shards array length",
            "shard_idx (1) is out of order",
            "marks oversized_scc with 2 SCCs",
            "out-of-range scc_id 2",
            "references non-earlier shard 0",
            "cyclic_sccs (0) is inconsistent",
        ],
    );
}
