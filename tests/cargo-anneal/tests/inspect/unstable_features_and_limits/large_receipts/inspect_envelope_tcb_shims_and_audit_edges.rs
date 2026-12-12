// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use cargo_anneal::core::inspect::{InspectParseError, parse_and_validate_receipt};

use super::*;

fn cli_ok(path: &Path, args: &[&str], label: &str) {
    let mut full = vec![path.to_str().unwrap()];
    full.extend_from_slice(args);
    let out = run_inspect(&full, None);
    assert_eq!(out.status.code(), Some(0), "{label}: {out:?}");
}

fn cli_err(path: &Path, val: &Value, args: &[&str], rc: i32, needle: &str) {
    fs::write(path, serde_json::to_vec(val).unwrap()).unwrap();
    let mut full = vec![path.to_str().unwrap()];
    full.extend_from_slice(args);
    let out = run_inspect(&full, None);
    let both = format!(
        "{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.status.code(), Some(rc), "{needle}: {both}");
    assert!(both.contains(needle), "expected {needle:?} in:\n{both}");
}

fn core_clean(val: &Value, label: &str) {
    let bytes = serde_json::to_vec(val).unwrap();
    let env = parse_and_validate_receipt(&bytes).unwrap_or_else(|e| panic!("{label}: {e:?}"));
    assert!(
        env.invariant_violations.is_empty() && env.unrecognized_fields.is_empty(),
        "{label}: v={:?} u={:?}",
        env.invariant_violations,
        env.unrecognized_fields
    );
}

fn vio(base: &Value, needle: &str, f: impl FnOnce(&mut Value)) {
    let mut v = base.clone();
    f(&mut v);
    let bytes = serde_json::to_vec(&v).unwrap();
    let env = parse_and_validate_receipt(&bytes).unwrap_or_else(|e| panic!("{needle}: {e:?}"));
    assert!(
        env.invariant_violations.iter().any(|m| m.contains(needle)),
        "expected {needle:?}, got {:?}",
        env.invariant_violations
    );
}

fn cli_deny(p: &Path, base: &Value, needle: &str, f: impl FnOnce(&mut Value)) {
    let mut v = base.clone();
    f(&mut v);
    cli_err(p, &v, &["--passive", "--unknown-fields", "deny"], 2, needle);
}

fn parse_err(val: &Value, needle: &str) {
    let bytes = serde_json::to_vec(val).unwrap();
    match parse_and_validate_receipt(&bytes) {
        Err(InspectParseError::Operational(msg)) => assert!(msg.contains(needle), "{msg}"),
        other => panic!("expected Operational({needle:?}), got {other:?}"),
    }
}

fn unpinned_baseline(art: &Path) -> Value {
    let (mut val, ..) = sample_receipt_bundle(art);
    let (h, h2) = ("b".repeat(64), "d".repeat(64));
    val["status"] = json!("tainted_crate_verified");
    val["taint_reasons"] = json!(["unpinned_lean"]);
    val["toolchain_identity"]["sha256_locked"] = json!([]);
    val["correspondence_provenance"] = json!({"applicable": false, "reason": "unpinned Lean"});
    val["unpinned_lean"] = json!({
        "expected_toolchain": "leanprover/lean4:v4.34.1",
        "observed_version": "4.34.1-custom",
        "lean_binary_sha256": h,
        "foundation_modules": ["Init.Core"],
        "sysroot_modules_sha256": h2,
        "admitted_sysroot_module_count": 12
    });
    val["audit"]["unpinnedLean"] = json!({
        "expectedToolchain": "leanprover/lean4:v4.34.1",
        "observedVersion": "4.34.1-custom",
        "leanBinarySha256": h,
        "foundationModules": ["Init.Core"],
        "sysrootModulesSha256": h2,
        "admittedSysrootModuleCount": 12
    });
    val["tcb_shims"] = json!([{
        "id": "lean-unpinned", "kind": "unpinned_lean", "commit": "deadbeef",
        "sha256": h, "status": "assumed", "guards": ["g_alpha", "g_beta"]
    }]);
    val
}

fn prov_v3_baseline(art: &Path) -> Value {
    let (mut val, ..) = sample_receipt_bundle(art);
    let h = "f".repeat(64);
    val["assurance_stage"] = json!("stage1_audited");
    val["horizon"] = json!({"kind": "bounded", "k": 8});
    val["model_system_relation"] = json!({
        "kind": "simulation", "qualifier": "wf_stutter", "direction": "bidirectional",
        "anchored_at": "lean_spec", "licensed_claim_shapes": ["forall_safety"],
        "unmodeled_downstream": ["llvm_opt"]
    });
    val["correspondence_provenance"] = json!({
        "schema_version": 3,
        "upstream_repository": "https://github.com/proofs-rs/lean-miri",
        "upstream_commit": "c92d1d97",
        "upstream_lean_toolchain": "leanprover/lean4:v4.34.1",
        "build_lean_toolchain": "leanprover/lean4:v4.34.1",
        "upstream_pin_sha256": h,
        "sysroot_foundation_manifest_sha256": h,
        "claim_kind": "exact_refines",
        "permitted_axioms": ["Classical.choice", "Quot.sound", "propext"],
        "model_system_relation": {
            "kind": "simulation", "qualifier": "wf_stutter", "direction": "bidirectional",
            "anchored_at": "lean_spec", "licensed_claim_shapes": ["forall_safety"],
            "unmodeled_downstream": []
        },
        "patched_files": [], "tcb_shims": [], "taint_reasons": [],
        "qualifiers": {"choice_total": true, "assumed_seams": [], "scope_kind": "full_gate"},
        "minirust_upstream": {
            "upstream_repository": "https://github.com/minirust/minirust",
            "upstream_commit": "d821c6e3a3d358fa8a556774dc12b4aa5d0d65ed",
            "upstream_pin_sha256": h, "tarball_sha256": h, "manifest_sha256": h,
            "file_count": 1, "files": {"README.md": h}
        }
    });
    val
}

#[test]
fn tcb_shims_unpinned_lean_and_unknown_field_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (pinned, ..) = sample_receipt_bundle(&d.join("art_pin"));
    let unp = unpinned_baseline(&d.join("art_unp"));
    let p = d.join("in.json");

    // Verify clean unpinned baseline passes `--passive --unknown-fields deny`.
    fs::write(&p, serde_json::to_vec(&unp).unwrap()).unwrap();
    cli_ok(&p, &["--passive", "--unknown-fields", "deny"], "unpinned base");
    core_clean(&unp, "unpinned core");

    let sh = json!([{"id": "u1", "kind": "unpinned_lean", "commit": "c", "status": "assumed"}]);
    vio(&pinned, "without top-level `unpinned_lean`", |v| v["tcb_shims"] = sh.clone());
    let mut no_top_cli = pinned;
    no_top_cli["tcb_shims"] = sh;
    cli_err(&p, &no_top_cli, &["--passive"], 1, "without top-level `unpinned_lean`");

    let mut bad_obj = unp.clone();
    bad_obj["tcb_shims"] = json!([1]);
    parse_err(&bad_obj, "must be a JSON object");
    cli_err(&p, &bad_obj, &["--passive"], 2, "must be a JSON object");
    cli_deny(&p, &unp, "/tcb_shims/0/extra", |v| v["tcb_shims"][0]["extra"] = json!(1));
    cli_deny(&p, &unp, "/unpinned_lean/extra", |v| v["unpinned_lean"]["extra"] = json!(1));

    let s_vio = |n, f: &dyn Fn(&mut Value)| vio(&unp, n, |v| f(&mut v["tcb_shims"][0]));
    s_vio("trimmed and non-empty", &|s| s["id"] = json!("  "));
    s_vio("trimmed and non-empty", &|s| s["id"] = json!(" x "));
    s_vio("unknown /tcb_shims/0.kind", &|s| s["kind"] = json!("bogus"));
    s_vio("commit must be trimmed", &|s| s["commit"] = json!("  "));
    s_vio("64-character SHA-256 hex digest", &|s| s["sha256"] = json!("xyz"));
    s_vio("unknown /tcb_shims/0.status", &|s| s["status"] = json!("maybe"));
    s_vio("must not contain empty strings", &|s| s["guards"] = json!([""]));
    s_vio("duplicate guard", &|s| s["guards"] = json!(["g1", "g1"]));
    s_vio("unpinned_lean.lean_binary_sha256", &|s| s["sha256"] = json!("0".repeat(64)));
    vio(&unp, "64-character SHA-256", |v| v["unpinned_lean"]["lean_binary_sha256"] = json!("bad"));
    vio(&unp, "64-character SHA-256", |v| {
        v["unpinned_lean"]["sysroot_modules_sha256"] = json!("x")
    });
    vio(&unp, "64-character SHA-256", |v| {
        v["audit"]["unpinnedLean"]["leanBinarySha256"] = json!("x")
    });
    vio(&unp, "differs from audit.unpinnedLean", |v| {
        v["audit"]["unpinnedLean"]["observedVersion"] = json!("other");
    });
    vio(&unp, "presence of audit.unpinnedLean", |v| {
        v["audit"].as_object_mut().unwrap().remove("unpinnedLean");
    });
    vio(&unp, "presence of top-level `unpinned_lean`", |v| {
        v.as_object_mut().unwrap().remove("unpinned_lean");
    });
}

#[test]
fn model_system_relation_claim_kind_stage_horizon_and_qualifiers_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let base = prov_v3_baseline(&d.join("art_v3"));
    let p = d.join("v3.json");

    fs::write(&p, serde_json::to_vec(&base).unwrap()).unwrap();
    cli_ok(&p, &["--passive", "--unknown-fields", "deny"], "v3 base");
    core_clean(&base, "v3 core");

    // Verify valid stage, unbounded horizon, relation, and claim_kind variants.
    type Patch = fn(&mut Value);
    let ok_variants: &[(&str, Patch)] = &[
        ("stage0 unbounded none", |v| {
            v["assurance_stage"] = json!("stage0_alpha");
            v["horizon"] = json!({"kind": "unbounded"});
            v["model_system_relation"] =
                json!({"kind": "none", "direction": "forward", "licensed_claim_shapes": []});
        }),
        ("sound_refines forward", |v| {
            v["assurance_stage"] = json!("stage2_hardened");
            let pr = &mut v["correspondence_provenance"];
            pr["claim_kind"] = json!("sound_refines");
            pr["model_system_relation"]["qualifier"] = json!("lock_step");
            pr["model_system_relation"]["direction"] = json!("forward");
        }),
        ("pure_spec embedding", |v| {
            let pr = &mut v["correspondence_provenance"];
            pr["claim_kind"] = json!("pure_spec_agreement");
            pr["model_system_relation"]["kind"] = json!("embedding");
            pr["model_system_relation"].as_object_mut().unwrap().remove("qualifier");
        }),
        ("homomorphism hyper", |v| {
            let r = &mut v["model_system_relation"];
            r["kind"] = json!("homomorphism");
            r["qualifier"] = json!("lock_step");
            r["licensed_claim_shapes"] = json!(["forall_safety", "general_hyper"]);
        }),
    ];
    for (label, patch) in ok_variants {
        let mut ok = base.clone();
        patch(&mut ok);
        core_clean(&ok, label);
        fs::write(&p, serde_json::to_vec(&ok).unwrap()).unwrap();
        cli_ok(&p, &["--passive", "--unknown-fields", "deny"], label);
    }

    cli_deny(&p, &base, "/horizon/extra", |v| v["horizon"]["extra"] = json!(1));
    cli_deny(&p, &base, "/model_system_relation/extra", |v| {
        v["model_system_relation"]["extra"] = json!(1);
    });
    cli_deny(&p, &base, "/correspondence_provenance/qualifiers/extra", |v| {
        v["correspondence_provenance"]["qualifiers"]["extra"] = json!(1);
    });

    vio(&base, "unknown assurance_stage", |v| v["assurance_stage"] = json!("stage9"));
    vio(&base, "unbounded `horizon` must omit `k`", |v| {
        v["horizon"] = json!({"kind": "unbounded", "k": 5});
    });
    vio(&base, "unknown horizon.kind", |v| v["horizon"] = json!({"kind": "mystery"}));
    let r_vio = |n, f: &dyn Fn(&mut Value)| vio(&base, n, |v| f(&mut v["model_system_relation"]));
    let p_vio =
        |n, f: &dyn Fn(&mut Value)| vio(&base, n, |v| f(&mut v["correspondence_provenance"]));
    r_vio("unknown /model_system_relation.kind", &|r| r["kind"] = json!("weird"));
    r_vio("unknown /model_system_relation.qualifier", &|r| r["qualifier"] = json!("bad_q"));
    r_vio("kind `none` must omit `qualifier`", &|r| {
        (r["kind"], r["licensed_claim_shapes"]) = (json!("none"), json!([]));
    });
    r_vio("unknown /model_system_relation.direction", &|r| r["direction"] = json!("side"));
    r_vio("anchored_at must be trimmed", &|r| r["anchored_at"] = json!(" a "));
    r_vio("requires bidirectional lock_step", &|r| {
        r["licensed_claim_shapes"] = json!(["forall_safety", "general_hyper"]);
    });
    r_vio("trimmed and non-empty", &|r| r["unmodeled_downstream"] = json!([" x "]));
    r_vio("duplicate entry", &|r| r["unmodeled_downstream"] = json!(["x", "x"]));
    p_vio("is incompatible", &|c| c["model_system_relation"]["direction"] = json!("forward"));
    p_vio("is incompatible", &|c| {
        c["model_system_relation"]["licensed_claim_shapes"] = json!(["exists_witness"]);
    });
    p_vio("is incompatible", &|c| c["claim_kind"] = json!("sound_refines"));
    p_vio("is incompatible", &|c| c["claim_kind"] = json!("pure_spec_agreement"));
    p_vio("is incompatible", &|c| {
        c["claim_kind"] = json!("pure_spec_agreement");
        c["model_system_relation"]["kind"] = json!("embedding");
    });
    p_vio("trimmed and non-empty", &|c| c["qualifiers"]["assumed_seams"] = json!([" s "]));
    p_vio("duplicate entry", &|c| c["qualifiers"]["assumed_seams"] = json!(["s", "s"]));
    p_vio("qualifiers.scope_kind", &|c| c["qualifiers"]["scope_kind"] = json!("partial"));
    let mut bad_stage = base;
    bad_stage["assurance_stage"] = json!("stage9");
    cli_err(&p, &bad_stage, &["--passive"], 1, "unknown assurance_stage");
}

#[test]
fn ndjson_comparator_skipped_kernels_failure_receipts_and_unstable_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (mut nd, ..) = sample_receipt_bundle(&d.join("art_nd"));
    let h = "a".repeat(64);
    let a = nd["audit"].as_object_mut().unwrap();
    a.remove("checkedAlternateProofs");
    a.insert("auditMode".into(), json!("ndjson_comparator"));
    a.insert("expectedConeDeclarations".into(), json!(3));
    a.insert("pinnedPrimitivesCount".into(), json!(39));
    a.insert("sysrootPinnedDeclarations".into(), json!(10));
    a.insert("paranoidQuorum".into(), json!(false));
    a.insert("kernelsPassed".into(), json!(["nanoda_bin", "con-ron"]));
    for k in [
        "expectedConeSha256",
        "proofNdjsonSha256",
        "initPrimitivesSha256",
        "sysrootPinsSha256",
        "leanexportSha256",
        "nanodaBinSha256",
        "conRonSha256",
    ] {
        a.insert(k.into(), json!(h));
    }
    let ms = "initPrimitives,targetConsts,sysrootPins,exportExpected,exportProof,rustCompare,\
              nanoda,conRon,paranoidQuorum,total";
    a.insert(
        "timingMs".into(),
        Value::Object(ms.split(',').map(|k| (k.into(), json!(1))).collect()),
    );

    let p = d.join("nd.json");
    fs::write(&p, serde_json::to_vec(&nd).unwrap()).unwrap();
    cli_ok(&p, &["--passive", "--unknown-fields", "deny"], "ndjson base");
    core_clean(&nd, "ndjson core");

    let mut skip_num = nd.clone();
    skip_num["audit"]["kernelsSkipped"] = json!([42]);
    parse_err(&skip_num, "must be a string or an object");
    cli_err(&p, &skip_num, &["--passive"], 2, "must be a string or an object");
    cli_deny(&p, &nd, "/audit/kernelsSkipped/0/extra", |v| {
        v["audit"]["kernelsSkipped"] = json!([{"kernel": "con-leche", "reason": "ok", "extra": 1}]);
    });
    cli_deny(&p, &nd, "/audit/timingMs/extra", |v| v["audit"]["timingMs"]["extra"] = json!(1));

    vio(&nd, "must be a non-empty string", |v| v["audit"]["kernelsSkipped"] = json!([""]));
    vio(&nd, "64-character SHA-256", |v| v["audit"]["conLecheSha256"] = json!("bad"));
    vio(&nd, "64-character SHA-256", |v| v["audit"]["lean4leanSha256"] = json!("bad"));
    vio(&nd, "lacks `audit.paranoidQuorum`", |v| {
        v["audit"].as_object_mut().unwrap().remove("paranoidQuorum");
    });
    vio(&nd, "without `paranoidQuorum`", |v| v["audit"]["conLecheSha256"] = json!(h));
    vio(&nd, "lacks a passing `con-ron`", |v| v["audit"]["kernelsPassed"] = json!(["nanoda_bin"]));
    vio(&nd, "requires a passing `con-leche`", |v| {
        v["audit"]["paranoidQuorum"] = json!(true);
        v["audit"]["kernelsPassed"] = json!(["nanoda_bin", "con-ron", "lean4lean"]);
        v["audit"]["conLecheSha256"] = json!(h);
        v["audit"]["lean4leanSha256"] = json!(h);
    });

    // Exercise failure receipt and `unstable_features` envelope edges.
    let fail_ok = json!({
        "schema_version": 3, "status": "proof_failed", "taint_reasons": [],
        "elaboration_sandbox": "linux_bwrap", "assurance_stage": "stage1_audited",
        "horizon": {"kind": "unbounded"}, "phase": "audit",
        "reason": "recursion_depth_exceeded", "detail": "depth limit"
    });
    fs::write(&p, serde_json::to_vec(&fail_ok).unwrap()).unwrap();
    cli_ok(&p, &["--passive", "--unknown-fields", "deny"], "fail base");
    core_clean(&fail_ok, "fail core");

    vio(&fail_ok, "unknown elaboration_sandbox", |v| v["elaboration_sandbox"] = json!("qemu"));
    vio(&fail_ok, "unknown failure receipt `reason`", |v| v["reason"] = json!("oom"));
    vio(&fail_ok, "failure receipt `phase` must be non-empty", |v| v["phase"] = json!(""));
    vio(&fail_ok, "failure receipt `detail` must be non-empty", |v| v["detail"] = json!(""));
    vio(&fail_ok, "unknown assurance_stage", |v| v["assurance_stage"] = json!("bad"));
    vio(&fail_ok, "must omit `k`", |v| v["horizon"] = json!({"kind": "unbounded", "k": 1}));
    vio(&fail_ok, "strictly sorted and duplicate-free", |v| {
        v["taint_reasons"] = json!(["unpinned_lean", "unpinned_lean"]);
    });

    let (mut uf, ..) = sample_receipt_bundle(&d.join("art_uf"));
    uf["status"] = json!("tainted_crate_verified");
    uf["taint_reasons"] = json!(["unmodeled_unstable_features"]);
    uf["unstable_features"] =
        json!({"allowed": ["doc_cfg", "f16"], "observed": ["f16"], "incomplete_observed": []});
    uf["configuration"]["allowed_unstable_features"] = json!(["doc_cfg", "f16"]);
    uf["configuration"]["observed_unstable_features"] = json!(["f16"]);
    uf["assumptions"]
        .as_array_mut()
        .unwrap()
        .push(json!(cargo_anneal::core::inspect::schema::UNSTABLE_FEATURES_ASSUMPTION));
    fs::write(&p, serde_json::to_vec(&uf).unwrap()).unwrap();
    cli_ok(&p, &["--allowed-unstable-features", "doc_cfg,f16", "--unknown-fields", "deny"], "uf");
    core_clean(&uf, "uf core");

    cli_deny(&p, &uf, "/unstable_features/extra", |v| v["unstable_features"]["extra"] = json!(1));
    vio(&uf, "must be omitted rather than empty", |v| {
        v["configuration"]["incomplete_observed_unstable_features"] = json!([]);
    });
    vio(&uf, "strictly sorted and duplicate-free", |v| {
        v["unstable_features"]["observed"] = json!(["f16", "f16"]);
    });
    vio(&uf, "invalid feature name", |v| {
        v["unstable_features"]["incomplete_observed"] = json!(["bad-name"]);
    });
}
