// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Edge tests for `core/inspect/schema.rs` and `core/inspect/diff.rs` covering
// sharded bounds/cyclic parity, census/selected/spec-warnings/shim schema
// invariants, and three-tier diff classifications via `cargo anneal inspect`.

use std::{fs, path::Path};

use serde_json::{Value, json};

use super::{chk_sh, make_sharded, run_inspect, sample_receipt_bundle};

fn write_json(dir: &Path, name: &str, v: &Value) -> std::path::PathBuf {
    let p = dir.join(name);
    fs::write(&p, serde_json::to_vec(v).unwrap()).unwrap();
    p
}

fn diff_json(dir: &Path, base: &Value, head: &Value, extra: &[&str], rc: i32) -> Value {
    let bp = write_json(dir, "base.json", base);
    let hp = write_json(dir, "head.json", head);
    let mut args = vec!["--diff", bp.to_str().unwrap(), hp.to_str().unwrap(), "--format", "json"];
    args.extend_from_slice(extra);
    let out = run_inspect(&args, None);
    assert_eq!(out.status.code(), Some(rc), "{out:?}");
    serde_json::from_slice(&out.stdout).unwrap()
}

fn has_change(diff: &Value, field: &str, tier: &str) -> bool {
    diff["changes"].as_array().unwrap().iter().any(|c| c["field"] == field && c["tier"] == tier)
}

fn add_unpinned(v: &mut Value, ver: &str, mod_count: u64, lock_sha: &str) {
    v["taint_reasons"] = json!(["unpinned_lean"]);
    v["status"] = json!(format!("tainted_{}", v["status"].as_str().unwrap()));
    v["toolchain_identity"]["sha256_locked"] = json!([]);
    v["correspondence_provenance"] = json!({"applicable": false, "reason": "unpinned"});
    v["unpinned_lean"] = json!({
        "expected_toolchain": "leanprover/lean4:v4.35.0",
        "observed_version": ver,
        "lean_binary_sha256": lock_sha,
        "foundation_modules": ["Init.Core"],
        "sysroot_modules_sha256": lock_sha,
        "admitted_sysroot_module_count": mod_count,
    });
    v["audit"]["unpinnedLean"] = json!({
        "expectedToolchain": "leanprover/lean4:v4.35.0",
        "observedVersion": ver,
        "leanBinarySha256": lock_sha,
        "foundationModules": ["Init.Core"],
        "sysrootModulesSha256": lock_sha,
        "admittedSysrootModuleCount": mod_count,
    });
}

#[test]
fn sharded_manifest_bounds_cyclic_and_audit_sources_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let (d, (_, sh)) = (tmp.path(), make_sharded(tmp.path()));

    let mut cyc_ok = sh.clone();
    cyc_ok["shards"]["total_shards"] = json!(1);
    cyc_ok["shards"]["cyclic_sccs"] = json!(2);
    cyc_ok["shards"]["shards"].as_array_mut().unwrap().truncate(1);
    cyc_ok["shards"]["shards"][0]["num_bodies"] = json!(2);
    cyc_ok["shards"]["shards"][0]["has_cycle"] = json!(true);
    cyc_ok["shards"]["shards"][0]["scc_ids"] = json!([0, 1]);
    cyc_ok["shards"]["shards"][0]["global_def_id_range"] = json!([0, 1]);
    cyc_ok["shards"]["shards"][0]["identities"] = json!(["rust-path-v1::a", "rust-path-v1::b"]);
    chk_sh(d, "cyc_ok.json", &cyc_ok, &["--passive"], 0, "crate_verified");

    // `oversized_scc: true` is valid with exactly 1 SCC, even for 1 body.
    let mut ov_ok = sh.clone();
    ov_ok["shards"]["shards"][0]["oversized_scc"] = json!(true);
    chk_sh(d, "ov_ok.json", &ov_ok, &["--passive"], 0, "crate_verified");

    let run = |base: &Value, f: &dyn Fn(&mut Value), rc, pat| {
        let mut v = base.clone();
        f(&mut v);
        chk_sh(d, "sh_err.json", &v, &["--passive"], rc, pat);
    };
    run(&sh, &|v| v["shards"]["scope"] = json!("unit"), 1, "disagrees with scope.kind");
    run(&sh, &|v| v["shards"]["scope"] = json!("bogus"), 1, "unknown shards.scope");
    run(&sh, &|v| v["shards"]["total_bodies"] = json!(0), 1, "total_bodies must be >= 1");
    run(&sh, &|v| v["shards"]["total_bodies"] = json!(3), 1, "shards cover 2 bodies");
    run(
        &sh,
        &|v| {
            v["shards"]["total_shards"] = json!(0);
            v["shards"]["shards"] = json!([]);
        },
        1,
        "disagrees with shards array length",
    );
    run(
        &sh,
        &|v| v["shards"]["shards"][0]["identities"] = json!([""]),
        1,
        "identities contains an empty entry",
    );
    run(
        &sh,
        &|v| v["shards"]["shards"][0]["global_def_id_range"] = json!([1, 1]),
        1,
        "expected range starting at 0",
    );
    run(&cyc_ok, &|v| v["shards"]["cyclic_sccs"] = json!(0), 1, "cyclic shard capacities [1..=2]");

    // `audit.sources` identifier, duplicate, role, and artifact digest checks.
    run(&sh, &|v| v["audit"]["sources"][0]["module"] = json!("Bad-Mod"), 1, "not a valid module");
    run(&sh, &|v| v["audit"]["sources"][0]["module"] = json!("Spec"), 1, "duplicate module");
    run(
        &sh,
        &|v| v["audit"]["sources"][0]["role"] = json!("bogus"),
        1,
        "unknown audit.sources[0].role",
    );
    run(
        &sh,
        &|v| v["audit"]["sources"][0]["artifacts"][0]["sha256"] = json!("bad"),
        1,
        "64-character SHA-256",
    );
    run(
        &sh,
        &|v| v["audit"]["sources"].as_array_mut().unwrap().retain(|s| s["role"] != "specification"),
        1,
        "contains no `specification` module",
    );
}

#[test]
fn census_selected_spec_warnings_and_cross_check_schema_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (clean, ..) = sample_receipt_bundle(&d.join("art"));

    let run = |f: &dyn Fn(&mut Value), extra: &[&str], rc, pat| {
        let mut v = clean.clone();
        f(&mut v);
        chk_sh(d, "sc_err.json", &v, extra, rc, pat);
    };

    run(&|v| v["selected"][0] = json!("bad"), &["--passive"], 2, "selected[0] must be");
    run(&|v| v["census"][0] = json!(42), &["--passive"], 2, "census[0] must be a JSON object");
    run(
        &|v| v["census"][0]["extra_key"] = json!(true),
        &["--unknown-fields", "deny", "--passive"],
        2,
        "extra_key",
    );

    run(&|v| v["spec_warnings"] = json!([1]), &["--passive"], 2, "spec_warnings[0] must be");
    run(
        &|v| {
            let w = json!({"code": "", "declaration": "Spec.z", "message": "m"});
            v["spec_warnings"] = json!([w.clone()]);
            v["audit"]["specWarnings"] = json!([w]);
        },
        &["--passive"],
        1,
        "contains empty required field",
    );
    run(
        &|v| {
            let w = json!({"code": "trivial", "declaration": "Spec.z", "message": "m", "body": ""});
            v["spec_warnings"] = json!([w.clone()]);
            v["audit"]["specWarnings"] = json!([w]);
        },
        &["--passive"],
        1,
        ".body must not be empty",
    );
    run(
        &|v| v["spec_warnings"] = json!([{"code": "c", "declaration": "d", "message": "m"}]),
        &["--passive"],
        1,
        "differs from `audit.specWarnings`",
    );

    run(
        &|v| {
            v["elaboration_sandbox"] = json!("none");
            v["taint_reasons"] = json!(["unsandboxed_elaboration"]);
            v["status"] = json!("tainted_crate_verified");
        },
        &["--passive"],
        1,
        "hostile Lean elaborator effects",
    );
    run(
        &|v| v["toolchain_identity"]["sha256_locked"] = json!([]),
        &["--passive"],
        1,
        "requires non-empty toolchain_identity.sha256_locked",
    );
    run(
        &|v| {
            add_unpinned(v, "4.35.0", 2, &"a".repeat(64));
            v["toolchain_identity"]["sha256_locked"] = json!(["Trusted.MirAst"]);
        },
        &["--passive"],
        1,
        "requires empty toolchain_identity.sha256_locked",
    );
    run(
        &|v| {
            add_unpinned(v, "4.35.0", 2, &"a".repeat(64));
            v["audit"]["unpinnedLean"]["observedVersion"] = json!("4.35.1");
        },
        &["--passive"],
        1,
        "top-level unpinned_lean differs from audit.unpinnedLean",
    );

    let z = "0".repeat(64);
    let mk_shim = |id, k| json!([{"id": id, "kind": k, "sha256": z, "status": "proved"}]);
    run(
        &|v| v["tcb_shims"] = mk_shim("cap", "capture_driver"),
        &["--passive"],
        1,
        "capture_binary",
    );
    run(
        &|v| v["tcb_shims"] = mk_shim("ul", "unpinned_lean"),
        &["--passive"],
        1,
        "present without top-level `unpinned_lean`",
    );
    run(
        &|v| {
            v["configuration"]["stdlib_crate"] = json!("core");
            v["configuration"]["stabilized_features_present"] = json!(["const_eval"]);
        },
        &["--passive"],
        1,
        "stdlib_crate excludes unstable_features",
    );
    run(&|v| v["audit"]["replay"] = json!(false), &["--passive"], 1, "replay=true");
    run(&|v| v["audit"]["replayedDeclarations"] = json!(0), &["--passive"], 1, "must be >= 1");
    run(&|v| v["audit"]["subjectClosure"] = json!([]), &["--passive"], 1, "must all be non-empty");
}

#[test]
fn three_tier_diff_status_scope_features_and_counts_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (clean, ..) = sample_receipt_bundle(&d.join("art"));

    let fail = json!({
        "schema_version": 3, "status": "tool_failed", "phase": "audit", "detail": "fail",
        "artifacts": null, "taint_reasons": [], "elaboration_sandbox": "linux_bwrap"
    });
    let rec = diff_json(d, &fail, &clean, &["--no-regressions"], 0);
    assert!(has_change(&rec, "status", "tier_b") && !rec["has_regressions"].as_bool().unwrap());
    let reg = diff_json(d, &clean, &fail, &["--no-regressions"], 1);
    assert!(has_change(&reg, "status", "tier_a") && reg["has_regressions"].as_bool().unwrap());

    let mut unit_base = clean.clone();
    unit_base["status"] = json!("selected_unit_verified");
    unit_base["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheorem");
    unit_base["scope"] = json!({
        "kind": "selected_unit",
        "roots": ["demo::zero"],
        "instantiations": [{"path": "demo::poly", "args": ["u8"]}]
    });
    let mut unit_exp = unit_base.clone();
    unit_exp["scope"]["roots"] = json!(["demo::zero", "demo::one"]);
    unit_exp["scope"]["instantiations"] = json!([
        {"path": "demo::poly", "args": ["u8"]},
        {"path": "demo::poly", "args": []}
    ]);
    let u_up = diff_json(d, &unit_base, &unit_exp, &[], 0);
    assert!(has_change(&u_up, "scope.roots", "tier_b"));
    assert!(has_change(&u_up, "scope.instantiations", "tier_b"));
    let u_dn = diff_json(d, &unit_exp, &unit_base, &["--no-regressions"], 1);
    assert!(has_change(&u_dn, "scope.roots", "tier_a"));
    assert!(has_change(&u_dn, "scope.instantiations", "tier_a"));

    let mut head = clean.clone();
    head["experimental"] = json!(true);
    head["candidate_features"] = json!(["refinement"]);
    head["elaboration_sandbox"] = json!("none");
    head["taint_reasons"] = json!(["unsandboxed_elaboration"]);
    head["status"] = json!("tainted_crate_verified");
    head["deferred"] = json!(["hostile Lean elaborator effects"]);
    head["assumptions"].as_array_mut().unwrap().push(json!("custom trust assumption"));
    head["selected"].as_array_mut().unwrap().push(json!({"def_id":2,"path":"d::o","body_index":1}));
    let cen = json!({
        "def_id": 2, "path": "d::o", "kind": "fn",
        "has_body": true, "selected": true, "required": true
    });
    head["census"].as_array_mut().unwrap().push(cen);
    head["sources"][0]["sha256"] = json!("9".repeat(64));
    head["configuration"]["stabilized_features_present"] = json!(["const_eval"]);
    head["audit"]["replayedDeclarations"] = json!(9);
    head["timing_ms"]["total"] = json!(99);
    head["artifacts"] = json!("/tmp/new-art");
    head["audit"]["specification"] = json!("Spec.other");
    head["audit"]["specificationClosure"] = json!([{"name": "Spec.other", "module": "Spec"}]);

    let dh = diff_json(d, &clean, &head, &[], 0);
    for (field, tier) in [
        ("taint_reasons", "tier_a"),
        ("experimental", "tier_a"),
        ("candidate_features", "tier_a"),
        ("elaboration_sandbox", "tier_a"),
        ("assumptions", "tier_a"),
        ("deferred", "tier_a"),
        ("sources", "tier_b"),
        ("configuration.stabilized_features_present", "tier_b"),
        ("audit.specification", "tier_b"),
        ("audit.specificationClosure", "tier_b"),
        ("selected.count", "tier_c"),
        ("census.count", "tier_c"),
        ("audit.replayedDeclarations", "tier_c"),
        ("timing_ms.total", "tier_c"),
        ("artifacts", "tier_c"),
    ] {
        assert!(has_change(&dh, field, tier), "missing {field}/{tier}: {dh}");
    }

    let mut clean_alt = clean.clone();
    clean_alt["audit"]["specification"] = json!("Spec.other");
    let spec_gate = diff_json(d, &clean, &clean_alt, &["--require-unchanged-specs"], 1);
    assert!(has_change(&spec_gate, "audit.specification", "tier_a"));
    assert_ne!(spec_gate["base_receipt_sha256"], spec_gate["head_receipt_sha256"]);
}

#[test]
fn three_tier_diff_unpinned_warnings_kernels_and_shards_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let (d, (_, sh)) = (tmp.path(), make_sharded(tmp.path()));

    let mut u1 = sh.clone();
    add_unpinned(&mut u1, "4.35.0", 2, &"a".repeat(64));
    let mut u2 = sh.clone();
    add_unpinned(&mut u2, "4.35.1", 3, &"b".repeat(64));
    u2["unpinned_lean"]["foundation_modules"] = json!(["Init.Core", "Init.Prelude"]);
    u2["audit"]["unpinnedLean"]["foundationModules"] = json!(["Init.Core", "Init.Prelude"]);

    let du = diff_json(d, &u1, &u2, &[], 0);
    for (field, tier) in [
        ("unpinned_lean.observed_version", "tier_b"),
        ("unpinned_lean.lean_binary_sha256", "tier_b"),
        ("unpinned_lean.sysroot_modules_sha256", "tier_b"),
        ("unpinned_lean.foundation_modules", "tier_b"),
        ("unpinned_lean.admitted_sysroot_module_count", "tier_c"),
    ] {
        assert!(has_change(&du, field, tier), "missing {field}/{tier}: {du}");
    }
    assert!(has_change(&diff_json(d, &sh, &u1, &[], 0), "unpinned_lean", "tier_b"));

    // Warning count increase (1 -> 2 identical entries) is TierA regression.
    let w = json!({"code": "trivial", "declaration": "Spec.zero", "message": "trivial"});
    let mut w1 = sh.clone();
    w1["spec_warnings"] = json!([w.clone()]);
    w1["audit"]["specWarnings"] = json!([w.clone()]);
    let mut w2 = w1.clone();
    w2["spec_warnings"] = json!([w.clone(), w.clone()]);
    w2["audit"]["specWarnings"] = json!([w.clone(), w]);
    let dw = diff_json(d, &w1, &w2, &["--no-regressions"], 1);
    assert!(has_change(&dw, "spec_warnings", "tier_a"));
    assert!(has_change(&diff_json(d, &w2, &w1, &[], 0), "spec_warnings", "tier_b"));

    // Multi-kernel quorum drop triggers TierA, while sharded id_tree is TierC.
    let mut k_two = sh.clone();
    k_two["audit"]["kernelsPassed"] = json!(["lean4", "nanoda_bin"]);
    k_two["audit"]["kernelsSkipped"] = json!([]);
    let dk = diff_json(d, &k_two, &sh, &["--no-regressions"], 1);
    assert!(has_change(&dk, "audit.kernelsPassed", "tier_a"));
    assert!(has_change(&diff_json(d, &sh, &k_two, &[], 0), "audit.kernelsPassed", "tier_b"));

    let mut sh_alt = sh.clone();
    sh_alt["capture_shards_sha256"] = json!("7".repeat(64));
    sh_alt["shards"]["id_tree_sha256"] = json!("8".repeat(64));
    sh_alt["audit"]["sources"][5]["sourceSha256"] = json!("8".repeat(64));
    let ds = diff_json(d, &sh, &sh_alt, &[], 0);
    assert!(has_change(&ds, "capture_shards_sha256", "tier_b"));
    assert!(has_change(&ds, "shards", "tier_c"));
}
