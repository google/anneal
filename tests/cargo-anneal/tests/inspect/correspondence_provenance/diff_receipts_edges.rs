// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use cargo_anneal::core::inspect::{
    DiffChange, DiffTier, ReceiptDiff, diff_receipts, parse_and_validate_receipt,
};

use super::*;

fn diff_of(base: &Value, head: &Value, require_unchanged_specs: bool) -> ReceiptDiff {
    let parse = |v: &Value| parse_and_validate_receipt(&serde_json::to_vec(v).unwrap()).unwrap();
    diff_receipts(&parse(base), &parse(head), require_unchanged_specs)
}

fn find_change<'a>(diff: &'a ReceiptDiff, field: &str) -> &'a DiffChange {
    diff.changes
        .iter()
        .find(|c| c.field == field)
        .unwrap_or_else(|| panic!("missing change {field:?} in {:?}", diff.changes))
}

fn chk(base: &Value, head: &Value, req_specs: bool, field: &str, tier: DiffTier, reg: bool) {
    let diff = diff_of(base, head, req_specs);
    assert_eq!(diff.has_regressions, reg, "{field}: {:?}", diff.changes);
    let ch = find_change(&diff, field);
    assert_eq!(ch.tier, tier, "{field}: {ch:?}");
}

fn rel_json(kind: &str, qual: Option<&str>, dir: &str, anchor: Option<&str>) -> Value {
    let mut rel = json!({
        "kind": kind,
        "direction": dir,
        "licensed_claim_shapes": ["forall_safety", "bounded_exec"],
        "unmodeled_downstream": ["rustc_mir_opt"],
    });
    if let Some(q) = qual {
        rel["qualifier"] = json!(q);
    }
    if let Some(a) = anchor {
        rel["anchored_at"] = json!(a);
    }
    rel
}

fn make_shim(id: &str, status: &str, guards: &[&str], commit: &str) -> Value {
    json!({
        "id": id,
        "kind": "assumed_seam",
        "status": status,
        "guards": guards,
        "commit": commit,
        "sha256": "a".repeat(64),
    })
}

#[test]
fn diff_stage_horizon_failure_and_tcb_shim_monotonic_classifications() {
    let tmp = tempfile::tempdir().unwrap();
    let (base, _, _, _, _) = sample_receipt_bundle(&tmp.path().join("art"));

    let with_sh = |stage: Option<&str>, horizon: Option<Value>| {
        let mut v = base.clone();
        if let Some(s) = stage {
            v["assurance_stage"] = json!(s);
        }
        if let Some(h) = horizon {
            v["horizon"] = h;
        }
        v
    };
    let s0 = with_sh(Some("stage0_alpha"), None);
    let s1 = with_sh(Some("stage1_audited"), None);
    let s2 = with_sh(Some("stage2_hardened"), None);
    let s_unk = with_sh(Some("experimental_custom"), None);

    for (b, h, tier, reg) in [
        (&s2, &s1, DiffTier::TierA, true),
        (&s1, &s0, DiffTier::TierA, true),
        (&s1, &s_unk, DiffTier::TierA, true),
        (&s1, &base, DiffTier::TierA, true),
        (&s0, &s1, DiffTier::TierB, false),
        (&s1, &s2, DiffTier::TierB, false),
        (&base, &s2, DiffTier::TierB, false),
    ] {
        chk(b, h, false, "assurance_stage", tier, reg);
    }

    let h_unb = with_sh(None, Some(json!({ "kind": "unbounded" })));
    let h_b8 = with_sh(None, Some(json!({ "kind": "bounded", "k": 8 })));
    let h_b4 = with_sh(None, Some(json!({ "kind": "bounded", "k": 4 })));
    for (b, h, tier, reg) in [
        (&base, &h_unb, DiffTier::TierB, false),
        (&base, &h_b8, DiffTier::TierA, true),
        (&h_unb, &h_b8, DiffTier::TierA, true),
        (&h_b8, &h_unb, DiffTier::TierB, false),
        (&h_b8, &h_b4, DiffTier::TierA, true),
        (&h_b4, &h_b8, DiffTier::TierB, false),
        (&h_b8, &base, DiffTier::TierA, true),
    ] {
        chk(b, h, false, "horizon", tier, reg);
    }

    // Failure receipts also compare `assurance_stage` and `horizon`.
    let fail = |stage: &str, horizon: Value| {
        json!({
            "schema_version": 3,
            "status": "proof_failed",
            "taint_reasons": [],
            "elaboration_sandbox": "linux_bwrap",
            "experimental": false,
            "phase": "audit",
            "detail": "proof check failed",
            "assurance_stage": stage,
            "horizon": horizon,
        })
    };
    let fb = fail("stage2_hardened", json!({ "kind": "unbounded" }));
    let fh = fail("stage0_alpha", json!({ "kind": "bounded", "k": 4 }));
    let fdiff = diff_of(&fb, &fh, false);
    assert!(fdiff.has_regressions);
    assert_eq!(find_change(&fdiff, "assurance_stage").tier, DiffTier::TierA);
    assert_eq!(find_change(&fdiff, "horizon").tier, DiffTier::TierA);
    chk(&base, &fb, false, "status", DiffTier::TierA, true);
    chk(&fb, &base, false, "status", DiffTier::TierB, false);

    // TCB shims ignore array order and track status/guard/commit changes.
    let mut sh_a = base.clone();
    sh_a["tcb_shims"] =
        json!([make_shim("s1", "tested", &["g1"], "c1"), make_shim("s2", "proved", &[], "c1")]);
    let mut sh_reordered = base.clone();
    sh_reordered["tcb_shims"] =
        json!([make_shim("s2", "proved", &[], "c1"), make_shim("s1", "tested", &["g1"], "c1")]);
    assert!(diff_of(&sh_a, &sh_reordered, false).changes.is_empty());

    let mut sh_weak = sh_a.clone();
    sh_weak["tcb_shims"][0]["status"] = json!("assumed");
    chk(&sh_a, &sh_weak, false, "tcb_shims", DiffTier::TierA, true);
    chk(&sh_weak, &sh_a, false, "tcb_shims", DiffTier::TierB, false);

    let mut sh_guard = sh_a.clone();
    sh_guard["tcb_shims"][0]["guards"] = json!(["g1", "g2"]);
    chk(&sh_a, &sh_guard, false, "tcb_shims", DiffTier::TierA, true);

    let mut sh_commit = sh_a.clone();
    sh_commit["tcb_shims"][0]["commit"] = json!("c2");
    chk(&sh_a, &sh_commit, false, "tcb_shims", DiffTier::TierA, true);

    let mut sh_one = base.clone();
    sh_one["tcb_shims"] = json!([make_shim("s1", "tested", &["g1"], "c1")]);
    chk(&sh_a, &sh_one, false, "tcb_shims", DiffTier::TierB, false);
    chk(&sh_one, &sh_a, false, "tcb_shims", DiffTier::TierA, true);
    chk(&base, &sh_one, false, "tcb_shims", DiffTier::TierA, true);
    chk(&sh_one, &base, false, "tcb_shims", DiffTier::TierA, true);
}

#[test]
fn diff_model_system_relation_and_claim_kind_rankings() {
    let tmp = tempfile::tempdir().unwrap();
    let (base, _, _, _, _) = sample_receipt_bundle(&tmp.path().join("art"));

    let mk_rel = |k: &str, q: Option<&str>, d: &str, a: Option<&str>| {
        let mut v = base.clone();
        v["model_system_relation"] = rel_json(k, q, d, a);
        v
    };
    let r_sim_ls = mk_rel("simulation", Some("lock_step"), "bidirectional", Some("lean_spec"));
    let r_hom_ls = mk_rel("homomorphism", Some("lock_step"), "bidirectional", Some("lean_spec"));
    let r_sim_wf = mk_rel("simulation", Some("wf_stutter"), "bidirectional", Some("lean_spec"));
    let r_hom_wf = mk_rel("homomorphism", Some("wf_stutter"), "bidirectional", Some("lean_spec"));
    let r_abs_st = mk_rel("abstraction", Some("stutter"), "bidirectional", Some("lean_spec"));
    let r_emb_no = mk_rel("embedding", None, "bidirectional", Some("lean_spec"));
    let r_none = mk_rel("none", None, "bidirectional", None);
    let r_fwd = mk_rel("simulation", Some("lock_step"), "forward", Some("lean_spec"));
    let r_bwd = mk_rel("simulation", Some("lock_step"), "backward", Some("lean_spec"));
    let r_no_anchor = mk_rel("simulation", Some("lock_step"), "bidirectional", None);

    for (b, h, tier, reg) in [
        (&r_sim_ls, &r_hom_ls, DiffTier::TierA, true),
        (&r_sim_ls, &r_sim_wf, DiffTier::TierA, true),
        (&r_sim_ls, &r_hom_wf, DiffTier::TierA, true),
        (&r_hom_wf, &r_abs_st, DiffTier::TierA, true),
        (&r_abs_st, &r_emb_no, DiffTier::TierA, true),
        (&r_emb_no, &r_none, DiffTier::TierA, true),
        (&r_emb_no, &r_sim_ls, DiffTier::TierB, false),
        (&r_sim_ls, &r_fwd, DiffTier::TierA, true),
        (&r_fwd, &r_bwd, DiffTier::TierA, true),
        (&r_fwd, &r_sim_ls, DiffTier::TierB, false),
        (&r_sim_ls, &r_no_anchor, DiffTier::TierA, true),
        (&r_no_anchor, &r_sim_ls, DiffTier::TierB, false),
        (&base, &r_none, DiffTier::TierA, true),
        (&base, &r_sim_ls, DiffTier::TierB, false),
        (&r_sim_ls, &base, DiffTier::TierA, true),
    ] {
        chk(b, h, false, "model_system_relation", tier, reg);
    }

    let mut r_narrow_claims = r_sim_ls.clone();
    r_narrow_claims["model_system_relation"]["licensed_claim_shapes"] = json!(["forall_safety"]);
    chk(&r_sim_ls, &r_narrow_claims, false, "model_system_relation", DiffTier::TierA, true);
    chk(&r_narrow_claims, &r_sim_ls, false, "model_system_relation", DiffTier::TierB, false);

    let mut r_grow_unmodeled = r_sim_ls.clone();
    r_grow_unmodeled["model_system_relation"]["unmodeled_downstream"] =
        json!(["rustc_mir_opt", "codegen"]);
    chk(&r_sim_ls, &r_grow_unmodeled, false, "model_system_relation", DiffTier::TierA, true);
    chk(&r_grow_unmodeled, &r_sim_ls, false, "model_system_relation", DiffTier::TierB, false);

    // `correspondence_provenance` v3 `claim_kind` ranking monotonicity.
    let v3_claim = |kind: &str| {
        let mut v = base.clone();
        let rel = rel_json("simulation", Some("wf_stutter"), "bidirectional", Some("lean_spec"));
        let obj = v["correspondence_provenance"].as_object_mut().unwrap();
        obj.insert("schema_version".to_owned(), json!(3));
        obj.insert("claim_kind".to_owned(), json!(kind));
        obj.insert("permitted_axioms".to_owned(), json!(["Classical.choice", "Quot.sound"]));
        obj.insert("model_system_relation".to_owned(), rel);
        obj.insert("patched_files".to_owned(), json!([]));
        obj.insert("tcb_shims".to_owned(), json!([]));
        obj.insert("taint_reasons".to_owned(), json!([]));
        obj.insert(
            "qualifiers".to_owned(),
            json!({ "choice_total": true, "assumed_seams": [], "scope_kind": "full_gate" }),
        );
        v
    };
    let ck_exact = v3_claim("exact_refines");
    let ck_sound = v3_claim("sound_refines");
    let ck_pure = v3_claim("pure_spec_agreement");
    for (b, h, tier, reg) in [
        (&ck_exact, &ck_sound, DiffTier::TierA, true),
        (&ck_sound, &ck_pure, DiffTier::TierA, true),
        (&ck_pure, &ck_exact, DiffTier::TierB, false),
        (&base, &ck_pure, DiffTier::TierA, true),
        (&base, &ck_exact, DiffTier::TierB, false),
        (&ck_exact, &base, DiffTier::TierA, true),
    ] {
        chk(b, h, false, "correspondence_provenance.claim_kind", tier, reg);
    }
}

#[test]
fn diff_core_verification_spec_warnings_shards_and_features() {
    let tmp = tempfile::tempdir().unwrap();
    let (base, _, _, _, _) = sample_receipt_bundle(&tmp.path().join("art"));

    // `--require-unchanged-specs` promotes specification diffs to `TierA`.
    let mut spec_changed = base.clone();
    spec_changed["specification_manifest_sha256"] = json!("9".repeat(64));
    spec_changed["audit"]["specification"] = json!("Spec.other");
    spec_changed["audit"]["specificationClosure"] =
        json!([{ "name": "Spec.other", "module": "Spec" }]);
    for req_specs in [false, true] {
        let expected_tier = if req_specs { DiffTier::TierA } else { DiffTier::TierB };
        let diff = diff_of(&base, &spec_changed, req_specs);
        assert_eq!(diff.has_regressions, req_specs);
        for f in
            ["specification_manifest_sha256", "audit.specification", "audit.specificationClosure"]
        {
            assert_eq!(find_change(&diff, f).tier, expected_tier, "{f}");
        }
    }

    let mut sc_sha = base.clone();
    sc_sha["spec_closure_sha256"] = json!("8".repeat(64));
    chk(&base, &sc_sha, false, "spec_closure_sha256", DiffTier::TierA, true);

    // Sandbox downgrade to `"none"` is `TierA`, backend swap is `TierB`.
    let mut sb_none = base.clone();
    sb_none["elaboration_sandbox"] = json!("none");
    sb_none["taint_reasons"] = json!(["unsandboxed_elaboration"]);
    let mut sb_landlock = base.clone();
    sb_landlock["elaboration_sandbox"] = json!("linux_landlock_seccomp");
    chk(&base, &sb_none, false, "elaboration_sandbox", DiffTier::TierA, true);
    chk(&base, &sb_landlock, false, "elaboration_sandbox", DiffTier::TierB, false);

    // `spec_warnings` multiset multiplicities and shard layout diffs.
    let warn =
        json!({ "code": "vacuous_precondition", "declaration": "Spec.zero", "message": "trivial" });
    let mut w1 = base.clone();
    w1["spec_warnings"] = json!([warn.clone()]);
    let mut w2 = base.clone();
    w2["spec_warnings"] = json!([warn.clone(), warn]);
    chk(&base, &w1, false, "spec_warnings", DiffTier::TierA, true);
    chk(&w1, &w2, false, "spec_warnings", DiffTier::TierA, true);
    chk(&w2, &w1, false, "spec_warnings", DiffTier::TierB, false);

    let mut sharded = base.clone();
    sharded["capture_shards_sha256"] = json!("7".repeat(64));
    sharded["shards"] = json!({
        "schema_version": 1,
        "scope": "crate",
        "is_lean_module": true,
        "total_bodies": 2,
        "total_sccs": 2,
        "cyclic_sccs": 0,
        "total_shards": 2,
        "id_tree_sha256": "6".repeat(64),
        "shards": [],
    });
    let sdiff = diff_of(&base, &sharded, false);
    assert!(!sdiff.has_regressions);
    assert_eq!(find_change(&sdiff, "capture_shards_sha256").tier, DiffTier::TierB);
    assert_eq!(find_change(&sdiff, "shards").tier, DiffTier::TierC);

    // Duplicate `sorryDeclarations` entries, assumptions, and deferred diffs.
    let mut sd1 = base.clone();
    sd1["audit"]["sorryDeclarations"] = json!(["Proof.p1"]);
    sd1["taint_reasons"] = json!(["sorry_in_proof"]);
    let mut sd2 = sd1.clone();
    sd2["audit"]["sorryDeclarations"] = json!(["Proof.p1", "Proof.p1"]);
    chk(&sd1, &sd2, false, "audit.sorryDeclarations", DiffTier::TierA, true);
    chk(&sd2, &sd1, false, "audit.sorryDeclarations", DiffTier::TierB, false);

    let mut extra_assump = base.clone();
    extra_assump["assumptions"] = json!(["Rust MIR semantics", "Custom seam"]);
    extra_assump["deferred"] = json!(["panic_safety"]);
    chk(&base, &extra_assump, false, "assumptions", DiffTier::TierA, true);
    chk(&extra_assump, &base, false, "deferred", DiffTier::TierB, false);
}

#[test]
fn diff_tier_c_metadata_status_unpinned_and_envelope_violations() {
    let tmp = tempfile::tempdir().unwrap();
    let (base, _, _, _, _) = sample_receipt_bundle(&tmp.path().join("art"));

    let mut meta = base.clone();
    meta["timing_ms"]["total"] = json!(999);
    meta["audit"]["replayedDeclarations"] = json!(10);
    meta["audit"]["checkedAlternateProofs"] = json!(2);
    meta["artifacts"] = json!("target/anneal/other");
    let sel0 = meta["selected"][0].clone();
    meta["selected"].as_array_mut().unwrap().push(sel0);
    let mdiff = diff_of(&base, &meta, false);
    assert!(!mdiff.has_regressions, "{:?}", mdiff.changes);
    for f in [
        "timing_ms.total",
        "audit.replayedDeclarations",
        "audit.checkedAlternateProofs",
        "artifacts",
        "selected.count",
    ] {
        assert_eq!(find_change(&mdiff, f).tier, DiffTier::TierC, "{f}");
    }

    // `unpinned_lean` addition and inner field diffs.
    let unpin = |tc: &str, cnt: usize| {
        let mut v = base.clone();
        v["taint_reasons"] = json!(["unpinned_lean"]);
        v["correspondence_provenance"] = json!({ "applicable": false, "reason": "unpinned Lean" });
        v["unpinned_lean"] = json!({
            "expected_toolchain": "v4.35.0",
            "observed_version": tc,
            "lean_binary_sha256": "4".repeat(64),
            "sysroot_modules_sha256": "5".repeat(64),
            "foundation_modules": ["Init"],
            "admitted_sysroot_module_count": cnt,
        });
        v
    };
    let u1 = unpin("4.35.0-a", 10);
    let u2 = unpin("4.35.0-b", 11);
    let udiff = diff_of(&u1, &u2, false);
    assert!(!udiff.has_regressions);
    assert_eq!(find_change(&udiff, "unpinned_lean.observed_version").tier, DiffTier::TierB);
    assert_eq!(
        find_change(&udiff, "unpinned_lean.admitted_sysroot_module_count").tier,
        DiffTier::TierC
    );
    chk(&base, &u1, false, "unpinned_lean", DiffTier::TierB, true);

    // Envelope unrecognized pointers and violations surface on `ReceiptDiff`.
    let mut bad_base = base.clone();
    bad_base["extra_base_key"] = json!(1);
    let mut bad_head = base;
    bad_head["taint_reasons"] = json!([]);
    bad_head["audit"]["replay"] = json!(false);
    let pb = tmp.path().join("bad_base.json");
    let ph = tmp.path().join("bad_head.json");
    fs::write(&pb, serde_json::to_vec(&bad_base).unwrap()).unwrap();
    fs::write(&ph, serde_json::to_vec(&bad_head).unwrap()).unwrap();
    let diff_args = ["--diff", pb.to_str().unwrap(), ph.to_str().unwrap(), "--format", "json"];
    let out = run_inspect(&diff_args, None);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(parsed["base_unrecognized_fields"], json!(["/extra_base_key"]));
    assert!(parsed["head_invariant_violations"][0].as_str().unwrap().contains("replay=true"));
}
