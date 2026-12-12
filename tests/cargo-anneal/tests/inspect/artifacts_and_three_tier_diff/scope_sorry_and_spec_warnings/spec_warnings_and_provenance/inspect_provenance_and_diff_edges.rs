// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Edge tests for correspondence provenance, three-tier diffs, and rendering.

use std::path::Path;

use serde_json::{Value, json};

use super::{mk_v3, wr};
use crate::{run_inspect, sample_receipt_bundle};

fn chk(args: &[&str], rc: i32, out_k: &str, err_k: &str) -> String {
    let out = run_inspect(args, None);
    let so = String::from_utf8_lossy(&out.stdout).into_owned();
    let se = String::from_utf8_lossy(&out.stderr).into_owned();
    assert_eq!(out.status.code(), Some(rc), "{args:?}\nstdout:\n{so}\nstderr:\n{se}");
    assert!(out_k.is_empty() || so.contains(out_k), "{args:?} missing out {out_k:?}:\n{so}");
    assert!(err_k.is_empty() || se.contains(err_k), "{args:?} missing err {err_k:?}:\n{se}");
    so
}

fn chk_inv(p: &Path, ps: &str, v: &Value, k: &str) -> String {
    wr(p, v);
    chk(&[ps, "--passive", "--format=json"], 1, k, "")
}

#[test]
fn provenance_patched_files_shim_and_relation_validation_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let p = tmp.path().join("r.json");
    let ps = p.to_str().unwrap();
    let (h1, h2) = ("a".repeat(64), "b".repeat(64));
    let cp = "correspondence_provenance";

    // Applicable/reason/schema_version edge errors in parse_provenance.
    let mut app_true = clean.clone();
    app_true[cp]["applicable"] = json!(true);
    app_true[cp]["reason"] = json!("ok");
    chk_inv(&p, ps, &app_true, "may only set `applicable` to `false`");

    let mut unpin = app_true;
    unpin["taint_reasons"] = json!(["unpinned_lean"]);
    unpin["status"] = json!("tainted_crate_verified");
    unpin["unpinned_lean"] = json!({
        "expected_toolchain": "v4", "observed_version": "v4", "lean_binary_sha256": h1,
        "foundation_modules": ["Init"], "sysroot_modules_sha256": h1,
        "admitted_sysroot_module_count": 1
    });
    chk_inv(&p, ps, &unpin, "applicable == false");

    unpin[cp]["applicable"] = json!(false);
    unpin[cp]["reason"] = json!("   ");
    chk_inv(&p, ps, &unpin, "must be trimmed");

    let mut bad_sv = clean.clone();
    bad_sv[cp]["schema_version"] = json!(2);
    chk_inv(&p, ps, &bad_sv, "unsupported correspondence_provenance.schema_version 2");

    // Patched files & v3 cross-check invariants.
    let base = mk_v3(&clean);
    let pf_entry = json!({"path": "a.lean", "upstream_sha256": h1, "patched_sha256": h2});
    let mut dup_pf = base.clone();
    dup_pf[cp]["patched_files"] = json!([pf_entry, pf_entry]);
    chk_inv(&p, ps, &dup_pf, "duplicate correspondence_provenance.patched_files path");

    let mut miss_shim = base.clone();
    miss_shim[cp]["patched_files"] = json!([pf_entry]);
    chk_inv(&p, ps, &miss_shim, "is missing from tcb_shims");

    let mut orphan_pf = base.clone();
    orphan_pf[cp]["tcb_shims"] = json!([{
        "id": "lean-miri:orphan.lean", "kind": "upstream_bugfix_patch",
        "sha256": h1, "status": "assumed"
    }]);
    chk_inv(&p, ps, &orphan_pf, "has no matching patched_files entry");

    let mut bad_pf = base.clone();
    bad_pf[cp]["patched_files"] = json!([pf_entry]);
    bad_pf[cp]["tcb_shims"] = json!([{
        "id": "lean-miri:a.lean", "kind": "upstream_bugfix_patch",
        "sha256": h2, "status": "proved"
    }]);
    bad_pf[cp]["taint_reasons"] = json!(["vendor_upstream_patches_present"]);
    chk_inv(&p, ps, &bad_pf, "must have kind `upstream_bugfix_patch` and status `assumed`");

    let mut bad_tr = base.clone();
    bad_tr[cp]["qualifiers"]["choice_total"] = json!(false);
    chk_inv(&p, ps, &bad_tr, "disagrees with expected");

    let mut bad_ck = base.clone();
    bad_ck[cp]["claim_kind"] = json!("bogus_claim");
    chk_inv(&p, ps, &bad_ck, "unknown correspondence_provenance.claim_kind");

    let mut incompat = base.clone();
    incompat[cp]["claim_kind"] = json!("pure_spec_agreement");
    chk_inv(&p, ps, &incompat, "is incompatible with model_system_relation");

    // Shim and model_system_relation validation edges.
    let mut shim_err = base.clone();
    shim_err[cp]["tcb_shims"] = json!([
        {"id": "dup", "kind": "assumed_seam", "status": "assumed"},
        {
            "id": "dup", "kind": "append_only_spec_lemma", "sha256": h1,
            "status": "proved", "guards": ["", "g", "g"]
        }
    ]);
    let so = chk_inv(&p, ps, &shim_err, "duplicate tcb_shims id");
    assert!(so.contains("must specify at least one of `commit` or `sha256`"), "{so}");
    assert!(so.contains("guards must not contain empty strings") && so.contains("duplicate guard"));

    let mut rel_none = base.clone();
    rel_none[cp]["model_system_relation"] = json!({
        "kind": "none", "qualifier": "stutter", "direction": "forward",
        "licensed_claim_shapes": ["forall_safety"]
    });
    let ro = chk_inv(&p, ps, &rel_none, "kind `none` must omit `qualifier`");
    assert!(ro.contains("must be empty iff"), "{ro}");

    let mut rel_emb = base;
    rel_emb[cp]["model_system_relation"] = json!({
        "kind": "embedding", "qualifier": "stutter", "direction": "forward",
        "licensed_claim_shapes": ["general_hyper", "termination"]
    });
    let eo = chk_inv(&p, ps, &rel_emb, "does not admit");
    assert!(
        eo.contains("requires bidirectional lock_step") && eo.contains("under non-well-founded")
    );

    // Reject file_count==0, non-string digests, and unknown keys.
    let mut mr = clean.clone();
    mr[cp]["minirust_upstream"]["file_count"] = json!(0);
    chk_inv(&p, ps, &mr, "file_count (0) disagrees");
    mr = clean.clone();
    mr[cp]["minirust_upstream"]["files"]["README.md"] = json!(42);
    wr(&p, &mr);
    chk(&[ps], 2, "", "must be a string");
    mr = clean;
    mr[cp]["minirust_upstream"]["extra_mr"] = json!(1);
    wr(&p, &mr);
    chk(&[ps, "--unknown-fields=deny"], 2, "", "extra_mr");
}

#[test]
fn provenance_shim_and_relation_tier_transitions_in_diff() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let (bp, hp) = (tmp.path().join("b.json"), tmp.path().join("h.json"));
    let (bps, hps) = (bp.to_str().unwrap(), hp.to_str().unwrap());
    let h1 = "c".repeat(64);
    let diff = |rc, f, k| chk(&["--diff", bps, hps, "--no-regressions", f], rc, k, "");

    // Tier B-only upgrades across claim_kind, relation, shims, and taint.
    let mut b = mk_v3(&clean);
    let c = "correspondence_provenance";
    b[c]["claim_kind"] = json!("pure_spec_agreement");
    b[c]["permitted_axioms"] = json!(["Classical.choice", "Quot.sound", "propext"]);
    b[c]["model_system_relation"] = json!({
        "kind": "embedding", "direction": "bidirectional", "anchored_at": "mir",
        "licensed_claim_shapes": ["forall_safety"], "unmodeled_downstream": ["llvm"]
    });
    b[c]["tcb_shims"] = json!([
        {
            "id": "s_a", "kind": "append_only_spec_lemma", "commit": "c1",
            "status": "assumed", "guards": ["g2", "g1"]
        },
        {"id": "s_b", "kind": "assumed_seam", "sha256": h1, "status": "assumed"}
    ]);
    b[c]["qualifiers"] =
        json!({"choice_total": false, "assumed_seams": ["s_b"], "scope_kind": "full_gate"});
    b[c]["taint_reasons"] = json!(["assumed_seams_present", "choice_total_false"]);

    let mut h = b.clone();
    h[c]["claim_kind"] = json!("exact_refines");
    h[c]["permitted_axioms"] = json!(["propext"]);
    h[c]["model_system_relation"] = json!({
        "kind": "simulation", "qualifier": "lock_step", "direction": "bidirectional",
        "anchored_at": "mir", "licensed_claim_shapes": ["forall_safety"],
        "unmodeled_downstream": []
    });
    h[c]["tcb_shims"] = json!([{
        "id": "s_a", "kind": "append_only_spec_lemma", "commit": "c1",
        "status": "proved", "guards": ["g1", "g2"]
    }]);
    h[c]["qualifiers"] =
        json!({"choice_total": true, "assumed_seams": [], "scope_kind": "full_gate"});
    h[c]["taint_reasons"] = json!([]);
    h[c]["correspondence_adapters"] = json!(["adapter_v2"]);

    wr(&bp, &b);
    wr(&hp, &h);
    let up = diff(0, "--format=ledger", "tier_b_trusted: correspondence_provenance.claim_kind");
    for pat in [
        "tier_b_trusted: correspondence_provenance.permitted_axioms",
        "tier_b_trusted: correspondence_provenance.tcb_shims",
        "tier_b_trusted: correspondence_provenance.taint_reasons",
        "tier_b_trusted: correspondence_provenance.model_system_relation",
        "tier_b_trusted: correspondence_provenance.qualifiers",
        "tier_b_trusted: correspondence_provenance ",
    ] {
        assert!(up.contains(pat), "missing {pat}:\n{up}");
    }

    // Reordering shims/guards alone yields zero shim diffs.
    let mut reord = b.clone();
    reord[c]["tcb_shims"] = json!([b[c]["tcb_shims"][1], b[c]["tcb_shims"][0]]);
    wr(&hp, &reord);
    assert!(!diff(0, "--format=ledger", "").contains("tcb_shims"));

    // Individual Tier A regressions from strong baseline `h` back toward weak.
    wr(&bp, &h);
    let regress = |mutator: fn(&mut Value), field: &str| {
        let mut r = h.clone();
        mutator(&mut r[c]);
        wr(&hp, &r);
        let so = diff(1, "--format=ledger", "tier_a_regression:");
        assert!(
            so.contains(&format!("tier_a_regression: correspondence_provenance.{field}")),
            "{so}"
        );
    };
    regress(|x| x["claim_kind"] = json!("sound_refines"), "claim_kind");
    regress(|x| x["permitted_axioms"] = json!(["Classical.choice", "propext"]), "permitted_axioms");
    regress(
        |x| x["model_system_relation"]["kind"] = json!("homomorphism"),
        "model_system_relation",
    );
    regress(
        |x| x["model_system_relation"]["qualifier"] = json!("wf_stutter"),
        "model_system_relation",
    );
    regress(
        |x| x["model_system_relation"]["direction"] = json!("forward"),
        "model_system_relation",
    );
    regress(|x| x["model_system_relation"]["anchored_at"] = json!("lean"), "model_system_relation");
    regress(
        |x| x["model_system_relation"]["licensed_claim_shapes"] = json!(["exists_witness"]),
        "model_system_relation",
    );
    regress(
        |x| x["model_system_relation"]["unmodeled_downstream"] = json!(["codegen"]),
        "model_system_relation",
    );
    regress(|x| x["tcb_shims"][0]["status"] = json!("tested"), "tcb_shims");
    regress(|x| x["tcb_shims"][0]["commit"] = json!("c2"), "tcb_shims");
}

#[test]
fn stage_horizon_failure_and_misc_diff_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let (bp, hp) = (tmp.path().join("b.json"), tmp.path().join("h.json"));
    let (bps, hps) = (bp.to_str().unwrap(), hp.to_str().unwrap());
    let diff = |rc, f| chk(&["--diff", bps, hps, "--no-regressions", f], rc, "", "");

    // Failure-vs-Failure diff exercises assurance_stage and horizon paths.
    let f_base = json!({
        "schema_version": 3, "taint_reasons": [], "assurance_stage": "stage0_alpha",
        "horizon": {"kind": "bounded", "k": 8}, "status": "proof_failed",
        "phase": "audit", "detail": "failed", "artifacts": null
    });
    let mut f_up = f_base.clone();
    f_up["assurance_stage"] = json!("stage2_hardened");
    f_up["horizon"] = json!({"kind": "unbounded"});
    wr(&bp, &f_base);
    wr(&hp, &f_up);
    let uo = diff(0, "--format=ledger");
    assert!(uo.contains("tier_b_trusted: assurance_stage (stage0_alpha -> stage2_hardened)"));
    assert!(uo.contains("tier_b_trusted: horizon (bounded(8) -> unbounded)"));

    let mut f_down = f_up.clone();
    f_down["assurance_stage"] = json!("stage1_audited");
    f_down["horizon"] = json!({"kind": "bounded", "k": 4});
    let mut f_rm = f_up.clone();
    f_rm.as_object_mut().unwrap().remove("assurance_stage");
    f_rm.as_object_mut().unwrap().remove("horizon");
    wr(&bp, &f_up);
    for bad_f in [f_down, f_rm] {
        wr(&hp, &bad_f);
        let so = diff(1, "--format=ledger");
        assert!(so.contains("tier_a_regression: assurance_stage"), "{so}");
        assert!(so.contains("tier_a_regression: horizon"), "{so}");
    }

    // Success misc diffs: counts, sources, stabilized, stdlib, timing.
    let mut b = clean.clone();
    b["artifacts"] = json!("/tmp/a1");
    let mut h = clean;
    h["artifacts"] = json!("/tmp/a2");
    h["sources"] = json!([
        {"relative_path": "lib.rs", "sha256": "a".repeat(64)},
        {"relative_path": "extra.rs", "sha256": "b".repeat(64)}
    ]);
    h["selected"] = json!([
        {"def_id": 0, "path": "scalar::zero", "body_index": 0},
        {"def_id": 1, "path": "scalar::one", "body_index": 1}
    ]);
    h["census"] = json!([
        {
            "def_id": 0, "path": "scalar::zero", "kind": "fn",
            "has_body": true, "selected": true, "required": true
        },
        {
            "def_id": 1, "path": "scalar::one", "kind": "fn",
            "has_body": true, "selected": true, "required": true
        }
    ]);
    h["configuration"]["stabilized_features_present"] = json!(["const_generics"]);
    h["audit"]["replayedDeclarations"] = json!(99);
    h["timing_ms"]["total"] = json!(123);
    wr(&bp, &b);
    wr(&hp, &h);
    let mo = diff(0, "--format=ledger");
    for k in [
        "tier_c_metadata: selected.count",
        "tier_c_metadata: census.count",
        "tier_b_trusted: sources",
        "tier_b_trusted: configuration.stabilized_features_present",
        "tier_c_metadata: audit.replayedDeclarations",
        "tier_c_metadata: timing_ms.total",
        "tier_c_metadata: artifacts",
    ] {
        assert!(mo.contains(k), "missing {k}:\n{mo}");
    }
    let mut h_std = b.clone();
    h_std["configuration"]["stdlib_crate"] = json!("core");
    wr(&hp, &h_std);
    assert!(diff(0, "--format=ledger").contains("tier_b_trusted: configuration.stdlib_crate"));

    // Identical spec warning multiplicity increase is Tier A.
    let w = json!([{"code": "vacuous_post", "declaration": "Spec.a", "message": "m"}]);
    let w2 = json!([w[0].clone(), w[0].clone()]);
    b["spec_warnings"] = w.clone();
    b["audit"]["specWarnings"] = w;
    h = b.clone();
    h["spec_warnings"] = w2.clone();
    h["audit"]["specWarnings"] = w2;
    wr(&bp, &b);
    wr(&hp, &h);
    assert!(diff(1, "--format=ledger").contains("tier_a_regression: spec_warnings"));
}

#[test]
fn provenance_and_diff_rendering_formats_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let (bp, hp) = (tmp.path().join("b.json"), tmp.path().join("h.json"));
    let (bps, hps) = (bp.to_str().unwrap(), hp.to_str().unwrap());

    let shim = |id: &str, cm: &str, st: &str| {
        json!([{"id": id, "kind": "append_only_spec_lemma", "commit": cm, "status": st,
            "guards": ["g"]}])
    };
    let mut b = mk_v3(&clean);
    let c = "correspondence_provenance";
    b["artifacts"] = json!("/tmp/b\u{202e}");
    b[c]["tcb_shims"] = shim("b|x`", "c1", "proved");
    let mut h = b.clone();
    h["artifacts"] = json!("/tmp/h\u{202e}");
    h[c]["tcb_shims"] = shim("h|y`", "c2", "assumed");
    h[c]["upstream_commit"] = json!("deadbeef");
    h["specification_manifest_sha256"] = json!("e".repeat(64));
    h["timing_ms"]["total"] = json!(999);
    wr(&bp, &b);
    wr(&hp, &h);

    let hum = chk(
        &["--diff", bps, hps, "--require-unchanged-specs", "--format=human"],
        1,
        "[Tier A REGRESSION]",
        "",
    );
    assert!(
        hum.contains("[Tier B Trusted/Spec]")
            && hum.contains("[Tier C Info]")
            && !hum.contains('\u{202e}')
    );

    let md = chk(
        &["--diff", bps, hps, "--no-regressions", "--format=markdown"],
        1,
        "| Tier A (Regression) |",
        "",
    );
    assert!(md.contains("| Tier B (Trusted/Spec) |") && md.contains("| Tier C (Metadata) |"));
    assert!(md.contains("b\\|x") && md.contains("h\\|y") && !md.contains('\u{202e}'));
}
