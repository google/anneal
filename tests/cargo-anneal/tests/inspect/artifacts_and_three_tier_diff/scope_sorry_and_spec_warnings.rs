// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--diff` regressions in scope instantiations, `sorry` declarations,
//! direction, shims, and spec warnings, and validation of spec warnings,
//! orphan seams, and `minirust_upstream`.

use super::*;

#[path = "scope_sorry_and_spec_warnings/spec_warnings_and_provenance.rs"]
mod spec_warnings_and_provenance;

/// Runs the scope, `sorry`, direction, shim, and spec-warning checks.
pub(super) fn checks_scope_sorry_and_spec_warnings(
    tmp: &tempfile::TempDir,
    clean: Value,
    clean_path: PathBuf,
    sorry_tainted: Value,
    sorry_path: PathBuf,
    cap_bin_sha: String,
    s3_gutns: Value,
) {
    // Swapped `scope.instantiations`, `sorry` growth, `forward <-> backward`,
    // and new `spec_warnings` all fail `--diff --no-regressions`; shim
    // upgrades (`assumed` -> `proved`) pass.
    let mut inst_a = clean.clone();
    inst_a["status"] = json!("selected_unit_verified");
    inst_a["scope"] = json!({
        "kind": "selected_unit",
        "roots": ["foo"],
        "instantiations": [{"path": "foo", "args": ["u8"]}]
    });
    inst_a["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheorem");
    let mut inst_b = inst_a.clone();
    inst_b["scope"]["instantiations"] = json!([{"path": "foo", "args": ["u16"]}]);
    let inst_a_path = tmp.path().join("inst_a.json");
    let inst_b_path = tmp.path().join("inst_b.json");
    fs::write(&inst_a_path, serde_json::to_vec(&inst_a).unwrap()).unwrap();
    fs::write(&inst_b_path, serde_json::to_vec(&inst_b).unwrap()).unwrap();
    let inst_reg_out = run_inspect(
        &[
            "--diff",
            inst_a_path.to_str().unwrap(),
            inst_b_path.to_str().unwrap(),
            "--no-regressions",
        ],
        None,
    );
    assert_eq!(inst_reg_out.status.code(), Some(1));
    let inst_reg_stdout = String::from_utf8_lossy(&inst_reg_out.stdout);
    assert!(inst_reg_stdout.contains("REGRESSIONS DETECTED"), "{inst_reg_stdout}");
    assert!(!inst_reg_stdout.contains("INVALID ENVELOPE(S)"), "{inst_reg_stdout}");
    assert!(inst_reg_stdout.contains("scope.instantiations"), "{inst_reg_stdout}");
    assert!(
        inst_reg_out.stderr.is_empty(),
        "stderr={}",
        String::from_utf8_lossy(&inst_reg_out.stderr)
    );
    let inst_diff_only = run_inspect(
        &[
            "--diff",
            inst_a_path.to_str().unwrap(),
            inst_b_path.to_str().unwrap(),
            "--format",
            "json",
        ],
        None,
    );
    assert_eq!(inst_diff_only.status.code(), Some(0));
    let inst_diff_json: Value = serde_json::from_slice(&inst_diff_only.stdout).unwrap();
    assert_eq!(inst_diff_json["has_regressions"], true);
    assert!(inst_diff_json.get("base_invariant_violations").is_none());
    assert!(inst_diff_json.get("head_invariant_violations").is_none());
    assert!(
        inst_diff_json["changes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|c| c["field"] == "scope.instantiations" && c["tier"] == "tier_a")
    );

    let mut sorry_mismatch = sorry_tainted.clone();
    sorry_mismatch["sorry_declarations"] = json!(["Proof.other"]);
    let sorry_mismatch_path = tmp.path().join("sorry_mismatch.json");
    fs::write(&sorry_mismatch_path, serde_json::to_vec(&sorry_mismatch).unwrap()).unwrap();
    assert_eq!(
        run_inspect(&[sorry_mismatch_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(1)
    );

    let mut sorry_two = sorry_tainted.clone();
    sorry_two["sorry_declarations"] = json!(["Proof.hole", "Proof.two"]);
    sorry_two["audit"]["sorryDeclarations"] = json!(["Proof.hole", "Proof.two"]);
    let sorry_two_path = tmp.path().join("sorry_two.json");
    fs::write(&sorry_two_path, serde_json::to_vec(&sorry_two).unwrap()).unwrap();
    assert_eq!(
        run_inspect(
            &[
                "--diff",
                sorry_path.to_str().unwrap(),
                sorry_two_path.to_str().unwrap(),
                "--no-regressions"
            ],
            None
        )
        .status
        .code(),
        Some(1)
    );

    let mut dir_fwd = clean.clone();
    dir_fwd["model_system_relation"] = json!({
        "kind": "simulation",
        "qualifier": "wf_stutter",
        "direction": "forward",
        "licensed_claim_shapes": ["forall_safety"]
    });
    let mut dir_bwd = dir_fwd.clone();
    dir_bwd["model_system_relation"]["direction"] = json!("backward");
    let dir_fwd_path = tmp.path().join("dir_fwd.json");
    let dir_bwd_path = tmp.path().join("dir_bwd.json");
    fs::write(&dir_fwd_path, serde_json::to_vec(&dir_fwd).unwrap()).unwrap();
    fs::write(&dir_bwd_path, serde_json::to_vec(&dir_bwd).unwrap()).unwrap();
    assert_eq!(
        run_inspect(
            &[
                "--diff",
                dir_fwd_path.to_str().unwrap(),
                dir_bwd_path.to_str().unwrap(),
                "--no-regressions"
            ],
            None
        )
        .status
        .code(),
        Some(1)
    );

    let mut shim_assumed = clean.clone();
    shim_assumed["tcb_shims"] = json!([{
        "id": "seam_upgrade",
        "kind": "capture_driver",
        "sha256": cap_bin_sha,
        "status": "assumed"
    }]);
    let mut shim_proved = shim_assumed.clone();
    shim_proved["tcb_shims"][0]["status"] = json!("proved");
    let shim_a_path = tmp.path().join("shim_assumed.json");
    let shim_p_path = tmp.path().join("shim_proved.json");
    fs::write(&shim_a_path, serde_json::to_vec(&shim_assumed).unwrap()).unwrap();
    fs::write(&shim_p_path, serde_json::to_vec(&shim_proved).unwrap()).unwrap();
    assert_eq!(
        run_inspect(
            &[
                "--diff",
                shim_a_path.to_str().unwrap(),
                shim_p_path.to_str().unwrap(),
                "--no-regressions"
            ],
            None
        )
        .status
        .code(),
        Some(0)
    );

    spec_warnings_and_provenance::check_spec_warnings_and_provenance(
        tmp,
        &clean,
        &clean_path,
        cap_bin_sha,
        s3_gutns,
    );
}

#[test]
fn relation_shim_sorry_and_qualifier_diff_tiers_and_validation() {
    fn sv(x: &str) -> Vec<&str> {
        x.split(',').filter(|s| !s.is_empty()).map(|s| if s == "_" { "" } else { s }).collect()
    }
    let tmp = tempfile::tempdir().unwrap();
    let (bp, hp) = (tmp.path().join("b.json"), tmp.path().join("h.json"));
    let (bs, hs) = (bp.to_str().unwrap(), hp.to_str().unwrap());
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let put = |k: &str, val: Value| {
        let mut v = clean.clone();
        v[k] = val;
        v
    };
    let run_t = |arr: &[Value], fld: &str, spec: &str| {
        for r in spec.split(' ') {
            let p: Vec<usize> = r.split(':').map(|x| x.parse().unwrap()).collect();
            fs::write(&bp, serde_json::to_vec(&arr[p[0]]).unwrap()).unwrap();
            fs::write(&hp, serde_json::to_vec(&arr[p[1]]).unwrap()).unwrap();
            let o = run_inspect(&["--diff", bs, hs, "--no-regressions", "--format=json"], None);
            assert!(o.status.code() == Some(i32::from(p[2] == 1)) && o.stderr.is_empty());
            let j: Value = serde_json::from_slice(&o.stdout).unwrap();
            let tr = if p[2] == 1 { "tier_a" } else { "tier_b" };
            let ch = j["changes"].as_array().unwrap();
            assert!(ch.iter().any(|c| c["field"] == fld && c["tier"] == tr));
        }
    };
    let bad = |v: &Value, pat: &str| {
        fs::write(&bp, serde_json::to_vec(v).unwrap()).unwrap();
        let o = run_inspect(&[bs, "--passive"], None);
        let so = String::from_utf8_lossy(&o.stdout);
        assert!(o.status.code() == Some(1) && so.contains(pat), "want {pat:?}: {so}");
    };
    // Isolate `model_system_relation` tier transitions (`rs[0]` omits it).
    let (mk, tk) = ("model_system_relation", "tcb_shims");
    let rel_row = |s: &str| {
        let p: Vec<&str> = s.split('|').collect();
        let (q, l, u) = ((!p[1].is_empty()).then_some(p[1]), sv(p[3]), sv(p[4]));
        let r = json!({"kind":p[0],"qualifier":q,"direction":p[2],"licensed_claim_shapes":l,"unmodeled_downstream":u});
        put(mk, r)
    };
    let rs: Vec<Value> = std::iter::once(clean.clone()).chain("simulation|wf_stutter|forward|forall_safety| none||forward|| homomorphism|lock_step|forward|forall_safety| abstraction|lock_step|forward|forall_safety| embedding|lock_step|forward|forall_safety| simulation|lock_step|forward|forall_safety| simulation|stutter|forward|forall_safety| simulation|wf_stutter|bidirectional|forall_safety| simulation|lock_step|bidirectional|forall_safety,termination| simulation|lock_step|bidirectional|forall_safety| simulation|lock_step|forward|forall_safety|llvm simulation|lock_step|forward|forall_safety|llvm,lld".split(' ').map(rel_row)).collect();
    run_t(&rs, mk, "1:0:1 0:2:1 0:1:0 3:4:1 4:5:1 5:4:0 6:1:1 7:1:0 1:8:0 9:10:1 11:12:1");
    // Isolate `tcb_shims` presence, `tested` rank, and metadata edits.
    let shm_row = |s: &str| {
        let items = s.split(';').map(|e| {
            let p: Vec<&str> = e.split('|').collect();
            let k = if p[1] == "e" { "extern_ffi_axiom" } else { "rustc_pass_shim" };
            let mut o = json!({"id":p[0],"kind":k,"status":p[3],"guards":sv(p[4])});
            let v = if p[2].len() == 1 { p[2].repeat(64) } else { p[2].into() };
            o[if v.len() == 64 { "sha256" } else { "commit" }] = json!(v);
            o
        });
        put(tk, Value::Array(items.collect()))
    };
    let ss: Vec<Value> = [clean.clone(), put(tk, json!([]))].into_iter().chain("s1|r|c1|assumed|g1 s1|r|c1|tested|g1 s1|r|c1|proved|g1 s1|r|c1|proved|g1;s2|r|c1|proved| s1|e|c1|proved|g1 s1|r|c2|proved|g1 s1|r|a|proved|g1 s1|r|b|proved|g1".split(' ').map(shm_row)).collect();
    run_t(&ss, tk, "1:0:1 0:1:0 0:2:1 4:5:1 4:3:1 2:3:0 4:6:1 4:7:1 8:9:1");
    // Cover `sorry_declarations`, qualifier `scope_kind`, and schema checks.
    let sw = |s: &str| {
        let (mut v, d) = (put("taint_reasons", json!(["sorry_in_proof"])), sv(s));
        (v["status"], v["audit"]["axioms"]) =
            (json!("tainted_crate_verified"), json!(["propext", "sorryAx"]));
        (v["sorry_declarations"], v["audit"]["sorryDeclarations"]) = (json!(d), json!(d));
        v
    };
    let sws = [sw("Proof.a"), sw("Proof.b"), sw("Proof.a,Proof.b")];
    run_t(&sws, "audit.sorryDeclarations", "0:1:1 2:0:0");
    let (cp, mut v3) = ("correspondence_provenance", clean.clone());
    let ps = r#"{"schema_version":3,"claim_kind":"sound_refines","permitted_axioms":["propext"],"model_system_relation":{"kind":"simulation","qualifier":"wf_stutter","direction":"forward","licensed_claim_shapes":["forall_safety"]},"patched_files":[],"tcb_shims":[],"taint_reasons":[],"qualifiers":{"choice_total":true,"assumed_seams":[],"scope_kind":"full_gate"}}"#;
    let m: serde_json::Map<_, _> = serde_json::from_str(ps).unwrap();
    v3[cp].as_object_mut().unwrap().extend(m);
    let mut v3p = v3.clone();
    v3p[cp]["qualifiers"]["scope_kind"] = json!("partial_gate");
    run_t(&[v3.clone(), v3p], "correspondence_provenance.qualifiers", "0:1:1 1:0:0");
    v3[cp][mk]["direction"] = json!("bidirectional");
    bad(&shm_row("s1|r|c1|proved|g1,g1"), "duplicate guard");
    bad(&shm_row("s1|r|c1|proved|_"), "must not contain empty strings");
    bad(&rel_row("simulation|lock_step|forward|general_hyper|"), "requires bidirectional");
    bad(&v3, "is incompatible with model_system_relation");
}
