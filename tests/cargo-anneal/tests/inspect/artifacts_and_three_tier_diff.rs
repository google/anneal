// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `inspect --verify-artifacts` and the three-tier receipt diff.
//!
//! The test keeps its setup and artifact/digest checks here, and runs the
//! rest through helpers in `passive_taint_and_scope`,
//! `s3_gutns_and_source_tamper`, `three_tier_diff`,
//! `scope_sorry_and_spec_warnings`, `profile_v2`, and
//! `kernels_specs_and_features`, in the original order.

use super::*;

#[path = "artifacts_and_three_tier_diff/kernels_specs_and_features.rs"]
mod kernels_specs_and_features;
#[path = "artifacts_and_three_tier_diff/passive_taint_and_scope.rs"]
mod passive_taint_and_scope;
#[path = "artifacts_and_three_tier_diff/profile_v2.rs"]
mod profile_v2;
#[path = "artifacts_and_three_tier_diff/s3_gutns_and_source_tamper.rs"]
mod s3_gutns_and_source_tamper;
#[path = "artifacts_and_three_tier_diff/scope_sorry_and_spec_warnings.rs"]
mod scope_sorry_and_spec_warnings;
#[path = "artifacts_and_three_tier_diff/three_tier_diff.rs"]
mod three_tier_diff;

#[test]
fn verify_artifacts_and_three_tier_diff_enforced() {
    let tmp = tempfile::tempdir().unwrap();
    let art_dir = tmp.path().join("artifacts");
    let (clean, ..) = sample_receipt_bundle(&art_dir);
    let clean_path = tmp.path().join("clean.json");
    fs::write(&clean_path, serde_json::to_vec(&clean).unwrap()).unwrap();

    // Valid artifacts dir passes --verify-artifacts + exact artifacts check
    // only when result.json SHA-256 matches the inspected receipt bytes.
    fs::write(art_dir.join("result.json"), fs::read(&clean_path).unwrap()).unwrap();
    let ok = run_inspect(
        &[
            clean_path.to_str().unwrap(),
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--require-exact-artifacts",
            "--check",
        ],
        None,
    );
    assert_eq!(ok.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&ok.stderr));

    // Mismatched result.json fails --require-exact-artifacts.
    fs::write(art_dir.join("result.json"), b"{}").unwrap();
    let bad_res = run_inspect(
        &[
            clean_path.to_str().unwrap(),
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--require-exact-artifacts",
        ],
        None,
    );
    assert_eq!(bad_res.status.code(), Some(1));

    // Stdout-captured receipt (with `artifacts` + trailing newline) matches
    // pre-retention `result.json` (no `artifacts`), while a field tamper in
    // `result.json` still fails `--require-exact-artifacts`.
    let mut stage_result = clean.clone();
    stage_result.as_object_mut().unwrap().remove("artifacts");
    let mut stdout_receipt = clean.clone();
    stdout_receipt["artifacts"] = json!(art_dir.to_str().unwrap());
    let stdout_path = tmp.path().join("stdout_receipt.json");
    let mut stdout_bytes = serde_json::to_vec_pretty(&stdout_receipt).unwrap();
    stdout_bytes.push(b'\n');
    fs::write(&stdout_path, &stdout_bytes).unwrap();
    fs::write(art_dir.join("result.json"), serde_json::to_vec_pretty(&stage_result).unwrap())
        .unwrap();
    let stdout_ok = run_inspect(
        &[
            stdout_path.to_str().unwrap(),
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--require-exact-artifacts",
            "--check",
        ],
        None,
    );
    assert_eq!(
        stdout_ok.status.code(),
        Some(0),
        "stdout={}\nstderr={}",
        String::from_utf8_lossy(&stdout_ok.stdout),
        String::from_utf8_lossy(&stdout_ok.stderr)
    );
    let mut tampered_stage = stage_result;
    tampered_stage["timing_ms"]["total"] = json!(999);
    fs::write(art_dir.join("result.json"), serde_json::to_vec_pretty(&tampered_stage).unwrap())
        .unwrap();
    let stdout_tamper = run_inspect(
        &[
            stdout_path.to_str().unwrap(),
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            "--require-exact-artifacts",
        ],
        None,
    );
    assert_eq!(stdout_tamper.status.code(), Some(1));
    fs::write(art_dir.join("result.json"), fs::read(&clean_path).unwrap()).unwrap();

    // Tampering or deleting any retained Lean artifact (spec, capture,
    // expected, model) or omitting `audit.sources` fails `--verify-artifacts`.
    for rel in [
        "authored/Spec.lean",
        "capture/Captured.lean",
        "generated/Expected.lean",
        "anneal/trusted/lean/Trusted/MirSemantics.lean",
    ] {
        let p = art_dir.join(rel);
        let orig = fs::read(&p).unwrap();
        fs::write(&p, b"-- tampered\n").unwrap();
        let out = run_inspect(
            &[
                clean_path.to_str().unwrap(),
                "--verify-artifacts",
                art_dir.to_str().unwrap(),
                "--require-exact-artifacts",
                "--format",
                "json",
            ],
            None,
        );
        assert_eq!(out.status.code(), Some(1), "tampered {rel} must fail");
        let parsed: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(parsed["artifact_verification"]["exact_match"], false);
        fs::remove_file(&p).unwrap();
        let del_out = run_inspect(
            &[
                clean_path.to_str().unwrap(),
                "--verify-artifacts",
                art_dir.to_str().unwrap(),
                "--require-exact-artifacts",
            ],
            None,
        );
        assert_eq!(del_out.status.code(), Some(1), "deleted {rel} must fail");
        fs::write(&p, orig).unwrap();
    }
    let mut no_audit_src = clean.clone();
    no_audit_src["audit"].as_object_mut().unwrap().remove("sources");
    let no_audit_src_path = tmp.path().join("no_audit_src.json");
    fs::write(&no_audit_src_path, serde_json::to_vec(&no_audit_src).unwrap()).unwrap();
    let no_src_out = run_inspect(
        &[no_audit_src_path.to_str().unwrap(), "--verify-artifacts", art_dir.to_str().unwrap()],
        None,
    );
    assert_eq!(no_src_out.status.code(), Some(1));

    let (sorry_tainted, sorry_path) = passive_taint_and_scope::checks_passive_taint_and_scope(&tmp);
    let (cap_bin_sha, s3_gutns) =
        s3_gutns_and_source_tamper::checks_s3_gutns_and_source_tamper(&tmp, &art_dir, &clean_path);

    three_tier_diff::checks_three_tier_diff(&tmp, art_dir, clean.clone(), clean_path.clone());
    scope_sorry_and_spec_warnings::checks_scope_sorry_and_spec_warnings(
        &tmp,
        clean.clone(),
        clean_path.clone(),
        sorry_tainted,
        sorry_path,
        cap_bin_sha,
        s3_gutns,
    );
    profile_v2::checks_profile_v2_receipts(&tmp, clean.clone(), clean_path.clone());
    kernels_specs_and_features::checks_kernels_specs_and_features(&tmp, clean, clean_path);
}

#[test]
fn verify_artifacts_roots_roles_failures_and_renders() {
    let tmp = tempfile::tempdir().unwrap();
    let (dp, art) = (tmp.path(), tmp.path().join("art"));
    let (clean, ..) = sample_receipt_bundle(&art);
    let (cp, tp) = (dp.join("c.json"), dp.join("t.json"));
    let (cs, ts, as_) = (cp.to_str().unwrap(), tp.to_str().unwrap(), art.to_str().unwrap());
    fs::write(&cp, serde_json::to_vec(&clean).unwrap()).unwrap();
    let run_r = |p: &str, root: &str, ex: &str, rc: i32, pat: &str, cwd: &Path| {
        let mut c = Command::new(cli_bin());
        c.current_dir(cwd).args(["inspect", p, "--verify-artifacts", root]);
        let o = c.args(ex.split_whitespace()).output().unwrap();
        let m =
            format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        assert!(o.status.code() == Some(rc) && pat.split(';').all(|q| m.contains(q)), "{pat}: {m}");
    };
    let run_a = |p: &str, ex: &str, rc: i32, pat: &str| run_r(p, as_, ex, rc, pat, dp);
    let wr_a = |v: &Value, ex: &str, rc: i32, pat: &str| {
        fs::write(&tp, serde_json::to_vec(v).unwrap()).unwrap();
        run_a(ts, ex, rc, pat);
    };
    // `.` root (`cwd = art`), pass renders, and plain-file refusal.
    run_r(cs, ".", "", 0, "verified (8 files at .)", &art);
    run_a(cs, "--format markdown", 0, "| Artifacts Check | `pass` (8 files) |");
    fs::write(dp.join("plain"), b"x").unwrap();
    run_r(cs, dp.join("plain").to_str().unwrap(), "", 2, "non-symlink directory", dp);
    // Stray `spec-surface.golden.json` needs `--require-exact-artifacts`.
    fs::write(art.join("spec-surface.golden.json"), b"{}").unwrap();
    run_a(cs, "", 0, "verified (8 files");
    run_a(cs, "--require-exact-artifacts", 1, "unexpected `spec-surface.golden.json`");
    fs::remove_file(art.join("spec-surface.golden.json")).unwrap();
    // `Anneal`/`Anneal.*` map to `anneal/theory/`; bad roles/names fail.
    let hx = sha256_hex(b"-- th\n");
    let push_s = |v: &mut Value, m: &str, r: &str| {
        let j = json!({"module": m, "role": r, "sourceSha256": hx});
        v["audit"]["sources"].as_array_mut().unwrap().push(j);
    };
    fs::create_dir_all(art.join("anneal/theory/Anneal")).unwrap();
    fs::write(art.join("anneal/theory/Anneal.lean"), b"-- th\n").unwrap();
    fs::write(art.join("anneal/theory/Anneal/Extra.lean"), b"-- th\n").unwrap();
    let mut th = clean.clone();
    push_s(&mut th, "Anneal", "proof");
    push_s(&mut th, "Anneal.Extra", "proof");
    wr_a(&th, "--format json", 0, "\"checked_files\": 10");
    for bad in "|Bad..Mod|Bad-Mod".split('|') {
        let mut r = clean.clone();
        push_s(&mut r, bad, "proof");
        wr_a(&r, "", 1, "not a valid Lean module name");
    }
    let mut unk = clean.clone();
    push_s(&mut unk, "GoodMod", "bogus");
    wr_a(&unk, "", 1, "cannot map unknown audit.sources role");
    for role in ["model", "specification", "capture"] {
        let mut mr = clean.clone();
        mr["audit"]["sources"].as_array_mut().unwrap().retain(|e| e["role"] != role);
        wr_a(&mr, "", 1, "missing required");
    }
    let mut sh = clean.clone();
    sh["capture_shards_sha256"] = json!(sha256_hex(b"{}"));
    fs::write(art.join("capture/capture_shards.json"), b"{}").unwrap();
    sh["shards"] = json!({"schema_version": 1, "scope": "crate", "total_bodies": 1, "total_sccs": 1, "cyclic_sccs": 0, "total_shards": 1, "is_lean_module": true, "id_tree_sha256": hx, "shards": [{"shard_idx": 0, "capture_module": "Bad..Shard", "proof_module": "Proof.S", "capture_sha256": hx, "num_bodies": 1, "ast_nodes": 1, "has_cycle": false, "oversized_scc": false, "scc_ids": [0], "callee_shards": [], "global_def_id_range": [0, 0], "identities": ["z"]}]});
    wr_a(&sh, "", 1, "shards capture_module");
    // Failure receipts verify retained `result.json` when present.
    let fl_b = br#"{"schema_version":3,"status":"tool_failed","taint_reasons":[],"phase":"p","detail":"d"}"#;
    fs::write(&tp, fl_b).unwrap();
    fs::write(art.join("result.json"), fl_b).unwrap();
    run_a(ts, "--passive", 0, "verified (1 files");
    fs::write(art.join("result.json"), b"{}").unwrap();
    run_a(ts, "--passive", 1, "result.json` SHA-256 mismatch");
    // Failing renders (`human`/`ledger`/`markdown`) & leaf symlink refusal.
    #[cfg(unix)]
    {
        let (sp, sc) = (art.join("authored/Spec.lean"), dp.join("spec_copy.lean"));
        fs::rename(&sp, &sc).unwrap();
        symlink(&sc, &sp).unwrap();
        let h = format!(
            "Artifacts Check: FAIL (7 files verified at {as_})\n  ! artifact `authored/Spec.lean` check failed:"
        );
        run_a(cs, "--format human", 1, &h);
        run_a(cs, "--format ledger", 1, "artifacts.verified=false");
        run_a(cs, "--format markdown", 1, "| Artifacts Check | `fail` (");
    }
}
