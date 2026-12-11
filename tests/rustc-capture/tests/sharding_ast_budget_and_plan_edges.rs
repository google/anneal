// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `--shard-max-ast-nodes` coarsening, `oversized_scc`
//! isolation, `Captured/Shard_XXX.lean` SHA-256 verification, unsharded
//! `--verify-shard-plan`, and shard-plan drift/schema rejections.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![forbid(unsafe_code)]

use std::{
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::{Value, json};
use sha2::{Digest, Sha256};

fn sysroot() -> PathBuf {
    anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hex = String::with_capacity(64);
    for byte in Sha256::digest(bytes) {
        let _ = write!(&mut hex, "{byte:02x}");
    }
    hex
}

struct CaptureFixture {
    _dir: tempfile::TempDir,
    root: PathBuf,
    source: PathBuf,
    output: PathBuf,
}

impl CaptureFixture {
    fn new(src: &str) -> Self {
        let dir = tempfile::tempdir().expect("create capture tempdir");
        let root = fs::canonicalize(dir.path()).expect("canonicalize tempdir");
        let source = root.join("lib.rs");
        fs::write(&source, src).expect("write crate source");
        let output = root.join("output");
        Self { _dir: dir, root, source, output }
    }

    fn cmd(&self, extra: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(&self.root)
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.source)
            .arg("--crate-name=shard_edges")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&self.output)
            .arg("--sysroot")
            .arg(sysroot())
            .arg("--source-file")
            .arg(&self.source)
            .arg("--scope=crate")
            .args(extra)
            .output()
            .expect("invoke anneal-rustc-capture")
    }

    fn assert_no_published_artifacts(&self) {
        for rel in ["capture.json", "Captured.lean", "capture_shards.json", "Captured"] {
            assert!(
                fs::symlink_metadata(self.output.join(rel)).is_err(),
                "unexpected published artifact {rel} after failed capture"
            );
        }
    }
}

fn receipt(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).expect("capture prints JSON receipt on stdout")
}

fn plan_from_manifest(manifest: &Value, min_b: usize, max_b: usize, max_ast: usize) -> Value {
    let entries: Vec<Value> = manifest["shards"]
        .as_array()
        .expect("shards array")
        .iter()
        .map(|s| {
            json!({
                "shard_idx": s["shard_idx"],
                "capture_module": s["capture_module"],
                "proof_module": s["proof_module"],
                "num_bodies": s["num_bodies"],
                "has_cycle": s["has_cycle"],
                "oversized_scc": s["oversized_scc"],
                "callee_shards": s["callee_shards"],
                "global_def_id_range": s["global_def_id_range"],
                "identities": s["identities"],
            })
        })
        .collect();
    json!({
        "schema_version": 1,
        "sharded": true,
        "scope": manifest["scope"],
        "shard_min_bodies": min_b,
        "shard_max_bodies": max_b,
        "shard_max_ast_nodes": max_ast,
        "total_bodies": manifest["total_bodies"],
        "total_shards": manifest["total_shards"],
        "id_tree_sha256": manifest["id_tree_sha256"],
        "shards": entries,
    })
}

fn assert_plan_failure(src: &str, extra: &[&str], plan_arg: &Path, needle: &str) {
    let fixture = CaptureFixture::new(src);
    let plan_str = plan_arg.to_str().expect("UTF-8 plan path");
    let mut args = extra.to_vec();
    args.push("--verify-shard-plan");
    args.push(plan_str);
    let out = fixture.cmd(&args);
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit code 1 for `{needle}`:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let rec = receipt(&out);
    assert_eq!(rec["status"], "tool_failed", "{rec}");
    let diags = rec["diagnostics"].as_array().expect("diagnostics array");
    assert!(
        diags.iter().any(|d| d.as_str().unwrap_or_default().contains(needle)),
        "missing `{needle}` in diagnostics {diags:?}"
    );
    fixture.assert_no_published_artifacts();
}

#[test]
fn ast_budget_coarsening_isolates_oversized_scc_and_verifies_digests() {
    // 4 small leaves, 1 two-function mutual-recursion SCC, and 1 oversized
    // multi-statement function calling `leaf_a` and `cyc_even`.
    let mut big_body = String::from("pub fn big_fn(mut x: u32) -> u32 {\n    x = leaf_a(x);\n");
    for step in 1..=25u32 {
        let _ = writeln!(big_body, "    x = x.wrapping_add({step});");
    }
    big_body.push_str("    if x & 1 == 0 { cyc_even(x & 3) } else { x }\n}\n");
    let src = format!(
        "pub fn leaf_a(x: u32) -> u32 {{ x.wrapping_add(1) }}\n\
         pub fn leaf_b(x: u32) -> u32 {{ x.wrapping_add(2) }}\n\
         pub fn leaf_c(x: u32) -> u32 {{ x.wrapping_add(3) }}\n\
         pub fn leaf_d(x: u32) -> u32 {{ x.wrapping_add(4) }}\n\
         pub fn cyc_even(n: u32) -> u32 {{\n\
             if n == 0 {{ 1 }} else {{ cyc_odd(n.wrapping_sub(1)) }}\n\
         }}\n\
         pub fn cyc_odd(n: u32) -> u32 {{\n\
             if n == 0 {{ 0 }} else {{ cyc_even(n.wrapping_sub(1)) }}\n\
         }}\n\
         {big_body}"
    );
    let max_ast = 350usize;
    let fixture = CaptureFixture::new(&src);
    let out = fixture.cmd(&[
        "--shard-min-bodies=2",
        "--shard-max-bodies=100",
        "--shard-max-ast-nodes=350",
    ]);
    assert!(
        out.status.success(),
        "sharded AST-budget capture failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let rec = receipt(&out);
    assert_eq!(rec["status"], "captured", "{rec}");
    let shards_path = fixture.output.join("capture_shards.json");
    assert_eq!(rec["capture_shards"], shards_path.to_str().unwrap(), "{rec}");

    let manifest: Value =
        serde_json::from_slice(&fs::read(&shards_path).expect("read capture_shards.json"))
            .expect("parse capture_shards.json");
    assert_eq!(manifest["schema_version"], 1);
    assert_eq!(manifest["scope"], "crate");
    assert_eq!(manifest["total_bodies"], 7);
    assert_eq!(manifest["cyclic_sccs"], 1);
    let id_tree_sha = manifest["id_tree_sha256"].as_str().expect("id_tree_sha256");
    assert_eq!(id_tree_sha.len(), 64, "{manifest}");
    assert!(id_tree_sha.bytes().all(|b| b.is_ascii_hexdigit()), "{id_tree_sha}");

    let shards = manifest["shards"].as_array().expect("shards array");
    assert_eq!(rec["shard_count"].as_u64(), Some(shards.len() as u64), "{rec}");
    assert!(
        shards.len() >= 3,
        "AST budget 350 must split 7 bodies despite max_bodies=100: {manifest}"
    );

    // Verify contiguous ranges, SHA-256 digests of emitted Shard_XXX.lean
    // files, non-oversized budget compliance, and oversized SCC isolation.
    let mut expected_def_id = 0u64;
    let mut saw_big_oversized = false;
    let mut saw_non_oversized = false;
    for (expected_idx, shard) in shards.iter().enumerate() {
        assert_eq!(shard["shard_idx"].as_u64(), Some(expected_idx as u64));
        let num_bodies = shard["num_bodies"].as_u64().expect("num_bodies");
        let range = shard["global_def_id_range"].as_array().expect("range");
        assert_eq!(range[0].as_u64(), Some(expected_def_id));
        assert_eq!(range[1].as_u64(), Some(expected_def_id + num_bodies - 1));
        expected_def_id += num_bodies;

        let shard_file = fixture.output.join(format!("Captured/Shard_{expected_idx:03}.lean"));
        let shard_bytes = fs::read(&shard_file).expect("read emitted shard Lean file");
        assert_eq!(
            shard["capture_sha256"].as_str(),
            Some(sha256_hex(&shard_bytes).as_str()),
            "digest mismatch for {}",
            shard_file.display()
        );

        let ast_nodes = shard["ast_nodes"].as_u64().expect("ast_nodes") as usize;
        let oversized = shard["oversized_scc"].as_bool().expect("oversized_scc");
        let ids: Vec<&str> =
            shard["identities"].as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect();
        if ids.contains(&"rust-path-v1::big_fn") {
            assert!(oversized, "big_fn shard must be marked oversized_scc: {shard}");
            assert!(ast_nodes > max_ast, "big_fn ast_nodes={ast_nodes} <= {max_ast}");
            assert_eq!(shard["scc_ids"].as_array().unwrap().len(), 1, "{shard}");
            assert_eq!(num_bodies, 1, "oversized_scc must isolate single SCC: {shard}");
            saw_big_oversized = true;
        } else {
            assert!(!oversized, "unexpected oversized shard: {shard}");
            assert!(ast_nodes <= max_ast, "non-oversized shard exceeded budget: {shard}");
            saw_non_oversized = true;
        }
    }
    assert_eq!(expected_def_id, 7);
    assert!(saw_big_oversized && saw_non_oversized, "{manifest}");

    // Mutual recursion pair `cyc_even` / `cyc_odd` must share one cyclic SCC.
    let cyc_shard = shards
        .iter()
        .find(|s| s["identities"].as_array().unwrap().iter().any(|v| v == "rust-path-v1::cyc_even"))
        .expect("cyc_even shard");
    assert!(
        cyc_shard["identities"].as_array().unwrap().iter().any(|v| v == "rust-path-v1::cyc_odd"),
        "cyc_even and cyc_odd must share one shard: {cyc_shard}"
    );
    assert_eq!(cyc_shard["has_cycle"], true, "{cyc_shard}");
}

#[test]
fn unsharded_verify_shard_plan_and_drift_rejection_matrix() {
    let small_src = "pub fn a(x: u32) -> u32 { x }\npub fn b(x: u32) -> u32 { a(x) }\n";
    let small_flags =
        ["--shard-min-bodies=2", "--shard-max-bodies=20", "--shard-max-ast-nodes=2500"];
    let plan_dir = tempfile::tempdir().expect("create plan tempdir");
    let unsharded_plan = json!({
        "schema_version": 1,
        "sharded": false,
        "scope": "crate",
        "shard_min_bodies": 2,
        "shard_max_bodies": 20,
        "shard_max_ast_nodes": 2500,
        "total_bodies": 2,
        "total_shards": 0,
        "id_tree_sha256": null,
        "shards": [],
    });
    let write_json = |name: &str, val: &Value| {
        let p = plan_dir.path().join(name);
        fs::write(&p, serde_json::to_vec_pretty(val).unwrap()).unwrap();
        p
    };
    let unsharded_path = write_json("unsharded.json", &unsharded_plan);

    // Positive unsharded `--verify-shard-plan` (N <= shard_min_bodies).
    let ok_fixture = CaptureFixture::new(small_src);
    let ok_out = ok_fixture.cmd(&[
        "--shard-min-bodies=2",
        "--shard-max-bodies=20",
        "--shard-max-ast-nodes=2500",
        "--verify-shard-plan",
        unsharded_path.to_str().unwrap(),
    ]);
    assert!(
        ok_out.status.success(),
        "unsharded --verify-shard-plan must succeed:\n{}\n{}",
        String::from_utf8_lossy(&ok_out.stdout),
        String::from_utf8_lossy(&ok_out.stderr),
    );
    let ok_rec = receipt(&ok_out);
    assert_eq!(ok_rec["status"], "captured");
    assert!(ok_rec.get("shard_count").is_none(), "{ok_rec}");
    assert!(ok_rec.get("capture_shards").is_none(), "{ok_rec}");
    assert!(!ok_fixture.output.join("capture_shards.json").exists());
    assert!(!ok_fixture.output.join("Captured").exists());

    // Negative unsharded/malformed/missing/schema checks.
    assert_plan_failure(
        small_src,
        &small_flags,
        &plan_dir.path().join("nonexistent.json"),
        "cannot resolve --verify-shard-plan",
    );

    let malformed_path = plan_dir.path().join("malformed.json");
    fs::write(&malformed_path, b"{not valid json").unwrap();
    assert_plan_failure(small_src, &small_flags, &malformed_path, "invalid shard plan JSON");

    let mut bad_schema = unsharded_plan.clone();
    bad_schema["schema_version"] = json!(99);
    assert_plan_failure(
        small_src,
        &small_flags,
        &write_json("bad_schema.json", &bad_schema),
        "unsupported shard plan schema_version",
    );

    let mut flipped_sharded = unsharded_plan.clone();
    flipped_sharded["sharded"] = json!(true);
    assert_plan_failure(
        small_src,
        &small_flags,
        &write_json("flipped_sharded.json", &flipped_sharded),
        "drifted from captured crate topology",
    );

    let mut drifted_ast_unsharded = unsharded_plan;
    drifted_ast_unsharded["shard_max_ast_nodes"] = json!(2499);
    assert_plan_failure(
        small_src,
        &small_flags,
        &write_json("drifted_ast_unsharded.json", &drifted_ast_unsharded),
        "drifted from captured crate topology",
    );

    // Positive + negative sharded drift checks on a 3-body crate.
    let sharded_src = "\
        pub fn a(x: u32) -> u32 { x }\n\
        pub fn b(x: u32) -> u32 { a(x) }\n\
        pub fn c(x: u32) -> u32 { b(x) }\n";
    let sharded_flags =
        ["--shard-min-bodies=2", "--shard-max-bodies=10", "--shard-max-ast-nodes=2500"];
    let seed_fixture = CaptureFixture::new(sharded_src);
    let seed_out = seed_fixture.cmd(&sharded_flags);
    assert!(seed_out.status.success(), "{seed_out:?}");
    let seed_manifest: Value =
        serde_json::from_slice(&fs::read(seed_fixture.output.join("capture_shards.json")).unwrap())
            .unwrap();
    let valid_sharded_plan = plan_from_manifest(&seed_manifest, 2, 10, 2500);
    let valid_sharded_path = write_json("valid_sharded.json", &valid_sharded_plan);

    // Positive control: unmutated sharded plan must pass `--verify-shard-plan`.
    let sharded_ok_fixture = CaptureFixture::new(sharded_src);
    let mut verify_args = sharded_flags.to_vec();
    verify_args.push("--verify-shard-plan");
    verify_args.push(valid_sharded_path.to_str().unwrap());
    let sharded_ok_out = sharded_ok_fixture.cmd(&verify_args);
    assert!(sharded_ok_out.status.success(), "{sharded_ok_out:?}");
    let sharded_ok_rec = receipt(&sharded_ok_out);
    assert_eq!(sharded_ok_rec["status"], "captured");
    assert_eq!(sharded_ok_rec["shard_count"], seed_manifest["total_shards"]);

    let mut false_sharded = valid_sharded_plan.clone();
    false_sharded["sharded"] = json!(false);
    false_sharded["total_shards"] = json!(0);
    false_sharded["id_tree_sha256"] = Value::Null;
    false_sharded["shards"] = json!([]);
    assert_plan_failure(
        sharded_src,
        &sharded_flags,
        &write_json("false_sharded.json", &false_sharded),
        "drifted from captured crate topology",
    );

    let mut drifted_tree = valid_sharded_plan.clone();
    drifted_tree["id_tree_sha256"] = json!("f".repeat(64));
    assert_plan_failure(
        sharded_src,
        &sharded_flags,
        &write_json("drifted_tree.json", &drifted_tree),
        "drifted from captured crate topology",
    );

    let mut drifted_ast_sharded = valid_sharded_plan;
    drifted_ast_sharded["shard_max_ast_nodes"] = json!(2499);
    assert_plan_failure(
        sharded_src,
        &sharded_flags,
        &write_json("drifted_ast_sharded.json", &drifted_ast_sharded),
        "drifted from captured crate topology",
    );
}
