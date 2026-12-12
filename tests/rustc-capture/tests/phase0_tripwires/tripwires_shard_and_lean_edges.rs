// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use sha2::{Digest, Sha256};

use super::*;

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn decode_lean_identities(lean: &str) -> Vec<String> {
    lean.split("identity := ")
        .skip(1)
        .map(|rest| {
            let chunk = rest.split("isUnsafe :=").next().unwrap_or_default();
            chunk
                .split("(_root_.Char.ofNat ")
                .skip(1)
                .map(|part| {
                    let end = part.find(')').expect("closing Char.ofNat paren");
                    let code: u32 = part[..end].parse().expect("Char.ofNat decimal");
                    char::from_u32(code).expect("valid Unicode scalar")
                })
                .collect()
        })
        .collect()
}

#[test]
fn tripwire_env_isolation_normal_crate_features_and_body_edges() {
    let src = br#"#![no_std]
#![feature(f16)]
fn helper(x: u32) -> u32 { x.wrapping_add(1) }
pub fn entry(x: u32) -> u32 { helper(x) }
"#;

    // Ambient OS env must never fire without explicit `--env` bindings.
    let ambient = CaptureFixture::new(src);
    let ambient_out = ambient
        .command()
        .args(["--select=entry", "--allow-unstable-feature=f16"])
        .env("ANNEAL_PHASE0_TRIPWIRE_SELFTEST", "ITREE-DEMO-000000000001")
        .output()
        .unwrap();
    assert!(ambient_out.status.success(), "{ambient_out:?}");
    let man = ambient.manifest();
    assert_eq!(man["configuration"]["observed_unstable_features"], serde_json::json!(["f16"]));

    // Declared `--env` crate trigger skips when required feature is absent.
    let miss_trip = CaptureFixture::new(src);
    let miss_out = miss_trip
        .command()
        .args([
            "--select=entry",
            "--allow-unstable-feature=f16",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST=ITREE-DEMO_CRATE-000000000001",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST_FEATURE=f128",
        ])
        .output()
        .unwrap();
    assert!(miss_out.status.success(), "{miss_out:?}");

    // Declared `--env` crate trigger filtered by normal-crate feature refuses.
    let crate_trip = CaptureFixture::new(src);
    let crate_out = crate_trip
        .command()
        .args([
            "--select=entry",
            "--allow-unstable-feature=f16",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST=ITREE-DEMO_CRATE-000000000001",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST_FEATURE=f16",
        ])
        .output()
        .unwrap();
    assert_eq!(crate_out.status.code(), Some(1), "{crate_out:?}");
    let crate_fail = parse_status(&crate_out);
    assert_eq!(crate_fail["status"], "unsupported", "{crate_fail}");
    let diag = crate_fail["diagnostics"][0].as_str().unwrap_or_default();
    assert!(diag.contains("[PHASE0_TRIPWIRE:ITREE-DEMO_CRATE-000000000001]"), "{diag}");
    crate_trip.assert_no_capture_artifacts();

    // Per-body AnyBody trigger refuses selected root `entry` before extraction.
    let body_trip = CaptureFixture::new(src);
    let body_out = body_trip
        .command()
        .args([
            "--select=entry",
            "--allow-unstable-feature=f16",
            "--env",
            "ANNEAL_PHASE0_TRIPWIRE_SELFTEST=ITREE-DEMO-000000000001",
        ])
        .output()
        .unwrap();
    assert_eq!(body_out.status.code(), Some(1), "{body_out:?}");
    let body_fail = parse_status(&body_out);
    assert_eq!(body_fail["status"], "unsupported", "{body_fail}");
    let unsup = body_fail["unsupported"].as_array().unwrap();
    assert_eq!(unsup.len(), 1, "{body_fail}");
    assert_eq!(unsup[0]["path"], "entry");
    let reason = unsup[0]["reason"].as_str().unwrap_or_default();
    assert!(reason.contains("[PHASE0_TRIPWIRE:ITREE-DEMO-000000000001]"), "{reason}");
    body_trip.assert_no_capture_artifacts();
}

#[test]
fn sharding_dag_cycles_and_oversized_ast_edges() {
    let mut src = String::from(
        "#![no_std]\n\
         pub fn leaf_a(x: u32) -> u32 { x.wrapping_add(1) }\n\
         pub fn leaf_b(x: u32) -> u32 { x.wrapping_add(2) }\n\
         pub fn mid_1(x: u32) -> u32 { leaf_a(x) }\n\
         pub fn mid_2(x: u32) -> u32 { leaf_a(x).wrapping_add(leaf_b(x)) }\n\
         pub fn top(x: u32) -> u32 { mid_1(x).wrapping_add(mid_2(x)) }\n\
         pub fn self_rec(n: u32) -> u32 {\n\
             if n == 0 { 0 } else { self_rec(n.wrapping_sub(1)) }\n\
         }\n\
         pub fn mut_a(n: u32) -> u32 { if n == 0 { 0 } else { mut_b(n - 1) } }\n\
         pub fn mut_b(n: u32) -> u32 { if n == 0 { 1 } else { mut_a(n - 1) } }\n\
         pub fn big_ast(mut x: u32) -> u32 {\n",
    );
    for i in 1..=22 {
        src.push_str(&format!("    x = x.wrapping_add({i});\n"));
    }
    src.push_str("    x\n}\n");

    // Exact boundary (`total_bodies == shard_min_bodies == 9`) stays unsharded.
    let unsharded = CaptureFixture::new(src.as_bytes());
    let un_out =
        unsharded.command().args(["--scope=crate", "--shard-min-bodies=9"]).output().unwrap();
    assert!(un_out.status.success(), "{un_out:?}");
    let un_status = parse_status(&un_out);
    assert!(un_status.get("shard_count").is_none(), "{un_status}");
    assert!(!unsharded.output.join("capture_shards.json").exists());
    assert!(!unsharded.output.join("Captured").exists());

    // Thresholds pack normal SCCs (<=3 bodies) and split oversized `big_ast`.
    let sharded = CaptureFixture::new(src.as_bytes());
    let sh_args = [
        "--scope=crate",
        "--shard-min-bodies=2",
        "--shard-max-bodies=3",
        "--shard-max-ast-nodes=250",
    ];
    let sh_out = sharded.command().args(sh_args).output().unwrap();
    assert!(sh_out.status.success(), "{sh_out:?}");
    let st = parse_status(&sh_out);
    let manifest: Value =
        serde_json::from_slice(&std::fs::read(sharded.output.join("capture_shards.json")).unwrap())
            .unwrap();
    assert_eq!(manifest["schema_version"], 1);
    assert_eq!(manifest["scope"], "crate");
    assert_eq!(manifest["total_bodies"], 9);
    assert_eq!(manifest["cyclic_sccs"], 2);
    assert_eq!(manifest["is_lean_module"], true);
    assert_eq!(manifest["id_tree_sha256"].as_str().unwrap().len(), 64);
    let shards = manifest["shards"].as_array().unwrap();
    assert_eq!(st["shard_count"].as_u64(), Some(shards.len() as u64));

    let find_shard = |suffix: &str| {
        shards
            .iter()
            .find(|s| {
                s["identities"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|v| v.as_str().unwrap().ends_with(suffix))
            })
            .unwrap()
    };
    let mut_shard = find_shard("::mut_a");
    assert!(
        mut_shard["identities"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str().unwrap().ends_with("::mut_b"))
    );
    assert_eq!(mut_shard["has_cycle"], true);
    assert_eq!(find_shard("::self_rec")["has_cycle"], true);
    let big_shard = find_shard("::big_ast");
    assert_eq!(big_shard["oversized_scc"], true);
    assert_eq!(big_shard["scc_ids"].as_array().unwrap().len(), 1);
    assert_eq!(shards.iter().filter(|s| s["oversized_scc"] == true).count(), 1);
    let bodies = |s: &Value| s["num_bodies"].as_u64().unwrap_or(0);
    let ast = |s: &Value| s["ast_nodes"].as_u64().unwrap_or(0);
    assert!(shards.iter().any(|s| s["oversized_scc"] == false && bodies(s) >= 2));
    assert!(shards.iter().all(|s| s["oversized_scc"] == true || bodies(s) <= 3));
    assert!(shards.iter().all(|s| s["oversized_scc"] == true || ast(s) <= 250));
    assert!(
        find_shard("::leaf_a")["shard_idx"].as_u64() <= find_shard("::top")["shard_idx"].as_u64()
    );

    let root_lean = std::fs::read_to_string(sharded.output.join("Captured.lean")).unwrap();
    let mut expected_cursor = 0usize;
    for (idx, s) in shards.iter().enumerate() {
        assert_eq!(s["shard_idx"].as_u64(), Some(idx as u64));
        let num = s["num_bodies"].as_u64().unwrap() as usize;
        assert_eq!(
            s["global_def_id_range"],
            serde_json::json!([expected_cursor, expected_cursor + num - 1])
        );
        expected_cursor += num;
        for c in s["callee_shards"].as_array().unwrap() {
            assert!(c.as_u64().unwrap() < idx as u64, "{s}");
        }
        let mod_name = s["capture_module"].as_str().unwrap();
        assert!(root_lean.contains(&format!("public import {mod_name}")), "{root_lean}");
        let shard_file = sharded.output.join(format!("Captured/Shard_{idx:03}.lean"));
        let shard_bytes = std::fs::read(&shard_file).unwrap();
        assert_eq!(sha256_hex(&shard_bytes), s["capture_sha256"].as_str().unwrap());
        let shard_src = String::from_utf8(shard_bytes).unwrap();
        assert!(shard_src.contains(&format!("namespace {mod_name}")), "{shard_src}");
        assert!(shard_src.contains("def shard_bodies : _root_.List Trusted.MirAst.Body :="));
    }
    assert_eq!(expected_cursor, 9);
    assert!(root_lean.contains("scope := Trusted.MirAst.VerificationScope.crate"));
    assert!(root_lean.contains("def body_0 : Trusted.MirAst.Body :=\n  Captured.Shard_000.body_0"));
    assert!(root_lean.contains("def body_8 : Trusted.MirAst.Body :="));
}

#[test]
fn shard_plan_verification_and_cli_bounds() {
    let src =
        b"#![no_std]\npub fn leaf(x: u32) -> u32 { x }\npub fn caller(x: u32) -> u32 { leaf(x) }\n";
    for bad_flag in ["--shard-max-bodies=0", "--shard-max-ast-nodes=0"] {
        let fix = CaptureFixture::new(src);
        let out = fix.command().args(["--scope=crate", bad_flag]).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{bad_flag}: {out:?}");
        assert_eq!(parse_status(&out)["status"], "tool_failed");
        fix.assert_no_capture_artifacts();
    }

    let seed = CaptureFixture::new(src);
    let seed_args = ["--scope=crate", "--shard-min-bodies=1", "--shard-max-bodies=1"];
    let seed_out = seed.command().args(seed_args).output().unwrap();
    assert!(seed_out.status.success(), "{seed_out:?}");
    let manifest: Value =
        serde_json::from_slice(&std::fs::read(seed.output.join("capture_shards.json")).unwrap())
            .unwrap();
    let plan_shards: Vec<Value> = manifest["shards"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| {
            serde_json::json!({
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
    let mut plan = serde_json::json!({
        "schema_version": 1,
        "sharded": true,
        "scope": "crate",
        "shard_min_bodies": 1,
        "shard_max_bodies": 1,
        "shard_max_ast_nodes": 2500,
        "total_bodies": 2,
        "total_shards": plan_shards.len(),
        "id_tree_sha256": manifest["id_tree_sha256"],
        "shards": plan_shards,
    });
    let good_plan = seed.directory.path().join("good_plan.json");
    std::fs::write(&good_plan, serde_json::to_vec(&plan).unwrap()).unwrap();
    let ok_fix = CaptureFixture::new(src);
    let ok_out = ok_fix
        .command()
        .args(seed_args)
        .arg("--verify-shard-plan")
        .arg(&good_plan)
        .output()
        .unwrap();
    assert!(ok_out.status.success(), "{ok_out:?}");

    // Drifted topology, wrong schema version, bad JSON, and missing plan fail.
    plan["total_bodies"] = serde_json::json!(1);
    let drift_plan = seed.directory.path().join("drift_plan.json");
    std::fs::write(&drift_plan, serde_json::to_vec(&plan).unwrap()).unwrap();
    plan["schema_version"] = serde_json::json!(99);
    let ver_plan = seed.directory.path().join("ver_plan.json");
    std::fs::write(&ver_plan, serde_json::to_vec(&plan).unwrap()).unwrap();
    let bad_json = seed.directory.path().join("bad_plan.json");
    std::fs::write(&bad_json, "{").unwrap();
    let missing_plan = seed.directory.path().join("no_plan.json");

    for (p, needle) in [
        (&drift_plan, "drifted from captured crate topology"),
        (&ver_plan, "unsupported shard plan schema_version 99"),
        (&bad_json, "invalid shard plan JSON"),
        (&missing_plan, "cannot resolve --verify-shard-plan"),
    ] {
        let bad_fix = CaptureFixture::new(src);
        let bad_out =
            bad_fix.command().args(seed_args).arg("--verify-shard-plan").arg(p).output().unwrap();
        assert_eq!(bad_out.status.code(), Some(1), "{bad_out:?}");
        let fail = parse_status(&bad_out);
        assert_eq!(fail["status"], "tool_failed", "{fail}");
        assert!(fail["diagnostics"][0].as_str().unwrap().contains(needle), "{fail}");
        bad_fix.assert_no_capture_artifacts();
    }
}

#[test]
fn lean_emission_chunking_identity_escaping_and_config_edges() {
    let mut src = String::from("#![no_std]\npub fn branchy_blocks(mut x: u32) -> u32 {\n");
    for i in 0..10 {
        src.push_str(&format!(
            "    if x > {i} {{ x = x.wrapping_add(1); }} else {{ x = x.wrapping_sub(1); }}\n"
        ));
    }
    src.push_str(
        "    x\n}\npub fn very_long_function_identity_past_sixteen_chars(x: u32) -> u32 { x }\n",
    );
    for i in 0..16 {
        src.push_str(&format!("pub fn filler_{i:02}(x: u32) -> u32 {{ x.wrapping_add({i}) }}\n"));
    }

    // 18 bodies (> 16) emit `bodies_chunk_*`, `_blocks_c*`, and flags.
    let fix = CaptureFixture::new(src.as_bytes());
    let out = fix
        .command()
        .args(["--scope=crate", "--shard-min-bodies=25", "--panic=abort", "--overflow-checks"])
        .output()
        .unwrap();
    assert!(out.status.success(), "{out:?}");
    let manifest = fix.manifest();
    let json_ids: Vec<String> = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["identity"].as_str().unwrap().to_owned())
        .collect();
    assert_eq!(json_ids.len(), 18);

    let lean = std::fs::read_to_string(fix.output.join("Captured.lean")).unwrap();
    assert!(lean.starts_with("-- Copyright 2026 The Fuchsia Authors"));
    assert!(lean.contains("module\nprelude\npublic import Trusted.MirAst"));
    assert!(lean.ends_with("end Captured\n\nend\n"));
    assert!(lean.is_ascii());
    for needle in [
        "def bodies_chunk_0 : _root_.List Trusted.MirAst.Body :=",
        "def bodies_chunk_1 : _root_.List Trusted.MirAst.Body :=",
        "_blocks_c0",
        "_blocks_c1",
        "_root_.List.append",
        "Trusted.MirAst.stringAppend",
        "scope := Trusted.MirAst.VerificationScope.crate",
        "panicStrategy := Trusted.MirAst.PanicStrategy.abort",
        "overflowChecks := true",
        "pointerWidthBits := 64",
        "entryDefId := 0",
    ] {
        assert!(lean.contains(needle), "missing `{needle}` in Captured.lean");
    }
    assert_eq!(decode_lean_identities(&lean), json_ids);

    // Single selected body skips chunking and reflects unit/unwind flags.
    let unit_fix = CaptureFixture::new(src.as_bytes());
    let unit_out = unit_fix
        .command()
        .arg("--select=very_long_function_identity_past_sixteen_chars")
        .output()
        .unwrap();
    assert!(unit_out.status.success(), "{unit_out:?}");
    let unit_lean = std::fs::read_to_string(unit_fix.output.join("Captured.lean")).unwrap();
    assert!(unit_lean.contains("bodies := [body_0]"));
    assert!(unit_lean.contains("scope := Trusted.MirAst.VerificationScope.unit"));
    assert!(unit_lean.contains("panicStrategy := Trusted.MirAst.PanicStrategy.unwind"));
    assert!(unit_lean.contains("overflowChecks := false"));
}
