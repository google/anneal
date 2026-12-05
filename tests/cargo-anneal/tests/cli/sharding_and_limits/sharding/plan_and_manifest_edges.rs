// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    fs,
    os::unix::fs::{PermissionsExt as _, symlink},
    path::PathBuf,
    process::Output,
};

use serde_json::{Value, json};

use super::*;

const EMPTY_SHA256: &str = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";

fn id_tree_digest_for_n(num_shards: usize) -> &'static str {
    match num_shards {
        2 => "b749b457c3e334f1a472bc984ef3bdc57d465c987c86f6d1d4774f141ca58663",
        3 => "08d4ae333aaad0d5c5dc6e84b5aa0d20aecabf9d24531a90587bffa3757181ae",
        6 => "750fd903554c5074c42b738d7846e234be032a6a557855a2cf5a7be9e3eb1a32",
        _ => panic!("unexpected shard count {num_shards}"),
    }
}

struct StubWorkspace {
    dir: tempfile::TempDir,
    shards_path: PathBuf,
}

impl StubWorkspace {
    fn new(body_count: usize, manifest: Option<&Value>) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let shards_path = root.join("capture_shards.json");
        fs::create_dir_all(root.join("sysroot")).unwrap();
        fs::write(root.join("lib.rs"), b"pub fn f() {}\n").unwrap();
        let req_json = json!({
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": "lib.rs",
                "crate_name": "demo",
                "source_files": ["lib.rs"],
            },
            "scope": { "kind": "crate" },
            "proof": { "source_root": ".", "sources": [] },
        });
        fs::write(root.join("request.json"), serde_json::to_vec(&req_json).unwrap()).unwrap();

        let bodies = vec![json!({}); body_count];
        let capture_payload = json!({
            "schema_version": 5,
            "compiler": { "commit": "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1" },
            "configuration": {
                "crate_root": "lib.rs",
                "crate_name": "demo",
                "crate_type": "lib",
                "panic": "unwind",
                "overflow_checks": false,
                "target": "x86_64-unknown-linux-gnu",
                "edition": "2024",
                "cfg": [],
                "env": {},
            },
            "source_files": [],
            "census": [],
            "selected": [],
            "program": { "scope": { "kind": "crate" }, "bodies": bodies },
        });
        let shard_emit = if let Some(m) = manifest {
            fs::write(&shards_path, serde_json::to_vec(m).unwrap()).unwrap();
            let touches = (0..body_count)
                .map(|i| format!("printf '' > \"$out_dir/Captured/Shard_{i:03}.lean\""))
                .collect::<Vec<_>>()
                .join("\n");
            format!(
                "cp {} \"$out_dir/capture_shards.json\"\nmkdir -p \"$out_dir/Captured\"\n\
                 {touches}\n",
                ps(&shards_path),
            )
        } else {
            String::new()
        };
        let script = format!(
            "#!/bin/sh\nset -eu\nout_dir=''\nwhile [ \"$#\" -gt 0 ]; do\n\
             if [ \"$1\" = '--out-dir' ]; then shift; out_dir=\"$1\"; fi\nshift\ndone\n\
             mkdir -p \"$out_dir\"\n\
             cat > \"$out_dir/capture.json\" <<'JSON'\n{}\nJSON\n\
             {shard_emit}printf '{{\"status\":\"captured\"}}\\n'\n",
            serde_json::to_string(&capture_payload).unwrap(),
        );
        let cap = root.join("fake-capture");
        fs::write(&cap, script).unwrap();
        fs::set_permissions(&cap, fs::Permissions::from_mode(0o755)).unwrap();
        Self { dir, shards_path }
    }

    fn run(&self, route: Route, extra: &[&str]) -> Output {
        let base = ["shard-plan", "--request", "request.json", "--capture", "fake-capture"];
        command(route, self.dir.path())
            .args(base)
            .args(["--sysroot", "sysroot"])
            .args(extra)
            .output()
            .expect("execute shard-plan")
    }

    fn write_manifest(&self, manifest: &Value) {
        fs::write(&self.shards_path, serde_json::to_vec(manifest).unwrap()).unwrap();
    }
}

fn build_n_shard_manifest(num_shards: usize) -> Value {
    let shards: Vec<Value> = (0..num_shards)
        .map(|idx| {
            let callees: Vec<usize> = if idx == 0 { Vec::new() } else { vec![0] };
            json!({
                "shard_idx": idx,
                "capture_module": format!("Captured.Shard_{idx:03}"),
                "proof_module": format!("Proof.Shard_{idx:03}"),
                "capture_sha256": EMPTY_SHA256,
                "num_bodies": 1,
                "ast_nodes": 10,
                "has_cycle": false,
                "oversized_scc": false,
                "scc_ids": [idx],
                "callee_shards": callees,
                "global_def_id_range": [idx, idx],
                "identities": [format!("id_{idx}")],
            })
        })
        .collect();
    json!({
        "schema_version": 1,
        "scope": "crate",
        "total_bodies": num_shards,
        "total_sccs": num_shards,
        "cyclic_sccs": 0,
        "total_shards": num_shards,
        "is_lean_module": true,
        "id_tree_sha256": id_tree_digest_for_n(num_shards),
        "shards": shards,
    })
}

#[test]
fn shard_plan_round_trip_stdout_min_zero_and_symlink_write_guard() {
    let ws = StubWorkspace::new(2, Some(&build_n_shard_manifest(2)));
    let root = ws.dir.path();

    // Sharded `--write` produces pretty trailing-newline JSON and `--check`
    // passes; `--shard-min-bodies 0` is admitted cleanly.
    let sharded_path = root.join("sharded-plan.json");
    let write_sharded =
        ws.run(Route::Direct, &["--shard-min-bodies", "0", "--write", ps(&sharded_path)]);
    assert_result(&write_sharded, 0, "\"sharded\": true", "wrote shard plan");
    let raw_sharded = fs::read_to_string(&sharded_path).unwrap();
    assert!(raw_sharded.ends_with('\n'), "written shard plan must end with newline");
    let parsed: Value = serde_json::from_str(&raw_sharded).unwrap();
    assert_eq!(parsed["schema_version"], 1, "{parsed}");
    assert_eq!(parsed["sharded"], true, "{parsed}");
    assert_eq!(parsed["shard_min_bodies"], 0, "{parsed}");
    assert_eq!(parsed["total_shards"], 2, "{parsed}");
    assert!(parsed["id_tree_sha256"].is_string(), "{parsed}");
    assert_eq!(parsed["shards"][1]["callee_shards"], json!([0]), "{parsed}");

    let check_sharded =
        ws.run(Route::Cargo, &["--shard-min-bodies", "0", "--check", ps(&sharded_path)]);
    assert_result(&check_sharded, 0, "\"total_shards\": 2", "");
    let stdout_sharded = ws.run(Route::Direct, &["--shard-min-bodies", "1"]);
    assert_result(&stdout_sharded, 0, "\"sharded\": true", "");
    let stdout_parsed: Value = serde_json::from_slice(&stdout_sharded.stdout).unwrap();
    assert_eq!(stdout_parsed["total_shards"], 2, "{stdout_parsed}");

    // Unsharded `--write` -> `--check` and `--write` symlink refusal.
    let ws_u = StubWorkspace::new(2, None);
    let unsharded_path = ws_u.dir.path().join("unsharded-plan.json");
    let write_u =
        ws_u.run(Route::Direct, &["--shard-min-bodies", "10", "--write", ps(&unsharded_path)]);
    assert_result(&write_u, 0, "\"sharded\": false", "wrote shard plan");
    let unsharded: Value = serde_json::from_slice(&fs::read(&unsharded_path).unwrap()).unwrap();
    assert_eq!(unsharded["total_shards"], 0, "{unsharded}");
    assert!(unsharded["id_tree_sha256"].is_null(), "{unsharded}");
    assert_eq!(unsharded["shards"], json!([]), "{unsharded}");
    let check_u =
        ws_u.run(Route::Direct, &["--shard-min-bodies", "10", "--check", ps(&unsharded_path)]);
    assert_result(&check_u, 0, "\"sharded\": false", "");

    let target_keep = root.join("target_keep.json");
    let sym_write = root.join("sym_plan.json");
    fs::write(&target_keep, b"preserve-target\n").unwrap();
    symlink(&target_keep, &sym_write).unwrap();
    let sym_out = ws_u.run(Route::Direct, &["--shard-min-bodies", "10", "--write", ps(&sym_write)]);
    assert_result(&sym_out, 2, "", "not a regular file");
    assert_eq!(fs::read(&target_keep).unwrap(), b"preserve-target\n");
}

#[test]
fn compare_shard_plan_detects_shard_drift_extra_shards_params_and_cap() {
    let ws = StubWorkspace::new(2, Some(&build_n_shard_manifest(2)));
    let root = ws.dir.path();
    let plan_path = root.join("plan_2.json");
    assert_result(
        &ws.run(Route::Direct, &["--shard-min-bodies", "1", "--write", ps(&plan_path)]),
        0,
        "",
        "",
    );
    let base_plan: Value = serde_json::from_slice(&fs::read(&plan_path).unwrap()).unwrap();

    let check_plan = root.join("check_plan.json");
    let run_mismatch = |candidate: &Value, needle: &str| {
        fs::write(&check_plan, serde_json::to_vec(candidate).unwrap()).unwrap();
        let out = ws.run(Route::Direct, &["--shard-min-bodies", "1", "--check", ps(&check_plan)]);
        assert_result(&out, 1, "", needle);
    };

    // Per-shard entry field drift and missing/extra shard detection.
    for (idx, field, val) in [
        (0, "identities", json!(["drifted_id"])),
        (1, "callee_shards", json!([])),
        (0, "has_cycle", json!(true)),
        (0, "oversized_scc", json!(true)),
        (0, "global_def_id_range", json!([0, 99])),
        (0, "proof_module", json!("Proof.Other")),
    ] {
        let mut drifted = base_plan.clone();
        drifted["shards"][idx][field] = val;
        run_mismatch(&drifted, "drifted");
    }

    let mut fewer_shards = base_plan.clone();
    fewer_shards["shards"] = json!([base_plan["shards"][0].clone()]);
    fewer_shards["total_shards"] = json!(1);
    run_mismatch(&fewer_shards, "extra shard 1");

    let mut extra_expected = base_plan.clone();
    extra_expected["shards"].as_array_mut().unwrap().push(base_plan["shards"][0].clone());
    run_mismatch(&extra_expected, "missing shard 2");

    // Top-level field drift and unsupported schema_version.
    for (field, val, needle) in [
        ("schema_version", json!(99), "unsupported shard-plan schema_version 99"),
        ("sharded", json!(false), "sharded:"),
        ("scope", json!("crate(other)"), "scope:"),
        ("total_bodies", json!(99), "total_bodies:"),
        ("id_tree_sha256", json!("f".repeat(64)), "id_tree_sha256:"),
        ("shard_min_bodies", json!(99), "sharding configuration parameters differ"),
        ("shard_max_bodies", json!(99), "sharding configuration parameters differ"),
        ("shard_max_ast_nodes", json!(99), "sharding configuration parameters differ"),
    ] {
        let mut bad = base_plan.clone();
        bad[field] = val;
        run_mismatch(&bad, needle);
    }

    // `#[serde(deny_unknown_fields)]` on `ShardPlan` and `ShardPlanEntry`.
    for add_entry in [false, true] {
        let mut bad = base_plan.clone();
        if add_entry {
            bad["shards"][0]["unknown_entry_key"] = json!(1);
        } else {
            bad["unknown_top_key"] = json!(1);
        }
        run_mismatch(&bad, "invalid shard plan");
    }

    // Multi-shard diff reporting stops after 5 shard mismatches.
    let ws6 = StubWorkspace::new(6, Some(&build_n_shard_manifest(6)));
    let plan6_path = ws6.dir.path().join("plan_6.json");
    assert_result(
        &ws6.run(Route::Direct, &["--shard-min-bodies", "1", "--write", ps(&plan6_path)]),
        0,
        "",
        "",
    );
    let mut drifted6: Value = serde_json::from_slice(&fs::read(&plan6_path).unwrap()).unwrap();
    for idx in 0..6 {
        drifted6["shards"][idx]["identities"] = json!([format!("changed_{idx}")]);
    }
    fs::write(&plan6_path, serde_json::to_vec(&drifted6).unwrap()).unwrap();
    let cap_out = ws6.run(Route::Direct, &["--shard-min-bodies", "1", "--check", ps(&plan6_path)]);
    assert_result(&cap_out, 1, "", "shard 4");
    let cap_stderr = String::from_utf8_lossy(&cap_out.stderr);
    assert!(!cap_stderr.contains("shard 5"), "expected 5-diff cap truncation, got:\n{cap_stderr}");
}

#[test]
fn parse_and_validate_capture_shards_covers_cyclic_oversized_scc_and_unknown_fields() {
    let base3 = build_n_shard_manifest(3);
    let ws = StubWorkspace::new(3, Some(&base3));

    // Positive controls: `oversized_scc: true` on 1 SCC and valid cyclic SCC.
    for mut_fn in [
        (|m: &mut Value| m["shards"][0]["oversized_scc"] = json!(true)) as fn(&mut Value),
        (|m: &mut Value| {
            m["cyclic_sccs"] = json!(1);
            m["shards"][0]["has_cycle"] = json!(true);
        }) as fn(&mut Value),
    ] {
        let mut ok = base3.clone();
        mut_fn(&mut ok);
        ws.write_manifest(&ok);
        let out = ws.run(Route::Direct, &["--shard-min-bodies", "1"]);
        assert_result(&out, 0, "\"sharded\": true", "");
    }

    type Mutator = fn(&mut Value);
    let neg_cases: [(&str, Mutator); 12] = [
        ("invalid total_sccs 0", |m| m["total_sccs"] = json!(0)),
        ("total_bodies 0 disagrees with capture.json body count", |m| m["total_bodies"] = json!(0)),
        ("total_shards 0 disagrees with shards array length", |m| m["total_shards"] = json!(0)),
        ("marks oversized_scc with 2 SCCs (expected 1)", |m| {
            m["shards"][0]["num_bodies"] = json!(2);
            m["shards"][0]["identities"] = json!(["a", "b"]);
            m["shards"][0]["global_def_id_range"] = json!([0, 1]);
            m["shards"][0]["oversized_scc"] = json!(true);
            m["shards"][0]["scc_ids"] = json!([0, 1]);
        }),
        ("duplicates scc_id 0", |m| m["shards"][2]["scc_ids"] = json!([0])),
        ("shards omit scc_id 2", |m| {
            let mut s1 = m["shards"][1].clone();
            s1["global_def_id_range"] = json!([2, 2]);
            m["total_shards"] = json!(2);
            m["shards"] = json!([m["shards"][0].clone(), s1]);
            m["shards"][0]["num_bodies"] = json!(2);
            m["shards"][0]["identities"] = json!(["a", "b"]);
            m["shards"][0]["global_def_id_range"] = json!([0, 1]);
        }),
        ("invalid scc_ids count 2 for 1 bodies", |m| m["shards"][0]["scc_ids"] = json!([0, 1])),
        ("inconsistent with cyclic shard capacities", |m| {
            m["cyclic_sccs"] = json!(0);
            m["shards"][0]["has_cycle"] = json!(true);
        }),
        ("inconsistent with cyclic shard capacities", |m| {
            m["cyclic_sccs"] = json!(2);
            m["shards"][0]["has_cycle"] = json!(true);
        }),
        ("unsorted/duplicate callee_shards", |m| m["shards"][2]["callee_shards"] = json!([1, 0])),
        ("invalid capture_shards.json", |m| m["unexpected_top_field"] = json!(1)),
        ("invalid capture_shards.json", |m| m["shards"][0]["unexpected_entry_field"] = json!(true)),
    ];

    for (needle, mutate) in neg_cases {
        let mut bad = base3.clone();
        mutate(&mut bad);
        ws.write_manifest(&bad);
        let out = ws.run(Route::Direct, &["--shard-min-bodies", "1"]);
        assert_result(&out, 2, "", needle);
    }
}
