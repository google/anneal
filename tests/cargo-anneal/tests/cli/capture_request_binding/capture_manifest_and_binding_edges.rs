// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#[cfg(unix)]
mod unix_capture_edges {
    use std::{
        fs,
        os::unix::fs::{PermissionsExt, symlink},
        path::Path,
    };

    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};

    use super::super::*;

    const PINNED_COMMIT: &str = "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1";
    const RUSTC_BASE: &str =
        "rustc lib.rs --crate-name demo --spec-file Spec=Spec.lean --proof-file Proof=Proof.lean";

    struct Harness(tempfile::TempDir);

    impl Harness {
        fn new() -> Self {
            let dir = tempfile::tempdir().expect("tempdir");
            let p = dir.path();
            fs::create_dir(p.join("sys")).expect("create sysroot");
            fs::write(p.join("lib.rs"), "pub fn id() -> u64 { 0 }\n").expect("write lib.rs");
            fs::write(p.join("Spec.lean"), "").expect("write Spec.lean");
            fs::write(p.join("Proof.lean"), "").expect("write Proof.lean");

            // Fake capture copies staged JSON and shard files into `--out-dir`,
            // honoring symlink and directory flags for filesystem checks.
            let cap_sh = format!(
                "#!/bin/sh\n\
                 set -eu\n\
                 printf '%s\\n' \"$@\" > {0}/args\n\
                 out=''\n\
                 while [ \"$#\" -gt 0 ]; do\n\
                   if [ \"$1\" = '--out-dir' ]; then shift; out=\"$1\"; fi\n\
                   shift\n\
                 done\n\
                 mkdir -p \"$out\"\n\
                 [ -e {0}/cap.json ] && cp {0}/cap.json \"$out/capture.json\"\n\
                 if [ -e {0}/shards_symlink ]; then\n\
                   ln -s {0}/shards.json \"$out/capture_shards.json\"\n\
                 elif [ -e {0}/shards.json ]; then\n\
                   cp {0}/shards.json \"$out/capture_shards.json\"\n\
                 fi\n\
                 if [ -d {0}/shards_tree ]; then\n\
                   mkdir -p \"$out/Captured\"\n\
                   for f in {0}/shards_tree/*; do\n\
                     [ -e \"$f\" ] || [ -L \"$f\" ] || continue\n\
                     cp -P \"$f\" \"$out/Captured/\"\n\
                   done\n\
                 fi\n\
                 if [ -d {0}/shard0_dir ]; then\n\
                   mkdir -p \"$out/Captured/Shard_000.lean\"\n\
                 fi\n\
                 printf '{{\"status\":\"captured\"}}\\n'\n",
                p.display()
            );
            let lean_sh = format!("#!/bin/sh\n: > {}/lean.ran\nexit 1\n", p.display());
            for (name, body) in [("cap", cap_sh), ("lean", lean_sh)] {
                fs::write(p.join(name), body).expect("write script");
                fs::set_permissions(p.join(name), fs::Permissions::from_mode(0o755))
                    .expect("chmod script");
            }
            Self(dir)
        }

        fn path(&self) -> &Path {
            self.0.path()
        }

        fn reset(&self) {
            let p = self.path();
            for f in ["cap.json", "shards.json", "shards_symlink", "lean.ran"] {
                let _ = fs::remove_file(p.join(f));
            }
            for d in ["shards_tree", "shard0_dir"] {
                let _ = fs::remove_dir_all(p.join(d));
            }
        }

        fn run(&self, route: Route, extra_verify: &[&str], rustc_args: &[&str]) -> Value {
            let p = self.path();
            let pre = format!(
                "verify --format json --capture {0}/cap --sysroot {0}/sys --lean {0}/lean",
                p.display()
            );
            let mut cmd = command(route, p);
            cmd.args(pre.split_whitespace()).args(extra_verify).args(rustc_args);
            let out = cmd.output().expect("run cargo-anneal");
            assert_eq!(out.status.code(), Some(2), "{out:?}");
            serde_json::from_slice(&out.stdout).expect("parse receipt")
        }

        fn err(&self, verify_args: &[&str], rustc_extra: &[&str], needle: &str) {
            let args: Vec<&str> =
                RUSTC_BASE.split_whitespace().chain(rustc_extra.iter().copied()).collect();
            let rec = self.run(Route::Direct, verify_args, &args);
            assert_eq!(rec["status"].as_str(), Some("tool_failed"), "{rec}");
            assert_eq!(rec["phase"].as_str(), Some("capture"), "{rec}");
            let detail = rec["detail"].as_str().unwrap_or("");
            assert!(detail.contains(needle), "expected {needle:?} in {rec}");
            assert!(!self.path().join("lean.ran").exists(), "lean must not run");
        }
    }

    fn base_cap(bodies: usize, cfg_patch: Value, src_files: Value) -> Value {
        let mut cfg = json!({
            "crate_root": "lib.rs", "crate_name": "demo", "crate_type": "lib",
            "panic": "unwind", "overflow_checks": false,
            "target": "x86_64-unknown-linux-gnu", "edition": "2024", "cfg": [], "env": {}
        });
        if let (Some(dst), Some(src)) = (cfg.as_object_mut(), cfg_patch.as_object()) {
            for (k, v) in src {
                dst.insert(k.clone(), v.clone());
            }
        }
        let scope = json!({"kind": "crate"});
        let bs = vec![json!({}); bodies];
        json!({
            "schema_version": 5, "compiler": {"commit": PINNED_COMMIT}, "configuration": cfg,
            "source_files": src_files, "census": [], "selected": [],
            "program": {"mir_profile_version": 1, "scope": scope, "bodies": bs}
        })
    }

    fn mk_shard(idx: usize, sha: &str, sccs: &[usize], range: [usize; 2], ids: &[&str]) -> Value {
        json!({
            "shard_idx": idx,
            "capture_module": format!("Captured.Shard_{idx:03}"),
            "proof_module": format!("Proof.Shard_{idx:03}"),
            "capture_sha256": sha,
            "num_bodies": ids.len(),
            "ast_nodes": 10,
            "has_cycle": false,
            "oversized_scc": false,
            "scc_ids": sccs,
            "callee_shards": [],
            "global_def_id_range": range,
            "identities": ids
        })
    }

    fn mk_manifest(bodies: usize, sccs: usize, shards: Vec<Value>) -> Value {
        json!({
            "schema_version": 1, "scope": "crate", "total_bodies": bodies,
            "total_sccs": sccs, "cyclic_sccs": 0, "total_shards": shards.len(),
            "is_lean_module": true, "id_tree_sha256": "0".repeat(64), "shards": shards
        })
    }

    fn sha256_hex(bytes: &[u8]) -> String {
        format!("{:x}", Sha256::digest(bytes))
    }

    #[test]
    fn capture_receipt_header_mir_profile_and_config_binding_edges() {
        let h = Harness::new();

        // Malformed JSON, higher schema version, missing compiler commit, and
        // valid header with missing body fields fail cleanly in `capture`.
        let raw_cases = [
            (b"{bad".to_vec(), "key must be a string"),
            (
                serde_json::to_vec(
                    &json!({"schema_version": 6, "compiler": {"commit": PINNED_COMMIT}}),
                )
                .unwrap(),
                "unexpected capture schema or compiler",
            ),
            (
                serde_json::to_vec(&json!({"schema_version": 5})).unwrap(),
                "unexpected capture schema or compiler",
            ),
            (
                serde_json::to_vec(
                    &json!({"schema_version": 5, "compiler": {"commit": PINNED_COMMIT}}),
                )
                .unwrap(),
                "missing field `configuration`",
            ),
        ];
        for (raw, needle) in raw_cases {
            h.reset();
            fs::write(h.path().join("cap.json"), raw).unwrap();
            h.err(&[], &[], needle);
        }

        // `mir_profile_version == 0` is rejected; `2` passes capture checks.
        h.reset();
        let mut mir0 = base_cap(0, json!({}), json!([]));
        mir0["program"]["mir_profile_version"] = 0.into();
        fs::write(h.path().join("cap.json"), serde_json::to_vec(&mir0).unwrap()).unwrap();
        h.err(&[], &[], "unsupported captured MIR profile version 0");

        h.reset();
        let mut mir2 = base_cap(0, json!({}), json!([]));
        mir2["program"]["mir_profile_version"] = 2.into();
        fs::write(h.path().join("cap.json"), serde_json::to_vec(&mir2).unwrap()).unwrap();
        let rustc_args: Vec<&str> = RUSTC_BASE.split_whitespace().collect();
        let r2 = h.run(Route::Direct, &[], &rustc_args);
        assert!(
            !r2["detail"].as_str().unwrap_or("").contains("MIR profile version"),
            "mir_profile_version 2 must pass profile gate: {r2}"
        );

        // Non-string `crate_root`, joined `--cfg`/`--env` leading-dash
        // bindings, `stdlib_crate` mismatch, and uppercase `source_files` hex.
        let diff = "capture differs from the requested compilation or scope";
        h.reset();
        let non_str = base_cap(0, json!({"crate_root": 123}), json!([]));
        fs::write(h.path().join("cap.json"), serde_json::to_vec(&non_str).unwrap()).unwrap();
        h.err(&[], &[], diff);

        h.reset();
        let env_bad = base_cap(
            0,
            json!({"cfg": ["foo"], "env": {"-DASH": "1", "K": "V", "EXTRA": "x"}}),
            json!([]),
        );
        fs::write(h.path().join("cap.json"), serde_json::to_vec(&env_bad).unwrap()).unwrap();
        h.err(&[], &["--cfg", "foo", "--env", "K=V", "--env=-DASH=1"], diff);
        let args_txt = fs::read_to_string(h.path().join("args")).expect("read args");
        assert!(args_txt.lines().any(|l| l == "--cfg=foo"), "{args_txt}");
        assert!(args_txt.lines().any(|l| l == "--env=-DASH=1"), "{args_txt}");

        h.reset();
        let mut std_bad =
            base_cap(0, json!({"crate_name": "core", "stdlib_crate": "alloc"}), json!([]));
        std_bad["program"]["scope"] = json!({"kind": "selected_unit", "roots": ["id"]});
        fs::write(h.path().join("cap.json"), serde_json::to_vec(&std_bad).unwrap()).unwrap();
        let std_cmd = "rustc lib.rs --crate-name core --stdlib-crate core --select id \
                       --spec-file Spec=Spec.lean --proof-file Proof=Proof.lean";
        let std_args: Vec<&str> = std_cmd.split_whitespace().collect();
        let rec = h.run(Route::Cargo, &[], &std_args);
        assert!(rec["detail"].as_str().unwrap_or("").contains(diff), "{rec}");

        h.reset();
        let upper = sha256_hex(&fs::read(h.path().join("lib.rs")).unwrap()).to_ascii_uppercase();
        let src_bad = base_cap(0, json!({}), json!([{"path": "lib.rs", "sha256": upper}]));
        fs::write(h.path().join("cap.json"), serde_json::to_vec(&src_bad).unwrap()).unwrap();
        h.err(&[], &[], "compiler read different source bytes");
    }

    #[test]
    fn capture_shards_missing_and_non_regular_filesystem_edges() {
        let h = Harness::new();
        let cap1 = serde_json::to_vec(&base_cap(1, json!({}), json!([]))).unwrap();
        let sha = sha256_hex(b"-- empty shard\n");
        let one = mk_manifest(1, 1, vec![mk_shard(0, &sha, &[0], [0, 0], &["demo::a"])]);
        let one_bytes = serde_json::to_vec(&one).unwrap();

        // Missing `capture_shards.json` when `bodies > --shard-min-bodies`,
        // boundary `bodies == --shard-min-bodies`, and symlinked shards.
        h.reset();
        fs::write(h.path().join("cap.json"), &cap1).unwrap();
        h.err(&["--shard-min-bodies", "0"], &[], "without capture_shards.json");

        h.reset();
        fs::write(h.path().join("cap.json"), &cap1).unwrap();
        fs::write(h.path().join("shards.json"), &one_bytes).unwrap();
        h.err(&["--shard-min-bodies", "1"], &[], "emitted for 1 bodies (<= --shard-min-bodies=1)");

        h.reset();
        fs::write(h.path().join("cap.json"), &cap1).unwrap();
        fs::write(h.path().join("shards.json"), &one_bytes).unwrap();
        fs::write(h.path().join("shards_symlink"), b"").unwrap();
        h.err(&["--shard-min-bodies", "0"], &[], "capture_shards.json must be a regular file");

        // Symlinked or directory `Captured/Shard_000.lean` fails closed.
        h.reset();
        fs::write(h.path().join("cap.json"), &cap1).unwrap();
        fs::write(h.path().join("shards.json"), &one_bytes).unwrap();
        fs::create_dir(h.path().join("shards_tree")).unwrap();
        symlink(h.path().join("lib.rs"), h.path().join("shards_tree/Shard_000.lean")).unwrap();
        h.err(&["--shard-min-bodies", "0"], &[], "Shard_000.lean must be a regular file");

        h.reset();
        fs::write(h.path().join("cap.json"), &cap1).unwrap();
        fs::write(h.path().join("shards.json"), &one_bytes).unwrap();
        fs::create_dir(h.path().join("shard0_dir")).unwrap();
        h.err(&["--shard-min-bodies", "0"], &[], "Shard_000.lean must be a regular file");
    }

    #[test]
    fn capture_shards_uncovered_manifest_and_id_tree_edges() {
        let h = Harness::new();
        let z = "0".repeat(64);
        let run_shard_case = |cap_n: usize, m: Value, needle: &str| {
            h.reset();
            fs::write(
                h.path().join("cap.json"),
                serde_json::to_vec(&base_cap(cap_n, json!({}), json!([]))).unwrap(),
            )
            .unwrap();
            fs::write(h.path().join("shards.json"), serde_json::to_vec(&m).unwrap()).unwrap();
            h.err(&["--shard-min-bodies", "0"], &[], needle);
        };

        // `total_bodies == 0`, `total_shards == 0`, `total_sccs == 0`, bad hex,
        // `scc_ids > num_bodies`, `oversized_scc` count, omitted SCC, cyclic
        // capacity underflow, body count underflow, and descending callees.
        let s0_2 = mk_shard(0, &z, &[0, 1], [0, 1], &["demo::a", "demo::b"]);
        let mut s_ov = s0_2.clone();
        s_ov["oversized_scc"] = true.into();
        let mut s_cyc = s0_2.clone();
        s_cyc["has_cycle"] = true.into();
        let mut m_bad_hex = mk_manifest(2, 2, vec![s0_2.clone()]);
        m_bad_hex["id_tree_sha256"] = "g".repeat(64).into();
        let mut s2_desc = mk_shard(2, &z, &[2], [2, 2], &["demo::c"]);
        s2_desc["callee_shards"] = json!([1, 0]);

        run_shard_case(
            0,
            mk_manifest(0, 1, vec![]),
            "total_bodies 0 disagrees with capture.json body count 0",
        );
        run_shard_case(2, mk_manifest(2, 2, vec![]), "total_shards 0 disagrees");
        run_shard_case(2, mk_manifest(2, 0, vec![s0_2.clone()]), "invalid total_sccs 0");
        run_shard_case(2, m_bad_hex, "invalid id_tree_sha256");
        run_shard_case(
            2,
            mk_manifest(
                2,
                2,
                vec![
                    mk_shard(0, &z, &[0, 1], [0, 0], &["demo::a"]),
                    mk_shard(1, &z, &[1], [1, 1], &["demo::b"]),
                ],
            ),
            "has invalid scc_ids count 2 for 1 bodies",
        );
        run_shard_case(2, mk_manifest(2, 2, vec![s_ov]), "marks oversized_scc with 2 SCCs");
        run_shard_case(
            2,
            mk_manifest(2, 2, vec![mk_shard(0, &z, &[0], [0, 1], &["demo::a", "demo::b"])]),
            "shards omit scc_id 1 of total_sccs 2",
        );
        run_shard_case(2, mk_manifest(2, 2, vec![s_cyc]), "cyclic shard capacities [1..=2]");
        run_shard_case(
            2,
            mk_manifest(2, 1, vec![mk_shard(0, &z, &[0], [0, 0], &["demo::a"])]),
            "shards cover 1 bodies != total_bodies 2",
        );
        run_shard_case(
            3,
            mk_manifest(
                3,
                3,
                vec![
                    mk_shard(0, &z, &[0], [0, 0], &["demo::a"]),
                    mk_shard(1, &z, &[1], [1, 1], &["demo::b"]),
                    s2_desc,
                ],
            ),
            "unsorted/duplicate callee_shards",
        );

        // Duplicate identities across valid on-disk shards fail in IdTree.
        let (b0, b1) = (b"-- shard 0\n", b"-- shard 1\n");
        let (sha0, sha1) = (sha256_hex(b0), sha256_hex(b1));
        h.reset();
        fs::write(
            h.path().join("cap.json"),
            serde_json::to_vec(&base_cap(2, json!({}), json!([]))).unwrap(),
        )
        .unwrap();
        fs::create_dir(h.path().join("shards_tree")).unwrap();
        fs::write(h.path().join("shards_tree/Shard_000.lean"), b0).unwrap();
        fs::write(h.path().join("shards_tree/Shard_001.lean"), b1).unwrap();
        let dup_m = mk_manifest(
            2,
            2,
            vec![
                mk_shard(0, &sha0, &[0], [0, 0], &["demo::dup"]),
                mk_shard(1, &sha1, &[1], [1, 1], &["demo::dup"]),
            ],
        );
        fs::write(h.path().join("shards.json"), serde_json::to_vec(&dup_m).unwrap()).unwrap();
        h.err(
            &["--shard-min-bodies", "0"],
            &[],
            "duplicate UTF-8 byte sequences in ByteDecisionTree::build",
        );
    }
}
