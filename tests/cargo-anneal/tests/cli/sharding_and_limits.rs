// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sharding guards, the inspector output bound, and heartbeat limits.

#[path = "sharding_and_limits/heartbeat.rs"]
mod heartbeat;
#[path = "sharding_and_limits/limits.rs"]
mod limits;
#[path = "sharding_and_limits/sharding.rs"]
mod sharding;

use super::*;

#[cfg(unix)]
mod unix_cli_hardening {
    use std::{fs, os::unix::fs::PermissionsExt as _, path::*, process::Output};

    use serde_json::Value;
    use sha2::{Digest as _, Sha256};

    use super::*;

    const COMMIT: &str = "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1";
    const EMPTY_SHA: &str = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855";
    const ID_TREE_2: &str = "dee789f170bddc7c19560cc885bc6ebd5bd13f4e86df1dcb75afda4bee9cfaa1";

    fn hex_sha(bytes: &[u8]) -> String {
        Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
    }

    fn write_exec(path: &Path, body: &str) {
        fs::write(path, body).unwrap();
        let mut p = fs::metadata(path).unwrap().permissions();
        p.set_mode(0o755);
        fs::set_permissions(path, p).unwrap();
    }

    struct Env {
        _tmp: tempfile::TempDir,
        root: PathBuf,
        req: String,
        cap: String,
        sys: String,
        lean: String,
        shards: PathBuf,
        cap_args: PathBuf,
    }

    impl Env {
        fn sp(&self, extra: &[&str]) -> Output {
            let a = ["shard-plan", "--request", &self.req, "--capture", &self.cap];
            let b = ["--sysroot", &self.sys, "--shard-min-bodies", "1"];
            command(Route::Direct, &self.root).args(a).args(b).args(extra).output().unwrap()
        }

        fn vr(&self, extra: &[&str], use_rustc: bool) -> Output {
            let mut c = command(Route::Direct, &self.root);
            c.args(["verify", "--capture", &self.cap, "--sysroot", &self.sys]);
            c.args(["--lean", &self.lean]).args(extra);
            if use_rustc {
                let lib = self.root.join("src/lib.rs").to_string_lossy().into_owned();
                let sp = format!("Spec={}", self.root.join("Spec.lean").display());
                let pf = format!("Proof={}", self.root.join("Proof.lean").display());
                c.args(["rustc", &lib, "--crate-name", "demo"]);
                c.args(["--spec-file", &sp, "--proof-file", &pf]);
            } else {
                c.args(["--request", &self.req]);
            }
            c.output().unwrap()
        }
    }

    fn setup(emit_shards: bool) -> Env {
        let tmp = tempfile::tempdir().unwrap();
        let r = tmp.path().to_path_buf();
        fs::create_dir_all(r.join("src")).unwrap();
        fs::create_dir_all(r.join("sysroot/lib")).unwrap();
        let lib = b"pub fn alpha() -> u32 { 1 }\npub fn beta() -> u32 { alpha() }\n";
        fs::write(r.join("src/lib.rs"), lib).unwrap();
        fs::write(r.join("Spec.lean"), "-- spec\n").unwrap();
        fs::write(r.join("Proof.lean"), "-- proof\n").unwrap();
        let req = r.join("request.json");
        fs::write(&req, r#"{"schema_version":1,"compilation":{"source_root":".","crate_root":"src/lib.rs","crate_name":"demo","source_files":["src/lib.rs"]},"scope":{"kind":"crate"},"proof":{"source_root":".","sources":[{"module":"Spec","path":"Spec.lean","role":"specification"},{"module":"Proof","path":"Proof.lean","role":"proof"}]}}"#).unwrap();
        let cap_json = r.join("cap.json");
        let bodies = if emit_shards { "[{}, {}]" } else { "[{}]" };
        let sha = hex_sha(lib);
        fs::write(&cap_json, format!(r#"{{"schema_version":5,"compiler":{{"commit":"{COMMIT}"}},"configuration":{{"crate_root":"src/lib.rs","crate_name":"demo","crate_type":"lib","panic":"unwind","edition":"2024","target":"x86_64-unknown-linux-gnu","cfg":[],"env":{{}},"opt_level":0,"debug_assertions":false,"overflow_checks":false,"mir_preserve_ub":true,"pointer_bits":64,"endian":"little","declared_source_files":["src/lib.rs"]}},"source_files":[{{"path":"src/lib.rs","sha256":"{sha}"}}],"census":[],"selected":[],"program":{{"scope":{{"kind":"crate"}},"bodies":{bodies}}}}}"#)).unwrap();
        let shards = r.join("shards.json");
        let cap_args = r.join("cap.args");
        let cap = r.join("capture.sh");
        let scp = if emit_shards {
            format!(
                "mkdir -p \"$out/Captured\"\ncp '{}' \"$out/capture_shards.json\"\n: > \"$out/Captured/Shard_000.lean\"\n: > \"$out/Captured/Shard_001.lean\"\n",
                shards.display()
            )
        } else {
            String::new()
        };
        write_exec(
            &cap,
            &format!(
                "#!/bin/sh\nset -eu\nprintf '%s\\n' \"$*\" >> '{}'\nout=''\nwhile [ \"$#\" -gt 0 ]; do\n  case \"$1\" in --out-dir) out=\"$2\"; shift 2;; *) shift;; esac\ndone\nmkdir -p \"$out\"\ncp '{}' \"$out/capture.json\"\n{scp}: > \"$out/Captured.lean\"\n",
                cap_args.display(),
                cap_json.display()
            ),
        );
        let lean = r.join("lean.sh");
        write_exec(&lean, "#!/bin/sh\nexit 0\n");
        Env {
            _tmp: tmp,
            req: req.to_string_lossy().into_owned(),
            cap: cap.to_string_lossy().into_owned(),
            sys: r.join("sysroot").to_string_lossy().into_owned(),
            lean: lean.to_string_lossy().into_owned(),
            root: r,
            shards,
            cap_args,
        }
    }

    fn node(
        i: usize,
        n: usize,
        sccs: &str,
        cal: &str,
        rg: &str,
        ids: &str,
        flags: (bool, bool),
    ) -> String {
        let (c, ov) = flags;
        format!(
            r#"{{"shard_idx":{i},"capture_module":"Captured.Shard_{i:03}","proof_module":"Proof.Shard_{i:03}","capture_sha256":"{EMPTY_SHA}","num_bodies":{n},"ast_nodes":10,"has_cycle":{c},"oversized_scc":{ov},"scc_ids":{sccs},"callee_shards":{cal},"global_def_id_range":{rg},"identities":{ids}}}"#
        )
    }

    fn manifest(id_tree: &str, n: usize, cyc: usize, shards: &str) -> String {
        format!(
            r#"{{"schema_version":1,"scope":"crate","is_lean_module":true,"total_bodies":2,"total_sccs":2,"cyclic_sccs":{cyc},"total_shards":{n},"id_tree_sha256":"{id_tree}","shards":[{shards}]}}"#
        )
    }

    #[test]
    fn sharded_plan_generation_drift_and_capture_arg_forwarding() {
        let fx = setup(true);
        let s0 = node(0, 1, "[0]", "[]", "[0,0]", r#"["demo::alpha"]"#, (true, false));
        let s1 = node(1, 1, "[1]", "[0]", "[1,1]", r#"["demo::beta"]"#, (true, false));
        fs::write(&fx.shards, manifest(ID_TREE_2, 2, 2, &format!("{s0},{s1}"))).unwrap();
        let plan = fx.root.join("nested/dir/plan.json");
        let ps = plan.to_str().unwrap();

        let out =
            fx.sp(&["--shard-max-bodies", "7", "--shard-max-ast-nodes", "42000", "--write", ps]);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            out.status.success() && err.contains("wrote shard plan (2 shards, 2 bodies)"),
            "{err}"
        );
        let ptxt = fs::read_to_string(&plan).unwrap();
        assert!(ptxt.contains("\"sharded\": true") && ptxt.contains(ID_TREE_2), "{ptxt}");
        let clog = fs::read_to_string(&fx.cap_args).unwrap();
        assert!(
            clog.contains("--shard-max-bodies 7") && clog.contains("--shard-max-ast-nodes 42000")
        );

        let chk = |max, f, msg| {
            assert_result(&fx.sp(&["--shard-max-bodies", max, "--check", f]), 1, "", msg);
        };
        chk("8", ps, "sharding configuration parameters differ");
        let mut drifted: Value = serde_json::from_str(&ptxt).unwrap();
        drifted["shards"][1]["identities"][0] = serde_json::json!("demo::gamma");
        let dp = fx.root.join("drifted.json");
        fs::write(&dp, serde_json::to_string_pretty(&drifted).unwrap()).unwrap();
        chk("7", dp.to_str().unwrap(), "drifted");

        drifted["shards"].as_array_mut().unwrap().pop();
        drifted["total_shards"] = serde_json::json!(1);
        let op = fx.root.join("one.json");
        fs::write(&op, serde_json::to_string_pretty(&drifted).unwrap()).unwrap();
        let os = op.to_str().unwrap();
        chk("7", os, "extra shard 1");

        let vo = fx.vr(
            &["--shard-min-bodies", "1", "--shard-max-bodies", "7", "--verify-shard-plan", os],
            false,
        );
        assert_result(&vo, 2, "extra shard 1", "");
        assert!(fs::read_to_string(&fx.cap_args).unwrap().contains("--verify-shard-plan"));
    }

    #[test]
    fn capture_shards_scc_cycle_guards_and_receipt_out_input_aliasing() {
        let fx = setup(true);
        for (ov, sccs, cyc_n, cyc, sha, needle) in [
            (true, "[0,1]", 2, true, ID_TREE_2, "marks oversized_scc with"),
            (false, "[1]", 0, false, EMPTY_SHA, "shards omit scc_id"),
            (false, "[0,1]", 0, true, ID_TREE_2, "cyclic shard capacities"),
        ] {
            let s = node(0, 2, sccs, "[]", "[0,1]", r#"["demo::alpha","demo::beta"]"#, (cyc, ov));
            fs::write(&fx.shards, manifest(sha, 1, cyc_n, &s)).unwrap();
            assert_result(&fx.sp(&[]), 2, "", needle);
        }
        let sys_rec = fx.root.join("sysroot/receipt.json");
        let spec_p = fx.root.join("Spec.lean");
        for (t, needle) in [
            (sys_rec.to_str().unwrap(), "toolchain or .olean cache directory"),
            (spec_p.to_str().unwrap(), "must not target a Rust/Lean source"),
            (fx.cap.as_str(), "aliases verification input"),
        ] {
            assert_result(&fx.vr(&["--receipt-out", t], true), 2, needle, "");
        }
    }

    #[test]
    fn inspector_limit_exact_bounds_timeout_ceiling_and_default_lean_memory() {
        let fx = setup(false);
        let prefix = fx.root.join("lean_prefix");
        fs::create_dir_all(prefix.join("lib/lean")).unwrap();
        let lean_args = fx.root.join("lean.args");
        write_exec(
            &PathBuf::from(&fx.lean),
            &format!(
                "#!/bin/sh\nset -eu\nprintf '%s\\n' \"$*\" >> '{}'\ncase \"$1\" in\n  --version) echo 'Lean (version 4.35.0)'; exit 0;;\n  --print-prefix) echo '{}'; exit 0;;\nesac\nout_olean=''\nlast=''\nwhile [ \"$#\" -gt 0 ]; do\n  last=\"$1\"\n  case \"$1\" in -o) out_olean=\"$2\"; shift 2;; *) shift;; esac\ndone\nif [ -n \"$out_olean\" ]; then printf 'olean\\002' > \"$out_olean\"; exit 0; fi\ndd if=/dev/zero bs=256 count=1 2>/dev/null | tr '\\000' 'x' > \"$last\"\n",
                lean_args.display(),
                prefix.display()
            ),
        );
        // Maximum ceiling flags are admitted past clap validation.
        let mut ceil = vec!["--child-timeout-secs", "86400", "--lean-memory-mb", "1"];
        ceil.extend_from_slice(&[
            "--max-inspector-output-bytes",
            "1073741824",
            "--receipt-out",
            &fx.cap,
        ]);
        assert_result(&fx.vr(&ceil, false), 2, "aliases verification input", "");
        for (cap, needle) in
            [("255", "256 > 255 bytes"), ("256", "unexpected inspector protocol response")]
        {
            let mut a = vec!["--allow-unpinned-lean", "--allow-unsandboxed-elaboration"];
            a.extend_from_slice(&["--no-cache", "--max-inspector-output-bytes", cap]);
            assert_result(&fx.vr(&a, false), 2, needle, "");
        }
        assert!(fs::read_to_string(&lean_args).unwrap().contains("-M2048"));
    }
}
