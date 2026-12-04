// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Tests request staging, tool/argv checks, source hashes, and shard guards.

use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use super::*;

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

fn default_cfg() -> Value {
    json!({
        "crate_name": "demo", "crate_type": "lib", "panic": "unwind",
        "overflow_checks": false, "edition": "2024", "target": "x86_64-unknown-linux-gnu",
        "cfg": [], "env": {},
    })
}

fn write_req(
    dir: &Path,
    name: &str,
    paths: (&str, &str, &[&str]),
    scope: Value,
    mut cfg: Value,
) -> std::path::PathBuf {
    let obj = cfg.as_object_mut().unwrap();
    obj.insert("source_root".into(), json!(paths.0));
    obj.insert("crate_root".into(), json!(paths.1));
    obj.insert("source_files".into(), json!(paths.2));
    let src = [
        json!({"module": "Spec", "path": "Spec.lean", "role": "specification"}),
        json!({"module": "Proof", "path": "Proof.lean", "role": "proof"}),
    ];
    let req = json!({
        "schema_version": 1, "compilation": cfg, "scope": scope,
        "proof": {"source_root": ".", "sources": src},
    });
    let path = dir.join(name);
    std::fs::write(&path, req.to_string()).unwrap();
    path
}

fn write_unit_req(dir: &Path, name: &str, sfiles: &[&str], cfg: Value) -> std::path::PathBuf {
    let unit = json!({"kind": "selected_unit", "roots": ["f"]});
    write_req(dir, name, (".", "src/lib.rs", sfiles), unit, cfg)
}

fn verify_req_cmd(dir: &Path, t: [&Path; 3], req: &Path) -> std::process::Command {
    let mut cmd = command(Route::Direct, dir);
    cmd.args(["verify", "--format", "json"]);
    cmd.arg("--capture").arg(t[0]).arg("--sysroot").arg(t[1]);
    cmd.arg("--lean").arg(t[2]).arg("--request").arg(req);
    cmd
}

fn assert_rejected(dir: &Path, tools: [&Path; 3], req: &Path, exp: (&str, i32, &str, &str, &str)) {
    let out = verify_req_cmd(dir, tools, req).output().unwrap();
    assert_eq!(out.status.code(), Some(exp.1), "{}: {out:?}", exp.0);
    let r: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!((&r["status"], &r["phase"]), (&json!(exp.2), &json!(exp.3)), "{}: {r}", exp.0);
    assert!(r["detail"].as_str().unwrap_or("").contains(exp.4), "{}: {r}", exp.0);
}

#[cfg(unix)]
struct CaptureFixture {
    root: std::path::PathBuf,
    sysroot: std::path::PathBuf,
    lean: std::path::PathBuf,
    capture: std::path::PathBuf,
}

#[cfg(unix)]
impl CaptureFixture {
    fn setup(root: &Path) -> Self {
        use std::{fs, os::unix::fs::PermissionsExt};

        for rel in ["src", "sysroot"] {
            fs::create_dir_all(root.join(rel)).unwrap();
        }
        fs::write(root.join("src/lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
        fs::write(root.join("src/extra.rs"), b"pub fn extra() -> u64 { 1 }\n").unwrap();
        fs::write(root.join("Spec.lean"), b"").unwrap();
        fs::write(root.join("Proof.lean"), b"").unwrap();

        let lean = root.join("lean");
        fs::write(&lean, b"#!/bin/sh\nexit 1\n").unwrap();
        fs::set_permissions(&lean, fs::Permissions::from_mode(0o755)).unwrap();

        let capture = root.join("fake-capture");
        let script = format!(
            "#!/bin/sh\nset -eu\nprintf '%s\\n' \"$@\" > {log:?}\n\
             printf 'PATH=%s\\nLD=%s\\nLEAK=%s\\n' \"$PATH\" \"${{LD_LIBRARY_PATH:-}}\" \
             \"${{ANNEAL_AMBIENT_LEAK:-}}\" > {env:?}\n\
             if [ -e {ex:?} ]; then cat {ex:?}; exit 1; fi\nout_dir=''\n\
             while [ \"$#\" -gt 0 ]; do\n  \
             if [ \"$1\" = '--out-dir' ]; then shift; out_dir=\"$1\"; fi\n  shift\ndone\n\
             mkdir -p \"$out_dir\"\ncp {cfg:?} \"$out_dir/capture.json\"\n\
             if [ -e {flag:?} ]; then mkdir -p \"$out_dir/capture_shards.json\"; fi\n\
             printf -- '-- captured\\n' > \"$out_dir/Captured.lean\"\n\
             printf '{{\"status\":\"captured\"}}\\n'\n",
            log = root.join("capture.args"),
            env = root.join("capture.env"),
            ex = root.join("cap_exit"),
            cfg = root.join("cap_cfg.json"),
            flag = root.join("mk_shards_dir"),
        );
        fs::write(&capture, script).unwrap();
        fs::set_permissions(&capture, fs::Permissions::from_mode(0o755)).unwrap();
        Self { root: root.to_path_buf(), sysroot: root.join("sysroot"), lean, capture }
    }

    fn tools(&self) -> [&Path; 3] {
        [&self.capture, &self.sysroot, &self.lean]
    }

    fn write_manifest(
        &self,
        crate_root: &str,
        mut cfg: Value,
        sources: Value,
        bodies: Value,
    ) -> Value {
        cfg.as_object_mut().unwrap().insert("crate_root".into(), json!(crate_root));
        let m = json!({
            "schema_version": 5,
            "compiler": {"commit": "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1"},
            "configuration": cfg, "source_files": sources, "census": [], "selected": [],
            "program": {"scope": {"kind": "selected_unit", "roots": ["f"]}, "bodies": bodies},
        });
        std::fs::write(self.root.join("cap_cfg.json"), m.to_string()).unwrap();
        m
    }

    fn run_verify(&self, req: &Path, extra: &[&str], mk_shards_dir: bool) -> (Value, Vec<String>) {
        let _ = std::fs::remove_file(self.root.join("capture.args"));
        let _ = std::fs::remove_file(self.root.join("mk_shards_dir"));
        if mk_shards_dir {
            std::fs::write(self.root.join("mk_shards_dir"), b"1").unwrap();
        }
        let mut cmd = verify_req_cmd(&self.root, self.tools(), req);
        let out = cmd.env("ANNEAL_AMBIENT_LEAK", "ambient_val").args(extra).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        let rec: Value = serde_json::from_slice(&out.stdout).unwrap();
        let args = std::fs::read_to_string(self.root.join("capture.args")).unwrap_or_default();
        (rec, args.lines().map(str::to_owned).collect())
    }
}

struct StageCase(&'static str, &'static str, &'static str, &'static [&'static str], &'static str);

#[test]
fn request_staging_and_tool_boundary_rejections() {
    const NO_DIR: &str = "source_root is not an existing directory";
    const NOT_DIR: &str = "source_root is not a directory";
    const NOT_REG: &str = "not a declared regular file:";
    const BAD_REL: &str = "input paths must be clean relative paths";
    const DUP_IN: &str = "duplicate source input";
    const MISS_CR: &str = "crate_root is not a declared source";
    let project = tempfile::tempdir().unwrap();
    let dir = project.path();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("src/lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
    std::fs::write(dir.join("Spec.lean"), b"").unwrap();
    std::fs::write(dir.join("Proof.lean"), b"").unwrap();

    #[cfg(unix)]
    let fx = CaptureFixture::setup(dir);
    #[cfg(unix)]
    let valid_tools = fx.tools();
    #[cfg(not(unix))]
    let valid_tools = [Path::new("cap"), Path::new("sys"), Path::new("lean")];
    #[cfg(unix)]
    std::os::unix::fs::symlink(dir.join("src/lib.rs"), dir.join("src/link.rs")).unwrap();

    let unit_f = json!({"kind": "selected_unit", "roots": ["f"]});
    let mut cases = vec![
        StageCase("missing source_root", "no_dir", "src/lib.rs", &["src/lib.rs"], NO_DIR),
        StageCase("file source_root", "src/lib.rs", "lib.rs", &["lib.rs"], NOT_DIR),
        StageCase("dup sources", ".", "src/lib.rs", &["src/lib.rs", "src/lib.rs"], DUP_IN),
        StageCase("missing crate_root", ".", "src/lib.rs", &["Spec.lean"], MISS_CR),
        StageCase("dir source", ".", "src/lib.rs", &["src"], NOT_REG),
        StageCase("empty path", ".", "src/lib.rs", &[""], BAD_REL),
        StageCase("parent traversal", ".", "src/lib.rs", &["../lib.rs"], BAD_REL),
        StageCase("absolute path", ".", "src/lib.rs", &["/lib.rs"], BAD_REL),
    ];
    #[cfg(unix)]
    cases.push(StageCase("symlink source", ".", "src/lib.rs", &["src/link.rs"], NOT_REG));

    for (idx, c) in cases.iter().enumerate() {
        let req_p = (c.1, c.2, c.3);
        let req = write_req(dir, &format!("req_{idx}.json"), req_p, unit_f.clone(), default_cfg());
        assert_rejected(dir, valid_tools, &req, (c.0, 1, "unsupported", "inputs", c.4));
    }

    let ok_req = write_unit_req(dir, "ok_req.json", &["src/lib.rs"], default_cfg());
    let [cap, sys, lean] = valid_tools;
    let miss_cap = dir.join("no-such-capture");
    let miss_exp = ("missing capture", 2, "tool_failed", "capture-tool", "cannot inspect");
    assert_rejected(dir, [&miss_cap, sys, lean], &ok_req, miss_exp);

    #[cfg(unix)]
    {
        let empty_u = json!({"kind": "selected_unit", "roots": [], "instantiations": []});
        let p = (".", "src/lib.rs", &["src/lib.rs"][..]);
        let empty_req = write_req(dir, "empty_req.json", p, empty_u, default_cfg());
        let (dir_cap, file_sys) = (dir.join("src"), dir.join("Spec.lean"));
        let dir_exp = ("dir capture", 2, "tool_failed", "capture-tool", "expected a regular file:");
        let sys_exp =
            ("file sysroot", 2, "tool_failed", "sysroot", "sysroot path is not a directory:");
        let emp_exp = ("empty scope", 1, "unsupported", "request", "empty selected scope");
        assert_rejected(dir, [&dir_cap, sys, lean], &ok_req, dir_exp);
        assert_rejected(dir, [cap, &file_sys, lean], &ok_req, sys_exp);
        assert_rejected(dir, valid_tools, &empty_req, emp_exp);
    }

    let bad_req_n = "unsupported or empty compilation request";
    let bad_ver_p = dir.join("bad_ver.json");
    let raw_ok = std::fs::read_to_string(&ok_req).unwrap();
    std::fs::write(&bad_ver_p, raw_ok.replacen("\"schema_version\":1", "\"schema_version\":2", 1))
        .unwrap();
    let bad_src_p = write_unit_req(dir, "empty_sfiles.json", &[], default_cfg());
    for (label, path) in [("bad schema_version", &bad_ver_p), ("empty source_files", &bad_src_p)] {
        assert_rejected(dir, valid_tools, path, (label, 1, "unsupported", "request", bad_req_n));
    }
}

#[cfg(unix)]
#[test]
fn capture_argv_forwarding_multifile_hashes_and_shard_guards() {
    let project = tempfile::tempdir().unwrap();
    let fx = CaptureFixture::setup(project.path());
    let sha_lib = sha256_hex(b"pub fn f() -> u64 { 0 }\n");
    let sha_extra = sha256_hex(b"pub fn extra() -> u64 { 1 }\n");

    let custom_cfg = json!({
        "crate_name": "demo", "crate_type": "bin", "panic": "abort", "overflow_checks": true,
        "edition": "2024", "target": "x86_64-unknown-linux-gnu",
        "cfg": ["anneal_cfg"], "env": {"KEY_A": "val_a"},
    });

    let custom_req =
        write_unit_req(&fx.root, "custom_req.json", &["src/lib.rs"], custom_cfg.clone());
    fx.write_manifest("src/lib.rs", custom_cfg.clone(), json!([]), json!([]));
    let (receipt, args) = fx.run_verify(&custom_req, &[], false);
    assert_eq!(receipt["phase"], "audit", "{receipt}");
    let custom_args = [
        ["--crate-name", "demo"],
        ["--crate-type", "bin"],
        ["--panic", "abort"],
        ["--edition", "2024"],
        ["--target", "x86_64-unknown-linux-gnu"],
    ];
    for pair in custom_args {
        assert!(args.windows(2).any(|w| w == pair), "{pair:?}: {args:?}");
    }
    for flag in ["--overflow-checks", "--cfg=anneal_cfg", "--env=KEY_A=val_a"] {
        assert!(args.iter().any(|a| a == flag), "missing {flag}: {args:?}");
    }
    assert!(args.windows(2).any(|w| w[0] == "--source-file" && w[1].ends_with("src/lib.rs")));
    let env_txt = std::fs::read_to_string(fx.root.join("capture.env")).unwrap();
    assert_eq!(env_txt, format!("PATH=/usr/bin:/bin\nLD={}/lib\nLEAK=\n", fx.sysroot.display()));

    let std_req = write_unit_req(&fx.root, "std_req.json", &["src/lib.rs"], default_cfg());
    fx.write_manifest("src/lib.rs", default_cfg(), json!([]), json!([]));
    let (std_rec, std_args) = fx.run_verify(&std_req, &[], false);
    assert_eq!(std_rec["phase"], "audit", "{std_rec}");
    assert!(!std_args.iter().any(|a| a == "--overflow-checks"), "{std_args:?}");
    assert!(std_args.windows(2).any(|w| w == ["--crate-type", "lib"]));
    assert!(std_args.windows(2).any(|w| w == ["--panic", "unwind"]));

    let cap_fail = |req: &Path, extra: &[&str], mk_dir: bool, needle: &str| {
        let (rec, _) = fx.run_verify(req, extra, mk_dir);
        assert_eq!(rec["phase"], "capture", "{needle}: {rec}");
        assert!(rec["detail"].as_str().unwrap_or("").contains(needle), "{needle}: {rec}");
    };
    for (field, bad_val) in [
        ("crate_name", json!("other")),
        ("crate_type", json!("lib")),
        ("panic", json!("unwind")),
        ("overflow_checks", json!(false)),
        ("edition", json!("2021")),
        ("target", json!("aarch64-unknown-linux-gnu")),
        ("cfg", json!([])),
        ("env", json!({})),
    ] {
        let mut wrong = custom_cfg.clone();
        wrong[field] = bad_val;
        fx.write_manifest("src/lib.rs", wrong, json!([]), json!([]));
        cap_fail(&custom_req, &[], false, "capture differs from the requested");
    }

    const AUDIT_N: &str = "Lean binary SHA-256";
    const MISMATCH_N: &str = "compiler read different source bytes";
    const UNDECL_N: &str = "compiler read an undeclared source";
    let multi_req =
        write_unit_req(&fx.root, "multi_req.json", &["src/lib.rs", "src/extra.rs"], default_cfg());
    let src_entry = |path: &str, sha: &str| json!({"path": path, "sha256": sha});
    let two = |p: &str, h: &str| vec![src_entry("src/lib.rs", &sha_lib), src_entry(p, h)];
    let zero_sha = "0".repeat(64);
    for (label, sources, exp_phase, needle) in [
        ("unused extra", vec![src_entry("src/lib.rs", &sha_lib)], "audit", AUDIT_N),
        ("two matching", two("src/extra.rs", &sha_extra), "audit", AUDIT_N),
        ("second mismatch", two("src/extra.rs", &zero_sha), "capture", MISMATCH_N),
        ("undeclared file", two("src/undeclared.rs", &sha_extra), "capture", UNDECL_N),
    ] {
        fx.write_manifest("src/lib.rs", default_cfg(), json!(sources), json!([]));
        let (rec, _) = fx.run_verify(&multi_req, &[], false);
        assert_eq!(rec["phase"], exp_phase, "{label}: {rec}");
        assert!(rec["detail"].as_str().unwrap_or("").contains(needle), "{label}: {rec}");
    }

    for (bodies, extra, mk_dir, needle) in [
        (json!([{}]), &["--shard-min-bodies", "0"][..], false, "without capture_shards.json"),
        (json!([]), &[], true, "capture_shards.json must be a regular file"),
    ] {
        fx.write_manifest("src/lib.rs", default_cfg(), json!([]), bodies);
        cap_fail(&std_req, extra, mk_dir, needle);
    }

    for (patch_key, val, needle) in [
        ("schema_version", json!(4), "unexpected capture schema or compiler"),
        ("compiler", json!({"commit": "deadbeef"}), "unexpected capture schema or compiler"),
        ("mir", json!(3), "unsupported captured MIR profile version 3"),
    ] {
        let mut m = fx.write_manifest("src/lib.rs", default_cfg(), json!([]), json!([]));
        if patch_key == "mir" {
            m["program"]["mir_profile_version"] = val;
        } else {
            m[patch_key] = val;
        }
        std::fs::write(fx.root.join("cap_cfg.json"), m.to_string()).unwrap();
        cap_fail(&std_req, &[], false, needle);
    }

    for (st, code) in [("unsupported", 1), ("compiler_failed", 2)] {
        std::fs::write(fx.root.join("cap_exit"), format!(r#"{{"status":"{st}"}}"#)).unwrap();
        assert_rejected(&fx.root, fx.tools(), &std_req, (st, code, st, "capture", st));
    }
}
