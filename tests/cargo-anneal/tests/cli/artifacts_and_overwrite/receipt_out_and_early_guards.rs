// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{fs, path::Path, process::Output};

use serde_json::json;

use super::*;

fn run_verify_with_missing_tmp(
    workdir: &Path,
    route: Route,
    args: &[&str],
    missing_tmp: &Path,
    olean_cache: Option<&Path>,
) -> Output {
    let mut cmd = command(route, workdir);
    cmd.env("TMPDIR", missing_tmp);
    if let Some(cache_dir) = olean_cache {
        cmd.env("ANNEAL_OLEAN_CACHE_DIR", cache_dir);
    } else {
        cmd.env_remove("ANNEAL_OLEAN_CACHE_DIR");
    }
    cmd.args(["verify", "--format", "json"]).args(args);
    let has_flag = |flag: &str| {
        let eq = format!("{flag}=");
        args.iter().any(|arg| *arg == flag || arg.starts_with(&eq))
    };
    if !has_flag("--capture") {
        cmd.args(["--capture", "default-cap"]);
    }
    if !has_flag("--sysroot") {
        cmd.args(["--sysroot", "default-sys"]);
    }
    if !has_flag("--lean") {
        cmd.args(["--lean", "default-lean"]);
    }
    cmd.output().expect("execute verify command")
}

fn assert_receipt_out_rejected(output: &Output, expected_needle: &str, missing_tmp: &Path) {
    assert!(!expected_needle.is_empty(), "expected diagnostic needle must not be empty");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
        output.status.code(),
        Some(2),
        "expected exit code 2, got {:?}\nstdout:\n{stdout}\nstderr:\n{stderr}",
        output.status.code(),
    );
    assert!(stderr.is_empty(), "expected empty stderr, got:\n{stderr}");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|err| panic!("failed to parse stdout receipt JSON: {err}\n{stdout}"));
    assert_eq!(receipt["schema_version"], 3, "unexpected schema_version in {receipt}");
    assert_eq!(receipt["status"], "tool_failed", "unexpected status in {receipt}");
    assert_eq!(receipt["phase"], "receipt-out", "unexpected phase in {receipt}");
    assert_eq!(receipt["taint_reasons"], json!([]), "unexpected taint_reasons in {receipt}");
    assert!(receipt.get("tainted").is_none(), "unexpected tainted field in {receipt}");
    let detail = receipt["detail"].as_str().unwrap_or("");
    assert!(
        detail.contains(expected_needle),
        "expected detail containing {expected_needle:?}, got {receipt}",
    );
    assert!(
        !missing_tmp.exists(),
        "staging directory {} must not be created on pre-stage rejection",
        missing_tmp.display(),
    );
}

#[test]
fn receipt_out_rejects_empty_root_dangling_symlink_and_allows_symlinked_parent() {
    let temp_dir = tempfile::tempdir().unwrap();
    let root = temp_dir.path();
    fs::write(root.join("bad.json"), b"not JSON\n").unwrap();
    let missing_tmp = root.join("missing-tmp");

    for route in [Route::Direct, Route::Cargo] {
        // Clap rejects empty `--receipt-out ""` before JSON dispatch.
        let empty_out = run_verify_with_missing_tmp(
            root,
            route,
            &["--request", "bad.json", "--receipt-out", ""],
            &missing_tmp,
            None,
        );
        assert_result(&empty_out, 2, "", "--receipt-out");
        assert!(empty_out.stdout.is_empty(), "expected empty stdout on clap error");

        let root_out = run_verify_with_missing_tmp(
            root,
            route,
            &["--request", "bad.json", "--receipt-out", "/"],
            &missing_tmp,
            None,
        );
        assert_receipt_out_rejected(&root_out, "invalid receipt destination path", &missing_tmp);
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let absent_target = root.join("absent_target.json");
        let dangling_link = root.join("dangling.json");
        symlink(&absent_target, &dangling_link).unwrap();
        let dangling_out = run_verify_with_missing_tmp(
            root,
            Route::Direct,
            &["--request", "bad.json", "--receipt-out", "dangling.json"],
            &missing_tmp,
            None,
        );
        assert_receipt_out_rejected(
            &dangling_out,
            "receipt destination must not be a symlink",
            &missing_tmp,
        );
        assert!(!absent_target.exists(), "dangling symlink target must not be created");

        // Symlinked parent directories are resolved and still write receipts.
        let real_parent = root.join("real_parent");
        fs::create_dir(&real_parent).unwrap();
        let sym_parent = root.join("sym_parent");
        symlink(&real_parent, &sym_parent).unwrap();
        let ok_out = run_verify_with_missing_tmp(
            root,
            Route::Direct,
            &["--request", "bad.json", "--receipt-out", "sym_parent/out.json"],
            &missing_tmp,
            None,
        );
        assert_eq!(ok_out.status.code(), Some(2), "{ok_out:?}");
        let rec: serde_json::Value = serde_json::from_slice(&ok_out.stdout).unwrap();
        assert_eq!(rec["phase"], "staging", "expected staging failure after parent resolution");
        assert!(real_parent.join("out.json").is_file(), "receipt must be written in real parent");

        // Hardlink aliasing the `--request` input must fail before overwrite.
        let orig_req = root.join("orig_req.json");
        let hardlinked_rec = root.join("hardlinked_rec.json");
        fs::write(&orig_req, b"preserve-req\n").unwrap();
        fs::hard_link(&orig_req, &hardlinked_rec).unwrap();
        let hard_out = run_verify_with_missing_tmp(
            root,
            Route::Direct,
            &["--request", "orig_req.json", "--receipt-out", "hardlinked_rec.json"],
            &missing_tmp,
            None,
        );
        assert_receipt_out_rejected(&hard_out, "aliases verification input", &missing_tmp);
        assert_eq!(fs::read(&orig_req).unwrap(), b"preserve-req\n");
    }
}

#[test]
fn receipt_out_protects_manifests_lean_sources_and_golden_files() {
    let temp_dir = tempfile::tempdir().unwrap();
    let root = temp_dir.path();
    fs::write(root.join("bad.json"), b"{").unwrap();
    let missing_tmp = root.join("missing-tmp");

    let manifest_msg = "must not target a Rust/Lean source or toolchain manifest";
    let golden_msg = "must not target a spec-closure golden file";
    let protected_files = [
        ("Cargo.lock", manifest_msg),
        ("lakefile.toml", manifest_msg),
        ("lean-toolchain", manifest_msg),
        ("rust-toolchain", manifest_msg),
        ("rust-toolchain.toml", manifest_msg),
        ("Out.lean", manifest_msg),
        ("spec-surface.golden.json", golden_msg),
        ("SPEC-SURFACE.GOLDEN.JSON", golden_msg),
        ("crate.spec-surface.golden.json", golden_msg),
        ("crate.Spec-Surface.Golden.Json", golden_msg),
    ];

    for (filename, expected_needle) in protected_files {
        let target_path = root.join(filename);
        let sentinel = format!("preserve-{filename}").into_bytes();
        fs::write(&target_path, &sentinel).unwrap();
        let output = run_verify_with_missing_tmp(
            root,
            Route::Direct,
            &["--request", "bad.json", "--receipt-out", filename],
            &missing_tmp,
            None,
        );
        assert_receipt_out_rejected(&output, expected_needle, &missing_tmp);
        assert_eq!(fs::read(&target_path).unwrap(), sentinel, "{filename} was modified");
    }
}

#[test]
fn receipt_out_protects_tool_dirs_olean_cache_and_direct_inputs() {
    let temp_dir = tempfile::tempdir().unwrap();
    let root = temp_dir.path();
    fs::write(root.join("bad.json"), b"{").unwrap();
    let missing_tmp = root.join("missing-tmp");

    for dir_name in ["sys_dir", "pre_dir", "cache_dir"] {
        fs::create_dir(root.join(dir_name)).unwrap();
    }

    let dir_needle = "must not reside inside toolchain or .olean cache directory";
    let cache_dir = root.join("cache_dir");
    for (args, env_cache) in [
        (
            &["--request", "bad.json", "--sysroot", "sys_dir", "--receipt-out", "sys_dir/rec.json"]
                [..],
            None,
        ),
        (
            &[
                "--request",
                "bad.json",
                "--prebuilt-dir",
                "pre_dir",
                "--receipt-out",
                "pre_dir/rec.json",
            ][..],
            None,
        ),
        (
            &["--request", "bad.json", "--receipt-out", "cache_dir/rec.json"][..],
            Some(cache_dir.as_path()),
        ),
    ] {
        let out = run_verify_with_missing_tmp(root, Route::Direct, args, &missing_tmp, env_cache);
        assert_receipt_out_rejected(&out, dir_needle, &missing_tmp);
    }

    for filename in [
        "alt.toml",
        "cap_bin",
        "lean_bin",
        "proof_input",
        "plan.txt",
        "crate.txt",
        "extra.txt",
        "spec.txt",
        "proof.txt",
        "closure.txt",
    ] {
        fs::write(root.join(filename), b"keep-input\n").unwrap();
    }

    let direct_cases: [(&str, &[&str], &str); 5] = [
        ("alt.toml", &["--proof-dir", "proof_input"], "--manifest-path"),
        ("cap_bin", &["--request", "bad.json"], "--capture"),
        ("lean_bin", &["--request", "bad.json"], "--lean"),
        ("proof_input", &["--manifest-path", "alt.toml"], "--proof-dir"),
        ("plan.txt", &["--request", "bad.json"], "--verify-shard-plan"),
    ];
    for (target_file, extra_flags, flag) in direct_cases {
        let mut args = vec![flag, target_file, "--receipt-out", target_file];
        args.extend_from_slice(extra_flags);
        let out = run_verify_with_missing_tmp(root, Route::Direct, &args, &missing_tmp, None);
        assert_receipt_out_rejected(&out, "aliases verification input", &missing_tmp);
        assert_eq!(fs::read(root.join(target_file)).unwrap(), b"keep-input\n");
    }

    let rustc_cases: [(&str, Option<(&str, &str)>); 5] = [
        ("crate.txt", None),
        ("extra.txt", Some(("--source-file", "extra.txt"))),
        ("spec.txt", None),
        ("proof.txt", None),
        ("closure.txt", Some(("--spec-closure", "closure.txt"))),
    ];
    for (target_file, extra_flag) in rustc_cases {
        let mut args = vec![
            "--receipt-out",
            target_file,
            "rustc",
            "crate.txt",
            "--crate-name",
            "d",
            "--spec-file",
            "Spec=spec.txt",
            "--proof-file",
            "Proof=proof.txt",
        ];
        if let Some((flag, val)) = extra_flag {
            args.extend([flag, val]);
        }
        let out = run_verify_with_missing_tmp(root, Route::Direct, &args, &missing_tmp, None);
        assert_receipt_out_rejected(&out, "aliases verification input", &missing_tmp);
        assert_eq!(fs::read(root.join(target_file)).unwrap(), b"keep-input\n");
    }
}

#[test]
fn receipt_out_rejects_parsed_request_inputs_and_symlinked_request_parent() {
    let temp_dir = tempfile::tempdir().unwrap();
    let root = temp_dir.path();
    let missing_tmp = root.join("missing-tmp");

    fs::create_dir_all(root.join("src_root")).unwrap();
    fs::create_dir_all(root.join("proof_root")).unwrap();
    for rel in [
        "src_root/crate.txt",
        "src_root/data.bin",
        "proof_root/proof.txt",
        "proof_root/closure.txt",
    ] {
        fs::write(root.join(rel), b"keep-request-input\n").unwrap();
    }

    let request_json = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "src_root",
            "crate_root": "crate.txt",
            "crate_name": "demo",
            "source_files": ["data.bin"],
        },
        "scope": { "kind": "crate" },
        "proof": {
            "source_root": "proof_root",
            "spec_closure": "closure.txt",
            "sources": [{ "module": "Spec", "path": "proof.txt", "role": "specification" }],
        },
    });
    fs::write(root.join("request.json"), serde_json::to_vec(&request_json).unwrap()).unwrap();

    for target_rel in ["src_root/data.bin", "proof_root/proof.txt", "proof_root/closure.txt"] {
        let output = run_verify_with_missing_tmp(
            root,
            Route::Direct,
            &["--request", "request.json", "--receipt-out", target_rel],
            &missing_tmp,
            None,
        );
        assert_receipt_out_rejected(&output, "aliases verification input", &missing_tmp);
        assert_eq!(fs::read(root.join(target_rel)).unwrap(), b"keep-request-input\n");
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        fs::create_dir_all(root.join("nested")).unwrap();
        fs::write(root.join("nested/nested_lib.txt"), b"keep-nested\n").unwrap();
        fs::write(root.join("nested/nested_src.txt"), b"keep-nested\n").unwrap();
        let nested_req = json!({
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": "nested_lib.txt",
                "crate_name": "nested_demo",
                "source_files": ["nested_src.txt"],
            },
            "scope": { "kind": "crate" },
            "proof": { "source_root": ".", "sources": [] },
        });
        fs::write(root.join("nested/req.json"), serde_json::to_vec(&nested_req).unwrap()).unwrap();
        symlink(root.join("nested/req.json"), root.join("sym_req.json")).unwrap();

        let output = run_verify_with_missing_tmp(
            root,
            Route::Direct,
            &["--request", "sym_req.json", "--receipt-out", "nested/nested_src.txt"],
            &missing_tmp,
            None,
        );
        assert_receipt_out_rejected(&output, "aliases verification input", &missing_tmp);
        assert_eq!(fs::read(root.join("nested/nested_src.txt")).unwrap(), b"keep-nested\n");
    }
}
