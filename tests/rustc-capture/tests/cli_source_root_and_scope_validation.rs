// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verify `--source-root` manifest normalization, CLI option validation, and
//! `--edition` / `--overflow-checks` configuration binding.

#![forbid(unsafe_code)]
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{
    fmt::Write as _,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::Value;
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

fn status_json(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|err| {
        panic!(
            "expected JSON status ({err}); stdout={:?} stderr={:?}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn run_capture(
    cwd: &Path,
    crate_root: &Path,
    out_dir: &Path,
    target: &str,
    sources: &[&Path],
    extra: &[&str],
) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
    cmd.current_dir(cwd)
        .arg("capture")
        .arg("--crate-root")
        .arg(crate_root)
        .arg("--crate-name=cli_edge")
        .arg(format!("--target={target}"))
        .arg("--out-dir")
        .arg(out_dir)
        .arg("--sysroot")
        .arg(sysroot());
    for src in sources {
        cmd.arg("--source-file").arg(src);
    }
    cmd.args(extra).output().unwrap()
}

fn assert_no_artifacts(out_dir: &Path) {
    for name in ["capture.json", "Captured.lean", "capture_shards.json"] {
        assert!(
            std::fs::symlink_metadata(out_dir.join(name)).is_err(),
            "unexpected artifact {name} at {}",
            out_dir.display()
        );
    }
}

fn assert_failure(
    label: &str,
    out_dir: &Path,
    output: &Output,
    expected_code: i32,
    expected_status: &str,
    needle: &str,
) {
    assert_eq!(output.status.code(), Some(expected_code), "{label}: {output:?}");
    let receipt = status_json(output);
    assert_eq!(receipt["status"], expected_status, "{label}: {receipt}");
    assert!(receipt.to_string().contains(needle), "{label}: expected {needle:?} in {receipt}");
    assert_no_artifacts(out_dir);
}

#[test]
fn source_root_normalizes_multi_module_manifest_without_leaking_prefix() {
    let tmp = tempfile::tempdir().unwrap();
    let root_canon = tmp.path().canonicalize().unwrap();
    let proj = root_canon.join("proj");
    let lib_rs = proj.join("src/lib.rs");
    let helper_rs = proj.join("src/nested/helper.rs");
    std::fs::create_dir_all(helper_rs.parent().unwrap()).unwrap();

    let lib_bytes = b"#[path = \"nested/helper.rs\"]\nmod helper;\n\
        pub fn selected(x: u32) -> u32 {\n    helper::inc(x)\n}\n";
    let helper_bytes = b"pub fn inc(x: u32) -> u32 {\n    x.wrapping_add(1)\n}\n";
    std::fs::write(&lib_rs, lib_bytes).unwrap();
    std::fs::write(&helper_rs, helper_bytes).unwrap();

    let out_dir = root_canon.join("out-ok");
    let proj_s = proj.to_str().unwrap();
    // Pass `--source-file` arguments in reverse order to verify canonical sort.
    let output = run_capture(
        &root_canon,
        &lib_rs,
        &out_dir,
        "x86_64-unknown-linux-gnu",
        &[&helper_rs, &lib_rs],
        &["--source-root", proj_s, "--select=selected"],
    );
    assert!(
        output.status.success(),
        "capture failed: {} {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let receipt = status_json(&output);
    assert_eq!(receipt["status"], "captured");
    assert_eq!(receipt["source_count"], 2);

    let manifest: Value =
        serde_json::from_slice(&std::fs::read(out_dir.join("capture.json")).unwrap()).unwrap();
    let cfg = &manifest["configuration"];
    assert_eq!(cfg["crate_root"], "src/lib.rs", "{cfg}");
    assert_eq!(
        cfg["declared_source_files"],
        serde_json::json!(["src/lib.rs", "src/nested/helper.rs"]),
        "{cfg}"
    );
    let src_files = manifest["source_files"].as_array().unwrap();
    assert_eq!(src_files.len(), 2, "{manifest}");
    assert_eq!(src_files[0]["path"], "src/lib.rs");
    assert_eq!(src_files[0]["sha256"], sha256_hex(lib_bytes));
    assert_eq!(src_files[1]["path"], "src/nested/helper.rs");
    assert_eq!(src_files[1]["sha256"], sha256_hex(helper_bytes));

    let cfg_s = serde_json::to_string(cfg).unwrap();
    let srcs_s = serde_json::to_string(src_files).unwrap();
    assert!(!cfg_s.contains(proj_s), "leaked host path in cfg: {cfg_s}");
    assert!(!srcs_s.contains(proj_s), "leaked host path in srcs: {srcs_s}");
}

#[test]
fn source_root_and_crate_root_reject_escapes_files_and_undeclared_roots() {
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let proj = base.join("proj");
    let lib_rs = proj.join("src/lib.rs");
    let helper_rs = proj.join("src/helper.rs");
    let outside_rs = base.join("outside.rs");
    std::fs::create_dir_all(lib_rs.parent().unwrap()).unwrap();
    std::fs::write(&lib_rs, "pub fn selected(x: u32) -> u32 { x }\n").unwrap();
    std::fs::write(&helper_rs, "pub fn other(x: u32) -> u32 { x }\n").unwrap();
    std::fs::write(&outside_rs, "pub fn selected(x: u32) -> u32 { x }\n").unwrap();
    let proj_s = proj.to_str().unwrap();
    let lib_s = lib_rs.to_str().unwrap();

    for (label, crate_root, srcs, extra, needle) in [
        (
            "source-root-regular-file",
            &lib_rs,
            vec![lib_rs.as_path()],
            vec!["--source-root", lib_s, "--select=selected"],
            "--source-root is not a directory",
        ),
        (
            "crate-root-escapes-source-root",
            &outside_rs,
            vec![outside_rs.as_path()],
            vec!["--source-root", proj_s, "--select=selected"],
            "source input escapes --source-root",
        ),
        (
            "aux-source-escapes-source-root",
            &lib_rs,
            vec![lib_rs.as_path(), outside_rs.as_path()],
            vec!["--source-root", proj_s, "--select=selected"],
            "source input escapes --source-root",
        ),
        (
            "source-file-equals-source-root",
            &lib_rs,
            vec![lib_rs.as_path(), proj.as_path()],
            vec!["--source-root", proj_s, "--select=selected"],
            "source input must be a file inside --source-root",
        ),
        (
            "crate-root-undeclared",
            &lib_rs,
            vec![helper_rs.as_path()],
            vec!["--select=selected"],
            "--crate-root is not a declared --source-file",
        ),
    ] {
        let out = base.join(format!("out-{label}"));
        let res = run_capture(&base, crate_root, &out, "x86_64-unknown-linux-gnu", &srcs, &extra);
        assert_failure(label, &out, &res, 1, "unsupported", needle);
    }
}

#[test]
fn scope_target_stub_and_env_validation_fail_closed_before_capture() {
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let lib_rs = base.join("lib.rs");
    std::fs::write(&lib_rs, "pub fn selected(x: u32) -> u32 { x }\n").unwrap();

    for (label, target, extra, expected_status, needle) in [
        (
            "unsupported-target",
            "aarch64-unknown-linux-gnu",
            vec!["--select=selected"],
            "unsupported",
            "x86_64-unknown-linux-gnu",
        ),
        (
            "exclude-trait-with-select",
            "x86_64-unknown-linux-gnu",
            vec!["--select=selected", "--exclude-trait=core::fmt::Debug"],
            "unsupported",
            "--exclude-trait is valid only with --scope crate",
        ),
        (
            "exclude-trait-unknown",
            "x86_64-unknown-linux-gnu",
            vec!["--scope=crate", "--exclude-trait=core::clone::Clone"],
            "unsupported",
            "closed --exclude-trait allowlist",
        ),
        (
            "empty-stub",
            "x86_64-unknown-linux-gnu",
            vec!["--select=selected", "--assume-stub", ""],
            "unsupported",
            "--assume-stub path must not be empty",
        ),
        (
            "spaced-stub",
            "x86_64-unknown-linux-gnu",
            vec!["--select=selected", "--assume-stub", " selected"],
            "unsupported",
            "leading or trailing whitespace",
        ),
        (
            "dup-env-diff",
            "x86_64-unknown-linux-gnu",
            vec!["--select=selected", "--env=DUP_KEY=one", "--env=DUP_KEY=two"],
            "tool_failed",
            "duplicate --env binding for DUP_KEY",
        ),
        (
            "dup-env-same",
            "x86_64-unknown-linux-gnu",
            vec!["--select=selected", "--env=DUP_KEY=one", "--env=DUP_KEY=one"],
            "tool_failed",
            "duplicate --env binding for DUP_KEY",
        ),
    ] {
        let out = base.join(format!("out-{label}"));
        let res = run_capture(&base, &lib_rs, &out, target, &[&lib_rs], &extra);
        assert_failure(label, &out, &res, 1, expected_status, needle);
    }
}

#[test]
fn clap_argument_rejections_emit_tool_failed_json_with_exit_2() {
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let lib_rs = base.join("lib.rs");
    std::fs::write(&lib_rs, "pub fn selected(x: u32) -> u32 { x }\n").unwrap();

    for (label, extra, needle) in [
        ("env-no-equals", vec!["--select=selected", "--env=NO_EQUALS"], "KEY=VALUE"),
        ("env-empty-key", vec!["--select=selected", "--env==value"], "must not be empty"),
        (
            "feature-leading-digit",
            vec!["--select=selected", "--allow-unstable-feature=1bad"],
            "invalid feature name",
        ),
        (
            "feature-uppercase",
            vec!["--select=selected", "--allow-unstable-feature=BadCap"],
            "invalid feature name",
        ),
        (
            "feature-empty",
            vec!["--select=selected", "--allow-unstable-feature="],
            "invalid feature name",
        ),
        ("shard-max-bodies-zero", vec!["--select=selected", "--shard-max-bodies=0"], "at least 1"),
        ("shard-max-ast-zero", vec!["--select=selected", "--shard-max-ast-nodes=0"], "at least 1"),
        ("bad-instantiate-json", vec!["--instantiate={bad"], "invalid --instantiate JSON"),
        ("missing-selection-group", vec![], "select"),
    ] {
        let out = base.join(format!("out-{label}"));
        let res = run_capture(&base, &lib_rs, &out, "x86_64-unknown-linux-gnu", &[&lib_rs], &extra);
        assert_failure(label, &out, &res, 2, "tool_failed", needle);
    }
}

#[test]
fn editions_and_overflow_checks_flags_bind_manifest_and_lean() {
    let tmp = tempfile::tempdir().unwrap();
    let base = tmp.path().canonicalize().unwrap();
    let lib_rs = base.join("lib.rs");
    std::fs::write(&lib_rs, "pub fn add_checked(a: u32, b: u32) -> u32 {\n    a + b\n}\n").unwrap();

    for (label, edition, extra, expected_overflow) in [
        ("ed2018-default", "2018", vec!["--edition=2018", "--select=add_checked"], false),
        (
            "ed2021-overflow",
            "2021",
            vec!["--edition=2021", "--select=add_checked", "--overflow-checks"],
            true,
        ),
    ] {
        let out_dir = base.join(format!("out-{label}"));
        let res =
            run_capture(&base, &lib_rs, &out_dir, "x86_64-unknown-linux-gnu", &[&lib_rs], &extra);
        assert!(
            res.status.success(),
            "{label}: {} {}",
            String::from_utf8_lossy(&res.stdout),
            String::from_utf8_lossy(&res.stderr)
        );
        let manifest: Value =
            serde_json::from_slice(&std::fs::read(out_dir.join("capture.json")).unwrap()).unwrap();
        assert_eq!(manifest["configuration"]["edition"], edition, "{label}: {manifest}");
        assert_eq!(
            manifest["configuration"]["overflow_checks"], expected_overflow,
            "{label}: {manifest}"
        );
        let lean = std::fs::read_to_string(out_dir.join("Captured.lean")).unwrap();
        assert!(
            lean.contains(&format!("overflowChecks := {expected_overflow}")),
            "{label}: {lean}"
        );
        assert_eq!(lean.contains("TerminatorKind.assert"), expected_overflow, "{label}: {lean}");
    }
}
