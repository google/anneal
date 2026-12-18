// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{collections::BTreeSet, fs, path::Path, process::Command};

use cargo_anneal::cargo_passthrough::{
    joiner::{
        BuildScriptPolicy, JoinError, join_artifacts_with_records, load_invocation_records,
        parse_cargo_json_stream, validate_joined_target,
    },
    recorder::{RECORD_DIR_ENV, RecorderSession},
};

fn test_bin() -> &'static Path {
    Path::new(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"))
}

fn workspace_pkg_ids(manifest: &Path, target_dir: &Path) -> BTreeSet<String> {
    let out = Command::new("cargo")
        .arg("metadata")
        .arg("--no-deps")
        .arg("--format-version=1")
        .arg("--manifest-path")
        .arg(manifest)
        .env("CARGO_TARGET_DIR", target_dir)
        .output()
        .expect("cargo metadata must run");
    assert!(
        out.status.success(),
        "cargo metadata failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    v["workspace_members"]
        .as_array()
        .unwrap()
        .iter()
        .map(|m| m.as_str().unwrap().to_owned())
        .collect()
}

#[test]
fn ambient_record_dir_does_not_hijack_cli_binary() {
    let rec_dir = tempfile::tempdir().unwrap();
    let out = Command::new(test_bin())
        .arg("--version")
        .env(RECORD_DIR_ENV, rec_dir.path())
        .output()
        .unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("cargo-anneal"), "unexpected stdout: {stdout}");
}

#[test]
fn recorder_captures_crate_and_fails_closed_on_cached_second_build() {
    let ws = tempfile::tempdir().unwrap();
    let target_dir = ws.path().join("target");
    fs::write(
        ws.path().join("Cargo.toml"),
        "[package]\nname = \"sample-pkg\"\nversion = \"0.2.3\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(
        ws.path().join("build.rs"),
        "fn main() { println!(\"cargo:rustc-cfg=from_build_rs\"); }\n",
    )
    .unwrap();
    fs::create_dir_all(ws.path().join("src")).unwrap();
    fs::write(ws.path().join("src/lib.rs"), "pub fn id(x: u32) -> u32 { x }\n").unwrap();

    let manifest = ws.path().join("Cargo.toml");
    let pkg_ids = workspace_pkg_ids(&manifest, &target_dir);

    // Cold build records invocation and corroborates safe build-script cfg.
    let rec1 = RecorderSession::create_for_exe(test_bin()).unwrap();
    let mut cmd1 = Command::new("cargo");
    cmd1.args(["check", "--manifest-path"])
        .arg(&manifest)
        .args(["--message-format=json", "-j", "1"])
        .env("CARGO_TARGET_DIR", &target_dir);
    rec1.apply_to_command(&mut cmd1, &[]);
    let out1 = cmd1.output().unwrap();
    assert!(out1.status.success(), "stderr: {}", String::from_utf8_lossy(&out1.stderr));

    let stream1 = parse_cargo_json_stream(&out1.stdout).unwrap();
    let records1 = load_invocation_records(rec1.record_dir()).unwrap();
    let joined1 = join_artifacts_with_records(&stream1, &records1, &pkg_ids).unwrap();
    assert_eq!(joined1.len(), 1);
    assert!(joined1[0].invocation.cfgs.iter().any(|c| c == "from_build_rs"));
    assert_eq!(
        joined1[0].invocation.cargo_env.get("CARGO_PKG_VERSION").map(String::as_str),
        Some("0.2.3")
    );
    assert!(matches!(
        validate_joined_target(&joined1[0], BuildScriptPolicy::Deny),
        Err(JoinError::BlockedBuildScript { .. })
    ));
    validate_joined_target(&joined1[0], BuildScriptPolicy::AllowSafeMetadata).unwrap();

    // Cached second build reuses the same wrapper path so Cargo skips rustc
    // (`fresh: true`), leaving the new record dir empty -> fail closed.
    let rec2 = RecorderSession::create_for_exe(test_bin()).unwrap();
    let mut cmd2 = Command::new("cargo");
    cmd2.args(["check", "--manifest-path"])
        .arg(&manifest)
        .args(["--message-format=json", "-j", "1"])
        .env("CARGO_TARGET_DIR", &target_dir);
    rec2.apply_to_command(&mut cmd2, &[]);
    cmd2.env("RUSTC_WORKSPACE_WRAPPER", rec1.wrapper_path());
    let out2 = cmd2.output().unwrap();
    assert!(out2.status.success(), "stderr: {}", String::from_utf8_lossy(&out2.stderr));

    let stream2 = parse_cargo_json_stream(&out2.stdout).unwrap();
    let records2 = load_invocation_records(rec2.record_dir()).unwrap();
    let err = join_artifacts_with_records(&stream2, &records2, &pkg_ids).unwrap_err();
    assert!(matches!(err, JoinError::MissingRecord { .. }), "got {err:?}");
}

#[cfg(unix)]
#[test]
fn recorder_preserves_outer_rustc_wrapper_and_separates_test_harness() {
    use std::os::unix::fs::PermissionsExt as _;

    let ws = tempfile::tempdir().unwrap();
    let target_dir = ws.path().join("target");
    fs::write(
        ws.path().join("Cargo.toml"),
        "[package]\nname = \"wrap-test\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::create_dir_all(ws.path().join("src")).unwrap();
    fs::write(ws.path().join("src/lib.rs"), "pub fn k() -> u8 { 7 }\n").unwrap();
    fs::create_dir_all(ws.path().join("tests")).unwrap();
    fs::write(
        ws.path().join("tests/it.rs"),
        "#[test] fn smoke() { assert_eq!(wrap_test::k(), 7); }\n",
    )
    .unwrap();

    let outer_log = ws.path().join("outer_wrapper.log");
    let outer_wrapper = ws.path().join("outer_wrap.sh");
    fs::write(
        &outer_wrapper,
        format!("#!/bin/sh\necho \"$1\" >> {}\nexec \"$@\"\n", outer_log.display()),
    )
    .unwrap();
    let mut perms = fs::metadata(&outer_wrapper).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&outer_wrapper, perms).unwrap();

    let manifest = ws.path().join("Cargo.toml");
    let pkg_ids = workspace_pkg_ids(&manifest, &target_dir);
    let rec = RecorderSession::create_for_exe(test_bin()).unwrap();
    let mut cmd = Command::new("cargo");
    cmd.args(["check", "--tests", "--manifest-path"])
        .arg(&manifest)
        .args(["--message-format=json", "-j", "1"])
        .env("CARGO_TARGET_DIR", &target_dir)
        .env("RUSTC_WRAPPER", &outer_wrapper);
    rec.apply_to_command(&mut cmd, &[]);
    let out = cmd.output().unwrap();
    assert!(out.status.success(), "stderr: {}", String::from_utf8_lossy(&out.stderr));

    let outer_seen = fs::read_to_string(&outer_log).unwrap();
    assert!(
        outer_seen.contains("anneal-cargo-recorder"),
        "expected outer RUSTC_WRAPPER to wrap anneal-cargo-recorder, got: {outer_seen}"
    );

    let stream = parse_cargo_json_stream(&out.stdout).unwrap();
    let records = load_invocation_records(rec.record_dir()).unwrap();
    let joined = join_artifacts_with_records(&stream, &records, &pkg_ids).unwrap();
    assert_eq!(joined.len(), 3, "expected lib, unit-test harness, and integration test artifacts");
    assert!(joined.iter().any(|j| !j.invocation.is_test && j.artifact.target.kind == ["lib"]));
    assert!(joined.iter().any(|j| j.invocation.is_test && j.artifact.target.kind == ["lib"]));
    assert!(joined.iter().any(|j| j.invocation.is_test && j.artifact.target.kind == ["test"]));
}
