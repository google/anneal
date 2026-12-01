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

#[test]
fn verify_cargo_cli_enforces_build_script_and_profile_policies() {
    let ws = tempfile::tempdir().unwrap();
    let target_dir = ws.path().join("target");
    let bogus_capture = ws.path().join("missing-capture");
    let bogus_sysroot = ws.path().join("missing-sysroot");
    let bogus_lean = ws.path().join("missing-lean");
    fs::write(
        ws.path().join("Cargo.toml"),
        "[package]\nname = \"cli-v\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::write(ws.path().join("build.rs"), "fn main() {}\n").unwrap();
    fs::create_dir_all(ws.path().join("src")).unwrap();
    fs::write(ws.path().join("src/lib.rs"), "pub fn id(x: u8) -> u8 { x }\n").unwrap();
    fs::create_dir_all(ws.path().join("proof")).unwrap();
    fs::write(ws.path().join("proof/Spec.lean"), "-- spec\n").unwrap();
    fs::write(ws.path().join("proof/Proof.lean"), "-- proof\n").unwrap();

    // Missing build-script opt-in fails closed with JSON receipt.
    let out1 = Command::new(test_bin())
        .args(["verify", "--manifest-path"])
        .arg(ws.path().join("Cargo.toml"))
        .args(["--proof-dir"])
        .arg(ws.path().join("proof"))
        .args(["--format", "json", "cargo", "--", "--target-dir"])
        .arg(&target_dir)
        .output()
        .unwrap();
    assert_eq!(out1.status.code(), Some(2));
    let v1: serde_json::Value = serde_json::from_slice(&out1.stdout).unwrap();
    assert_eq!(v1["status"], "tool_failed");
    assert!(
        v1["detail"].as_str().unwrap_or("").contains("build script blocked"),
        "unexpected detail: {v1}"
    );

    // Mismatched [capture_profile] in anneal.toml fails closed before capture.
    fs::write(
        ws.path().join("anneal.toml"),
        "schema_version = 1\n[capture_profile]\npanic = \"abort\"\n[build_scripts]\n\
         policy = \"allow\"\n[[unit]]\nname = \"u\"\ncrate_name = \"cli_v\"\n\
         spec_files = [\"Spec=proof/Spec.lean\"]\nproof_files = [\"Proof=proof/Proof.lean\"]\n",
    )
    .unwrap();
    let out2 = Command::new(test_bin())
        .args(["verify", "--manifest-path"])
        .arg(ws.path().join("Cargo.toml"))
        .args(["--format", "json", "cargo", "--refresh-cargo", "--", "--target-dir"])
        .arg(&target_dir)
        .output()
        .unwrap();
    assert_eq!(out2.status.code(), Some(2));
    let v2: serde_json::Value = serde_json::from_slice(&out2.stdout).unwrap();
    assert!(
        v2["detail"].as_str().unwrap_or("").contains("panic = \"abort\""),
        "unexpected detail: {v2}"
    );

    // Matching anneal.toml reaches verifier stage after full Cargo join.
    fs::write(
        ws.path().join("anneal.toml"),
        "schema_version = 1\n[capture_profile]\noverflow_checks = true\npanic = \"unwind\"\n\
         [build_scripts]\npolicy = \"allow\"\n[[unit]]\nname = \"u\"\ncrate_name = \"cli_v\"\n\
         spec_files = [\"Spec=proof/Spec.lean\"]\nproof_files = [\"Proof=proof/Proof.lean\"]\n",
    )
    .unwrap();
    let out3 = Command::new(test_bin())
        .args(["verify", "--manifest-path"])
        .arg(ws.path().join("Cargo.toml"))
        .args(["--capture"])
        .arg(&bogus_capture)
        .args(["--sysroot"])
        .arg(&bogus_sysroot)
        .args(["--lean"])
        .arg(&bogus_lean)
        .args(["--format", "json", "cargo", "--refresh-cargo", "--", "--target-dir"])
        .arg(&target_dir)
        .output()
        .unwrap();
    assert_eq!(out3.status.code(), Some(2));
    let v3: serde_json::Value = serde_json::from_slice(&out3.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid stdout JSON ({e}); stdout={:?} stderr={:?}",
            String::from_utf8_lossy(&out3.stdout),
            String::from_utf8_lossy(&out3.stderr)
        )
    });
    assert_eq!(v3["units"][0]["name"], "u");
    assert_eq!(v3["units"][0]["disposition"], "tool_failed");
}

#[test]
fn verify_cargo_claim_cache_hits_and_invalidates_across_edits() {
    use std::sync::atomic::{AtomicUsize, Ordering};

    use cargo_anneal::cargo_passthrough::{
        cache::ToolFingerprint,
        runner::{CargoVerifyOptions, UnitDisposition, UnitRunResult, run_cargo_verify},
    };

    let ws = tempfile::tempdir().unwrap();
    let target_dir = ws.path().join("target");
    fs::write(
        ws.path().join("Cargo.toml"),
        "[package]\nname = \"cache-v\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::create_dir_all(ws.path().join("src")).unwrap();
    fs::write(ws.path().join("src/lib.rs"), "pub fn f() -> u8 { 1 }\n").unwrap();
    fs::create_dir_all(ws.path().join("proof")).unwrap();
    fs::write(ws.path().join("proof/Spec.lean"), "-- s1\n").unwrap();
    fs::write(ws.path().join("proof/Proof.lean"), "-- p1\n").unwrap();
    fs::write(
        ws.path().join("anneal.toml"),
        "schema_version = 1\n[[unit]]\nname = \"main\"\ncrate_name = \"cache_v\"\n\
         spec_files = [\"Spec=proof/Spec.lean\"]\nproof_files = [\"Proof=proof/Proof.lean\"]\n",
    )
    .unwrap();

    let cache_dir = ws.path().join("claim-cache");
    let fp = ToolFingerprint {
        capture_sha256: "cap1".to_owned(),
        lean_id: "lean1".to_owned(),
        sysroot_id: None,
        prebuilt_id: None,
    };
    let opts = CargoVerifyOptions {
        manifest_path: ws.path().join("Cargo.toml"),
        anneal_config: None,
        explicit_request: None,
        explicit_proof_dir: None,
        refresh_cargo: true,
        allow_build_script: false,
        no_cache: false,
        fast_check: false,
        cargo_bin: None,
        recorder_exe: Some(test_bin().to_path_buf()),
        claim_cache_dir: Some(cache_dir),
        extra_cargo_args: vec![
            "--target-dir".to_owned(),
            target_dir.to_string_lossy().into_owned(),
        ],
        extra_unstable_features: Vec::new(),
    };
    let calls = AtomicUsize::new(0);
    let run_once = |o: &CargoVerifyOptions| {
        run_cargo_verify(o, Some(&fp), |_u| {
            calls.fetch_add(1, Ordering::SeqCst);
            Ok(UnitRunResult::Verified(serde_json::json!({ "status": "verified" })))
        })
        .unwrap()
    };

    let r1 = run_once(&opts);
    assert_eq!(r1.cache_misses, 1);
    assert_eq!(r1.cache_hits, 0);
    assert_eq!(calls.load(Ordering::SeqCst), 1);

    // Second run with `--refresh-cargo` hits ClaimCache cleanly without
    // re-running the verifier.
    let r2 = run_once(&opts);
    assert_eq!(r2.cache_hits, 1);
    assert_eq!(r2.units[0].disposition, UnitDisposition::Cached);
    assert_eq!(calls.load(Ordering::SeqCst), 1);

    // Editing `.lean` invalidates cache.
    fs::write(ws.path().join("proof/Spec.lean"), "-- s2\n").unwrap();
    let r3 = run_once(&opts);
    assert_eq!(r3.cache_misses, 1);
    assert_eq!(calls.load(Ordering::SeqCst), 2);
}

#[test]
fn passthrough_curated_verbs_json_stream_keep_going_and_clippy() {
    let ws = tempfile::tempdir().unwrap();
    let target_dir = ws.path().join("target");
    fs::write(
        ws.path().join("Cargo.toml"),
        "[package]\nname = \"pt-demo\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
    )
    .unwrap();
    fs::create_dir_all(ws.path().join("src")).unwrap();
    fs::write(
        ws.path().join("src/lib.rs"),
        "pub fn ok(x: u32) -> u32 { x }\n#[test]\nfn emits_marker() { println!(\"RAN_TEST_MARKER\"); }\n",
    )
    .unwrap();

    // Non-allowlisted Cargo verbs fail closed cleanly with exit 2.
    let bad = Command::new(test_bin()).args(["doc"]).output().unwrap();
    assert_eq!(bad.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&bad.stderr).contains("curated passthrough allowlist"),
        "stderr: {}",
        String::from_utf8_lossy(&bad.stderr)
    );

    // `check --message-format=json` with `--anneal-keep-going` keeps stdout
    // as clean Cargo NDJSON lines and exits 3 when verification fails/missing.
    let out_json = Command::new(test_bin())
        .args(["check", "--manifest-path"])
        .arg(ws.path().join("Cargo.toml"))
        .args(["--message-format=json", "--anneal-keep-going", "--target-dir"])
        .arg(&target_dir)
        .output()
        .unwrap();
    assert_eq!(out_json.status.code(), Some(3));
    let stdout_str = String::from_utf8(out_json.stdout).unwrap();
    assert!(!stdout_str.trim().is_empty());
    for line in stdout_str.lines() {
        let obj: serde_json::Value = serde_json::from_str(line).unwrap();
        assert!(obj.get("reason").is_some(), "expected Cargo JSON line: {line}");
    }

    // `test` stops fail-closed before executing tests when Anneal is
    // unconfigured; `--anneal-keep-going` runs tests and still exits 3.
    let test_blocked = Command::new(test_bin())
        .args(["test", "--manifest-path"])
        .arg(ws.path().join("Cargo.toml"))
        .args(["--target-dir"])
        .arg(&target_dir)
        .args(["--", "--nocapture"])
        .output()
        .unwrap();
    assert_eq!(test_blocked.status.code(), Some(2));
    assert!(!String::from_utf8_lossy(&test_blocked.stderr).contains("RAN_TEST_MARKER"));

    let test_kg = Command::new(test_bin())
        .args(["test", "--anneal-keep-going", "--manifest-path"])
        .arg(ws.path().join("Cargo.toml"))
        .args(["--target-dir"])
        .arg(&target_dir)
        .args(["--", "--nocapture"])
        .output()
        .unwrap();
    assert_eq!(test_kg.status.code(), Some(3));
    assert!(
        String::from_utf8_lossy(&test_kg.stderr).contains("RAN_TEST_MARKER"),
        "stderr: {}",
        String::from_utf8_lossy(&test_kg.stderr)
    );

    // Sequential `clippy` propagates clippy-driver failure before Anneal.
    fs::write(ws.path().join("src/lib.rs"), "pub fn bad(x: u32) -> bool { x == x }\n").unwrap();
    let clippy_err = Command::new(test_bin())
        .args(["clippy", "--manifest-path"])
        .arg(ws.path().join("Cargo.toml"))
        .args(["--target-dir"])
        .arg(&target_dir)
        .args(["--", "-D", "clippy::eq_op"])
        .output()
        .unwrap();
    assert_eq!(clippy_err.status.code(), Some(101));
}
