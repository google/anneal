// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-testkit` covering `ToolchainEnv`
//! prebuilt bundle discovery, NDJSON quorum tool detection, empty environment
//! fallbacks, `StagedWorkspace::run_verify` `--prebuilt-dir` injection and
//! override suppression, `VerifyReceipt` `"unsupported"` parsing, and
//! `UbFaultClass` diagnostic classification.

#![forbid(unsafe_code)]

use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    time::Duration,
};

use anneal_testkit::{
    assertions::{VerifyReceipt, assert_rejected},
    oracle_core::{UbFaultClass, classify_ub_fault_detail},
    toolchain::{ToolchainEnv, ToolchainMode, os_args},
    workspace::WorkspaceBuilder,
};

fn create_dummy_file(path: &Path) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(path, b"").expect("write dummy file");
}

#[cfg(unix)]
fn write_executable_sh(path: &Path, body: &str) {
    use std::{io::Write, os::unix::fs::PermissionsExt};

    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create stub parent dirs");
    }
    let mut file = fs::File::create(path).expect("create stub script");
    file.write_all(body.as_bytes()).expect("write stub script");
    file.set_permissions(fs::Permissions::from_mode(0o755)).expect("chmod stub script");
    file.sync_all().expect("sync stub script");
    drop(file);
}

struct BundleScaffold {
    _root: tempfile::TempDir,
    install_root: PathBuf,
    lean: PathBuf,
    capture: PathBuf,
    cli: PathBuf,
    sysroot: PathBuf,
    prebuilt: PathBuf,
}

fn build_bundle_scaffold(with_manifest: bool, quorum_tools: &[&str]) -> BundleScaffold {
    let dir = tempfile::tempdir().expect("tempdir for bundle scaffold");
    let root = fs::canonicalize(dir.path()).expect("canonicalize tempdir");
    let install_root = root.join("install");
    let lean = install_root.join("lean/bin/lean");
    let capture = install_root.join("bin/anneal-rustc-capture");
    let cli = install_root.join("bin/cargo-anneal");
    let sysroot = install_root.join("rust");
    let prebuilt = install_root.join("share/anneal/prebuilt");

    create_dummy_file(&lean);
    create_dummy_file(&capture);
    create_dummy_file(&cli);
    fs::create_dir_all(sysroot.join("lib")).expect("create sysroot lib");
    fs::create_dir_all(&prebuilt).expect("create prebuilt dir");
    if with_manifest {
        fs::write(prebuilt.join("manifest.json"), b"{}").expect("write prebuilt manifest");
    }
    for tool in quorum_tools {
        create_dummy_file(&install_root.join("lean/bin").join(tool));
    }

    BundleScaffold { _root: dir, install_root, lean, capture, cli, sysroot, prebuilt }
}

#[test]
fn toolchain_prebuilt_manifest_ndjson_quorum_and_empty_env_fallback() {
    // 1. Prebuilt directory without `manifest.json` must NOT be reported.
    let no_manifest = build_bundle_scaffold(false, &[]);
    let env_no_manifest = ToolchainEnv::resolve_with_env(
        ToolchainMode::InstalledBundle {
            install_root: no_manifest.install_root.clone(),
            cli_bin: None,
            auditor_bin: None,
        },
        |_| None,
    )
    .expect("resolve bundle without manifest");
    assert_eq!(env_no_manifest.prebuilt_dir, None);

    // 2. Quorum detection requires ALL three tools including `nanoda_bin`.
    let partial_quorum = build_bundle_scaffold(true, &["leanexport", "con-ron"]);
    let env_partial = ToolchainEnv::resolve_with_env(
        ToolchainMode::InstalledBundle {
            install_root: partial_quorum.install_root.clone(),
            cli_bin: None,
            auditor_bin: None,
        },
        |_| None,
    )
    .expect("resolve bundle missing nanoda_bin");
    assert!(!env_partial.has_ndjson_quorum_tools);
    assert_eq!(env_partial.prebuilt_dir, Some(partial_quorum.prebuilt));

    let full_quorum = build_bundle_scaffold(true, &["leanexport", "nanoda_bin", "con-ron"]);
    let env_full = ToolchainEnv::resolve_with_env(
        ToolchainMode::InstalledBundle {
            install_root: full_quorum.install_root.clone(),
            cli_bin: None,
            auditor_bin: None,
        },
        |_| None,
    )
    .expect("resolve bundle with all quorum tools");
    assert!(env_full.has_ndjson_quorum_tools);

    // 3. Empty string overrides (e.g. `ANNEAL_CLI=""`) must fall back to
    //    `cli_bin` rather than canonicalizing `""`.
    let fallback_cli = full_quorum.cli.clone();
    let lean_os = full_quorum.lean.as_os_str().to_os_string();
    let sysroot_os = full_quorum.sysroot.as_os_str().to_os_string();
    let env_empty_cli = ToolchainEnv::resolve_with_env(
        ToolchainMode::WorkspaceBuild {
            cli_bin: Some(fallback_cli.clone()),
            capture_bin: Some(full_quorum.capture.clone()),
            auditor_bin: None,
        },
        |key| match key {
            "ANNEAL_CLI" => Some(OsString::from("")),
            "ANNEAL_LEAN" => Some(lean_os.clone()),
            "ANNEAL_SYSROOT" => Some(sysroot_os.clone()),
            _ => None,
        },
    )
    .expect("empty ANNEAL_CLI must fall back to cli_bin");
    assert_eq!(env_empty_cli.cli, Some(fallback_cli));
}

#[cfg(unix)]
#[test]
fn staged_workspace_run_verify_prebuilt_injection_and_cache_overrides() {
    let scaffold = build_bundle_scaffold(true, &[]);
    let receipt_stub = "#!/bin/sh\nset -eu\nprintf \
        '{\"schema_version\":3,\"status\":\"crate_verified\",\
        \"taint_reasons\":[],\"elaboration_sandbox\":\"linux_bwrap\",\
        \"experimental\":true,\"candidate_features\":[],\
        \"request_sha256\":\"a\",\"capture_sha256\":\"b\",\
        \"capture_binary_sha256\":\"c\",\"toolchain_identity\":{},\
        \"model_manifest_sha256\":\"d\",\"specification_manifest_sha256\":\"e\",\
        \"correspondence_provenance\":{},\"scope\":{},\"selected\":[],\
        \"census\":[],\"sources\":{},\"configuration\":{},\
        \"audit\":{\"replay\":true},\
        \"timing_ms\":{\"capture\":1,\"proof_and_audit\":2,\"total\":3},\
        \"assumptions\":[\"%s\"],\"deferred\":[]}\\n' \"$*\"\nexit 0\n";
    write_executable_sh(&scaffold.cli, receipt_stub);
    write_executable_sh(&scaffold.capture, "#!/bin/sh\nexit 0\n");

    let tools = ToolchainEnv {
        cli: Some(scaffold.cli),
        capture: Some(scaffold.capture),
        auditor: None,
        lean: scaffold.lean,
        lean_bin_dir: scaffold.install_root.join("lean/bin"),
        sysroot: scaffold.sysroot,
        prebuilt_dir: Some(scaffold.prebuilt.clone()),
        has_ndjson_quorum_tools: false,
    };
    let pb_str = scaffold.prebuilt.to_str().expect("UTF-8 prebuilt path");

    let ws = WorkspaceBuilder::new("anneal-testkit-prebuilt-", Duration::from_secs(5))
        .expect("create workspace builder");
    let staged = ws.stage().expect("stage workspace");

    // Without overrides, `run_verify` injects `--prebuilt-dir <pb>`.
    let baseline = staged.run_verify(&tools, &[]).expect("baseline run_verify succeeds");
    let VerifyReceipt::Verified(base_receipt) = baseline.output else {
        panic!("expected verified receipt");
    };
    let base_tokens: Vec<&str> = base_receipt.assumptions[0].split_whitespace().collect();
    assert!(
        base_tokens.windows(2).any(|w| w == ["--prebuilt-dir", pb_str]),
        "expected injected --prebuilt-dir {pb_str}, got {:?}",
        base_tokens
    );

    // Every cache/memory override suppresses auto `--prebuilt-dir` injection.
    let overrides: &[&[&str]] = &[
        &["--no-cache"],
        &["--prebuilt-dir", "/custom/prebuilt"],
        &["--prebuilt-dir=/custom/prebuilt"],
        &["--olean-cache-dir", "/custom/cache"],
        &["--olean-cache-dir=/custom/cache"],
        &["--no-rebuild-bundled"],
        &["--allow-unpinned-lean"],
        &["--lean-memory-mb", "512"],
        &["--lean-memory-mb=512"],
    ];
    for extra in overrides {
        let run = staged.run_verify(&tools, &os_args(extra)).expect("override run_verify succeeds");
        let VerifyReceipt::Verified(receipt) = run.output else {
            panic!("expected verified receipt for {extra:?}");
        };
        let tokens: Vec<&str> = receipt.assumptions[0].split_whitespace().collect();
        assert!(
            !tokens.contains(&pb_str),
            "override {extra:?} must suppress auto prebuilt_dir {pb_str}, got {:?}",
            tokens
        );
    }

    staged.finish(Ok(())).expect("clean up staged workspace");
}

#[test]
fn verify_receipt_unsupported_and_ub_fault_classification_edges() {
    let raw_unsupported = br#"{
        "schema_version": 3,
        "taint_reasons": [],
        "status": "unsupported",
        "phase": "capture",
        "detail": "unsupported inline assembly item"
    }"#;
    let parsed = VerifyReceipt::from_json_slice(raw_unsupported).expect("parse unsupported");
    let failure =
        assert_rejected(&parsed, "unsupported", Some("capture"), "unsupported inline assembly")
            .expect("assert_rejected accepts unsupported");
    assert_eq!(parsed.schema_version(), 3);
    assert_eq!(parsed.status(), "unsupported");
    assert!(parsed.taint_reasons().is_empty());
    assert_eq!(failure.phase, "capture");

    assert_eq!(
        classify_ub_fault_detail("Undefined Behavior: returning from diverging call"),
        UbFaultClass::UnreachableOrNoUnwind
    );
    assert_eq!(
        classify_ub_fault_detail("Tree Borrows permission violation during retag"),
        UbFaultClass::PointerOrMemoryAccess
    );
    assert_eq!(
        classify_ub_fault_detail("MIR evaluation read of dead _0 return place"),
        UbFaultClass::InvalidValueOrUninit
    );
}
