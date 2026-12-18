// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-testkit`: `ToolchainEnv` fallback lookups,
//! cache/root discovery, `WorkspaceBuilder` `run.json` and `run_verify` /
//! `run_capture` CLI forwarding, and `run_in_simulated_nix_store` binds/env.

#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    ffi::{OsStr, OsString},
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};

use anneal_testkit::{
    SimulatedStoreConfig, ToolchainEnv, ToolchainMode, WorkspaceBuilder, run_in_simulated_nix_store,
};
use serde_json::Value;

fn touch_file(path: &Path) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create parent dirs");
    }
    fs::write(path, b"").expect("touch file");
}

fn write_stub(path: &Path, body: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create stub parent dirs");
    }
    let status = Command::new("/bin/sh")
        .arg("-c")
        .arg("printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"")
        .arg("sh")
        .arg(body)
        .arg(path)
        .status()
        .expect("spawn /bin/sh to stage stub");
    assert!(status.success(), "stage stub {} failed", path.display());
}

fn canon(path: &Path) -> PathBuf {
    fs::canonicalize(path).expect("canonicalize path")
}

#[test]
fn toolchain_env_fallbacks_repo_root_and_cache_paths() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let root = tmp.path();

    let cli_bin = root.join("bin/cargo-anneal");
    let cap_bin = root.join("other_bin/anneal-rustc-capture");
    let aud_bin = root.join("bin/anneal-audit");
    let lean_bin = root.join("bin/lean");
    touch_file(&cli_bin);
    touch_file(&cap_bin);
    touch_file(&aud_bin);
    touch_file(&lean_bin);

    let inst_root = root.join("installed");
    let sr1 = root.join("sysroot1");
    let sr2 = root.join("sysroot2");
    fs::create_dir_all(&inst_root).expect("inst_root");
    fs::create_dir_all(sr1.join("lib")).expect("sr1 lib");
    fs::create_dir_all(sr2.join("lib")).expect("sr2 lib");

    // Populate both `Library/Caches/anneal/toolchain` and `anneal/toolchain`.
    let home_lib = root.join("home_lib");
    let lean_lib = home_lib.join("Library/Caches/anneal/toolchain/v1/lean/bin/lean");
    touch_file(&lean_lib);
    let home_dir = root.join("home_dir");
    let lean_dir = home_dir.join("anneal/toolchain/v1/lean/bin/lean");
    touch_file(&lean_dir);

    // Missing `trusted/lean/lean-toolchain` fails `repo_root_from_manifest`.
    let bad_manifest = root.join("bad_repo/tests/foo");
    fs::create_dir_all(&bad_manifest).expect("bad manifest");
    touch_file(&root.join("bad_repo/Cargo.toml"));
    let bad_root_err = ToolchainEnv::repo_root_from_manifest(&bad_manifest);

    // `WorkspaceBuild` MVP env vars and `ANNEAL_TEST_RUST_SYSROOT` fallback.
    let mut env1: BTreeMap<&str, OsString> = BTreeMap::new();
    env1.insert("ANNEAL_MVP_CLI", cli_bin.as_os_str().to_owned());
    env1.insert("ANNEAL_MVP_CAPTURE", cap_bin.as_os_str().to_owned());
    env1.insert("ANNEAL_MVP_LEAN", lean_bin.as_os_str().to_owned());
    env1.insert("ANNEAL_TEST_RUST_SYSROOT", sr1.as_os_str().to_owned());
    let mode_ws =
        ToolchainMode::WorkspaceBuild { cli_bin: None, capture_bin: None, auditor_bin: None };
    let res1 = ToolchainEnv::resolve_with_env(mode_ws, |k| env1.get(k).cloned()).expect("ws env");

    // `InstalledBundle` `ANNEAL_TEST_AUDITOR`, `Library/Caches`, and sysroot.
    let mut env2: BTreeMap<&str, OsString> = BTreeMap::new();
    env2.insert("ANNEAL_TEST_AUDITOR", aud_bin.as_os_str().to_owned());
    env2.insert("HOME", home_lib.as_os_str().to_owned());
    env2.insert("ANNEAL_MVP_SYSROOT", sr2.as_os_str().to_owned());
    let mode_inst = ToolchainMode::InstalledBundle {
        install_root: inst_root.clone(),
        cli_bin: None,
        auditor_bin: None,
    };
    let res2 =
        ToolchainEnv::resolve_with_env(mode_inst, |k| env2.get(k).cloned()).expect("inst lib");

    // `HOME/anneal/toolchain` discovery fallback.
    let mut env3: BTreeMap<&str, OsString> = BTreeMap::new();
    env3.insert("HOME", home_dir.as_os_str().to_owned());
    env3.insert("ANNEAL_MVP_SYSROOT", sr2.as_os_str().to_owned());
    let mode_inst2 = ToolchainMode::InstalledBundle {
        install_root: inst_root,
        cli_bin: None,
        auditor_bin: None,
    };
    let res3 =
        ToolchainEnv::resolve_with_env(mode_inst2, |k| env3.get(k).cloned()).expect("inst dir");

    let exp_cli = canon(&cli_bin);
    let exp_cap = canon(&cap_bin);
    let exp_aud = canon(&aud_bin);
    let exp_lean = canon(&lean_bin);
    let exp_lib_lean = canon(&lean_lib);
    let exp_dir_lean = canon(&lean_dir);
    let exp_sr1 = canon(&sr1);
    let exp_sr2 = canon(&sr2);
    drop(tmp);

    assert!(bad_root_err.is_err());
    assert_eq!(res1.cli, Some(exp_cli));
    assert_eq!(res1.capture, Some(exp_cap));
    assert_eq!(res1.lean, exp_lean);
    assert_eq!(res1.sysroot, exp_sr1);
    assert_eq!(res2.auditor, Some(exp_aud));
    assert_eq!(res2.lean, exp_lib_lean);
    assert_eq!(res2.sysroot, exp_sr2);
    assert_eq!(res3.lean, exp_dir_lean);
}

#[test]
fn staged_workspace_run_json_verify_and_capture_cli_forwarding() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let root = tmp.path();

    let cli_stub = root.join("cli.sh");
    let cap_stub = root.join("capture.sh");
    let lean_bin = root.join("lean/bin/lean");
    let sysroot = root.join("sysroot");
    let log_verify = root.join("verify.log");
    let log_capture = root.join("capture.log");
    touch_file(&lean_bin);
    fs::create_dir_all(sysroot.join("lib")).expect("sysroot lib");

    let verify_receipt = serde_json::json!({
        "schema_version": 3,
        "taint_reasons": [],
        "status": "tool_failed",
        "phase": "capture",
        "detail": "ok"
    })
    .to_string();
    let cli_body = format!(
        "#!/bin/sh\n{{\n  for a in \"$@\"; do printf '%s\\n' \"$a\"; done\n}} > '{}'\n\
         printf '%s\\n' '{}'\nexit 0\n",
        log_verify.display(),
        verify_receipt
    );
    write_stub(&cli_stub, &cli_body);

    let capture_json = r#"{"status":"tool_failed","diagnostics":[],"unsupported":[]}"#;
    let cap_body = format!(
        "#!/bin/sh\n{{\n  printf 'PATH=%s\\n' \"$PATH\"\n  \
         for a in \"$@\"; do printf '%s\\n' \"$a\"; done\n}} > '{}'\n\
         printf '%s\\n' '{}'\nexit 0\n",
        log_capture.display(),
        capture_json
    );
    write_stub(&cap_stub, &cap_body);

    let ws = WorkspaceBuilder::new("testkit-cli-", Duration::from_secs(10)).expect("ws builder");
    let staged = ws.stage().expect("stage ws");

    let run_json_txt =
        fs::read_to_string(staged.root_dir().join("run.json")).expect("read run.json");
    let run_json: Value = serde_json::from_str(&run_json_txt).expect("parse run.json");
    let expected_store = staged.store_dir().to_str().expect("store_dir str").to_owned();

    let cap_canon = canon(&cap_stub);
    let lean_canon = canon(&lean_bin);
    let sr_canon = canon(&sysroot);
    let tools = ToolchainEnv {
        cli: Some(canon(&cli_stub)),
        capture: Some(cap_canon.clone()),
        auditor: None,
        lean: lean_canon.clone(),
        lean_bin_dir: lean_canon.parent().expect("lean dir").to_path_buf(),
        sysroot: sr_canon.clone(),
        prebuilt_dir: None,
        has_ndjson_quorum_tools: false,
    };

    let v_run = staged.run_verify(&tools, &[OsStr::new("--extra")]).expect("run_verify");
    let c_run = staged.run_capture(&tools, &[OsStr::new("--cap-flag")]).expect("run_capture");
    let verify_lines = fs::read_to_string(&log_verify).expect("read verify log");
    let capture_lines = fs::read_to_string(&log_capture).expect("read capture log");
    drop(staged);
    drop(tmp);

    assert_eq!(run_json["store_dir"].as_str(), Some(expected_store.as_str()));
    assert_eq!(v_run.output.status(), "tool_failed");
    assert_eq!(c_run.output.status(), "tool_failed");

    let v_args: Vec<&str> = verify_lines.lines().collect();
    assert!(
        v_args.windows(2).any(|w| w == ["--capture", cap_canon.to_str().unwrap()]),
        "{v_args:?}"
    );
    assert!(v_args.windows(2).any(|w| w == ["--lean", lean_canon.to_str().unwrap()]), "{v_args:?}");
    assert!(
        v_args.windows(2).any(|w| w == ["--sysroot", sr_canon.to_str().unwrap()]),
        "{v_args:?}"
    );
    assert!(v_args.contains(&"--extra"), "{v_args:?}");

    let c_args: Vec<&str> = capture_lines.lines().collect();
    assert_eq!(c_args.first().copied(), Some("PATH=/usr/bin:/bin"));
    assert!(
        c_args.windows(2).any(|w| w == ["--sysroot", sr_canon.to_str().unwrap()]),
        "{c_args:?}"
    );
    assert!(c_args.contains(&"--cap-flag"), "{c_args:?}");
}

#[test]
fn simulated_nix_store_binds_host_exe_extra_ro_and_env() {
    if !Path::new("/usr/bin/bwrap").is_file() {
        return;
    }
    let tmp = tempfile::tempdir().expect("tempdir");
    let host_exe = tmp.path().join("probe.sh");
    let host_ro = tmp.path().join("ro.txt");
    fs::write(&host_ro, b"ro-payload").expect("write ro file");
    write_stub(
        &host_exe,
        "#!/bin/sh\nprintf 'ENV=%s\\nRO=%s\\n' \"$TEST_STORE_ENV\" \"$(cat /custom_ro)\"\nexit 0\n",
    );

    let ws = WorkspaceBuilder::new("testkit-bwrap-", Duration::from_secs(10)).expect("ws builder");
    let staged = ws.stage().expect("stage ws");
    let cfg = SimulatedStoreConfig {
        extra_ro_binds: vec![(host_ro, PathBuf::from("/custom_ro"))],
        environment: vec![("TEST_STORE_ENV".into(), "ok_val".into())],
    };
    let outcome = run_in_simulated_nix_store(&staged, &host_exe, &[], &cfg).expect("bwrap run");
    let stdout = String::from_utf8_lossy(&outcome.stdout).into_owned();
    let exit_code = outcome.expect_code(0);
    drop(staged);
    drop(tmp);

    assert!(exit_code.is_ok(), "{exit_code:?}");
    assert!(stdout.contains("ENV=ok_val"), "{stdout}");
    assert!(stdout.contains("RO=ro-payload"), "{stdout}");
}
