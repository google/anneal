// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `anneal_testkit`: `ReadOnlyTreeGuard::disarm`, staged
//! `run_capture`/`run_audit` wiring and diagnostics, `finish_with_options`
//! failure-text retention, `copy_to_work` dangling-symlink handling,
//! `resolve_destination` `..` handling, `cargo_subcommand_invocation` symlink
//! reuse/errors, `ToolchainEnv` fallback discovery, `lean_prefix` directory
//! validation, simulated `/nix/store` missing executable errors, and non-UTF-8
//! ELF64 `PT_INTERP` inspection.

#![cfg(target_os = "linux")]
#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    ffi::{OsStr, OsString},
    fs,
    io::Write,
    os::unix::fs::{MetadataExt, PermissionsExt, symlink},
    path::Path,
    process::{Command, Stdio},
    time::Duration,
};

use anneal_testkit::{
    CaptureStatus, SimulatedStoreConfig, ToolchainEnv, ToolchainMode, WorkspaceBuilder,
    cargo_subcommand_invocation, inspect_elf64, lean_prefix, run_in_simulated_nix_store,
    store_sim::{Elf64Spec, build_elf64_image},
};

fn stage_executable_via_sh(path: &Path, script: &[u8]) {
    let mut child = Command::new("/bin/sh")
        .arg("-ceu")
        .arg("cat > \"$1\" && chmod 0755 \"$1\"")
        .arg("sh")
        .arg(path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn sh to stage executable");
    child.stdin.take().expect("piped stdin").write_all(script).expect("write script");
    let out = child.wait_with_output().expect("wait for sh");
    assert!(out.status.success(), "stage executable failed: {:?}", out);
}

fn dummy_tools(root: &Path, capture: Option<&Path>, auditor: Option<&Path>) -> ToolchainEnv {
    let lean = root.join("lean");
    let sysroot = root.join("sysroot");
    fs::create_dir_all(sysroot.join("lib")).expect("create sysroot/lib");
    fs::write(&lean, b"lean").expect("write dummy lean");
    ToolchainEnv {
        cli: None,
        capture: capture.map(Path::to_path_buf),
        auditor: auditor.map(Path::to_path_buf),
        lean,
        lean_bin_dir: root.to_path_buf(),
        sysroot,
        has_ndjson_quorum_tools: false,
    }
}

#[test]
fn workspace_disarm_retention_copy_and_dangling_symlink_edges() {
    // Disarming on keep_sandbox retains 0o555 store permissions; clean up
    // manually after reading permissions.
    let mut ws = WorkspaceBuilder::new("testkit-disarm-", Duration::from_secs(5)).expect("new ws");
    let root_path = ws.root_dir().to_path_buf();
    let pkg_dir = ws
        .add_store_package("frozen-pkg", true, |pkg| {
            fs::write(pkg.join("data.txt"), b"ok").map_err(|e| format!("{e}"))
        })
        .expect("add frozen pkg");
    let staged = ws.stage().expect("stage");
    staged.finish_with_options(Ok(()), true, None).expect("keep sandbox");
    let mode = fs::metadata(&pkg_dir).expect("pkg metadata").permissions().mode() & 0o777;
    fs::set_permissions(&pkg_dir, fs::Permissions::from_mode(0o755)).expect("chmod pkg");
    let _ = fs::set_permissions(pkg_dir.join("data.txt"), fs::Permissions::from_mode(0o644));
    fs::remove_dir_all(&root_path).expect("remove retained sandbox");
    assert_eq!(mode, 0o555);

    // Pre-creating failure.txt as a directory preserves original error and
    // records the write failure message; exporting through `blocker/../out`
    // exercises `Component::ParentDir` popping in `resolve_destination`.
    let diag_dir = tempfile::tempdir().expect("diag tempdir");
    fs::write(diag_dir.path().join("blocker"), b"not-a-dir").expect("write blocker");
    let ws = WorkspaceBuilder::new("testkit-failtxt-", Duration::from_secs(5)).expect("new ws");
    let root_path = ws.root_dir().to_path_buf();
    let staged = ws.stage().expect("stage");
    fs::create_dir(staged.root_dir().join("failure.txt")).expect("mkdir failure.txt");
    let err = staged
        .finish_with_options::<()>(
            Err("orig-failure".into()),
            false,
            Some(&diag_dir.path().join("blocker/../out")),
        )
        .expect_err("expected failure");
    fs::remove_dir_all(&root_path).expect("cleanup retained failure sandbox");
    assert!(err.contains("orig-failure"), "missing orig error: {err}");
    assert!(err.contains("retain failure text:"), "missing retain note: {err}");
    assert!(err.contains("evidence exported to"), "missing export note: {err}");

    // Dangling symlinks are preserved in `copy_to_work` without canonicalizing.
    let src_dir = tempfile::tempdir().expect("src tempdir");
    let dangling = src_dir.path().join("dangling");
    symlink("missing-target", &dangling).expect("create dangling symlink");

    let mut ws = WorkspaceBuilder::new("testkit-copy-", Duration::from_secs(5)).expect("new ws");
    ws.copy_to_work(&dangling, Path::new("copied_link")).expect("copy dangling symlink");
    let link_meta =
        fs::symlink_metadata(ws.work_dir().join("copied_link")).expect("symlink metadata");
    assert!(link_meta.file_type().is_symlink());
    assert_eq!(
        fs::read_link(ws.work_dir().join("copied_link")).expect("read_link"),
        Path::new("missing-target")
    );
    ws.stage().expect("stage").finish_with_options(Ok(()), false, None).expect("clean");
}

#[test]
fn workspace_run_capture_and_run_audit_wiring_and_parse_errors() {
    let stub_dir = tempfile::tempdir().expect("stub tempdir");
    let cap_ok = stub_dir.path().join("cap-ok");
    let aud_ok = stub_dir.path().join("aud-ok");
    let bad_bin = stub_dir.path().join("emit-bad-json");

    stage_executable_via_sh(
        &cap_ok,
        b"#!/bin/sh\nprintf '{\"status\":\"captured\",\"capture\":\"%s\",\"lean\":\"l\",\
          \"selected_count\":0,\"census_count\":0,\"source_count\":0}\\n' \"$LD_LIBRARY_PATH\"\n",
    );
    stage_executable_via_sh(
        &aud_ok,
        b"#!/bin/sh\nprintf '{\"graph\":{},\"declarations\":[],\"kernelDeclarations\":0,\
          \"replayedDeclarations\":0,\"checkedAlternateProofs\":0,\"compilerOnlyNames\":0,\
          \"reachableDeclarations\":0,\"axioms\":[],\"replay\":true,\
          \"toolchain\":\"%s|%s|%s|%s\",\"guarantee\":\"g\",\"vettedModules\":[],\
          \"candidateFeatures\":{}}\\n' \"$1\" \"$2\" \"$3\" \"$4\"\n",
    );
    stage_executable_via_sh(&bad_bin, b"#!/bin/sh\nprintf 'not-json\\n'\n");

    let ws = WorkspaceBuilder::new("testkit-run-", Duration::from_secs(5)).expect("new ws");
    let staged = ws.stage().expect("stage");

    let tools_ok = dummy_tools(stub_dir.path(), Some(&cap_ok), Some(&aud_ok));
    let cap_run = staged.run_capture(&tools_ok, &[]).expect("run_capture ok");
    let CaptureStatus::Captured(cap_status) = cap_run.output else {
        panic!("expected Captured status");
    };
    assert_eq!(cap_status.capture, tools_ok.sysroot.join("lib"));

    let aud_run = staged.run_audit(&tools_ok, &[OsStr::new("extra")]).expect("run_audit ok");
    assert_eq!(
        aud_run.output.toolchain,
        format!("--lean|{}|--json|extra", tools_ok.lean.display())
    );

    let tools_bad = dummy_tools(stub_dir.path(), Some(&bad_bin), Some(&bad_bin));
    let cap_err = staged.run_capture(&tools_bad, &[]).expect_err("expected capture JSON err");
    assert!(cap_err.contains("parse capture status JSON"), "got: {cap_err}");
    assert!(cap_err.contains("child exited:"), "missing process describe in: {cap_err}");

    let aud_err = staged.run_audit(&tools_bad, &[]).expect_err("expected audit JSON err");
    assert!(aud_err.contains("strict parse anneal-audit JSON report"), "got: {aud_err}");
    assert!(aud_err.contains("child exited:"), "missing process describe in: {aud_err}");

    staged.finish_with_options(Ok(()), false, None).expect("clean");
}

#[test]
fn toolchain_symlink_reuse_replace_err_installed_bundle_and_fallbacks() {
    let dir = tempfile::tempdir().expect("toolchain tempdir");
    let bin = dir.path().join("tool-bin");
    stage_executable_via_sh(&bin, b"#!/bin/sh\nexit 0\n");

    // Calling cargo_subcommand_invocation twice reuses the identical symlink.
    let work_reuse = dir.path().join("work-reuse");
    fs::create_dir_all(&work_reuse).expect("mkdir work-reuse");
    cargo_subcommand_invocation(Path::new("cargo"), "anneal", &bin, &work_reuse)
        .expect("first symlink stage");
    let staged_link = work_reuse.join("cargo-home/bin/cargo-anneal");
    let m1 = fs::symlink_metadata(&staged_link).expect("stat1");
    cargo_subcommand_invocation(Path::new("cargo"), "anneal", &bin, &work_reuse)
        .expect("second symlink stage");
    let m2 = fs::symlink_metadata(&staged_link).expect("stat2");
    assert_eq!((m1.dev(), m1.ino()), (m2.dev(), m2.ino()));

    // Pre-creating the target path as a directory yields a `replace ` error.
    let work_dir_collision = dir.path().join("work-collision");
    fs::create_dir_all(work_dir_collision.join("cargo-home/bin/cargo-anneal"))
        .expect("mkdir cargo-anneal dir");
    let err = cargo_subcommand_invocation(Path::new("cargo"), "anneal", &bin, &work_dir_collision)
        .expect_err("expected replace failure");
    assert!(err.contains("replace "), "got: {err}");

    // InstalledBundle fails closed if bin/anneal-rustc-capture is a directory.
    let install_root = dir.path().join("install-root");
    fs::create_dir_all(install_root.join("bin/anneal-rustc-capture")).expect("mkdir capture dir");
    fs::create_dir_all(install_root.join("lean/bin")).expect("mkdir lean/bin");
    fs::write(install_root.join("lean/bin/lean"), b"lean").expect("write lean");
    fs::create_dir_all(install_root.join("rust/lib")).expect("mkdir rust/lib");
    let err = ToolchainEnv::resolve_with_env(
        ToolchainMode::InstalledBundle { install_root, cli_bin: None, auditor_bin: None },
        |_| None,
    )
    .expect_err("expected directory capture error");
    assert!(err.contains("expected installed anneal-rustc-capture to be a file at"), "{err}");

    // `$HOME/.cache/anneal/toolchain` and `$HOME/.elan/...` fallbacks resolve.
    let sysroot = dir.path().join("sysroot");
    fs::create_dir_all(sysroot.join("lib")).expect("mkdir sysroot/lib");

    let home_cache = dir.path().join("home-cache");
    let cached_lean = home_cache.join(".cache/anneal/toolchain/dist/lean/bin/lean");
    fs::create_dir_all(cached_lean.parent().unwrap()).expect("mkdir cached lean");
    fs::write(&cached_lean, b"lean").expect("write cached lean");
    let env_cache = BTreeMap::from([
        ("HOME", home_cache.as_os_str().to_os_string()),
        ("ANNEAL_SYSROOT", sysroot.as_os_str().to_os_string()),
    ]);
    let resolved_cache = ToolchainEnv::resolve_with_env(
        ToolchainMode::WorkspaceBuild { cli_bin: None, capture_bin: None, auditor_bin: None },
        |k| env_cache.get(k).cloned(),
    )
    .expect("resolve cached lean");
    assert_eq!(resolved_cache.lean, fs::canonicalize(&cached_lean).expect("canon cached"));

    let home_elan = dir.path().join("home-elan");
    let elan_lean = home_elan.join(".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean");
    fs::create_dir_all(elan_lean.parent().unwrap()).expect("mkdir elan lean");
    fs::write(&elan_lean, b"lean").expect("write elan lean");
    let env_elan: BTreeMap<&str, OsString> = BTreeMap::from([
        ("HOME", home_elan.as_os_str().to_os_string()),
        ("ANNEAL_SYSROOT", sysroot.as_os_str().to_os_string()),
    ]);
    let resolved_elan = ToolchainEnv::resolve_with_env(
        ToolchainMode::WorkspaceBuild { cli_bin: None, capture_bin: None, auditor_bin: None },
        |k| env_elan.get(k).cloned(),
    )
    .expect("resolve elan lean");
    assert_eq!(resolved_elan.lean, fs::canonicalize(&elan_lean).expect("canon elan"));

    // `lean_prefix` rejects a non-directory path printed by
    // `lean --print-prefix`.
    let regular_file = dir.path().join("not-a-dir");
    fs::write(&regular_file, b"file").expect("write regular file");
    let stub_lean = dir.path().join("stub-lean");
    let script = format!("#!/bin/sh\nprintf '%s\\n' '{}'\n", regular_file.display());
    stage_executable_via_sh(&stub_lean, script.as_bytes());
    let err = lean_prefix(&stub_lean).expect_err("expected non-dir prefix error");
    assert!(err.contains("expected Lean prefix to be a directory at"), "got: {err}");
}

#[test]
fn store_sim_missing_executable_and_non_utf8_pt_interp_edges() {
    if Path::new("/usr/bin/bwrap").is_file() {
        let ws = WorkspaceBuilder::new("testkit-sim-", Duration::from_secs(5)).expect("new ws");
        let staged = ws.stage().expect("stage");
        let sim_err = run_in_simulated_nix_store(
            &staged,
            Path::new("/nix/store/missing/bin/tool"),
            &[],
            &SimulatedStoreConfig::default(),
        )
        .expect_err("expected missing store executable failure");
        assert!(sim_err.contains("canonicalize staged store executable "), "got: {sim_err}");
        staged.finish_with_options(Ok(()), false, None).expect("clean");
    }

    let elf_dir = tempfile::tempdir().expect("elf tempdir");
    let sentinel = b"/lib/XX/ld.so";
    let mut bytes = build_elf64_image(&Elf64Spec {
        pt_interp: Some("/lib/XX/ld.so".into()),
        ..Elf64Spec::default()
    });
    let pos = bytes
        .windows(sentinel.len())
        .position(|w| w == sentinel)
        .expect("locate PT_INTERP placeholder");
    bytes[pos + 5] = 0xff;
    bytes[pos + 6] = 0xfe;
    let elf_path = elf_dir.path().join("bad-interp.elf");
    fs::write(&elf_path, &bytes).expect("write ELF");
    let info = inspect_elf64(&elf_path).expect("inspect ELF with non-UTF-8 PT_INTERP");
    assert_eq!(info.pt_interp, None);
}
