// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-testkit` covering `SharedOleanCache` seed
//! symlink rejection, `UbFaultClass` diagnostics, `default_prebuilt_dir*`
//! environment discovery, `default_rust_sysroot` `rustup` fallback errors,
//! `StagedWorkspace::finish` sandbox/diagnostics retention, and relative
//! `$ORIGIN` ELF dependency resolution.

#![forbid(unsafe_code)]
#![cfg(unix)]

use std::{
    env, fs,
    os::unix::fs::{PermissionsExt as _, symlink},
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};

use anneal_testkit::{
    audit_fixture::SharedOleanCache,
    oracle_core::{UbFaultClass, classify_ub_fault_detail},
    store_sim::{Elf64Spec, build_elf64_image, resolve_elf64_dependency_closure},
    toolchain::{default_prebuilt_dir, default_prebuilt_dir_for_lean, default_rust_sysroot},
    workspace::WorkspaceBuilder,
};
use tempfile::TempDir;

const CHILD_ENV: &str = "ANNEAL_TESTKIT_EDGE_CHILD";

fn run_isolated_child(
    test_fn: &str,
    mode: &str,
    envs: &[(&str, &str)],
    path_prefix: Option<&Path>,
    cwd: Option<&Path>,
) {
    let exe = env::current_exe().expect("resolve test executable");
    let mut cmd = Command::new(exe);
    cmd.args(["--exact", test_fn, "--nocapture"])
        .env(CHILD_ENV, mode)
        .env_remove("ANNEAL_TEST_INSTALL_ROOT")
        .env_remove("ANNEAL_LEAN")
        .env_remove("ANNEAL_MVP_LEAN")
        .env_remove("ANNEAL_SYSROOT")
        .env_remove("ANNEAL_TEST_RUST_SYSROOT")
        .env_remove("ANNEAL_MVP_SYSROOT")
        .env_remove("ANNEAL_KEEP_SANDBOX")
        .env_remove("ANNEAL_TEST_DIAGNOSTICS");
    if let Some(prefix) = path_prefix {
        let mut entries =
            vec![prefix.to_path_buf(), PathBuf::from("/usr/bin"), PathBuf::from("/bin")];
        if let Some(sys_path) = env::var_os("PATH") {
            entries.extend(env::split_paths(&sys_path).filter(|p| p.starts_with("/nix/store")));
        }
        cmd.env("PATH", env::join_paths(&entries).expect("join child PATH"));
    }
    for &(k, v) in envs {
        cmd.env(k, v);
    }
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    let out = cmd.output().expect("spawn isolated child test");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "child mode {mode:?} failed ({}):\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status,
    );
    let sentinel = format!("ANNEAL_TESTKIT_EDGE_CHILD_OK:{mode}");
    assert!(
        stdout.contains("test result: ok. 1 passed") && stdout.contains(&sentinel),
        "child mode {mode:?} missed expected runner output:\nstdout:\n{stdout}\nstderr:\n{stderr}",
    );
}

fn setup_fake_install_root(base: &Path) -> (PathBuf, PathBuf, PathBuf) {
    let install_root = base.join("install");
    let lean_bin = install_root.join("lean/bin/lean");
    let prebuilt_dir = install_root.join("share/anneal/prebuilt");
    fs::create_dir_all(lean_bin.parent().unwrap()).unwrap();
    fs::create_dir_all(&prebuilt_dir).unwrap();
    fs::write(&lean_bin, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::write(prebuilt_dir.join("manifest.json"), b"{}\n").unwrap();
    (install_root, fs::canonicalize(&lean_bin).unwrap(), fs::canonicalize(&prebuilt_dir).unwrap())
}

#[test]
fn olean_seed_cache_skips_symlink_entries_and_members() {
    let root = TempDir::new().unwrap();
    let base = fs::canonicalize(root.path()).unwrap();
    let seed = base.join("seed");
    let v2 = seed.join("v2");
    fs::create_dir_all(&v2).unwrap();

    // Symlinked v2/<hex> directory must not be seeded.
    let hex_sym_dir = "a".repeat(64);
    let target_dir = base.join("outside_entry_dir");
    fs::create_dir_all(&target_dir).unwrap();
    fs::write(target_dir.join("metadata.json"), b"{}\n").unwrap();
    symlink(&target_dir, v2.join(&hex_sym_dir)).unwrap();

    // Directory with a symlinked metadata.json member must also be skipped.
    let hex_sym_member = "b".repeat(64);
    let member_entry = v2.join(&hex_sym_member);
    fs::create_dir_all(&member_entry).unwrap();
    let target_meta = base.join("outside_meta.json");
    fs::write(&target_meta, b"{}\n").unwrap();
    symlink(&target_meta, member_entry.join("metadata.json")).unwrap();

    let cache = SharedOleanCache::from_seed_dir(Some(&seed), false).unwrap();
    assert_eq!(cache.seeded_entries(), 0, "symlinked cache seed entries must be skipped");
    let dest_v2 = cache.olean_cache_dir().join("v2");
    assert!(!dest_v2.join(&hex_sym_dir).exists());
    assert!(!dest_v2.join(&hex_sym_member).exists());
}

#[test]
fn ub_fault_detail_classifies_constructing_invalid_value() {
    assert_eq!(
        classify_ub_fault_detail("UB: constructing invalid value at offset 4"),
        UbFaultClass::InvalidValueOrUninit
    );
}

#[test]
fn prebuilt_dir_and_rustup_sysroot_env_fallback_edges() {
    if let Ok(mode) = env::var(CHILD_ENV) {
        let base = PathBuf::from(env::var_os("ANNEAL_TESTKIT_BASE").unwrap());
        match mode.as_str() {
            "prebuilt_for_lean_some" => {
                let lean = PathBuf::from(env::var_os("ANNEAL_TESTKIT_LEAN_ARG").unwrap());
                let expected =
                    fs::canonicalize(base.join("install/share/anneal/prebuilt")).unwrap();
                assert_eq!(default_prebuilt_dir_for_lean(&lean), Some(expected));
            }
            "prebuilt_for_lean_none" => {
                assert_eq!(default_prebuilt_dir_for_lean(Path::new("/nonexistent/lean")), None);
            }
            "prebuilt_default_some" => {
                let expected =
                    fs::canonicalize(base.join("install/share/anneal/prebuilt")).unwrap();
                assert_eq!(default_prebuilt_dir(), Some(expected));
            }
            "prebuilt_default_none" => {
                assert_eq!(default_prebuilt_dir(), None);
            }
            "rustup_sysroot_fail" => {
                let err = default_rust_sysroot().unwrap_err();
                assert!(
                    err.contains("cannot find pinned compiler sysroot for nightly-2026-05-31"),
                    "unexpected rustup failure message: {err}"
                );
            }
            other => panic!("unexpected child mode: {other}"),
        }
        println!("ANNEAL_TESTKIT_EDGE_CHILD_OK:{mode}");
        return;
    }

    let root = TempDir::new().unwrap();
    let base = fs::canonicalize(root.path()).unwrap();
    let (install_root, lean_bin, _) = setup_fake_install_root(&base);
    let outside_lean = base.join("outside_lean");
    fs::write(&outside_lean, b"#!/bin/sh\nexit 0\n").unwrap();

    // Stage fake rustup exiting non-zero via shell to avoid ETXTBSY.
    let bin_dir = base.join("bin");
    fs::create_dir_all(&bin_dir).unwrap();
    let fake_rustup = bin_dir.join("rustup");
    let st = Command::new("/bin/sh")
        .args([
            "-c",
            "printf '#!/bin/sh\necho fake-rustup-fail >&2\nexit 1\n' > \"$1\" && chmod 0755 \"$1\"",
            "sh",
        ])
        .arg(&fake_rustup)
        .status()
        .unwrap();
    assert!(st.success(), "stage fake rustup: {st}");

    let fn_name = "prebuilt_dir_and_rustup_sysroot_env_fallback_edges";
    let base_str = base.to_str().unwrap();
    let root_str = install_root.to_str().unwrap();
    let lean_str = lean_bin.to_str().unwrap();
    let outside_str = outside_lean.to_str().unwrap();

    run_isolated_child(
        fn_name,
        "prebuilt_for_lean_some",
        &[
            ("ANNEAL_TESTKIT_BASE", base_str),
            ("ANNEAL_TEST_INSTALL_ROOT", root_str),
            ("ANNEAL_TESTKIT_LEAN_ARG", lean_str),
        ],
        None,
        None,
    );
    run_isolated_child(
        fn_name,
        "prebuilt_for_lean_none",
        &[("ANNEAL_TESTKIT_BASE", base_str), ("ANNEAL_TEST_INSTALL_ROOT", "")],
        None,
        None,
    );
    run_isolated_child(
        fn_name,
        "prebuilt_default_some",
        &[
            ("ANNEAL_TESTKIT_BASE", base_str),
            ("ANNEAL_TEST_INSTALL_ROOT", root_str),
            ("ANNEAL_LEAN", lean_str),
            ("ANNEAL_MVP_LEAN", ""),
        ],
        None,
        None,
    );
    run_isolated_child(
        fn_name,
        "prebuilt_default_none",
        &[
            ("ANNEAL_TESTKIT_BASE", base_str),
            ("ANNEAL_TEST_INSTALL_ROOT", root_str),
            ("ANNEAL_LEAN", outside_str),
        ],
        None,
        None,
    );
    run_isolated_child(
        fn_name,
        "rustup_sysroot_fail",
        &[("ANNEAL_TESTKIT_BASE", base_str), ("ANNEAL_TEST_INSTALL_ROOT", "")],
        Some(&bin_dir),
        None,
    );
}

#[test]
fn staged_workspace_finish_retention_and_diagnostics_env_edges() {
    if let Ok(mode) = env::var(CHILD_ENV) {
        let base = PathBuf::from(env::var_os("ANNEAL_TESTKIT_BASE").unwrap());
        let marker = base.join("sandbox_root.txt");
        let ws = WorkspaceBuilder::new("edge-ws-", Duration::from_secs(5)).unwrap();
        let staged = ws.stage().unwrap();
        let sandbox_root = fs::canonicalize(staged.root_dir()).unwrap();
        fs::write(&marker, sandbox_root.to_str().unwrap()).unwrap();
        match mode.as_str() {
            "finish_ok_drop" => {
                staged.finish(Ok(())).unwrap();
                assert!(!sandbox_root.exists(), "sandbox root must be removed on Ok when != 1");
            }
            "finish_err_export" => {
                struct RemoveDirGuard(PathBuf);
                impl Drop for RemoveDirGuard {
                    fn drop(&mut self) {
                        let _ = fs::remove_dir_all(&self.0);
                    }
                }
                let _cleanup = RemoveDirGuard(sandbox_root.clone());
                let err = staged.finish::<()>(Err("boom".into())).unwrap_err();
                assert!(err.contains("evidence exported to"), "expected export note: {err}");
                let diag = PathBuf::from(env::var_os("ANNEAL_TEST_DIAGNOSTICS").unwrap());
                let name = sandbox_root.file_name().unwrap();
                let exported = diag.join(name);
                assert!(
                    exported.join("failure.txt").is_file(),
                    "failure.txt missing in {}",
                    exported.display()
                );
            }
            other => panic!("unexpected child mode: {other}"),
        }
        println!("ANNEAL_TESTKIT_EDGE_CHILD_OK:{mode}");
        return;
    }

    let root = TempDir::new().unwrap();
    let base = fs::canonicalize(root.path()).unwrap();
    let diag = base.join("diagnostics");
    fs::create_dir_all(&diag).unwrap();
    let fn_name = "staged_workspace_finish_retention_and_diagnostics_env_edges";
    let base_str = base.to_str().unwrap();
    let diag_str = diag.to_str().unwrap();

    // Non-"1" ANNEAL_KEEP_SANDBOX="0" must distinguish == "1" from != "1".
    run_isolated_child(
        fn_name,
        "finish_ok_drop",
        &[("ANNEAL_TESTKIT_BASE", base_str), ("ANNEAL_KEEP_SANDBOX", "0")],
        None,
        None,
    );
    let recorded = PathBuf::from(fs::read_to_string(base.join("sandbox_root.txt")).unwrap());
    assert!(!recorded.exists(), "recorded sandbox {} survived finish(Ok)", recorded.display());

    // Non-empty ANNEAL_TEST_DIAGNOSTICS must export failure evidence.
    run_isolated_child(
        fn_name,
        "finish_err_export",
        &[
            ("ANNEAL_TESTKIT_BASE", base_str),
            ("ANNEAL_KEEP_SANDBOX", "0"),
            ("ANNEAL_TEST_DIAGNOSTICS", diag_str),
        ],
        None,
        None,
    );
}

#[test]
fn elf64_relative_origin_and_dot_runpath_closure_edges() {
    if let Ok(mode) = env::var(CHILD_ENV) {
        match mode.as_str() {
            "origin_sub" => {
                let closure = resolve_elf64_dependency_closure(Path::new("app_sub.elf"))
                    .expect("resolve relative $ORIGIN/sub");
                assert_eq!(closure, vec![PathBuf::from("./sub/libdep.so")]);
            }
            "dot_runpath" => {
                let closure = resolve_elf64_dependency_closure(Path::new("app_dot.elf"))
                    .expect("resolve relative '.' runpath");
                assert_eq!(closure, vec![PathBuf::from("./libdot.so")]);
            }
            other => panic!("unexpected child mode: {other}"),
        }
        println!("ANNEAL_TESTKIT_EDGE_CHILD_OK:{mode}");
        return;
    }

    let root = TempDir::new().unwrap();
    let base = fs::canonicalize(root.path()).unwrap();
    let sub = base.join("sub");
    fs::create_dir_all(&sub).unwrap();

    let empty_dso = build_elf64_image(&Elf64Spec { is_shared_object: true, ..Default::default() });
    fs::write(sub.join("libdep.so"), &empty_dso).unwrap();
    fs::write(base.join("libdot.so"), &empty_dso).unwrap();

    let app_sub = build_elf64_image(&Elf64Spec {
        dt_needed: vec!["libdep.so".to_string()],
        dt_runpath: Some("$ORIGIN/sub".to_string()),
        ..Default::default()
    });
    fs::write(base.join("app_sub.elf"), app_sub).unwrap();
    fs::set_permissions(base.join("app_sub.elf"), fs::Permissions::from_mode(0o755)).unwrap();

    let app_dot = build_elf64_image(&Elf64Spec {
        dt_needed: vec!["libdot.so".to_string()],
        dt_runpath: Some(".".to_string()),
        ..Default::default()
    });
    fs::write(base.join("app_dot.elf"), app_dot).unwrap();
    fs::set_permissions(base.join("app_dot.elf"), fs::Permissions::from_mode(0o755)).unwrap();

    let fn_name = "elf64_relative_origin_and_dot_runpath_closure_edges";
    run_isolated_child(fn_name, "origin_sub", &[], None, Some(&base));
    run_isolated_child(fn_name, "dot_runpath", &[], None, Some(&base));
}
