// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `paths_and_cache`, `DifferentialReport::is_passing`,
//! and `resolve_toolchain_for_suite` precedence and fail-closed guards.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    env,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_differential_tests::{
    ALPHA_NOTICE, CaseReport, DifferentialReport, default_manifest_path,
    mutants::{MutantSuiteReport, SyntheticProbeResult},
    resolve_cache_root, resolve_toolchain_for_suite,
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome, SuiteMetrics, Verdict},
};

const CHILD_ENV: &str = "ANNEAL_PATHS_CACHE_CHILD_CASE";
const TEST_FN: &str = "resolve_cache_root_precedence_and_symlink_guards";

fn write_exec_stub(path: &Path, bytes: &[u8]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, bytes).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }
}

fn spawn_child_case(case: &str, root: &Path, envs: &[(&str, String)]) {
    let exe = env::current_exe().unwrap();
    let mut cmd = Command::new(exe);
    cmd.arg("--exact")
        .arg(TEST_FN)
        .arg("--nocapture")
        .env_clear()
        .env(CHILD_ENV, case)
        .env("ANNEAL_CHILD_ROOT", root);
    if let Some(ld) = env::var_os("LD_LIBRARY_PATH") {
        cmd.env("LD_LIBRARY_PATH", ld);
    }
    for (k, v) in envs {
        cmd.env(k, v);
    }
    let out = cmd.output().expect("spawn child test process");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "child case `{case}` failed ({:?})\nstdout:\n{stdout}\nstderr:\n{stderr}",
        out.status.code()
    );
    let sentinel = format!("CHILD_OK:{case}");
    assert!(
        stdout.contains(&sentinel),
        "missing `{sentinel}` in child stdout:\n{stdout}\nstderr:\n{stderr}"
    );
}

fn run_child_case(case: &str, root: &Path) {
    let fake_repo = root.join(match case {
        "private_tmpdir_fallback_when_no_target" => "repo_no_target",
        "symlink_repo_target_skipped" => "repo_sym_target",
        _ => "repo",
    });
    fs::create_dir_all(&fake_repo).unwrap();
    let explicit = root.join("explicit_cache");
    let diff_dir = root.join("env_diff_cache");
    let cargo_dir = root.join("env_cargo_target");
    let tmp_dir = root.join("tmp_root");
    fs::create_dir_all(&tmp_dir).unwrap();

    match case {
        "explicit_beats_env" => {
            let (got, td) = resolve_cache_root(&fake_repo, Some(&explicit)).unwrap();
            assert_eq!(got, explicit);
            assert!(td.is_none());
        }
        "diff_env_beats_cargo_target" => {
            let (got, td) = resolve_cache_root(&fake_repo, None).unwrap();
            assert_eq!(got, diff_dir);
            assert!(td.is_none());
        }
        "empty_diff_env_falls_back_to_cargo_target" => {
            let (got, td) = resolve_cache_root(&fake_repo, None).unwrap();
            assert_eq!(got, cargo_dir.join("anneal-diff-cache"));
            assert!(td.is_none());
        }
        "writable_repo_target_used" => {
            let repo_target = fake_repo.join("target");
            fs::create_dir_all(&repo_target).unwrap();
            let (got, td) = resolve_cache_root(&fake_repo, None).unwrap();
            assert_eq!(got, repo_target.join("anneal-diff-cache"));
            assert!(td.is_none());
        }
        "private_tmpdir_fallback_when_no_target" => {
            let (got, td) = resolve_cache_root(&fake_repo, None).unwrap();
            assert!(td.is_some(), "expected TempDir guard for fallback");
            assert!(got.starts_with(&tmp_dir), "{} vs {}", got.display(), tmp_dir.display());
        }
        #[cfg(unix)]
        "symlink_repo_target_skipped" => {
            let real_dir = root.join("real_target");
            fs::create_dir_all(&real_dir).unwrap();
            std::os::unix::fs::symlink(&real_dir, fake_repo.join("target")).unwrap();
            let (got, td) = resolve_cache_root(&fake_repo, None).unwrap();
            assert!(td.is_some(), "expected symlinked repo target to be skipped");
            assert!(got.starts_with(&tmp_dir));
        }
        #[cfg(unix)]
        "symlink_tmpdir_rejected" => {
            let err = resolve_cache_root(&fake_repo, None).unwrap_err();
            assert!(err.contains("TMPDIR invalid"), "unexpected err: {err}");
        }
        "file_tmpdir_rejected" => {
            let err = resolve_cache_root(&fake_repo, None).unwrap_err();
            assert!(err.contains("TMPDIR invalid"), "unexpected err: {err}");
        }
        other => panic!("unknown child case: {other}"),
    }
    println!("CHILD_OK:{case}");
}

#[test]
fn resolve_cache_root_precedence_and_symlink_guards() {
    if let Some(case) = env::var_os(CHILD_ENV) {
        let case = case.to_string_lossy().into_owned();
        let root = PathBuf::from(env::var_os("ANNEAL_CHILD_ROOT").expect("child root"));
        run_child_case(&case, &root);
        return;
    }

    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let diff_dir = base.join("env_diff_cache");
    let cargo_dir = base.join("env_cargo_target");
    let tmp_dir = base.join("tmp_root");
    let file_tmp = base.join("tmp_file");
    fs::create_dir_all(&tmp_dir).unwrap();
    fs::write(&file_tmp, b"not-a-dir").unwrap();

    let s = |p: &Path| p.to_str().unwrap().to_owned();
    spawn_child_case(
        "explicit_beats_env",
        &base,
        &[
            ("ANNEAL_DIFF_CACHE_DIR", s(&diff_dir)),
            ("CARGO_TARGET_DIR", s(&cargo_dir)),
            ("TMPDIR", s(&tmp_dir)),
        ],
    );
    spawn_child_case(
        "diff_env_beats_cargo_target",
        &base,
        &[
            ("ANNEAL_DIFF_CACHE_DIR", s(&diff_dir)),
            ("CARGO_TARGET_DIR", s(&cargo_dir)),
            ("TMPDIR", s(&tmp_dir)),
        ],
    );
    spawn_child_case(
        "empty_diff_env_falls_back_to_cargo_target",
        &base,
        &[
            ("ANNEAL_DIFF_CACHE_DIR", String::new()),
            ("CARGO_TARGET_DIR", s(&cargo_dir)),
            ("TMPDIR", s(&tmp_dir)),
        ],
    );
    spawn_child_case(
        "writable_repo_target_used",
        &base,
        &[("CARGO_TARGET_DIR", String::new()), ("TMPDIR", s(&tmp_dir))],
    );
    spawn_child_case("private_tmpdir_fallback_when_no_target", &base, &[("TMPDIR", s(&tmp_dir))]);
    spawn_child_case("file_tmpdir_rejected", &base, &[("TMPDIR", s(&file_tmp))]);

    #[cfg(unix)]
    {
        spawn_child_case("symlink_repo_target_skipped", &base, &[("TMPDIR", s(&tmp_dir))]);

        let sym_tmp = base.join("sym_tmp");
        std::os::unix::fs::symlink(&tmp_dir, &sym_tmp).unwrap();
        spawn_child_case("symlink_tmpdir_rejected", &base, &[("TMPDIR", s(&sym_tmp))]);
    }
}

#[test]
fn default_manifest_path_points_to_profile_v1_manifest() {
    let manifest = default_manifest_path().expect("resolve default manifest");
    assert!(manifest.is_file(), "missing manifest: {}", manifest.display());
    assert!(
        manifest.ends_with("tests/corpora/differential/profile_v1/manifest.toml"),
        "unexpected manifest path: {}",
        manifest.display()
    );
}

#[test]
fn differential_report_is_passing_enforces_red_flags_and_probe_gates() {
    let val = MirValue::Int { int_kind: IntKind::U32, bits: 7 };
    let mut base = DifferentialReport {
        schema: "anneal-differential-run/v1".to_owned(),
        alpha_notice: ALPHA_NOTICE.to_owned(),
        mir_dialect: "profile_v1".to_owned(),
        manifest_path: "tests/corpora/differential/profile_v1/manifest.toml".to_owned(),
        capture_bin_source: "explicit".to_owned(),
        capture_bin_sha256: "a".repeat(64),
        prebuilt_overlay: "none".to_owned(),
        legs: vec!["miri".to_owned(), "lean_step_core_captured".to_owned()],
        metrics: SuiteMetrics::from_outcomes([]),
        red_flags_passed: 1,
        red_flag_error: None,
        cases: vec![CaseReport {
            id: "case_ok".to_owned(),
            source: "src/ok.rs".to_owned(),
            function: "ok".to_owned(),
            category: "arith".to_owned(),
            expected: Expectation::Pass,
            allow_conservative_unsupported: false,
            kernel_checked: true,
            miri: ObservedOutcome::Returned { value: val.clone() },
            lean: ObservedOutcome::Returned { value: val.clone() },
            mir_eval: None,
            verdict: Verdict::AgreeValue { value: val },
        }],
        mutant_check: Some(MutantSuiteReport {
            total_mutants: 3,
            killed_mutants: 3,
            killed_pct: 100.0,
            results: Vec::new(),
            synthetic_lean_probes: vec![SyntheticProbeResult {
                probe_id: "probe_1".to_owned(),
                description: "synthetic probe".to_owned(),
                passed: true,
                expected_kill_verdict: "ok".to_owned(),
                actual_verdict: "ok".into(),
            }],
        }),
    };
    assert!(base.is_passing());

    let mut with_red_flag = base.clone();
    with_red_flag.red_flag_error = Some("red flag failed".to_owned());
    assert!(!with_red_flag.is_passing());

    let mut zero_total = base.clone();
    zero_total.mutant_check.as_mut().unwrap().total_mutants = 0;
    zero_total.mutant_check.as_mut().unwrap().killed_mutants = 0;
    assert!(!zero_total.is_passing());

    let mut partial_kills = base.clone();
    partial_kills.mutant_check.as_mut().unwrap().killed_mutants = 2;
    assert!(!partial_kills.is_passing());

    let mut empty_probes = base.clone();
    empty_probes.mutant_check.as_mut().unwrap().synthetic_lean_probes.clear();
    assert!(!empty_probes.is_passing());

    base.mutant_check.as_mut().unwrap().synthetic_lean_probes[0].passed = false;
    assert!(!base.is_passing());
}

#[test]
fn resolve_toolchain_for_suite_fallbacks_and_missing_capture_error() {
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let work_tmp = base.join("tmp");
    let lean_bin = base.join("lean_dir/lean");
    let sysroot = base.join("sysroot");
    let sib_dir = base.join("sib_bin");
    let cli_bin = sib_dir.join("cargo-anneal");
    let sib_cap = sib_dir.join("anneal-rustc-capture");
    let inst_root = base.join("install_root");
    let inst_cap = inst_root.join("bin/anneal-rustc-capture");

    fs::create_dir_all(&work_tmp).unwrap();
    fs::create_dir_all(sysroot.join("lib")).unwrap();
    write_exec_stub(&lean_bin, b"#!/bin/sh\nexit 0\n");
    write_exec_stub(&cli_bin, b"#!/bin/sh\nexit 0\n");
    write_exec_stub(&sib_cap, b"sibling-capture-bytes");
    write_exec_stub(&inst_cap, b"install-root-capture-bytes");

    let run_with = |extra: &[(&str, &Path)], empty_cap: bool| {
        let mut map: BTreeMap<&str, OsString> = BTreeMap::new();
        map.insert("TMPDIR", work_tmp.as_os_str().to_os_string());
        map.insert("ANNEAL_LEAN", lean_bin.as_os_str().to_os_string());
        map.insert("ANNEAL_SYSROOT", sysroot.as_os_str().to_os_string());
        if empty_cap {
            map.insert("ANNEAL_CAPTURE", OsString::new());
        }
        for (k, v) in extra {
            map.insert(*k, v.as_os_str().to_os_string());
        }
        resolve_toolchain_for_suite(None, |k| map.get(k).cloned())
    };

    let err = run_with(&[], false).unwrap_err();
    assert!(err.contains("missing `anneal-rustc-capture` binary"), "unexpected err: {err}");

    let sib_res = run_with(&[("ANNEAL_CLI", &cli_bin)], true).unwrap();
    assert_eq!(sib_res.capture_bin_source, "sibling_capture_bin");
    assert_eq!(
        fs::read(sib_res.tools.capture.as_deref().unwrap()).unwrap(),
        b"sibling-capture-bytes"
    );

    let inst_res = run_with(&[("ANNEAL_TEST_INSTALL_ROOT", &inst_root)], true).unwrap();
    assert_eq!(inst_res.capture_bin_source, "env_install_root");
    assert_eq!(
        fs::read(inst_res.tools.capture.as_deref().unwrap()).unwrap(),
        b"install-root-capture-bytes"
    );
}
