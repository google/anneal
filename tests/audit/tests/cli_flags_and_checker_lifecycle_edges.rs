// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust CLI flag, staging-init, `--json` suppression, and `Checker`
//! pre-admission/lifecycle edge tests for `anneal-audit`.

#![forbid(unsafe_code)]

#[cfg(unix)]
use std::os::unix::fs::{PermissionsExt as _, symlink};
use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_audit::{Checker, Failure, InspectorRequest, Json};

const SUBPROC_ENV: &str = "ANNEAL_TEST_LIFECYCLE_CHILD";
const SUBPROC_ROOT_ENV: &str = "ANNEAL_TEST_LIFECYCLE_ROOT";

fn audit_bin() -> Command {
    Command::new(env!("CARGO_BIN_EXE_anneal-audit-test-bin"))
}

fn assert_pre_admission_err(err: &Failure, label: &str) {
    assert_eq!(err.code, 2, "{label}: {err}");
    assert_eq!(err.phase, "admission", "{label}: {err}");
    assert!(
        err.message.contains("tool_admission must succeed before inspecting or compiling modules"),
        "{label}: {err}"
    );
}

fn assert_snapshot_regular_dir_err(err: &Failure, began: bool, label: &str) {
    assert_eq!(err.code, 1, "{label}: {err}");
    assert_eq!(err.phase, "snapshot", "{label}: {err}");
    assert!(err.message.contains("expected regular source directory"), "{label}: {err}");
    assert!(!began, "{label}: execution_began must remain false");
}

#[cfg(unix)]
#[test]
fn cli_staging_init_failure_exits_two_without_stdout() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_root = tmp.path().join("empty-root");
    fs::create_dir(&empty_root).unwrap();
    let regular_file = tmp.path().join("not-a-dir");
    fs::write(&regular_file, b"x").unwrap();
    let missing_dir = tmp.path().join("missing-tmpdir");

    for bad_tmpdir in [&regular_file, &missing_dir] {
        for use_json in [false, true] {
            let mut cmd = audit_bin();
            cmd.env_clear()
                .env("TMPDIR", bad_tmpdir)
                .arg("--anneal-root")
                .arg(&empty_root)
                .arg("--lean")
                .arg("/nonexistent/lean");
            if use_json {
                cmd.arg("--json");
            }
            let out = cmd.output().unwrap();
            assert_eq!(
                out.status.code(),
                Some(2),
                "tmpdir={}, json={use_json}: {out:?}",
                bad_tmpdir.display()
            );
            assert!(
                out.stdout.is_empty(),
                "stdout must stay empty on staging failure: {}",
                String::from_utf8_lossy(&out.stdout)
            );
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains("Trusted check could not initialize staging directory:"),
                "unexpected stderr: {stderr}"
            );
        }
    }
}

#[test]
fn cli_clap_errors_and_json_failure_suppression() {
    let tmp = tempfile::tempdir().unwrap();
    let empty_root = tmp.path().join("empty-root");
    fs::create_dir(&empty_root).unwrap();

    let bad_arg_lists: &[&[&str]] = &[
        &["--unknown-flag"],
        &["--anneal-root"],
        &["--lean"],
        &["--miri-cache-dir"],
        &["unexpected-positional"],
        &["--cargo-boundary-only", "--lean", "/nonexistent/lean"],
        &["--cargo-boundary-only", "--require-correspondence"],
        &["--cargo-boundary-only", "--miri-cache-dir", "/tmp/miri-cache"],
    ];
    for args in bad_arg_lists {
        for use_json in [false, true] {
            let mut cmd = audit_bin();
            cmd.env_clear().args(*args);
            if use_json {
                cmd.arg("--json");
            }
            let out = cmd.output().unwrap();
            assert_eq!(out.status.code(), Some(2), "{args:?} (json={use_json}): {out:?}");
            assert!(
                out.stdout.is_empty(),
                "clap error must emit empty stdout for {args:?}: {}",
                String::from_utf8_lossy(&out.stdout)
            );
            assert!(!out.stderr.is_empty(), "expected clap stderr for {args:?}");
        }
    }

    let failure_cases: &[(&[String], i32, &str)] = &[
        (
            &[
                "--cargo-boundary-only".into(),
                "--json".into(),
                "--anneal-root".into(),
                empty_root.to_string_lossy().into_owned(),
            ],
            2,
            "cargo-boundary",
        ),
        (
            &[
                "--json".into(),
                "--anneal-root".into(),
                empty_root.to_string_lossy().into_owned(),
                "--miri-cache-dir".into(),
                empty_root.join("inside-cache").to_string_lossy().into_owned(),
                "--lean".into(),
                "/nonexistent/lean".into(),
            ],
            1,
            "miri-pin",
        ),
        (
            &[
                "--json".into(),
                "--anneal-root".into(),
                empty_root.to_string_lossy().into_owned(),
                "--lean".into(),
                "/nonexistent/lean".into(),
            ],
            1,
            "snapshot",
        ),
    ];
    for (args, expected_code, expected_phase) in failure_cases {
        let out = audit_bin().env_clear().args(*args).output().unwrap();
        assert_eq!(out.status.code(), Some(*expected_code), "{args:?}: {out:?}");
        assert!(
            out.stdout.is_empty(),
            "--json failure must never emit partial stdout for {args:?}: {}",
            String::from_utf8_lossy(&out.stdout)
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(&format!("Trusted check failed ({expected_phase}):")),
            "expected phase {expected_phase} in stderr: {stderr}"
        );
        assert!(
            stderr.contains(
                "\nTarget execution began: false\nRetry only after resolving/reobserving the reported failure."
            ),
            "unexpected failure footer in stderr: {stderr}"
        );
    }
}

#[test]
fn cli_omitted_anneal_root_defaults_to_workspace_root() {
    let neutral_cwd = tempfile::tempdir().unwrap();
    let expected_guarantee =
        "Cargo workspace DAG boundary, lockfile provenance, and root-manifest integrity";

    let text_out = audit_bin()
        .env_clear()
        .current_dir(neutral_cwd.path())
        .arg("--cargo-boundary-only")
        .output()
        .unwrap();
    assert!(text_out.status.success(), "{text_out:?}");
    assert!(text_out.stderr.is_empty(), "{}", String::from_utf8_lossy(&text_out.stderr));
    let stdout = String::from_utf8(text_out.stdout).unwrap();
    assert!(stdout.contains(&format!("PASS: {expected_guarantee}")), "unexpected stdout: {stdout}");

    let json_out = audit_bin()
        .env_clear()
        .current_dir(neutral_cwd.path())
        .args(["--cargo-boundary-only", "--json"])
        .output()
        .unwrap();
    assert!(json_out.status.success(), "{json_out:?}");
    assert!(json_out.stderr.is_empty(), "{}", String::from_utf8_lossy(&json_out.stderr));
    let report: Json = serde_json::from_slice(&json_out.stdout).unwrap();
    assert_eq!(report["mode"], "cargo-boundary-only");
    assert_eq!(report["guarantee"], expected_guarantee);
}

#[test]
fn checker_new_reads_miri_cache_env_while_new_with_env_ignores_it() {
    if let Ok(mode) = env::var(SUBPROC_ENV) {
        let root = PathBuf::from(env::var_os(SUBPROC_ROOT_ENV).unwrap());
        let lean = Path::new("/nonexistent/lean");
        match mode.as_str() {
            "nonempty" => {
                // `Checker::new` honors non-empty `ANNEAL_MIRI_CACHE_DIR`
                // and rejects an inside-checkout path in `miri-pin`.
                let mut chk_env = Checker::new(&root, Some(lean)).unwrap();
                chk_env.set_require_mir_wp(false);
                let err_env = chk_env.run().unwrap_err();
                assert_eq!(err_env.code, 1, "{err_env}");
                assert_eq!(err_env.phase, "miri-pin", "{err_env}");
                assert!(!chk_env.execution_began());

                // `Checker::new_with_env` ignores ambient env and proceeds
                // to `snapshot`.
                let mut chk_closed =
                    Checker::new_with_env(&root, Some(lean), std::iter::empty()).unwrap();
                chk_closed.set_require_mir_wp(false);
                let err_closed = chk_closed.run().unwrap_err();
                assert_snapshot_regular_dir_err(
                    &err_closed,
                    chk_closed.execution_began(),
                    "new_with_env ignores ambient ANNEAL_MIRI_CACHE_DIR",
                );
            }
            "empty" => {
                // Empty `ANNEAL_MIRI_CACHE_DIR` is ignored by `Checker::new`.
                let mut chk = Checker::new(&root, Some(lean)).unwrap();
                chk.set_require_mir_wp(false);
                let err = chk.run().unwrap_err();
                assert_snapshot_regular_dir_err(
                    &err,
                    chk.execution_began(),
                    "Checker::new ignores empty ANNEAL_MIRI_CACHE_DIR",
                );
            }
            other => panic!("unexpected child mode: {other}"),
        }
        return;
    }

    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("root");
    fs::create_dir(&root).unwrap();
    let exe = env::current_exe().unwrap();
    let test_name = "checker_new_reads_miri_cache_env_while_new_with_env_ignores_it";

    let nonempty_out = Command::new(&exe)
        .env_clear()
        .env("TMPDIR", tmp.path())
        .env(SUBPROC_ENV, "nonempty")
        .env(SUBPROC_ROOT_ENV, &root)
        .env("ANNEAL_MIRI_CACHE_DIR", root.join("inside-cache"))
        .args(["--exact", test_name, "--nocapture"])
        .output()
        .unwrap();
    assert!(
        nonempty_out.status.success(),
        "nonempty child failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&nonempty_out.stdout),
        String::from_utf8_lossy(&nonempty_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&nonempty_out.stdout).contains("test result: ok. 1 passed"),
        "expected nonempty child stdout to report 1 passed test: {}",
        String::from_utf8_lossy(&nonempty_out.stdout)
    );

    let empty_out = Command::new(&exe)
        .env_clear()
        .env("TMPDIR", tmp.path())
        .env(SUBPROC_ENV, "empty")
        .env(SUBPROC_ROOT_ENV, &root)
        .env("ANNEAL_MIRI_CACHE_DIR", "")
        .args(["--exact", test_name, "--nocapture"])
        .output()
        .unwrap();
    assert!(
        empty_out.status.success(),
        "empty child failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&empty_out.stdout),
        String::from_utf8_lossy(&empty_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&empty_out.stdout).contains("test result: ok. 1 passed"),
        "expected empty child stdout to report 1 passed test: {}",
        String::from_utf8_lossy(&empty_out.stdout)
    );
}

#[test]
fn checker_pre_admission_guards_reset_stage_and_snapshot_rejections() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("repo");
    fs::create_dir(&root).unwrap();
    let lean = Path::new("/nonexistent/lean");

    let mut checker = Checker::new_with_env(&root, Some(lean), std::iter::empty()).unwrap();
    checker.set_require_mir_wp(false);

    assert_pre_admission_err(&checker.admitted().unwrap_err(), "admitted");
    assert_pre_admission_err(&checker.admitted_mut().unwrap_err(), "admitted_mut");
    assert_pre_admission_err(
        &checker.ensure_sysroot_foundation().unwrap_err(),
        "ensure_sysroot_foundation",
    );

    let requests = [
        ("Headers", InspectorRequest::Headers { sources: Vec::new() }),
        (
            "Preflight",
            InspectorRequest::Preflight {
                sources: Vec::new(),
                base_trusted_sources: Vec::new(),
                allow_local_semireducible: false,
            },
        ),
        (
            "Audit",
            InspectorRequest::Audit {
                trusted: Vec::new(),
                theory: Vec::new(),
                module_tiers: BTreeMap::new(),
            },
        ),
        (
            "CorrespondencePreflight",
            InspectorRequest::CorrespondencePreflight {
                search_path: Vec::new(),
                trusted: Vec::new(),
                theory: Vec::new(),
                vendor_miri: Vec::new(),
                base_trusted_sources: Vec::new(),
                sources: Vec::new(),
            },
        ),
        (
            "CorrespondenceAudit",
            InspectorRequest::CorrespondenceAudit {
                search_path: Vec::new(),
                trusted: Vec::new(),
                corr_trusted: Vec::new(),
                theory: Vec::new(),
                corr_theory: Vec::new(),
                vendor_miri: Vec::new(),
                module_tiers: BTreeMap::new(),
            },
        ),
    ];
    for (label, req) in requests {
        let err = checker.inspect(req).unwrap_err();
        assert_pre_admission_err(&err, label);
    }

    // `reset_stage()` recreates a `0o700` stage directory and clears state
    // without beginning target execution.
    let marker = checker.stage().join("stale-marker");
    fs::write(&marker, b"stale").unwrap();
    checker.reset_stage().unwrap();
    assert!(!marker.exists(), "reset_stage must wipe prior stage contents");
    assert!(checker.stage().is_dir(), "reset_stage must recreate stage dir");
    #[cfg(unix)]
    {
        let mode = fs::symlink_metadata(checker.stage()).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o700, "stage dir must be 0o700, got {mode:o}");
    }
    assert!(!checker.execution_began());
    assert!(checker.modules().is_empty());
    assert!(checker.theory_modules().is_empty());

    // Missing, file, and symlinked `trusted/lean` fail in `"snapshot"` before
    // probing `--lean`.
    let err_missing_trusted = checker.run().unwrap_err();
    assert_snapshot_regular_dir_err(
        &err_missing_trusted,
        checker.execution_began(),
        "missing trusted/lean",
    );

    fs::create_dir_all(root.join("trusted")).unwrap();
    let trusted_lean_path = root.join("trusted/lean");
    fs::write(&trusted_lean_path, b"not-a-dir").unwrap();
    let err_file_trusted = checker.run().unwrap_err();
    assert_snapshot_regular_dir_err(
        &err_file_trusted,
        checker.execution_began(),
        "file trusted/lean",
    );
    fs::remove_file(&trusted_lean_path).unwrap();

    #[cfg(unix)]
    {
        let outside_dir = tmp.path().join("outside-trusted");
        fs::create_dir(&outside_dir).unwrap();
        fs::write(outside_dir.join("Trusted.lean"), b"-- anneal-trust-tier: vetted\nprelude\n")
            .unwrap();
        symlink(&outside_dir, &trusted_lean_path).unwrap();
        let err_sym_trusted = checker.run().unwrap_err();
        assert_snapshot_regular_dir_err(
            &err_sym_trusted,
            checker.execution_began(),
            "symlinked trusted/lean",
        );
        fs::remove_file(&trusted_lean_path).unwrap();
    }

    // Valid `trusted/lean/Trusted.lean` with file or symlinked `theory/` fails
    // in `"snapshot"` before probing `--lean`.
    fs::create_dir(&trusted_lean_path).unwrap();
    fs::write(trusted_lean_path.join("Trusted.lean"), b"-- anneal-trust-tier: vetted\nprelude\n")
        .unwrap();
    let theory_path: PathBuf = root.join("theory");
    fs::write(&theory_path, b"not-a-dir").unwrap();
    let err_file_theory = checker.run().unwrap_err();
    assert_snapshot_regular_dir_err(&err_file_theory, checker.execution_began(), "file theory");
    fs::remove_file(&theory_path).unwrap();

    #[cfg(unix)]
    {
        let outside_theory = tmp.path().join("outside-theory");
        fs::create_dir_all(outside_theory.join("Anneal")).unwrap();
        fs::write(outside_theory.join("Anneal/Sample.lean"), b"prelude\n").unwrap();
        symlink(&outside_theory, &theory_path).unwrap();
        let err_sym_theory = checker.run().unwrap_err();
        assert_snapshot_regular_dir_err(
            &err_sym_theory,
            checker.execution_began(),
            "symlinked theory",
        );
    }
}
