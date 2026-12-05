// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    ffi::OsStr,
    fs,
    path::Path,
    process::{Command, Output},
};

use super::*;

fn cli_bin() -> &'static Path {
    Path::new(env!("CARGO_BIN_EXE_anneal-audit-test-bin"))
}

fn run_clean<I, S>(cwd: &Path, args: I, envs: &[(&str, &OsStr)]) -> Output
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    let mut cmd = Command::new(cli_bin());
    cmd.env_clear().current_dir(cwd).args(args);
    for (k, v) in envs {
        cmd.env(k, v);
    }
    cmd.output().expect("execute anneal-audit-test-bin")
}

fn assert_failure_footer(stderr: &str, phase: &str, detail: &str) {
    let prefix = format!("Trusted check failed ({phase}): ");
    assert!(stderr.contains(&prefix), "missing phase prefix {prefix:?} in {stderr:?}");
    assert!(stderr.contains(detail), "missing detail {detail:?} in {stderr:?}");
    assert!(
        stderr.contains("\nTarget execution began: false\n"),
        "missing pre-execution footer in {stderr:?}"
    );
    assert!(
        stderr.contains("\nRetry only after resolving/reobserving the reported failure."),
        "missing retry guidance footer in {stderr:?}"
    );
}

#[test]
fn cli_help_version_parse_errors_and_conflict_messages() {
    let tmp = tempfile::tempdir().expect("tempdir");

    for flag in ["--help", "-h"] {
        let out = run_clean(tmp.path(), [flag], &[]);
        assert_eq!(out.status.code(), Some(0), "{flag}: {out:?}");
        assert!(out.stderr.is_empty(), "{flag} stderr must be empty: {out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        for needle in [
            "Repository trusted-boundary and kernel environment auditor for Anneal",
            "Path to the pinned",
            "--anneal-root",
            "--json",
            "Require Pass 2",
            "--require-correspondence",
            "--cargo-boundary-only",
            "ANNEAL_MIRI_CACHE_DIR",
            "--miri-cache-dir",
        ] {
            assert!(stdout.contains(needle), "{flag} missing {needle:?} in {stdout}");
        }
    }

    for flag in ["--version", "-V"] {
        let out = run_clean(tmp.path(), [flag], &[]);
        assert_eq!(out.status.code(), Some(0), "{flag}: {out:?}");
        assert!(out.stderr.is_empty(), "{flag} stderr must be empty: {out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.starts_with("anneal-audit "), "{flag} stdout: {stdout:?}");
    }

    // Parse errors exit with 2, keep stdout empty, and trim trailing newlines.
    for (args, needle) in [
        (&["--no-such-flag"][..], "unexpected argument '--no-such-flag'"),
        (&["stray-positional"][..], "unexpected argument 'stray-positional'"),
        (&["--lean"][..], "a value is required for '--lean <LEAN>'"),
        (&["--anneal-root"][..], "a value is required for '--anneal-root <ANNEAL_ROOT>'"),
        (&["--miri-cache-dir"][..], "a value is required for '--miri-cache-dir <MIRI_CACHE_DIR>'"),
        (
            &["--lean", "a", "--lean", "b"][..],
            "the argument '--lean <LEAN>' cannot be used multiple times",
        ),
    ] {
        let out = run_clean(tmp.path(), args, &[]);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
        assert!(out.stdout.is_empty(), "{args:?} stdout must be empty: {out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(needle), "{args:?} missing {needle:?} in {stderr:?}");
        assert!(
            !stderr.ends_with("\n\n"),
            "{args:?} must trim extra trailing blank line: {stderr:?}"
        );
    }

    // Verify all three `--cargo-boundary-only` conflicts emit explicit conflict
    // diagnostics with exit code 2 and empty stdout.
    for (other, needle) in [
        (&["--cargo-boundary-only", "--lean", "/nonexistent/lean"][..], "'--lean <LEAN>'"),
        (&["--cargo-boundary-only", "--require-correspondence"][..], "'--require-correspondence'"),
        (
            &["--cargo-boundary-only", "--miri-cache-dir", "/tmp/miri"][..],
            "'--miri-cache-dir <MIRI_CACHE_DIR>'",
        ),
    ] {
        let out = run_clean(tmp.path(), other, &[]);
        assert_eq!(out.status.code(), Some(2), "{other:?}: {out:?}");
        assert!(out.stdout.is_empty(), "{other:?} stdout must be empty: {out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("cannot be used with"), "{other:?} stderr: {stderr:?}");
        assert!(stderr.contains(needle), "{other:?} missing {needle:?} in {stderr:?}");
    }
}

#[test]
fn cli_cargo_boundary_only_defaults_and_output_modes() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let expected_guarantee =
        "Cargo workspace DAG boundary, lockfile provenance, and root-manifest integrity";

    // Omitting `--anneal-root` must resolve via compile-time CARGO_MANIFEST_DIR
    // rather than failing against an empty working directory.
    let pass_text = run_clean(tmp.path(), ["--cargo-boundary-only"], &[]);
    assert_eq!(pass_text.status.code(), Some(0), "{pass_text:?}");
    assert!(pass_text.stderr.is_empty(), "pass stderr must be empty: {pass_text:?}");
    assert_eq!(String::from_utf8_lossy(&pass_text.stdout), format!("PASS: {expected_guarantee}\n"));

    let pass_json = run_clean(tmp.path(), ["--cargo-boundary-only", "--json"], &[]);
    assert_eq!(pass_json.status.code(), Some(0), "{pass_json:?}");
    assert!(pass_json.stderr.is_empty(), "json pass stderr must be empty: {pass_json:?}");
    let json_stdout = String::from_utf8_lossy(&pass_json.stdout);
    assert!(
        json_stdout.trim_end().contains('\n') && json_stdout.lines().count() >= 4,
        "expected multi-line pretty-printed JSON: {json_stdout}"
    );
    let parsed: serde_json::Value = serde_json::from_str(&json_stdout).expect("parse json");
    assert_eq!(parsed.get("mode").and_then(serde_json::Value::as_str), Some("cargo-boundary-only"));
    assert_eq!(
        parsed.get("guarantee").and_then(serde_json::Value::as_str),
        Some(expected_guarantee)
    );

    // Operational failure (empty checkout -> exit 2) even when `--json` is set.
    let empty_root = tmp.path().join("empty-root");
    fs::create_dir(&empty_root).expect("create empty root");
    let empty_str = empty_root.to_str().expect("utf8");
    let op_fail =
        run_clean(tmp.path(), ["--anneal-root", empty_str, "--cargo-boundary-only", "--json"], &[]);
    assert_eq!(op_fail.status.code(), Some(2), "{op_fail:?}");
    assert!(op_fail.stdout.is_empty(), "failure stdout must be empty: {op_fail:?}");
    assert_failure_footer(
        &String::from_utf8_lossy(&op_fail.stderr),
        "cargo-boundary",
        "Cargo.toml",
    );

    // Policy failure (missing `trusted/root-manifest.sha256` -> exit 1) with
    // `--json`.
    let checkout = repo_root();
    let policy_root = tmp.path().join("policy-root");
    fs::create_dir(&policy_root).expect("create policy root");
    common::copy_cargo_workspace_manifests(&checkout, &policy_root);
    for rel in ["Cargo.lock", "flake.nix", "flake.lock"] {
        fs::copy(checkout.join(rel), policy_root.join(rel)).expect("copy manifest");
    }
    let pol_str = policy_root.to_str().expect("utf8");
    let pol_fail =
        run_clean(tmp.path(), ["--anneal-root", pol_str, "--cargo-boundary-only", "--json"], &[]);
    assert_eq!(pol_fail.status.code(), Some(1), "{pol_fail:?}");
    assert!(pol_fail.stdout.is_empty(), "failure stdout must be empty: {pol_fail:?}");
    assert_failure_footer(
        &String::from_utf8_lossy(&pol_fail.stderr),
        "cargo-boundary",
        "requires trusted/root-manifest.sha256",
    );
}

#[test]
fn cli_full_mode_pre_lean_failures_and_non_utf8_miri_cache_edges() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let fix = TempFixture::new(None);
    let fix_str = fix.root.to_str().expect("utf8");

    // Regular file `TMPDIR` forces `Checker::new` staging creation to fail with
    // exit code 2 and explicit staging initialization diagnostics.
    let tmp_file = tmp.path().join("not-a-dir");
    fs::write(&tmp_file, b"regular-file").expect("write regular tmp file");
    let missing_lean = tmp.path().join("missing-lean");
    let stage_fail = run_clean(
        tmp.path(),
        ["--anneal-root", fix_str, "--lean", missing_lean.to_str().expect("utf8")],
        &[("TMPDIR", tmp_file.as_os_str())],
    );
    assert_eq!(stage_fail.status.code(), Some(2), "{stage_fail:?}");
    assert!(stage_fail.stdout.is_empty(), "stage failure stdout must be empty: {stage_fail:?}");
    let stage_err = String::from_utf8_lossy(&stage_fail.stderr);
    assert!(
        stage_err.contains("Trusted check could not initialize staging directory:"),
        "missing staging init diagnostic in {stage_err:?}"
    );

    // Pre-Lean failures in full mode (`--json` included) emit the full
    // `failure_message` footer with `Target execution began: false` and empty
    // stdout (`missing-lean` exits 2; directory `--lean` exits 1).
    let lean_dir = tmp.path().join("lean-as-dir");
    fs::create_dir(&lean_dir).expect("create lean dir");
    for (lean_path, expected_code, detail) in
        [(missing_lean.as_path(), 2, "lean"), (lean_dir.as_path(), 1, "expected a regular file")]
    {
        let out = run_clean(
            tmp.path(),
            [
                "--anneal-root",
                fix_str,
                "--lean",
                lean_path.to_str().expect("utf8"),
                "--require-correspondence",
                "--json",
            ],
            &[],
        );
        assert_eq!(out.status.code(), Some(expected_code), "{lean_path:?}: {out:?}");
        assert!(out.stdout.is_empty(), "pre-Lean failure stdout must be empty: {out:?}");
        assert_failure_footer(&String::from_utf8_lossy(&out.stderr), "toolchain", detail);
    }

    // Policy failure in phase `miri-pin` (missing `vendor/lean-miri/` when
    // full-mode `require_mir_wp` is enabled) emits exit 1 before touching
    // `--lean`.
    let no_vendor_dir = tmp.path().join("no-vendor-checkout");
    fs::create_dir(&no_vendor_dir).expect("create no-vendor root");
    let checkout = repo_root();
    common::copy_cargo_workspace_manifests(&checkout, &no_vendor_dir);
    for rel in ["Cargo.lock", "flake.nix", "flake.lock", "trusted/root-manifest.sha256"] {
        let dst = no_vendor_dir.join(rel);
        if let Some(parent) = dst.parent() {
            fs::create_dir_all(parent).expect("create parent");
        }
        fs::copy(checkout.join(rel), dst).expect("copy file");
    }
    let vendor_fail = run_clean(
        tmp.path(),
        [
            "--anneal-root",
            no_vendor_dir.to_str().expect("utf8"),
            "--lean",
            missing_lean.to_str().expect("utf8"),
        ],
        &[],
    );
    assert_eq!(vendor_fail.status.code(), Some(1), "{vendor_fail:?}");
    assert!(vendor_fail.stdout.is_empty(), "{vendor_fail:?}");
    assert_failure_footer(
        &String::from_utf8_lossy(&vendor_fail.stderr),
        "miri-pin",
        "expected regular vendor directory",
    );

    // Verify `miri-pin` containment check runs before `cargo-boundary` on an
    // empty checkout when `--miri-cache-dir` points inside `--anneal-root`, and
    // overrides an outside `ANNEAL_MIRI_CACHE_DIR`.
    let outside_cache = tmp.path().join("outside-cache");
    fs::create_dir(&outside_cache).expect("create outside cache");
    let empty_root = tmp.path().join("empty-miri-order");
    fs::create_dir(&empty_root).expect("create empty miri order");
    let inside_cache = empty_root.join("nested-cache");
    let miri_first = run_clean(
        tmp.path(),
        [
            OsStr::new("--anneal-root"),
            empty_root.as_os_str(),
            OsStr::new("--miri-cache-dir"),
            inside_cache.as_os_str(),
        ],
        &[("ANNEAL_MIRI_CACHE_DIR", outside_cache.as_os_str())],
    );
    assert_eq!(miri_first.status.code(), Some(1), "{miri_first:?}");
    assert!(miri_first.stdout.is_empty(), "{miri_first:?}");
    assert_failure_footer(
        &String::from_utf8_lossy(&miri_first.stderr),
        "miri-pin",
        "Miri .olean cache directory must reside outside the repository checkout",
    );

    // Non-UTF-8 `--miri-cache-dir` inside a checkout fails cleanly without
    // panic.
    #[cfg(unix)]
    {
        use std::{ffi::OsString, os::unix::ffi::OsStringExt};
        let non_utf8_cache = fix.root.join(OsString::from_vec(b"bad-\xff-cache".to_vec()));
        let non_utf8_out = run_clean(
            tmp.path(),
            [
                OsStr::new("--anneal-root"),
                fix.root.as_os_str(),
                OsStr::new("--miri-cache-dir"),
                non_utf8_cache.as_os_str(),
            ],
            &[],
        );
        assert_eq!(non_utf8_out.status.code(), Some(1), "{non_utf8_out:?}");
        assert!(non_utf8_out.stdout.is_empty(), "{non_utf8_out:?}");
        assert_failure_footer(
            &String::from_utf8_lossy(&non_utf8_out.stderr),
            "miri-pin",
            "Miri .olean cache directory must reside outside the repository checkout",
        );

        let dangling_lean = tmp.path().join("dangling-lean");
        symlink(tmp.path().join("missing-target"), &dangling_lean).expect("create dangling lean");
        let link_out = run_clean(
            tmp.path(),
            [
                OsStr::new("--anneal-root"),
                fix.root.as_os_str(),
                OsStr::new("--lean"),
                dangling_lean.as_os_str(),
            ],
            &[],
        );
        assert_eq!(link_out.status.code(), Some(2), "{link_out:?}");
        assert!(link_out.stdout.is_empty(), "{link_out:?}");
        assert_failure_footer(&String::from_utf8_lossy(&link_out.stderr), "toolchain", "lean");
    }
}
