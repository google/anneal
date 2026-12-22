// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI regressions for operating-system strings that are not valid UTF-8.

#![cfg(unix)]

use std::ffi::OsString;
use std::fs;
use std::os::unix::ffi::OsStringExt;
use std::path::Path;
use std::process::{Command, Output};

fn auditor(root: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_anneal-audit-test-bin"));
    command
        .env_clear()
        .arg("--anneal-root")
        .arg(root)
        .arg("--lean")
        .arg(root.join("missing-lean"));
    command
}

fn stderr(output: &Output) -> String {
    String::from_utf8(output.stderr.clone()).unwrap()
}

#[test]
fn ignores_non_utf8_environment_entries_outside_the_allowlist() {
    let root = tempfile::tempdir().unwrap();
    let baseline = auditor(root.path()).output().unwrap();
    assert_eq!(baseline.status.code(), Some(1));
    assert!(stderr(&baseline).contains("Trusted check failed (snapshot)"));

    for (key, value) in [
        (
            OsString::from_vec(b"ANNEAL_TEST_\xff".to_vec()),
            "value".into(),
        ),
        (
            "ANNEAL_TEST_INVALID_UTF8".into(),
            OsString::from_vec(vec![0xff]),
        ),
    ] {
        let output = auditor(root.path()).env(key, value).output().unwrap();
        assert_eq!(output.status.code(), baseline.status.code());
        assert_eq!(output.stdout, baseline.stdout);
        assert_eq!(output.stderr, baseline.stderr);
    }
}

#[test]
fn reports_non_utf8_values_in_retained_environment_entries() {
    let root = tempfile::tempdir().unwrap();
    for key in ["HOME", "TMPDIR", "LANG", "LC_ALL"] {
        let output = auditor(root.path())
            .env(key, OsString::from_vec(vec![0xff]))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{key}: {output:?}");
        assert!(
            stderr(&output).contains(&format!("environment variable {key} is not valid UTF-8")),
            "{key}: {output:?}"
        );
    }
}

#[test]
fn handles_non_utf8_path_arguments_before_help_and_version() {
    let root = tempfile::tempdir().unwrap();
    let non_utf8 = root.path().join(OsString::from_vec(vec![0xff]));
    for flag in ["--help", "--version"] {
        let output = auditor(&non_utf8).arg(flag).output().unwrap();
        assert!(output.status.success(), "{flag}: {output:?}");
        assert!(output.stderr.is_empty(), "{flag}: {output:?}");
        assert!(
            String::from_utf8(output.stdout)
                .unwrap()
                .contains("anneal-audit")
        );
    }
}

#[test]
fn preserves_non_utf8_repository_and_lean_path_arguments() {
    let root = tempfile::tempdir().unwrap();
    let non_utf8 = root.path().join(OsString::from_vec(vec![0xff]));
    fs::create_dir(&non_utf8).unwrap();
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for relative in [
        "trusted/lean/Trusted.lean",
        "trusted/lean/lean-toolchain",
        "trusted/lean/foundation-lock.json",
        "trusted/audit/TrustedBoundary.lean",
    ]
    .into_iter()
    .chain(cargo_anneal::bundle::TRUSTED_BOUNDARY_SUBMODULES.iter().copied())
    {
        let target = non_utf8.join(relative);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::copy(checkout.join(relative), target).unwrap();
    }
    let lean = non_utf8.join(OsString::from_vec(vec![0xfe]));
    fs::write(&lean, b"not the pinned Lean binary").unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_anneal-audit-test-bin"))
        .env_clear()
        .arg("--anneal-root")
        .arg(&non_utf8)
        .arg("--lean")
        .arg(&lean)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    assert!(
        stderr(&output).contains("Lean binary SHA-256 differs from lock"),
        "{output:?}"
    );
}

fn write_fake_lean(base: &Path, relative: &str) {
    let bin = base.join(relative);
    fs::create_dir_all(bin.parent().unwrap()).unwrap();
    fs::write(bin, b"not the pinned Lean binary").unwrap();
}

#[test]
fn cli_flags_init_errors_and_hygiene_gates() {
    let root = tempfile::tempdir().unwrap();
    let r = root.path();
    for flag in ["-h", "-V"] {
        let out = auditor(r).arg(flag).output().unwrap();
        assert!(out.status.success() && out.stderr.is_empty(), "{flag}: {out:?}");
    }
    let help = String::from_utf8(auditor(r).arg("--help").output().unwrap().stdout).unwrap();
    let opts =
        ["--lean", "--anneal-root", "--json", "--require-correspondence", "--miri-cache-dir"];
    assert!(opts.iter().all(|o| help.contains(o)), "{help}");

    let bad = auditor(r).arg("--unknown-flag").output().unwrap();
    assert_eq!(bad.status.code(), Some(2));
    assert!(bad.stdout.is_empty());
    let bad_err = stderr(&bad);
    assert!(bad_err.contains("--unknown-flag") && !bad_err.ends_with("\n\n"), "{bad_err:?}");

    for out in [
        auditor(&r.join("missing-root")).output().unwrap(),
        auditor(r).env("TMPDIR", r.join("missing-tmp")).output().unwrap(),
    ] {
        assert_eq!(out.status.code(), Some(2));
        assert!(stderr(&out).contains("Trusted check could not initialize staging directory:"));
    }

    // Unlisted toolchain/linker vars are stripped without UTF-8 rejection.
    let mut cmd = auditor(r);
    for key in ["XDG_CACHE_HOME", "LEAN_PATH", "LEAN_SRC_PATH", "ELAN_HOME", "LD_LIBRARY_PATH"] {
        cmd.env(key, OsString::from_vec(vec![0xff]));
    }
    let base = cmd.env("ELAN_TOOLCHAIN", "bad").env("LD_PRELOAD", "/no/evil.so").output().unwrap();
    assert_eq!(base.status.code(), Some(1));
    let msg = stderr(&base);
    assert!(msg.contains("Trusted check failed (snapshot)"), "{msg}");
    assert!(msg.contains("Target execution began: false"), "{msg}");
    assert!(msg.contains("Retry only after resolving/reobserving the reported failure."));

    fs::create_dir(r.join(".cargo")).unwrap();
    fs::write(r.join(".cargo/config.toml"), "").unwrap();
    let cargo_bad = auditor(r).output().unwrap();
    assert_eq!(cargo_bad.status.code(), Some(1));
    assert!(stderr(&cargo_bad).contains("Trusted check failed (cargo-boundary)"));
}

#[test]
fn miri_cache_dir_cli_env_and_containment() {
    let root = tempfile::tempdir().unwrap();
    let outside = tempfile::tempdir().unwrap();
    let (r, out) = (root.path(), outside.path());
    let run_cache = |p: &Path| auditor(r).arg("--miri-cache-dir").arg(p).output().unwrap();

    let cli_in = run_cache(&r.join("in"));
    assert_eq!(cli_in.status.code(), Some(1));
    assert!(stderr(&cli_in).contains("Trusted check failed (miri-pin)"));

    let env_in = auditor(r).env("ANNEAL_MIRI_CACHE_DIR", r.join("in")).output().unwrap();
    assert_eq!(env_in.status.code(), Some(1));
    assert!(stderr(&env_in).contains("Trusted check failed (miri-pin)"));

    // Empty env is ignored even when cwd is root; outside CLI overrides env.
    let env_empty = auditor(r).current_dir(r).env("ANNEAL_MIRI_CACHE_DIR", "").output().unwrap();
    assert!(stderr(&env_empty).contains("Trusted check failed (snapshot)"));
    let cli_override = auditor(r)
        .env("ANNEAL_MIRI_CACHE_DIR", r.join("in"))
        .arg("--miri-cache-dir")
        .arg(out.join(OsString::from_vec(vec![0xff])))
        .output()
        .unwrap();
    assert!(stderr(&cli_override).contains("Trusted check failed (snapshot)"));

    // Relative paths resolve against cwd and symlinks cannot bridge boundaries.
    let rel_in = auditor(r).current_dir(r).arg("--miri-cache-dir").arg("sub").output().unwrap();
    assert!(stderr(&rel_in).contains("Trusted check failed (miri-pin)"));
    std::os::unix::fs::symlink(out, r.join("sym_out")).unwrap();
    let sym_out_err = stderr(&run_cache(&r.join("sym_out/sub")));
    assert!(sym_out_err.contains("must not traverse a symlink inside the repository checkout"));
    std::os::unix::fs::symlink(r, out.join("sym_in")).unwrap();
    assert!(
        stderr(&run_cache(&out.join("sym_in/sub"))).contains("Trusted check failed (miri-pin)")
    );
}

#[test]
fn default_lean_discovery_uses_abs_xdg_cache_and_home() {
    let root = tempfile::tempdir().unwrap();
    let r = root.path();
    let checkout = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for rel in [
        "trusted/lean/Trusted.lean",
        "trusted/lean/lean-toolchain",
        "trusted/lean/foundation-lock.json",
        "trusted/audit/TrustedBoundary.lean",
    ] {
        let dst = r.join(rel);
        fs::create_dir_all(dst.parent().unwrap()).unwrap();
        fs::copy(checkout.join(rel), dst).unwrap();
    }
    let bin = env!("CARGO_BIN_EXE_anneal-audit-test-bin");
    let run_no_lean = |cwd: Option<&Path>, key: &str, val: &Path, extra_home: Option<&Path>| {
        let mut cmd = Command::new(bin);
        cmd.env_clear().env(key, val).arg("--anneal-root").arg(r);
        if let Some(d) = cwd {
            cmd.current_dir(d);
        }
        if let Some(h) = extra_home {
            cmd.env("HOME", h);
        }
        cmd.output().unwrap()
    };

    let empty_home = tempfile::tempdir().unwrap();
    let eh = Some(empty_home.path());
    if !cfg!(target_os = "macos") {
        let xdg = tempfile::tempdir().unwrap();
        write_fake_lean(xdg.path(), "anneal/toolchain/v4.35.0/lean/bin/lean");
        let xdg_out = run_no_lean(None, "XDG_CACHE_HOME", xdg.path(), eh);
        assert_eq!(xdg_out.status.code(), Some(2));
        assert!(stderr(&xdg_out).contains("Lean binary SHA-256 differs from lock"));
        // Relative XDG_CACHE_HOME is ignored instead of resolving under cwd.
        write_fake_lean(r, "relcache/anneal/toolchain/v4.35.0/lean/bin/lean");
        let rel_xdg = run_no_lean(Some(r), "XDG_CACHE_HOME", Path::new("relcache"), eh);
        assert_eq!(rel_xdg.status.code(), Some(2));
        assert!(!stderr(&rel_xdg).contains("Lean binary SHA-256 differs from lock"));
    }
    let home = tempfile::tempdir().unwrap();
    write_fake_lean(home.path(), ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean");
    let home_out = run_no_lean(None, "HOME", home.path(), None);
    assert_eq!(home_out.status.code(), Some(2));
    assert!(stderr(&home_out).contains("Lean binary SHA-256 differs from lock"));
}
