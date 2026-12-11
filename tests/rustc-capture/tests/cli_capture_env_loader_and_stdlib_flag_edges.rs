// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-rustc-capture capture` CLI flags, forbidden
//! loader environment variables, and sysroot compiler verification rejections.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::Value;

const BIN: &str = env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin");
const TARGET_TRIPLE: &str = "x86_64-unknown-linux-gnu";

fn real_sysroot() -> PathBuf {
    anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

fn parse_failure_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    serde_json::from_str(stdout.trim()).unwrap_or_else(|e| {
        panic!("expected JSON failure on stdout ({e}); stdout={stdout:?}, stderr={stderr:?}")
    })
}

fn base_capture_args(src: &Path, out_dir: &Path, sysroot: &Path) -> Vec<String> {
    vec![
        "capture".to_owned(),
        format!("--crate-root={}", src.display()),
        "--crate-name=sample".to_owned(),
        format!("--target={TARGET_TRIPLE}"),
        format!("--out-dir={}", out_dir.display()),
        format!("--sysroot={}", sysroot.display()),
        "--select=f".to_owned(),
        format!("--source-file={}", src.display()),
    ]
}

#[cfg(unix)]
fn write_mock_sh(path: &Path, script: &str) {
    let st = Command::new("/bin/sh")
        .args(["-c", "printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"", "--", script])
        .arg(path)
        .status()
        .expect("spawn /bin/sh to stage mock rustc");
    assert!(st.success(), "failed staging {}: {st}", path.display());
}

#[test]
fn capture_version_and_clap_mutual_exclusion_and_enum_rejections() {
    for flag in ["--version", "-V"] {
        let out = Command::new(BIN).args(["capture", flag]).output().unwrap();
        assert_eq!(out.status.code(), Some(0), "{flag}: {out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.starts_with("anneal-rustc-capture capture "),
            "unexpected {flag} stdout: {stdout:?}"
        );
    }

    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let src = root.join("lib.rs");
    fs::write(&src, b"pub fn f() {}\n").unwrap();
    let sysroot = real_sysroot();

    for (idx, (extra, needles)) in [
        (
            &["--allow-unstable-feature=foo", "--stdlib-crate=core"][..],
            &["cannot be used with '--stdlib-crate"][..],
        ),
        (
            &["--allow-foreign-exports", "--stdlib-crate=core"][..],
            &["cannot be used with '--stdlib-crate"][..],
        ),
        (&["--crate-type=dylib"][..], &["invalid value 'dylib'"][..]),
        (&["--panic=custom"][..], &["invalid value 'custom'"][..]),
        (&["--edition=2012"][..], &["invalid value '2012'"][..]),
        (&["--stdlib-crate=alloc"][..], &["invalid value 'alloc'"][..]),
        (&["--shard-min-bodies=abc"][..], &["invalid value 'abc'"][..]),
    ]
    .into_iter()
    .enumerate()
    {
        let out_dir = root.join(format!("clap-out-{idx}"));
        let mut args = base_capture_args(&src, &out_dir, &sysroot);
        args.extend(extra.iter().map(|s| (*s).to_owned()));
        let out = Command::new(BIN).args(&args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "{extra:?}: {out:?}");
        let fail = parse_failure_json(&out);
        assert_eq!(fail["status"], "tool_failed", "{extra:?}: {fail}");
        let msg = fail.to_string();
        for needle in needles {
            assert!(msg.contains(needle), "{extra:?}: expected {needle:?} in {fail}");
        }
        assert!(!out_dir.exists(), "clap rejection created {}", out_dir.display());
    }
}

#[test]
fn forbidden_loader_env_vars_fail_closed_for_value_and_empty() {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let src = root.join("lib.rs");
    fs::write(&src, b"pub fn f() {}\n").unwrap();
    let sysroot = real_sysroot();

    let vars = ["LD_PRELOAD", "LD_AUDIT", "LD_USE_LOAD_BIAS", "DYLD_INSERT_LIBRARIES"];
    let mut idx = 0usize;
    for var in vars {
        for val in ["evil.so", ""] {
            idx += 1;
            let out_dir = root.join(format!("loader-out-{idx}"));
            let args = base_capture_args(&src, &out_dir, &sysroot);
            let mut cmd = Command::new(BIN);
            cmd.env(var, val);
            if var == "LD_AUDIT" && !val.is_empty() {
                // Give glibc `ld.so` enough static TLS headroom for
                // `librustc_driver.so` when a dummy `LD_AUDIT` fails to open.
                cmd.env("GLIBC_TUNABLES", "glibc.rtld.optional_static_tls=65536");
            }
            let out = cmd.args(&args).output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{var}={val:?}: {out:?}");
            let fail = parse_failure_json(&out);
            assert_eq!(fail["status"], "tool_failed", "{var}={val:?}: {fail}");
            let expected = format!("forbidden dynamic linker environment variable is set: {var}");
            assert!(
                fail.to_string().contains(&expected),
                "{var}={val:?}: expected {expected:?} in {fail}"
            );
            assert!(!out_dir.exists(), "{var}={val:?} created {}", out_dir.display());
        }
    }
}

#[test]
fn sysroot_layout_and_rustc_verbose_header_rejections() {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let src = root.join("lib.rs");
    fs::write(&src, b"pub fn f() {}\n").unwrap();

    // Regular file and missing path passed to `--sysroot`.
    let file_sysroot = root.join("not_a_dir");
    fs::write(&file_sysroot, b"file").unwrap();
    let missing_sysroot = root.join("does_not_exist");

    for (label, bad_sr, needle) in [
        ("file", &file_sysroot, "sysroot path is not a directory"),
        ("missing", &missing_sysroot, ""),
    ] {
        let out_dir = root.join(format!("sr-out-{label}"));
        let args = base_capture_args(&src, &out_dir, bad_sr);
        let out = Command::new(BIN).args(&args).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
        let fail = parse_failure_json(&out);
        assert_eq!(fail["status"], "tool_failed", "{label}: {fail}");
        if !needle.is_empty() {
            assert!(fail.to_string().contains(needle), "{label}: {fail}");
        }
        assert!(!out_dir.exists());
    }

    #[cfg(all(unix, target_os = "linux", target_arch = "x86_64"))]
    {
        let sysroot = real_sysroot();
        let real_rustc = sysroot.join("bin/rustc");
        let vv = Command::new(&real_rustc).args(["--version", "--verbose"]).output().unwrap();
        assert!(vv.status.success(), "real rustc --version --verbose failed");
        let vv_text = String::from_utf8(vv.stdout).unwrap();
        let ver_line =
            vv_text.lines().find(|l| l.starts_with("rustc ")).expect("rustc version line");
        let commit_line =
            vv_text.lines().find(|l| l.starts_with("commit-hash: ")).expect("commit-hash line");

        let fake_sr = root.join("fake_sysroot");
        fs::create_dir_all(fake_sr.join("bin")).unwrap();
        fs::create_dir_all(fake_sr.join(format!("lib/rustlib/{TARGET_TRIPLE}/lib"))).unwrap();
        let fake_rustc = fake_sr.join("bin/rustc");

        let header_cases = [
            (
                "missing_version",
                format!("{commit_line}\nhost: {TARGET_TRIPLE}\n"),
                "omitted version header",
            ),
            (
                "missing_commit",
                format!("{ver_line}\nhost: {TARGET_TRIPLE}\n"),
                "omitted commit-hash",
            ),
            ("missing_host", format!("{ver_line}\n{commit_line}\n"), "omitted host"),
            (
                "mismatch_host",
                format!("{ver_line}\n{commit_line}\nhost: aarch64-unknown-linux-gnu\n"),
                "does not match linked rustc host",
            ),
            (
                "traversal_host",
                format!("{ver_line}\n{commit_line}\nhost: ../evil\n"),
                "reported invalid host triple",
            ),
        ];

        for (label, body, needle) in header_cases {
            let script = format!("#!/bin/sh\nprintf '%s' '{body}'\n");
            write_mock_sh(&fake_rustc, &script);
            let out_dir = root.join(format!("hdr-out-{label}"));
            let args = base_capture_args(&src, &out_dir, &fake_sr);
            let out = Command::new(BIN).args(&args).output().unwrap();
            assert_eq!(out.status.code(), Some(1), "{label}: {out:?}");
            let fail = parse_failure_json(&out);
            assert_eq!(fail["status"], "tool_failed", "{label}: {fail}");
            assert!(fail.to_string().contains(needle), "{label}: expected {needle:?} in {fail}");
            assert!(!out_dir.exists());
        }
    }
}
