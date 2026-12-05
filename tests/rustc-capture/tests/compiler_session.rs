// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Exercise compiler work through the private driver boundary.

use std::path::PathBuf;
use std::process::{Command, Output};

use anneal_testkit::default_rust_sysroot;

fn sysroot() -> PathBuf {
    default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

const CALLBACK: &str =
    "anneal-rustc-capture: compiler analysis callback reached; verification not performed";

struct Session {
    directory: tempfile::TempDir,
}

impl Session {
    fn new(source: &str) -> Self {
        let directory = tempfile::tempdir().expect("create compiler fixture");
        std::fs::write(directory.path().join("input.rs"), source).expect("write compiler fixture");
        Self { directory }
    }

    fn command_for(&self, executable: impl AsRef<std::ffi::OsStr>) -> Command {
        let mut command = Command::new(executable);
        command.current_dir(self.directory.path()).args([
            "input.rs",
            "--crate-name=session",
            "--edition=2024",
            "--crate-type=lib",
            "--emit=metadata",
            "--color=never",
            "-o",
            "session.rmeta",
        ]);
        command
    }

    fn command(&self) -> Command {
        let mut command = self.command_for(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
        command.arg("--sysroot").arg(sysroot());
        command
    }

    fn compile(&self) -> Output {
        self.command().output().expect("run capture driver")
    }
}

fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

fn assert_failed(output: &Output, diagnostic: &str) {
    assert!(!output.status.success(), "unexpected success: {output:?}");
    assert!(stderr(output).contains(diagnostic), "{output:?}");
    assert!(!stdout(output).contains(CALLBACK), "{output:?}");
    assert!(!stderr(output).contains(CALLBACK), "{output:?}");
}

fn assert_callback(output: &Output) {
    assert!(output.status.success(), "{output:?}");
    assert_eq!(stderr(output).trim(), format!("note: {CALLBACK}"));
}

fn json_diagnostics(output: &Output) -> Vec<serde_json::Value> {
    let diagnostics: Vec<serde_json::Value> = stderr(output)
        .lines()
        .map(|line| serde_json::from_str(line).expect("JSON diagnostic line"))
        .collect();
    assert!(!diagnostics.is_empty(), "{output:?}");
    assert!(
        diagnostics
            .iter()
            .all(|diagnostic| diagnostic["$message_type"] == "diagnostic"),
        "{diagnostics:?}"
    );
    diagnostics
}

#[test]
fn compiler_arguments_reach_analysis_outside_the_checkout() {
    let session = Session::new(
        "#[cfg(not(anneal_driver_test))] compile_error!(\"missing compiler cfg\");\n\
         pub async fn edition_probe() -> u8 { 42 }\n",
    );
    let output = session
        .command()
        .args(["--cfg", "anneal_driver_test"])
        .output()
        .expect("run configured capture driver");
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert_callback(&output);
    assert!(
        std::fs::metadata(session.directory.path().join("session.rmeta"))
            .expect("compiler metadata output")
            .len()
            > 0
    );
}

#[path = "compiler_session/diagnostics.rs"]
mod diagnostics;
#[path = "compiler_session/information.rs"]
mod information;

fn capture_json(dir: &std::path::Path, args: &[&str]) -> (Option<i32>, serde_json::Value) {
    let out = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(dir)
        .arg("capture")
        .args(args)
        .output()
        .expect("run capture CLI");
    assert!(out.stderr.is_empty(), "unexpected stderr: {out:?}");
    let json: serde_json::Value =
        serde_json::from_str(&stdout(&out)).expect("capture JSON failure");
    (out.status.code(), json)
}

fn cap_run(
    dir: &std::path::Path,
    target: &str,
    src: &str,
    extra: &[&str],
) -> (Option<i32>, serde_json::Value) {
    let mut args = vec![
        "--crate-root",
        "input.rs",
        "--crate-name",
        "s",
        "--target",
        target,
        "--out-dir",
        "out",
        "--select",
        "foo",
        "--source-file",
        src,
    ];
    args.extend_from_slice(extra);
    capture_json(dir, &args)
}

#[test]
fn driver_dispatch_and_capture_cli_help_errors() {
    let bin = env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin");
    let zero = Command::new(bin).output().expect("run zero-arg driver");
    assert!(zero.status.success(), "{zero:?}");
    assert!(stdout(&zero).contains("Usage: anneal-rustc-capture"));
    assert!(!stdout(&zero).contains(CALLBACK) && zero.stderr.is_empty());

    // An explicit `--` before `capture` must route to rustc, not subcommand.
    let s = Session::new("pub fn valid() {}\n");
    let esc = Command::new(bin)
        .current_dir(s.directory.path())
        .args(["--", "capture", "--sysroot"])
        .arg(sysroot())
        .arg("--crate-type=lib")
        .output()
        .expect("run -- capture escape");
    assert_eq!(esc.status.code(), Some(1), "{esc:?}");
    assert!(esc.stdout.is_empty() && stderr(&esc).contains("couldn't read"));

    for flag in ["--help", "-h"] {
        let out = Command::new(bin).args(["capture", flag]).output().unwrap();
        assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
        assert!(stdout(&out).contains("anneal-rustc-capture capture"));
    }
    for flag in ["--version", "-V"] {
        let out = Command::new(bin).args(["capture", flag]).output().unwrap();
        assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
        assert!(stdout(&out).contains("anneal-rustc-capture"));
    }

    let (code, bad) = capture_json(s.directory.path(), &["--unknown-flag"]);
    assert_eq!(code, Some(2));
    assert_eq!(bad["status"], "tool_failed");
    assert!(bad["diagnostics"][0].as_str().unwrap().contains("--unknown-flag"));
}

#[test]
fn capture_cli_parsers_reject_invalid_options_with_exit_2() {
    let s = Session::new("pub fn foo() {}\n");
    let cases: &[(&[&str], &str)] = &[
        (&["--shard-max-bodies", "0"], "value must be at least 1"),
        (&["--allow-unstable-feature", "BAD-FEAT"], "invalid feature name"),
        (&["--env", "MISSING_EQ"], "expected KEY=VALUE environment binding"),
        (&["--env", "=val"], "environment variable name must not be empty"),
        (&["--instantiate", "not-json"], "invalid --instantiate JSON"),
    ];
    for (extra, needle) in cases {
        let (code, json) =
            cap_run(s.directory.path(), "x86_64-unknown-linux-gnu", "input.rs", extra);
        assert_eq!(code, Some(2), "{extra:?}: {json}");
        assert_eq!(json["status"], "tool_failed");
        assert!(json["diagnostics"][0].as_str().unwrap().contains(needle), "{json}");
    }
}

#[test]
fn capture_preflight_guards_fail_closed_with_exit_1_json() {
    let s = Session::new("pub fn foo() {}\n");
    let d = s.directory.path();
    std::fs::write(d.join("other.rs"), "pub fn other() {}\n").unwrap();
    std::fs::create_dir(d.join("sub")).unwrap();

    let (code, tgt) = cap_run(d, "aarch64-unknown-linux-gnu", "input.rs", &[]);
    assert_eq!((code, tgt["status"].as_str()), (Some(1), Some("unsupported")));
    assert!(tgt["diagnostics"][0].as_str().unwrap().contains("x86_64-unknown-linux-gnu"));

    let (code, miss) = cap_run(d, "x86_64-unknown-linux-gnu", "other.rs", &[]);
    assert_eq!((code, miss["status"].as_str()), (Some(1), Some("unsupported")));
    assert!(miss["diagnostics"][0].as_str().unwrap().contains("--crate-root is not a declared"));

    let cases: &[(&[&str], &str, &str)] = &[
        (&["--env", "A=1", "--env", "A=2"], "tool_failed", "duplicate --env binding for A"),
        (&["--source-root", "other.rs"], "unsupported", "--source-root is not a directory"),
        (&["--source-root", "sub"], "unsupported", "source input escapes --source-root"),
        (&[], "tool_failed", "packaged Rust sysroot is missing"),
    ];
    for (extra, status, needle) in cases {
        let (c, out) = cap_run(d, "x86_64-unknown-linux-gnu", "input.rs", extra);
        assert_eq!((c, out["status"].as_str()), (Some(1), Some(*status)), "{extra:?}: {out}");
        assert!(out["diagnostics"][0].as_str().unwrap().contains(needle), "{out}");
    }
}
