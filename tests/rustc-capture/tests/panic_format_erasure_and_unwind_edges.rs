// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for panic-format subgraph erasure under `--panic=abort`
//! and default `--panic=unwind`, live-block storage marker erasure beside raw
//! pointers, and fail-closed negative controls.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![forbid(unsafe_code)]

use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
};

use serde_json::Value;

fn sysroot() -> PathBuf {
    anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

struct CaptureFixture {
    _dir: tempfile::TempDir,
    root: PathBuf,
    source: PathBuf,
    output: PathBuf,
}

impl CaptureFixture {
    fn new(src: &str) -> Self {
        let dir = tempfile::tempdir().expect("create capture tempdir");
        let root = fs::canonicalize(dir.path()).expect("canonicalize tempdir");
        let source = root.join("lib.rs");
        fs::write(&source, src).expect("write crate source");
        let output = root.join("output");
        Self { _dir: dir, root, source, output }
    }

    fn cmd(&self, extra: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(&self.root)
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.source)
            .arg("--crate-name=panic_edges")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&self.output)
            .arg("--sysroot")
            .arg(sysroot())
            .arg("--source-file")
            .arg(&self.source)
            .args(extra)
            .output()
            .expect("invoke anneal-rustc-capture")
    }

    fn lean(&self) -> String {
        fs::read_to_string(self.output.join("Captured.lean")).expect("read Captured.lean")
    }

    fn manifest(&self) -> Value {
        serde_json::from_slice(
            &fs::read(self.output.join("capture.json")).expect("read capture.json"),
        )
        .expect("parse capture.json")
    }

    fn assert_no_published_artifacts(&self) {
        for rel in ["capture.json", "Captured.lean", "capture_shards.json", "Captured"] {
            assert!(
                fs::symlink_metadata(self.output.join(rel)).is_err(),
                "unexpected published artifact {rel} after failed capture"
            );
        }
    }
}

fn receipt(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).expect("capture prints JSON receipt on stdout")
}

#[test]
fn mixed_literal_and_formatted_panics_under_abort_and_unwind() {
    let src = r#"
pub fn helper_inc(x: u32) -> u32 {
    x.wrapping_add(1)
}
pub fn call_helper(x: u32) -> u32 {
    helper_inc(x)
}
pub fn panic_lit() -> ! {
    panic!();
}
pub fn panic_fmt(x: u32) -> ! {
    panic!("v={x}");
}
pub fn unreachable_fmt(x: u32) -> ! {
    unreachable!("u={x}");
}
pub fn assert_eq_fmt(a: u32, b: u32) {
    assert_eq!(a, b, "eq={a}");
}
"#;

    // `--panic=abort`: plain `panic!()` keeps `CoreCallOp.panicAbort`
    // (`UnwindAction.unreachable`), while formatted panics erase to
    // `TerminatorKind.unsupported`.
    let abort_fix = CaptureFixture::new(src);
    let abort_out = abort_fix.cmd(&["--scope=crate", "--panic=abort"]);
    assert!(
        abort_out.status.success(),
        "--panic=abort capture failed:\n{}\n{}",
        String::from_utf8_lossy(&abort_out.stdout),
        String::from_utf8_lossy(&abort_out.stderr),
    );
    let abort_manifest = abort_fix.manifest();
    assert_eq!(abort_manifest["configuration"]["panic"], "abort");
    let abort_lean = abort_fix.lean();
    assert!(abort_lean.contains("Trusted.MirAst.CoreCallOp.panicAbort"), "{abort_lean}");
    assert!(abort_lean.contains("Trusted.MirAst.TerminatorKind.unsupported"), "{abort_lean}");
    assert!(abort_lean.contains("Trusted.MirAst.UnwindAction.unreachable"), "{abort_lean}");

    // Default `--panic=unwind`: formatted panics without `Drop` locals still
    // erase to `TerminatorKind.unsupported`, while `admit_core_panicking_abort`
    // is disabled so plain `panic!("lit")` also lowers to `.unsupported` and
    // non-diverging calls preserve `UnwindAction.continue_`.
    let unwind_fix = CaptureFixture::new(src);
    let unwind_out = unwind_fix.cmd(&["--scope=crate"]);
    assert!(
        unwind_out.status.success(),
        "default --panic=unwind capture failed:\n{}\n{}",
        String::from_utf8_lossy(&unwind_out.stdout),
        String::from_utf8_lossy(&unwind_out.stderr),
    );
    let unwind_manifest = unwind_fix.manifest();
    assert_eq!(unwind_manifest["configuration"]["panic"], "unwind");
    let unwind_lean = unwind_fix.lean();
    assert!(!unwind_lean.contains("CoreCallOp.panicAbort"), "{unwind_lean}");
    assert!(unwind_lean.contains("Trusted.MirAst.TerminatorKind.unsupported"), "{unwind_lean}");
    assert!(unwind_lean.contains("Trusted.MirAst.UnwindAction.continue_"), "{unwind_lean}");
}

#[test]
fn display_panics_and_erased_storage_markers_beside_raw_pointers() {
    let src = r#"
pub fn ref_and_str_fmt_panics(r: &u8, s: &str, cond: bool) -> u8 {
    assert!(cond, "ref={}", *r);
    if !cond {
        unreachable!("bad={s}");
    }
    *r
}

pub unsafe fn raw_ptr_deref_with_fmt_assert(p: *const u8, cond: bool) -> u8 {
    let val = unsafe { *p };
    assert!(cond, "val={val}");
    if !cond {
        panic!("ptr={p:p}");
    }
    val
}
"#;
    let fix = CaptureFixture::new(src);
    let out = fix.cmd(&["--scope=crate", "--panic=abort"]);
    assert!(
        out.status.success(),
        "display/raw-ptr formatted panic capture failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let lean = fix.lean();
    assert!(lean.contains("Trusted.MirAst.TerminatorKind.unsupported"), "{lean}");
    let manifest = fix.manifest();
    let raw_body = manifest["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .find(|b| b["identity"] == "rust-path-v1::raw_ptr_deref_with_fmt_assert")
        .expect("raw_ptr_deref_with_fmt_assert body");
    assert!(
        raw_body["local_tys"].as_array().unwrap().iter().filter(|t| t["kind"] == "unit").count()
            >= 5,
        "erased formatting locals must lower to unit beside raw pointer: {raw_body}"
    );
}

#[test]
fn fail_closed_negative_controls_for_panic_erasure() {
    let cases: &[(&str, &[&str], &str, &str)] = &[
        (
            "drop_local_cleanup_under_unwind",
            &["--select=selected"],
            r#"
pub fn selected(c: bool, x: u32) -> u32 {
    let b = Box::new(x);
    assert!(c, "x={x}");
    *b
}
"#,
            "cleanup block",
        ),
        (
            "local_helper_call_stops_backward_erasure",
            &["--select=selected", "--panic=abort"],
            r#"
#[track_caller]
fn helper(x: u32) -> u32 {
    x
}
pub fn selected(x: u32) -> ! {
    panic!("{}", helper(x));
}
"#,
            "#[track_caller]",
        ),
        (
            "non_diverging_if_branch_format_args",
            &["--select=selected", "--panic=abort"],
            r#"
pub fn selected(cond: bool, x: u32) -> u32 {
    if cond {
        let _args = core::format_args!("x={x}");
    }
    x
}
"#,
            "Arguments",
        ),
        (
            "direct_location_caller_in_unreachable",
            &["--select=selected", "--panic=abort"],
            r#"
pub fn selected() -> ! {
    unreachable!("at {:?}", core::panic::Location::caller());
}
"#,
            "Location",
        ),
    ];

    for &(label, flags, src, needle) in cases {
        let fix = CaptureFixture::new(src);
        let out = fix.cmd(flags);
        assert_eq!(
            out.status.code(),
            Some(1),
            "{label}: expected exit code 1:\n{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        let rec = receipt(&out);
        assert_eq!(rec["status"], "unsupported", "{label}: {rec}");
        assert!(rec.to_string().contains(needle), "{label}: missing `{needle}` in {rec}");
        fix.assert_no_published_artifacts();
    }
}
