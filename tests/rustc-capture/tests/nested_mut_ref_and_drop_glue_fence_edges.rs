// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering the `& &mut T` deref-copy read-only fence and
//! `ManuallyDrop` / nested `Drop` impl rejections in drop-glue checking.

#![forbid(unsafe_code)]
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{
    path::PathBuf,
    process::{Command, Output},
};

use serde_json::Value;

struct Capture {
    dir: tempfile::TempDir,
    source: PathBuf,
    out_dir: PathBuf,
}

impl Capture {
    fn new(src: &str) -> Self {
        let dir = tempfile::tempdir().expect("create temp capture dir");
        let source = dir.path().join("lib.rs");
        std::fs::write(&source, src).expect("write lib.rs fixture");
        let out_dir = dir.path().join("out");
        Self { dir, source, out_dir }
    }

    fn run(&self, extra_args: &[&str]) -> Output {
        let sysroot =
            anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot");
        Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
            .current_dir(self.dir.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.source)
            .arg("--crate-name=fence_probe")
            .arg("--crate-type=lib")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--out-dir")
            .arg(&self.out_dir)
            .arg("--sysroot")
            .arg(sysroot)
            .arg("--source-file")
            .arg(&self.source)
            .args(extra_args)
            .output()
            .expect("invoke anneal-rustc-capture-test-bin")
    }

    fn manifest(&self) -> Value {
        let bytes = std::fs::read(self.out_dir.join("capture.json")).expect("read capture.json");
        serde_json::from_slice(&bytes).expect("parse capture.json")
    }
}

fn status_json(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).expect("parse capture status JSON")
}

fn assert_capture_fails(name: &str, src: &str, extra_args: &[&str], needle: &str) {
    let cap = Capture::new(src);
    let out = cap.run(extra_args);
    assert_eq!(
        out.status.code(),
        Some(1),
        "{name}: expected exit 1, got {out:?}\nstderr={}",
        String::from_utf8_lossy(&out.stderr)
    );
    let st = status_json(&out);
    assert_eq!(st["status"], "unsupported", "{name}: {st}");
    assert!(st.to_string().contains(needle), "{name}: expected `{needle}` in `{st}`");
}

#[test]
fn nested_mut_ref_positive_allows_field_read_shared_reborrow_and_scalar_read() {
    let src = r#"
pub struct Inner {
    pub val: u32,
    pub flag: bool,
}

fn check_ref(r: &u32) -> bool {
    *r > 5
}

pub fn guard_field_and_reborrow(x: &mut Inner) -> u32 {
    match x {
        s if s.flag && check_ref(&s.val) => {
            s.val += 1;
            s.val
        }
        s => s.val,
    }
}

pub fn guard_scalar_read(x: &mut u32) -> u32 {
    match x {
        v if *v > 10 => {
            *v = 10;
            *v
        }
        v => *v,
    }
}
"#;
    let cap = Capture::new(src);
    let out = cap.run(&["--scope=crate"]);
    assert!(
        out.status.success(),
        "expected positive &mut guard capture to pass: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(status_json(&out)["status"], "captured");
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies array");
    for name in ["guard_field_and_reborrow", "guard_scalar_read"] {
        assert!(
            bodies.iter().any(|b| b["identity"].as_str().is_some_and(|id| id.ends_with(name))),
            "missing `{name}` in captured bodies"
        );
    }
}

#[test]
fn nested_mut_ref_negative_controls_refuse_raw_borrow_discriminant_and_index() {
    let expected = "copied out of a `& &mut T` may only be reborrowed shared or read";
    for (name, src) in [
        (
            "raw-const-deref-copy",
            "pub struct S(pub u32);\n\
             pub fn selected(m: &mut S) -> *const S { let g = &m; &raw const **g }\n",
        ),
        (
            "discriminant-inspect-deref-copy",
            "pub enum E { A(u32), B }\n\
             pub fn selected(m: &mut E) -> bool { let g = &m; matches!(**g, E::A(_)) }\n",
        ),
        (
            "index-projection-deref-copy",
            "pub fn selected(m: &mut [u32; 2]) -> u32 { let g = &m; (**g)[0] }\n",
        ),
    ] {
        assert_capture_fails(name, src, &["--select=selected"], expected);
    }
}

#[test]
fn drop_glue_positive_allows_box_option_box_and_vec_array() {
    let src = "\
pub fn selected(_x: (Box<u8>, Option<Box<u32>>, [Vec<u8>; 2])) {}
";
    let cap = Capture::new(src);
    let out = cap.run(&["--select=selected", "--panic=abort"]);
    assert!(
        out.status.success(),
        "expected composite Box/Option/Vec drop glue to succeed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(status_json(&out)["status"], "captured");
    let manifest = cap.manifest();
    let bodies = manifest["program"]["bodies"].as_array().expect("bodies array");
    assert_eq!(bodies.len(), 1);
}

#[test]
fn drop_glue_negative_controls_refuse_manually_drop_and_nested_drop_impls() {
    // `types::ty` rejects `ManuallyDrop` during `local_decls` translation
    // before terminator `check_drop_glue_tree` runs, while local `Drop` enums
    // pass `types::ty` and hit `check_drop_glue_tree`'s recursive `has_dtor`
    // check through `Box`, `Option`, and arrays.
    for (name, src, needle) in [
        (
            "box-manually-drop",
            "pub fn selected(_x: Box<core::mem::ManuallyDrop<Box<u32>>>) {}\n",
            "ManuallyDrop",
        ),
        (
            "struct-manually-drop",
            "pub struct Wrap { pub b: Box<u8>, pub m: core::mem::ManuallyDrop<u32> }\n\
             pub fn selected(_w: Wrap) {}\n",
            "ManuallyDrop",
        ),
        (
            "tuple-array-manually-drop",
            "pub fn selected(_x: (Box<u8>, [core::mem::ManuallyDrop<u32>; 2])) {}\n",
            "ManuallyDrop",
        ),
        (
            "box-drop-enum",
            "pub enum DropEnum { A }\n\
             impl Drop for DropEnum { fn drop(&mut self) {} }\n\
             pub fn selected(_x: Box<DropEnum>) {}\n",
            "Drop of a type with a Drop impl",
        ),
        (
            "option-drop-enum",
            "pub enum DropEnum { A }\n\
             impl Drop for DropEnum { fn drop(&mut self) {} }\n\
             pub fn selected(_x: Option<DropEnum>) {}\n",
            "Drop of a type with a Drop impl",
        ),
        (
            "array-drop-enum",
            "pub enum DropEnum { A }\n\
             impl Drop for DropEnum { fn drop(&mut self) {} }\n\
             pub fn selected(_x: [DropEnum; 2]) {}\n",
            "Drop of a type with a Drop impl",
        ),
    ] {
        assert_capture_fails(name, src, &["--select=selected", "--panic=abort"], needle);
    }
}
