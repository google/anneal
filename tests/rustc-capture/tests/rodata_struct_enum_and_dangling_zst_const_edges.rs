// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `.rodata` struct padding (`RodataByte::Uninit`),
//! ZST constants (`ConstLit::ZeroSized`), and aligned dangling ZST pointer
//! vs. fail-closed invalid constant pointer refusals in `anneal-rustc-capture`.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![forbid(unsafe_code)]

use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

use serde_json::Value;

const POS_SOURCE: &str = r#"#![no_std]

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Padded {
    pub a: u8,
    pub b: u32,
}

#[derive(Clone, Copy)]
pub struct TagZst;

#[derive(Clone, Copy)]
pub enum UnitEnum {
    Only,
}

const PADDED_VAL: Padded = Padded { a: 7, b: 9 };
const TAG_ZST_VAL: TagZst = TagZst;
const UNIT_ENUM_VAL: UnitEnum = UnitEnum::Only;
const DANGLING_U64_ZST_PTR: *const [u64; 0] = 8usize as *const [u64; 0];
const EMPTY_STR: &str = "";

pub fn padded_const() -> Padded {
    PADDED_VAL
}

pub fn tag_zst_const() -> TagZst {
    TAG_ZST_VAL
}

pub fn unit_enum_const() -> UnitEnum {
    UNIT_ENUM_VAL
}

pub fn dangling_zst_ptr_const() -> *const [u64; 0] {
    DANGLING_U64_ZST_PTR
}

pub fn empty_slice_const() -> &'static [u8] {
    b""
}

pub fn empty_str_const() -> &'static str {
    EMPTY_STR
}
"#;

fn run_capture(dir: &Path, src: &str, crate_name: &str, selects: &[&str]) -> Output {
    let sysroot = anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot");
    fs::write(dir.join("lib.rs"), src).expect("write fixture source");

    let mut cmd = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
    cmd.current_dir(dir).args([
        "capture",
        "--crate-root",
        "lib.rs",
        &format!("--crate-name={crate_name}"),
        "--crate-type=lib",
        "--edition=2021",
        "--target=x86_64-unknown-linux-gnu",
        "--source-file",
        "lib.rs",
        "--out-dir",
        "out",
    ]);
    for sel in selects {
        cmd.arg(format!("--select={sel}"));
    }
    cmd.arg("--sysroot").arg(&sysroot).output().expect("invoke anneal-rustc-capture-test-bin")
}

fn collect_const_lits<'a>(val: &'a Value, out: &mut Vec<&'a Value>) {
    match val {
        Value::Object(map) => {
            if let Some(lit) = map.get("lit") {
                out.push(lit);
            }
            for child in map.values() {
                collect_const_lits(child, out);
            }
        }
        Value::Array(items) => {
            for item in items {
                collect_const_lits(item, out);
            }
        }
        _ => {}
    }
}

fn body_const_lits<'a>(manifest: &'a Value, fn_suffix: &str) -> Vec<&'a Value> {
    let bodies = manifest["program"]["bodies"].as_array().expect("program.bodies array");
    let body = bodies
        .iter()
        .find(|b| b["identity"].as_str().is_some_and(|n| n.ends_with(fn_suffix)))
        .unwrap_or_else(|| panic!("missing captured body ending with {fn_suffix:?}"));
    let mut lits = Vec::new();
    collect_const_lits(&body["blocks"], &mut lits);
    lits
}

#[test]
fn padded_rodata_uninit_zst_and_aligned_dangling_zst_const_capture() {
    let dir = tempfile::tempdir().expect("create positive capture tempdir");
    let base = fs::canonicalize(dir.path()).expect("canonicalize tempdir");
    let selects = [
        "padded_const",
        "tag_zst_const",
        "unit_enum_const",
        "dangling_zst_ptr_const",
        "empty_slice_const",
        "empty_str_const",
    ];
    let out = run_capture(&base, POS_SOURCE, "rodata_pos", &selects);
    assert!(
        out.status.success(),
        "capture failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let json_bytes = fs::read(base.join("out/capture.json")).expect("read capture.json");
    let manifest: Value = serde_json::from_slice(&json_bytes).expect("parse capture.json");
    let lean_src = fs::read_to_string(base.join("out/Captured.lean")).expect("read Captured.lean");

    let padded_lits = body_const_lits(&manifest, "::padded_const");
    let expected_padded_bytes = vec![
        serde_json::json!({"kind": "init", "byte": 7}),
        serde_json::json!({"kind": "uninit"}),
        serde_json::json!({"kind": "uninit"}),
        serde_json::json!({"kind": "uninit"}),
        serde_json::json!({"kind": "init", "byte": 9}),
        serde_json::json!({"kind": "init", "byte": 0}),
        serde_json::json!({"kind": "init", "byte": 0}),
        serde_json::json!({"kind": "init", "byte": 0}),
    ];
    assert!(
        padded_lits.iter().any(|lit| {
            lit["kind"] == "rodata_bytes" && lit["bytes"].as_array() == Some(&expected_padded_bytes)
        }),
        "expected exact Padded RodataByte::Init/Uninit sequence, got: {padded_lits:?}"
    );
    assert!(lean_src.contains("Trusted.MirAst.RodataByte.uninit"));
    assert!(lean_src.contains("(Trusted.MirAst.RodataByte.init 7)"));
    assert!(lean_src.contains("(Trusted.MirAst.RodataByte.init 9)"));

    for fn_name in ["::tag_zst_const", "::unit_enum_const"] {
        let lits = body_const_lits(&manifest, fn_name);
        assert!(
            lits.iter().any(|lit| lit["kind"] == "zero_sized"),
            "expected ConstLit::ZeroSized in {fn_name}, got: {lits:?}"
        );
    }
    assert!(lean_src.contains("Trusted.MirAst.ConstLit.zeroSized"));

    let dangling_lits = body_const_lits(&manifest, "::dangling_zst_ptr_const");
    assert!(
        dangling_lits.iter().any(|lit| {
            lit["kind"] == "rodata_ref"
                && lit["bytes"].as_array().is_some_and(Vec::is_empty)
                && lit["align_log2"] == 3
                && lit["offset_bytes"] == 0
                && lit["slice_len"].is_null()
        }),
        "expected aligned dangling ZST RodataRef (align_log2=3): {dangling_lits:?}"
    );
    assert!(lean_src.contains("(Trusted.MirAst.ConstLit.rodataRef [] 3 0 none)"));

    let empty_slice_lits = body_const_lits(&manifest, "::empty_slice_const");
    assert!(
        empty_slice_lits.iter().any(|lit| {
            lit["kind"] == "rodata_ref"
                && lit["bytes"].as_array().is_some_and(Vec::is_empty)
                && lit["align_log2"] == 0
                && lit["offset_bytes"] == 0
                && lit["slice_len"].is_null()
        }),
        "expected empty byte-array RodataRef (align_log2=0, slice_len=null): {empty_slice_lits:?}"
    );
    assert!(lean_src.contains("(Trusted.MirAst.ConstLit.rodataRef [] 0 0 none)"));

    let empty_str_lits = body_const_lits(&manifest, "::empty_str_const");
    assert!(
        empty_str_lits.iter().any(|lit| {
            lit["kind"] == "rodata_ref"
                && lit["bytes"].as_array().is_some_and(Vec::is_empty)
                && lit["align_log2"] == 0
                && lit["offset_bytes"] == 0
                && lit["slice_len"] == 0
        }),
        "expected empty str RodataRef (align_log2=0, slice_len=0): {empty_str_lits:?}"
    );
    assert!(lean_src.contains("(Trusted.MirAst.ConstLit.rodataRef [] 0 0 (some 0))"));
}

#[test]
fn invalid_zst_non_zst_and_mutable_const_pointers_fail_closed() {
    let cases = [
        (
            "null_zst_ptr",
            "#![no_std]\npub fn f() -> *const () { const P: *const () = 0usize as *const (); P }\n",
            "non-ZST or invalid dangling integer pointer",
        ),
        (
            "misaligned_zst_ptr",
            "#![no_std]\npub fn f() -> *const [u64; 0] {\n    \
             const P: *const [u64; 0] = 4usize as *const [u64; 0];\n    P\n}\n",
            "non-ZST or invalid dangling integer pointer",
        ),
        (
            "non_zst_int_ptr",
            "#![no_std]\npub fn f() -> *const u32 {\n    \
             const P: *const u32 = 8usize as *const u32;\n    P\n}\n",
            "non-ZST or invalid dangling integer pointer",
        ),
        (
            "mut_const_ptr",
            "#![no_std]\npub fn f() -> *mut [u8; 0] {\n    \
             const P: *mut [u8; 0] = 8usize as *mut [u8; 0];\n    P\n}\n",
            "mutable constant references/pointers",
        ),
    ];

    for (tag, src, needle) in cases {
        let dir = tempfile::tempdir().expect("create negative capture tempdir");
        let base = fs::canonicalize(dir.path()).expect("canonicalize tempdir");
        let out = run_capture(&base, src, tag, &["f"]);
        assert_eq!(
            out.status.code(),
            Some(1),
            "{tag}: expected exit 1, stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let combined = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(combined.contains("unsupported"), "{tag}: missing unsupported in {combined:?}");
        assert!(combined.contains(needle), "{tag}: missing {needle:?} in {combined:?}");
    }
}
