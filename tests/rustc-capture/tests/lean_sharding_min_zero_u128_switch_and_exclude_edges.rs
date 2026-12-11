// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `--shard-min-bodies=0`, 128-bit `SwitchInt` decimal
//! and Lean serialization, and unexcludable nested definitions.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use serde_json::Value;

const BIN: &str = env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin");
const TARGET_TRIPLE: &str = "x86_64-unknown-linux-gnu";
const I128_MIN_DEC: &str = "170141183460469231731687303715884105728";
const U128_MAX_DEC: &str = "340282366920938463463374607431768211455";
const POW2_64_DEC: &str = "18446744073709551616";

fn sysroot() -> PathBuf {
    anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

fn parse_json(out: &Output) -> Value {
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    serde_json::from_str(stdout.trim()).unwrap_or_else(|e| {
        panic!("expected JSON on stdout ({e}); stdout={stdout:?}, stderr={stderr:?}")
    })
}

fn run_capture(src_path: &Path, out_dir: &Path, extra_args: &[&str]) -> Output {
    Command::new(BIN)
        .arg("capture")
        .arg(format!("--crate-root={}", src_path.display()))
        .arg("--crate-name=sample")
        .arg(format!("--target={TARGET_TRIPLE}"))
        .arg(format!("--out-dir={}", out_dir.display()))
        .arg(format!("--sysroot={}", sysroot().display()))
        .arg(format!("--source-file={}", src_path.display()))
        .args(extra_args)
        .output()
        .expect("spawn anneal-rustc-capture-test-bin")
}

#[test]
fn sharding_min_zero_and_i128_u128_switch_int_serialization() {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();
    let src = root.join("lib.rs");
    fs::write(
        &src,
        "pub fn classify_128(x: i128, y: u128) -> u32 {\n\
             let a = match x {\n\
                 i128::MIN => 1,\n\
                 -1 => 2,\n\
                 _ => 3,\n\
             };\n\
             let b = match y {\n\
                 u128::MAX => 10,\n\
                 0x1_0000_0000_0000_0000u128 => 20,\n\
                 _ => 30,\n\
             };\n\
             a + b\n\
         }\n",
    )
    .unwrap();

    let out_dir = root.join("out_sharded");
    let out = run_capture(&src, &out_dir, &["--select=classify_128", "--shard-min-bodies=0"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let status = parse_json(&out);
    assert_eq!(status["status"], "captured", "{status}");
    assert_eq!(status["shard_count"], 1, "{status}");

    let shards_path = out_dir.join("capture_shards.json");
    assert!(shards_path.is_file(), "missing {}", shards_path.display());
    let shards: Value = serde_json::from_slice(&fs::read(&shards_path).unwrap()).unwrap();
    assert_eq!(shards["total_shards"], 1, "{shards}");

    let captured_lean = fs::read_to_string(out_dir.join("Captured.lean")).unwrap();
    assert!(captured_lean.contains("public import Captured.Shard_000"), "{captured_lean}");
    assert!(captured_lean.contains("Captured.Shard_000.shard_bodies"), "{captured_lean}");

    let shard_000_path = out_dir.join("Captured/Shard_000.lean");
    assert!(shard_000_path.is_file(), "missing {}", shard_000_path.display());
    let shard_000 = fs::read_to_string(&shard_000_path).unwrap();

    let cap: Value =
        serde_json::from_slice(&fs::read(out_dir.join("capture.json")).unwrap()).unwrap();
    let mut json_targets = Vec::new();
    for block in cap["program"]["bodies"][0]["blocks"].as_array().unwrap() {
        let term = &block["terminator"];
        if term["kind"] == "switch_int" {
            for entry in term["targets"].as_array().unwrap() {
                json_targets.push(entry[0].as_str().unwrap().to_owned());
            }
        }
    }

    for dec in [I128_MIN_DEC, U128_MAX_DEC, POW2_64_DEC] {
        assert!(
            json_targets.iter().any(|t| t == dec),
            "missing 128-bit decimal {dec} in capture.json targets: {json_targets:?}"
        );
        let lean_lit = format!("(BitVec.ofNat 128 {dec})");
        assert!(
            shard_000.contains(&lean_lit),
            "missing `{lean_lit}` in Captured/Shard_000.lean:\n{shard_000}"
        );
    }
}

#[test]
fn unexcludable_nested_defs_under_exclude_trait_fail_closed() {
    let tmp = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(tmp.path()).unwrap();

    // Positive control: clean `core::fmt::Debug` impl excludes cleanly.
    let clean_src = root.join("clean.rs");
    fs::write(
        &clean_src,
        "pub struct Clean;\n\
         impl core::fmt::Debug for Clean {\n\
             fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                 f.write_str(\"Clean\")\n\
             }\n\
         }\n\
         pub fn ok() -> u32 { 1 }\n",
    )
    .unwrap();
    let clean_out = root.join("out_clean");
    let clean_res =
        run_capture(&clean_src, &clean_out, &["--scope=crate", "--exclude-trait=core::fmt::Debug"]);
    assert_eq!(clean_res.status.code(), Some(0), "{clean_res:?}");
    assert_eq!(parse_json(&clean_res)["status"], "captured");

    // Negative controls: unexcludable items nested inside excluded trait impls
    // remain in the required whole-crate census and fail capture.
    let cases = [
        (
            "nested_static",
            "pub struct S;\n\
             impl core::fmt::Debug for S {\n\
                 fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                     static HIDDEN: u32 = 7;\n\
                     let _ = HIDDEN;\n\
                     f.write_str(\"S\")\n\
                 }\n\
             }\n\
             pub fn ok() -> u32 { 1 }\n",
            "Static",
        ),
        (
            "nested_foreign_mod",
            "pub struct F;\n\
             impl core::fmt::Debug for F {\n\
                 fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                     unsafe extern \"C\" { fn hidden_ext(); }\n\
                     let _ = hidden_ext as unsafe extern \"C\" fn();\n\
                     f.write_str(\"F\")\n\
                 }\n\
             }\n\
             pub fn ok() -> u32 { 1 }\n",
            "extern",
        ),
        (
            "nested_no_mangle",
            "pub struct N;\n\
             impl core::fmt::Display for N {\n\
                 fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                     #[unsafe(no_mangle)] fn hidden_nm() -> u32 { 9 }\n\
                     let _ = hidden_nm();\n\
                     f.write_str(\"N\")\n\
                 }\n\
             }\n\
             pub fn ok() -> u32 { 1 }\n",
            "no_mangle",
        ),
        (
            "nested_unsafe_asm",
            "pub struct U;\n\
             impl core::fmt::Display for U {\n\
                 fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                     unsafe fn hidden_u() {\n\
                         unsafe { core::arch::asm!(\"\"); }\n\
                     }\n\
                     let _ = hidden_u as unsafe fn();\n\
                     f.write_str(\"U\")\n\
                 }\n\
             }\n\
             pub fn ok() -> u32 { 1 }\n",
            "asm",
        ),
    ];

    // Also verify a safe-bodied nested `unsafe fn` is kept in the required
    // whole-crate census rather than excluded alongside `Display::fmt`.
    let unsafe_src = root.join("nested_unsafe_fn.rs");
    fs::write(
        &unsafe_src,
        "pub struct V;\n\
         impl core::fmt::Display for V {\n\
             fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {\n\
                 unsafe fn kept_unsafe() -> u32 { 3 }\n\
                 let _ = kept_unsafe as unsafe fn() -> u32;\n\
                 f.write_str(\"V\")\n\
             }\n\
         }\n\
         pub fn ok() -> u32 { 1 }\n",
    )
    .unwrap();
    let unsafe_out = root.join("out_nested_unsafe_kept");
    let unsafe_res = run_capture(
        &unsafe_src,
        &unsafe_out,
        &[
            "--scope=crate",
            "--exclude-trait=core::fmt::Debug",
            "--exclude-trait=core::fmt::Display",
        ],
    );
    assert_eq!(unsafe_res.status.code(), Some(0), "{unsafe_res:?}");
    let unsafe_status = parse_json(&unsafe_res);
    assert_eq!(unsafe_status["selected_count"], 2, "{unsafe_status}");
    let unsafe_cap: Value =
        serde_json::from_slice(&fs::read(unsafe_out.join("capture.json")).unwrap()).unwrap();
    assert!(
        unsafe_cap["census"].as_array().unwrap().iter().any(|item| {
            item["path"].as_str().is_some_and(|p| p.contains("kept_unsafe"))
                && item["required"] == true
                && item["selected"] == true
        }),
        "expected kept_unsafe in required census: {}",
        unsafe_cap["census"]
    );

    for (label, code, needle) in cases {
        let src = root.join(format!("{label}.rs"));
        fs::write(&src, code).unwrap();
        let out_dir = root.join(format!("out_{label}"));
        let res = run_capture(
            &src,
            &out_dir,
            &[
                "--scope=crate",
                "--exclude-trait=core::fmt::Debug",
                "--exclude-trait=core::fmt::Display",
            ],
        );
        assert_eq!(res.status.code(), Some(1), "{label}: {res:?}");
        let fail = parse_json(&res);
        assert_ne!(fail["status"], "captured", "{label}: {fail}");
        let msg = fail.to_string();
        assert!(
            msg.to_ascii_lowercase().contains(&needle.to_ascii_lowercase()),
            "{label}: expected `{needle}` in {fail}"
        );
        assert!(!out_dir.exists(), "{label} left published dir {}", out_dir.display());
    }
}
