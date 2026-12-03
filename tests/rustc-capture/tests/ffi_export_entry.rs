// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture fence, `Body.abi`, `UnwindTerminateReason`, and `ffi_exports.json`
//! tests for admitted non-unwinding foreign-ABI export definitions.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{
    path::PathBuf,
    process::{Command, Output},
};

use serde_json::Value;

fn sysroot() -> PathBuf {
    anneal_testkit::default_rust_sysroot().expect("resolve pinned compiler sysroot")
}

struct ExportCapture {
    directory: tempfile::TempDir,
    source: PathBuf,
    output: PathBuf,
}

impl ExportCapture {
    fn new(source: &str) -> Self {
        let directory = tempfile::tempdir().expect("create capture fixture");
        let source_path = directory.path().join("lib.rs");
        std::fs::write(&source_path, source).expect("write capture fixture");
        let output = directory.path().join("output");
        Self { directory, source: source_path, output }
    }

    fn command_without_foreign_opt_in(&self) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
        command
            .current_dir(self.directory.path())
            .arg("capture")
            .arg("--crate-root")
            .arg(&self.source)
            .arg("--crate-name=ffi_export_fixture")
            .arg("--target=x86_64-unknown-linux-gnu")
            .arg("--panic=unwind")
            .arg("--out-dir")
            .arg(&self.output)
            .arg("--sysroot")
            .arg(sysroot())
            .arg("--source-file")
            .arg(&self.source);
        command
    }

    fn command(&self) -> Command {
        let mut command = self.command_without_foreign_opt_in();
        command.arg("--allow-foreign-exports");
        command
    }

    fn lean_source(&self) -> String {
        std::fs::read_to_string(self.output.join("Captured.lean")).expect("read Captured.lean")
    }

    fn capture_manifest(&self) -> Value {
        serde_json::from_slice(
            &std::fs::read(self.output.join("capture.json")).expect("read capture.json"),
        )
        .expect("parse capture.json")
    }

    fn ffi_exports_manifest(&self) -> Value {
        serde_json::from_slice(
            &std::fs::read(self.output.join("ffi_exports.json")).expect("read ffi_exports.json"),
        )
        .expect("parse ffi_exports.json")
    }
}

fn parse_stdout_json(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "failed to parse stdout JSON ({e}); stdout={}, stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

#[test]
fn scalar_extern_c_export_captures_under_unwind_with_terminate_reason_and_manifest() {
    // Scalar export matching a color-to-pixel-format classifier with a guarded
    // checked addition under `-Coverflow-checks=yes` and `--panic=unwind`.
    let source = r#"
#[unsafe(no_mangle)]
pub extern "C" fn color_to_pix_fmt_canary(
    bit_depth: u32,
    subsampling_x: u32,
    subsampling_y: u32,
) -> i32 {
    let sub_bits = (subsampling_x & 1) + (subsampling_y & 1);
    match (bit_depth, sub_bits) {
        (8, 2) => 0,
        (10, 2) => 1,
        (8, 1) => 2,
        (8, 0) => 3,
        _ => -1,
    }
}
"#;
    let fixture = ExportCapture::new(source);
    let output = fixture.command().arg("--scope=crate").arg("--overflow-checks").output().unwrap();
    assert!(
        output.status.success(),
        "capture failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let resp = parse_stdout_json(&output);
    assert_eq!(resp["status"], "captured");
    assert_eq!(resp["ffi_export_count"], 1);
    assert!(resp["ffi_exports"].as_str().unwrap().ends_with("ffi_exports.json"));

    let lean = fixture.lean_source();
    assert!(lean.contains("abi := (Trusted.MirAst.AbiKind.c false)"), "{lean}");
    assert!(lean.contains("Trusted.MirAst.UnwindAction.terminate)"), "{lean}");

    let cap = fixture.capture_manifest();
    assert_eq!(cap["configuration"]["panic"], "unwind");
    assert_eq!(
        cap["program"]["bodies"][0]["abi"],
        serde_json::json!({"kind": "c", "unwind": false})
    );
    // Verify `UnwindTerminateReason::Abi` is preserved in capture JSON.
    let cap_text = cap.to_string();
    assert!(cap_text.contains(r#""kind":"terminate","reason":"abi""#), "{cap_text}");

    let exports = fixture.ffi_exports_manifest();
    assert_eq!(exports["schema_version"], 1);
    assert_eq!(exports["target"], "x86_64-unknown-linux-gnu");
    assert_eq!(exports["pointer_bits"], 64);
    assert_eq!(exports["exports"].as_array().unwrap().len(), 1);
    let entry = &exports["exports"][0];
    assert_eq!(entry["symbol"], "color_to_pix_fmt_canary");
    assert_eq!(entry["symbol_binding"], "no_mangle");
    assert_eq!(entry["is_unsafe"], false);
    assert_eq!(entry["abi"]["kind"], "c");
    assert_eq!(entry["abi"]["unwind"], false);
    assert_eq!(entry["abi"]["c_variadic"], false);
    assert_eq!(entry["signature_sha256"].as_str().unwrap().len(), 64);
    let params = entry["params"].as_array().unwrap();
    assert_eq!(params.len(), 3);
    for (idx, expected_name) in ["bit_depth", "subsampling_x", "subsampling_y"].iter().enumerate() {
        assert_eq!(params[idx]["name"], *expected_name);
        assert_eq!(params[idx]["validity_class"], "baseline_initialized");
        assert!(params[idx].get("extra_validity_reasons").is_none());
        assert_eq!(params[idx]["pass_mode"]["mode"], "direct");
    }
}

#[test]
fn export_manifest_preserves_hir_c_aliases_layouts_discriminants_and_extra_validity() {
    let source = r#"
use core::ffi::{c_char, c_int, c_long};

#[repr(C)]
pub struct Pair {
    pub a: u8,
    pub b: u32,
}

#[repr(u8)]
pub enum Mode {
    Fast = 0,
    Accurate = 2,
}

#[unsafe(export_name = "custom_c_export")]
pub unsafe extern "C" fn renamed(
    ch: c_char,
    len: c_long,
    flag: bool,
    mode: Mode,
    pair: Pair,
    out: *mut c_int,
) -> c_int {
    let _ = (ch, len, flag, mode, pair, out);
    0
}

#[unsafe(no_mangle)]
pub extern "system" fn linux_system_export(
    r: &u32,
    opt_r: Option<&u32>,
    x: u32,
) -> u32 {
    let _ = opt_r;
    (*r).wrapping_add(x)
}

pub mod libc {
    #[allow(non_camel_case_types)]
    pub type c_long = u8;
}

#[unsafe(no_mangle)]
pub extern "C" fn local_alias_not_spoofed(x: libc::c_long) -> u8 {
    x
}

#[unsafe(no_mangle)]
pub extern "C" fn anon_param_collision(_: u32, arg0: u32) -> u32 {
    arg0
}
"#;
    let fixture = ExportCapture::new(source);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        output.status.success(),
        "capture failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let lean = fixture.lean_source();
    assert!(lean.contains("abi := (Trusted.MirAst.AbiKind.c false)"), "{lean}");
    assert!(lean.contains("abi := (Trusted.MirAst.AbiKind.system false)"), "{lean}");

    let exports = fixture.ffi_exports_manifest();
    assert_eq!(exports["c_char_signed"], true);
    let entries = exports["exports"].as_array().unwrap();
    assert_eq!(entries.len(), 4);

    let renamed =
        entries.iter().find(|e| e["symbol"] == "custom_c_export").expect("custom_c_export entry");
    assert_eq!(renamed["symbol_binding"], "export_name");
    assert_eq!(renamed["is_unsafe"], true);
    let params = renamed["params"].as_array().unwrap();
    // HIR C alias tags survive MIR alias erasure.
    assert_eq!(params[0]["ty"]["c_alias"], "c_char");
    assert_eq!(params[0]["validity_class"], "baseline_initialized");
    assert_eq!(params[1]["ty"]["c_alias"], "c_long");
    assert_eq!(params[1]["validity_class"], "baseline_initialized");
    // Extra-validity parameters are flagged; baseline parameters are not.
    assert_eq!(params[2]["validity_class"], "extra_validity");
    assert_eq!(params[3]["validity_class"], "extra_validity");
    assert_eq!(params[4]["validity_class"], "baseline_initialized");
    assert_eq!(params[5]["validity_class"], "baseline_initialized");
    assert_eq!(params[5]["ty"]["pointee"]["c_alias"], "c_int");
    assert_eq!(renamed["ret"]["ty"]["c_alias"], "c_int");

    // `layout_of` size/align/field offsets and `repr` flags recorded for
    // `Pair`.
    let records = exports["records"].as_array().unwrap();
    let pair = records.iter().find(|r| r["rust_name"] == "Pair").expect("Pair record");
    assert_eq!(pair["repr"]["c"], true);
    assert_eq!(pair["size_bytes"], 8);
    assert_eq!(pair["align_bytes"], 4);
    assert_eq!(pair["fields"][0]["name"], "a");
    assert_eq!(pair["fields"][0]["offset_bytes"], 0);
    assert_eq!(pair["fields"][1]["name"], "b");
    assert_eq!(pair["fields"][1]["offset_bytes"], 4);

    // Enum discriminant set recorded for `Mode`.
    let enums = exports["enums"].as_array().unwrap();
    let mode = enums.iter().find(|e| e["rust_name"] == "Mode").expect("Mode enum");
    assert_eq!(mode["is_fieldless"], true);
    assert_eq!(mode["repr"]["int_repr"], "u8");
    let discrs = mode["discriminants"].as_array().unwrap();
    assert_eq!(discrs.len(), 2);
    assert_eq!(discrs[0]["name"], "Fast");
    assert_eq!(discrs[0]["value_str"], "0");
    assert_eq!(discrs[1]["name"], "Accurate");
    assert_eq!(discrs[1]["value_str"], "2");

    // `extern "system"` entry on Linux records `&u32` and `Option<&u32>` as
    // `extra_validity` (with Option-aware text), while `u32` stays
    // `baseline_initialized`.
    let sys_entry = entries
        .iter()
        .find(|e| e["symbol"] == "linux_system_export")
        .expect("linux_system_export entry");
    assert_eq!(sys_entry["abi"]["kind"], "system");
    assert_eq!(sys_entry["abi"]["unwind"], false);
    assert_eq!(sys_entry["params"][0]["validity_class"], "extra_validity");
    assert_eq!(sys_entry["params"][1]["validity_class"], "extra_validity");
    let opt_ref_reason = sys_entry["params"][1]["extra_validity_reasons"][0].as_str().unwrap();
    assert!(opt_ref_reason.contains("either null (`None`)"), "{opt_ref_reason}");
    assert!(!opt_ref_reason.contains("requires non-null"), "{opt_ref_reason}");
    assert_eq!(sys_entry["params"][2]["validity_class"], "baseline_initialized");

    // Local `mod libc { type c_long = u8; }` must never spoof a `c_alias` tag.
    let spoof = entries
        .iter()
        .find(|e| e["symbol"] == "local_alias_not_spoofed")
        .expect("local_alias_not_spoofed entry");
    assert!(spoof["params"][0]["ty"].get("c_alias").is_none(), "{spoof}");

    // Anonymous `_` parameter followed by explicit `arg0` must synthesize a
    // collision-free parameter name rather than duplicating `arg0`.
    let anon = entries
        .iter()
        .find(|e| e["symbol"] == "anon_param_collision")
        .expect("anon_param_collision entry");
    let p0 = anon["params"][0]["name"].as_str().unwrap();
    let p1 = anon["params"][1]["name"].as_str().unwrap();
    assert_eq!(p1, "arg0");
    assert_ne!(p0, p1, "synthesized param name must not collide with explicit `arg0`");
}

fn assert_refused_cases(cases: &[(&str, &str, &str)]) {
    for (name, source, expected_diag) in cases {
        let fixture = ExportCapture::new(source);
        let output = fixture.command().arg("--select=f").arg("--overflow-checks").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: unexpected status {output:?}");
        let resp = parse_stdout_json(&output);
        assert_eq!(resp["status"], "unsupported", "{name}: {resp}");
        assert!(
            resp.to_string().contains(expected_diag),
            "{name}: expected {expected_diag:?}, got {resp}"
        );
        assert!(
            std::fs::symlink_metadata(fixture.output.join("ffi_exports.json")).is_err(),
            "{name}: ffi_exports.json must not exist after failure"
        );
    }
}

#[test]
fn foreign_export_abi_and_attr_negative_controls_stay_refused() {
    assert_refused_cases(&[
        (
            "extern_c_unwind",
            r#"pub extern "C-unwind" fn f(x: u32) -> u32 { x }"#,
            "is unsupported: only non-variadic Rust and non-unwinding",
        ),
        (
            "extern_system_unwind",
            r#"pub extern "system-unwind" fn f(x: u32) -> u32 { x }"#,
            "is unsupported: only non-variadic Rust and non-unwinding",
        ),
        (
            "c_variadic",
            "#![feature(c_variadic)]\npub unsafe extern \"C\" fn f(x: i32, mut _args: ...) -> i32 { x }",
            "#![feature(c_variadic)] is unsupported during capture",
        ),
        (
            "rust_abi_no_mangle",
            "#[unsafe(no_mangle)]\npub fn f(x: u32) -> u32 { x }",
            "codegen attribute flags NO_MANGLE are unsupported",
        ),
        (
            "rust_abi_export_name",
            "#[unsafe(export_name = \"rust_sym\")]\npub fn f(x: u32) -> u32 { x }",
            "exported symbol name `rust_sym` is unsupported",
        ),
        (
            "foreign_abi_link_section",
            "#[unsafe(link_section = \".text.custom\")]\npub extern \"C\" fn f(x: u32) -> u32 { x }",
            "link section `.text.custom` is unsupported",
        ),
        (
            "droppable_local_cleanup_block",
            r#"
pub struct Guard;
impl Drop for Guard {
    fn drop(&mut self) {}
}
#[unsafe(no_mangle)]
pub extern "C" fn f(x: u32) -> u32 {
    let _g = Guard;
    x + 1
}
"#,
            "export has a local with drop glue; `Drop::drop` may unwind, so rustc emits cleanup blocks",
        ),
    ]);
}

#[test]
fn foreign_export_reserved_symbol_names_stay_refused() {
    assert_refused_cases(&[
        (
            "reserved_export_name_rust_alloc",
            "#[unsafe(export_name = \"__rust_alloc\")]\npub extern \"C\" fn f(x: u32) -> u32 { x }",
            "exported symbol name `__rust_alloc` is reserved",
        ),
        (
            "reserved_export_name_eh_personality",
            "#[unsafe(export_name = \"rust_eh_personality\")]\npub extern \"C\" fn f(x: u32) -> u32 { x }",
            "exported symbol name `rust_eh_personality` is reserved",
        ),
        (
            "reserved_export_name_main",
            "#[unsafe(export_name = \"main\")]\npub extern \"C\" fn f(x: u32) -> u32 { x }",
            "exported symbol name `main` is reserved",
        ),
        (
            "reserved_export_name_memcpy",
            "#[unsafe(export_name = \"memcpy\")]\npub extern \"C\" fn f(x: u32) -> u32 { x }",
            "exported symbol name `memcpy` is reserved",
        ),
        (
            "reserved_export_name_atomic_builtin",
            "#[unsafe(export_name = \"__atomic_load_8\")]\npub extern \"C\" fn f(x: u32) -> u32 { x }",
            "exported symbol name `__atomic_load_8` is reserved",
        ),
    ]);

    // Also verify `#[unsafe(no_mangle)]` on a reserved compiler-builtin name
    // (`memcpy`) is refused fail-closed.
    let memcpy_fixture =
        ExportCapture::new("#[unsafe(no_mangle)]\npub extern \"C\" fn memcpy(x: u32) -> u32 { x }");
    let memcpy_out = memcpy_fixture.command().arg("--select=memcpy").output().unwrap();
    assert_eq!(memcpy_out.status.code(), Some(1), "memcpy: {memcpy_out:?}");
    let memcpy_resp = parse_stdout_json(&memcpy_out);
    assert_eq!(memcpy_resp["status"], "unsupported", "{memcpy_resp}");
    assert!(
        memcpy_resp.to_string().contains("exported symbol name `memcpy` is reserved"),
        "{memcpy_resp}"
    );
    assert!(std::fs::symlink_metadata(memcpy_fixture.output.join("ffi_exports.json")).is_err());
}

#[test]
fn foreign_export_mangled_and_versioned_symbol_names_stay_refused() {
    assert_refused_cases(&[
        (
            "reserved_export_name_cpp_mangled",
            "#[unsafe(export_name = \"_Znwm\")]\npub extern \"C\" fn f(x: u32) -> u32 { x }",
            "exported symbol name `_Znwm` is reserved",
        ),
        (
            "reserved_export_name_rust_legacy_mangled",
            "#[unsafe(export_name = \"_ZN4core3fooE\")]\npub extern \"C\" fn f(x: u32) -> u32 { x }",
            "exported symbol name `_ZN4core3fooE` is reserved",
        ),
        (
            "reserved_export_name_rust_v0_mangled",
            "#[unsafe(export_name = \"_RNvCs123_4core3foo\")]\npub extern \"C\" fn f(x: u32) -> u32 { x }",
            "exported symbol name `_RNvCs123_4core3foo` is reserved",
        ),
        (
            "invalid_versioned_export_name_memcpy",
            "#[unsafe(export_name = \"memcpy@@GLIBC_2.14\")]\npub extern \"C\" fn f(x: u32) -> u32 { x }",
            "exported symbol name `memcpy@@GLIBC_2.14` is invalid",
        ),
        (
            "invalid_versioned_export_name_malloc",
            "#[unsafe(export_name = \"malloc@GLIBC_2.2.5\")]\npub extern \"C\" fn f(x: u32) -> u32 { x }",
            "exported symbol name `malloc@GLIBC_2.2.5` is invalid",
        ),
    ]);
}

#[test]
fn foreign_export_with_late_bound_ref_and_projection_normalizes_cleanly() {
    let source = r#"
pub trait Mirror {
    type Assoc;
}
pub struct Wrap;
impl Mirror for Wrap {
    type Assoc = u32;
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn read_projected_ref<'a>(p: &'a <Wrap as Mirror>::Assoc) -> <Wrap as Mirror>::Assoc {
    *p
}
"#;
    let fixture = ExportCapture::new(source);
    let output = fixture.command().arg("--select=read_projected_ref").output().unwrap();
    assert!(
        output.status.success(),
        "capture failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let exports = fixture.ffi_exports_manifest();
    let entry = &exports["exports"][0];
    assert_eq!(entry["symbol"], "read_projected_ref");
    assert_eq!(entry["params"][0]["validity_class"], "extra_validity");
    assert_eq!(entry["params"][0]["ty"]["kind"], "ref");
    assert_eq!(entry["params"][0]["ty"]["pointee"]["kind"], "int");
    assert_eq!(entry["params"][0]["ty"]["pointee"]["bits"], 32);
    assert_eq!(entry["ret"]["ty"]["kind"], "int");
    assert_eq!(entry["ret"]["ty"]["bits"], 32);
}

#[test]
fn foreign_export_refused_without_allow_foreign_exports_flag() {
    let source = r#"
#[unsafe(no_mangle)]
pub extern "C" fn add_one(x: u32) -> u32 {
    x.wrapping_add(1)
}
"#;
    let fixture = ExportCapture::new(source);
    let output =
        fixture.command_without_foreign_opt_in().arg("--select=add_one").output().unwrap();
    assert!(!output.status.success(), "expected refusal without --allow-foreign-exports");
    let json = parse_stdout_json(&output);
    assert_eq!(json["status"], "unsupported");
    let reason = json["unsupported"][0]["reason"].as_str().unwrap_or("");
    assert!(
        reason.contains("only non-variadic Rust ABI functions are admitted"),
        "unexpected reason: {reason}"
    );
    assert!(
        !fixture.output.join("ffi_exports.json").exists(),
        "ffi_exports.json must not be emitted when foreign exports are refused"
    );

    // `extern "system"`, `--scope=crate`, and transitive foreign-ABI callees
    // must likewise remain refused when `--allow-foreign-exports` is omitted.
    let system_fixture = ExportCapture::new(
        r#"
#[unsafe(no_mangle)]
pub extern "system" fn sys_add(x: u32) -> u32 { x.wrapping_add(1) }
"#,
    );
    let sys_out = system_fixture
        .command_without_foreign_opt_in()
        .arg("--scope=crate")
        .output()
        .unwrap();
    assert!(!sys_out.status.success(), "expected extern \"system\" refusal without opt-in");
    let sys_json = parse_stdout_json(&sys_out);
    assert_eq!(sys_json["status"], "unsupported");
    assert!(
        sys_json["unsupported"][0]["reason"]
            .as_str()
            .unwrap_or("")
            .contains("only non-variadic Rust ABI functions are admitted")
    );
    assert!(!system_fixture.output.join("ffi_exports.json").exists());

    // Transitive foreign-ABI callees from a Rust-ABI root must also stay
    // refused.
    let callee_fixture = ExportCapture::new(
        r#"
extern "C" fn helper(x: u32) -> u32 { x.wrapping_add(1) }
pub fn entry(x: u32) -> u32 { helper(x) }
"#,
    );
    let callee_out = callee_fixture
        .command_without_foreign_opt_in()
        .arg("--select=entry")
        .output()
        .unwrap();
    assert!(!callee_out.status.success(), "expected transitive extern \"C\" refusal without opt-in");
    let callee_json = parse_stdout_json(&callee_out);
    assert_eq!(callee_json["status"], "unsupported");
    assert!(
        callee_json["unsupported"][0]["reason"]
            .as_str()
            .unwrap_or("")
            .contains("only non-variadic Rust ABI functions are admitted"),
        "unexpected transitive callee reason: {callee_json}"
    );
    assert!(!callee_fixture.output.join("ffi_exports.json").exists());

    // `--allow-foreign-exports` must conflict with `--stdlib-crate` at CLI
    // parse time.
    let conflict_out = fixture
        .command()
        .arg("--stdlib-crate=core")
        .arg("--select=add_one")
        .output()
        .unwrap();
    assert_eq!(
        conflict_out.status.code(),
        Some(2),
        "expected clap CLI conflict exit code 2, got {:?}: stderr={}",
        conflict_out.status.code(),
        String::from_utf8_lossy(&conflict_out.stderr)
    );
    let conflict_json = parse_stdout_json(&conflict_out);
    assert_eq!(conflict_json["status"], "tool_failed");
    let conflict_diag = conflict_json["diagnostics"][0].as_str().unwrap_or("");
    assert!(
        conflict_diag.contains("cannot be used with"),
        "expected clap conflict diagnostic, got: {conflict_json}"
    );
}

#[test]
fn repr_c_enum_negative_discriminant_uses_layout_tag_width_and_duplicate_symbol_refused() {
    // Regression test for `#[repr(C)]` enums (`repr.int == None`): on
    // x86_64-unknown-linux-gnu the in-memory C enum tag is 32-bit `c_int`, NOT
    // 64-bit `isize`, so `-1` must report `discr_bits = 32` and `0xffffffff`.
    let source = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub enum SignedStatus {
    Err = -1,
    Ok = 0,
    Busy = 1,
}

#[unsafe(no_mangle)]
pub extern "C" fn check_signed_status(s: SignedStatus) -> i32 {
    match s {
        SignedStatus::Err => -1,
        SignedStatus::Ok => 0,
        SignedStatus::Busy => 1,
    }
}
"#;
    let fixture = ExportCapture::new(source);
    let output = fixture.command().arg("--select=check_signed_status").output().unwrap();
    assert!(
        output.status.success(),
        "capture failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let exports = fixture.ffi_exports_manifest();
    let enums = exports["enums"].as_array().expect("enums array");
    let st = enums
        .iter()
        .find(|e| e["rust_name"].as_str().unwrap_or("").ends_with("SignedStatus"))
        .expect("SignedStatus enum layout");
    assert_eq!(st["size_bytes"], 4, "expected 4-byte repr(C) enum: {st}");
    assert_eq!(st["discr_bits"], 32, "expected 32-bit C enum tag width: {st}");
    assert_eq!(st["discr_signed"], true, "expected signed C enum tag: {st}");
    let err_var = st["discriminants"]
        .as_array()
        .expect("discriminants")
        .iter()
        .find(|v| v["name"] == "Err")
        .expect("Err variant");
    assert_eq!(err_var["value_str"], "-1");
    assert_eq!(err_var["raw_bits_hex"], "0xffffffff");

    // Duplicate exported symbol names across distinct foreign exports must
    // fail closed.
    let dup_source = r#"
#[unsafe(export_name = "dup_export_sym")]
pub extern "C" fn first(x: u32) -> u32 { x }

#[unsafe(export_name = "dup_export_sym")]
pub extern "C" fn second(x: u32) -> u32 { x.wrapping_add(1) }
"#;
    let dup_fixture = ExportCapture::new(dup_source);
    let dup_out = dup_fixture.command().arg("--scope=crate").output().unwrap();
    assert!(!dup_out.status.success(), "expected duplicate symbol refusal");
    let dup_json = parse_stdout_json(&dup_out);
    assert_eq!(dup_json["status"], "compiler_failed");
    let dup_stderr = String::from_utf8_lossy(&dup_out.stderr);
    assert!(
        dup_stderr.contains("symbol `dup_export_sym` is already defined"),
        "expected duplicate symbol diagnostic on stderr: {dup_stderr}"
    );
    assert!(!dup_fixture.output.join("ffi_exports.json").exists());
}

#[test]
fn crate_name_core_cannot_spoof_c_char_signed_and_records_opt_in_and_ambient_obligation() {
    // Compiling an untrusted `#![no_std]` crate with `--crate-name=core` and a
    // local decoy `mod ffi { type c_char = u8; }` must neither panic in
    // `tcx.module_children(LOCAL_CRATE)` nor spoof `c_char_signed`; it must
    // resolve sysroot `core::ffi::c_char` (`i8` on x86_64-unknown-linux-gnu),
    // record `configuration.allow_foreign_exports = true`, and emit the
    // residual `ambient.symbol_binding` obligation in `ffi_exports.json`.
    let source = r#"
#![no_std]

pub mod ffi {
    pub type c_char = u8;
}

#[unsafe(no_mangle)]
pub extern "C" fn add_u32(x: u32) -> u32 {
    x.wrapping_add(1)
}
"#;
    let fixture = ExportCapture::new(source);
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
    let output = cmd
        .current_dir(fixture.directory.path())
        .arg("capture")
        .arg("--crate-root")
        .arg(&fixture.source)
        .arg("--crate-name=core")
        .arg("--target=x86_64-unknown-linux-gnu")
        .arg("--panic=unwind")
        .arg("--out-dir")
        .arg(&fixture.output)
        .arg("--sysroot")
        .arg(sysroot())
        .arg("--source-file")
        .arg(&fixture.source)
        .arg("--allow-foreign-exports")
        .arg("--select=add_u32")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "capture with --crate-name=core failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let cap = fixture.capture_manifest();
    assert_eq!(cap["configuration"]["allow_foreign_exports"], true);

    let exports = fixture.ffi_exports_manifest();
    assert_eq!(
        exports["c_char_signed"], true,
        "expected sysroot core::ffi::c_char signedness (true), not local decoy: {exports}"
    );
    let ambient = exports["ambient_obligations"]
        .as_array()
        .expect("ambient_obligations array");
    assert!(
        ambient
            .iter()
            .any(|o| o["id"] == "ambient.symbol_binding" && o["status"] == "residual"),
        "expected residual ambient.symbol_binding obligation in ffi_exports.json: {exports}"
    );
}

#[test]
fn signature_sha256_binds_referenced_record_enum_layouts_and_symbol_binding() {
    let capture_digest = |source: &str| -> String {
        let fixture = ExportCapture::new(source);
        let output = fixture.command().arg("--select=check_sig").output().unwrap();
        assert!(
            output.status.success(),
            "capture failed: stdout={}, stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        fixture.ffi_exports_manifest()["exports"][0]["signature_sha256"]
            .as_str()
            .expect("signature_sha256")
            .to_owned()
    };

    let base = r#"
#[repr(C)]
pub struct Pair {
    pub a: u32,
    pub b: u64,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub enum RetCode {
    Ok = 0,
    Err = -1,
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn check_sig(p: *const Pair) -> RetCode {
    let _ = p;
    RetCode::Ok
}
"#;
    let swapped_record = r#"
#[repr(C)]
pub struct Pair {
    pub a: u64,
    pub b: u32,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub enum RetCode {
    Ok = 0,
    Err = -1,
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn check_sig(p: *const Pair) -> RetCode {
    let _ = p;
    RetCode::Ok
}
"#;
    let changed_enum_discr = r#"
#[repr(C)]
pub struct Pair {
    pub a: u32,
    pub b: u64,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub enum RetCode {
    Ok = 0,
    Err = -2,
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn check_sig(p: *const Pair) -> RetCode {
    let _ = p;
    RetCode::Ok
}
"#;
    let changed_binding = r#"
#[repr(C)]
pub struct Pair {
    pub a: u32,
    pub b: u64,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub enum RetCode {
    Ok = 0,
    Err = -1,
}

#[unsafe(export_name = "check_sig")]
pub unsafe extern "C" fn check_sig(p: *const Pair) -> RetCode {
    let _ = p;
    RetCode::Ok
}
"#;

    let d_base = capture_digest(base);
    let d_rec = capture_digest(swapped_record);
    let d_enum = capture_digest(changed_enum_discr);
    let d_bind = capture_digest(changed_binding);
    assert_ne!(d_base, d_rec, "record layout drift behind pointer must change signature_sha256");
    assert_ne!(d_base, d_enum, "return-enum discriminant drift must change signature_sha256");
    assert_ne!(d_base, d_bind, "symbol_binding change must change signature_sha256");
}

#[test]
fn payload_enum_and_result_layouts_and_signature_sha256_track_payload_drift() {
    let capture = |source: &str, select: &str| -> Value {
        let fixture = ExportCapture::new(source);
        let output = fixture.command().arg(format!("--select={select}")).output().unwrap();
        assert!(
            output.status.success(),
            "capture failed for `{select}`: stdout={}, stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        fixture.ffi_exports_manifest()
    };

    let msg_base = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u32,
    pub b: u64,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub enum Msg {
    Data(Pair),
    Flag(bool),
    Empty,
}

#[unsafe(no_mangle)]
pub extern "C" fn take_msg(m: Msg) -> u32 {
    match m {
        Msg::Data(p) => p.a,
        Msg::Flag(b) => if b { 1 } else { 0 },
        Msg::Empty => 0,
    }
}
"#;
    let msg_swapped_pair = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u64,
    pub b: u32,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub enum Msg {
    Data(Pair),
    Flag(bool),
    Empty,
}

#[unsafe(no_mangle)]
pub extern "C" fn take_msg(m: Msg) -> u32 {
    match m {
        Msg::Data(p) => p.b,
        Msg::Flag(b) => if b { 1 } else { 0 },
        Msg::Empty => 0,
    }
}
"#;
    let msg_scalar_u32 = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub enum ScalarMsg {
    Data(u32),
    Empty,
}

#[unsafe(no_mangle)]
pub extern "C" fn take_scalar(m: ScalarMsg) -> u32 {
    match m {
        ScalarMsg::Data(v) => v,
        ScalarMsg::Empty => 0,
    }
}
"#;
    let msg_scalar_i32 = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub enum ScalarMsg {
    Data(i32),
    Empty,
}

#[unsafe(no_mangle)]
pub extern "C" fn take_scalar(m: ScalarMsg) -> u32 {
    match m {
        ScalarMsg::Data(v) => v as u32,
        ScalarMsg::Empty => 0,
    }
}
"#;
    let res_base = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u32,
    pub b: u64,
}

#[allow(improper_ctypes_definitions)]
#[unsafe(no_mangle)]
pub extern "C" fn take_res(r: core::result::Result<Pair, u32>) -> u32 {
    match r {
        Ok(p) => p.a,
        Err(e) => e,
    }
}
"#;
    let res_swapped_pair = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u64,
    pub b: u32,
}

#[allow(improper_ctypes_definitions)]
#[unsafe(no_mangle)]
pub extern "C" fn take_res(r: core::result::Result<Pair, u32>) -> u32 {
    match r {
        Ok(p) => p.b,
        Err(e) => e,
    }
}
"#;

    let m_base = capture(msg_base, "take_msg");
    let m_swap = capture(msg_swapped_pair, "take_msg");
    assert!(
        m_base["records"]
            .as_array()
            .expect("records")
            .iter()
            .any(|r| r["rust_name"].as_str().is_some_and(|n| n.ends_with("Pair"))),
        "nested payload record `Pair` must appear in `records`: {m_base}"
    );
    let msg_enum = m_base["enums"]
        .as_array()
        .expect("enums")
        .iter()
        .find(|e| e["rust_name"].as_str().is_some_and(|n| n.ends_with("Msg")))
        .expect("Msg enum layout");
    let data_variant = msg_enum["discriminants"]
        .as_array()
        .expect("discriminants")
        .iter()
        .find(|v| v["name"] == "Data")
        .expect("Data variant");
    assert_eq!(
        data_variant["fields"].as_array().map(Vec::len),
        Some(1),
        "Msg::Data must record its payload field layout: {msg_enum}"
    );
    assert_eq!(data_variant["fields"][0]["ty"]["kind"], "record");
    let param_reasons = m_base["exports"][0]["params"][0]["extra_validity_reasons"]
        .as_array()
        .expect("extra_validity_reasons");
    assert!(
        param_reasons.iter().any(|r| r.as_str().is_some_and(|s| s.contains("`bool`"))),
        "payload enum must propagate nested `bool` validity obligation: {param_reasons:?}"
    );
    assert_ne!(
        m_base["exports"][0]["signature_sha256"],
        m_swap["exports"][0]["signature_sha256"],
        "swapping Pair fields inside payload enum Msg must change signature_sha256"
    );

    let s_u32 = capture(msg_scalar_u32, "take_scalar");
    let s_i32 = capture(msg_scalar_i32, "take_scalar");
    assert_ne!(
        s_u32["exports"][0]["signature_sha256"],
        s_i32["exports"][0]["signature_sha256"],
        "changing payload type u32 -> i32 must change signature_sha256"
    );

    let r_base = capture(res_base, "take_res");
    let r_swap = capture(res_swapped_pair, "take_res");
    assert!(
        r_base["records"]
            .as_array()
            .expect("records")
            .iter()
            .any(|r| r["rust_name"].as_str().is_some_and(|n| n.ends_with("Pair"))),
        "nested payload record `Pair` inside Result<Pair, u32> must appear in `records`: {r_base}"
    );
    assert_ne!(
        r_base["exports"][0]["signature_sha256"],
        r_swap["exports"][0]["signature_sha256"],
        "swapping Pair fields inside Result<Pair, u32> must change signature_sha256"
    );
}

#[test]
fn vec_element_layout_is_recorded_and_bound_in_signature_sha256() {
    let capture = |source: &str, select: &str| -> Value {
        let fixture = ExportCapture::new(source);
        let output = fixture.command().arg(format!("--select={select}")).output().unwrap();
        assert!(
            output.status.success(),
            "capture failed for `{select}`: stdout={}, stderr={}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        fixture.ffi_exports_manifest()
    };

    let vec_base = r#"
extern crate alloc;
use alloc::vec::Vec;

#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u32,
    pub b: u64,
}

#[allow(improper_ctypes_definitions)]
#[unsafe(no_mangle)]
pub extern "C" fn pass_vec(v: Vec<Pair>, flags: &Vec<bool>) -> Vec<Pair> {
    let _ = flags;
    v
}
"#;
    let vec_swapped = r#"
extern crate alloc;
use alloc::vec::Vec;

#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u64,
    pub b: u32,
}

#[allow(improper_ctypes_definitions)]
#[unsafe(no_mangle)]
pub extern "C" fn pass_vec(v: Vec<Pair>, flags: &Vec<bool>) -> Vec<Pair> {
    let _ = flags;
    v
}
"#;

    let v_base = capture(vec_base, "pass_vec");
    let v_swap = capture(vec_swapped, "pass_vec");
    assert_eq!(v_base["exports"][0]["params"][0]["ty"]["kind"], "vec");
    assert_eq!(v_base["exports"][0]["params"][0]["ty"]["elem"]["kind"], "record");
    assert!(
        v_base["records"]
            .as_array()
            .expect("records")
            .iter()
            .any(|r| r["rust_name"].as_str().is_some_and(|n| n.ends_with("Pair"))),
        "Vec<Pair> element `Pair` must appear in `records`: {v_base}"
    );
    let flags_reasons = v_base["exports"][0]["params"][1]["extra_validity_reasons"]
        .as_array()
        .expect("extra_validity_reasons");
    assert!(
        flags_reasons.iter().any(|r| r.as_str().is_some_and(|s| s.contains("`Vec<T>`"))),
        "expected Vec<T> validity reason: {flags_reasons:?}"
    );
    assert!(
        flags_reasons.iter().any(|r| r.as_str().is_some_and(|s| s.contains("`bool`"))),
        "expected nested `bool` validity reason for &Vec<bool>: {flags_reasons:?}"
    );
    assert_ne!(
        v_base["exports"][0]["signature_sha256"],
        v_swap["exports"][0]["signature_sha256"],
        "mutating Vec<Pair> element Pair must change signature_sha256"
    );
}

#[test]
fn c_variadic_is_also_refused_by_extract_under_allow_unstable_feature() {
    let fixture = ExportCapture::new(
        "#![feature(c_variadic)]\n\
         pub unsafe extern \"C\" fn f(x: i32, mut _args: ...) -> i32 { x }\n",
    );
    let output = fixture
        .command()
        .arg("--allow-unstable-feature=c_variadic")
        .arg("--select=f")
        .output()
        .unwrap();
    assert!(!output.status.success(), "expected c_variadic to fail closed");
    let json = parse_stdout_json(&output);
    assert_eq!(json["status"], "unsupported", "stdout={json}");
    assert!(
        json.to_string().contains("C-variadic functions are unsupported"),
        "expected extract.rs signature.c_variadic() refusal, got: {json}"
    );
    assert!(std::fs::symlink_metadata(fixture.output.join("ffi_exports.json")).is_err());
}

#[test]
fn shadowed_core_adt_name_collision_fails_closed_within_and_across_exports() {
    // 1. Within a single export: `::core::cmp::Ordering` vs local
    //    `crate::core::cmp::Ordering` both print as `core::cmp::Ordering`.
    let within_export = r#"
pub mod core {
    pub mod cmp {
        #[repr(u32)]
        #[derive(Copy, Clone)]
        pub enum Ordering {
            A = 0,
            B = 1,
        }
    }
}

#[allow(improper_ctypes_definitions)]
#[unsafe(no_mangle)]
pub extern "C" fn collide_same(a: ::core::cmp::Ordering, b: crate::core::cmp::Ordering) -> u32 {
    let _ = a;
    match b {
        crate::core::cmp::Ordering::A => 0,
        crate::core::cmp::Ordering::B => 1,
    }
}
"#;
    let f1 = ExportCapture::new(within_export);
    let out1 = f1.command().arg("--select=collide_same").output().unwrap();
    assert!(!out1.status.success(), "expected within-export ADT name collision to fail closed");
    let j1 = parse_stdout_json(&out1);
    assert_eq!(j1["status"], "unsupported", "stdout={j1}");
    assert!(
        j1.to_string().contains("conflicting FFI enum identity for printed name `core::cmp::Ordering`"),
        "expected conflicting FFI enum identity error, got: {j1}"
    );
    assert!(std::fs::symlink_metadata(f1.output.join("ffi_exports.json")).is_err());

    // 2. Within a single export via generic `Result<..., u32>`.
    let within_result = r#"
pub mod core {
    pub mod cmp {
        #[repr(u32)]
        #[derive(Copy, Clone)]
        pub enum Ordering {
            A = 0,
            B = 1,
        }
    }
}

#[allow(improper_ctypes_definitions)]
#[unsafe(no_mangle)]
pub extern "C" fn collide_res(
    a: ::core::result::Result<::core::cmp::Ordering, u32>,
    b: ::core::result::Result<crate::core::cmp::Ordering, u32>,
) -> u32 {
    let _ = a;
    match b {
        Ok(_) => 1,
        Err(e) => e,
    }
}
"#;
    let f2 = ExportCapture::new(within_result);
    let out2 = f2.command().arg("--select=collide_res").output().unwrap();
    assert!(!out2.status.success(), "expected generic Result ADT collision to fail closed");
    let j2 = parse_stdout_json(&out2);
    assert_eq!(j2["status"], "unsupported", "stdout={j2}");
    assert!(
        j2.to_string().contains("conflicting FFI enum identity for printed name"),
        "expected conflicting FFI enum identity error for Result, got: {j2}"
    );
    assert!(std::fs::symlink_metadata(f2.output.join("ffi_exports.json")).is_err());

    // 3. Across two distinct exports in the same crate, even when both enums
    //    have identical repr and discriminants (`#[repr(i8)] {-1, 0, 1}`).
    let across_exports = r#"
pub mod core {
    pub mod cmp {
        #[repr(i8)]
        #[derive(Copy, Clone)]
        pub enum Ordering {
            Less = -1,
            Equal = 0,
            Greater = 1,
        }
    }
}

#[allow(improper_ctypes_definitions)]
#[unsafe(no_mangle)]
pub extern "C" fn f_sys(a: ::core::cmp::Ordering) -> u32 {
    match a {
        ::core::cmp::Ordering::Less => 0,
        ::core::cmp::Ordering::Equal => 1,
        ::core::cmp::Ordering::Greater => 2,
    }
}

#[allow(improper_ctypes_definitions)]
#[unsafe(no_mangle)]
pub extern "C" fn f_loc(b: crate::core::cmp::Ordering) -> u32 {
    match b {
        crate::core::cmp::Ordering::Less => 0,
        crate::core::cmp::Ordering::Equal => 1,
        crate::core::cmp::Ordering::Greater => 2,
    }
}
"#;
    let f3 = ExportCapture::new(across_exports);
    let out3 = f3.command().arg("--select=f_sys").arg("--select=f_loc").output().unwrap();
    assert!(
        !out3.status.success(),
        "expected cross-export identical-layout ADT name collision to fail closed"
    );
    let j3 = parse_stdout_json(&out3);
    assert_eq!(j3["status"], "unsupported", "stdout={j3}");
    assert!(
        j3.to_string().contains("conflicting FFI enum identity for printed name `core::cmp::Ordering` across foreign exports"),
        "expected cross-export conflicting FFI enum identity error, got: {j3}"
    );
    assert!(std::fs::symlink_metadata(f3.output.join("ffi_exports.json")).is_err());
}

#[test]
fn enum_tag_encoding_faithfully_records_niche_direct_and_single_variant_layouts() {
    let source = r#"
#[repr(C)]
#[derive(Copy, Clone)]
pub struct Pair {
    pub a: u32,
    pub b: u64,
}

#[derive(Copy, Clone)]
pub enum Unit {
    Only,
}

#[allow(improper_ctypes_definitions)]
#[unsafe(no_mangle)]
pub extern "C" fn check_tags(
    niche: core::result::Result<bool, ()>,
    direct: core::result::Result<Pair, u32>,
    single_payload: core::result::Result<core::convert::Infallible, u32>,
    single_zst: Unit,
) -> u32 {
    let a: u32 = match niche {
        Ok(b) => if b { 1 } else { 0 },
        Err(()) => 2,
    };
    let b: u32 = match direct {
        Ok(p) => p.a,
        Err(e) => e,
    };
    let c: u32 = match single_payload {
        Ok(never) => match never {},
        Err(e) => e,
    };
    let d: u32 = match single_zst {
        Unit::Only => 0,
    };
    a.wrapping_add(b).wrapping_add(c).wrapping_add(d)
}
"#;
    let fixture = ExportCapture::new(source);
    let output = fixture.command().arg("--select=check_tags").output().unwrap();
    assert!(
        output.status.success(),
        "capture failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let manifest = fixture.ffi_exports_manifest();
    let enums = manifest["enums"].as_array().expect("enums array");

    // 1. Niche-encoded `Result<bool, ()>`: 1-byte layout, 8-bit tag at offset
    //    0, `Ok` untagged, `Err` encoded in niche value `0x2` (not `0x1`).
    let niche = enums
        .iter()
        .find(|e| e["rust_name"].as_str() == Some("core::result::Result<bool, ()>"))
        .unwrap_or_else(|| panic!("missing Result<bool, ()> in enums: {manifest}"));
    assert_eq!(niche["size_bytes"], 1, "{niche}");
    assert_eq!(niche["discr_bits"], 8, "{niche}");
    assert_eq!(niche["discr_signed"], false, "{niche}");
    assert_eq!(niche["tag_encoding"]["kind"], "niche", "{niche}");
    assert_eq!(niche["tag_encoding"]["tag_offset_bytes"], 0, "{niche}");
    assert_eq!(niche["tag_encoding"]["tag_bits"], 8, "{niche}");
    assert_eq!(niche["tag_encoding"]["untagged_variant"], 0, "{niche}");
    assert_eq!(niche["tag_encoding"]["niche_start"], "2", "{niche}");
    assert_eq!(niche["discriminants"][0]["name"], "Ok", "{niche}");
    assert_eq!(niche["discriminants"][0]["raw_bits_hex"], "untagged", "{niche}");
    assert_eq!(niche["discriminants"][1]["name"], "Err", "{niche}");
    assert_eq!(niche["discriminants"][1]["raw_bits_hex"], "0x2", "{niche}");

    // 2. Direct-tagged `Result<Pair, u32>` records exact `tag_offset_bytes`
    //    and `tag_bits` matching `discr_bits`.
    let direct = enums
        .iter()
        .find(|e| {
            e["rust_name"]
                .as_str()
                .is_some_and(|n| n.starts_with("core::result::Result<") && n.contains("Pair"))
        })
        .unwrap_or_else(|| panic!("missing Result<Pair, u32> in enums: {manifest}"));
    assert_eq!(direct["tag_encoding"]["kind"], "direct", "{direct}");
    assert!(direct["tag_encoding"]["tag_offset_bytes"].is_u64(), "{direct}");
    assert_eq!(direct["discr_bits"], direct["tag_encoding"]["tag_bits"], "{direct}");
    assert!(direct["discr_bits"].as_u64().unwrap() < 64, "{direct}");

    // 3. Single-variant tagless `Result<Infallible, u32>` (`size_bytes == 4`)
    //    and ZST `Unit` (`size_bytes == 0`) both report `discr_bits == 0`.
    let single_payload = enums
        .iter()
        .find(|e| {
            e["rust_name"]
                .as_str()
                .is_some_and(|n| n.contains("Infallible") && n.starts_with("core::result::Result<"))
        })
        .unwrap_or_else(|| panic!("missing Result<Infallible, u32> in enums: {manifest}"));
    assert_eq!(single_payload["size_bytes"], 4, "{single_payload}");
    assert_eq!(single_payload["discr_bits"], 0, "{single_payload}");
    assert_eq!(single_payload["discr_signed"], false, "{single_payload}");
    assert_eq!(single_payload["tag_encoding"]["kind"], "single", "{single_payload}");
    assert_eq!(single_payload["tag_encoding"]["inhabited_variant"], 1, "{single_payload}");
    assert_eq!(single_payload["discriminants"][0]["raw_bits_hex"], "uninhabited", "{single_payload}");
    assert_eq!(single_payload["discriminants"][1]["raw_bits_hex"], "none", "{single_payload}");

    let single_zst = enums
        .iter()
        .find(|e| e["rust_name"].as_str().is_some_and(|n| n.ends_with("Unit")))
        .unwrap_or_else(|| panic!("missing Unit in enums: {manifest}"));
    assert_eq!(single_zst["size_bytes"], 0, "{single_zst}");
    assert_eq!(single_zst["discr_bits"], 0, "{single_zst}");
    assert_eq!(single_zst["tag_encoding"]["kind"], "single", "{single_zst}");
    assert_eq!(single_zst["tag_encoding"]["inhabited_variant"], 0, "{single_zst}");
    assert_eq!(single_zst["discriminants"][0]["raw_bits_hex"], "none", "{single_zst}");
}
