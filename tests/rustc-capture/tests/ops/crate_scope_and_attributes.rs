// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Whole-crate vs. selected-unit scope, crate attributes, macros, binary
//! boundaries, and scale checks.

use std::fmt::Write as _;

use crate::common::*;

#[test]
fn selected_capture_keeps_unselected_unsupported_items_in_the_census() {
    let fixture = Capture::new(
        b"pub fn selected(value: u64) -> u64 { value }\n\
          pub fn unsupported(value: f64) -> f64 { value * 2.0 }\n",
    );
    let output = fixture.selected_command().output().expect("capture selected supported function");
    assert!(output.status.success(), "{output:?}");
    assert_eq!(status(&output)["status"], "captured", "{output:?}");
    let manifest = fixture.manifest();
    assert_eq!(manifest["schema_version"], 5);
    assert!(manifest.get("scope").is_none(), "{manifest}");
    assert_eq!(manifest["program"]["scope"]["kind"], "selected_unit");
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 1);
    let census = manifest["census"].as_array().expect("complete census");
    for (path, selected) in [("selected", true), ("unsupported", false)] {
        let item = census
            .iter()
            .find(|item| item["path"] == path)
            .expect("both function bodies are inventoried");
        assert_eq!(item["has_body"], true);
        assert_eq!(item["required"], true);
        assert_eq!(item["selected"], selected);
    }
    assert!(fixture.output.join("Captured.lean").is_file());
}

#[test]
fn whole_crate_capture_refuses_an_unsupported_function() {
    let fixture = Capture::new(
        b"pub fn selected(value: u64) -> u64 { value }\n\
          pub fn unsupported(value: f64) -> f64 { value * 2.0 }\n",
    );
    let output = fixture
        .command()
        .arg("--scope=crate")
        .output()
        .expect("capture crate with an unsupported function");
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{output:?}");
    assert!(
        failure["unsupported"]
            .as_array()
            .expect("unsupported obligations")
            .iter()
            .any(|item| item["path"] == "unsupported"),
        "{failure}"
    );
    fixture.assert_no_capture_artifacts();
}

#[test]
fn monomorphization_errors_outside_the_selected_body_prohibit_capture() {
    // The selected body's syntax is unchanged between the two cases. The
    // separate exported function makes ordinary code generation evaluate the
    // generic constant, so only the compiler-completion guard distinguishes it.
    for (argument, success) in [(0, false), (1, true)] {
        let source = format!(
            "pub fn selected(value: u64) -> u64 {{ value }}\n\
             fn generic<const N: usize>() {{ const {{ assert!(N > 0); }} }}\n\
             pub fn other() {{ generic::<{argument}>(); }}\n"
        );
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.selected_command().output().unwrap();
        assert_eq!(output.status.success(), success, "{output:?}");
        if success {
            assert_eq!(status(&output)["status"], "captured", "{output:?}");
            assert_eq!(std::fs::read_dir(&fixture.output).unwrap().count(), 2);
        } else {
            assert_eq!(status(&output)["status"], "compiler_failed", "{output:?}");
            assert!(stderr(&output).contains("E0080"), "{output:?}");
            fixture.assert_no_capture_artifacts();
            assert!(!fixture.output.exists());
        }
    }
}

#[test]
fn captured_safety_bits_follow_safe_and_unsafe_declarations() {
    let fixture = Capture::new(
        b"pub fn safe_entry() -> u64 { 0 }\n\
          pub unsafe fn unsafe_entry() -> u64 { 0 }\n",
    );
    let output =
        fixture.command().args(["--select=safe_entry", "--select=unsafe_entry"]).output().unwrap();
    assert!(output.status.success(), "{output:?}");
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 2);
    for (identity, expected) in
        [("rust-path-v1::safe_entry", false), ("rust-path-v1::unsafe_entry", true)]
    {
        let body = bodies.iter().find(|body| body["identity"] == identity).unwrap();
        assert_eq!(body["is_unsafe"], expected, "{body}");
    }
}

#[test]
fn unmodeled_codegen_attributes_are_refused_in_selected_and_crate_scope() {
    // Linked calls need not execute a weak or available_externally body, and
    // symbol or section attributes carry link-time obligations that the
    // captured safety bit does not record. `#[linkage]` additionally requires
    // `#![feature(linkage)]`, which the closed positive feature allowlist now
    // refuses first (while `extract::codegen_attrs` retains the `Linkage`
    // guard as defense in depth).
    const BODY: &str = "pub fn selected(value: u64) -> u64 { value }\n";
    let refused_cases: &[(&str, &str, &str)] = &[
        (
            "linkage_weak",
            "#![feature(linkage)]\n#[linkage = \"weak\"]\n",
            "#![feature(linkage)] is unsupported during capture",
        ),
        (
            "linkage_available_externally",
            "#![feature(linkage)]\n#[linkage = \"available_externally\"]\n",
            "#![feature(linkage)] is unsupported during capture",
        ),
        (
            "no_mangle",
            "#[unsafe(no_mangle)]\n",
            "codegen attribute flags NO_MANGLE are unsupported",
        ),
        (
            "export_name",
            "#[unsafe(export_name = \"custom_symbol\")]\n",
            "exported symbol name `custom_symbol` is unsupported",
        ),
        (
            "link_section",
            "#[unsafe(link_section = \".text.custom\")]\n",
            "link section `.text.custom` is unsupported",
        ),
    ];
    for (name, attributes, expected) in refused_cases {
        for scope in ["--select=selected", "--scope=crate"] {
            let fixture = Capture::new(format!("{attributes}{BODY}").as_bytes());
            let output = fixture.command().arg(scope).output().unwrap();
            assert_eq!(output.status.code(), Some(1), "{name} {scope}: {output:?}");
            let failure = status(&output);
            assert_eq!(failure["status"], "unsupported", "{name} {scope}: {failure}");
            assert!(
                failure.to_string().contains(expected),
                "{name} {scope}: expected {expected:?}, got {failure}"
            );
            fixture.assert_no_capture_artifacts();
        }
    }

    // The same body is captured with no attribute and with hints that leave
    // its meaning unchanged, so each refusal above is specific to its
    // attribute rather than to the body or the scope.
    for attributes in ["", "#[inline(always)]\n#[cold]\n#[track_caller]\n"] {
        for scope in ["--select=selected", "--scope=crate"] {
            let fixture = Capture::new(format!("{attributes}{BODY}").as_bytes());
            let output = fixture.command().arg(scope).output().unwrap();
            assert!(output.status.success(), "{attributes:?} {scope}: {output:?}");
            let manifest = fixture.manifest();
            assert_eq!(
                manifest["selected"][0]["path"], "selected",
                "{attributes:?} {scope}: {manifest}"
            );
        }
    }
}

/// A single body whose blocks carry several thousand numeric literals exceeds
/// Lean's default `maxRecDepth` when emitted as one definition, so capture
/// splits its blocks into 16-block chunk definitions.
#[test]
fn many_block_body_compiles_in_lean_under_default_max_rec_depth() {
    let mut source =
        String::from("pub fn many_blocks(x: u32) -> u32 {\n    let mut acc: u32 = x;\n");
    for idx in 0..96u32 {
        let _ = writeln!(
            source,
            "    if acc == {idx}u32 {{ acc = ((acc ^ {}u32) & {}u32) | {}u32; }}",
            idx * 7919 + 1,
            idx * 104_729 + 3,
            idx * 15_485_863 + 5
        );
    }
    source.push_str("    acc\n}\n");
    let fixture = Capture::new(source.as_bytes());
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        output.status.success(),
        "expected many-block capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    let blocks = manifest["program"]["bodies"][0]["blocks"].as_array().unwrap().len();
    assert!(blocks >= 160, "expected at least 160 blocks, got {blocks}");

    let captured_lean = fixture.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    let last_chunk = (blocks - 1) / 16;
    assert!(lean_text.contains(&format!(
        "def body_0_blocks_c{last_chunk} : _root_.List Trusted.MirAst.BasicBlock :="
    )));
    assert!(!lean_text.contains(&format!("def body_0_blocks_c{}", last_chunk + 1)));

    compile_captured_lean_if_trusted_sources_present(&captured_lean);
}

#[test]
fn thousand_one_hundred_function_crate_compiles_in_lean_under_default_max_rec_depth() {
    let mut source = String::with_capacity(64 * 1024);
    for idx in 0..1_100usize {
        let _ = writeln!(source, "pub fn f_{idx}(x: u64) -> u64 {{ (x ^ {idx}u64) + 1u64 }}");
    }
    let fixture = Capture::new(source.as_bytes());
    let output =
        fixture.command().arg("--scope=crate").arg("--shard-min-bodies=2000").output().unwrap();
    assert!(
        output.status.success(),
        "expected 1,100-function crate capture to succeed:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
    let manifest = fixture.manifest();
    assert_eq!(manifest["schema_version"], 5);
    assert_eq!(manifest["program"]["bodies"].as_array().unwrap().len(), 1_100);

    let captured_lean = fixture.output.join("Captured.lean");
    let lean_text = std::fs::read_to_string(&captured_lean).unwrap();
    assert!(lean_text.contains("def body_0 : Trusted.MirAst.Body :="));
    assert!(lean_text.contains("def body_1099 : Trusted.MirAst.Body :="));
    assert!(lean_text.contains("def bodies_chunk_0 : _root_.List Trusted.MirAst.Body :="));
    assert!(lean_text.contains("def bodies_chunk_68 : _root_.List Trusted.MirAst.Body :="));
    assert!(!lean_text.contains("def bodies_chunk_69"));
    assert!(lean_text.contains("(_root_.List.append "));

    compile_captured_lean_if_trusted_sources_present(&captured_lean);
}

#[test]
fn whole_crate_refuses_exported_macros_but_allows_crate_private_macro_rules() {
    let exported = b"#[macro_export]\n\
        macro_rules! read_at {\n\
            ($a:expr) => { unsafe { ::core::ptr::read($a as *const u8) } };\n\
        }\n\
        pub fn zero() -> u64 { 0 }\n";
    let fixture = Capture::new(exported);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("Macro("),
        "expected exported macro refusal, got {failure}"
    );
    fixture.assert_no_capture_artifacts();

    // Crate-private helper `macro_rules!` only affects crate-local bodies that
    // are already captured in MIR, so whole-crate capture still admits it.
    let private_helper = b"macro_rules! zero_lit {\n\
            () => { 0u64 };\n\
        }\n\
        pub fn zero() -> u64 { zero_lit!() }\n";
    let ok_fixture = Capture::new(private_helper);
    let ok_output = ok_fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        ok_output.status.success(),
        "crate-private macro_rules! should pass whole-crate capture:\n{}\n{}",
        stdout(&ok_output),
        stderr(&ok_output)
    );
    let manifest = ok_fixture.manifest();
    let macro_entry = manifest["census"]
        .as_array()
        .unwrap()
        .iter()
        .find(|item| item["path"] == "zero_lit")
        .expect("private macro should appear in census");
    assert_eq!(macro_entry["required"], false, "{macro_entry}");
    assert_eq!(macro_entry["selected"], false, "{macro_entry}");
}

#[test]
fn whole_crate_refuses_exported_macro_rules_without_unsafe_tokens() {
    // The first eight definitions spell neither `unsafe` nor `global_asm`,
    // yet each lets a downstream `#![forbid(unsafe_code)]` crate emit global
    // assembly, an unsafe block, or an unsafe function that the `unsafe_code`
    // lint does not report, because the construct takes a span from the
    // external definition. The last one can carry no unsafe code at all:
    // exported macros stay refused regardless of their tokens.
    let cases: [(&str, &[u8]); 9] = [
        // `up::m!(core::arch::global_asm);`
        (
            "path metavariable",
            b"#[macro_export] macro_rules! m { ($p:path) => { $p!(\"nop\"); }; }\n",
        ),
        // `up::m!(global_asm);` through a glob re-export.
        (
            "glob re-export",
            b"pub use core::arch::*;\n\
              #[macro_export]\n\
              macro_rules! m { ($x:ident) => { $crate::$x!(\"nop\"); }; }\n",
        ),
        // `up::m!(global_asm);`
        (
            "ident metavariable",
            b"#[macro_export] macro_rules! m { ($m:ident) => { core::arch::$m!(\"nop\"); }; }\n",
        ),
        // `use core::arch::global_asm as inner; up::m!();`
        ("call-site name", b"#[macro_export] macro_rules! m { () => { inner!(\"nop\"); }; }\n"),
        // `use core::arch::global_asm as g; up::m!();`
        (
            "call-site crate path",
            b"#[macro_export] macro_rules! m { () => { crate::g!(\"nop\"); }; }\n",
        ),
        // `up::m!(core::arch::global_asm, !);`
        (
            "caller-supplied bang",
            b"#[macro_export] macro_rules! m { ($p:path, $b:tt) => { $p $b (\"nop\"); }; }\n",
        ),
        // `up::m!(unsafe *p)`: the block ends in definition tokens.
        (
            "caller-supplied unsafe",
            b"#[macro_export] macro_rules! m { ($u:tt $($b:tt)*) => { $u { $($b)* } }; }\n",
        ),
        // `up::m!(pub unsafe fn g());`
        (
            "caller-supplied unsafe fn",
            b"#[macro_export] macro_rules! m { ($($t:tt)*) => { $($t)* {} }; }\n",
        ),
        // A recursive tt-muncher with no reachable unsafe construct.
        (
            "tt-muncher",
            b"#[macro_export]\n\
              macro_rules! count_tts {\n\
                  () => { 0usize };\n\
                  ($head:tt $($tail:tt)*) => { 1usize + $crate::count_tts!($($tail)*) };\n\
              }\n",
        ),
    ];
    for (name, source) in cases {
        let mut full = source.to_vec();
        full.extend_from_slice(b"pub fn zero() -> u64 { 0 }\n");
        let fixture = Capture::new(&full);
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{name}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{name}: {failure}");
        assert!(
            failure.to_string().contains("Macro("),
            "{name}: expected exported macro refusal, got {failure}"
        );
        fixture.assert_no_capture_artifacts();
    }

    // `macro` 2.0 (`#![feature(decl_macro)]`) is now blocked even earlier by
    // the closed positive feature allowlist (while `DefKind::Macro` remains
    // required as defense in depth).
    let decl_macro_fixture = Capture::new(
        b"#![feature(decl_macro)]\npub macro zero_v2() { 0u64 }\npub fn zero() -> u64 { 0 }\n",
    );
    let decl_out = decl_macro_fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(decl_out.status.code(), Some(1), "{decl_out:?}");
    let decl_failure = status(&decl_out);
    assert_eq!(decl_failure["status"], "unsupported", "{decl_failure}");
    assert!(
        decl_failure.to_string().contains("#![feature(decl_macro)] is unsupported"),
        "expected decl_macro refusal, got {decl_failure}"
    );
    decl_macro_fixture.assert_no_capture_artifacts();
}

#[test]
fn crate_type_attribute_is_admitted_only_when_it_restates_lib() {
    for attr in ["#![crate_type = \"rlib\"]\n", "#![crate_type = \"lib\"]\n"] {
        let source = format!("{attr}pub fn selected(x: u64) -> u64 {{ x }}\n");
        for scope in ["--scope=crate", "--select=selected"] {
            let fixture = Capture::new(source.as_bytes());
            let output = fixture.command().arg(scope).output().unwrap();
            assert!(
                output.status.success(),
                "{attr:?} {scope} should be admitted:\n{}\n{}",
                stdout(&output),
                stderr(&output)
            );
        }
    }

    let refused_lib_sources = [
        "#![crate_type = \"dylib\"]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type = \"cdylib\"]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type = \"staticlib\"]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type = \"proc-macro\"]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type = \"bin\"]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type = \"rlib\"]\n#![crate_type = \"proc-macro\"]\n\
         pub fn selected(x: u64) -> u64 { x }\n",
        "#![cfg_attr(all(), crate_type = \"rlib\")]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![cfg_attr(any(), crate_type = \"rlib\")]\npub fn selected(x: u64) -> u64 { x }\n",
        "#![crate_type]\npub fn selected(x: u64) -> u64 { x }\n",
    ];
    for source in refused_lib_sources {
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{source:?}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{source:?}: {failure}");
        assert!(failure.to_string().contains("crate_type"), "{source:?}: {failure}");
        fixture.assert_no_capture_artifacts();
    }

    // A `lib`/`rlib` attribute does not match a binary capture.
    let bin = Capture::new(b"#![crate_type = \"rlib\"]\nfn main() {}\n");
    let output = bin.command().args(["--crate-type=bin", "--scope=crate"]).output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(failure.to_string().contains("crate_type"), "{failure}");
    bin.assert_no_capture_artifacts();
}

#[test]
fn crate_root_cfg_attr_with_non_literal_arguments_is_refused() {
    // `Attribute::meta` cannot parse a non-literal value such as
    // `concat!(..)`, so the pre-expansion check must refuse the whole
    // attribute rather than skip the `feature` or `crate_type` inside it.
    // The same holds for brackets in place of parentheses.
    for attr in [
        "#![cfg_attr(all(), doc = concat!(\"a\"), feature(rustc_private))]\n",
        "#![cfg_attr(any(), doc = concat!(\"a\"), crate_type = \"rlib\")]\n",
        "#![cfg_attr(any(), crate_type = concat!(\"r\", \"lib\"))]\n",
        "#![cfg_attr(any(), doc = concat!(\"a\"), crate_type = \"proc-macro\")]\n",
        "#![cfg_attr[all(), feature(rustc_private)]]\n",
    ] {
        let source = format!("{attr}pub fn selected(x: u64) -> u64 {{ x }}\n");
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{attr:?}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{attr:?}: {failure}");
        assert!(failure.to_string().contains("unparsed"), "{attr:?}: {failure}");
        fixture.assert_no_capture_artifacts();
    }

    // `Attribute::meta` reads `unsafe(..)` inside a `cfg_attr` as a meta item
    // named `unsafe`; what it wraps must be checked too.
    for (attr, expected) in [
        ("#![cfg_attr(all(), unsafe(feature(rustc_private)))]\n", "rustc_private"),
        ("#![cfg_attr(all(), unsafe(r#feature(r#rustc_private)))]\n", "rustc_private"),
        ("#![cfg_attr(all(), unsafe(cfg_attr(all(), feature(rustc_private))))]\n", "rustc_private"),
        ("#![cfg_attr(any(), unsafe(crate_type = \"proc-macro\"))]\n", "crate_type"),
        ("#![cfg_attr(any(), unsafe(crate_type = \"rlib\"))]\n", "crate_type"),
    ] {
        let source = format!("{attr}pub fn selected(x: u64) -> u64 {{ x }}\n");
        let fixture = Capture::new(source.as_bytes());
        let output = fixture.command().arg("--scope=crate").output().unwrap();
        assert_eq!(output.status.code(), Some(1), "{attr:?}: {output:?}");
        let failure = status(&output);
        assert_eq!(failure["status"], "unsupported", "{attr:?}: {failure}");
        assert!(failure.to_string().contains(expected), "{attr:?}: {failure}");
        fixture.assert_no_capture_artifacts();
    }

    // A non-literal crate-level `doc` stays admitted.
    let fixture = Capture::new(b"#![doc = concat!(\"a\")]\npub fn selected(x: u64) -> u64 { x }\n");
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(
        output.status.success(),
        "non-literal crate doc should pass:\n{}\n{}",
        stdout(&output),
        stderr(&output)
    );
}

#[test]
fn whole_crate_refuses_itemless_link_foreign_block_and_native_libraries() {
    let linked_foreign = b"#[link(name = \"nonexistent_native_lib\")]\n\
        unsafe extern \"C\" {}\n\
        pub fn zero() -> u64 { 0 }\n";
    let fixture = Capture::new(linked_foreign);
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let failure = status(&output);
    assert_eq!(failure["status"], "unsupported", "{failure}");
    assert!(
        failure.to_string().contains("ForeignMod"),
        "expected ForeignMod refusal, got {failure}"
    );
    fixture.assert_no_capture_artifacts();

    // Even in selected-unit mode, crate-local native library directives are
    // refused by the belt-and-suspenders `native_libraries` check.
    let sel_fixture = Capture::new(linked_foreign);
    let sel_output = sel_fixture.command().arg("--select=zero").output().unwrap();
    assert_eq!(sel_output.status.code(), Some(1), "{sel_output:?}");
    let sel_failure = status(&sel_output);
    assert_eq!(sel_failure["status"], "unsupported", "{sel_failure}");
    assert!(
        sel_failure.to_string().contains("crate-local native libraries are unsupported"),
        "expected native_libraries refusal, got {sel_failure}"
    );
    sel_fixture.assert_no_capture_artifacts();
}

#[test]
fn binary_capture_boundaries_admit_std_bin_and_refuse_lib_panic_impl_returning_calls_and_static() {
    // 1. Standard library-backed binary (`fn main() {}`) passes whole-crate
    // capture.
    let std_bin = b"pub fn answer() -> u64 { 42 }\nfn main() {}\n";
    let ok_bin = Capture::new(std_bin);
    let ok_out = ok_bin.command().args(["--crate-type=bin", "--scope=crate"]).output().unwrap();
    assert!(ok_out.status.success(), "{ok_out:?}");
    let manifest_raw = std::fs::read_to_string(ok_bin.output.join("capture.json")).unwrap();
    let manifest: serde_json::Value = serde_json::from_str(&manifest_raw).unwrap();
    assert_eq!(manifest["configuration"]["crate_type"], "bin");
    assert_eq!(manifest["configuration"]["panic"], "unwind");
    compile_captured_lean_if_trusted_sources_present(&ok_bin.output.join("Captured.lean"));

    // 2. Crate-local `#[panic_handler]` (`LangItem::PanicImpl`) remains refused
    // on `--crate-type=lib`.
    let nostd_lib_with_panic = br#"#![no_std]
use core::panic::PanicInfo;
#[panic_handler]
fn panic(_info: &PanicInfo<'_>) -> ! { loop {} }
pub fn id(x: u64) -> u64 { x }
"#;
    let bad_lib = Capture::new(nostd_lib_with_panic);
    let bad_lib_out = bad_lib
        .command()
        .args(["--crate-type=lib", "--panic=abort", "--select=id"])
        .output()
        .unwrap();
    assert_eq!(bad_lib_out.status.code(), Some(1), "{bad_lib_out:?}");
    let bad_lib_status = status(&bad_lib_out);
    assert_eq!(bad_lib_status["status"], "unsupported", "{bad_lib_status}");
    assert!(
        bad_lib_status.to_string().contains("PanicImpl")
            || bad_lib_status.to_string().contains("lang item"),
        "expected PanicImpl refusal on lib crate, got {bad_lib_status}"
    );
    bad_lib.assert_no_capture_artifacts();

    // 3. Crate-level `#![crate_type = "bin"]` attribute stays refused even when
    // `--crate-type=bin` is explicitly requested on the CLI.
    let attr_bin = Capture::new(b"#![crate_type = \"bin\"]\nfn main() {}\n");
    let attr_out = attr_bin.command().args(["--crate-type=bin", "--scope=crate"]).output().unwrap();
    assert_eq!(attr_out.status.code(), Some(1), "{attr_out:?}");
    let attr_status = status(&attr_out);
    assert_eq!(attr_status["status"], "unsupported", "{attr_status}");
    assert!(
        attr_status.to_string().contains("crate_type"),
        "expected crate_type attribute refusal, got {attr_status}"
    );
    attr_bin.assert_no_capture_artifacts();

    // 4. Intra-crate returning calls (`target: Some(_)`) succeed in `bin`,
    // while unsupported external returning calls remain refused in both `bin`
    // and `lib`.
    let returning_call = b"#[inline(never)] fn helper() -> u64 { 1 }\npub fn caller() -> u64 { helper() }\nfn main() {}\n";
    let call_bin = Capture::new(returning_call);
    let call_out =
        call_bin.command().args(["--crate-type=bin", "--select=caller"]).output().unwrap();
    assert!(call_out.status.success(), "{call_out:?}");

    let unsupported_call = b"pub fn caller(x: u64) -> u32 { x.leading_ones() }\nfn main() {}\n";
    let unsup_bin = Capture::new(unsupported_call);
    let unsup_out =
        unsup_bin.command().args(["--crate-type=bin", "--select=caller"]).output().unwrap();
    assert_eq!(unsup_out.status.code(), Some(1), "{unsup_out:?}");
    assert_eq!(status(&unsup_out)["status"], "unsupported");
    unsup_bin.assert_no_capture_artifacts();

    // 5. Mutable and non-`Freeze` `static` items remain refused
    // (`StaticDef` / `GlobalAlloc::Static`).
    let static_mut_src = b"static mut S: u64 = 7;\npub fn read_static() -> u64 { unsafe { S } }\n";
    let static_mut_bad = Capture::new(static_mut_src);
    let static_mut_out = static_mut_bad.command().args(["--select=read_static"]).output().unwrap();
    assert_eq!(static_mut_out.status.code(), Some(1), "{static_mut_out:?}");
    assert_eq!(status(&static_mut_out)["status"], "unsupported");
    static_mut_bad.assert_no_capture_artifacts();

    let static_non_freeze_src = b"static S: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(7);\npub fn read_static() -> &'static core::sync::atomic::AtomicU64 { &S }\n";
    let static_nf_bad = Capture::new(static_non_freeze_src);
    let static_nf_out = static_nf_bad.command().args(["--select=read_static"]).output().unwrap();
    assert_eq!(static_nf_out.status.code(), Some(1), "{static_nf_out:?}");
    assert_eq!(status(&static_nf_out)["status"], "unsupported");
    static_nf_bad.assert_no_capture_artifacts();
}

/// A struct field shares its path with a same-named method (`Node::id`
/// names both, as with Starnix's `MemoryId::id`), and `--select` never
/// matches a field, so selecting the method captures exactly the method. A
/// root that names only a field still fails closed.
#[test]
fn select_matches_methods_not_fields_sharing_their_path() {
    let fixture = Capture::new(
        b"pub struct Node { id: u64 }\n\
          impl Node { pub fn id(&self) -> u64 { self.id } }\n",
    );
    let out = fixture.command().arg("--select=Node::id").output().unwrap();
    assert!(out.status.success(), "{}\n{}", stdout(&out), stderr(&out));
    let manifest = fixture.manifest();
    let bodies = manifest["program"]["bodies"].as_array().unwrap();
    assert_eq!(bodies.len(), 1, "{manifest}");
    assert!(bodies[0]["identity"].as_str().unwrap().ends_with("Node::id"), "{manifest}");

    let fixture = Capture::new(
        b"pub struct Node { val: u64 }\n\
          pub fn read(n: &Node) -> u64 { n.val }\n",
    );
    let out = fixture.command().arg("--select=Node::val").output().unwrap();
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let failure = status(&out);
    assert!(failure.to_string().contains("selected definitions not found"), "{failure}");
    fixture.assert_no_capture_artifacts();
}

#[test]
fn selected_call_to_generic_callee_shadowing_external_crate_is_refused() {
    let callee_src = br#"
pub mod core {
    pub fn id<T: Copy>(x: T) -> T {
        x
    }
}
pub fn caller(x: u32) -> u32 {
    crate::core::id(x)
}
"#;
    let callee_fix = Capture::new(callee_src);
    let callee_out = callee_fix.command().args(["--select", "caller"]).output().unwrap();
    assert!(
        !callee_out.status.success(),
        "expected refusal for generic callee under shadowed `mod core`: {}",
        String::from_utf8_lossy(&callee_out.stderr),
    );
    let callee_env = status(&callee_out);
    assert_eq!(callee_env["status"], "unsupported", "{callee_env}");
    assert!(
        callee_env.to_string().contains("external crate shadowing"),
        "expected external crate shadowing refusal for generic callee: {callee_env}",
    );
    callee_fix.assert_no_capture_artifacts();

    let arg_src = br#"
pub mod core {
    #[derive(Clone, Copy)]
    pub struct LocalTag(pub u32);
}
fn id<T: Copy>(x: T) -> T {
    x
}
pub fn caller(x: crate::core::LocalTag) -> crate::core::LocalTag {
    id(x)
}
"#;
    let arg_fix = Capture::new(arg_src);
    let arg_out = arg_fix.command().args(["--select", "caller"]).output().unwrap();
    assert!(
        !arg_out.status.success(),
        "expected refusal for generic call with type arg under shadowed `mod core`: {}",
        String::from_utf8_lossy(&arg_out.stderr),
    );
    let arg_env = status(&arg_out);
    assert_eq!(arg_env["status"], "unsupported", "{arg_env}");
    assert!(
        arg_env.to_string().contains("external crate shadowing"),
        "expected external crate shadowing refusal for generic type arg: {arg_env}",
    );
    arg_fix.assert_no_capture_artifacts();
}
