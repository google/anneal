// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_spec_lower`: qualification paths, `MathInt`
//! and runtime arithmetic/sign/clamp edges, `Proptest` and 3-arg anchor sweep
//! harnesses, `V2Specs` signature predicates, and `--scope`/`--capture-json`.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_spec_lower::{
    emit_checks::{emit_checks, EmitChecksOptions, EmittedChecks, HarnessMode},
    lower_with, Format, Lowered, Options, Source,
};

fn emit_ok(sources: &[Source], opts: &EmitChecksOptions) -> EmittedChecks {
    emit_checks(sources, opts).unwrap_or_else(|errs| {
        panic!(
            "emit_checks failed:\n{}",
            errs.iter().map(|e| e.render(sources)).collect::<String>()
        )
    })
}

fn lower_ok(sources: &[Source], opts: &Options) -> Lowered {
    lower_with(sources, opts).unwrap_or_else(|errs| {
        panic!("lower_with failed:\n{}", errs.iter().map(|e| e.render(sources)).collect::<String>())
    })
}

fn src(label: &str, text: &str) -> Source {
    Source { label: label.to_string(), text: text.to_string(), module: Vec::new() }
}

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("anneal-qh-edges-{tag}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_and_run_rustc_test(dir: &Path, name: &str, code: &str) {
    let rs = dir.join(format!("{name}.rs"));
    let bin = dir.join(format!("{name}_bin"));
    fs::write(&rs, code).expect("write rustc test file");
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let comp = Command::new(&rustc)
        .args([
            "--edition=2021",
            "--test",
            "-D",
            "warnings",
            "--cfg",
            "anneal_checks",
            "--check-cfg=cfg(test)",
            "--check-cfg=cfg(anneal)",
            "--check-cfg=cfg(anneal_checks)",
        ])
        .arg(&rs)
        .arg("-o")
        .arg(&bin)
        .output()
        .expect("invoke rustc");
    assert!(
        comp.status.success(),
        "rustc failed for `{name}`:\nstdout:\n{}\nstderr:\n{}\ncode:\n{code}",
        String::from_utf8_lossy(&comp.stdout),
        String::from_utf8_lossy(&comp.stderr)
    );
    let run = Command::new(&bin).output().expect("run compiled test binary");
    assert!(
        run.status.success(),
        "compiled test `{name}` failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
}

#[test]
fn emit_checks_rustc_ops_clamp_is_neg_and_math_int_runtime_edges() {
    let crate_src = r#"
#![allow(dead_code)]

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == -(if cond { 5 } else { 3 }))))]
pub fn neg_if(cond: bool) -> i32 {
    if cond { -5 } else { -3 }
}

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x.clamp(10u32, 20u32))))]
pub fn clamp_u32(x: u32) -> u32 {
    x.clamp(10, 20)
}

#[cfg_attr(anneal, anneal::spec(ensures(|r|
    r == a.saturating_sub_signed(b)
        && b.wrapping_sub_unsigned(3u8) == b.cast_unsigned().wrapping_sub(3u8).cast_signed()
)))]
pub fn sub_signed_unsigned(a: u8, b: i8) -> u8 {
    a.saturating_sub_signed(b)
}

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x.is_negative())))]
pub fn is_neg(x: i32) -> bool {
    x.is_negative()
}

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == a.min(b) && (a.max(b) >= a))))]
pub fn min_max(a: i32, b: i32) -> i32 {
    a.min(b)
}

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x.leading_ones())))]
pub fn lones(x: u8) -> u32 {
    x.leading_ones()
}

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == (12u32).next_multiple_of(4u32))))]
pub fn nmo() -> u32 {
    12u32.next_multiple_of(4)
}

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x.signum())))]
pub fn sig(x: i32) -> i32 {
    x.signum()
}

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == (a & b))))]
pub fn bit_and_i8(a: i8, b: i8) -> i8 {
    a & b
}
"#;
    let emitted = emit_ok(&[src("lib.rs", crate_src)], &EmitChecksOptions::default());
    let harness = format!(
        "{crate_src}\n{}\n{}\n#[test]\nfn verify_runtime_ops_and_math_edges() {{\n    \
         assert_eq!(anneal_checks_wrappers::checked_neg_if(true), -5);\n    \
         assert_eq!(anneal_checks_wrappers::checked_neg_if(false), -3);\n    \
         assert_eq!(anneal_checks_wrappers::checked_clamp_u32(0), 10);\n    \
         assert_eq!(anneal_checks_wrappers::checked_clamp_u32(25), 20);\n    \
         assert_eq!(anneal_checks_wrappers::checked_sub_signed_unsigned(0, -1), 1);\n    \
         assert!(!anneal_checks_wrappers::checked_is_neg(0));\n    \
         assert!(anneal_checks_wrappers::checked_is_neg(-1));\n    \
         assert_eq!(anneal_checks_wrappers::checked_min_max(10, 2), 2);\n    \
         assert_eq!(anneal_checks_wrappers::checked_min_max(2, 10), 2);\n    \
         assert!(anneal_checks_wrappers::post_min_max(2, 10, 2));\n    \
         assert_eq!(anneal_checks_wrappers::checked_lones(0xff), 8);\n    \
         assert_eq!(anneal_checks_wrappers::checked_nmo(), 12);\n    \
         assert_eq!(anneal_checks_wrappers::checked_sig(7), 1);\n    \
         assert_eq!(anneal_checks_wrappers::checked_bit_and_i8(-1, -2), -2);\n    \
         assert_eq!(anneal_checks_wrappers::rt::MathInt::from_i128(-1).to_u32_clamped(), 0);\n\
         }}\n",
        emitted.wrappers_rs, emitted.tests_rs
    );
    let tmp = TempDir::new("ops");
    compile_and_run_rustc_test(tmp.path(), "ops_edges", &harness);
}

#[test]
fn emit_checks_super_sub_crate_path_proptest_never_and_v2_specs_edges() {
    let super_src = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|r| r == 1u8)))]
pub fn f() -> u8 { 1 }
"#;
    let super_opts = EmitChecksOptions { crate_path: "super::api".into(), ..Default::default() };
    let super_emitted = emit_ok(&[src("lib.rs", super_src)], &super_opts);
    assert!(
        super_emitted.wrappers_rs.contains("super::super::api::f()"),
        "expected super::super::api::f() in wrappers:\n{}",
        super_emitted.wrappers_rs
    );
    assert!(
        super_emitted.tests_rs.contains("super::super::api::f()"),
        "expected super::super::api::f() in tests:\n{}",
        super_emitted.tests_rs
    );

    let ext_src = r#"
anneal::external_spec! {
    #[spec(target = "<crate::Wrap as ::my_ext::Tr>::g", ensures(|r| r == x))]
    fn g(x: u8) -> u8;

    #[spec(target = "<alloc::boxed::Box<u8> as core::clone::Clone>::clone", ensures(|r| true))]
    fn clone_box(x: u8) -> u8;
}
"#;
    let ext_emitted = emit_ok(&[src("lib.rs", ext_src)], &EmitChecksOptions::default());
    let wrap_compact = ext_emitted.wrappers_rs.replace(' ', "");
    assert!(
        wrap_compact.contains("<crate::Wrapas::my_ext::Tr>::g(")
            && !wrap_compact.contains("super::::my_ext::Tr")
            && !wrap_compact.contains("crate::::my_ext::Tr"),
        "wrapper must preserve leading `::`:\n{}",
        ext_emitted.wrappers_rs
    );
    assert!(
        wrap_compact.contains("alloc::boxed::Box<u8>")
            && !wrap_compact.contains("super::alloc::boxed::Box<u8>"),
        "wrapper must preserve `alloc::` root:\n{}",
        ext_emitted.wrappers_rs
    );

    let prop_src = r#"
#[cfg_attr(anneal, anneal::spec(requires(true)))]
pub fn die_zero() -> ! { loop {} }

#[cfg_attr(anneal, anneal::spec(requires(x > 0u8)))]
pub fn die_one(x: u8) -> ! { let _ = x; loop {} }
"#;
    let prop_opts = EmitChecksOptions { harness: HarnessMode::Proptest, ..Default::default() };
    let prop_emitted = emit_ok(&[src("lib.rs", prop_src)], &prop_opts);
    assert!(
        prop_emitted.tests_rs.contains(
            "\n            Ok(()) => unreachable!(\"`-> !` function returned normally\"),\n"
        ),
        "0-arg `-> !` proptest must trap Ok(()):\n{}",
        prop_emitted.tests_rs
    );
    assert!(
        prop_emitted
            .tests_rs
            .contains("Err(_) => panic!(\"`no_panic` violated by `die_zero`\"),\n"),
        "0-arg `-> !` proptest must fail on panic under no_panic:\n{}",
        prop_emitted.tests_rs
    );
    assert!(
        prop_emitted.tests_rs.contains(
            "                Ok(()) => unreachable!(\"`-> !` function returned normally\"),\n"
        ),
        "N-arg `-> !` proptest must trap Ok(()):\n{}",
        prop_emitted.tests_rs
    );

    let v2_src = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))]
pub fn id_v2(x: u8) -> u8 { x }
"#;
    let lowered = lower_ok(
        &[src("lib.rs", v2_src)],
        &Options { format: Format::V2Specs, ..Default::default() },
    );
    for needle in [
        "_body__anneal.isUnsafe = _isUnsafe__anneal \u{2227}",
        "Nat.beq _body__anneal.argumentCount _params__anneal.length = true \u{2227}",
        "MirTy.beq _retTy__anneal _retTySpec__anneal = true",
    ] {
        assert!(
            lowered.spec_lean.contains(needle),
            "missing `{needle}` in V2Specs output:\n{}",
            lowered.spec_lean
        );
    }
}

#[test]
fn emit_checks_self_contained_3arg_anchor_sweeps_exercise_both_anchors() {
    let crate_src = r#"
#![allow(dead_code)]

#[cfg_attr(anneal, anneal::spec(
    requires(a == i8::MAX && b == 1i8 && c == 1i8),
    ensures(|r| r == a)
))]
pub fn anchor_one(a: i8, b: i8, c: i8) -> i8 {
    let _ = (b, c);
    a
}

#[cfg_attr(anneal, anneal::spec(
    requires(a == 1i8 && b == i8::MAX && c == i8::MAX),
    ensures(|r| r == a)
))]
pub fn anchor_max(a: i8, b: i8, c: i8) -> i8 {
    let _ = (b, c);
    a
}
"#;
    let opts = EmitChecksOptions { cases: 0, ..Default::default() };
    let emitted = emit_ok(&[src("lib.rs", crate_src)], &opts);
    let harness = format!("{crate_src}\n{}\n{}\n", emitted.wrappers_rs, emitted.tests_rs);
    let tmp = TempDir::new("anchors");
    compile_and_run_rustc_test(tmp.path(), "anchor_sweeps", &harness);
}

#[test]
fn cli_rejects_conflicting_scope_and_capture_json_scope() {
    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let tmp = TempDir::new("cli-scope");
    let src_file = tmp.path().join("lib.rs");
    let cap_file = tmp.path().join("cap.json");
    let out_dir = tmp.path().join("out");
    fs::write(
        &src_file,
        "#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))]\nfn f(x: u8) -> u8 { x }\n",
    )
    .expect("write source");
    fs::write(&cap_file, r#"{"scope":"unit","bodies":[]}"#).expect("write capture");

    let out = Command::new(bin)
        .args(["--scope", "crate", "--capture-json"])
        .arg(&cap_file)
        .arg("--out-dir")
        .arg(&out_dir)
        .arg(&src_file)
        .output()
        .expect("run anneal-spec-lower");
    assert_eq!(out.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("conflicts with capture JSON scope"), "stderr:\n{stderr}");
}
