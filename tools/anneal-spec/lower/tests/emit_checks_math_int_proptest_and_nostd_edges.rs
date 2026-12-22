// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_spec_lower::emit_checks` and the
//! `emit-checks` CLI: `MathInt` wide/edge semantics, signed-operand helpers,
//! `Proptest` harness generation, `#![no_std]` `-> !` wrappers, and `--cases`
//! validation.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_spec_lower::{
    emit_checks::{emit_checks, EmitChecksOptions, EmittedChecks, HarnessMode},
    Source,
};

fn emit_ok(sources: &[Source], opts: &EmitChecksOptions) -> EmittedChecks {
    emit_checks(sources, opts).unwrap_or_else(|errs| {
        panic!(
            "emit_checks failed:\n{}",
            errs.iter().map(|e| e.render(sources)).collect::<String>()
        )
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
            std::env::temp_dir().join(format!("anneal-mi-edges-{tag}-{}-{id}", std::process::id()));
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

fn rustc_bin() -> String {
    std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string())
}

fn compile_rustc(dir: &Path, name: &str, code: &str, extra_args: &[&str]) -> (PathBuf, Output) {
    let rs = dir.join(format!("{name}.rs"));
    let out = dir.join(format!("{name}_out"));
    fs::write(&rs, code).expect("write rustc input");
    let comp = Command::new(rustc_bin())
        .args([
            "--edition=2021",
            "-D",
            "warnings",
            "--cfg",
            "anneal_checks",
            "--check-cfg=cfg(test)",
            "--check-cfg=cfg(anneal)",
            "--check-cfg=cfg(anneal_checks)",
        ])
        .args(extra_args)
        .arg(&rs)
        .arg("-o")
        .arg(&out)
        .output()
        .expect("invoke rustc");
    assert!(
        comp.status.success(),
        "rustc failed for `{name}`:\nstdout:\n{}\nstderr:\n{}\ncode:\n{code}",
        String::from_utf8_lossy(&comp.stdout),
        String::from_utf8_lossy(&comp.stderr)
    );
    (out, comp)
}

#[test]
fn emit_checks_rustc_i8_min_abs_signed_ops_and_math_int_edges() {
    let crate_src = r#"
#![allow(dead_code)]

#[cfg_attr(anneal, anneal::spec(ensures(|r|
    r == i8::MIN
        && (!abs_diff(0i8, -128i8)) == 127u8
        && (-128i8).saturating_abs() == 127i8
        && (-128i8).wrapping_abs() == -128i8
        && 0u8.saturating_add_signed(-1i8) == 0u8
        && 255u8.saturating_add_signed(1i8) == 255u8
        && (!(-1i8)) == 0i8
        && (!5i8) == -6i8
        && (-1i8).unbounded_shr(8) == -1i8
        && 1u128.rotate_left(128) == 1u128
        && 1u128.rotate_right(128) == 1u128
        && (1u128 & 3u128) == 1u128
        && 1u128.leading_ones() == 0u32
        && 1u128.trailing_ones() == 1u32
        && 0u8.next_power_of_two() == 1u8
        && 1u8.next_power_of_two() == 1u8
)))]
pub fn scalar_edges() -> i8 {
    i8::MIN
}

#[cfg_attr(anneal, anneal::spec(
    requires(y != 0i8),
    ensures(|r| r == x.wrapping_rem_euclid(y))
))]
pub fn emod_zero(x: i8, y: i8) -> i8 {
    x.wrapping_rem_euclid(y)
}
"#;
    let emitted = emit_ok(&[src("lib.rs", crate_src)], &EmitChecksOptions::default());
    let harness = format!(
        "{crate_src}\n{}\n{}\n#[test]\nfn verify_math_int_runtime_edges() {{\n    \
         assert_eq!(anneal_checks_wrappers::checked_scalar_edges(), i8::MIN);\n    \
         assert!(anneal_checks_wrappers::post_emod_zero(-5i8, 0i8, -5i8));\n    \
         assert_eq!(anneal_checks_wrappers::checked_emod_zero(-5i8, 3i8), 1i8);\n}}\n",
        emitted.wrappers_rs, emitted.tests_rs
    );

    let tmp = TempDir::new("math-int");
    let (bin, _) = compile_rustc(tmp.path(), "math_int_edges", &harness, &["--test"]);
    let run = Command::new(&bin).output().expect("run compiled test binary");
    assert!(
        run.status.success(),
        "compiled test failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
}

#[test]
fn emit_checks_leading_colon_qself_path_and_proptest_harness_edges() {
    let qself_src = r#"
anneal::external_spec! {
    #[spec(target = "<u8 as ::my_mod::Tr>::f", ensures(|r| r == x))]
    fn qself_fn(x: u8) -> u8;
}
"#;
    let qself_emitted = emit_ok(&[src("lib.rs", qself_src)], &EmitChecksOptions::default());
    let wrap_compact = qself_emitted.wrappers_rs.replace(' ', "");
    assert!(
        wrap_compact.contains("<u8as::my_mod::Tr>::f(")
            && !wrap_compact.contains("super::::my_mod::Tr"),
        "wrapper target path must preserve leading `::`:\n{}",
        qself_emitted.wrappers_rs
    );
    let test_compact = qself_emitted.tests_rs.replace(' ', "");
    assert!(
        test_compact.contains("<u8as::my_mod::Tr>::f(")
            && !test_compact.contains("super::::my_mod::Tr"),
        "test target path must preserve leading `::`:\n{}",
        qself_emitted.tests_rs
    );

    let prop_src = r#"
#[cfg_attr(anneal, anneal::vacuous_ok(reason = "empty"))]
#[cfg_attr(anneal, anneal::spec(requires(false)))]
pub fn zero_vacuous() -> u8 { 0 }

#[cfg_attr(anneal, anneal::spec(requires(x > 0u8)))]
pub fn never_no_panic(x: u8) -> ! {
    let _ = x;
    panic!("boom")
}

#[cfg_attr(anneal, anneal::spec(requires(x > 0u8), ensures(|r| r == x)))]
pub fn ret_no_panic(x: u8) -> u8 { x }
"#;
    let prop_opts = EmitChecksOptions { harness: HarnessMode::Proptest, ..Default::default() };
    let prop_emitted = emit_ok(&[src("lib.rs", prop_src)], &prop_opts);
    assert!(
        prop_emitted.tests_rs.contains("if !pre_zero_vacuous() { return; }"),
        "0-arg vacuous_ok proptest must guard with early return:\n{}",
        prop_emitted.tests_rs
    );
    assert!(
        prop_emitted.tests_rs.contains(
            "Err(_) => proptest::prop_assert!(false, \"`no_panic` violated by `never_no_panic`\"),"
        ),
        "N-arg `-> !` proptest must fail on panic under no_panic:\n{}",
        prop_emitted.tests_rs
    );
    assert!(
        prop_emitted
            .tests_rs
            .contains("proptest::prop_assert!(false, \"`no_panic` violated by `ret_no_panic`\");"),
        "N-arg returning proptest must fail on panic under no_panic:\n{}",
        prop_emitted.tests_rs
    );
}

#[test]
fn emit_checks_nostd_wrappers_compile_including_never_return() {
    let crate_src = r#"
#[cfg_attr(anneal, anneal::spec(may_panic))]
pub fn div_fn() -> ! {
    loop {}
}

#[cfg_attr(anneal, anneal::spec(requires(x < 100u8), ensures(|r| r == math(x) + 1)))]
pub fn inc(x: u8) -> u8 {
    x + 1
}
"#;
    let emitted = emit_ok(&[src("lib.rs", crate_src)], &EmitChecksOptions::default());
    assert!(
        !emitted.wrappers_rs.contains("post_div_fn")
            && !emitted.wrappers_rs.contains("let __anneal_ret = super::div_fn"),
        "`-> !` wrapper must not bind return or assert postcondition:\n{}",
        emitted.wrappers_rs
    );

    let nostd_lib = format!(
        "#![no_std]\n#![allow(dead_code)]\nextern crate alloc;\n{crate_src}\n{}\n",
        emitted.wrappers_rs
    );
    let tmp = TempDir::new("nostd");
    let (rlib, _) =
        compile_rustc(tmp.path(), "nostd_wrappers", &nostd_lib, &["--crate-type", "lib"]);
    assert!(rlib.exists(), "expected compiled no_std rlib");
}

#[test]
fn cli_emit_checks_rejects_invalid_cases_flag() {
    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let tmp = TempDir::new("cli-cases");
    let src_file = tmp.path().join("lib.rs");
    let out_dir = tmp.path().join("out");
    fs::write(
        &src_file,
        "#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))]\nfn f(x: u8) -> u8 { x }\n",
    )
    .expect("write source");

    let bad = Command::new(bin)
        .args(["emit-checks", "--out-dir"])
        .arg(&out_dir)
        .args(["--cases", "bogus"])
        .arg(&src_file)
        .output()
        .expect("run emit-checks --cases bogus");
    assert_eq!(bad.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&bad.stderr);
    assert!(stderr.contains("invalid --cases `bogus`"), "stderr:\n{stderr}");
}
