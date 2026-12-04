// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_spec_lower::emit_checks` and the
//! `emit-checks` CLI: option validation, path qualification, selection,
//! quantifier binders, report metadata, Rust semantics, and CLI edges.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_spec_lower::{
    emit_checks::{emit_checks, EmitChecksOptions, EmittedChecks},
    Source,
};
use serde_json::Value;

fn emit_ok(sources: &[Source], opts: &EmitChecksOptions) -> EmittedChecks {
    emit_checks(sources, opts).unwrap_or_else(|errs| {
        panic!(
            "emit_checks failed:\n{}",
            errs.iter().map(|e| e.render(sources)).collect::<String>()
        )
    })
}

fn emit_err(sources: &[Source], opts: &EmitChecksOptions) -> String {
    match emit_checks(sources, opts) {
        Ok(_) => panic!("expected emit_checks to fail"),
        Err(errs) => errs.iter().map(|e| e.render(sources)).collect(),
    }
}

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("anneal-ec-edges-{tag}-{}-{id}", std::process::id()));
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

fn src(label: &str, text: &str) -> Source {
    Source { label: label.to_string(), text: text.to_string(), module: Vec::new() }
}

#[test]
fn emit_checks_options_selection_helpers_and_report_metadata_edges() {
    for bad in ["a::b<u8>", "a :: b"] {
        let opts = EmitChecksOptions { crate_path: bad.to_string(), ..Default::default() };
        assert!(opts.validate().is_err(), "expected `{bad}` crate_path to fail validation");
    }

    // Exercise target override with `crate::`, `self::inner` crate_path,
    // transitive pure helper reachability, quantifier safety_requires and
    // ensures report flags, `-> !` postcondition flag, and `--claim`/`--target`
    // filters.
    let code = r#"
#[cfg_attr(anneal, anneal::pure)]
fn leaf(x: u8) -> u8 { x }

#[cfg_attr(anneal, anneal::pure)]
fn mid(x: u8) -> u8 { leaf(x) }

#[cfg_attr(anneal, anneal::spec(
    claim = "alpha",
    requires(mid(x) == x),
    ensures(|_| forall(|k: u8| k == k))
))]
fn keep_alpha(x: u8) -> u8 { x }

#[cfg_attr(anneal, anneal::spec(
    claim = "beta",
    safety_requires(forall(|k: u8| k == k))
))]
unsafe fn keep_beta(_x: u8) -> u8 { 0 }

#[cfg_attr(anneal, anneal::spec(claim = "gamma", may_panic))]
fn diverge() -> ! { panic!("diverge") }

anneal::external_spec! {
    #[spec(claim = "alpha", target = "crate::ext_target", ensures(|r| r == x))]
    fn ignored_name(x: u8) -> u8;
}
"#;
    let sources = [src("lib.rs", code)];

    let claim_opts = EmitChecksOptions {
        claim: Some("alpha".to_string()),
        crate_path: "self::inner".to_string(),
        ..Default::default()
    };
    let emitted = emit_ok(&sources, &claim_opts);
    assert!(
        emitted.wrappers_rs.contains("fn __anneal_pure_leaf("),
        "missing transitive pure helper `leaf`:\n{}",
        emitted.wrappers_rs
    );
    assert!(
        emitted.wrappers_rs.contains("super::inner::keep_alpha("),
        "expected `self::inner` crate_path to become `super::inner`:\n{}",
        emitted.wrappers_rs
    );
    assert!(
        emitted.wrappers_rs.contains(" crate::ext_target(")
            && !emitted.wrappers_rs.contains("super::crate::"),
        "expected `crate::` target to pass through unchanged:\n{}",
        emitted.wrappers_rs
    );
    let report: Value = serde_json::from_str(&emitted.report_json).expect("parse report JSON");
    let fns = report["functions"].as_array().expect("functions array");
    assert_eq!(fns.len(), 2, "claim filter should select only 2 alpha items: {fns:?}");
    let alpha_fn = fns.iter().find(|f| f["function"] == "keep_alpha").expect("keep_alpha entry");
    assert_eq!(alpha_fn["has_ensures"], true);

    let target_opts =
        EmitChecksOptions { targets: vec!["keep_beta".to_string()], ..Default::default() };
    let beta = emit_ok(&sources, &target_opts);
    let beta_rep: Value = serde_json::from_str(&beta.report_json).expect("parse beta report");
    let beta_fns = beta_rep["functions"].as_array().expect("beta functions");
    assert_eq!(beta_fns.len(), 1, "target filter should select only keep_beta: {beta_fns:?}");
    assert_eq!(beta_fns[0]["has_safety_requires"], true);

    let div_opts = EmitChecksOptions { targets: vec!["diverge".to_string()], ..Default::default() };
    let div = emit_ok(&sources, &div_opts);
    let div_rep: Value = serde_json::from_str(&div.report_json).expect("parse diverge report");
    assert_eq!(div_rep["functions"][0]["wrapper_post_checked"], false);
}

#[test]
fn emit_checks_quantifier_binder_syntax_and_type_rejection_edges() {
    let trailing_comma = r#"
#[cfg_attr(anneal, anneal::spec(requires(forall(|x: u8, | x == x))))]
fn trailing_ok(x: u8) -> u8 { x }
"#;
    let emitted = emit_ok(&[src("lib.rs", trailing_comma)], &EmitChecksOptions::default());
    assert!(emitted.unchecked_clauses.iter().any(|u| u.clause_kind == "quantifier"));

    let bad_ty = r#"
#[cfg_attr(anneal, anneal::spec(requires(forall(|x: char| true))))]
fn bad_binder_ty() {}
"#;
    let rendered = emit_err(&[src("lib.rs", bad_ty)], &EmitChecksOptions::default());
    assert!(rendered.contains("unsupported `forall` binder type `char`"), "got:\n{rendered}");
}

#[test]
fn emit_checks_rustc_semantics_may_unwind_iff_cast_div_and_sign_edges() {
    let crate_src = r#"
#![allow(dead_code)]

#[cfg_attr(anneal, anneal::spec(
    may_unwind,
    requires(a <==> b),
    ensures(|r|
        r == ((if a { 1000 } else { 2000 }) as u8)
            && !0i8.is_positive()
            && (-1i8).cast_unsigned() == 255u8
            && (-128i8).saturating_div(-1) == 127i8
    )
))]
pub fn edge_fn(a: bool, b: bool) -> u8 {
    if a && b {
        panic!("intentional unwind under may_unwind");
    }
    2000u16 as u8
}
"#;
    let emitted = emit_ok(&[src("lib.rs", crate_src)], &EmitChecksOptions::default());
    let rep: Value = serde_json::from_str(&emitted.report_json).expect("parse report JSON");
    assert_eq!(rep["functions"][0]["no_panic"], false, "may_unwind must set no_panic=false");

    let harness = format!(
        "{crate_src}\n{}\n{}\n#[test]\nfn check_wrapper_and_predicates() {{\n    \
         assert!(anneal_checks_wrappers::pre_edge_fn(false, false));\n    \
         assert!(!anneal_checks_wrappers::pre_edge_fn(true, false));\n    \
         assert_eq!(anneal_checks_wrappers::checked_edge_fn(false, false), 208u8);\n    \
         assert!(!anneal_checks_wrappers::post_edge_fn(true, true, 0u8));\n}}\n",
        emitted.wrappers_rs, emitted.tests_rs
    );

    let tmp = TempDir::new("rustc");
    let rs_path = tmp.path().join("edge_harness.rs");
    let bin_path = tmp.path().join("edge_harness_bin");
    fs::write(&rs_path, &harness).expect("write harness");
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
        .arg(&rs_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("invoke rustc");
    assert!(
        comp.status.success(),
        "rustc failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&comp.stdout),
        String::from_utf8_lossy(&comp.stderr)
    );
    let run = Command::new(&bin_path).output().expect("run compiled test binary");
    assert!(
        run.status.success(),
        "compiled test binary failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
}

#[test]
fn cli_emit_checks_hex_seed_and_conflicting_mode_flags_edges() {
    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let tmp = TempDir::new("cli");
    let src_file = tmp.path().join("lib.rs");
    let out_dir = tmp.path().join("out");
    let other_dir = tmp.path().join("other");
    fs::write(
        &src_file,
        "#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))]\nfn f(x: u8) -> u8 { x }\n",
    )
    .expect("write source");

    let ok = Command::new(bin)
        .args(["emit-checks", "--seed", "0X10_FF", "--cases", "4", "--out-dir"])
        .arg(&out_dir)
        .arg(&src_file)
        .output()
        .expect("run emit-checks --seed 0X10_FF");
    assert!(ok.status.success(), "stderr: {}", String::from_utf8_lossy(&ok.stderr));
    let rep_text =
        fs::read_to_string(out_dir.join("anneal_checks_report.json")).expect("read report");
    let rep: Value = serde_json::from_str(&rep_text).expect("parse report");
    assert_eq!(rep["seed"], 4351);

    let conflict = Command::new(bin)
        .args(["emit-checks", "--out-dir"])
        .arg(&out_dir)
        .arg("--check")
        .arg(&other_dir)
        .arg(&src_file)
        .output()
        .expect("run emit-checks conflict");
    assert_eq!(conflict.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&conflict.stderr);
    assert!(stderr.contains("only one of --out-dir or --check"), "stderr: {stderr}");
}
