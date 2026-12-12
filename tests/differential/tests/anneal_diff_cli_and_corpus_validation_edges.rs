// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Integration tests for `anneal-diff` CLI argument and `--out` path
//! validation, corpus manifest identifier/UB/source checks, and pure runner
//! output/root helpers.

use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
};

use anneal_differential_tests::{
    corpus::{LitmusCase, load_manifest, parse_manifest_str},
    find_anneal_root,
    lean_runner::parse_lean_probe_output,
    mir_eval_runner::parse_mir_eval_output,
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};

fn run_cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_anneal-diff"))
        .args(args)
        .output()
        .expect("execute anneal-diff binary")
}

fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn make_pass_toml(function: &str, source: &str) -> String {
    format!(
        "schema_version = 1\nmir_dialect = \"profile_v1\"\n[[case]]\nid = \"c1\"\n\
         source = \"{source}\"\nfunction = \"{function}\"\ncategory = \"cat\"\n\
         expected = \"pass\"\nexpected_return = {{ kind = \"unit\" }}\nfuel = 100\n"
    )
}

fn make_ub_toml(ub_needle: &str) -> String {
    format!(
        "schema_version = 1\nmir_dialect = \"profile_v1\"\n[[case]]\nid = \"c1\"\n\
         source = \"src/a.rs\"\nfunction = \"f\"\ncategory = \"cat\"\n\
         expected = \"ub\"\nmiri_ub_contains = \"{ub_needle}\"\nfuel = 100\n"
    )
}

#[test]
fn cli_help_dispatch_and_subcommand_flag_validation() {
    for args in [&["--help"][..], &[][..], &["run", "--help"][..]] {
        let out = run_cli(args);
        assert!(out.status.success(), "args={args:?} stderr={}", stderr_str(&out));
        let so = stdout_str(&out);
        assert!(so.contains("Usage:") && so.contains("--ub-ratio"), "stdout={so:?}");
    }

    let unk = run_cli(&["unknown-cmd"]);
    assert!(!unk.status.success());
    assert!(stderr_str(&unk).contains("unknown subcommand"));

    let bogus = run_cli(&["run", "--bogus-flag"]);
    assert!(!bogus.status.success());
    assert!(stderr_str(&bogus).contains("unknown flag"));

    let no_val = run_cli(&["run", "--manifest"]);
    assert!(!no_val.status.success());
    let nv_err = stderr_str(&no_val);
    assert!(
        nv_err.contains("missing argument after --manifest") && !nv_err.contains("panicked"),
        "stderr={nv_err}"
    );

    let missing_manifest = run_cli(&["run", "--manifest", "/nonexistent/manifest.toml"]);
    assert!(!missing_manifest.status.success());
    let mm_err = stderr_str(&missing_manifest);
    assert!(mm_err.contains("cannot resolve manifest"), "stderr={mm_err}");

    let manifest_then_help = run_cli(&["run", "--manifest", "/nonexistent", "--help"]);
    assert!(manifest_then_help.status.success());
    assert!(stdout_str(&manifest_then_help).contains("Usage:"));

    let valid_stmts = run_cli(&["fuzz", "--max-stmts", "6", "--help"]);
    assert!(valid_stmts.status.success() && stdout_str(&valid_stmts).contains("Usage:"));

    let bad_stmts = run_cli(&["fuzz", "--max-stmts", "0", "--help"]);
    assert!(!bad_stmts.status.success() && stderr_str(&bad_stmts).contains("1..=20"));

    let valid_ub = run_cli(&["fuzz", "--ub-ratio", "0.20", "--help"]);
    assert!(valid_ub.status.success() && stdout_str(&valid_ub).contains("Usage:"));

    let bad_ub = run_cli(&["fuzz", "--ub-ratio", "0.90", "--help"]);
    assert!(!bad_ub.status.success() && stderr_str(&bad_ub).contains("0.0..=0.85"));
}

#[test]
fn cli_out_path_validation_rejects_traversal_dir_and_bad_ancestors() {
    let trav = run_cli(&["fuzz", "--out", "bad/../escape.json"]);
    assert!(!trav.status.success());
    assert!(stderr_str(&trav).contains("parent-directory traversal"));

    let tmp = tempfile::tempdir().expect("create tempdir");
    let base = fs::canonicalize(tmp.path()).expect("canonicalize tempdir");
    let dir_arg = base.to_string_lossy().into_owned();
    let dir_out = run_cli(&["fuzz", "--out", &dir_arg]);
    assert!(!dir_out.status.success());
    assert!(stderr_str(&dir_out).contains("exists and is not a regular file"));

    let reg_file = base.join("report.json");
    fs::write(&reg_file, b"{}").expect("write regular file");
    let reg_arg = reg_file.to_string_lossy().into_owned();
    let missing_cap = base.join("missing-capture");
    let cap_arg = missing_cap.to_string_lossy().into_owned();
    let reg_res = run_cli(&["fuzz", "--capture-bin", &cap_arg, "--out", &reg_arg]);
    assert!(!reg_res.status.success());
    let reg_err = stderr_str(&reg_res);
    assert!(reg_err.contains("missing-capture") && !reg_err.contains("--out"), "stderr={reg_err}");
    assert!(!reg_err.contains("must not be a hardlink"), "stderr={reg_err}");
    assert!(!reg_err.contains("exists and is not a regular file"), "stderr={reg_err}");

    let new_out = base.join("new_dir/report.json");
    let new_out_arg = new_out.to_string_lossy().into_owned();
    let new_res = run_cli(&["fuzz", "--capture-bin", &cap_arg, "--out", &new_out_arg]);
    assert!(!new_res.status.success());
    let new_err = stderr_str(&new_res);
    assert!(new_err.contains("missing-capture") && !new_err.contains("--out"), "stderr={new_err}");

    let bad_anc = reg_file.join("report.json");
    let bad_anc_arg = bad_anc.to_string_lossy().into_owned();
    let anc_res = run_cli(&["fuzz", "--out", &bad_anc_arg]);
    assert!(!anc_res.status.success());
    assert!(stderr_str(&anc_res).contains("ancestor is not a directory"));

    #[cfg(unix)]
    {
        let long_name = "a".repeat(260);
        let long_leaf = base.join(&long_name);
        let long_leaf_arg = long_leaf.to_string_lossy().into_owned();
        let leaf_res = run_cli(&["fuzz", "--out", &long_leaf_arg]);
        assert!(!leaf_res.status.success());
        let leaf_err = stderr_str(&leaf_res);
        assert!(
            leaf_err.contains(&format!("stat --out {}:", long_leaf.display()))
                && !leaf_err.contains("stat --out ancestor"),
            "stderr={leaf_err}"
        );

        let long_anc = long_leaf.join("report.json");
        let long_anc_arg = long_anc.to_string_lossy().into_owned();
        let long_anc_res = run_cli(&["fuzz", "--out", &long_anc_arg]);
        assert!(!long_anc_res.status.success());
        assert!(stderr_str(&long_anc_res).contains("stat --out ancestor"));
    }
}

#[test]
fn corpus_manifest_validates_function_idents_ub_needles_and_source_files() {
    let tmp = tempfile::tempdir().expect("create corpus tempdir");
    let src_dir = tmp.path().join("src");
    let sub_dir = tmp.path().join("subdir");
    fs::create_dir_all(&src_dir).expect("create src dir");
    fs::create_dir_all(&sub_dir).expect("create sub dir");
    fs::write(src_dir.join("a.rs"), "pub fn valid_Fn_1() {}\n").expect("write source");

    let mf = tmp.path().join("manifest.toml");
    let ok = parse_manifest_str(&make_pass_toml("valid_Fn_1", "src/a.rs"), &mf, tmp.path());
    assert!(ok.is_ok(), "expected valid_Fn_1 manifest to parse: {ok:?}");

    for bad_fn in ["", "bad-fn"] {
        let err = parse_manifest_str(&make_pass_toml(bad_fn, "src/a.rs"), &mf, tmp.path())
            .expect_err("invalid function identifier must fail");
        assert!(err.contains("invalid identifier"), "err={err}");
    }

    for bad_ub in ["   ", "a\\u0000b"] {
        let err = parse_manifest_str(&make_ub_toml(bad_ub), &mf, tmp.path())
            .expect_err("blank or NUL miri_ub_contains must fail");
        assert!(
            err.contains("must be non-empty without NUL")
                && !err.starts_with("parse TOML manifest"),
            "err={err}"
        );
    }

    fs::write(&mf, make_pass_toml("valid_Fn_1", "subdir")).expect("write manifest");
    let dir_err = load_manifest(&mf).expect_err("directory as corpus source must fail");
    assert!(dir_err.contains("not a regular file"), "err={dir_err}");
}

#[test]
fn pure_runner_parsers_and_root_discovery_handle_edges() {
    let case = LitmusCase {
        id: "c1".to_owned(),
        source_rel: PathBuf::from("a.rs"),
        source_abs: PathBuf::from("a.rs"),
        function: "f".to_owned(),
        category: "cat".to_owned(),
        expected: Expectation::Pass,
        miri_ub_contains: None,
        expected_miri: None,
        args: vec![],
        expected_return: Some(MirValue::Unit),
        fuel: 100,
    };
    let parsed = parse_lean_probe_output("ANNEAL_LEAN_CASE:c1:RETURNED:UNIT\n", &[&case])
        .expect("parse lean probe output");
    assert_eq!(parsed.get("c1"), Some(&ObservedOutcome::Returned { value: MirValue::Unit }));

    let mir_u8 = |bits: &str| {
        format!(
            "{{\"outcome\":{{\"kind\":\"returned\",\"value\":{{\"kind\":\"returned\",\
             \"ret\":{{\"kind\":\"scalar\",\"value\":{{\"width\":\"i8\",\"signed\":false,\
             \"bits\":\"{bits}\"}}}}}}}}}}"
        )
    };
    assert_eq!(
        parse_mir_eval_output(Some(0), &mir_u8("255"), ""),
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U8, bits: 255 } }
    );
    assert_eq!(
        parse_mir_eval_output(Some(0), &mir_u8("0"), ""),
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::U8, bits: 0 } }
    );
    assert!(matches!(
        parse_mir_eval_output(Some(0), &mir_u8("256"), ""),
        ObservedOutcome::ToolError { detail } if detail.contains("non-canonical")
    ));

    let tmp = tempfile::tempdir().expect("create dummy root tempdir");
    let dummy_cargo = tmp.path().join("Cargo.toml");
    fs::write(&dummy_cargo, "[package]\nname = \"dummy\"\nversion = \"0.1.0\"\n")
        .expect("write dummy Cargo.toml");
    let root = find_anneal_root(&dummy_cargo).expect("resolve real anneal root");
    assert!(root.join("trusted/lean/lean-toolchain").is_file());
}
