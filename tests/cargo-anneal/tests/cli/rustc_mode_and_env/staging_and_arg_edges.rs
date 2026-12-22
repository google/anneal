// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{fs, path::PathBuf};

use super::*;

fn rustc_raw_cmd(workdir: &Path, crate_root: &Path) -> Command {
    let mut cmd = command(Route::Direct, workdir);
    cmd.args([
        "verify",
        "--format",
        "json",
        "--capture",
        "missing-capture",
        "--sysroot",
        "missing-sysroot",
        "--lean",
        "missing-lean",
        "rustc",
    ])
    .arg(crate_root)
    .args(["--crate-name", "sample"]);
    cmd
}

fn rustc_cmd(workdir: &Path, crate_root: &Path, spec: &Path, proof: &Path) -> Command {
    let mut cmd = rustc_raw_cmd(workdir, crate_root);
    cmd.arg("--spec-file")
        .arg(format!("Spec={}", spec.display()))
        .arg("--proof-file")
        .arg(format!("Proof={}", proof.display()));
    cmd
}

fn assert_json_status(
    mut cmd: Command,
    code: i32,
    status: &str,
    phase: &str,
    detail_needle: &str,
) -> serde_json::Value {
    let out = cmd.output().unwrap();
    assert_result(&out, code, "", "");
    assert!(out.stderr.is_empty(), "json verify must not write stderr: {out:?}");
    let receipt: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(receipt["status"], status, "{receipt}");
    assert_eq!(receipt["phase"], phase, "{receipt}");
    if !detail_needle.is_empty() {
        assert!(
            receipt["detail"].as_str().unwrap_or("").contains(detail_needle),
            "expected {detail_needle:?} in receipt detail: {receipt}"
        );
    }
    receipt
}

fn assert_clap_err(mut cmd: Command, stderr_needle: &str) {
    let out = cmd.output().unwrap();
    assert_result(&out, 2, "", stderr_needle);
    assert!(out.stdout.is_empty(), "clap error must leave stdout empty: {out:?}");
}

fn write_minimal_fixture(dir: &Path) -> (PathBuf, PathBuf, PathBuf) {
    let lib = dir.join("lib.rs");
    let spec = dir.join("Spec.lean");
    let proof = dir.join("Proof.lean");
    fs::write(&lib, b"pub fn zero() -> u64 { 0 }\n").unwrap();
    fs::write(&spec, b"-- spec\n").unwrap();
    fs::write(&proof, b"-- proof\n").unwrap();
    (lib, spec, proof)
}

#[test]
fn stage_rustc_inputs_normalizes_dedups_and_rejects_bad_paths() {
    let project = tempfile::tempdir().unwrap();
    let dir = project.path();
    fs::create_dir_all(dir.join("a/b")).unwrap();
    fs::create_dir_all(dir.join("a/c")).unwrap();
    let rel_lib = Path::new("a/b/lib.rs");
    let rel_sub = Path::new("a/c/sub.rs");
    fs::write(dir.join(rel_lib), b"pub mod sub;\n").unwrap();
    fs::write(dir.join(rel_sub), b"pub fn helper() -> u64 { 1 }\n").unwrap();
    let spec = dir.join("Spec.lean");
    let proof = dir.join("Proof.lean");
    fs::write(&spec, b"-- spec\n").unwrap();
    fs::write(&proof, b"-- proof\n").unwrap();

    // Multi-dir relative paths strip common prefix `a/` and deduplicate copies.
    let evidence = dir.join("evidence");
    let mut stage_cmd = rustc_cmd(dir, rel_lib, &spec, &proof);
    stage_cmd
        .args(["--source-file", "a/c/sub.rs", "--source-file", "a/b/lib.rs"])
        .args(["--source-file", "./a/c/sub.rs", "--artifacts"])
        .arg(&evidence);
    assert_json_status(stage_cmd, 2, "tool_failed", "capture-tool", "");
    let req: serde_json::Value =
        serde_json::from_slice(&fs::read(evidence.join("request.json")).unwrap()).unwrap();
    assert_eq!(req["compilation"]["crate_root"], "b/lib.rs", "{req}");
    assert_eq!(
        req["compilation"]["source_files"],
        serde_json::json!(["b/lib.rs", "c/sub.rs"]),
        "{req}"
    );
    assert_eq!(fs::read(evidence.join("rust/b/lib.rs")).unwrap(), b"pub mod sub;\n");
    assert_eq!(
        fs::read(evidence.join("rust/c/sub.rs")).unwrap(),
        b"pub fn helper() -> u64 { 1 }\n"
    );

    // Mixing relative crate_root and absolute --source-file fails closed.
    let mut mix_cmd = rustc_cmd(dir, rel_lib, &spec, &proof);
    mix_cmd.arg("--source-file").arg(dir.join(rel_sub));
    assert_json_status(
        mix_cmd,
        1,
        "unsupported",
        "inputs",
        "cannot mix relative and absolute Rust source paths",
    );

    // Reject parent traversal (`..`), missing files, and directory inputs.
    for bad_root in ["../lib.rs", "a/b/../../lib.rs"] {
        let cmd = rustc_cmd(dir, Path::new(bad_root), &spec, &proof);
        assert_json_status(cmd, 1, "unsupported", "inputs", "..");
    }
    assert_json_status(
        rustc_cmd(dir, Path::new("missing.rs"), &spec, &proof),
        2,
        "tool_failed",
        "inputs",
        "missing.rs",
    );
    assert_json_status(
        rustc_cmd(dir, Path::new("a/b"), &spec, &proof),
        1,
        "unsupported",
        "inputs",
        "expected a regular file",
    );
    let mut dir_src = rustc_cmd(dir, rel_lib, &spec, &proof);
    dir_src.args(["--source-file", "a/c"]);
    assert_json_status(dir_src, 1, "unsupported", "inputs", "expected a regular file");
}

#[test]
fn prepare_rustc_request_validates_sorts_and_derives_modules() {
    let project = tempfile::tempdir().unwrap();
    let dir = project.path();
    let (lib, spec, proof) = write_minimal_fixture(dir);
    let aux = dir.join("Aux.lean");
    fs::write(&aux, b"-- aux\n").unwrap();
    let lean_dir = dir.join("lean-dir");
    fs::create_dir(&lean_dir).unwrap();

    // Toolchain-reserved module prefixes must fail closed in phase `proof`.
    for reserved in ["Anneal", "Anneal.Helper", "Captured", "Expected", "Init.Bad", "Lean.Bad"] {
        let mut cmd = rustc_raw_cmd(dir, &lib);
        cmd.arg("--spec-file")
            .arg(format!("{reserved}={}", spec.display()))
            .arg("--proof-file")
            .arg(format!("Proof={}", proof.display()))
            .args(["--spec-decl", &format!("{reserved}:Mod.specs")]);
        assert_json_status(
            cmd,
            1,
            "unsupported",
            "proof",
            "invalid, duplicate or reserved proof module",
        );
    }

    // Duplicate module names (within --spec-file and across spec/proof) fail.
    let mut dup_spec = rustc_cmd(dir, &lib, &spec, &proof);
    dup_spec.arg("--spec-file").arg(format!("Spec={}", aux.display()));
    assert_clap_err(dup_spec, "duplicate Lean module");
    let mut cross_dup = rustc_cmd(dir, &lib, &spec, &proof);
    cross_dup.arg("--proof-file").arg(format!("Spec={}", aux.display()));
    assert_clap_err(cross_dup, "duplicate Lean module");

    // Missing or directory Lean files fail closed in phase `proof`.
    let missing_lean = dir.join("missing.lean");
    for (bad_lean, code, status) in
        [(&missing_lean, 2, "tool_failed"), (&lean_dir, 1, "unsupported")]
    {
        let mut bad_spec = rustc_cmd(dir, &lib, &spec, &proof);
        bad_spec.arg("--spec-file").arg(format!("Extra={}", bad_lean.display()));
        assert_json_status(bad_spec, code, status, "proof", "");
        let mut bad_proof = rustc_cmd(dir, &lib, &spec, &proof);
        bad_proof.arg("--proof-file").arg(format!("Extra={}", bad_lean.display()));
        assert_json_status(bad_proof, code, status, "proof", "");
    }

    // Implicit `module_of` derivation without `Module:` prefix and sorted JSON.
    let evidence = dir.join("derived-ev");
    let mut derived = rustc_raw_cmd(dir, &lib);
    derived
        .arg("--proof-file")
        .arg(format!("My.Proof={}", proof.display()))
        .arg("--spec-file")
        .arg(format!("My.Spec={}", spec.display()))
        .arg("--proof-file")
        .arg(format!("A.Aux={}", aux.display()))
        .args(["--spec-decl", "My.Spec.specs", "--theorem", "My.Proof.verify", "--artifacts"])
        .arg(&evidence);
    assert_json_status(derived, 2, "tool_failed", "capture-tool", "");
    let req: serde_json::Value =
        serde_json::from_slice(&fs::read(evidence.join("request.json")).unwrap()).unwrap();
    assert_eq!(req["proof"]["specification"], "My.Spec.specs", "{req}");
    assert_eq!(req["proof"]["theorem"], "My.Proof.verify", "{req}");
    assert!(req["proof"]["specification_module"].is_null(), "{req}");
    assert!(req["proof"]["theorem_module"].is_null(), "{req}");
    assert_eq!(
        req["proof"]["sources"],
        serde_json::json!([
            {"module": "A.Aux", "path": "A/Aux.lean", "role": "proof"},
            {"module": "My.Proof", "path": "My/Proof.lean", "role": "proof"},
            {"module": "My.Spec", "path": "My/Spec.lean", "role": "specification"},
        ]),
        "{req}"
    );

    // Implicit `module_of` role mismatch and unknown module fail closed.
    for (spec_decl, thm_decl) in
        [("My.Proof.specs", "My.Proof.verify"), ("My.Spec.specs", "Missing.Mod.verify")]
    {
        let mut bad_role = rustc_raw_cmd(dir, &lib);
        bad_role
            .arg("--spec-file")
            .arg(format!("My.Spec={}", spec.display()))
            .arg("--proof-file")
            .arg(format!("My.Proof={}", proof.display()))
            .args(["--spec-decl", spec_decl, "--theorem", thm_decl]);
        assert_json_status(bad_role, 1, "unsupported", "proof", "declared source roles");
    }
}

#[test]
fn rustc_cli_rejects_malformed_args_and_propagates_request_fields() {
    let project = tempfile::tempdir().unwrap();
    let dir = project.path();
    let (lib, spec, proof) = write_minimal_fixture(dir);

    for (bad_arg, needle) in [
        ("Spec", "expected <MOD>=<PATH>"),
        ("=Spec.lean", "invalid Lean module identifier"),
        ("Spec=", "missing file path"),
        ("123Bad=Spec.lean", "invalid Lean module identifier"),
        ("Bad..Mod=Spec.lean", "invalid Lean module identifier"),
    ] {
        let mut bad_spec = rustc_cmd(dir, &lib, &spec, &proof);
        bad_spec.args(["--spec-file", bad_arg]);
        assert_clap_err(bad_spec, needle);
        let mut bad_proof = rustc_cmd(dir, &lib, &spec, &proof);
        bad_proof.args(["--proof-file", bad_arg]);
        assert_clap_err(bad_proof, needle);
    }

    for (flag, val) in [("--spec-decl", "Bare"), ("--theorem", "Bare")] {
        let mut cmd = rustc_cmd(dir, &lib, &spec, &proof);
        cmd.args([flag, val]);
        assert_clap_err(cmd, "qualified Lean declaration");
    }

    for (bad_env, needle) in [("NOEQUALS", "KEY=VALUE"), ("=val", "must not be empty")] {
        let mut cmd = rustc_cmd(dir, &lib, &spec, &proof);
        cmd.args(["--env", bad_env]);
        assert_clap_err(cmd, needle);
    }

    for bad_inst in ["not-json", r#"{"path":"f","args":[],"extra":1}"#] {
        let mut cmd = rustc_cmd(dir, &lib, &spec, &proof);
        cmd.args(["--instantiate", bad_inst]);
        assert_clap_err(cmd, "--instantiate");
    }

    // Selected-unit flags and `--env KEY=a=b` propagate into `request.json`.
    let sel_ev = dir.join("selected-ev");
    let mut sel_cmd = rustc_cmd(dir, &lib, &spec, &proof);
    sel_cmd
        .args(["--edition", "2021", "--target", "aarch64-unknown-linux-gnu"])
        .args(["--crate-type", "bin", "--panic", "abort", "--overflow-checks"])
        .args(["--cfg", r#"feature="x""#, "--env", "KEY=a=b"])
        .args(["--instantiate", r#"{"path":"f","args":["u32"]}"#, "--select", "g"])
        .arg("--artifacts")
        .arg(&sel_ev);
    assert_json_status(sel_cmd, 2, "tool_failed", "capture-tool", "");
    let sel_req: serde_json::Value =
        serde_json::from_slice(&fs::read(sel_ev.join("request.json")).unwrap()).unwrap();
    assert_eq!(sel_req["compilation"]["edition"], "2021");
    assert_eq!(sel_req["compilation"]["target"], "aarch64-unknown-linux-gnu");
    assert_eq!(sel_req["compilation"]["crate_type"], "bin");
    assert_eq!(sel_req["compilation"]["panic"], "abort");
    assert_eq!(sel_req["compilation"]["overflow_checks"], true);
    assert_eq!(sel_req["compilation"]["cfg"], serde_json::json!([r#"feature="x""#]));
    assert_eq!(sel_req["compilation"]["env"], serde_json::json!({"KEY": "a=b"}));
    assert_eq!(sel_req["scope"]["kind"], "selected_unit");
    assert_eq!(sel_req["scope"]["roots"], serde_json::json!(["g"]));
    assert_eq!(
        sel_req["scope"]["instantiations"],
        serde_json::json!([{"path": "f", "args": ["u32"]}])
    );

    // `--exclude-trait` sets crate scope without `--select`/`--instantiate`.
    let crate_ev = dir.join("crate-ev");
    let mut crate_cmd = rustc_cmd(dir, &lib, &spec, &proof);
    crate_cmd.args(["--exclude-trait", "core::fmt::Debug"]).arg("--artifacts").arg(&crate_ev);
    assert_json_status(crate_cmd, 2, "tool_failed", "capture-tool", "");
    let crate_req: serde_json::Value =
        serde_json::from_slice(&fs::read(crate_ev.join("request.json")).unwrap()).unwrap();
    assert_eq!(crate_req["scope"]["kind"], "crate");
    assert_eq!(crate_req["scope"]["excluded_traits"], serde_json::json!(["core::fmt::Debug"]));
}

#[test]
fn rustc_mode_json_output_is_deterministic_across_color_envs() {
    let project = tempfile::tempdir().unwrap();
    let dir = project.path();
    let (lib, spec, proof) = write_minimal_fixture(dir);

    let mut baseline = None;
    for envs in [
        vec![],
        vec![("CARGO_TERM_COLOR", "always"), ("CLICOLOR_FORCE", "1")],
        vec![("NO_COLOR", "1")],
    ] {
        let mut ok_stage = rustc_cmd(dir, &lib, &spec, &proof);
        let mut bad_input = rustc_cmd(dir, Path::new("../lib.rs"), &spec, &proof);
        for (k, v) in &envs {
            ok_stage.env(k, v);
            bad_input.env(k, v);
        }
        let ok_out = ok_stage.output().unwrap();
        let bad_out = bad_input.output().unwrap();
        assert_result(&ok_out, 2, "", "");
        assert_result(&bad_out, 1, "", "");
        for bytes in [&ok_out.stdout, &ok_out.stderr, &bad_out.stdout, &bad_out.stderr] {
            assert!(!bytes.contains(&0x1b), "unexpected ANSI escape for {envs:?}");
        }
        assert!(ok_out.stderr.is_empty() && bad_out.stderr.is_empty(), "{envs:?}");
        let tuple = (ok_out.stdout, bad_out.stdout);
        if let Some(ref prev) = baseline {
            assert_eq!(&tuple, prev, "JSON output drifted under color envs {envs:?}");
        } else {
            baseline = Some(tuple);
        }
    }
}
