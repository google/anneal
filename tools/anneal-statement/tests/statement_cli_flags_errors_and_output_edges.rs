// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for the `anneal-statement` CLI binary covering flag
//! parsing errors, mutual-exclusion gates, `--format`/`--output` emission,
//! statement integrity validation, and `--no-regressions` enforcement.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{
    STATEMENT_DIFF_SCHEMA, STATEMENT_SCHEMA, VerificationStatement, sha256::sha256_hex,
};
use serde_json::{Value, json};

const BIN: &str = env!("CARGO_BIN_EXE_anneal-statement");
static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let name = format!("anneal-stmt-cli-{tag}-{}-{id}", std::process::id());
        let dir = std::env::temp_dir().canonicalize().expect("temp_dir").join(name);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_cli(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("spawn anneal-statement")
}

fn assert_cli_err(args: &[&str], expected_sub: &str) {
    let out = run_cli(args);
    assert_eq!(out.status.code(), Some(1), "expected exit 1 for {args:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(expected_sub),
        "stderr `{stderr}` missing `{expected_sub}` for {args:?}"
    );
}

#[cfg(unix)]
fn write_stub_bin(path: &Path, script: &str) {
    let args = ["-c", "printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"", "--", script];
    assert!(Command::new("/bin/sh").args(args).arg(path).status().unwrap().success());
}

fn fixture_pair() -> (Value, Value) {
    let r = serde_json::from_str(include_str!("fixtures/zerocopy_split_at/receipt.json")).unwrap();
    let i = serde_json::from_str(include_str!("fixtures/zerocopy_split_at/inspect.json")).unwrap();
    (r, i)
}

fn write_pair(dir: &Path, tag: &str, raw: &Value, mut insp: Value) -> (PathBuf, PathBuf) {
    let bytes = serde_json::to_vec_pretty(raw).unwrap();
    insp.as_object_mut().unwrap().insert("receipt_sha256".into(), json!(sha256_hex(&bytes)));
    let (rp, ip) = (dir.join(format!("{tag}_r.json")), dir.join(format!("{tag}_i.json")));
    fs::write(&rp, bytes).unwrap();
    fs::write(&ip, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();
    (rp, ip)
}

const SHARED_SUFFIXES: &[&str] = &[
    "receipt",
    "inspect-json",
    "artifacts-dir",
    "source-root",
    "spec-closure",
    "spec-lean",
    "capture-json",
    "root-manifest",
    "profile-card",
];

fn render_only_flags() -> Vec<String> {
    SHARED_SUFFIXES.iter().map(|s| format!("--{s}")).collect()
}

fn diff_only_value_flags() -> Vec<String> {
    std::iter::once("statement")
        .chain(SHARED_SUFFIXES.iter().copied())
        .flat_map(|s| [format!("--base-{s}"), format!("--head-{s}")])
        .collect()
}

fn run_with_base(base: &[&str], extra: &[&str]) -> Output {
    let mut args = base.to_vec();
    args.extend_from_slice(extra);
    run_cli(&args)
}

#[test]
fn cli_help_empty_and_flag_syntax_errors() {
    for args in [&[][..], &["-h"], &["--help"]] {
        let out = run_cli(args);
        assert!(out.status.success(), "help failed for {args:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("Usage:"));
        assert!(stdout.contains("anneal-statement --receipt <path>"));
    }

    let mut value_flags: Vec<String> =
        ["--format", "--output", "--cargo-anneal"].into_iter().map(str::to_owned).collect();
    value_flags.extend(render_only_flags());
    value_flags.extend(diff_only_value_flags());
    for flag in &value_flags {
        assert_cli_err(&[flag], &format!("missing value for `{flag}`"));
    }

    assert_cli_err(&["--no-such-flag"], "unrecognized argument `--no-such-flag`");
    assert_cli_err(&["--format", "xml"], "unsupported --format `xml`");
}

#[test]
fn cli_mode_mutual_exclusion_and_required_input_gates() {
    assert_cli_err(&["--format", "json"], "missing required `--receipt <path>` (or pass `--diff`)");
    assert_cli_err(&["--no-regressions"], "diff-only flag(s) require `--diff`: --no-regressions");

    for flag in diff_only_value_flags() {
        assert_cli_err(&[&flag, "dummy"], &format!("diff-only flag(s) require `--diff`: {flag}"));
    }

    for flag in render_only_flags() {
        let msg = format!(
            "render-only flag(s) are not allowed with `--diff` \
             (use `--base-*` / `--head-*` instead): {flag}"
        );
        assert_cli_err(&["--diff", &flag, "dummy"], &msg);
    }

    for incomplete in [
        &["--diff"][..],
        &["--diff", "--base-statement", "a"],
        &["--diff", "--base-statement", "a", "--head-receipt", "b"],
        &["--diff", "--base-receipt", "a", "--head-statement", "b"],
    ] {
        assert_cli_err(incomplete, "`--diff` requires either");
    }

    for bad in [
        ["--base-statement", "a", "--head-statement", "b", "--base-inspect-json", "c"],
        ["--base-statement", "a", "--head-statement", "b", "--head-artifacts-dir", "c"],
        ["--base-statement", "a", "--head-statement", "b", "--cargo-anneal", "c"],
    ] {
        let mut args = vec!["--diff"];
        args.extend(bad);
        assert_cli_err(
            &args,
            "receipt-diff flag(s) are not allowed with `--base-statement`/`--head-statement`",
        );
    }
}

#[test]
fn cli_format_md_markdown_json_and_output_file_edges() {
    let tmp = TempDir::new("fmt");
    let (raw, insp) = fixture_pair();
    let (rp, ip) = write_pair(&tmp.0, "base", &raw, insp);
    let base = ["--receipt", rp.to_str().unwrap(), "--inspect-json", ip.to_str().unwrap()];

    let out_md = tmp.0.join("stmt.md");
    let res_md = run_with_base(&base, &["--format", "md", "--output", out_md.to_str().unwrap()]);
    assert!(res_md.status.success());
    assert!(res_md.stdout.is_empty(), "expected empty stdout with --output");
    let md_written = fs::read_to_string(&out_md).unwrap();
    assert!(md_written.contains("# Anneal Verification Statement"));
    assert!(md_written.contains("zerocopy"));

    let res_markdown = run_with_base(&base, &["--format", "markdown"]);
    assert!(res_markdown.status.success());
    assert_eq!(String::from_utf8(res_markdown.stdout).unwrap(), md_written);

    let out_json = tmp.0.join("stmt.json");
    let out_j = out_json.to_str().unwrap();
    let res_json = run_with_base(&base, &["--format", "json", "--output", out_j]);
    assert!(res_json.status.success());
    assert!(res_json.stdout.is_empty());
    let stmt: VerificationStatement =
        serde_json::from_str(&fs::read_to_string(&out_json).unwrap()).unwrap();
    assert_eq!(stmt.schema, STATEMENT_SCHEMA);
    stmt.validate().expect("CLI JSON output validates cleanly");

    let bad_out = tmp.0.join("missing_parent").join("stmt.md");
    assert_cli_err(
        &[base[0], base[1], base[2], base[3], "--output", bad_out.to_str().unwrap()],
        "failed to write",
    );
}

#[test]
fn cli_statement_diff_validation_tamper_and_no_regressions_gates() {
    let tmp = TempDir::new("stmt_diff");
    let (raw, insp) = fixture_pair();
    let (rp, ip) = write_pair(&tmp.0, "base", &raw, insp);
    let (r_str, i_str) = (rp.to_str().unwrap(), ip.to_str().unwrap());
    let stmt_path = tmp.0.join("stmt.json");
    let stmt_str = stmt_path.to_str().unwrap();
    let gen_res = run_cli(&[
        "--receipt",
        r_str,
        "--inspect-json",
        i_str,
        "--format",
        "json",
        "--output",
        stmt_str,
    ]);
    assert!(gen_res.status.success());

    // `--no-regressions` rejected in statement-file and supplied-inspect modes.
    assert_cli_err(
        &["--diff", "--base-statement", stmt_str, "--head-statement", stmt_str, "--no-regressions"],
        "`--no-regressions` requires live receipt-diff mode",
    );
    assert_cli_err(
        &[
            "--diff",
            "--base-receipt",
            r_str,
            "--head-receipt",
            r_str,
            "--base-inspect-json",
            i_str,
            "--head-inspect-json",
            i_str,
            "--no-regressions",
        ],
        "`--no-regressions` requires live receipt-diff mode",
    );

    // Malformed JSON and tampered checksums fail fail-closed validation.
    let bad_json = tmp.0.join("malformed.json");
    fs::write(&bad_json, "{not json").unwrap();
    let bad_j = bad_json.to_str().unwrap();
    assert_cli_err(
        &["--diff", "--base-statement", bad_j, "--head-statement", stmt_str],
        "invalid base statement JSON",
    );
    assert_cli_err(
        &["--diff", "--base-statement", stmt_str, "--head-statement", bad_j],
        "invalid head statement JSON",
    );

    let mut tampered: Value =
        serde_json::from_str(&fs::read_to_string(&stmt_path).unwrap()).unwrap();
    tampered["subject"]["crate_name"] = json!("tampered_crate");
    let tampered_path = tmp.0.join("tampered.json");
    fs::write(&tampered_path, serde_json::to_vec_pretty(&tampered).unwrap()).unwrap();
    assert_cli_err(
        &[
            "--diff",
            "--base-statement",
            tampered_path.to_str().unwrap(),
            "--head-statement",
            stmt_str,
        ],
        "invalid base statement: statement_sha256 mismatch",
    );

    let mut bad_schema = tampered;
    bad_schema["schema"] = json!("wrong-schema/99");
    let bad_schema_path = tmp.0.join("bad_schema.json");
    fs::write(&bad_schema_path, serde_json::to_vec_pretty(&bad_schema).unwrap()).unwrap();
    assert_cli_err(
        &[
            "--diff",
            "--base-statement",
            stmt_str,
            "--head-statement",
            bad_schema_path.to_str().unwrap(),
        ],
        "invalid head statement: unsupported statement schema",
    );

    let diff_out = tmp.0.join("diff.json");
    let res_ok = run_with_base(
        &["--diff", "--base-statement", stmt_str, "--head-statement", stmt_str],
        &["--format", "json", "--output", diff_out.to_str().unwrap()],
    );
    assert!(res_ok.status.success());
    assert!(res_ok.stdout.is_empty());
    let diff_val: Value = serde_json::from_str(&fs::read_to_string(&diff_out).unwrap()).unwrap();
    assert_eq!(diff_val["schema"], STATEMENT_DIFF_SCHEMA);
    assert_eq!(diff_val["verified_from_receipts"], false);
}

#[cfg(unix)]
#[test]
fn cli_live_receipt_diff_no_regressions_gate() {
    let tmp = TempDir::new("live_gate");
    let (raw_b, insp_b) = fixture_pair();
    let (raw_h, insp_h) = fixture_pair();
    let (rb, ib) = write_pair(&tmp.0, "b", &raw_b, insp_b);
    let (rh, ih) = write_pair(&tmp.0, "h", &raw_h, insp_h);
    let (b_sha, h_sha) = (sha256_hex(&fs::read(&rb).unwrap()), sha256_hex(&fs::read(&rh).unwrap()));

    let diff_out = tmp.0.join("tier_a_diff.json");
    let write_diff_json = |has_regressions: bool| {
        let changes = if has_regressions {
            json!([{"tier": "tier_a", "field": "taint", "base": "false", "head": "true"}])
        } else {
            json!([])
        };
        let doc = json!({
            "base_receipt_sha256": b_sha,
            "head_receipt_sha256": h_sha,
            "base_invariant_violations": [],
            "head_invariant_violations": [],
            "base_unrecognized_fields": [],
            "head_unrecognized_fields": [],
            "has_regressions": has_regressions,
            "changes": changes,
        });
        fs::write(&diff_out, serde_json::to_vec(&doc).unwrap()).unwrap();
    };

    let bin = tmp.0.join("cargo-anneal");
    let (dp, rp, bp, hp) = (diff_out.display(), rb.display(), ib.display(), ih.display());
    let script = format!(
        "#!/bin/sh\nif [ \"$3\" = --diff ]; then cat \"{dp}\"; exit 0; fi\n\
         [ \"$3\" = \"{rp}\" ] && cat \"{bp}\" || cat \"{hp}\"\nexit 0\n"
    );
    write_stub_bin(&bin, &script);
    let base = [
        "--diff",
        "--base-receipt",
        rb.to_str().unwrap(),
        "--head-receipt",
        rh.to_str().unwrap(),
        "--cargo-anneal",
        bin.to_str().unwrap(),
        "--no-regressions",
    ];

    // Clean live diff passes `--no-regressions` with exit 0.
    write_diff_json(false);
    let clean = run_with_base(&base, &["--format", "json"]);
    assert!(clean.status.success(), "clean live diff failed");
    assert!(clean.stderr.is_empty());
    let clean_val: Value = serde_json::from_slice(&clean.stdout).unwrap();
    assert_eq!(clean_val["verified_from_receipts"], true);
    assert_eq!(clean_val["has_regressions"], false);

    // Regression causes exit 1 while still rendering output cleanly.
    write_diff_json(true);
    let out_md = tmp.0.join("reg_diff.md");
    let reg_file = run_with_base(&base, &["--format", "md", "--output", out_md.to_str().unwrap()]);
    assert_eq!(reg_file.status.code(), Some(1));
    assert!(reg_file.stderr.is_empty());
    assert!(reg_file.stdout.is_empty());
    let md = fs::read_to_string(&out_md).unwrap();
    assert!(md.contains("# Anneal Verification Statement Diff (REGRESSIONS DETECTED)"));

    let reg_stdout = run_with_base(&base, &[]);
    assert_eq!(reg_stdout.status.code(), Some(1));
    assert!(reg_stdout.stderr.is_empty());
    let stdout_txt = String::from_utf8(reg_stdout.stdout).unwrap();
    assert!(stdout_txt.contains("# Anneal Verification Statement Diff (REGRESSIONS DETECTED)"));
}
