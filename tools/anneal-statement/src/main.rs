// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI entry point for `anneal-statement`.

use std::{env, fs, path::PathBuf, process::ExitCode};

use anneal_statement::{
    RenderInputs, VerificationStatement, build_statement, diff_receipt_inputs,
    diff_statements_unverified, read_regular_string, render_diff_json, render_diff_markdown,
    render_statement_json, render_statement_markdown,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OutputFormat {
    Markdown,
    Json,
}

const USAGE: &str = "\
Usage:
  anneal-statement --receipt <path> [OPTIONS]
  anneal-statement --diff --base-statement <path> --head-statement <path> [OPTIONS]
  anneal-statement --diff --base-receipt <path> --head-receipt <path> [OPTIONS]

Render options (single-statement mode; rejected with `--diff`):
  --receipt <path>            Receipt Schema v3 JSON file (required)
  --inspect-json <path>       Pre-validated `cargo anneal inspect --format=json` output
  --artifacts-dir <dir>       Retained artifacts dir passed to `inspect --verify-artifacts`
  --source-root <dir>         Package root containing Cargo.toml (receipt sources[] are relative to it)
  --spec-closure <path>       Path to `spec-surface.golden.json`
  --spec-lean <path>          Path to `Spec.lean`
  --capture-json <path>       Path to `capture.json`
  --root-manifest <path>      Path to `trusted/root-manifest.sha256` (sidecar-unbound)
  --profile-card <path>       Path to an external semantics profile card (sidecar-unbound)

Diff options (`--diff`; rejected without `--diff`):
  --base-statement <path>     Base `anneal-verification-statement/1` JSON file
  --head-statement <path>     Head `anneal-verification-statement/1` JSON file
  --base-receipt <path>       Base Receipt v3 JSON file
  --head-receipt <path>       Head Receipt v3 JSON file
  --base-inspect-json <p>     Pre-validated inspect JSON for base receipt
  --head-inspect-json <p>     Pre-validated inspect JSON for head receipt
  --base-artifacts-dir <dir>  Retained artifacts dir for base receipt
  --head-artifacts-dir <dir>  Retained artifacts dir for head receipt
  --base-source-root <dir>    Source root for base receipt
  --head-source-root <dir>    Source root for head receipt
  --base-spec-closure <p>     `spec-surface.golden.json` for base receipt
  --head-spec-closure <p>     `spec-surface.golden.json` for head receipt
  --base-spec-lean <p>        `Spec.lean` for base receipt
  --head-spec-lean <p>        `Spec.lean` for head receipt
  --base-capture-json <p>     `capture.json` for base receipt
  --head-capture-json <p>     `capture.json` for head receipt
  --base-root-manifest <p>    `trusted/root-manifest.sha256` for base receipt
  --head-root-manifest <p>    `trusted/root-manifest.sha256` for head receipt
  --base-profile-card <p>     External profile card Markdown for base receipt
  --head-profile-card <p>     External profile card Markdown for head receipt
  --no-regressions            Exit with status 1 if `has_regressions` is true (live receipt-diff only)

Common options:
  --cargo-anneal <bin>        Path to `cargo-anneal` binary (default: `cargo-anneal` on PATH)
  --format <markdown|json>    Output format (default: markdown)
  --output <path>             Write output to file instead of stdout
  -h, --help                  Show this help text
";

fn next_arg(args: &[String], idx: &mut usize, flag: &str) -> Result<String, String> {
    *idx += 1;
    args.get(*idx).cloned().ok_or_else(|| format!("missing value for `{flag}`"))
}

fn run(args: &[String]) -> Result<(String, bool), String> {
    if args.is_empty() || args.iter().any(|a| a == "-h" || a == "--help") {
        return Ok((USAGE.to_owned(), false));
    }

    let mut diff_mode = false;
    let mut no_regressions = false;
    let mut format = OutputFormat::Markdown;
    let mut output_path: Option<PathBuf> = None;
    let mut cargo_anneal_bin: Option<PathBuf> = None;

    // Single-statement mode flags.
    let mut receipt_path: Option<PathBuf> = None;
    let mut inspect_json_path: Option<PathBuf> = None;
    let mut artifacts_dir: Option<PathBuf> = None;
    let mut source_root: Option<PathBuf> = None;
    let mut spec_closure_path: Option<PathBuf> = None;
    let mut spec_lean_path: Option<PathBuf> = None;
    let mut capture_json_path: Option<PathBuf> = None;
    let mut root_manifest_path: Option<PathBuf> = None;
    let mut profile_card_path: Option<PathBuf> = None;
    let mut render_only_flags: Vec<&'static str> = Vec::new();

    // Diff mode flags.
    let mut base_statement: Option<PathBuf> = None;
    let mut head_statement: Option<PathBuf> = None;
    let mut base_receipt: Option<PathBuf> = None;
    let mut head_receipt: Option<PathBuf> = None;
    let mut base_inspect_json: Option<PathBuf> = None;
    let mut head_inspect_json: Option<PathBuf> = None;
    let mut base_artifacts_dir: Option<PathBuf> = None;
    let mut head_artifacts_dir: Option<PathBuf> = None;
    let mut base_source_root: Option<PathBuf> = None;
    let mut head_source_root: Option<PathBuf> = None;
    let mut base_spec_closure: Option<PathBuf> = None;
    let mut head_spec_closure: Option<PathBuf> = None;
    let mut base_spec_lean: Option<PathBuf> = None;
    let mut head_spec_lean: Option<PathBuf> = None;
    let mut base_capture_json: Option<PathBuf> = None;
    let mut head_capture_json: Option<PathBuf> = None;
    let mut base_root_manifest: Option<PathBuf> = None;
    let mut head_root_manifest: Option<PathBuf> = None;
    let mut base_profile_card: Option<PathBuf> = None;
    let mut head_profile_card: Option<PathBuf> = None;
    let mut diff_only_flags: Vec<&'static str> = Vec::new();
    let mut receipt_diff_only_flags: Vec<&'static str> = Vec::new();

    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        match arg {
            "--diff" => diff_mode = true,
            "--no-regressions" => {
                diff_only_flags.push("--no-regressions");
                no_regressions = true;
            }
            "--format" => {
                let v = next_arg(args, &mut i, "--format")?;
                format = match v.as_str() {
                    "markdown" | "md" => OutputFormat::Markdown,
                    "json" => OutputFormat::Json,
                    other => return Err(format!("unsupported --format `{other}`")),
                };
            }
            "--output" => output_path = Some(PathBuf::from(next_arg(args, &mut i, "--output")?)),
            "--cargo-anneal" => {
                cargo_anneal_bin = Some(PathBuf::from(next_arg(args, &mut i, "--cargo-anneal")?))
            }
            "--receipt" => {
                render_only_flags.push("--receipt");
                receipt_path = Some(PathBuf::from(next_arg(args, &mut i, "--receipt")?));
            }
            "--inspect-json" => {
                render_only_flags.push("--inspect-json");
                inspect_json_path = Some(PathBuf::from(next_arg(args, &mut i, "--inspect-json")?));
            }
            "--artifacts-dir" => {
                render_only_flags.push("--artifacts-dir");
                artifacts_dir = Some(PathBuf::from(next_arg(args, &mut i, "--artifacts-dir")?));
            }
            "--source-root" => {
                render_only_flags.push("--source-root");
                source_root = Some(PathBuf::from(next_arg(args, &mut i, "--source-root")?));
            }
            "--spec-closure" => {
                render_only_flags.push("--spec-closure");
                spec_closure_path = Some(PathBuf::from(next_arg(args, &mut i, "--spec-closure")?));
            }
            "--spec-lean" => {
                render_only_flags.push("--spec-lean");
                spec_lean_path = Some(PathBuf::from(next_arg(args, &mut i, "--spec-lean")?));
            }
            "--capture-json" => {
                render_only_flags.push("--capture-json");
                capture_json_path = Some(PathBuf::from(next_arg(args, &mut i, "--capture-json")?));
            }
            "--root-manifest" => {
                render_only_flags.push("--root-manifest");
                root_manifest_path =
                    Some(PathBuf::from(next_arg(args, &mut i, "--root-manifest")?));
            }
            "--profile-card" => {
                render_only_flags.push("--profile-card");
                profile_card_path = Some(PathBuf::from(next_arg(args, &mut i, "--profile-card")?));
            }
            "--base-statement" => {
                diff_only_flags.push("--base-statement");
                base_statement = Some(PathBuf::from(next_arg(args, &mut i, "--base-statement")?));
            }
            "--head-statement" => {
                diff_only_flags.push("--head-statement");
                head_statement = Some(PathBuf::from(next_arg(args, &mut i, "--head-statement")?));
            }
            "--base-receipt" => {
                diff_only_flags.push("--base-receipt");
                base_receipt = Some(PathBuf::from(next_arg(args, &mut i, "--base-receipt")?));
            }
            "--head-receipt" => {
                diff_only_flags.push("--head-receipt");
                head_receipt = Some(PathBuf::from(next_arg(args, &mut i, "--head-receipt")?));
            }
            "--base-inspect-json" => {
                diff_only_flags.push("--base-inspect-json");
                receipt_diff_only_flags.push("--base-inspect-json");
                base_inspect_json =
                    Some(PathBuf::from(next_arg(args, &mut i, "--base-inspect-json")?));
            }
            "--head-inspect-json" => {
                diff_only_flags.push("--head-inspect-json");
                receipt_diff_only_flags.push("--head-inspect-json");
                head_inspect_json =
                    Some(PathBuf::from(next_arg(args, &mut i, "--head-inspect-json")?));
            }
            "--base-artifacts-dir" => {
                diff_only_flags.push("--base-artifacts-dir");
                receipt_diff_only_flags.push("--base-artifacts-dir");
                base_artifacts_dir =
                    Some(PathBuf::from(next_arg(args, &mut i, "--base-artifacts-dir")?));
            }
            "--head-artifacts-dir" => {
                diff_only_flags.push("--head-artifacts-dir");
                receipt_diff_only_flags.push("--head-artifacts-dir");
                head_artifacts_dir =
                    Some(PathBuf::from(next_arg(args, &mut i, "--head-artifacts-dir")?));
            }
            "--base-source-root" => {
                diff_only_flags.push("--base-source-root");
                receipt_diff_only_flags.push("--base-source-root");
                base_source_root =
                    Some(PathBuf::from(next_arg(args, &mut i, "--base-source-root")?));
            }
            "--head-source-root" => {
                diff_only_flags.push("--head-source-root");
                receipt_diff_only_flags.push("--head-source-root");
                head_source_root =
                    Some(PathBuf::from(next_arg(args, &mut i, "--head-source-root")?));
            }
            "--base-spec-closure" => {
                diff_only_flags.push("--base-spec-closure");
                receipt_diff_only_flags.push("--base-spec-closure");
                base_spec_closure =
                    Some(PathBuf::from(next_arg(args, &mut i, "--base-spec-closure")?));
            }
            "--head-spec-closure" => {
                diff_only_flags.push("--head-spec-closure");
                receipt_diff_only_flags.push("--head-spec-closure");
                head_spec_closure =
                    Some(PathBuf::from(next_arg(args, &mut i, "--head-spec-closure")?));
            }
            "--base-spec-lean" => {
                diff_only_flags.push("--base-spec-lean");
                receipt_diff_only_flags.push("--base-spec-lean");
                base_spec_lean = Some(PathBuf::from(next_arg(args, &mut i, "--base-spec-lean")?));
            }
            "--head-spec-lean" => {
                diff_only_flags.push("--head-spec-lean");
                receipt_diff_only_flags.push("--head-spec-lean");
                head_spec_lean = Some(PathBuf::from(next_arg(args, &mut i, "--head-spec-lean")?));
            }
            "--base-capture-json" => {
                diff_only_flags.push("--base-capture-json");
                receipt_diff_only_flags.push("--base-capture-json");
                base_capture_json =
                    Some(PathBuf::from(next_arg(args, &mut i, "--base-capture-json")?));
            }
            "--head-capture-json" => {
                diff_only_flags.push("--head-capture-json");
                receipt_diff_only_flags.push("--head-capture-json");
                head_capture_json =
                    Some(PathBuf::from(next_arg(args, &mut i, "--head-capture-json")?));
            }
            "--base-root-manifest" => {
                diff_only_flags.push("--base-root-manifest");
                receipt_diff_only_flags.push("--base-root-manifest");
                base_root_manifest =
                    Some(PathBuf::from(next_arg(args, &mut i, "--base-root-manifest")?));
            }
            "--head-root-manifest" => {
                diff_only_flags.push("--head-root-manifest");
                receipt_diff_only_flags.push("--head-root-manifest");
                head_root_manifest =
                    Some(PathBuf::from(next_arg(args, &mut i, "--head-root-manifest")?));
            }
            "--base-profile-card" => {
                diff_only_flags.push("--base-profile-card");
                receipt_diff_only_flags.push("--base-profile-card");
                base_profile_card =
                    Some(PathBuf::from(next_arg(args, &mut i, "--base-profile-card")?));
            }
            "--head-profile-card" => {
                diff_only_flags.push("--head-profile-card");
                receipt_diff_only_flags.push("--head-profile-card");
                head_profile_card =
                    Some(PathBuf::from(next_arg(args, &mut i, "--head-profile-card")?));
            }
            other => return Err(format!("unrecognized argument `{other}`")),
        }
        i += 1;
    }

    let (rendered, failed_gate) = if diff_mode {
        if !render_only_flags.is_empty() {
            return Err(format!(
                "render-only flag(s) are not allowed with `--diff` (use `--base-*` / `--head-*` instead): {}",
                render_only_flags.join(", ")
            ));
        }
        let diff = match (base_statement, head_statement, base_receipt, head_receipt) {
            (Some(bp), Some(hp), None, None) => {
                if !receipt_diff_only_flags.is_empty() || cargo_anneal_bin.is_some() {
                    let mut bad = receipt_diff_only_flags;
                    if cargo_anneal_bin.is_some() {
                        bad.push("--cargo-anneal");
                    }
                    return Err(format!(
                        "receipt-diff flag(s) are not allowed with `--base-statement`/`--head-statement`: {}",
                        bad.join(", ")
                    ));
                }
                let b_txt = read_regular_string(&bp, "base statement")?;
                let h_txt = read_regular_string(&hp, "head statement")?;
                let b: VerificationStatement = serde_json::from_str(&b_txt)
                    .map_err(|e| format!("invalid base statement JSON: {e}"))?;
                b.validate().map_err(|e| format!("invalid base statement: {e}"))?;
                let h: VerificationStatement = serde_json::from_str(&h_txt)
                    .map_err(|e| format!("invalid head statement JSON: {e}"))?;
                h.validate().map_err(|e| format!("invalid head statement: {e}"))?;
                diff_statements_unverified(&b, &h)
            }
            (None, None, Some(br), Some(hr)) => {
                let base_inputs = RenderInputs {
                    receipt_path: br,
                    inspect_json_path: base_inspect_json,
                    cargo_anneal_bin: cargo_anneal_bin.clone(),
                    artifacts_dir: base_artifacts_dir,
                    source_root: base_source_root,
                    spec_closure_path: base_spec_closure,
                    spec_lean_path: base_spec_lean,
                    capture_json_path: base_capture_json,
                    root_manifest_path: base_root_manifest,
                    profile_card_path: base_profile_card,
                };
                let head_inputs = RenderInputs {
                    receipt_path: hr,
                    inspect_json_path: head_inspect_json,
                    cargo_anneal_bin,
                    artifacts_dir: head_artifacts_dir,
                    source_root: head_source_root,
                    spec_closure_path: head_spec_closure,
                    spec_lean_path: head_spec_lean,
                    capture_json_path: head_capture_json,
                    root_manifest_path: head_root_manifest,
                    profile_card_path: head_profile_card,
                };
                diff_receipt_inputs(&base_inputs, &head_inputs)?
            }
            _ => {
                return Err(
                    "`--diff` requires either (`--base-statement` + `--head-statement`) or (`--base-receipt` + `--head-receipt`)"
                        .into(),
                );
            }
        };
        if no_regressions && !diff.verified_from_receipts {
            return Err(
                "`--no-regressions` requires live receipt-diff mode (`--base-receipt` + `--head-receipt` without `--*-inspect-json`) so trusted `cargo anneal inspect --diff` Tier-A checks run"
                    .into(),
            );
        }
        let failed_gate = no_regressions && diff.has_regressions;
        let out = match format {
            OutputFormat::Markdown => render_diff_markdown(&diff),
            OutputFormat::Json => render_diff_json(&diff)?,
        };
        (out, failed_gate)
    } else {
        if !diff_only_flags.is_empty() {
            return Err(format!(
                "diff-only flag(s) require `--diff`: {}",
                diff_only_flags.join(", ")
            ));
        }
        let receipt_path =
            receipt_path.ok_or("missing required `--receipt <path>` (or pass `--diff`)")?;
        let inputs = RenderInputs {
            receipt_path,
            inspect_json_path,
            cargo_anneal_bin,
            artifacts_dir,
            source_root,
            spec_closure_path,
            spec_lean_path,
            capture_json_path,
            root_manifest_path,
            profile_card_path,
        };
        let stmt = build_statement(&inputs)?;
        let out = match format {
            OutputFormat::Markdown => render_statement_markdown(&stmt),
            OutputFormat::Json => render_statement_json(&stmt)?,
        };
        (out, false)
    };

    if let Some(out_path) = output_path {
        fs::write(&out_path, &rendered)
            .map_err(|e| format!("failed to write `{}`: {e}", out_path.display()))?;
        return Ok((String::new(), failed_gate));
    }
    Ok((rendered, failed_gate))
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match run(&args) {
        Ok((out, failed_gate)) => {
            if !out.is_empty() {
                print!("{out}");
            }
            if failed_gate { ExitCode::from(1) } else { ExitCode::SUCCESS }
        }
        Err(err) => {
            eprintln!("error: {err}");
            ExitCode::from(1)
        }
    }
}
