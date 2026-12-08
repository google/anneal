// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Provides the standalone CLI entry point (`anneal-audit`) for auditing
//! Anneal's repository trust boundary (`trusted/` vs. `theory/` and
//! `correspondence/`) in CI.

use std::env;
use std::ffi::OsString;
use std::path::{Component, Path, PathBuf};
use std::process::ExitCode;

use clap::Parser;
use clap::error::ErrorKind;

use crate::cargo_boundary::check_cargo_boundary_only;
use crate::{
    AuditScope, Checker, Failure, Json, Pass1Scope, parse_pass1_scope, parse_theory_shard_spec,
};

#[derive(Parser)]
#[command(
    name = "anneal-audit",
    version,
    about = "Repository trusted-boundary and kernel environment auditor for Anneal"
)]
struct Cli {
    /// Path to the pinned `lean` binary (defaults to the installed Anneal
    /// toolchain's `lean`).
    #[arg(long)]
    lean: Option<PathBuf>,

    /// Path to the Anneal repository root (defaults to the workspace root).
    #[arg(long)]
    anneal_root: Option<PathBuf>,

    /// Emit the full JSON audit report instead of a human-readable summary.
    #[arg(long)]
    json: bool,

    /// Require Pass 2 (`vendor/lean-miri/`, `trusted/correspondence/`, and
    /// `correspondence/`) correspondence verification to be present and pass.
    #[arg(long)]
    require_correspondence: bool,

    /// Check only Cargo workspace boundary, `Cargo.lock` provenance,
    /// `trusted/root-manifest.sha256`, and Cargo/toolchain overrides without
    /// invoking Lean.
    #[arg(
        long,
        conflicts_with_all = [
            "lean",
            "require_correspondence",
            "miri_cache_dir",
            "prebuilt_dir",
            "no_olean_cache",
            "pass1_scope",
            "changed_files",
            "pass1_theory_shard",
            "correspondence_only",
        ]
    )]
    cargo_boundary_only: bool,

    /// Select Pass 1 Lean audit scope: `full` (default, audits all
    /// `trusted/lean/` and `theory/` modules) or `trusted-and-canary` (audits
    /// all `trusted/lean/` modules, the pinned `theory/Anneal/` canary cone,
    /// and any directly modified `theory/**/*.lean` modules passed via
    /// `--changed-file`, skipping Pass 2). Still runs full Cargo hygiene and
    /// full Pass 1 syntactic preflight over every `theory/` module.
    #[arg(
        long,
        value_name = "SCOPE",
        conflicts_with_all = [
            "cargo_boundary_only",
            "pass1_theory_shard",
            "correspondence_only",
        ]
    )]
    pass1_scope: Option<String>,

    /// Repeatable directly modified file path (repo-relative or inside
    /// `--anneal-root`) whose `theory/**/*.lean` module and transitive
    /// `theory/` imports must be compiled and kernel-replayed under
    /// `--pass1-scope=trusted-and-canary`. Non-`theory/` paths are ignored.
    #[arg(
        long = "changed-file",
        value_name = "PATH",
        conflicts_with_all = [
            "cargo_boundary_only",
            "pass1_theory_shard",
            "correspondence_only",
        ]
    )]
    changed_files: Vec<PathBuf>,

    /// Audit all `trusted/lean/` modules plus deterministic Pass 1 `theory/`
    /// family shard `<index>/<total>` (`1 <= index <= total`) and skip Pass 2.
    /// Still runs full Cargo hygiene and full Pass 1 syntactic preflight over
    /// every `theory/` module.
    #[arg(
        long,
        value_name = "INDEX/TOTAL",
        conflicts_with_all = [
            "cargo_boundary_only",
            "pass1_scope",
            "changed_files",
            "correspondence_only",
            "require_correspondence",
            "miri_cache_dir",
        ]
    )]
    pass1_theory_shard: Option<String>,

    /// Run Pass 2 correspondence verification alongside all `trusted/lean/`
    /// modules and only the Pass 1 `theory/` transitive closure imported by
    /// `correspondence/` (plus `Anneal.MirWp` and `Anneal.MirWp.Canaries`).
    /// Still runs full Cargo hygiene, full Pass 1 preflight, and full
    /// cross-tree module uniqueness checks. Implies `--require-correspondence`.
    #[arg(
        long,
        conflicts_with_all = [
            "cargo_boundary_only",
            "pass1_scope",
            "changed_files",
            "pass1_theory_shard",
        ]
    )]
    correspondence_only: bool,

    /// Optional directory outside `--anneal-root` for caching verified
    /// `Miri.*` `.olean` artifacts across runs (overrides
    /// `ANNEAL_MIRI_CACHE_DIR`).
    #[arg(long)]
    miri_cache_dir: Option<PathBuf>,

    /// Optional read-only prebuilt v2 Merkle `.olean` bundle directory outside
    /// `--anneal-root` for Pass 1 reuse (overrides
    /// `ANNEAL_AUDIT_PREBUILT_DIR`). Verified hits avoid redundant elaboration
    /// while `TrustedBoundary.lean` still performs full fresh kernel replay.
    #[arg(long, value_name = "DIR", conflicts_with_all = ["cargo_boundary_only", "no_olean_cache"])]
    prebuilt_dir: Option<PathBuf>,

    /// Disable `.olean` cache reuse (both prebuilt bundles and in-process
    /// inspector reuse) and compile every module from scratch.
    #[arg(long, conflicts_with_all = ["cargo_boundary_only", "prebuilt_dir"])]
    no_olean_cache: bool,
}

pub fn main() -> ExitCode {
    // Paths are native OS values. Let clap validate each argument instead of
    // making an unrelated non-UTF-8 path panic before argument handling.
    match run(env::args_os().collect()) {
        Ok(code) => ExitCode::from(code),
        Err((code, msg)) => {
            eprintln!("{msg}");
            ExitCode::from(code)
        }
    }
}

fn failure_message(err: &Failure, checker: Option<&Checker>) -> (u8, String) {
    let began = checker.is_some_and(Checker::execution_began);
    (
        err.code as u8,
        format!(
            "Trusted check failed ({}): {}\nTarget execution began: {began}\nRetry only after resolving/reobserving the reported failure.",
            err.phase, err.message
        ),
    )
}

fn run(raw_args: Vec<OsString>) -> Result<u8, (u8, String)> {
    let cli = match Cli::try_parse_from(raw_args) {
        Ok(c) => c,
        Err(e) => {
            if matches!(e.kind(), ErrorKind::DisplayHelp | ErrorKind::DisplayVersion) {
                print!("{e}");
                return Ok(0);
            }
            return Err((2, e.to_string().trim_end().to_string()));
        }
    };

    let checkout = cli
        .anneal_root
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."));
    if cli.cargo_boundary_only {
        return match check_cargo_boundary_only(&checkout) {
            Ok(()) => {
                let guarantee = "Cargo workspace DAG boundary, lockfile provenance, and root-manifest integrity";
                if cli.json {
                    let report = serde_json::json!({
                        "mode": "cargo-boundary-only",
                        "guarantee": guarantee,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&report)
                            .expect("serialize cargo-boundary audit report")
                    );
                } else {
                    println!("PASS: {guarantee}");
                }
                Ok(0)
            }
            Err(err) => Err(failure_message(&err, None)),
        };
    }
    let mut checker = Checker::new(&checkout, cli.lean.as_deref()).map_err(|e| {
        (
            2,
            format!("Trusted check could not initialize staging directory: {e}"),
        )
    })?;
    if let Some(ref raw_scope) = cli.pass1_scope {
        let scope = parse_pass1_scope(raw_scope)
            .map_err(|msg| (2, format!("invalid --pass1-scope: {msg}")))?;
        match scope {
            Pass1Scope::Full => {}
            Pass1Scope::TrustedAndCanary => {
                if cli.require_correspondence {
                    return Err((
                        2,
                        "the argument '--pass1-scope=trusted-and-canary' cannot be used with '--require-correspondence'".to_string(),
                    ));
                }
                if cli.miri_cache_dir.is_some() {
                    return Err((
                        2,
                        "the argument '--pass1-scope=trusted-and-canary' cannot be used with '--miri-cache-dir <MIRI_CACHE_DIR>'".to_string(),
                    ));
                }
                checker.set_audit_scope(AuditScope::TrustedAndCanary);
            }
        }
    } else if let Some(ref raw_shard) = cli.pass1_theory_shard {
        let (index, total) = parse_theory_shard_spec(raw_shard).map_err(|msg| {
            (2, format!("invalid --pass1-theory-shard: {msg}"))
        })?;
        checker.set_audit_scope(AuditScope::Pass1TheoryShard { index, total });
    } else if cli.correspondence_only {
        checker.set_audit_scope(AuditScope::CorrespondenceOnly);
        checker.set_require_correspondence(true);
    }
    if !cli.changed_files.is_empty() {
        checker.set_changed_files(cli.changed_files);
    }
    if cli.require_correspondence {
        checker.set_require_correspondence(true);
    }
    if let Some(cache_dir) = cli.miri_cache_dir {
        checker.set_miri_cache_dir(Some(cache_dir));
    }
    if cli.no_olean_cache {
        checker.set_use_olean_cache(false);
    } else if let Some(prebuilt_dir) = cli.prebuilt_dir {
        let normalized = if prebuilt_dir.is_relative()
            && !prebuilt_dir
                .components()
                .any(|c| matches!(c, Component::ParentDir))
        {
            env::current_dir()
                .map_err(|e| (2, format!("cannot read cwd for --prebuilt-dir: {e}")))?
                .join(prebuilt_dir)
        } else {
            prebuilt_dir
        };
        checker.set_prebuilt_olean_dir(Some(normalized));
    }

    match checker.run() {
        Ok(report) => {
            if cli.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).expect("serialize audit report")
                );
                return Ok(0);
            }
            let guarantee = report.get("guarantee").and_then(Json::as_str).unwrap_or("");
            let k_decls = report
                .get("kernelDeclarations")
                .and_then(Json::as_i64)
                .unwrap_or(0);
            let replayed = report
                .get("replayedDeclarations")
                .and_then(Json::as_i64)
                .unwrap_or(0);
            let axioms = report
                .get("axioms")
                .and_then(|v| serde_json::to_string(v).ok())
                .unwrap_or_else(|| "[]".to_string());
            let tc = report.get("toolchain").and_then(Json::as_str).unwrap_or("");
            let vetted_count =
                report.get("vettedModules").and_then(Json::as_array).map_or(0, Vec::len);
            let candidate_map = report.get("candidateFeatures").and_then(Json::as_object);
            let candidate_count: usize = candidate_map
                .map(|m| m.values().filter_map(Json::as_array).map(Vec::len).sum())
                .unwrap_or(0);
            let trusted_count = if report.get("vettedModules").is_some()
                || candidate_map.is_some()
            {
                vetted_count + candidate_count
            } else {
                checker.modules().len()
            };
            let candidate_summary = candidate_map
                .filter(|m| !m.is_empty())
                .map(|m| m.keys().cloned().collect::<Vec<_>>().join(", "))
                .unwrap_or_else(|| "none".to_string());
            let audit_scope = report.get("auditScope").and_then(Json::as_str).unwrap_or("full");
            let compiled_theory = checker.compiled_theory_modules().len();
            let total_theory = checker.theory_modules().len();
            let theory_summary = if audit_scope == "full" {
                format!("{total_theory} Theory modules")
            } else {
                format!("{compiled_theory}/{total_theory} Theory modules ({audit_scope})")
            };
            println!(
                "PASS: {guarantee}\n\
                 {trusted_count} Trusted modules ({vetted_count} vetted; \
                 candidate features: {candidate_summary}); \
                 {theory_summary}; {k_decls} Trusted kernel declarations; \
                 {replayed} total replayed declarations; axioms={axioms}\n\
                 {tc}"
            );
            if let Some(miri_mods) = report.get("miriClosureModules").and_then(Json::as_u64) {
                let miri_commit = report
                    .get("miriCommit")
                    .and_then(Json::as_str)
                    .unwrap_or("unknown");
                let miri_replayed = report
                    .get("miriReplayedDeclarations")
                    .and_then(Json::as_u64)
                    .unwrap_or(0);
                let miri_decls = report
                    .get("miriClosureReachableDeclarations")
                    .and_then(Json::as_u64)
                    .unwrap_or(0);
                println!(
                    "Vendor Miri: {miri_mods} verified closure modules \
                     ({miri_replayed} kernel-replayed declarations; \
                     {miri_decls} reachable cone declarations; \
                     commit {miri_commit})"
                );
            }
            if let Some(corr_decls) = report
                .get("correspondenceDeclarations")
                .and_then(Json::as_u64)
            {
                let corr_reachable = report
                    .get("correspondenceReachableDeclarations")
                    .and_then(Json::as_u64)
                    .unwrap_or(0);
                let corr_axioms = report
                    .get("correspondenceAxioms")
                    .and_then(|v| serde_json::to_string(v).ok())
                    .unwrap_or_else(|| "[]".to_string());
                println!(
                    "Correspondence: {corr_decls} replayed declarations; \
                     {corr_reachable} reachable declarations; \
                     axioms={corr_axioms}"
                );
            }
            Ok(0)
        }
        Err(err) => Err(failure_message(&err, Some(&checker))),
    }
}
