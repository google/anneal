// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `anneal-ci` CLI control-plane library and subcommand dispatcher.

pub mod dag;
pub mod gate;
pub mod plan;
pub mod prepare;
pub mod publish;
pub mod run_check;
pub mod self_check;
pub mod workspace;

use std::path::PathBuf;

use clap::{Parser, Subcommand};
use thiserror::Error;

pub use gate::{GateArgs, GateVerdict, run_gate};
pub use plan::{MERGE_QUEUE_GRAPHQL_QUERY, PlanArgs, run_plan};
pub use prepare::{
    BlobMetaDocument, EnvMetaDocument, PrepareBlobArgs, PrepareEnvArgs, run_prepare_blob,
    run_prepare_env, run_prepare_env_batch,
};
pub use publish::{
    PublishCommonArgs, PublishReport, Tier3CacheDescriptor, run_publish_envs, run_publish_receipts,
    run_publish_ws_caches,
};
pub use run_check::{
    CheckMetaDocument, LocalArgs, RunCheckArgs, format_failure_tail, render_check_summary,
    run_check, run_local,
};
pub use self_check::{
    CHECKED_ROOTS, SelfCheckArgs, SelfCheckReport, is_candidate_allowlisted_path, run_self_check,
    verify_codeowners_checked_roots, verify_manifest_paths,
};
pub use workspace::{BuildWorkspaceArgs, WsBundleArtifact, WsBundleManifest, run_build_workspace};

#[derive(Debug, Error)]
pub enum CliError {
    #[error("validation error: {0}")]
    Validation(String),

    #[error("gate verification failed (clause {clause}): {reason}")]
    GateFailed { clause: u8, reason: String },

    #[error("check `{check_id}` failed with exit code {exit_code}")]
    CheckFailed { check_id: String, exit_code: i32 },

    #[error("external tool/API error: {0}")]
    External(String),

    #[error("model error: {0}")]
    Model(#[from] anneal_ci_model::ModelError),

    #[error("git_bare error: {0}")]
    GitBare(#[from] anneal_ci_git_bare::GitBareError),

    #[error("policy error: {0}")]
    Policy(#[from] anneal_ci_policy::PolicyError),

    #[error("cargo_audit error: {0}")]
    CargoAudit(#[from] anneal_ci_cargo_audit::CargoAuditError),

    #[error("sigstore error: {0}")]
    Sigstore(#[from] anneal_ci_sigstore::SigstoreError),

    #[error("cas_ghcr error: {0}")]
    Cas(#[from] anneal_ci_cas_ghcr::CasError),

    #[error("sandbox error: {0}")]
    Sandbox(#[from] anneal_ci_sandbox::SandboxError),

    #[error("JSON serialization error: {0}")]
    Json(#[from] serde_json::Error),

    #[error("I/O error ({path:?}): {source}")]
    Io {
        path: Option<PathBuf>,
        #[source]
        source: std::io::Error,
    },
}

/// `anneal-ci`: Synchronous single-repository CI control plane for
/// `google/anneal`.
#[derive(Debug, Parser)]
#[command(name = "anneal-ci", version, about)]
pub struct Cli {
    #[command(subcommand)]
    pub command: Commands,
}

#[derive(Debug, Subcommand)]
pub enum Commands {
    /// Stage-0 planner: bare-git scan, joined CODEOWNERS/fork check, DAG
    /// digests, GHCR lookup.
    Plan(PlanArgs),
    /// Stage-1a environment image preparation (`isha256-` / `msha256-`).
    PrepareEnv(PrepareEnvArgs),
    /// Stage-1a read-only data blob preparation (`dsha256-`).
    PrepareBlob(PrepareBlobArgs),
    /// Stage-1b isolated 3-sub-sandbox workspace build & bundle manifest
    /// emission.
    BuildWorkspace(BuildWorkspaceArgs),
    /// Stage-2 sandboxed check runner with bundle digest verification and step
    /// summary.
    RunCheck(RunCheckArgs),
    /// Checkout-free trusted publisher for environment images & data blobs.
    PublishEnvs(PublishCommonArgs),
    /// Checkout-free trusted publisher for Tier-2 exact-key workspace build
    /// caches.
    PublishWsCaches(PublishCommonArgs),
    /// Checkout-free trusted publisher for partial-pass check receipts &
    /// post-audit Tier-3 caches.
    PublishReceipts(PublishCommonArgs),
    /// Offline 7-clause fail-closed verification gate.
    Gate(GateArgs),
    /// Local CI runner sharing `checks.toml` and `$XDG_CACHE_HOME/anneal-ci/`.
    Local(LocalArgs),
    /// Static self-check validating `checks.toml`, workflows, CODEOWNERS, and
    /// privilege separation.
    SelfCheck(SelfCheckArgs),
}

/// Dispatch a parsed [`Cli`] command and emit structured JSON output to stdout.
pub fn run_cli(cli: Cli) -> Result<String, CliError> {
    match cli.command {
        Commands::Plan(args) => {
            let plan = run_plan(&args)?;
            Ok(serde_json::to_string_pretty(&plan)?)
        }
        Commands::PrepareEnv(args) => {
            if args.env_id.is_some() {
                let meta = run_prepare_env(&args)?;
                Ok(serde_json::to_string_pretty(&meta)?)
            } else {
                let metas = run_prepare_env_batch(&args)?;
                Ok(serde_json::to_string_pretty(&metas)?)
            }
        }
        Commands::PrepareBlob(args) => {
            let meta = run_prepare_blob(&args)?;
            Ok(serde_json::to_string_pretty(&meta)?)
        }
        Commands::BuildWorkspace(args) => {
            let ws = run_build_workspace(&args)?;
            Ok(serde_json::to_string_pretty(&ws)?)
        }
        Commands::RunCheck(args) => {
            let meta = run_check(&args)?;
            Ok(serde_json::to_string_pretty(&meta)?)
        }
        Commands::PublishEnvs(args) => {
            let report = run_publish_envs(&args)?;
            Ok(serde_json::to_string_pretty(&report)?)
        }
        Commands::PublishWsCaches(args) => {
            let report = run_publish_ws_caches(&args)?;
            Ok(serde_json::to_string_pretty(&report)?)
        }
        Commands::PublishReceipts(args) => {
            let report = run_publish_receipts(&args)?;
            Ok(serde_json::to_string_pretty(&report)?)
        }
        Commands::Gate(args) => {
            let verdict = run_gate(&args)?;
            Ok(serde_json::to_string_pretty(&verdict)?)
        }
        Commands::Local(args) => {
            let results = run_local(&args)?;
            Ok(serde_json::to_string_pretty(&results)?)
        }
        Commands::SelfCheck(args) => {
            let report = run_self_check(&args)?;
            Ok(serde_json::to_string_pretty(&report)?)
        }
    }
}
