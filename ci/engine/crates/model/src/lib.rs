// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure functional data model for the `anneal-ci` control plane.
//!
//! This crate performs zero network, process, or filesystem I/O. It defines:
//! - Declarative `ManifestV2` (`schema_version = 2`) parsing and DAG validation
//! - RFC 8785 (JCS) canonical JSON serialization
//! - Typed SHA-256 content-addressed digests (`isha256-`, `dsha256-`,
//!   `ksha256-`, `asha256-`, `msha256-`)
//! - Typed DSSE `Claim` payloads, `PlanDocument` (TTL `<= 6h`), and exact-once
//!   partition verification
//! - Tiered Lean worker scaling formulas

pub mod claim;
pub mod digest;
pub mod jcs;
pub mod manifest;
pub mod scaling;

use thiserror::Error;

/// Errors produced by pure model parsing, canonicalization, and validation.
#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum ModelError {
    #[error("failed to parse manifest TOML: {0}")]
    TomlParse(String),

    #[error("invalid schema_version: expected 2, got {0}")]
    InvalidSchemaVersion(u32),

    #[error("invalid repository configuration: {0}")]
    InvalidRepoConfig(String),

    #[error("invalid TCB configuration: {0}")]
    InvalidTcbConfig(String),

    #[error("duplicate node identifier `{id}` in `{kind}`")]
    DuplicateId { kind: &'static str, id: String },

    #[error("missing `{target_kind}` reference `{target_id}` from `{from}`")]
    MissingReference {
        from: String,
        target_kind: &'static str,
        target_id: String,
    },

    #[error("dependency cycle detected in DAG involving `{0}`")]
    CycleDetected(String),

    #[error("invalid manifest node `{node}`: {reason}")]
    InvalidNode { node: String, reason: String },

    #[error("RFC 8785 canonicalization failed: {0}")]
    Canonicalization(String),

    #[error("invalid digest `{value}`: {reason}")]
    InvalidDigest { value: String, reason: String },

    #[error("invalid plan document: {0}")]
    InvalidPlan(String),

    #[error("required-check partition verification failed: {0}")]
    PartitionViolation(String),
}

pub use claim::{
    CacheTier, CheckExecutionResult, CheckOutcome, Claim, ClaimPayload, MAX_PLAN_TTL_SECS,
    PlanDocument, PlannedCheck, verify_all_required_passed, verify_exact_once_partition,
};
pub use digest::{
    ActionDigest, AnchorDigest, CacheKeyDigest, DataBlobDigest, DigestInput, EnvDigest, hex_encode,
    is_lower_hex,
};
pub use jcs::{canonicalize_value, to_jcs_bytes, to_jcs_string};
pub use manifest::{
    CheckMatrix, CheckNode, DataBlobNode, EnvNode, ManifestV2, RepoConfig, RunnerProfile,
    RunnersConfig, SandboxConfig, Stage1Config, SubSandboxNode, TargetArch, TcbConfig,
    ValidatedDag, WsBundleNode,
};
pub use scaling::{LeanWorkerPlan, compute_lean_workers};
