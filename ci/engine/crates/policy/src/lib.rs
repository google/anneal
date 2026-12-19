// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure policy evaluation for `anneal-ci` (zero network/process/filesystem
//! I/O).
//!
//! Implements:
//! - Positive-only `.github/CODEOWNERS` parser & GitHub last-match-wins matcher
//! - Joined `live_cfg ∪ candidate_cfg` TCB dominance classifier
//! - Live GraphQL `mergeQueue.entries` owner + external-fork approval evaluator
//! - Sibling-workflow anti-spoofing linter (`audit_workflows`)

pub mod approval;
pub mod codeowners;
pub mod dominance;
pub mod workflows;

use thiserror::Error;

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum PolicyError {
    #[error("CODEOWNERS parse error at line {line}: {reason}")]
    CodeownersParse { line: usize, reason: String },

    #[error("invalid path `{path}`: {reason}")]
    InvalidPath { path: String, reason: String },

    #[error("failed to parse GraphQL mergeQueue JSON: {0}")]
    GraphQlParse(String),

    #[error("workflow `{workflow}` audit failed: {reason}")]
    WorkflowViolation { workflow: String, reason: String },

    #[error("CODEOWNERS coverage gap: required TCB path `{0}` has no owner")]
    UncoveredTcbPath(String),
}

pub use approval::{
    CommitRef, MergeQueueEntry, MergeQueueGraphQlResponse, MergeQueueVerdict, PrApprovalOutcome,
    PullRequestAuthor, PullRequestNode, RepoOwner, ReviewAuthor, ReviewNode, ReviewState,
    SliceVerdict, evaluate_merge_queue_entries, evaluate_pr_approval, is_external_fork,
    select_merge_queue_prefix,
};
pub use codeowners::{Codeowners, CodeownersRule, validate_positive_pattern};
pub use dominance::{
    DominanceConfig, JoinedDominance, PathClassification, audit_codeowners_coverage,
};
pub use workflows::{WorkflowAuditFinding, WorkflowAuditReport, audit_workflows};
