// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Error types and deterministic exit-code mapping for `anneal-ndjson-merge`.

use std::fmt;

use serde::Serialize;

/// Deterministic process exit codes for fail-closed orchestration.
pub mod exit_code {
    /// Merge or helper command succeeded.
    pub const OK: u8 = 0;
    /// Invalid CLI arguments, seal policy violation, or malformed NDJSON/JSON.
    pub const POLICY_OR_USAGE: u8 = 2;
    /// Unresolved constant, conflicting duplicate declaration, or metadata
    /// mismatch.
    pub const UNRESOLVED_OR_CONFLICT: u8 = 3;
    /// Seal or chunk integrity/digest/ordering/contiguity mismatch (triggers
    /// fallback).
    pub const INTEGRITY_MISMATCH: u8 = 4;
    /// Clean-sysroot supplement subprocess failure or I/O error.
    pub const SUPPLEMENT_OR_IO: u8 = 5;
}

/// Structured error emitted by library and CLI operations.
#[derive(Debug)]
pub enum MergeError {
    /// Invalid CLI invocation or argument combination.
    Usage(String),
    /// Seal policy violation (schema version, chunk cap, unsafe path, empty
    /// chunks).
    SealPolicy(String),
    /// Malformed NDJSON record or unsupported export format version.
    MalformedNdjson(String),
    /// One or more referenced constants could not be resolved.
    Unresolved {
        /// All unresolved constant names (sorted).
        missing: Vec<String>,
        /// Unresolved names absent from the pinned sysroot inventory (sorted).
        non_sysroot_missing: Vec<String>,
        /// Whether the clean-sysroot supplement was invoked before failing.
        supplement_invoked: bool,
        /// Human-readable diagnostic detail.
        detail: String,
    },
    /// Conflicting duplicate declaration or incompatible export metadata.
    Conflict(String),
    /// Digest, size, count, ordering, or table-ID contiguity mismatch.
    IntegrityMismatch(String),
    /// Clean-sysroot `leanexport` subprocess failed.
    SupplementFailed(String),
    /// Filesystem or streaming I/O failure.
    Io(String),
}

impl MergeError {
    /// Map this error to its normative deterministic CLI exit code.
    pub fn exit_code(&self) -> u8 {
        match self {
            Self::Usage(_) | Self::SealPolicy(_) | Self::MalformedNdjson(_) => {
                exit_code::POLICY_OR_USAGE
            }
            Self::Unresolved { .. } | Self::Conflict(_) => exit_code::UNRESOLVED_OR_CONFLICT,
            Self::IntegrityMismatch(_) => exit_code::INTEGRITY_MISMATCH,
            Self::SupplementFailed(_) | Self::Io(_) => exit_code::SUPPLEMENT_OR_IO,
        }
    }

    /// Render a structured JSON diagnostic payload for machine consumers.
    pub fn to_json_value(&self) -> serde_json::Value {
        #[derive(Serialize)]
        struct ErrorJson<'a> {
            error: String,
            exit_code: u8,
            #[serde(skip_serializing_if = "Option::is_none")]
            missing_from_cache: Option<&'a [String]>,
            #[serde(skip_serializing_if = "Option::is_none")]
            non_sysroot_missing: Option<&'a [String]>,
            #[serde(skip_serializing_if = "Option::is_none")]
            sysroot_supplement: Option<SuppErrorFlag>,
            #[serde(skip_serializing_if = "Option::is_none")]
            detail: Option<&'a str>,
        }
        #[derive(Serialize)]
        struct SuppErrorFlag {
            invoked: bool,
        }
        let payload = match self {
            Self::Unresolved { missing, non_sysroot_missing, supplement_invoked, detail } => {
                ErrorJson {
                    error: self.to_string(),
                    exit_code: self.exit_code(),
                    missing_from_cache: Some(missing.as_slice()),
                    non_sysroot_missing: Some(non_sysroot_missing.as_slice()),
                    sysroot_supplement: Some(SuppErrorFlag { invoked: *supplement_invoked }),
                    detail: Some(detail.as_str()),
                }
            }
            _ => ErrorJson {
                error: self.to_string(),
                exit_code: self.exit_code(),
                missing_from_cache: None,
                non_sysroot_missing: None,
                sysroot_supplement: None,
                detail: None,
            },
        };
        serde_json::to_value(payload)
            .unwrap_or_else(|_| serde_json::json!({ "error": self.to_string() }))
    }
}

impl fmt::Display for MergeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(msg)
            | Self::SealPolicy(msg)
            | Self::MalformedNdjson(msg)
            | Self::Conflict(msg)
            | Self::IntegrityMismatch(msg)
            | Self::SupplementFailed(msg)
            | Self::Io(msg) => f.write_str(msg),
            Self::Unresolved { detail, .. } => f.write_str(detail),
        }
    }
}

impl std::error::Error for MergeError {}
