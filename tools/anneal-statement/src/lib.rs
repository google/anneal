// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Out-of-TCB renderer and differ for `anneal-verification-statement/1`.
//!
//! Reads four read-only inputs without modifying `trusted/`:
//! 1. Receipt Schema v3 validated via `cargo anneal inspect --format=json`
//!    (`receipt`) plus raw `audit.mirProfileVersion` (`receipt-raw`).
//! 2. Receipt-bound `sources[]` `.rs` files, `spec-surface.golden.json`, and
//!    `Spec.lean` (`sidecar-bound` when hash-matched, `sidecar-unbound`
//!    otherwise).
//! 3. `capture.json` `program.mir_profile_version` (`sidecar-bound` via
//!    `capture_sha256`).
//! 4. `trusted/root-manifest.sha256` and an optional external semantics
//!    profile card (`sidecar-unbound` in Phase 1; never presented as
//!    receipt-verified).

pub mod diff;
pub mod inputs;
pub mod render;
pub mod rust_spec;
pub mod schema;
pub mod sha256;

pub use diff::{diff_receipt_inputs, diff_statements_unverified};
pub use inputs::{RenderInputs, build_statement, obtain_inspect_diff_tier_a, read_regular_string};
pub use render::{
    render_diff_json, render_diff_markdown, render_statement_json, render_statement_markdown,
};
pub use schema::{
    CorrespondenceQualifiers, DiffEntry, DiffSeverity, HorizonRecord, InspectSource,
    ModelSystemRelation, ProvenanceLabel, STATEMENT_DIFF_SCHEMA, STATEMENT_SCHEMA, ScrutinyLevel,
    SpecBloatWarning, StatementDiff, VerificationStatement,
};
