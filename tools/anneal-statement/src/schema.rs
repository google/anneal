// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema types for `anneal-verification-statement/1` and
//! `anneal-verification-statement-diff/1`.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::sha256::{is_sha256_hex, sha256_hex};

/// Canonical schema identifier for verification statements.
pub const STATEMENT_SCHEMA: &str = "anneal-verification-statement/1";

/// Canonical schema identifier for verification statement diffs.
pub const STATEMENT_DIFF_SCHEMA: &str = "anneal-verification-statement-diff/1";

/// Per-field provenance label distinguishing receipt-verified data from
/// cryptographically bound and unbound sidecars.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ProvenanceLabel {
    /// Derived directly from validated `cargo anneal inspect --format=json`
    /// output (cross-checked against the raw Receipt v3 JSON).
    Receipt,
    /// Read from a field in the validated raw Receipt v3 JSON that `inspect`
    /// validates on input without echoing (for example,
    /// `audit.mirProfileVersion`).
    ReceiptRaw,
    /// Read from a receipt field when `--inspect-json` was supplied instead of
    /// running live `cargo anneal inspect` (cross-checked against the raw
    /// receipt for internal consistency, but NOT live-verified).
    ReceiptSupplied,
    /// Read from a sidecar or source file whose SHA-256 digest matches a
    /// digest committed by the validated receipt (for example, `sources[]`
    /// `.rs` files, `spec-surface.golden.json` via `spec_closure_sha256`, or
    /// `capture.json` via `capture_sha256`).
    SidecarBound,
    /// Read from an unbound local file not committed by a receipt digest (for
    /// example, `trusted/root-manifest.sha256` or an external semantics
    /// profile card). Never presented as receipt-verified.
    SidecarUnbound,
}

impl ProvenanceLabel {
    /// Canonical string representation of this provenance label.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Receipt => "receipt",
            Self::ReceiptRaw => "receipt-raw",
            Self::ReceiptSupplied => "receipt-supplied",
            Self::SidecarBound => "sidecar-bound",
            Self::SidecarUnbound => "sidecar-unbound",
        }
    }

    /// Concise Markdown badge; unbound and supplied fields always carry an
    /// explicit unverified caveat so they are never misread as live
    /// receipt-verified.
    pub const fn markdown_badge(self) -> &'static str {
        match self {
            Self::Receipt => "`[receipt]`",
            Self::ReceiptRaw => "`[receipt-raw]`",
            Self::ReceiptSupplied => "`[receipt-supplied — NOT live-verified]`",
            Self::SidecarBound => "`[sidecar-bound]`",
            Self::SidecarUnbound => "`[sidecar-unbound — NOT receipt-verified]`",
        }
    }
}

/// Ordered scrutiny level derived conservatively from receipt audit metadata.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ScrutinyLevel {
    SorryDependent,
    KernelChecked,
    KernelReplayed,
    MultiKernelQuorum,
    BlindAudited,
    ExternallyAudited,
}

impl ScrutinyLevel {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::SorryDependent => "sorry-dependent",
            Self::KernelChecked => "kernel-checked",
            Self::KernelReplayed => "kernel-replayed",
            Self::MultiKernelQuorum => "multi-kernel-quorum",
            Self::BlindAudited => "blind-audited",
            Self::ExternallyAudited => "externally-audited",
        }
    }
}

/// Verification horizon from Receipt v3 (`horizon`), matching
/// `cargo anneal inspect`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum HorizonRecord {
    Unbounded,
    Bounded { k: u64 },
    Unknown { raw_kind: String },
}

impl HorizonRecord {
    /// Compact deterministic string representation matching
    /// `cargo anneal inspect --diff`.
    pub fn format_summary(&self) -> String {
        match self {
            Self::Unbounded => "unbounded".to_owned(),
            Self::Bounded { k } => format!("bounded({k})"),
            Self::Unknown { raw_kind } => format!("unknown({raw_kind})"),
        }
    }

    /// Returns `true` when verification holds only over a bounded or unknown
    /// horizon rather than unconditionally.
    pub const fn is_restricted(&self) -> bool {
        !matches!(self, Self::Unbounded)
    }
}

/// Structured correspondence provenance qualifiers from Receipt v3
/// (`correspondence_provenance.qualifiers`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CorrespondenceQualifiers {
    pub choice_total: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub assumed_seams: Vec<String>,
    pub scope_kind: String,
}

impl CorrespondenceQualifiers {
    /// Returns `true` when any qualifier weakens unconditional full-gate
    /// correspondence.
    pub fn is_qualified(&self) -> bool {
        !self.choice_total || !self.assumed_seams.is_empty() || self.scope_kind != "full_gate"
    }

    /// Compact deterministic summary string.
    pub fn format_summary(&self) -> String {
        format!(
            "scope_kind={}, choice_total={}, assumed_seams=[{}]",
            self.scope_kind,
            self.choice_total,
            self.assumed_seams.join(",")
        )
    }
}

/// Digest of one verified Rust source file recorded in `receipt.sources[]`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SourceDigest {
    pub relative_path: String,
    pub sha256: String,
}

/// Subject section of `anneal-verification-statement/1`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SubjectSection {
    pub crate_name: String,
    pub scope_kind: String,
    pub items: Vec<String>,
    pub source_digests: Vec<SourceDigest>,
    pub receipt_sha256: String,
    pub capture_sha256: String,
    pub request_sha256: String,
    pub specification_manifest_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub spec_closure_sha256: Option<String>,
}

/// Whether `cargo anneal inspect --format=json` was executed live by
/// `anneal-statement` (`live`) or supplied via `--inspect-json` (`supplied`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum InspectSource {
    /// `cargo-anneal anneal inspect` was executed live and exited 0.
    Live,
    /// Pre-existing inspect JSON was supplied via `--inspect-json` (cross-
    /// checked for internal consistency against the raw receipt, but not
    /// validated live by `cargo-anneal`).
    Supplied,
}

impl InspectSource {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Live => "live",
            Self::Supplied => "supplied",
        }
    }
}

/// One literal `#[anneal::spec(...)]` contract extracted from a receipt-bound
/// `.rs` source file, paired with line counts of the spec and the Rust item it
/// covers.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RustSurfaceSpec {
    pub source_path: String,
    pub item_name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub context: Option<String>,
    pub ordinal: usize,
    pub attributes: Vec<String>,
    pub spec_lines: usize,
    pub rust_code_lines: usize,
    pub spec_longer_than_code: bool,
    pub provenance: ProvenanceLabel,
}

/// One expanded contract summary read from `spec-surface.golden.json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExpandedContract {
    pub identity: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub normative_verified: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub is_unsafe: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signature: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub safety_pre: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub behavior_pre: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub post_return: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_steps: Option<String>,
    pub terminates: bool,
    pub no_unwind: bool,
    pub no_abort: bool,
    pub require_inhabited: bool,
}

/// Structured warning emitted when a Rust-surface specification is longer than
/// the Rust function it covers.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpecBloatWarning {
    pub source_path: String,
    pub item_name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub context: Option<String>,
    pub ordinal: usize,
    pub spec_lines: usize,
    pub rust_code_lines: usize,
}

/// Claim section of `anneal-verification-statement/1`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClaimSection {
    pub kinds: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub non_normative_kinds: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub qualification_tags: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub horizon: Option<HorizonRecord>,
    pub envelope_present: bool,
    pub theorem: String,
    pub canonical_root: String,
    pub specification: String,
    pub claim_shapes: Vec<String>,
    pub rust_surface_specs: Vec<RustSurfaceSpec>,
    pub spec_bloat_warnings: Vec<SpecBloatWarning>,
    pub expanded_contracts: Vec<ExpandedContract>,
    pub lean_names: Vec<String>,
    /// Subset of `lean_names` originating from a `Hints` module or namespace
    /// (persisted so Markdown rendering can separate module-only `Hints`
    /// declarations from primary specification declarations without dropping
    /// them from `lean_names` or `diff_statements`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hint_lean_names: Vec<String>,
}

/// Assumptions section of `anneal-verification-statement/1`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AssumptionsSection {
    pub assumed_stubs: Vec<String>,
    pub external_contracts: Vec<String>,
    pub disclosed_gaps: Vec<String>,
    pub axioms: Vec<String>,
    pub permitted_axioms: Vec<String>,
    pub tcb_shims: Vec<String>,
    pub excluded_items: Vec<String>,
    pub scope_excluded_traits: Vec<String>,
    pub candidate_features: Vec<String>,
    pub observed_anneal_unstable_features: Vec<String>,
    pub correspondence_taint_reasons: Vec<String>,
    pub taint_reasons: Vec<String>,
    pub deferred: Vec<String>,
    pub spec_warnings: Vec<String>,
}

/// Structured model-system relation from Receipt v3 (`model_system_relation`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelSystemRelation {
    pub kind: String,
    pub direction: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub qualifier: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub anchored_at: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub licensed_claim_shapes: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unmodeled_downstream: Vec<String>,
}

impl ModelSystemRelation {
    /// Compact deterministic string representation matching
    /// `cargo anneal inspect --diff`.
    pub fn format_summary(&self) -> String {
        format!(
            "{}({}, {}, anchor={}, claims=[{}], unmodeled=[{}])",
            self.kind,
            self.qualifier.as_deref().unwrap_or("-"),
            self.direction,
            self.anchored_at.as_deref().unwrap_or("-"),
            self.licensed_claim_shapes.join(","),
            self.unmodeled_downstream.join(","),
        )
    }
}

/// Semantics section of `anneal-verification-statement/1`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SemanticsSection {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mir_profile_version: Option<u64>,
    pub profile_id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub profile_card_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub profile_card_declared_hash: Option<String>,
    pub correspondence_applicable: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub correspondence_claim_kind: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub correspondence_inapplicable_reason: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub correspondence_qualifiers: Option<CorrespondenceQualifiers>,
    pub correspondence_provenance_sha256: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub model_system_relation: Option<ModelSystemRelation>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub correspondence_model_system_relation: Option<ModelSystemRelation>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub upstream_repository: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub upstream_commit: Option<String>,
}

/// One parsed entry from `trusted/root-manifest.sha256`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RootManifestEntry {
    pub path: String,
    pub sha256: String,
}

/// Trusted-base section of `anneal-verification-statement/1`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TrustedBaseSection {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub root_manifest_sha256: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub root_manifest_entries: Vec<RootManifestEntry>,
    pub elaboration_sandbox: String,
    pub experimental: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assurance_stage: Option<String>,
    pub mir_preserve_ub: bool,
    pub opt_level: u64,
    pub debug_assertions: bool,
    pub overflow_checks: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sorry_declarations: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unhashed: Vec<String>,
    pub kernels_passed: Vec<String>,
    pub kernels_skipped: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub paranoid_quorum: Option<bool>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub audit_mode: Option<String>,
    pub replay: bool,
    pub exact_type: bool,
    pub replayed_declarations: u64,
    pub capture_binary_sha256: String,
    pub model_manifest_sha256: String,
}

/// Non-vacuity summary derived from specification warnings and envelope checks.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NonVacuitySection {
    pub status: String,
    pub spec_warning_count: usize,
    pub waived_inhabitation_items: Vec<String>,
    pub refutations: Vec<String>,
}

/// Complete `anneal-verification-statement/1` document.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerificationStatement {
    pub schema: String,
    pub statement_sha256: String,
    pub inspect_source: InspectSource,
    pub tainted: bool,
    pub subject: SubjectSection,
    pub claim: ClaimSection,
    pub assumptions: AssumptionsSection,
    pub semantics: SemanticsSection,
    pub trusted_base: TrustedBaseSection,
    pub scrutiny: ScrutinyLevel,
    pub non_vacuity: NonVacuitySection,
    pub reproduce: String,
    pub field_provenance: BTreeMap<String, ProvenanceLabel>,
}

impl VerificationStatement {
    /// Compute the canonical machine-independent SHA-256 over the statement
    /// content (excluding `statement_sha256` itself and host-local `reproduce`
    /// paths).
    ///
    /// Note: this is an unkeyed integrity checksum for drift/corruption
    /// detection, not cryptographic tamper protection. For receipt-verified
    /// regression gating, diff directly from `--base-receipt`/`--head-receipt`
    /// with live `cargo-anneal` validation.
    pub fn compute_content_sha256(&self) -> Result<String, String> {
        let mut normalized = self.clone();
        normalized.statement_sha256.clear();
        normalized.reproduce.clear();
        let canonical = serde_json::to_vec(&normalized)
            .map_err(|e| format!("failed to serialize statement for hashing: {e}"))?;
        Ok(sha256_hex(&canonical))
    }

    /// Validate schema identifier, digest syntax (64 lowercase hex SHA-256
    /// characters on every digest field), and canonical `statement_sha256`
    /// integrity checksum on a deserialized statement JSON document.
    ///
    /// Passing `validate()` confirms internal structural consistency only; it
    /// does not re-verify the underlying receipt.
    pub fn validate(&self) -> Result<(), String> {
        if self.schema != STATEMENT_SCHEMA {
            return Err(format!(
                "unsupported statement schema `{}` (expected `{STATEMENT_SCHEMA}`)",
                self.schema
            ));
        }
        let check_sha = |field: &str, val: &str| -> Result<(), String> {
            if !is_sha256_hex(val) {
                return Err(format!("invalid SHA-256 digest in `{field}`: `{val}`"));
            }
            Ok(())
        };
        check_sha("statement_sha256", &self.statement_sha256)?;
        check_sha("subject.receipt_sha256", &self.subject.receipt_sha256)?;
        check_sha("subject.capture_sha256", &self.subject.capture_sha256)?;
        check_sha("subject.request_sha256", &self.subject.request_sha256)?;
        check_sha(
            "subject.specification_manifest_sha256",
            &self.subject.specification_manifest_sha256,
        )?;
        if let Some(sc) = &self.subject.spec_closure_sha256 {
            check_sha("subject.spec_closure_sha256", sc)?;
        }
        for sd in &self.subject.source_digests {
            check_sha("subject.source_digests[].sha256", &sd.sha256)?;
        }
        check_sha(
            "semantics.correspondence_provenance_sha256",
            &self.semantics.correspondence_provenance_sha256,
        )?;
        if let Some(pc) = &self.semantics.profile_card_sha256 {
            check_sha("semantics.profile_card_sha256", pc)?;
        }
        if let Some(pcd) = &self.semantics.profile_card_declared_hash {
            check_sha("semantics.profile_card_declared_hash", pcd)?;
        }
        if let Some(rm) = &self.trusted_base.root_manifest_sha256 {
            check_sha("trusted_base.root_manifest_sha256", rm)?;
        }
        for entry in &self.trusted_base.root_manifest_entries {
            check_sha("trusted_base.root_manifest_entries[].sha256", &entry.sha256)?;
        }
        check_sha("trusted_base.capture_binary_sha256", &self.trusted_base.capture_binary_sha256)?;
        check_sha("trusted_base.model_manifest_sha256", &self.trusted_base.model_manifest_sha256)?;

        let expected = self.compute_content_sha256()?;
        if self.statement_sha256 != expected {
            return Err(format!(
                "statement_sha256 mismatch: recorded {}, computed {expected}",
                self.statement_sha256
            ));
        }
        Ok(())
    }
}

/// Classification of one change in `--diff` mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum DiffSeverity {
    Regression,
    Change,
    Improvement,
}

/// One structured delta entry in `StatementDiff`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DiffEntry {
    pub severity: DiffSeverity,
    pub field: String,
    pub summary: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub target: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub base_value: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub head_value: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub provenance: Option<ProvenanceLabel>,
}

/// Complete `anneal-verification-statement-diff/1` document.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StatementDiff {
    pub schema: String,
    /// `true` when base and head were built directly from validated Receipt v3
    /// inputs; `false` when diffing pre-rendered statement JSON files (which
    /// carry only an unkeyed integrity checksum and downgrade diff provenance
    /// to `sidecar-unbound`).
    pub verified_from_receipts: bool,
    pub base_statement_sha256: String,
    pub head_statement_sha256: String,
    pub base_receipt_sha256: String,
    pub head_receipt_sha256: String,
    pub has_regressions: bool,
    pub added_items: Vec<String>,
    pub removed_items: Vec<String>,
    pub unchanged_items: Vec<String>,
    pub changes: Vec<DiffEntry>,
}
