// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Typed DSSE `Claim` payloads, `PlanDocument` (TTL `<= 6h`), and exact-once
//! required-check partition verification.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::ModelError;
use crate::digest::{ActionDigest, CacheKeyDigest, DataBlobDigest, EnvDigest, is_lower_hex};
use crate::manifest::TargetArch;

/// Maximum permitted `PlanDocument` time-to-live (6 hours).
pub const MAX_PLAN_TTL_SECS: i64 = 6 * 3600;

/// Cache tier classification for `Claim::Cache`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CacheTier {
    Tier1,
    Tier2Exact,
    Tier3Base,
}

/// Verification outcome for a check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CheckOutcome {
    #[serde(alias = "Passed")]
    Passed,
    #[serde(alias = "Failed")]
    Failed,
    #[serde(alias = "Cancelled")]
    Cancelled,
    #[serde(alias = "SkippedCached")]
    SkippedCached,
}

impl CheckOutcome {
    pub fn is_passing(self) -> bool {
        matches!(self, Self::Passed | Self::SkippedCached)
    }
}

/// Typed DSSE claim envelope payload signed by trusted checkout-free
/// publishers.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Claim {
    pub schema_version: u32,
    pub cas_epoch: u64,
    pub job_workflow_sha: String,
    #[serde(alias = "source_commit")]
    pub commit_sha: String,
    #[serde(default)]
    pub created_at_unix: i64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_ref: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub event_name: Option<String>,
    pub payload: ClaimPayload,
}

/// Variant-specific claim payload (`Image`, `DataBlob`, `Cache`, `Check`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ClaimPayload {
    Image {
        env_id: String,
        env_digest: EnvDigest,
        oci_manifest_digest: String,
        arch: TargetArch,
    },
    DataBlob {
        blob_id: String,
        blob_digest: DataBlobDigest,
        oci_manifest_digest: String,
        mount_path: String,
        arch: TargetArch,
    },
    Cache {
        slot_id: String,
        cache_key_digest: CacheKeyDigest,
        oci_manifest_digest: String,
        tier: CacheTier,
        read_inputs_eq_key_inputs: bool,
    },
    Check {
        check_id: String,
        action_digest: ActionDigest,
        outcome: CheckOutcome,
        arch: TargetArch,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        shard: Option<String>,
    },
}

impl Claim {
    /// Parse a DSSE `Claim` JSON payload supporting both the nested `{ payload:
    /// { kind: ... } }`
    /// structure and the flat internally-tagged `{ kind:
    /// "Check"|"Image"|"DataBlob"|"Cache", ... }`
    /// canonical wire representation.
    pub fn from_json_slice(bytes: &[u8]) -> Result<Self, ModelError> {
        if let Ok(claim) = serde_json::from_slice::<Self>(bytes) {
            return Ok(claim);
        }

        #[derive(Deserialize)]
        #[serde(tag = "kind")]
        enum FlatClaimPayload {
            #[serde(alias = "image")]
            Image {
                env_id: String,
                env_digest: EnvDigest,
                oci_manifest_digest: String,
                #[serde(default)]
                arch: TargetArch,
            },
            #[serde(alias = "data_blob")]
            DataBlob {
                blob_id: String,
                blob_digest: DataBlobDigest,
                oci_manifest_digest: String,
                mount_path: String,
                #[serde(default)]
                arch: TargetArch,
            },
            #[serde(alias = "cache")]
            Cache {
                slot_id: String,
                cache_key_digest: CacheKeyDigest,
                oci_manifest_digest: String,
                tier: CacheTier,
                read_inputs_eq_key_inputs: bool,
            },
            #[serde(alias = "check")]
            Check {
                check_id: String,
                action_digest: ActionDigest,
                #[serde(alias = "status")]
                outcome: CheckOutcome,
                #[serde(default)]
                arch: TargetArch,
                #[serde(default)]
                shard: Option<String>,
            },
        }

        #[derive(Deserialize)]
        struct FlatClaim {
            schema_version: u32,
            cas_epoch: u64,
            job_workflow_sha: String,
            #[serde(alias = "source_commit")]
            commit_sha: String,
            #[serde(default)]
            created_at_unix: i64,
            #[serde(default)]
            source_ref: Option<String>,
            #[serde(default)]
            event_name: Option<String>,
            #[serde(flatten)]
            payload: FlatClaimPayload,
        }

        let flat: FlatClaim = serde_json::from_slice(bytes)
            .map_err(|e| ModelError::InvalidPlan(format!("failed to parse Claim JSON: {e}")))?;
        let payload = match flat.payload {
            FlatClaimPayload::Image {
                env_id,
                env_digest,
                oci_manifest_digest,
                arch,
            } => ClaimPayload::Image {
                env_id,
                env_digest,
                oci_manifest_digest,
                arch,
            },
            FlatClaimPayload::DataBlob {
                blob_id,
                blob_digest,
                oci_manifest_digest,
                mount_path,
                arch,
            } => ClaimPayload::DataBlob {
                blob_id,
                blob_digest,
                oci_manifest_digest,
                mount_path,
                arch,
            },
            FlatClaimPayload::Cache {
                slot_id,
                cache_key_digest,
                oci_manifest_digest,
                tier,
                read_inputs_eq_key_inputs,
            } => ClaimPayload::Cache {
                slot_id,
                cache_key_digest,
                oci_manifest_digest,
                tier,
                read_inputs_eq_key_inputs,
            },
            FlatClaimPayload::Check {
                check_id,
                action_digest,
                outcome,
                arch,
                shard,
            } => ClaimPayload::Check {
                check_id,
                action_digest,
                outcome,
                arch,
                shard,
            },
        };
        Ok(Self {
            schema_version: flat.schema_version,
            cas_epoch: flat.cas_epoch,
            job_workflow_sha: flat.job_workflow_sha,
            commit_sha: flat.commit_sha,
            created_at_unix: flat.created_at_unix,
            source_ref: flat.source_ref,
            event_name: flat.event_name,
            payload,
        })
    }

    /// Validate basic structural invariants on a deserialized `Claim`.
    pub fn validate_basic(&self, expected_cas_epoch: u64) -> Result<(), ModelError> {
        if self.schema_version != 2 {
            return Err(ModelError::InvalidSchemaVersion(self.schema_version));
        }
        if self.cas_epoch != expected_cas_epoch {
            return Err(ModelError::InvalidPlan(format!(
                "claim cas_epoch {} does not match expected {expected_cas_epoch}",
                self.cas_epoch
            )));
        }
        if !is_lower_hex(&self.job_workflow_sha, 40) {
            return Err(ModelError::InvalidDigest {
                value: self.job_workflow_sha.clone(),
                reason: "job_workflow_sha must be 40 lowercase hex chars".to_string(),
            });
        }
        if !is_lower_hex(&self.commit_sha, 40) {
            return Err(ModelError::InvalidDigest {
                value: self.commit_sha.clone(),
                reason: "commit_sha must be 40 lowercase hex chars".to_string(),
            });
        }
        Ok(())
    }
}

/// Single planned check entry inside `PlanDocument`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlannedCheck {
    pub check_id: String,
    pub action_digest: ActionDigest,
    pub env_id: String,
    pub env_digest: EnvDigest,
    #[serde(default)]
    pub data_blobs: BTreeMap<String, DataBlobDigest>,
    #[serde(default)]
    pub needs_ws_bundle: bool,
    #[serde(default)]
    pub cached_hit: bool,
}

/// Stage-0 execution plan emitted by `anneal-ci plan` and verified by
/// `anneal-ci gate`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlanDocument {
    pub schema_version: u32,
    pub cas_epoch: u64,
    pub plan_id: String,
    pub created_at_unix: i64,
    pub expires_at_unix: i64,
    pub commit_sha: String,
    pub base_sha: String,
    pub tcb_approved: bool,
    #[serde(default)]
    pub needs_envs: bool,
    #[serde(default)]
    pub missing_envs: Vec<String>,
    #[serde(default)]
    pub missing_blobs: Vec<String>,
    #[serde(default)]
    pub needs_ws_bundle: bool,
    #[serde(default)]
    pub stage1_sub_sandbox_digests: BTreeMap<String, CacheKeyDigest>,
    pub required_checks: Vec<PlannedCheck>,
}

impl PlanDocument {
    /// Fail-closed validation of schema version, commit SHAs, TTL (`<= 6h`),
    /// freshness against `now_unix`, and duplicate required check IDs.
    pub fn validate(&self, now_unix: i64) -> Result<(), ModelError> {
        if self.schema_version != 2 {
            return Err(ModelError::InvalidSchemaVersion(self.schema_version));
        }
        if self.plan_id.is_empty() {
            return Err(ModelError::InvalidPlan(
                "plan_id must not be empty".to_string(),
            ));
        }
        if !is_lower_hex(&self.commit_sha, 40) {
            return Err(ModelError::InvalidPlan(format!(
                "commit_sha `{}` must be 40 lowercase hex chars",
                self.commit_sha
            )));
        }
        if !is_lower_hex(&self.base_sha, 40) {
            return Err(ModelError::InvalidPlan(format!(
                "base_sha `{}` must be 40 lowercase hex chars",
                self.base_sha
            )));
        }
        if self.expires_at_unix <= self.created_at_unix {
            return Err(ModelError::InvalidPlan(format!(
                "expires_at_unix ({}) must be strictly greater than created_at_unix ({})",
                self.expires_at_unix, self.created_at_unix
            )));
        }
        let ttl = self
            .expires_at_unix
            .checked_sub(self.created_at_unix)
            .ok_or_else(|| ModelError::InvalidPlan("timestamp overflow".to_string()))?;
        if ttl > MAX_PLAN_TTL_SECS {
            return Err(ModelError::InvalidPlan(format!(
                "plan TTL {ttl}s exceeds maximum permitted {MAX_PLAN_TTL_SECS}s (6h)"
            )));
        }
        if now_unix > self.expires_at_unix {
            return Err(ModelError::InvalidPlan(format!(
                "plan expired at {} (now={now_unix})",
                self.expires_at_unix
            )));
        }
        if now_unix < self.created_at_unix {
            return Err(ModelError::InvalidPlan(format!(
                "plan created_at_unix ({}) is in the future relative to now ({now_unix})",
                self.created_at_unix
            )));
        }

        let mut seen = BTreeSet::new();
        for check in &self.required_checks {
            if check.check_id.is_empty() {
                return Err(ModelError::InvalidPlan(
                    "required check_id must not be empty".to_string(),
                ));
            }
            if !seen.insert(check.check_id.as_str()) {
                return Err(ModelError::PartitionViolation(format!(
                    "duplicate required check `{}` in plan",
                    check.check_id
                )));
            }
        }
        Ok(())
    }
}

/// Execution or verified-cache result reported for a single check instance.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckExecutionResult {
    pub check_id: String,
    pub action_digest: ActionDigest,
    pub outcome: CheckOutcome,
}

/// Verify that `partitions` (e.g. executed jobs + verified cached checks) form
/// an exact-once
/// partition of `required_check_ids` (no duplicates, no omissions, no
/// unexpected extras).
pub fn verify_exact_once_partition(
    required_check_ids: &[String],
    partitions: &[&[String]],
) -> Result<(), ModelError> {
    let mut required_set = BTreeSet::new();
    for id in required_check_ids {
        if !required_set.insert(id.as_str()) {
            return Err(ModelError::PartitionViolation(format!(
                "duplicate check `{id}` in required set"
            )));
        }
    }

    let mut covered = BTreeSet::new();
    for part in partitions {
        for id in *part {
            if !required_set.contains(id.as_str()) {
                return Err(ModelError::PartitionViolation(format!(
                    "unexpected check `{id}` not in required set"
                )));
            }
            if !covered.insert(id.as_str()) {
                return Err(ModelError::PartitionViolation(format!(
                    "check `{id}` covered more than once across partitions"
                )));
            }
        }
    }

    let missing: Vec<&str> = required_set.difference(&covered).copied().collect();
    if !missing.is_empty() {
        return Err(ModelError::PartitionViolation(format!(
            "missing required checks: {}",
            missing.join(", ")
        )));
    }
    Ok(())
}

/// Verify that `results` cover every required check in `plan` exactly once,
/// with matching
/// `ActionDigest` and a passing outcome (`Passed` or `SkippedCached`).
pub fn verify_all_required_passed(
    plan: &PlanDocument,
    results: &[CheckExecutionResult],
) -> Result<(), ModelError> {
    let required_ids: Vec<String> = plan
        .required_checks
        .iter()
        .map(|c| c.check_id.clone())
        .collect();
    let result_ids: Vec<String> = results.iter().map(|r| r.check_id.clone()).collect();
    verify_exact_once_partition(&required_ids, &[&result_ids])?;

    let expected_digests: BTreeMap<&str, &ActionDigest> = plan
        .required_checks
        .iter()
        .map(|c| (c.check_id.as_str(), &c.action_digest))
        .collect();

    for res in results {
        let Some(&expected) = expected_digests.get(res.check_id.as_str()) else {
            return Err(ModelError::PartitionViolation(format!(
                "unexpected check result `{}`",
                res.check_id
            )));
        };
        if &res.action_digest != expected {
            return Err(ModelError::PartitionViolation(format!(
                "check `{}` action_digest mismatch: expected `{expected}`, got `{}`",
                res.check_id, res.action_digest
            )));
        }
        if !res.outcome.is_passing() {
            return Err(ModelError::PartitionViolation(format!(
                "required check `{}` did not pass (outcome: {:?})",
                res.check_id, res.outcome
            )));
        }
    }
    Ok(())
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    fn sample_plan(created: i64, expires: i64) -> PlanDocument {
        let env_digest = EnvDigest::parse(format!("isha256-{}", "1".repeat(64))).unwrap();
        let a1 = ActionDigest::parse(format!("asha256-{}", "a".repeat(64))).unwrap();
        let a2 = ActionDigest::parse(format!("asha256-{}", "b".repeat(64))).unwrap();
        PlanDocument {
            schema_version: 2,
            cas_epoch: 1,
            plan_id: "plan-001".to_string(),
            created_at_unix: created,
            expires_at_unix: expires,
            commit_sha: "c".repeat(40),
            base_sha: "d".repeat(40),
            tcb_approved: true,
            needs_envs: false,
            missing_envs: Vec::new(),
            missing_blobs: Vec::new(),
            needs_ws_bundle: false,
            stage1_sub_sandbox_digests: BTreeMap::new(),
            required_checks: vec![
                PlannedCheck {
                    check_id: "lint-and-tools".to_string(),
                    action_digest: a1,
                    env_id: "anneal-base".to_string(),
                    env_digest: env_digest.clone(),
                    data_blobs: BTreeMap::new(),
                    needs_ws_bundle: false,
                    cached_hit: false,
                },
                PlannedCheck {
                    check_id: "audit-pass1".to_string(),
                    action_digest: a2,
                    env_id: "anneal-verify".to_string(),
                    env_digest,
                    data_blobs: BTreeMap::new(),
                    needs_ws_bundle: false,
                    cached_hit: true,
                },
            ],
        }
    }

    #[test]
    fn plan_ttl_enforces_6h_ceiling_and_expiry() {
        let plan = sample_plan(1_000, 1_000 + MAX_PLAN_TTL_SECS);
        assert!(plan.validate(1_000).is_ok());
        assert!(plan.validate(1_000 + MAX_PLAN_TTL_SECS).is_ok());
        // Expired by 1 second
        assert!(plan.validate(1_000 + MAX_PLAN_TTL_SECS + 1).is_err());
        // In the future
        assert!(plan.validate(999).is_err());

        // TTL > 6h rejected
        let too_long = sample_plan(1_000, 1_000 + MAX_PLAN_TTL_SECS + 1);
        assert!(too_long.validate(1_500).is_err());
    }

    #[test]
    fn exact_once_partition_rejects_overlap_omission_and_extra() {
        let req = vec!["a".to_string(), "b".to_string(), "c".to_string()];
        let p1 = vec!["a".to_string(), "b".to_string()];
        let p2 = vec!["c".to_string()];
        assert!(verify_exact_once_partition(&req, &[&p1, &p2]).is_ok());

        // Overlap
        let p2_dup = vec!["b".to_string(), "c".to_string()];
        assert!(verify_exact_once_partition(&req, &[&p1, &p2_dup]).is_err());

        // Omission
        assert!(verify_exact_once_partition(&req, &[&p1]).is_err());

        // Extra
        let p2_extra = vec!["c".to_string(), "d".to_string()];
        assert!(verify_exact_once_partition(&req, &[&p1, &p2_extra]).is_err());
    }

    #[test]
    fn verify_all_required_passed_checks_digest_and_status() {
        let plan = sample_plan(1_000, 2_000);
        let ok_results = vec![
            CheckExecutionResult {
                check_id: "lint-and-tools".to_string(),
                action_digest: plan.required_checks[0].action_digest.clone(),
                outcome: CheckOutcome::Passed,
            },
            CheckExecutionResult {
                check_id: "audit-pass1".to_string(),
                action_digest: plan.required_checks[1].action_digest.clone(),
                outcome: CheckOutcome::SkippedCached,
            },
        ];
        assert!(verify_all_required_passed(&plan, &ok_results).is_ok());

        // Wrong digest rejected
        let mut wrong_digest = ok_results.clone();
        wrong_digest[0].action_digest =
            ActionDigest::parse(format!("asha256-{}", "f".repeat(64))).unwrap();
        assert!(verify_all_required_passed(&plan, &wrong_digest).is_err());

        // Cancelled rejected
        let mut cancelled = ok_results;
        cancelled[0].outcome = CheckOutcome::Cancelled;
        assert!(verify_all_required_passed(&plan, &cancelled).is_err());
    }

    #[test]
    fn plan_document_backward_compatible_with_missing_stage1_fields() {
        let env_dig = format!("isha256-{}", "1".repeat(64));
        let act_dig = format!("asha256-{}", "a".repeat(64));
        let legacy_json = serde_json::json!({
            "schema_version": 2,
            "cas_epoch": 1,
            "plan_id": "plan-legacy",
            "created_at_unix": 1000,
            "expires_at_unix": 2000,
            "commit_sha": "c".repeat(40),
            "base_sha": "d".repeat(40),
            "tcb_approved": true,
            "required_checks": [{
                "check_id": "lint-and-tools",
                "action_digest": act_dig,
                "env_id": "anneal-base",
                "env_digest": env_dig
            }]
        });
        let parsed: PlanDocument = serde_json::from_value(legacy_json).unwrap();
        assert!(!parsed.needs_envs);
        assert!(parsed.missing_envs.is_empty());
        assert!(parsed.missing_blobs.is_empty());
        assert!(!parsed.needs_ws_bundle);
        assert!(parsed.stage1_sub_sandbox_digests.is_empty());
        assert!(parsed.validate(1500).is_ok());
    }
}
