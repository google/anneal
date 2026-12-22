// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema-exact `anneal-itree-semantic-detail/v1` and companion
//! `anneal-real-crate-detail/v1` telemetry emitters preserving Stage 0 Alpha
//! banners and explicit gate disclosures.

use std::fmt::Write as _;

use crate::json_mini::{json_str, json_str_array};

pub const ALPHA_BANNER_DEFAULT: &str =
    "Stage 0 Alpha \u{2014} Not Yet Audited (this is alpha software!)";
pub const SEMANTIC_DETAIL_SCHEMA: &str = "anneal-itree-semantic-detail/v1";
pub const REAL_CRATE_DETAIL_SCHEMA: &str = "anneal-real-crate-detail/v1";
pub const TRUST_TIER_DEFAULT: &str = "stage0_alpha_unaudited";

/// Public-safe summary schema-exact with `tests/itree_diff/src/telemetry.rs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticDetailTelemetry {
    pub repo: String,
    pub branch: String,
    pub commit_sha: String,
    pub commit_unix_ts: i64,
    pub mir_dialect: String,
    pub environment_profile: String,
    pub build_freshness: String,
    pub build_exit_code: i64,
    pub overall_status: String,
    pub source_url: String,
    pub suite: String,
    pub legs: Vec<String>,
    pub compared_count: usize,
    pub agree_count: usize,
    pub unsound_missed_fault_count: usize,
    pub value_mismatch_count: usize,
    pub kernel_checked_count: usize,
    pub sound_conservative_abstraction_count: usize,
    pub undeclared_ub_fault_count: usize,
    pub disclosed_gap_count: usize,
    pub degraded_count: usize,
    pub tool_error_count: usize,
    pub panic_agreed_count: usize,
    pub expectation_mismatch_count: usize,
}

impl SemanticDetailTelemetry {
    /// Validate non-silent alpha/honesty invariants and exact accounting laws
    /// before emitting JSONL.
    pub fn validate(&self) -> Result<(), String> {
        if self.repo.is_empty()
            || self.commit_sha.len() != 40
            || !self.commit_sha.bytes().all(|b| b.is_ascii_hexdigit())
            || !matches!(
                self.mir_dialect.as_str(),
                "mir_v1_strict" | "mir_v1_itree" | "mir_v2_tree_borrows"
            )
        {
            return Err("invalid repo, mir_dialect, or non-40-hex commit_sha".to_string());
        }
        if !self.source_url.starts_with("https://github.com/") {
            return Err("source_url must be a public https://github.com/ URL".to_string());
        }
        let non_zero_sha = !self.commit_sha.bytes().all(|b| b == b'0');
        if (self.build_freshness == "verified_at_head" || self.overall_status == "PASS")
            && !non_zero_sha
        {
            return Err("all-zero commit_sha forbidden for verified_at_head or PASS".to_string());
        }
        if !matches!(
            self.build_freshness.as_str(),
            "verified_at_head" | "failed_or_oom" | "timed_out" | "stale" | "not_run"
        ) {
            return Err(format!("invalid build_freshness {:?}", self.build_freshness));
        }
        match (self.build_freshness.as_str(), self.build_exit_code) {
            ("verified_at_head", c) if c != 0 => {
                return Err("verified_at_head forbids non-zero build_exit_code".to_string());
            }
            ("failed_or_oom" | "timed_out" | "not_run", 0) => {
                return Err("non-clean build_freshness forbids zero build_exit_code".to_string());
            }
            _ => {}
        }
        if !matches!(self.overall_status.as_str(), "PASS" | "FAIL" | "UNVERIFIED") {
            return Err(format!("invalid overall_status {:?}", self.overall_status));
        }
        let accounted_total = self
            .agree_count
            .checked_add(self.unsound_missed_fault_count)
            .and_then(|n| n.checked_add(self.value_mismatch_count))
            .and_then(|n| n.checked_add(self.sound_conservative_abstraction_count))
            .and_then(|n| n.checked_add(self.undeclared_ub_fault_count))
            .and_then(|n| n.checked_add(self.disclosed_gap_count))
            .and_then(|n| n.checked_add(self.degraded_count))
            .and_then(|n| n.checked_add(self.tool_error_count));
        if accounted_total != Some(self.compared_count)
            || self.panic_agreed_count > self.agree_count
            || self.expectation_mismatch_count > self.compared_count
            || self.kernel_checked_count > self.compared_count
        {
            return Err("inconsistent differential accounting counts".to_string());
        }
        let has_hard_failure = self.expectation_mismatch_count > 0
            || self.tool_error_count > 0
            || self.unsound_missed_fault_count > 0
            || self.value_mismatch_count > 0
            || self.undeclared_ub_fault_count > 0;
        if has_hard_failure && self.overall_status != "FAIL" {
            return Err(
                "overall_status must be FAIL when failure counters are non-zero".to_string()
            );
        }
        let has_miri_leg = self.legs.iter().any(|l| l == "miri_tree_borrows");
        let has_lean_leg = self
            .legs
            .iter()
            .any(|l| l == "lean_strict_verbatim" || l == "lean_compositional_itree");
        if self.overall_status == "PASS"
            && (self.compared_count == 0
                || has_hard_failure
                || self.degraded_count > 0
                || !has_miri_leg
                || !has_lean_leg
                || self.build_freshness != "verified_at_head"
                || self.build_exit_code != 0)
        {
            return Err(
                "cannot emit overall_status=PASS with failures, degraded legs, missing Miri/Lean leg, or unverified build"
                    .to_string(),
            );
        }
        Ok(())
    }

    pub fn to_json_line(&self) -> Result<String, String> {
        self.validate()?;
        let mut out = String::new();
        let _ = write!(
            out,
            "{{\"schema\":{},\"alpha_notice\":{},\"repo\":{},\"branch\":{},\"commit_sha\":{},\"commit_unix_ts\":{},\"mir_dialect\":{},\"environment_profile\":{},\"trust_tier\":{},\"build_freshness\":{},\"build_exit_code\":{},\"overall_status\":{},\"source_url\":{},\"evidence_blocks\":[{{\"domain\":\"differential_oracle\",\"evidence_grade\":\"empirical_difftest\",\"build_freshness\":{},\"build_exit_code\":{},\"overall_status\":{}}}],\"differential_runs\":[{{\"suite\":{},\"legs\":{},\"compared_count\":{},\"agree_count\":{},\"unsound_missed_fault_count\":{},\"value_mismatch_count\":{},\"kernel_checked_count\":{},\"sound_conservative_abstraction_count\":{},\"undeclared_ub_fault_count\":{},\"disclosed_gap_count\":{},\"degraded_count\":{},\"tool_error_count\":{},\"panic_agreed_count\":{},\"expectation_mismatch_count\":{},\"overall_status\":{}}}],\"known_bugs\":[]}}",
            json_str(SEMANTIC_DETAIL_SCHEMA),
            json_str(ALPHA_BANNER_DEFAULT),
            json_str(&self.repo),
            json_str(&self.branch),
            json_str(&self.commit_sha),
            self.commit_unix_ts,
            json_str(&self.mir_dialect),
            json_str(&self.environment_profile),
            json_str(TRUST_TIER_DEFAULT),
            json_str(&self.build_freshness),
            self.build_exit_code,
            json_str(&self.overall_status),
            json_str(&self.source_url),
            json_str(&self.build_freshness),
            self.build_exit_code,
            json_str(&self.overall_status),
            json_str(&self.suite),
            json_str_array(&self.legs),
            self.compared_count,
            self.agree_count,
            self.unsound_missed_fault_count,
            self.value_mismatch_count,
            self.kernel_checked_count,
            self.sound_conservative_abstraction_count,
            self.undeclared_ub_fault_count,
            self.disclosed_gap_count,
            self.degraded_count,
            self.tool_error_count,
            self.panic_agreed_count,
            self.expectation_mismatch_count,
            json_str(&self.overall_status),
        );
        Ok(out)
    }
}

/// Companion telemetry record disclosing harness mode, shadow-TB scope, gated
/// legs, and disambiguated delta counts (`no_silent_skip`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RealCrateDetailTelemetry {
    pub target_id: String,
    pub harness_mode: String,
    pub shadow_tb_scope: String,
    pub mir_eval_status: String,
    pub gated_legs: Vec<String>,
    pub recursive_validation_delta_count: usize,
    pub borrow_dialect_delta_count: usize,
    pub latent_layout_dependent_ub_count: usize,
    pub layout_dependent_value_divergence_count: usize,
}

impl RealCrateDetailTelemetry {
    pub fn to_json_line(&self) -> String {
        format!(
            "{{\"schema\":{},\"alpha_notice\":{},\"target_id\":{},\"harness_mode\":{},\"shadow_tb_scope\":{},\"mir_eval_status\":{},\"gated_legs\":{},\"recursive_validation_delta_count\":{},\"borrow_dialect_delta_count\":{},\"latent_layout_dependent_ub_count\":{},\"layout_dependent_value_divergence_count\":{}}}",
            json_str(REAL_CRATE_DETAIL_SCHEMA),
            json_str(ALPHA_BANNER_DEFAULT),
            json_str(&self.target_id),
            json_str(&self.harness_mode),
            json_str(&self.shadow_tb_scope),
            json_str(&self.mir_eval_status),
            json_str_array(&self.gated_legs),
            self.recursive_validation_delta_count,
            self.borrow_dialect_delta_count,
            self.latent_layout_dependent_ub_count,
            self.layout_dependent_value_divergence_count,
        )
    }
}
