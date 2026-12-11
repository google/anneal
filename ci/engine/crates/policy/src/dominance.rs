// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Joined `live_cfg ∪ candidate_cfg` dominance classifier.
//!
//! Any path owned/protected under EITHER `origin/main` (`live_cfg`) OR the
//! candidate commit (`candidate_cfg`) requires live owner approval, preventing
//! a candidate PR from weakening `.github/CODEOWNERS` or `checks.toml` to
//! bypass review.

use crate::PolicyError;
use crate::codeowners::{Codeowners, pattern_matches, validate_positive_pattern};

/// Single-revision ownership and TCB path configuration.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DominanceConfig {
    pub codeowners: Codeowners,
    pub extra_owned_patterns: Vec<String>,
}

impl DominanceConfig {
    /// Construct a `DominanceConfig` from parsed `Codeowners` and optional
    /// extra
    /// manifest `[tcb].owned_paths` positive patterns.
    pub fn new(
        codeowners: Codeowners,
        extra_owned_patterns: Vec<String>,
    ) -> Result<Self, PolicyError> {
        for (idx, pat) in extra_owned_patterns.iter().enumerate() {
            validate_positive_pattern(pat, idx + 1)?;
        }
        Ok(Self {
            codeowners,
            extra_owned_patterns,
        })
    }

    /// Returns true iff `path` is owned under either `CODEOWNERS` or
    /// `extra_owned_patterns`.
    pub fn is_owned_path(&self, path: &str) -> bool {
        if self.codeowners.is_owned(path) {
            return true;
        }
        let norm = path.trim_start_matches("./").trim_start_matches('/');
        if norm.is_empty() || norm.split('/').any(|s| s == "..") {
            return true; // Fail closed on suspicious paths.
        }
        self.extra_owned_patterns
            .iter()
            .any(|pat| pattern_matches(pat, norm))
    }
}

/// Union dominance classifier (`live_cfg ∪ candidate_cfg`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JoinedDominance {
    pub live: DominanceConfig,
    pub candidate: DominanceConfig,
}

/// Classification of a PR slice's changed path set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathClassification {
    pub owned_paths: Vec<String>,
    pub unowned_paths: Vec<String>,
    pub requires_owner_approval: bool,
}

impl JoinedDominance {
    pub fn new(live: DominanceConfig, candidate: DominanceConfig) -> Self {
        Self { live, candidate }
    }

    /// Returns true iff `path` is owned under `live_cfg` OR `candidate_cfg`.
    pub fn is_owned_path(&self, path: &str) -> bool {
        self.live.is_owned_path(path) || self.candidate.is_owned_path(path)
    }

    /// Classify all `changed_paths` into owned vs unowned sets under `live ∪
    /// candidate`.
    pub fn classify_paths(&self, changed_paths: &[String]) -> PathClassification {
        let mut owned_paths = Vec::new();
        let mut unowned_paths = Vec::new();
        for path in changed_paths {
            if self.is_owned_path(path) {
                owned_paths.push(path.clone());
            } else {
                unowned_paths.push(path.clone());
            }
        }
        let requires_owner_approval = !owned_paths.is_empty();
        PathClassification {
            owned_paths,
            unowned_paths,
            requires_owner_approval,
        }
    }
}

/// Verify that `.github/CODEOWNERS` covers every required executable CI/TCB
/// path.
pub fn audit_codeowners_coverage(
    codeowners: &Codeowners,
    required_paths: &[&str],
) -> Result<(), PolicyError> {
    for &path in required_paths {
        if !codeowners.is_owned(path) {
            return Err(PolicyError::UncoveredTcbPath(path.to_string()));
        }
    }
    Ok(())
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn joined_dominance_prevents_candidate_from_weakening_live_rules() {
        let live_co = Codeowners::parse("/.github/** @joshlf\n/ci/** @joshlf\n").unwrap();
        // Attacker tries to strip `/ci/**` from candidate CODEOWNERS
        let cand_co = Codeowners::parse("/.github/** @joshlf\n").unwrap();

        let joined = JoinedDominance::new(
            DominanceConfig::new(live_co, vec![]).unwrap(),
            DominanceConfig::new(cand_co, vec![]).unwrap(),
        );

        let cls = joined.classify_paths(&[
            "ci/engine/src/main.rs".to_string(),
            "theory/lemma.lean".to_string(),
        ]);
        assert!(cls.requires_owner_approval);
        assert_eq!(cls.owned_paths, vec!["ci/engine/src/main.rs"]);
        assert_eq!(cls.unowned_paths, vec!["theory/lemma.lean"]);
    }

    #[test]
    fn joined_dominance_also_enforces_newly_added_candidate_rules() {
        let live_co = Codeowners::parse("/.github/** @joshlf\n").unwrap();
        let cand_co = Codeowners::parse("/.github/** @joshlf\n/new_tcb/** @mdittmer\n").unwrap();

        let joined = JoinedDominance::new(
            DominanceConfig::new(live_co, vec![]).unwrap(),
            DominanceConfig::new(cand_co, vec![]).unwrap(),
        );

        assert!(joined.is_owned_path("new_tcb/verifier.rs"));
        assert!(!joined.is_owned_path("theory/proof.lean"));
    }

    #[test]
    fn codeowners_coverage_audit_catches_uncovered_tcb_path() {
        let co = Codeowners::parse("/.github/** @joshlf\n/ci/engine/** @joshlf\n").unwrap();
        assert!(
            audit_codeowners_coverage(&co, &[".github/workflows/ci-pr.yml", "ci/engine/Cargo.toml"])
                .is_ok()
        );
        assert!(matches!(
            audit_codeowners_coverage(&co, &[".github/workflows/ci-pr.yml", "ci/checks.toml"]),
            Err(PolicyError::UncoveredTcbPath(p)) if p == "ci/checks.toml"
        ));
    }
}
