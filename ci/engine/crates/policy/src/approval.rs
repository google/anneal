// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live GitHub GraphQL `mergeQueue.entries` owner + external-fork approval
//! evaluator.
//!
//! Enforces `spec/SPEC.md` §1(2) & §2.1(3) and `spec/EXTERNAL_CONTRACTS.md`
//! §1.2:
//! - External fork predicate:
//!   `isCrossRepository == true` OR `headRepositoryOwner == null` OR
//!   `headRepositoryOwner.login != repo_owner`.
//! - Live approval predicate:
//!   - Track latest non-`COMMENTED` review per owner in `owner_user_ids`.
//!   - Zero owners may have latest state `CHANGES_REQUESTED`.
//!   - At least one eligible owner must have latest state `APPROVED` on exact
//!     `headRefOid`.
//!   - Respects `allow_owner_self_approval`.

use std::collections::{BTreeMap, BTreeSet};

use serde::{Deserialize, Serialize};

use crate::PolicyError;
use crate::dominance::{JoinedDominance, PathClassification};

/// Top-level GitHub GraphQL response wrapper for `mergeQueue.entries`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MergeQueueGraphQlResponse {
    pub data: Option<GraphQlData>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GraphQlData {
    pub repository: Option<GraphQlRepository>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GraphQlRepository {
    #[serde(rename = "mergeQueue")]
    pub merge_queue: Option<GraphQlMergeQueue>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GraphQlMergeQueue {
    pub entries: GraphQlEntriesConnection,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GraphQlEntriesConnection {
    pub nodes: Vec<MergeQueueEntry>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MergeQueueEntry {
    pub position: u32,
    #[serde(rename = "headCommit")]
    pub head_commit: Option<CommitRef>,
    #[serde(rename = "baseCommit")]
    pub base_commit: Option<CommitRef>,
    #[serde(rename = "pullRequest")]
    pub pull_request: PullRequestNode,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CommitRef {
    pub oid: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RepoOwner {
    pub login: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PullRequestAuthor {
    #[serde(rename = "databaseId", default)]
    pub database_id: Option<u64>,
    #[serde(default)]
    pub login: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PullRequestNode {
    pub number: u64,
    #[serde(rename = "isCrossRepository")]
    pub is_cross_repository: bool,
    #[serde(rename = "headRefOid")]
    pub head_ref_oid: String,
    #[serde(rename = "headRepositoryOwner", default)]
    pub head_repository_owner: Option<RepoOwner>,
    #[serde(default)]
    pub author: Option<PullRequestAuthor>,
    pub reviews: ReviewsConnection,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReviewsConnection {
    pub nodes: Vec<ReviewNode>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum ReviewState {
    Approved,
    ChangesRequested,
    Commented,
    Dismissed,
    Pending,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReviewAuthor {
    #[serde(rename = "databaseId", default)]
    pub database_id: Option<u64>,
    #[serde(default)]
    pub login: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReviewNode {
    pub state: ReviewState,
    #[serde(default)]
    pub commit: Option<CommitRef>,
    #[serde(default)]
    pub author: Option<ReviewAuthor>,
}

impl MergeQueueGraphQlResponse {
    /// Parse raw JSON returned by GitHub's GraphQL API and extract sorted
    /// `MergeQueueEntry` nodes.
    pub fn parse_entries(json_str: &str) -> Result<Vec<MergeQueueEntry>, PolicyError> {
        let resp: Self = serde_json::from_str(json_str)
            .map_err(|e| PolicyError::GraphQlParse(e.to_string()))?;
        let mut entries = resp
            .data
            .and_then(|d| d.repository)
            .and_then(|r| r.merge_queue)
            .map(|mq| mq.entries.nodes)
            .ok_or_else(|| {
                PolicyError::GraphQlParse("missing data.repository.mergeQueue.entries".to_string())
            })?;
        entries.sort_by_key(|e| e.position);
        Ok(entries)
    }
}

/// Fail-closed external fork predicate per `spec/EXTERNAL_CONTRACTS.md` §1.2.
///
/// Returns `true` if `isCrossRepository == true`, OR `headRepositoryOwner` is
/// `None`
/// (deleted fork), OR `headRepositoryOwner.login != repo_owner`.
pub fn is_external_fork(pr: &PullRequestNode, repo_owner: &str) -> bool {
    if pr.is_cross_repository {
        return true;
    }
    let Some(head_owner) = &pr.head_repository_owner else {
        return true;
    };
    !head_owner.login.eq_ignore_ascii_case(repo_owner)
}

/// Outcome of evaluating live owner reviews on a single pull request.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PrApprovalOutcome {
    Approved {
        approving_owner_ids: Vec<u64>,
    },
    BlockedChangesRequested {
        blocking_owner_ids: Vec<u64>,
    },
    MissingCurrentHeadApproval,
}

impl PrApprovalOutcome {
    pub fn is_approved(&self) -> bool {
        matches!(self, Self::Approved { .. })
    }
}

/// Evaluate live owner reviews on `pr` against `owner_user_ids` and
/// `allow_owner_self_approval`.
pub fn evaluate_pr_approval(
    pr: &PullRequestNode,
    owner_user_ids: &[u64],
    allow_owner_self_approval: bool,
) -> PrApprovalOutcome {
    if pr.head_ref_oid.is_empty() || owner_user_ids.is_empty() {
        return PrApprovalOutcome::MissingCurrentHeadApproval;
    }

    let owner_set: BTreeSet<u64> = owner_user_ids.iter().copied().collect();

    // Track latest non-COMMENTED review per owner databaseId in chronological
    // order.
    let mut latest_by_owner: BTreeMap<u64, (ReviewState, Option<&str>, Option<&str>)> =
        BTreeMap::new();

    for review in &pr.reviews.nodes {
        if review.state == ReviewState::Commented {
            continue;
        }
        let Some(author) = &review.author else {
            continue;
        };
        let Some(uid) = author.database_id else {
            continue;
        };
        if !owner_set.contains(&uid) {
            continue;
        }
        let commit_oid = review.commit.as_ref().map(|c| c.oid.as_str());
        let login = author.login.as_deref();
        latest_by_owner.insert(uid, (review.state, commit_oid, login));
    }

    // Clause (a): ZERO owners may have active CHANGES_REQUESTED (on any
    // commit).
    let mut blocking = Vec::new();
    for (&uid, &(state, _, _)) in &latest_by_owner {
        if state == ReviewState::ChangesRequested {
            blocking.push(uid);
        }
    }
    if !blocking.is_empty() {
        return PrApprovalOutcome::BlockedChangesRequested {
            blocking_owner_ids: blocking,
        };
    }

    // Clause (b): AT LEAST ONE eligible owner must have latest state APPROVED
    // on exact headRefOid.
    let mut approving = Vec::new();
    for (&uid, &(state, commit_oid, reviewer_login)) in &latest_by_owner {
        if state != ReviewState::Approved {
            continue;
        }
        if commit_oid != Some(pr.head_ref_oid.as_str()) {
            continue;
        }
        if !allow_owner_self_approval && is_self_review(pr, uid, reviewer_login) {
            continue;
        }
        approving.push(uid);
    }

    if approving.is_empty() {
        PrApprovalOutcome::MissingCurrentHeadApproval
    } else {
        PrApprovalOutcome::Approved {
            approving_owner_ids: approving,
        }
    }
}

fn is_self_review(pr: &PullRequestNode, reviewer_uid: u64, reviewer_login: Option<&str>) -> bool {
    let Some(pr_author) = &pr.author else {
        return false;
    };
    if let Some(author_uid) = pr_author.database_id
        && author_uid == reviewer_uid
    {
        return true;
    }
    if let Some(rev_login) = reviewer_login
        && !pr_author.login.is_empty()
        && rev_login.eq_ignore_ascii_case(&pr_author.login)
    {
        return true;
    }
    false
}

/// Per-slice verdict inside a `merge_group` evaluation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SliceVerdict {
    pub pr_number: u64,
    pub head_ref_oid: String,
    pub is_external_fork: bool,
    pub classification: PathClassification,
    pub approval_required: bool,
    pub approval_outcome: Option<PrApprovalOutcome>,
    pub approved: bool,
}

/// Aggregate verdict across all queued PR slices in a `merge_group`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MergeQueueVerdict {
    pub tcb_approved: bool,
    pub slices: Vec<SliceVerdict>,
}

/// Evaluate every queued PR slice against joined `live ∪ candidate` dominance,
/// external-fork
/// rules, and live owner approvals.
pub fn evaluate_merge_queue_entries(
    entries_with_paths: &[(&MergeQueueEntry, &[String])],
    dominance: &JoinedDominance,
    repo_owner: &str,
    owner_user_ids: &[u64],
    allow_owner_self_approval: bool,
) -> MergeQueueVerdict {
    if entries_with_paths.is_empty() {
        // Fail closed: an empty merge_group with no attributable slices is
        // never approved.
        return MergeQueueVerdict {
            tcb_approved: false,
            slices: Vec::new(),
        };
    }

    let mut slices = Vec::with_capacity(entries_with_paths.len());
    let mut all_ok = true;

    for &(entry, changed_paths) in entries_with_paths {
        let pr = &entry.pull_request;
        let external_fork = is_external_fork(pr, repo_owner);
        let classification = dominance.classify_paths(changed_paths);
        let approval_required = external_fork || classification.requires_owner_approval;

        let (approval_outcome, approved) = if approval_required {
            let outcome = evaluate_pr_approval(pr, owner_user_ids, allow_owner_self_approval);
            let ok = outcome.is_approved();
            (Some(outcome), ok)
        } else {
            (None, true)
        };

        if !approved {
            all_ok = false;
        }

        slices.push(SliceVerdict {
            pr_number: pr.number,
            head_ref_oid: pr.head_ref_oid.clone(),
            is_external_fork: external_fork,
            classification,
            approval_required,
            approval_outcome,
            approved,
        });
    }

    MergeQueueVerdict {
        tcb_approved: all_ok,
        slices,
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::codeowners::Codeowners;
    use crate::dominance::DominanceConfig;

    fn mk_review(uid: u64, login: &str, state: ReviewState, oid: &str) -> ReviewNode {
        ReviewNode {
            state,
            commit: Some(CommitRef {
                oid: oid.to_string(),
            }),
            author: Some(ReviewAuthor {
                database_id: Some(uid),
                login: Some(login.to_string()),
            }),
        }
    }

    fn mk_pr(
        number: u64,
        is_cross: bool,
        head_owner: Option<&str>,
        author_login: &str,
        head_oid: &str,
        reviews: Vec<ReviewNode>,
    ) -> PullRequestNode {
        PullRequestNode {
            number,
            is_cross_repository: is_cross,
            head_ref_oid: head_oid.to_string(),
            head_repository_owner: head_owner.map(|l| RepoOwner {
                login: l.to_string(),
            }),
            author: Some(PullRequestAuthor {
                database_id: None,
                login: author_login.to_string(),
            }),
            reviews: ReviewsConnection { nodes: reviews },
        }
    }

    #[test]
    fn external_fork_predicate_handles_cross_repo_null_owner_and_mismatched_owner() {
        let same = mk_pr(1, false, Some("google"), "alice", "aaa", vec![]);
        assert!(!is_external_fork(&same, "google"));

        let cross = mk_pr(2, true, Some("google"), "alice", "aaa", vec![]);
        assert!(is_external_fork(&cross, "google"));

        let deleted_fork = mk_pr(3, false, None, "alice", "aaa", vec![]);
        assert!(is_external_fork(&deleted_fork, "google"));

        let other_owner = mk_pr(4, false, Some("attacker"), "attacker", "aaa", vec![]);
        assert!(is_external_fork(&other_owner, "google"));
    }

    #[test]
    fn approval_tracks_latest_non_commented_review_and_exact_head_oid() {
        let owners = [1001, 1002, 1003];
        let head = "1111111111111111111111111111111111111111";
        let old = "0000000000000000000000000000000000000000";

        // Approved on exact head, followed by COMMENTED -> still APPROVED
        let pr_ok = mk_pr(
            10,
            false,
            Some("google"),
            "contrib",
            head,
            vec![
                mk_review(1001, "joshlf", ReviewState::Approved, head),
                mk_review(1001, "joshlf", ReviewState::Commented, head),
            ],
        );
        assert!(evaluate_pr_approval(&pr_ok, &owners, false).is_approved());

        // Approved on old commit -> NOT approved
        let pr_stale = mk_pr(
            11,
            false,
            Some("google"),
            "contrib",
            head,
            vec![mk_review(1001, "joshlf", ReviewState::Approved, old)],
        );
        assert_eq!(
            evaluate_pr_approval(&pr_stale, &owners, false),
            PrApprovalOutcome::MissingCurrentHeadApproval
        );

        // Approved then DISMISSED -> revoked!
        let pr_dismissed = mk_pr(
            12,
            false,
            Some("google"),
            "contrib",
            head,
            vec![
                mk_review(1001, "joshlf", ReviewState::Approved, head),
                mk_review(1001, "joshlf", ReviewState::Dismissed, head),
            ],
        );
        assert_eq!(
            evaluate_pr_approval(&pr_dismissed, &owners, false),
            PrApprovalOutcome::MissingCurrentHeadApproval
        );

        // One owner APPROVED, another owner CHANGES_REQUESTED -> BLOCKED!
        let pr_blocked = mk_pr(
            13,
            false,
            Some("google"),
            "contrib",
            head,
            vec![
                mk_review(1001, "joshlf", ReviewState::Approved, head),
                mk_review(1002, "jswrenn", ReviewState::ChangesRequested, old),
            ],
        );
        assert_eq!(
            evaluate_pr_approval(&pr_blocked, &owners, false),
            PrApprovalOutcome::BlockedChangesRequested {
                blocking_owner_ids: vec![1002]
            }
        );

        // Non-owner approval is ignored
        let pr_non_owner = mk_pr(
            14,
            false,
            Some("google"),
            "contrib",
            head,
            vec![mk_review(9999, "random", ReviewState::Approved, head)],
        );
        assert_eq!(
            evaluate_pr_approval(&pr_non_owner, &owners, false),
            PrApprovalOutcome::MissingCurrentHeadApproval
        );
    }

    #[test]
    fn respects_allow_owner_self_approval_flag() {
        let owners = [1001, 1002];
        let head = "2222222222222222222222222222222222222222";
        let self_pr = mk_pr(
            20,
            false,
            Some("google"),
            "joshlf",
            head,
            vec![mk_review(1001, "joshlf", ReviewState::Approved, head)],
        );

        assert_eq!(
            evaluate_pr_approval(&self_pr, &owners, false),
            PrApprovalOutcome::MissingCurrentHeadApproval
        );
        assert!(evaluate_pr_approval(&self_pr, &owners, true).is_approved());
    }

    #[test]
    fn merge_queue_requires_approval_for_external_fork_even_on_unowned_paths() {
        let co = Codeowners::parse("/ci/** @joshlf\n").unwrap();
        let dom = JoinedDominance::new(
            DominanceConfig::new(co.clone(), vec![]).unwrap(),
            DominanceConfig::new(co, vec![]).unwrap(),
        );
        let head = "3333333333333333333333333333333333333333";

        let same_repo_unowned = MergeQueueEntry {
            position: 1,
            head_commit: None,
            base_commit: None,
            pull_request: mk_pr(30, false, Some("google"), "contrib", head, vec![]),
        };
        let unowned_paths = vec!["theory/foo.lean".to_string()];
        let v1 = evaluate_merge_queue_entries(
            &[(&same_repo_unowned, &unowned_paths)],
            &dom,
            "google",
            &[1001],
            false,
        );
        assert!(v1.tcb_approved);
        assert!(!v1.slices[0].approval_required);

        let fork_unowned = MergeQueueEntry {
            position: 1,
            head_commit: None,
            base_commit: None,
            pull_request: mk_pr(31, true, Some("forkuser"), "forkuser", head, vec![]),
        };
        let v2 = evaluate_merge_queue_entries(
            &[(&fork_unowned, &unowned_paths)],
            &dom,
            "google",
            &[1001],
            false,
        );
        assert!(!v2.tcb_approved);
        assert!(v2.slices[0].approval_required);
        assert!(v2.slices[0].is_external_fork);
    }

    #[test]
    fn parses_raw_graphql_json_response() {
        let raw = r#"{
            "data": {
                "repository": {
                    "mergeQueue": {
                        "entries": {
                            "nodes": [
                                {
                                    "position": 2,
                                    "headCommit": { "oid": "bbbb" },
                                    "baseCommit": { "oid": "aaaa" },
                                    "pullRequest": {
                                        "number": 42,
                                        "isCrossRepository": false,
                                        "headRefOid": "cccc",
                                        "headRepositoryOwner": { "login": "google" },
                                        "author": { "login": "alice" },
                                        "reviews": {
                                            "nodes": [
                                                {
                                                    "state": "APPROVED",
                                                    "commit": { "oid": "cccc" },
                                                    "author": { "databaseId": 1001, "login": "joshlf" }
                                                }
                                            ]
                                        }
                                    }
                                }
                            ]
                        }
                    }
                }
            }
        }"#;

        let entries = MergeQueueGraphQlResponse::parse_entries(raw).unwrap();
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].pull_request.number, 42);
        assert!(evaluate_pr_approval(&entries[0].pull_request, &[1001], false).is_approved());

        // Self-approval denied via `author.databaseId` even if login were
        // absent/renamed,
        // and bot PRs returning empty `{}` for `author { ... on User {
        // databaseId login } }` parse cleanly.
        let self_by_id = r#"{
            "data": {
                "repository": {
                    "mergeQueue": {
                        "entries": {
                            "nodes": [
                                {
                                    "position": 1,
                                    "headCommit": { "oid": "bbbb" },
                                    "baseCommit": { "oid": "aaaa" },
                                    "pullRequest": {
                                        "number": 43,
                                        "isCrossRepository": false,
                                        "headRefOid": "cccc",
                                        "headRepositoryOwner": { "login": "google" },
                                        "author": { "databaseId": 1001, "login": "old-handle" },
                                        "reviews": {
                                            "nodes": [
                                                {
                                                    "state": "APPROVED",
                                                    "commit": { "oid": "cccc" },
                                                    "author": { "databaseId": 1001, "login": "new-handle" }
                                                }
                                            ]
                                        }
                                    }
                                },
                                {
                                    "position": 2,
                                    "headCommit": { "oid": "dddd" },
                                    "baseCommit": { "oid": "bbbb" },
                                    "pullRequest": {
                                        "number": 44,
                                        "isCrossRepository": false,
                                        "headRefOid": "eeee",
                                        "headRepositoryOwner": { "login": "google" },
                                        "author": {},
                                        "reviews": {
                                            "nodes": [
                                                {
                                                    "state": "APPROVED",
                                                    "commit": { "oid": "eeee" },
                                                    "author": { "databaseId": 1001, "login": "joshlf" }
                                                }
                                            ]
                                        }
                                    }
                                }
                            ]
                        }
                    }
                }
            }
        }"#;
        let parsed = MergeQueueGraphQlResponse::parse_entries(self_by_id).unwrap();
        assert_eq!(parsed.len(), 2);
        assert_eq!(
            evaluate_pr_approval(&parsed[0].pull_request, &[1001], false),
            PrApprovalOutcome::MissingCurrentHeadApproval
        );
        assert!(evaluate_pr_approval(&parsed[0].pull_request, &[1001], true).is_approved());
        assert!(evaluate_pr_approval(&parsed[1].pull_request, &[1001], false).is_approved());
    }

    #[test]
    fn changes_requested_cleared_by_later_approval_or_dismissal() {
        let owners = [1001, 1002];
        let head = "4444444444444444444444444444444444444444";
        let old = "0000000000000000000000000000000000000000";

        // Owner 1001 requested changes on old commit, then approved exact head
        // -> APPROVED
        let pr_resolved = mk_pr(
            50,
            false,
            Some("google"),
            "contrib",
            head,
            vec![
                mk_review(1001, "joshlf", ReviewState::ChangesRequested, old),
                mk_review(1001, "joshlf", ReviewState::Approved, head),
            ],
        );
        assert!(evaluate_pr_approval(&pr_resolved, &owners, false).is_approved());

        // Owner 1001 requested changes then dismissed; owner 1002 approved head
        // -> APPROVED
        let pr_dismissed_cr = mk_pr(
            51,
            false,
            Some("google"),
            "contrib",
            head,
            vec![
                mk_review(1001, "joshlf", ReviewState::ChangesRequested, old),
                mk_review(1001, "joshlf", ReviewState::Dismissed, old),
                mk_review(1002, "jswrenn", ReviewState::Approved, head),
            ],
        );
        assert!(evaluate_pr_approval(&pr_dismissed_cr, &owners, false).is_approved());
    }
}
