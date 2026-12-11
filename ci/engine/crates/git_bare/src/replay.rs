// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `CommitSliceReplayer`: checkout-free per-PR-slice changed-path attribution
//! on
//! `merge_group` commits using `git merge-tree --write-tree` + `git diff-tree`.

use std::collections::BTreeSet;

use crate::{BareRepo, GitBareError};

/// Single ordered PR slice from GitHub's `mergeQueue.entries`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SliceInput {
    pub pr_number: u64,
    pub head_ref_oid: String,
}

/// Result of replaying one queued PR slice on top of the cumulative merge-group
/// state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReplayedSlice {
    pub pr_number: u64,
    pub head_ref_oid: String,
    pub tree_oid: String,
    pub changed_paths: Vec<String>,
}

/// Checkout-free merge-queue slice replayer backed by a hardened `BareRepo`.
pub struct CommitSliceReplayer<'a> {
    repo: &'a BareRepo,
}

impl<'a> CommitSliceReplayer<'a> {
    pub fn new(repo: &'a BareRepo) -> Self {
        Self { repo }
    }

    /// Sequentially replay `slices` onto `base_commit` using `git merge-tree
    /// --write-tree`
    /// and extract each slice's exact changed paths via `git diff-tree`.
    ///
    /// If `expected_merge_group_commit` is `Some(mg_oid)`, verifies that the
    /// final replayed
    /// tree OID matches `{mg_oid}^{tree}` byte-for-byte, failing closed on any
    /// discrepancy.
    pub fn replay(
        &self,
        base_commit: &str,
        slices: &[SliceInput],
        expected_merge_group_commit: Option<&str>,
    ) -> Result<Vec<ReplayedSlice>, GitBareError> {
        let mut current_commit = self.repo.rev_parse(base_commit)?;
        let mut current_tree = self.repo.rev_parse(&format!("{current_commit}^{{tree}}"))?;
        let mut results = Vec::with_capacity(slices.len());

        for slice in slices {
            let head_oid = self.repo.rev_parse(&slice.head_ref_oid)?;

            // Perform checkout-free 3-way merge directly in the bare object
            // store.
            let output = self.repo.run_git_raw(&[
                "merge-tree",
                "--write-tree",
                "--no-messages",
                &current_commit,
                &head_oid,
            ])?;
            if !output.status.success() {
                return Err(GitBareError::SliceReplayFailed {
                    pr_number: slice.pr_number,
                    head_ref_oid: head_oid,
                    detail: format!(
                        "git merge-tree --write-tree failed (status {:?}): {} {}",
                        output.status.code(),
                        String::from_utf8_lossy(&output.stdout).trim(),
                        String::from_utf8_lossy(&output.stderr).trim()
                    ),
                });
            }

            let stdout = String::from_utf8(output.stdout)
                .map_err(|e| GitBareError::MalformedOutput(e.to_string()))?;
            let new_tree = stdout
                .lines()
                .next()
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| {
                    GitBareError::MalformedOutput("empty tree OID from git merge-tree".to_string())
                })?
                .to_string();

            // Extract exact changed paths between previous cumulative tree and
            // new tree.
            // `--no-renames` ensures moves between owned/unowned paths emit
            // BOTH old and new paths.
            let diff_bytes = self.repo.run_git(&[
                "diff-tree",
                "-r",
                "--no-commit-id",
                "--name-only",
                "--no-renames",
                "-z",
                &current_tree,
                &new_tree,
            ])?;

            let mut path_set = BTreeSet::new();
            for raw_path in diff_bytes.split(|&b| b == 0) {
                if raw_path.is_empty() {
                    continue;
                }
                let path = std::str::from_utf8(raw_path)
                    .map_err(|e| GitBareError::MalformedOutput(format!("non-UTF-8 diff path: {e}")))?;
                path_set.insert(path.to_string());
            }

            // Create a synthetic parent-linked commit in the bare object store
            // so subsequent
            // slices compute the proper merge-base.
            let next_commit =
                self.create_replay_commit(&new_tree, &current_commit, &head_oid, slice.pr_number)?;

            results.push(ReplayedSlice {
                pr_number: slice.pr_number,
                head_ref_oid: head_oid,
                tree_oid: new_tree.clone(),
                changed_paths: path_set.into_iter().collect(),
            });

            current_commit = next_commit;
            current_tree = new_tree;
        }

        if let Some(expected_mg) = expected_merge_group_commit {
            let expected_tree = self.repo.rev_parse(&format!("{expected_mg}^{{tree}}"))?;
            if current_tree != expected_tree {
                return Err(GitBareError::MergeGroupTreeMismatch {
                    replayed_tree: current_tree,
                    expected_tree,
                });
            }
        }

        Ok(results)
    }

    fn create_replay_commit(
        &self,
        tree_oid: &str,
        parent1: &str,
        parent2: &str,
        pr_number: u64,
    ) -> Result<String, GitBareError> {
        let mut cmd = self.repo.hardened_command();
        cmd.args([
            "commit-tree",
            tree_oid,
            "-p",
            parent1,
            "-p",
            parent2,
            "-m",
            &format!("anneal-ci replay slice #{pr_number}"),
        ])
        .env("GIT_AUTHOR_NAME", "anneal-ci")
        .env("GIT_AUTHOR_EMAIL", "anneal-ci@invalid")
        .env("GIT_AUTHOR_DATE", "1700000000 +0000")
        .env("GIT_COMMITTER_NAME", "anneal-ci")
        .env("GIT_COMMITTER_EMAIL", "anneal-ci@invalid")
        .env("GIT_COMMITTER_DATE", "1700000000 +0000");

        let output = cmd.output()?;
        if !output.status.success() {
            return Err(GitBareError::GitCommandFailed {
                args: format!("commit-tree {tree_oid}"),
                status: output.status.code(),
                stderr: String::from_utf8_lossy(&output.stderr).trim().to_string(),
            });
        }
        let oid = String::from_utf8(output.stdout)
            .map_err(|e| GitBareError::MalformedOutput(e.to_string()))?
            .trim()
            .to_string();
        Ok(oid)
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::test_helpers::{SyntheticEntry, create_commit};

    #[test]
    fn replays_multi_pr_merge_group_and_attributes_paths_per_slice() {
        let dir = tempfile::tempdir().unwrap();
        let repo = BareRepo::init_bare(dir.path()).unwrap();

        let base = create_commit(
            &repo,
            &[],
            &[
                SyntheticEntry {
                    mode: "100644",
                    path: "trusted/core.rs",
                    content: b"pub fn base() {}",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "theory/a.lean",
                    content: b"def a := 1",
                },
            ],
            "base",
        );

        // PR #101 modifies only unowned theory/a.lean
        let pr101 = create_commit(
            &repo,
            &[&base],
            &[
                SyntheticEntry {
                    mode: "100644",
                    path: "trusted/core.rs",
                    content: b"pub fn base() {}",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "theory/a.lean",
                    content: b"def a := 2",
                },
            ],
            "PR 101",
        );

        // PR #102 modifies owned trusted/core.rs and adds ci/checks.toml
        let pr102 = create_commit(
            &repo,
            &[&base],
            &[
                SyntheticEntry {
                    mode: "100644",
                    path: "trusted/core.rs",
                    content: b"pub fn base() { /* updated */ }",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "theory/a.lean",
                    content: b"def a := 1",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "ci/checks.toml",
                    content: b"schema_version = 2\n",
                },
            ],
            "PR 102",
        );

        // Expected merge_group commit combining both PRs
        let mg_expected = create_commit(
            &repo,
            &[&base, &pr101, &pr102],
            &[
                SyntheticEntry {
                    mode: "100644",
                    path: "trusted/core.rs",
                    content: b"pub fn base() { /* updated */ }",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "theory/a.lean",
                    content: b"def a := 2",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "ci/checks.toml",
                    content: b"schema_version = 2\n",
                },
            ],
            "merge_group",
        );

        let slices = vec![
            SliceInput {
                pr_number: 101,
                head_ref_oid: pr101,
            },
            SliceInput {
                pr_number: 102,
                head_ref_oid: pr102,
            },
        ];

        let replayed = repo
            .slice_replayer()
            .replay(&base, &slices, Some(&mg_expected))
            .unwrap();

        assert_eq!(replayed.len(), 2);
        assert_eq!(replayed[0].pr_number, 101);
        assert_eq!(replayed[0].changed_paths, vec!["theory/a.lean"]);
        assert_eq!(replayed[1].pr_number, 102);
        assert_eq!(
            replayed[1].changed_paths,
            vec!["ci/checks.toml", "trusted/core.rs"]
        );

        // Tampered merge_group commit with an extra unattributed file MUST fail
        // closed!
        let mg_tampered = create_commit(
            &repo,
            &[&base],
            &[
                SyntheticEntry {
                    mode: "100644",
                    path: "trusted/core.rs",
                    content: b"pub fn base() { /* updated */ }",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "theory/a.lean",
                    content: b"def a := 2",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "ci/checks.toml",
                    content: b"schema_version = 2\n",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "sneaky.rs",
                    content: b"fn backdoor() {}",
                },
            ],
            "tampered mg",
        );

        let err = repo
            .slice_replayer()
            .replay(&base, &slices, Some(&mg_tampered))
            .unwrap_err();
        assert!(matches!(err, GitBareError::MergeGroupTreeMismatch { .. }));
    }

    #[test]
    fn fails_closed_on_merge_conflict() {
        let dir = tempfile::tempdir().unwrap();
        let repo = BareRepo::init_bare(dir.path()).unwrap();

        let base = create_commit(
            &repo,
            &[],
            &[SyntheticEntry {
                mode: "100644",
                path: "file.txt",
                content: b"line1\n",
            }],
            "base",
        );
        let pr1 = create_commit(
            &repo,
            &[&base],
            &[SyntheticEntry {
                mode: "100644",
                path: "file.txt",
                content: b"pr1-change\n",
            }],
            "pr1",
        );
        let pr2 = create_commit(
            &repo,
            &[&base],
            &[SyntheticEntry {
                mode: "100644",
                path: "file.txt",
                content: b"pr2-conflict\n",
            }],
            "pr2",
        );

        let err = repo
            .slice_replayer()
            .replay(
                &base,
                &[
                    SliceInput {
                        pr_number: 1,
                        head_ref_oid: pr1,
                    },
                    SliceInput {
                        pr_number: 2,
                        head_ref_oid: pr2,
                    },
                ],
                None,
            )
            .unwrap_err();
        assert!(matches!(
            err,
            GitBareError::SliceReplayFailed { pr_number: 2, .. }
        ));
    }

    #[test]
    fn rename_emits_both_source_and_destination_paths() {
        let dir = tempfile::tempdir().unwrap();
        let repo = BareRepo::init_bare(dir.path()).unwrap();

        let base = create_commit(
            &repo,
            &[],
            &[SyntheticEntry {
                mode: "100644",
                path: "trusted/secret.rs",
                content: b"pub const MAGIC: u64 = 42;\n",
            }],
            "base",
        );
        let renamed = create_commit(
            &repo,
            &[&base],
            &[SyntheticEntry {
                mode: "100644",
                path: "theory/moved.rs",
                content: b"pub const MAGIC: u64 = 42;\n",
            }],
            "rename",
        );
        let replayed = repo
            .slice_replayer()
            .replay(
                &base,
                &[SliceInput {
                    pr_number: 77,
                    head_ref_oid: renamed,
                }],
                None,
            )
            .unwrap();
        assert_eq!(
            replayed[0].changed_paths,
            vec!["theory/moved.rs", "trusted/secret.rs"]
        );
    }
}
