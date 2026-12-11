// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Deterministic SHA-256 Merkle tree hashing directly over `git ls-tree -r -z`
//! records.

use anneal_ci_model::hex_encode;
use sha2::{Digest as _, Sha256};

use crate::GitBareError;

/// Single entry emitted by `git ls-tree -r -z <rev>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TreeEntry {
    pub mode: String,
    pub obj_type: String,
    pub oid: String,
    pub path: String,
}

/// Parse NUL-delimited `git ls-tree -r -z` output into structured `TreeEntry`
/// records.
pub fn parse_ls_tree_z(raw: &[u8]) -> Result<Vec<TreeEntry>, GitBareError> {
    let mut entries = Vec::new();
    for record in raw.split(|&b| b == 0) {
        if record.is_empty() {
            continue;
        }
        let Some(tab_pos) = record.iter().position(|&b| b == b'\t') else {
            return Err(GitBareError::MalformedOutput(
                "ls-tree record missing tab separator".to_string(),
            ));
        };
        let header = std::str::from_utf8(&record[..tab_pos])
            .map_err(|e| GitBareError::MalformedOutput(e.to_string()))?;
        let path = std::str::from_utf8(&record[tab_pos + 1..])
            .map_err(|e| GitBareError::MalformedOutput(format!("non-UTF-8 tree path: {e}")))?
            .to_string();

        let mut parts = header.split(' ');
        let mode = parts
            .next()
            .ok_or_else(|| GitBareError::MalformedOutput("missing mode".to_string()))?;
        let obj_type = parts
            .next()
            .ok_or_else(|| GitBareError::MalformedOutput("missing object type".to_string()))?;
        let oid = parts
            .next()
            .ok_or_else(|| GitBareError::MalformedOutput("missing object id".to_string()))?;
        if parts.next().is_some() {
            return Err(GitBareError::MalformedOutput(format!(
                "unexpected extra fields in ls-tree header: `{header}`"
            )));
        }

        entries.push(TreeEntry {
            mode: mode.to_string(),
            obj_type: obj_type.to_string(),
            oid: oid.to_string(),
            path,
        });
    }
    Ok(entries)
}

/// Compute a deterministic, domain-separated binary SHA-256 Merkle root over
/// `entries`.
///
/// Entries are canonically sorted by raw UTF-8 path bytes before hashing.
/// Leaf hash: `SHA256(0x00 || mode || 0x00 || obj_type || 0x00 || oid || 0x00
/// || path)`.
/// Internal node: `SHA256(0x01 || left_32B || right_32B)` using power-of-two
/// splitting.
/// Empty set: `SHA256(0x02 || "anneal-empty-merkle-tree")`.
pub fn merkle_hash_entries(entries: &[TreeEntry]) -> String {
    let mut sorted: Vec<&TreeEntry> = entries.iter().collect();
    sorted.sort_by(|a, b| a.path.as_bytes().cmp(b.path.as_bytes()));

    let leaves: Vec<[u8; 32]> = sorted.iter().map(|e| hash_leaf(e)).collect();
    let root = merkle_root(&leaves);
    hex_encode(&root)
}

fn hash_leaf(entry: &TreeEntry) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update([0x00u8]);
    hasher.update(entry.mode.as_bytes());
    hasher.update([0x00u8]);
    hasher.update(entry.obj_type.as_bytes());
    hasher.update([0x00u8]);
    hasher.update(entry.oid.as_bytes());
    hasher.update([0x00u8]);
    hasher.update(entry.path.as_bytes());
    hasher.finalize().into()
}

fn merkle_root(leaves: &[[u8; 32]]) -> [u8; 32] {
    match leaves.len() {
        0 => {
            let mut hasher = Sha256::new();
            hasher.update([0x02u8]);
            hasher.update(b"anneal-empty-merkle-tree");
            hasher.finalize().into()
        }
        1 => leaves[0],
        n => {
            // Largest power of two strictly less than `n` (RFC 6962 style
            // canonical split).
            let k = largest_power_of_two_less_than(n);
            let left = merkle_root(&leaves[..k]);
            let right = merkle_root(&leaves[k..]);
            let mut hasher = Sha256::new();
            hasher.update([0x01u8]);
            hasher.update(left);
            hasher.update(right);
            hasher.finalize().into()
        }
    }
}

fn largest_power_of_two_less_than(n: usize) -> usize {
    debug_assert!(n >= 2);
    let mut k = 1usize;
    while (k << 1) < n {
        k <<= 1;
    }
    k
}

/// Match a repository-relative path against a selector pattern (`file`, `dir/`,
/// `dir/**`, `**/*.rs`).
pub fn path_matches_selector(path: &str, selector: &str) -> bool {
    let norm_path = path.trim_start_matches('/');
    let norm_sel = selector.trim_start_matches('/');
    if norm_sel.is_empty() {
        return false;
    }
    if let Some(dir_prefix) = norm_sel.strip_suffix('/') {
        return norm_path == dir_prefix
            || norm_path
                .strip_prefix(dir_prefix)
                .is_some_and(|rest| rest.starts_with('/'));
    }
    if let Some(dir_prefix) = norm_sel.strip_suffix("/**") {
        return norm_path == dir_prefix
            || norm_path
                .strip_prefix(dir_prefix)
                .is_some_and(|rest| rest.starts_with('/'));
    }
    let path_segs: Vec<&str> = norm_path.split('/').collect();
    let pat_segs: Vec<&str> = norm_sel.split('/').collect();
    glob_segments_match(&pat_segs, &path_segs)
}

fn glob_segments_match(pat: &[&str], path: &[&str]) -> bool {
    let m = pat.len();
    let n = path.len();
    let mut dp = vec![vec![false; n + 1]; m + 1];
    dp[0][0] = true;
    for i in 1..=m {
        if pat[i - 1] == "**" {
            dp[i][0] = dp[i - 1][0];
        }
    }
    for i in 1..=m {
        for j in 1..=n {
            if pat[i - 1] == "**" {
                dp[i][j] = dp[i - 1][j] || dp[i][j - 1];
            } else if glob_segment_match(pat[i - 1], path[j - 1]) {
                dp[i][j] = dp[i - 1][j - 1];
            }
        }
    }
    dp[m][n]
}

fn glob_segment_match(pat: &str, text: &str) -> bool {
    let p: Vec<char> = pat.chars().collect();
    let t: Vec<char> = text.chars().collect();
    let m = p.len();
    let n = t.len();
    let mut dp = vec![vec![false; n + 1]; m + 1];
    dp[0][0] = true;
    for i in 1..=m {
        if p[i - 1] == '*' {
            dp[i][0] = dp[i - 1][0];
        }
    }
    for i in 1..=m {
        for j in 1..=n {
            if p[i - 1] == '*' {
                dp[i][j] = dp[i - 1][j] || dp[i][j - 1];
            } else if p[i - 1] == '?' || p[i - 1] == t[j - 1] {
                dp[i][j] = dp[i - 1][j - 1];
            }
        }
    }
    dp[m][n]
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use crate::BareRepo;
    use crate::test_helpers::{SyntheticEntry, create_commit};

    #[test]
    fn merkle_hash_is_deterministic_and_sensitive_to_mode_and_content() {
        let dir = tempfile::tempdir().unwrap();
        let repo = BareRepo::init_bare(dir.path()).unwrap();

        let c1 = create_commit(
            &repo,
            &[],
            &[
                SyntheticEntry {
                    mode: "100644",
                    path: "a/file.rs",
                    content: b"fn main() {}",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "b/lib.rs",
                    content: b"pub fn x() {}",
                },
            ],
            "c1",
        );

        // Same content, executable bit changed on a/file.rs
        let c2 = create_commit(
            &repo,
            &[],
            &[
                SyntheticEntry {
                    mode: "100755",
                    path: "a/file.rs",
                    content: b"fn main() {}",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "b/lib.rs",
                    content: b"pub fn x() {}",
                },
            ],
            "c2",
        );

        let h1 = repo.merkle_hash_tree(&c1).unwrap();
        let h1_again = repo.merkle_hash_tree(&c1).unwrap();
        let h2 = repo.merkle_hash_tree(&c2).unwrap();

        assert_eq!(h1.len(), 64);
        assert_eq!(h1, h1_again);
        assert_ne!(h1, h2, "mode change must alter Merkle hash");

        // Selector scoping ignores untouched subtree
        let b1 = repo.merkle_hash_selectors(&c1, &["b/**"]).unwrap();
        let b2 = repo.merkle_hash_selectors(&c2, &["b/**"]).unwrap();
        assert_eq!(b1, b2);

        let a1 = repo.merkle_hash_selectors(&c1, &["a/**"]).unwrap();
        let a2 = repo.merkle_hash_selectors(&c2, &["a/**"]).unwrap();
        assert_ne!(a1, a2);
    }
}
