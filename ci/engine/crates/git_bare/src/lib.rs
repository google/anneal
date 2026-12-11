// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Checkout-free hardened bare Git operations for `anneal-ci`.
//!
//! Every `git` subprocess unconditionally passes:
//! - `-c core.hooksPath=/dev/null`
//! - `-c core.fsmonitor=false`
//! - `-c core.symlinks=false`
//! - `-c protocol.file.allow=never`
//!
//! It also isolates environment config via `GIT_CONFIG_NOSYSTEM=1`,
//! `GIT_CONFIG_GLOBAL=/dev/null`, and `GIT_TERMINAL_PROMPT=0`.

pub mod merkle;
pub mod overrides;
pub mod replay;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use base64::Engine as _;
use base64::engine::general_purpose::STANDARD as BASE64_STD;
use thiserror::Error;

pub use merkle::{TreeEntry, merkle_hash_entries, path_matches_selector};
pub use overrides::{ForbiddenKind, ForbiddenOverride, scan_tree_entries};
pub use replay::{CommitSliceReplayer, ReplayedSlice, SliceInput};

/// Mandatory hardening flags prepended to every `git` invocation.
pub const HARDENED_GIT_ARGS: &[&str] = &[
    "-c",
    "core.hooksPath=/dev/null",
    "-c",
    "core.fsmonitor=false",
    "-c",
    "core.symlinks=false",
    "-c",
    "protocol.file.allow=never",
];

/// Maximum blob size read in memory when inspecting symlink targets (64 KiB).
const MAX_SYMLINK_TARGET_BYTES: usize = 64 * 1024;

#[derive(Debug, Error)]
pub enum GitBareError {
    #[error("I/O error invoking git: {0}")]
    Io(#[from] std::io::Error),

    #[error("git command `{args}` failed (status {status:?}): {stderr}")]
    GitCommandFailed {
        args: String,
        status: Option<i32>,
        stderr: String,
    },

    #[error("malformed git output: {0}")]
    MalformedOutput(String),

    #[error("forbidden override(s) detected in tree `{rev}`: {count} violation(s)")]
    ForbiddenOverrides {
        rev: String,
        count: usize,
        violations: Vec<ForbiddenOverride>,
    },

    #[error("merge conflict or replay failure on PR #{pr_number} ({head_ref_oid}): {detail}")]
    SliceReplayFailed {
        pr_number: u64,
        head_ref_oid: String,
        detail: String,
    },

    #[error(
        "replayed merge_group final tree `{replayed_tree}` does not match expected tree `{expected_tree}`"
    )]
    MergeGroupTreeMismatch {
        replayed_tree: String,
        expected_tree: String,
    },
}

/// Handle to an isolated bare Git repository operated strictly without worktree
/// checkouts.
#[derive(Debug, Clone)]
pub struct BareRepo {
    git_dir: PathBuf,
}

impl BareRepo {
    /// Open an existing bare Git repository directory.
    pub fn open(git_dir: impl Into<PathBuf>) -> Result<Self, GitBareError> {
        let git_dir = git_dir.into();
        let repo = Self { git_dir };
        let out = repo.run_git(&["rev-parse", "--is-bare-repository"])?;
        let text = String::from_utf8(out)
            .map_err(|e| GitBareError::MalformedOutput(e.to_string()))?;
        if text.trim() != "true" {
            return Err(GitBareError::MalformedOutput(format!(
                "repository at `{}` is not a bare repository",
                repo.git_dir.display()
            )));
        }
        Ok(repo)
    }

    /// Open an existing bare repository OR a standard `.git` object store
    /// directory/file
    /// (such as `<checkout>/.git` or a linked worktree `.git` pointer) while
    /// still executing
    /// all commands strictly checkout-free via `--git-dir` and hardened flags.
    pub fn open_git_dir(git_dir: impl Into<PathBuf>) -> Result<Self, GitBareError> {
        let raw_path = git_dir.into();
        let resolved_dir = if raw_path.is_file() {
            let content = std::fs::read_to_string(&raw_path)?;
            let target = content
                .trim()
                .strip_prefix("gitdir:")
                .map(str::trim)
                .filter(|s| !s.is_empty())
                .ok_or_else(|| {
                    GitBareError::MalformedOutput(format!(
                        "invalid .git pointer file at `{}`",
                        raw_path.display()
                    ))
                })?;
            let target_path = Path::new(target);
            if target_path.is_absolute() {
                target_path.to_path_buf()
            } else {
                raw_path
                    .parent()
                    .unwrap_or_else(|| Path::new("."))
                    .join(target_path)
            }
        } else {
            raw_path
        };
        let repo = Self {
            git_dir: resolved_dir,
        };
        let _ = repo.run_git(&["rev-parse", "--git-dir"])?;
        Ok(repo)
    }

    /// Initialize a new bare Git repository at `git_dir` using hardened flags.
    pub fn init_bare(git_dir: impl Into<PathBuf>) -> Result<Self, GitBareError> {
        let git_dir = git_dir.into();
        let mut cmd = Command::new("git");
        cmd.args(HARDENED_GIT_ARGS)
            .arg("init")
            .arg("--bare")
            .arg(&git_dir)
            .env("GIT_TERMINAL_PROMPT", "0")
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null");
        let output = cmd.output()?;
        if !output.status.success() {
            return Err(GitBareError::GitCommandFailed {
                args: format!("init --bare {}", git_dir.display()),
                status: output.status.code(),
                stderr: String::from_utf8_lossy(&output.stderr).trim().to_string(),
            });
        }
        Ok(Self { git_dir })
    }

    pub fn git_dir(&self) -> &Path {
        &self.git_dir
    }

    /// Build a hardened `git` `Command` targeting this bare repository.
    pub(crate) fn hardened_command(&self) -> Command {
        let mut cmd = Command::new("git");
        cmd.arg("--git-dir")
            .arg(&self.git_dir)
            .args(HARDENED_GIT_ARGS)
            .env("GIT_TERMINAL_PROMPT", "0")
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null");
        cmd
    }

    /// Execute a hardened `git` command and return stdout bytes on exit code 0.
    pub(crate) fn run_git(&self, args: &[&str]) -> Result<Vec<u8>, GitBareError> {
        let output = self.run_git_raw(args)?;
        if !output.status.success() {
            return Err(GitBareError::GitCommandFailed {
                args: args.join(" "),
                status: output.status.code(),
                stderr: String::from_utf8_lossy(&output.stderr).trim().to_string(),
            });
        }
        Ok(output.stdout)
    }

    pub(crate) fn run_git_raw(&self, args: &[&str]) -> Result<Output, GitBareError> {
        let mut cmd = self.hardened_command();
        cmd.args(args);
        Ok(cmd.output()?)
    }

    /// Fetch refs from a remote URL without touching any working tree.
    ///
    /// Because `protocol.file.allow=never` is always enforced, `file://` URLs
    /// fail closed.
    pub fn fetch(&self, remote_url: &str, refspecs: &[&str]) -> Result<(), GitBareError> {
        self.fetch_with_token(remote_url, refspecs, None)
    }

    /// Fetch refs from a remote URL without touching any working tree,
    /// optionally passing
    /// GitHub HTTP Basic auth strictly via child process `GIT_CONFIG_*`
    /// environment variables
    /// (never in argv or `.git/config`) when `remote_url` targets
    /// `https://github.com/`.
    pub fn fetch_with_token(
        &self,
        remote_url: &str,
        refspecs: &[&str],
        bearer_token: Option<&str>,
    ) -> Result<(), GitBareError> {
        let mut args = vec!["fetch", "--no-tags", "--prune", remote_url];
        args.extend_from_slice(refspecs);
        let mut cmd = self.hardened_command();
        apply_github_auth_env(&mut cmd, remote_url, bearer_token);
        cmd.args(&args);
        let output = cmd.output()?;
        if !output.status.success() {
            return Err(GitBareError::GitCommandFailed {
                args: args.join(" "),
                status: output.status.code(),
                stderr: String::from_utf8_lossy(&output.stderr).trim().to_string(),
            });
        }
        Ok(())
    }

    /// Shallow-fetch (`--depth 1`) refs/commits from a remote URL using
    /// hardened env-only auth.
    pub fn fetch_shallow_with_token(
        &self,
        remote_url: &str,
        refspecs: &[&str],
        bearer_token: Option<&str>,
    ) -> Result<(), GitBareError> {
        let mut args = vec!["fetch", "--no-tags", "--depth=1", remote_url];
        args.extend_from_slice(refspecs);
        let mut cmd = self.hardened_command();
        apply_github_auth_env(&mut cmd, remote_url, bearer_token);
        cmd.args(&args);
        let output = cmd.output()?;
        if !output.status.success() {
            return Err(GitBareError::GitCommandFailed {
                args: args.join(" "),
                status: output.status.code(),
                stderr: String::from_utf8_lossy(&output.stderr).trim().to_string(),
            });
        }
        Ok(())
    }

    /// Resolve a Git revision (e.g. `HEAD`, `<sha>^{tree}`) to its canonical
    /// hex OID.
    pub fn rev_parse(&self, rev: &str) -> Result<String, GitBareError> {
        let out = self.run_git(&["rev-parse", "--verify", rev])?;
        let text = String::from_utf8(out)
            .map_err(|e| GitBareError::MalformedOutput(e.to_string()))?;
        let oid = text.trim().to_string();
        if oid.is_empty() {
            return Err(GitBareError::MalformedOutput(format!(
                "empty rev-parse result for `{rev}`"
            )));
        }
        Ok(oid)
    }

    /// Read raw blob bytes directly from the bare object store (no checkout).
    pub fn cat_blob(&self, oid: &str) -> Result<Vec<u8>, GitBareError> {
        self.run_git(&["cat-file", "blob", oid])
    }

    /// Read a symlink target blob safely with a size bound.
    pub(crate) fn read_symlink_target(&self, oid: &str) -> Result<Vec<u8>, GitBareError> {
        let bytes = self.cat_blob(oid)?;
        if bytes.len() > MAX_SYMLINK_TARGET_BYTES {
            return Err(GitBareError::MalformedOutput(format!(
                "symlink blob `{oid}` exceeds {MAX_SYMLINK_TARGET_BYTES} bytes"
            )));
        }
        Ok(bytes)
    }

    /// Enumerate all recursive entries of a commit or tree via `git ls-tree -r
    /// -z`.
    pub fn list_tree_entries(&self, rev: &str) -> Result<Vec<TreeEntry>, GitBareError> {
        let out = self.run_git(&["ls-tree", "-r", "-z", rev])?;
        merkle::parse_ls_tree_z(&out)
    }

    /// Compute a deterministic SHA-256 Merkle tree hash over all entries in
    /// `rev`.
    pub fn merkle_hash_tree(&self, rev: &str) -> Result<String, GitBareError> {
        let entries = self.list_tree_entries(rev)?;
        Ok(merkle_hash_entries(&entries))
    }

    /// Compute a deterministic SHA-256 Merkle tree hash over entries in `rev`
    /// matching `selectors`.
    pub fn merkle_hash_selectors(
        &self,
        rev: &str,
        selectors: &[&str],
    ) -> Result<String, GitBareError> {
        let entries = self.list_tree_entries(rev)?;
        let filtered: Vec<TreeEntry> = entries
            .into_iter()
            .filter(|e| selectors.iter().any(|sel| path_matches_selector(&e.path, sel)))
            .collect();
        Ok(merkle_hash_entries(&filtered))
    }

    /// Run the Global Forbidden-Override Scanner over `rev` without checking
    /// out any files.
    pub fn scan_forbidden_overrides(&self, rev: &str) -> Result<(), GitBareError> {
        let violations = self.find_forbidden_overrides(rev)?;
        if !violations.is_empty() {
            return Err(GitBareError::ForbiddenOverrides {
                rev: rev.to_string(),
                count: violations.len(),
                violations,
            });
        }
        Ok(())
    }

    /// Return all forbidden-override violations found in `rev`.
    pub fn find_forbidden_overrides(
        &self,
        rev: &str,
    ) -> Result<Vec<ForbiddenOverride>, GitBareError> {
        let entries = self.list_tree_entries(rev)?;
        scan_tree_entries(&entries, |oid| self.read_symlink_target(oid))
    }

    /// Create a `CommitSliceReplayer` bound to this bare repository.
    pub fn slice_replayer(&self) -> CommitSliceReplayer<'_> {
        CommitSliceReplayer::new(self)
    }
}

fn github_basic_auth_header(bearer_token: &str) -> String {
    let raw = format!("x-access-token:{bearer_token}");
    let b64 = BASE64_STD.encode(raw.as_bytes());
    format!("AUTHORIZATION: basic {b64}")
}

fn apply_github_auth_env(cmd: &mut Command, remote_url: &str, bearer_token: Option<&str>) {
    if let Some(tok) = bearer_token {
        let trimmed = tok.trim();
        if !trimmed.is_empty() && remote_url.starts_with("https://github.com/") {
            cmd.env("GIT_CONFIG_COUNT", "1")
                .env("GIT_CONFIG_KEY_0", "http.https://github.com/.extraheader")
                .env("GIT_CONFIG_VALUE_0", github_basic_auth_header(trimmed));
        }
    }
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
pub(crate) mod test_helpers {
    use super::*;
    use std::io::Write as _;
    use std::process::Stdio;

    /// Entry specification for building synthetic trees directly in a bare
    /// repository.
    pub struct SyntheticEntry<'a> {
        pub mode: &'a str,
        pub path: &'a str,
        pub content: &'a [u8],
    }

    /// Create a real commit in `repo` directly from object-store blobs/trees
    /// (zero checkout).
    pub fn create_commit(
        repo: &BareRepo,
        parents: &[&str],
        entries: &[SyntheticEntry<'_>],
        message: &str,
    ) -> String {
        let tree_oid = build_tree(repo, entries);
        let mut cmd = repo.hardened_command();
        cmd.arg("commit-tree").arg(&tree_oid);
        for p in parents {
            cmd.arg("-p").arg(p);
        }
        cmd.arg("-m")
            .arg(message)
            .env("GIT_AUTHOR_NAME", "Test")
            .env("GIT_AUTHOR_EMAIL", "test@example.com")
            .env("GIT_AUTHOR_DATE", "1700000000 +0000")
            .env("GIT_COMMITTER_NAME", "Test")
            .env("GIT_COMMITTER_EMAIL", "test@example.com")
            .env("GIT_COMMITTER_DATE", "1700000000 +0000");
        let output = cmd.output().unwrap();
        assert!(
            output.status.success(),
            "commit-tree failed: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        String::from_utf8(output.stdout).unwrap().trim().to_string()
    }

    fn hash_blob(repo: &BareRepo, content: &[u8]) -> String {
        let mut cmd = repo.hardened_command();
        cmd.args(["hash-object", "-w", "--stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = cmd.spawn().unwrap();
        child.stdin.as_mut().unwrap().write_all(content).unwrap();
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success());
        String::from_utf8(output.stdout).unwrap().trim().to_string()
    }

    fn build_tree(repo: &BareRepo, entries: &[SyntheticEntry<'_>]) -> String {
        use std::collections::BTreeMap;

        enum Node {
            Blob { mode: String, oid: String },
            Dir(BTreeMap<String, Node>),
        }

        fn insert(dir: &mut BTreeMap<String, Node>, parts: &[&str], mode: &str, oid: String) {
            if parts.len() == 1 {
                dir.insert(
                    parts[0].to_string(),
                    Node::Blob {
                        mode: mode.to_string(),
                        oid,
                    },
                );
            } else {
                let entry = dir
                    .entry(parts[0].to_string())
                    .or_insert_with(|| Node::Dir(BTreeMap::new()));
                if let Node::Dir(sub) = entry {
                    insert(sub, &parts[1..], mode, oid);
                } else {
                    panic!("path conflict in synthetic tree");
                }
            }
        }

        fn write_dir(repo: &BareRepo, dir: &BTreeMap<String, Node>) -> String {
            let mut input = Vec::new();
            for (name, node) in dir {
                match node {
                    Node::Blob { mode, oid } => {
                        input.extend_from_slice(
                            format!("{mode} blob {oid}\t{name}\0").as_bytes(),
                        );
                    }
                    Node::Dir(sub) => {
                        let sub_oid = write_dir(repo, sub);
                        input.extend_from_slice(
                            format!("040000 tree {sub_oid}\t{name}\0").as_bytes(),
                        );
                    }
                }
            }
            let mut cmd = repo.hardened_command();
            cmd.args(["mktree", "-z"])
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            let mut child = cmd.spawn().unwrap();
            child.stdin.as_mut().unwrap().write_all(&input).unwrap();
            let output = child.wait_with_output().unwrap();
            assert!(
                output.status.success(),
                "mktree failed: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            String::from_utf8(output.stdout).unwrap().trim().to_string()
        }

        let mut root = BTreeMap::new();
        for e in entries {
            let oid = hash_blob(repo, e.content);
            let parts: Vec<&str> = e.path.split('/').collect();
            insert(&mut root, &parts, e.mode, oid);
        }
        write_dir(repo, &root)
    }

    #[test]
    fn bare_repo_rejects_file_protocol_fetch() {
        let dir1 = tempfile::tempdir().unwrap();
        let dir2 = tempfile::tempdir().unwrap();
        let src = BareRepo::init_bare(dir1.path()).unwrap();
        let _c = create_commit(
            &src,
            &[],
            &[SyntheticEntry {
                mode: "100644",
                path: "README.md",
                content: b"hello",
            }],
            "init",
        );
        let dst = BareRepo::init_bare(dir2.path()).unwrap();
        let file_url = format!("file://{}", dir1.path().display());
        let err = dst.fetch(&file_url, &["HEAD:refs/heads/main"]).unwrap_err();
        assert!(
            matches!(err, GitBareError::GitCommandFailed { .. }),
            "expected protocol.file.allow=never to reject file:// fetch, got {err:?}"
        );
        let err_tok = dst
            .fetch_with_token(&file_url, &["HEAD:refs/heads/main"], Some("ghs_secret"))
            .unwrap_err();
        assert!(matches!(err_tok, GitBareError::GitCommandFailed { .. }));
    }

    #[test]
    fn github_auth_env_injects_basic_extraheader_strictly_for_github_https() {
        let hdr = github_basic_auth_header("ghs_test_token");
        let expected_b64 = BASE64_STD.encode(b"x-access-token:ghs_test_token");
        assert_eq!(hdr, format!("AUTHORIZATION: basic {expected_b64}"));

        let mut gh_cmd = Command::new("git");
        apply_github_auth_env(
            &mut gh_cmd,
            "https://github.com/google/anneal.git",
            Some("ghs_test_token"),
        );
        let envs: Vec<(String, String)> = gh_cmd
            .get_envs()
            .filter_map(|(k, v)| {
                Some((
                    k.to_string_lossy().into_owned(),
                    v?.to_string_lossy().into_owned(),
                ))
            })
            .collect();
        assert!(envs.contains(&("GIT_CONFIG_COUNT".to_string(), "1".to_string())));
        assert!(envs.contains(&(
            "GIT_CONFIG_KEY_0".to_string(),
            "http.https://github.com/.extraheader".to_string(),
        )));
        assert!(envs.contains(&("GIT_CONFIG_VALUE_0".to_string(), hdr)));
        assert!(
            !gh_cmd
                .get_args()
                .any(|a| a.to_string_lossy().contains("ghs_test_token")),
            "token must never appear in argv"
        );

        // Non-GitHub remote MUST NOT receive GitHub auth header!
        let mut other_cmd = Command::new("git");
        apply_github_auth_env(
            &mut other_cmd,
            "https://example.invalid/repo.git",
            Some("ghs_test_token"),
        );
        assert_eq!(other_cmd.get_envs().count(), 0);
    }
}
