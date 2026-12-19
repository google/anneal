// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Positive-only `.github/CODEOWNERS` parser and GitHub last-match-wins
//! matcher.
//!
//! Strictly rejects:
//! - Negations (`!`)
//! - Backslashes (`\`)
//! - Character classes (`[...]`)
//! - Brace expansions (`{...}`)
//! - Empty owner lists
//! - Blanket wildcard-all rules (`*`, `**`, `/*`, `/**`)
//! - Ambiguous multi-segment trailing-`/` patterns without leading `/` or `**/`
//!
//! Accepts unambiguous single-segment unanchored directory rules (e.g.
//! `.cargo/`,
//! equivalent to `**/.cargo/**`).

use crate::PolicyError;

/// Single parsed positive rule in `.github/CODEOWNERS`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CodeownersRule {
    pub line: usize,
    pub pattern: String,
    pub owners: Vec<String>,
}

/// Parsed positive-only `.github/CODEOWNERS` ruleset.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Codeowners {
    rules: Vec<CodeownersRule>,
}

impl Codeowners {
    /// Parse a `.github/CODEOWNERS` document strictly under positive-only
    /// rules.
    pub fn parse(src: &str) -> Result<Self, PolicyError> {
        let mut rules = Vec::new();
        for (idx, raw_line) in src.lines().enumerate() {
            let line_no = idx + 1;
            let trimmed = raw_line.trim();
            if trimmed.is_empty() || trimmed.starts_with('#') {
                continue;
            }

            let mut tokens = trimmed.split_whitespace();
            let Some(pattern) = tokens.next() else {
                continue;
            };
            validate_positive_pattern(pattern, line_no)?;

            let mut owners = Vec::new();
            for tok in tokens {
                if tok.starts_with('#') {
                    break;
                }
                if !is_valid_owner(tok) {
                    return Err(PolicyError::CodeownersParse {
                        line: line_no,
                        reason: format!("invalid owner token `{tok}` (must be `@handle` or email)"),
                    });
                }
                owners.push(tok.to_string());
            }

            if owners.is_empty() {
                return Err(PolicyError::CodeownersParse {
                    line: line_no,
                    reason: format!("pattern `{pattern}` has an empty owner list"),
                });
            }

            rules.push(CodeownersRule {
                line: line_no,
                pattern: pattern.to_string(),
                owners,
            });
        }
        Ok(Self { rules })
    }

    pub fn rules(&self) -> &[CodeownersRule] {
        &self.rules
    }

    /// Evaluate GitHub last-match-wins ownership for a repository-relative
    /// path.
    pub fn owners_for(&self, path: &str) -> Option<&[String]> {
        let norm = normalize_repo_path(path).ok()?;
        let mut matched: Option<&[String]> = None;
        for rule in &self.rules {
            if pattern_matches(&rule.pattern, &norm) {
                matched = Some(rule.owners.as_slice());
            }
        }
        matched
    }

    /// Returns true iff `path` is matched by at least one positive CODEOWNERS
    /// rule.
    pub fn is_owned(&self, path: &str) -> bool {
        self.owners_for(path).is_some()
    }
}

/// Validate a single positive-only CODEOWNERS/TCB path pattern.
pub fn validate_positive_pattern(pattern: &str, line: usize) -> Result<(), PolicyError> {
    if pattern.is_empty() {
        return Err(PolicyError::CodeownersParse {
            line,
            reason: "empty pattern".to_string(),
        });
    }
    if pattern.contains('!') {
        return Err(PolicyError::CodeownersParse {
            line,
            reason: format!("negation `!` is forbidden in pattern `{pattern}`"),
        });
    }
    if pattern.contains('\\') {
        return Err(PolicyError::CodeownersParse {
            line,
            reason: format!("backslash `\\` is forbidden in pattern `{pattern}`"),
        });
    }
    if pattern.contains('[') || pattern.contains(']') {
        return Err(PolicyError::CodeownersParse {
            line,
            reason: format!("character class `[...]` is forbidden in pattern `{pattern}`"),
        });
    }
    if pattern.contains('{') || pattern.contains('}') {
        return Err(PolicyError::CodeownersParse {
            line,
            reason: format!("brace expansion `{{...}}` is forbidden in pattern `{pattern}`"),
        });
    }
    if pattern.trim_matches('/').is_empty() {
        return Err(PolicyError::CodeownersParse {
            line,
            reason: format!("degenerate pattern `{pattern}` is forbidden"),
        });
    }
    if is_blanket_wildcard_pattern(pattern) {
        return Err(PolicyError::CodeownersParse {
            line,
            reason: format!("blanket wildcard pattern `{pattern}` is forbidden"),
        });
    }
    if let Some(dir_pat) = pattern.strip_suffix('/')
        && !pattern.starts_with('/')
        && !pattern.starts_with("**/")
        && dir_pat.contains('/')
    {
        return Err(PolicyError::CodeownersParse {
            line,
            reason: format!(
                "ambiguous multi-segment trailing-`/` pattern `{pattern}` must start with `/` or `**/`"
            ),
        });
    }
    Ok(())
}

fn is_blanket_wildcard_pattern(pattern: &str) -> bool {
    let core = pattern.trim_start_matches('/').trim_end_matches('/');
    if core.is_empty() {
        return false;
    }
    if !core.contains('/') && core.chars().all(|c| c == '*') {
        return true;
    }
    matches!(core, "**/*" | "**/**")
}

fn is_valid_owner(tok: &str) -> bool {
    if let Some(rest) = tok.strip_prefix('@') {
        !rest.is_empty() && !rest.starts_with('/') && !rest.ends_with('/')
    } else if let Some((local, domain)) = tok.split_once('@') {
        !local.is_empty() && domain.contains('.') && !domain.starts_with('.') && !domain.ends_with('.')
    } else {
        false
    }
}

fn normalize_repo_path(path: &str) -> Result<String, PolicyError> {
    let trimmed = path.trim_start_matches("./").trim_start_matches('/');
    if trimmed.is_empty() {
        return Err(PolicyError::InvalidPath {
            path: path.to_string(),
            reason: "empty repository path".to_string(),
        });
    }
    for seg in trimmed.split('/') {
        if seg == ".." {
            return Err(PolicyError::InvalidPath {
                path: path.to_string(),
                reason: "path traversal `..` is forbidden".to_string(),
            });
        }
    }
    Ok(trimmed.to_string())
}

/// Match a validated positive CODEOWNERS pattern against a normalized
/// repo-relative path.
pub(crate) fn pattern_matches(pattern: &str, norm_path: &str) -> bool {
    let path_segs: Vec<&str> = norm_path.split('/').filter(|s| !s.is_empty()).collect();
    if path_segs.is_empty() {
        return false;
    }

    // Trailing-`/` directory pattern (validated as `/.../`, `**/.../`, or
    // single-segment `<dir>/`).
    if let Some(dir_pat) = pattern.strip_suffix('/') {
        let anchored = dir_pat.starts_with('/');
        let stripped = dir_pat.trim_start_matches('/');
        let pat_segs: Vec<&str> = stripped.split('/').filter(|s| !s.is_empty()).collect();
        if pat_segs.is_empty() {
            return false;
        }
        // Directory rule matches any path strictly inside that directory, so it
        // must match
        // a strict prefix `path_segs[..k]` with `1 <= k < path_segs.len()` (or
        // `k <= path_segs.len()`
        // if the caller queried a directory path ending with `/`).
        let max_prefix = if norm_path.ends_with('/') {
            path_segs.len()
        } else {
            path_segs.len().saturating_sub(1)
        };
        if anchored {
            for k in 1..=max_prefix {
                if segments_match(&pat_segs, &path_segs[..k]) {
                    return true;
                }
            }
            return false;
        }
        if !dir_pat.starts_with("**/") && pat_segs.len() == 1 {
            // Unambiguous single-segment unanchored directory rule (e.g.
            // `.cargo/` == `**/.cargo/**`).
            return path_segs[..max_prefix]
                .iter()
                .any(|seg| segment_glob_match(pat_segs[0], seg));
        }
        // Starts with `**/` — `segments_match` already allows `**` to match 0+
        // leading segments.
        for k in 1..=max_prefix {
            if segments_match(&pat_segs, &path_segs[..k]) {
                return true;
            }
        }
        return false;
    }

    // Pattern without trailing `/`:
    if let Some(anchored_pat) = pattern.strip_prefix('/') {
        let pat_segs: Vec<&str> = anchored_pat.split('/').filter(|s| !s.is_empty()).collect();
        if pat_segs.is_empty() {
            return false;
        }
        // Anchored rule matches the full path OR any directory prefix of the
        // path.
        for k in 1..=path_segs.len() {
            if segments_match(&pat_segs, &path_segs[..k]) {
                return true;
            }
        }
        return false;
    }

    if pattern.contains('/') {
        // Contains an internal `/` -> anchored from repo root (`**/` matches
        // any depth).
        let pat_segs: Vec<&str> = pattern.split('/').filter(|s| !s.is_empty()).collect();
        for k in 1..=path_segs.len() {
            if segments_match(&pat_segs, &path_segs[..k]) {
                return true;
            }
        }
        return false;
    }

    // No `/` anywhere -> unanchored basename/segment match at any depth.
    if pattern == "*" || pattern == "**" {
        return true;
    }
    path_segs.iter().any(|seg| segment_glob_match(pattern, seg))
}

fn segments_match(pat: &[&str], path: &[&str]) -> bool {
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
            } else if segment_glob_match(pat[i - 1], path[j - 1]) {
                dp[i][j] = dp[i - 1][j - 1];
            }
        }
    }
    dp[m][n]
}

fn segment_glob_match(pat: &str, text: &str) -> bool {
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
    use super::*;

    #[test]
    fn parses_positive_rules_and_evaluates_last_match_wins() {
        let co = Codeowners::parse(
            r#"
# Comment line
/trusted/** @joshlf @jswrenn
/trusted/audit/** @mdittmer # inline comment
**/Cargo.lock @joshlf
/ci/ @joshlf
**/secret/ @jswrenn
*.toml @joshlf
"#,
        )
        .unwrap();

        assert_eq!(
            co.owners_for("trusted/core/lib.rs").unwrap(),
            &["@joshlf", "@jswrenn"]
        );
        // Last match wins: /trusted/audit/** overrides /trusted/**
        assert_eq!(
            co.owners_for("trusted/audit/src/lib.rs").unwrap(),
            &["@mdittmer"]
        );
        assert_eq!(co.owners_for("Cargo.lock").unwrap(), &["@joshlf"]);
        assert_eq!(
            co.owners_for("tools/foo/Cargo.lock").unwrap(),
            &["@joshlf"]
        );
        assert_eq!(co.owners_for("ci/checks.toml").unwrap(), &["@joshlf"]);
        assert_eq!(co.owners_for("a/b/secret/key.txt").unwrap(), &["@jswrenn"]);
        assert!(co.owners_for("theory/foo.lean").is_none());
    }

    #[test]
    fn rejects_forbidden_syntax_and_ambiguous_patterns() {
        let invalid_lines = [
            "!trusted/foo.rs @joshlf",
            r"/trusted/foo\ bar.rs @joshlf",
            "/trusted/[a-z].rs @joshlf",
            "/Cargo.{toml,lock} @joshlf",
            "/trusted/**",
            "/trusted/** # comment only",
            "foo/bar/ @joshlf",
            "a/b/ @joshlf",
            "* @joshlf",
            "** @joshlf",
            "/* @joshlf",
            "/** @joshlf",
            "/trusted/** not-an-owner",
        ];
        for bad in invalid_lines {
            assert!(
                Codeowners::parse(bad).is_err(),
                "expected CODEOWNERS parse error for `{bad}`"
            );
        }
    }

    #[test]
    fn accepts_single_segment_unanchored_dir_pattern_at_any_depth() {
        let co = Codeowners::parse(".cargo/ @joshlf\n").unwrap();
        assert!(co.is_owned(".cargo/config.toml"));
        assert!(co.is_owned("crates/exocrate/.cargo/config.toml"));
        assert!(co.is_owned("a/b/.cargo/nested/file.toml"));
        assert!(!co.is_owned(".cargo"));
        assert!(!co.is_owned("a/not.cargo/config.toml"));
    }

    #[test]
    fn anchored_trailing_slash_does_not_match_nested_dir() {
        let co = Codeowners::parse("/ci/ @joshlf\n").unwrap();
        assert!(co.is_owned("ci/checks.toml"));
        assert!(co.is_owned("ci/sub/script.py"));
        assert!(!co.is_owned("other/ci/script.py"));
    }
}
