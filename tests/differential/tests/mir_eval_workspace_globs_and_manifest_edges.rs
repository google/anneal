// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration edge tests for `mir_eval_runner` workspace member glob
//! matching, path component normalization, and `[workspace].exclude` filtering.

#![forbid(unsafe_code)]

use std::{fs, path::Path};

use anneal_differential_tests::mir_eval_runner::build_mir_eval_from_manifest;

fn write_pkg_manifest(dir: &Path, name: &str, build_marker: &str) {
    fs::create_dir_all(dir).unwrap();
    let toml =
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nbuild = \"{build_marker}\"\n");
    fs::write(dir.join("Cargo.toml"), toml).unwrap();
}

/// Probe whether `member_patterns` (filtered by `exclude_patterns`) selects
/// `candidate_rel` (relative to the workspace root) when evaluated through
/// `build_mir_eval_from_manifest`.
fn workspace_selects_candidate(
    member_patterns: &[&str],
    exclude_patterns: &[&str],
    candidate_rel: &str,
) -> bool {
    let tmp = tempfile::tempdir().expect("create tempdir");
    let tmp_root = fs::canonicalize(tmp.path()).expect("canonicalize tempdir");
    let ws = tmp_root.join("ws");
    fs::create_dir_all(&ws).unwrap();
    write_pkg_manifest(&ws.join(candidate_rel), "cand", "/probe_matched_member");
    write_pkg_manifest(&ws.join("sentinel_no_match"), "sentinel", "/probe_no_match");

    let members_toml =
        member_patterns.iter().map(|p| format!("{p:?}")).collect::<Vec<_>>().join(", ");
    let excludes_toml =
        exclude_patterns.iter().map(|p| format!("{p:?}")).collect::<Vec<_>>().join(", ");
    let ws_toml = format!(
        "[workspace]\nmembers = [{members_toml}]\nexclude = [{excludes_toml}]\n\
         default-members = [\"sentinel_no_match\"]\n"
    );
    fs::write(ws.join("Cargo.toml"), ws_toml).unwrap();

    let err = build_mir_eval_from_manifest(&ws.join("Cargo.toml"))
        .expect_err("probe manifest must fail closed via sentinel build path");
    if err.contains("/probe_matched_member") {
        true
    } else if err.contains("/probe_no_match") {
        false
    } else {
        panic!("unexpected build_mir_eval_from_manifest error for {member_patterns:?}: {err}");
    }
}

fn assert_glob_match(pattern: &str, candidate_rel: &str, expected: bool) {
    let actual = workspace_selects_candidate(&[pattern], &[], candidate_rel);
    assert_eq!(actual, expected, "pattern `{pattern}` vs `{candidate_rel}`");
}

#[test]
fn glob_wildcard_and_literal_segment_matching_edges() {
    assert_glob_match("crates/pkg*", "crates/other", false);
    assert_glob_match("crates/pkg*", "crates/pkg", true);

    assert_glob_match("crates/a*b", "crates/a", false);
    assert_glob_match("crates/a*b", "crates/ab", true);
    assert_glob_match("crates/a*b", "crates/axb", true);

    assert_glob_match("crates/a?", "crates/a", false);
    assert_glob_match("crates/a?", "crates/ax", true);
    assert_glob_match("crates/a?", "crates/axy", false);
    assert_glob_match("crates/a?c", "crates/ax", false);
    assert_glob_match("crates/a?c", "crates/axc", true);

    assert_glob_match("crates/ab*", "crates/a", false);
    assert_glob_match("crates/ab*", "crates/ax", false);
    assert_glob_match("crates/ab*", "crates/ab", true);
}

#[test]
fn glob_char_class_ranges_negation_and_unclosed_edges() {
    assert_glob_match("crates/[", "crates/a", false);
    assert_glob_match("crates/[", "crates/[", true);

    assert_glob_match("crates/[!a]", "crates/a", false);
    assert_glob_match("crates/[!a]", "crates/b", true);
    assert_glob_match("crates/[^a]", "crates/a", false);
    assert_glob_match("crates/[^a]", "crates/b", true);

    assert_glob_match("crates/[x]", "crates/x", true);
    assert_glob_match("crates/[x]", "crates/y", false);
    assert_glob_match("crates/[x]y", "crates/xz", false);
    assert_glob_match("crates/[x]y", "crates/ay", false);
    assert_glob_match("crates/[x]y", "crates/xy", true);
    assert_glob_match("crates/[!x]y", "crates/xy", false);
    assert_glob_match("crates/[!x]y", "crates/ay", true);

    assert_glob_match("crates/[a", "crates/a", false);
    assert_glob_match("crates/[a", "crates/[a", true);
    assert_glob_match("crates/[abc]", "crates/b", true);
    assert_glob_match("crates/[abc]", "crates/d", false);
    assert_glob_match("crates/[ab]", "crates/x", false);

    assert_glob_match("crates/[b-d]", "crates/a", false);
    assert_glob_match("crates/[b-d]", "crates/b", true);
    assert_glob_match("crates/[b-d]", "crates/c", true);
    assert_glob_match("crates/[b-d]", "crates/d", true);
    assert_glob_match("crates/[b-d]", "crates/e", false);

    assert_glob_match("crates/[a-", "crates/a", false);
    assert_glob_match("crates/[a-", "crates/[a-", true);
    assert_glob_match("crates/[a-]", "crates/a", true);
    assert_glob_match("crates/[a-]", "crates/-", true);
    assert_glob_match("crates/[a-]", "crates/b", false);

    assert_glob_match("crates/[abc", "crates/[abc", true);
    assert_glob_match("crates/[abc", "crates/a[abc", false);
    assert_glob_match("crates/[abc", "crates/[abd", false);
}

#[test]
fn glob_double_star_component_and_normalization_edges() {
    assert_glob_match("crates/**/leaf", "crates/leaf", true);
    assert_glob_match("crates/**/leaf", "crates/x/y/leaf", true);
    assert_glob_match("crates/**/leaf", "crates/x/other", false);
    assert_glob_match("crates/**/leaf", "crates/other", false);

    assert_glob_match("crates/*", "crates/a/b", false);
    assert_glob_match("crates/*/leaf", "crates/a/leaf", true);
    assert_glob_match("crates/*/leaf", "crates/a/b/leaf", false);
    assert_glob_match("crates/*/leaf", "crates/a/other", false);

    assert_glob_match("./crates/*", "crates/a1", true);
    assert_glob_match("crates//a*", "crates/a1", true);
}

#[test]
fn workspace_exclude_ancestor_glob_and_external_member_edges() {
    assert!(
        !workspace_selects_candidate(&["crates/*"], &["crates/tmp-*"], "crates/tmp-1"),
        "glob exclude must skip matching member dir"
    );
    assert!(
        workspace_selects_candidate(&["crates/*"], &["crates/tmp-*"], "crates/keep"),
        "glob exclude must keep non-matching sibling dir"
    );
    assert!(
        !workspace_selects_candidate(&["crates/**"], &["crates/ignored"], "crates/ignored/sub/pkg"),
        "literal exclude must match ancestor of nested glob-matched member"
    );
    assert!(
        !workspace_selects_candidate(
            &["crates/ignored/sub/pkg"],
            &["crates/ignored"],
            "crates/ignored/sub/pkg"
        ),
        "literal exclude must match ancestor of literal nested member"
    );
    assert!(
        !workspace_selects_candidate(&["../outside_pkg"], &["../outside_pkg"], "../outside_pkg"),
        "literal exclude must apply to member outside workspace root"
    );
    assert!(
        workspace_selects_candidate(&["../outside_pkg"], &[], "../outside_pkg"),
        "unexcluded external member outside workspace root is selected"
    );
}
