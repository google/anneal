#!/usr/bin/env python3
"""Offline model verifier (+ optional --live public GitHub API checks) for
same-repository branch-level TCB isolation controls:

1. `crates.io` Trusted Publishing (rust-lang/crates.io@cbbc11ac) workflow_ref
   basename extraction and case-insensitive environment matching.
2. GitHub Deployment Environment branch/tag policy semantics (`File.fnmatch`
   non-slash `*` semantics, branch-vs-tag ref discrimination, and
   `protected_branches` vs `custom_branch_policies`).
3. GitHub Actions `actions/cache` branch fallback precedence under both
   default-branch polarities (`default = TCB` vs `default = non-TCB`).
4. Optional `--live` read-only GitHub REST API checks against `google/anneal`
   demonstrating orphan-branch `compare` HTTP 404, Code Search default-branch
   indexing, and shared-URL commit resolution.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys

# Exact regex from rust-lang/crates.io@cbbc11ac
# crates/crates_io_trustpub/src/github/workflows.rs:8
CRATES_IO_WORKFLOW_REF_RE = re.compile(r"([^/]+\.(?:yml|yaml))(@.+)")


def extract_crates_io_workflow_filename(workflow_ref: str) -> str | None:
    m = CRATES_IO_WORKFLOW_REF_RE.search(workflow_ref)
    return m.group(1) if m else None


def crates_io_exchange_matches(
    *,
    config_repo: str,
    config_owner_id: int,
    config_workflow_filename: str,
    config_environment: str | None,
    jwt_event_name: str,
    jwt_repo: str,
    jwt_owner_id: int,
    jwt_workflow_ref: str,
    jwt_environment: str | None,
) -> tuple[bool, str]:
    """Exact mirror of handle_github_token_inner in rust-lang/crates.io@cbbc11ac."""
    if jwt_event_name in ("pull_request_target", "workflow_run"):
        return False, f"blocked_event:{jwt_event_name}"
    if config_repo.lower() != jwt_repo.lower():
        return False, "repo_mismatch"
    if config_owner_id != jwt_owner_id:
        return False, "owner_id_mismatch"
    wf = extract_crates_io_workflow_filename(jwt_workflow_ref)
    if wf != config_workflow_filename:
        return False, f"workflow_mismatch:{wf}"
    if config_environment is not None:
        if jwt_environment is None:
            return False, "missing_required_environment"
        if config_environment.lower() != jwt_environment.lower():
            return False, f"environment_mismatch:{jwt_environment}"
    return True, "ok"


def ruby_fnmatch_no_pathname_cross(pattern: str, name: str) -> bool:
    """Ruby File.fnmatch with File::FNM_PATHNAME (GitHub Environment rule: `*` does not cross `/`)."""
    regex_parts = ["^"]
    for ch in pattern:
        if ch == "*":
            regex_parts.append("[^/]*")
        elif ch == "?":
            regex_parts.append("[^/]")
        else:
            regex_parts.append(re.escape(ch))
    regex_parts.append("$")
    return re.match("".join(regex_parts), name) is not None


def env_custom_policy_allows(
    github_ref: str,
    allowed_branches: list[str],
    allowed_tags: list[str],
) -> bool:
    """GitHub Deployment Environment `custom_branch_policies` matcher."""
    if github_ref.startswith("refs/heads/"):
        branch = github_ref[len("refs/heads/") :]
        return any(ruby_fnmatch_no_pathname_cross(p, branch) for p in allowed_branches)
    if github_ref.startswith("refs/tags/"):
        tag = github_ref[len("refs/tags/") :]
        return any(ruby_fnmatch_no_pathname_cross(p, tag) for p in allowed_tags)
    # e.g. refs/pull/<N>/merge only matches if explicitly added as a branch rule starting with refs/pull/
    return any(ruby_fnmatch_no_pathname_cross(p, github_ref) for p in allowed_branches)


def actions_cache_restore_scopes(
    *,
    run_ref: str,
    default_branch: str,
    pr_base_branch: str | None = None,
    cache_mode: str = "write",
) -> list[str]:
    """Ordered cache-read scopes per github/docs@6c6156e2 dependency-caching.md."""
    if cache_mode in ("none", "write-only"):
        return []
    scopes = [run_ref]
    if pr_base_branch is not None:
        base_ref = f"refs/heads/{pr_base_branch}"
        if base_ref not in scopes:
            scopes.append(base_ref)
    default_ref = f"refs/heads/{default_branch}"
    if default_ref not in scopes:
        scopes.append(default_ref)
    return scopes


def run_offline_checks() -> None:
    # 1. crates.io Trusted Publishing: same-filename rogue workflow on `non-tcb`
    #    SUCCEEDS if environment is None, and FAILS if environment is required + sealed to `tcb`.
    ok_unenv, _ = crates_io_exchange_matches(
        config_repo="org/repo",
        config_owner_id=42,
        config_workflow_filename="release.yml",
        config_environment=None,
        jwt_event_name="push",
        jwt_repo="org/repo",
        jwt_owner_id=42,
        jwt_workflow_ref="org/repo/.github/workflows/release.yml@refs/heads/non-tcb",
        jwt_environment=None,
    )
    assert ok_unenv is True, "Without environment, non-tcb same-filename workflow mints crates.io token"

    ok_env_omitted, reason_omitted = crates_io_exchange_matches(
        config_repo="org/repo",
        config_owner_id=42,
        config_workflow_filename="release.yml",
        config_environment="tcb-release",
        jwt_event_name="push",
        jwt_repo="org/repo",
        jwt_owner_id=42,
        jwt_workflow_ref="org/repo/.github/workflows/release.yml@refs/heads/non-tcb",
        jwt_environment=None,
    )
    assert ok_env_omitted is False and reason_omitted == "missing_required_environment"

    ok_env_spoof, reason_spoof = crates_io_exchange_matches(
        config_repo="org/repo",
        config_owner_id=42,
        config_workflow_filename="release.yml",
        config_environment="tcb-release",
        jwt_event_name="push",
        jwt_repo="org/repo",
        jwt_owner_id=42,
        jwt_workflow_ref="org/repo/.github/workflows/release.yml@refs/heads/non-tcb",
        jwt_environment="tcb-release-fake",
    )
    assert ok_env_spoof is False and reason_spoof == "environment_mismatch:tcb-release-fake"

    # 2. Environment custom_branch_policies locked strictly to branch `tcb` (no tags)
    assert env_custom_policy_allows("refs/heads/tcb", ["tcb"], []) is True
    assert env_custom_policy_allows("refs/heads/non-tcb", ["tcb"], []) is False
    assert env_custom_policy_allows("refs/tags/tcb", ["tcb"], []) is False
    assert env_custom_policy_allows("refs/tags/v1.0.0", ["tcb"], []) is False
    assert env_custom_policy_allows("refs/pull/42/merge", ["tcb"], []) is False
    assert env_custom_policy_allows("refs/heads/gh-readonly-queue/tcb/pr-42-abc", ["tcb"], []) is False
    # If tag pattern `v*` IS allowed, any tag (even pointing to a non-TCB commit) passes ref-name matching
    assert env_custom_policy_allows("refs/tags/v1.0.0", ["tcb"], ["v*"]) is True

    # 3. actions/cache cross-branch fallback under Polarity A vs Polarity B
    # Polarity A: default = tcb; TCB run reads only refs/heads/tcb; non-tcb reads non-tcb -> tcb
    assert actions_cache_restore_scopes(run_ref="refs/heads/tcb", default_branch="tcb") == [
        "refs/heads/tcb"
    ]
    assert actions_cache_restore_scopes(run_ref="refs/heads/non-tcb", default_branch="tcb") == [
        "refs/heads/non-tcb",
        "refs/heads/tcb",
    ]
    # Polarity B: default = non-tcb; TCB run falls back to refs/heads/non-tcb unless cache-mode: none!
    assert actions_cache_restore_scopes(run_ref="refs/heads/tcb", default_branch="non-tcb") == [
        "refs/heads/tcb",
        "refs/heads/non-tcb",
    ]
    assert (
        actions_cache_restore_scopes(
            run_ref="refs/heads/tcb", default_branch="non-tcb", cache_mode="none"
        )
        == []
    )


def run_live_checks() -> None:
    def gh_json(endpoint: str, check: bool = True) -> tuple[int, dict]:
        r = subprocess.run(["gh", "api", endpoint], text=True, capture_output=True)
        if check and r.returncode != 0:
            raise RuntimeError(f"gh api {endpoint} failed: {r.stderr}")
        return r.returncode, json.loads(r.stdout) if r.stdout.strip() else {}

    _, main_b = gh_json("repos/google/anneal/branches/main")
    _, ref_b = gh_json("repos/google/anneal/branches/reference")
    main_sha = main_b["commit"]["sha"]
    ref_sha = ref_b["commit"]["sha"]

    # 1. Orphan branch compare returns HTTP 404 "No common ancestor"
    rc_cmp, cmp_body = gh_json(f"repos/google/anneal/compare/{main_sha}...{ref_sha}", check=False)
    assert rc_cmp != 0 and "No common ancestor" in cmp_body.get("message", ""), cmp_body

    # 2. Orphan branch commit still resolves directly under the same repository URL
    _, ref_commit = gh_json(f"repos/google/anneal/commits/{ref_sha}")
    assert ref_commit["sha"] == ref_sha
    assert ref_commit["html_url"].startswith("https://github.com/google/anneal/commit/")

    # 3. GitHub Code Search ignores non-default orphan branch file CORPUS.json
    _, search_res = gh_json("search/code?q=repo:google/anneal+filename:CORPUS.json")
    assert search_res.get("total_count") == 0, search_res


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--live",
        action="store_true",
        help="Also run read-only live GitHub REST API checks via `gh api`",
    )
    args = parser.parse_args()
    run_offline_checks()
    if args.live:
        run_live_checks()
        print("[PASS] Verified offline branch-split policy models and live GitHub orphan-branch API witnesses.")
    else:
        print("[PASS] Verified offline crates.io, Environment branch/tag, and actions/cache polarity models.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
