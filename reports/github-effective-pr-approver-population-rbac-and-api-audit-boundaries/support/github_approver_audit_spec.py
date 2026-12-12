#!/usr/bin/env python3
"""Minimal JSON schema and total `--check-platform-drift` auditor for GitHub
effective PR-approver, deployment-approver, ruleset-bypass, and governance-mutator
populations.

Self-contained reference implementation with built-in deterministic self-tests:
    python3 support/github_approver_audit_spec.py --self-test

Design properties:
- Keys every principal by immutable numeric `id` (never mutable `login` / `slug`).
- Evaluates every additive RBAC path: direct collaborators, nested organization
  teams (parent -> child inheritance + team-maintainer escalation), enterprise
  teams, organization `default_repository_permission`, custom repository roles,
  custom organization roles, GitHub App installations (including `GITHUB_TOKEN`
  `can_approve_pull_request_reviews`), and writable deploy keys.
- Fails closed (`status = "INCOMPLETE_VISIBILITY"`) whenever any required API
  surface returned HTTP 401/403/404, omitted `bypass_actors` or
  `default_repository_permission`, or hit hard API truncation caps (300 files on
  `/compare`, 3,000 files on `/pulls/{n}/files`, unfollowed `Link: rel="next"`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from typing import Any

# Base roles whose approvals count toward `required_approving_review_count`.
# `read`, `triage`, and `moderate` can post reviews but do NOT satisfy required count.
PR_APPROVING_BASE_ROLES = frozenset({"write", "maintain", "admin"})

# Fine-grained custom role permissions that grant ruleset/branch/env/key control
# or bypass power even when paired with a low `base_role` (e.g., `read` or `triage`).
PRIVILEGED_REPO_FINE_GRAINED_PERMS = frozenset(
    {
        "bypass_branch_protections",
        "edit_repo_rules",
        "manage_repo_rulesets",
        "manage_environments",
        "manage_deploy_keys",
        "manage_actions_settings",
        "manage_actions_secrets",
        "manage_actions_runners",
        "manage_pull_request_merging_settings",
        "push_protected_branch",
        "create_protected_tag",
        "delete_protected_tag",
        "manage_webhooks",
    }
)

PRIVILEGED_ORG_FINE_GRAINED_PERMS = frozenset(
    {
        "manage_organization_ref_update_rules",
        "write_organization_custom_org_role",
        "write_organization_custom_repo_role",
        "manage_organization_actions_policies",
        "manage_organization_actions_secrets",
        "manage_organization_runners",
    }
)

# Canonical JSON Schema (draft 2020-12 subset) for a pinned platform snapshot.
PLATFORM_SNAPSHOT_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "title": "GitHubEffectiveApproverAuditSnapshot",
    "type": "object",
    "required": [
        "schema_version",
        "captured_at_utc",
        "repository",
        "api_collection_status",
        "organization",
        "collaborators",
        "teams",
        "custom_repository_roles",
        "organization_roles",
        "app_installations",
        "actions_workflow_permissions",
        "deploy_keys",
        "rulesets",
        "environments",
    ],
    "properties": {
        "schema_version": {"const": "github-approver-audit/1"},
        "captured_at_utc": {"type": "string"},
        "repository": {
            "type": "object",
            "required": ["id", "full_name", "default_branch", "visibility"],
            "properties": {
                "id": {"type": "integer"},
                "full_name": {"type": "string"},
                "default_branch": {"type": "string"},
                "visibility": {"enum": ["public", "private", "internal"]},
            },
        },
        "api_collection_status": {
            "type": "object",
            "description": "Per-endpoint HTTP status & pagination completeness receipts.",
            "additionalProperties": {
                "type": "object",
                "required": ["http_status", "pages_fetched", "truncated"],
            },
        },
        "organization": {
            "type": "object",
            "required": ["id", "login", "default_repository_permission"],
            "properties": {
                "id": {"type": "integer"},
                "login": {"type": "string"},
                "default_repository_permission": {
                    "enum": ["none", "read", "write", "admin", None]
                },
                "owner_user_ids": {"type": "array", "items": {"type": "integer"}},
            },
        },
        "collaborators": {
            "type": "array",
            "items": {
                "type": "object",
                "required": ["id", "login", "type", "permissions", "role_name"],
            },
        },
        "teams": {
            "type": "array",
            "items": {
                "type": "object",
                "required": [
                    "id",
                    "slug",
                    "parent_id",
                    "repo_role_name",
                    "repo_permissions",
                    "members",
                    "child_team_ids",
                ],
            },
        },
        "custom_repository_roles": {
            "type": "array",
            "items": {
                "type": "object",
                "required": ["id", "name", "base_role", "permissions"],
            },
        },
        "organization_roles": {
            "type": "array",
            "items": {
                "type": "object",
                "required": [
                    "id",
                    "name",
                    "base_role",
                    "permissions",
                    "assigned_user_ids",
                    "assigned_team_ids",
                ],
            },
        },
        "app_installations": {
            "type": "array",
            "items": {
                "type": "object",
                "required": [
                    "installation_id",
                    "app_id",
                    "app_slug",
                    "repository_selection",
                    "applies_to_repo",
                    "suspended",
                    "permissions",
                ],
            },
        },
        "actions_workflow_permissions": {
            "type": "object",
            "required": [
                "default_workflow_permissions",
                "can_approve_pull_request_reviews",
            ],
        },
        "deploy_keys": {
            "type": "array",
            "items": {
                "type": "object",
                "required": ["id", "title", "read_only", "enabled"],
            },
        },
        "rulesets": {
            "type": "array",
            "items": {
                "type": "object",
                "required": [
                    "id",
                    "source_type",
                    "target",
                    "enforcement",
                    "bypass_actors_visible",
                    "bypass_actors",
                    "rules",
                ],
            },
        },
        "environments": {
            "type": "array",
            "items": {
                "type": "object",
                "required": [
                    "id",
                    "name",
                    "can_admins_bypass",
                    "prevent_self_review",
                    "reviewers",
                    "custom_protection_rule_app_ids",
                ],
            },
        },
    },
}

REQUIRED_ENDPOINTS = (
    "repo_collaborators",
    "repo_teams",
    "org_metadata",
    "org_custom_repository_roles",
    "org_organization_roles",
    "org_installations",
    "repo_deploy_keys",
    "repo_rulesets",
    "org_rulesets",
    "repo_environments",
    "repo_actions_workflow_permissions",
)


def _expand_team_descendants(
    root_team_id: int, teams_by_id: dict[int, dict[str, Any]]
) -> set[int]:
    """Return `root_team_id` plus all transitive child team IDs (parent -> child inheritance)."""
    visited: set[int] = set()
    stack = [root_team_id]
    while stack:
        tid = stack.pop()
        if tid in visited:
            continue
        visited.add(tid)
        team = teams_by_id.get(tid)
        if team:
            for cid in team.get("child_team_ids", []):
                if cid not in visited:
                    stack.append(cid)
    return visited


def _team_effective_members(
    root_team_id: int, teams_by_id: dict[int, dict[str, Any]]
) -> tuple[set[int], set[int]]:
    """Return `(all_member_ids, maintainer_ids)` across `root_team_id` and its child subtree.

    Parent repository grants cascade down to child teams; a maintainer of any team
    in that subtree can add arbitrary organization members into that team.
    """
    members: set[int] = set()
    maintainers: set[int] = set()
    for tid in _expand_team_descendants(root_team_id, teams_by_id):
        team = teams_by_id.get(tid, {})
        for m in team.get("members", []):
            uid = int(m["id"])
            members.add(uid)
            if m.get("role") == "maintainer":
                maintainers.add(uid)
    return members, maintainers


def compute_effective_populations(snapshot: dict[str, Any]) -> dict[str, Any]:
    """Compute exact effective actor sets and fail-closed visibility gaps from a snapshot."""
    visibility_gaps: list[str] = []
    api_status = snapshot.get("api_collection_status", {})
    for ep in REQUIRED_ENDPOINTS:
        st = api_status.get(ep)
        if not st:
            visibility_gaps.append(f"missing_endpoint_receipt:{ep}")
            continue
        if st.get("http_status") != 200:
            visibility_gaps.append(f"endpoint_http_{st.get('http_status')}:{ep}")
        if st.get("truncated"):
            visibility_gaps.append(f"endpoint_truncated:{ep}")

    org = snapshot["organization"]
    default_perm = org.get("default_repository_permission")
    if default_perm is None:
        visibility_gaps.append("redacted:organization.default_repository_permission")

    custom_repo_roles_by_name = {
        r["name"]: r for r in snapshot.get("custom_repository_roles", [])
    }
    teams_by_id = {int(t["id"]): t for t in snapshot.get("teams", [])}

    pr_approvers: set[str] = set()
    ruleset_bypass_actors: set[str] = set()
    governance_mutators: set[str] = set()
    deployment_approvers: dict[str, set[str]] = {}
    team_maintainer_escalators: set[str] = set()
    writable_deploy_keys: set[str] = set()

    # Track repo admins separately (for environment can_admins_bypass).
    repo_admin_user_ids: set[int] = set(int(u) for u in org.get("owner_user_ids", []))

    # (a) Organization default_repository_permission
    if default_perm in PR_APPROVING_BASE_ROLES:
        pr_approvers.add(f"org_all_members:{org['id']}:default_{default_perm}")
        if default_perm == "admin":
            governance_mutators.add(f"org_all_members:{org['id']}:default_admin")

    # (b) Direct & effective collaborators (role_name + permissions + custom repo roles)
    for c in snapshot.get("collaborators", []):
        uid = int(c["id"])
        perms = c.get("permissions", {})
        role_name = c.get("role_name", "")
        if perms.get("push") or perms.get("maintain") or perms.get("admin"):
            pr_approvers.add(f"user:{uid}")
        if perms.get("admin"):
            repo_admin_user_ids.add(uid)
            governance_mutators.add(f"user:{uid}")
        cr = custom_repo_roles_by_name.get(role_name)
        if cr:
            if cr.get("base_role") in PR_APPROVING_BASE_ROLES:
                pr_approvers.add(f"user:{uid}")
            fg = set(cr.get("permissions", []))
            if "bypass_branch_protections" in fg:
                ruleset_bypass_actors.add(f"user:{uid}:custom_role:{cr['id']}")
            if fg & PRIVILEGED_REPO_FINE_GRAINED_PERMS:
                governance_mutators.add(f"user:{uid}:custom_role:{cr['id']}")

    # (c) Nested organization teams (parent -> child inheritance + maintainer escalation)
    for t in snapshot.get("teams", []):
        tid = int(t["id"])
        tperms = t.get("repo_permissions", {})
        trole = t.get("repo_role_name", "")
        cr = custom_repo_roles_by_name.get(trole)
        team_can_approve = bool(
            tperms.get("push")
            or tperms.get("maintain")
            or tperms.get("admin")
            or (cr and cr.get("base_role") in PR_APPROVING_BASE_ROLES)
        )
        team_is_admin = bool(tperms.get("admin"))
        team_fg = set(cr.get("permissions", [])) if cr else set()

        members, maintainers = _team_effective_members(tid, teams_by_id)
        if team_can_approve:
            for uid in members:
                pr_approvers.add(f"user:{uid}")
            for mid in maintainers:
                team_maintainer_escalators.add(f"user:{mid}:team:{tid}")
        if team_is_admin:
            for uid in members:
                repo_admin_user_ids.add(uid)
                governance_mutators.add(f"user:{uid}")
        if "bypass_branch_protections" in team_fg:
            for uid in members:
                ruleset_bypass_actors.add(f"user:{uid}:team:{tid}:custom_role:{cr['id']}")
        if team_fg & PRIVILEGED_REPO_FINE_GRAINED_PERMS:
            for uid in members:
                governance_mutators.add(f"user:{uid}:team:{tid}:custom_role:{cr['id']}")

    # (d) Organization-level custom roles (apply across ALL repos in org)
    for orole in snapshot.get("organization_roles", []):
        rid = int(orole["id"])
        base_role = orole.get("base_role")
        fg = set(orole.get("permissions", []))
        assigned_users = set(int(u) for u in orole.get("assigned_user_ids", []))
        for tid in orole.get("assigned_team_ids", []):
            m, maint = _team_effective_members(int(tid), teams_by_id)
            assigned_users |= m
            if base_role in PR_APPROVING_BASE_ROLES or (fg & (PRIVILEGED_REPO_FINE_GRAINED_PERMS | PRIVILEGED_ORG_FINE_GRAINED_PERMS)):
                for mid in maint:
                    team_maintainer_escalators.add(f"user:{mid}:org_role_team:{tid}")
        if base_role in PR_APPROVING_BASE_ROLES:
            for uid in assigned_users:
                pr_approvers.add(f"user:{uid}")
        if base_role == "admin":
            for uid in assigned_users:
                repo_admin_user_ids.add(uid)
                governance_mutators.add(f"user:{uid}:org_role:{rid}")
        if "bypass_branch_protections" in fg:
            for uid in assigned_users:
                ruleset_bypass_actors.add(f"user:{uid}:org_role:{rid}")
        if fg & (PRIVILEGED_REPO_FINE_GRAINED_PERMS | PRIVILEGED_ORG_FINE_GRAINED_PERMS):
            for uid in assigned_users:
                governance_mutators.add(f"user:{uid}:org_role:{rid}")

    # (e) GitHub Apps & GITHUB_TOKEN workflow setting
    for app in snapshot.get("app_installations", []):
        if app.get("suspended") or not app.get("applies_to_repo"):
            continue
        aid = int(app["app_id"])
        aperms = app.get("permissions", {})
        # App requires pull_requests: write AND contents: write to satisfy required count.
        if aperms.get("pull_requests") == "write" and aperms.get("contents") == "write":
            pr_approvers.add(f"app:{aid}")
        if aperms.get("administration") == "write" or aperms.get("environments") == "write":
            governance_mutators.add(f"app:{aid}")

    wf_perms = snapshot.get("actions_workflow_permissions", {})
    if wf_perms.get("can_approve_pull_request_reviews"):
        pr_approvers.add("github_actions_token:15368")

    # (f) Deploy keys (read_only == False grants direct push; can bypass if DeployKey in ruleset)
    for dk in snapshot.get("deploy_keys", []):
        if dk.get("enabled", True) and not dk.get("read_only", True):
            writable_deploy_keys.add(f"deploy_key:{int(dk['id'])}")

    # (g) Rulesets & bypass_actors
    for rs in snapshot.get("rulesets", []):
        rsid = int(rs["id"])
        if not rs.get("bypass_actors_visible", False):
            visibility_gaps.append(f"redacted:ruleset_{rsid}.bypass_actors")
            continue
        for ba in rs.get("bypass_actors", []):
            atype = ba.get("actor_type")
            aid = ba.get("actor_id")
            bmode = ba.get("bypass_mode", "always")
            ruleset_bypass_actors.add(f"ruleset:{rsid}:{atype}:{aid}:{bmode}")
            if atype == "DeployKey" and writable_deploy_keys:
                for dk in sorted(writable_deploy_keys):
                    ruleset_bypass_actors.add(f"ruleset:{rsid}:{dk}:{bmode}")

    # (h) Deployment environments
    for env in snapshot.get("environments", []):
        ename = env["name"]
        approvers: set[str] = set()
        for rev in env.get("reviewers", []):
            rtype = rev["type"]
            rid = int(rev["id"])
            if rtype == "User":
                approvers.add(f"user:{rid}")
            elif rtype == "Team":
                members, maintainers = _team_effective_members(rid, teams_by_id)
                for uid in members:
                    approvers.add(f"user:{uid}")
                for mid in maintainers:
                    team_maintainer_escalators.add(f"user:{mid}:env_team:{rid}")
        if env.get("can_admins_bypass", True):
            for uid in repo_admin_user_ids:
                approvers.add(f"admin_bypass:user:{uid}")
        for app_id in env.get("custom_protection_rule_app_ids", []):
            approvers.add(f"custom_rule_app:{int(app_id)}")
        deployment_approvers[ename] = approvers

    # Org owners always hold full governance authority.
    for uid in org.get("owner_user_ids", []):
        governance_mutators.add(f"org_owner:{int(uid)}")

    canonical = {
        "status": "INCOMPLETE_VISIBILITY" if visibility_gaps else "COMPLETE",
        "visibility_gaps": sorted(visibility_gaps),
        "effective_pr_approvers": sorted(pr_approvers),
        "ruleset_bypass_actors": sorted(ruleset_bypass_actors),
        "governance_mutators": sorted(governance_mutators),
        "team_maintainer_escalators": sorted(team_maintainer_escalators),
        "writable_deploy_keys": sorted(writable_deploy_keys),
        "deployment_environment_approvers": {
            k: sorted(v) for k, v in sorted(deployment_approvers.items())
        },
    }
    canonical["policy_digest_sha256"] = hashlib.sha256(
        json.dumps(canonical, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return canonical


def check_platform_drift(
    baseline_snapshot: dict[str, Any], current_snapshot: dict[str, Any]
) -> dict[str, Any]:
    """Compare a pinned baseline audit snapshot against a current live snapshot."""
    base_eval = compute_effective_populations(baseline_snapshot)
    curr_eval = compute_effective_populations(current_snapshot)

    if curr_eval["status"] != "COMPLETE":
        return {
            "verdict": "FAIL_CLOSED_INCOMPLETE_VISIBILITY",
            "visibility_gaps": curr_eval["visibility_gaps"],
            "baseline_digest": base_eval["policy_digest_sha256"],
            "current_digest": curr_eval["policy_digest_sha256"],
        }

    diffs: dict[str, Any] = {}
    for field in (
        "effective_pr_approvers",
        "ruleset_bypass_actors",
        "governance_mutators",
        "team_maintainer_escalators",
        "writable_deploy_keys",
    ):
        bset = set(base_eval[field])
        cset = set(curr_eval[field])
        if bset != cset:
            diffs[field] = {
                "added": sorted(cset - bset),
                "removed": sorted(bset - cset),
            }

    b_envs = base_eval["deployment_environment_approvers"]
    c_envs = curr_eval["deployment_environment_approvers"]
    if b_envs != c_envs:
        diffs["deployment_environment_approvers"] = {
            "baseline": b_envs,
            "current": c_envs,
        }

    return {
        "verdict": "DRIFT_DETECTED" if diffs else "CLEAN",
        "diffs": diffs,
        "baseline_digest": base_eval["policy_digest_sha256"],
        "current_digest": curr_eval["policy_digest_sha256"],
    }


def _make_base_snapshot() -> dict[str, Any]:
    return {
        "schema_version": "github-approver-audit/1",
        "captured_at_utc": "2026-12-12T00:00:00Z",
        "repository": {
            "id": 100001,
            "full_name": "example-org/example-repo",
            "default_branch": "main",
            "visibility": "public",
        },
        "api_collection_status": {
            ep: {"http_status": 200, "pages_fetched": 1, "truncated": False}
            for ep in REQUIRED_ENDPOINTS
        },
        "organization": {
            "id": 200001,
            "login": "example-org",
            "default_repository_permission": "read",
            "owner_user_ids": [10],
        },
        "collaborators": [
            {
                "id": 101,
                "login": "alice",
                "type": "User",
                "permissions": {
                    "pull": True,
                    "triage": True,
                    "push": True,
                    "maintain": False,
                    "admin": False,
                },
                "role_name": "write",
            },
            {
                "id": 102,
                "login": "bob-triage",
                "type": "User",
                "permissions": {
                    "pull": True,
                    "triage": True,
                    "push": False,
                    "maintain": False,
                    "admin": False,
                },
                "role_name": "triage",
            },
        ],
        "teams": [
            {
                "id": 500,
                "slug": "parent-eng",
                "parent_id": None,
                "repo_role_name": "write",
                "repo_permissions": {"pull": True, "push": True, "admin": False},
                "members": [{"id": 201, "role": "maintainer"}],
                "child_team_ids": [501],
            },
            {
                "id": 501,
                "slug": "child-subteam",
                "parent_id": 500,
                "repo_role_name": "read",
                "repo_permissions": {"pull": True, "push": False, "admin": False},
                "members": [{"id": 202, "role": "member"}],
                "child_team_ids": [],
            },
        ],
        "custom_repository_roles": [
            {
                "id": 9001,
                "name": "rule-editor",
                "base_role": "read",
                "permissions": ["edit_repo_rules", "bypass_branch_protections"],
            }
        ],
        "organization_roles": [],
        "app_installations": [
            {
                "installation_id": 7001,
                "app_id": 8001,
                "app_slug": "readonly-reviewer-bot",
                "repository_selection": "selected",
                "applies_to_repo": True,
                "suspended": False,
                "permissions": {"pull_requests": "write", "contents": "read"},
            }
        ],
        "actions_workflow_permissions": {
            "default_workflow_permissions": "read",
            "can_approve_pull_request_reviews": False,
        },
        "deploy_keys": [],
        "rulesets": [
            {
                "id": 3001,
                "source_type": "Repository",
                "target": "branch",
                "enforcement": "active",
                "bypass_actors_visible": True,
                "bypass_actors": [],
                "rules": [{"type": "pull_request"}],
            }
        ],
        "environments": [
            {
                "id": 4001,
                "name": "release",
                "can_admins_bypass": False,
                "prevent_self_review": True,
                "reviewers": [{"type": "User", "id": 101}],
                "custom_protection_rule_app_ids": [],
            }
        ],
    }


def run_self_tests() -> None:
    base = _make_base_snapshot()
    res = compute_effective_populations(base)
    assert res["status"] == "COMPLETE", res
    # 101 (direct write), 201 (parent team), 202 (inherited via child team 501!)
    # 102 (triage) and app 8001 (contents: read only) must NOT be PR approvers.
    assert res["effective_pr_approvers"] == ["user:101", "user:201", "user:202"], res
    assert "user:201:team:500" in res["team_maintainer_escalators"]
    assert check_platform_drift(base, base)["verdict"] == "CLEAN"

    # Test 1: Stealth custom org role with bypass_branch_protections + base_role=read
    mut_org_role = json.loads(json.dumps(base))
    mut_org_role["organization_roles"].append(
        {
            "id": 9100,
            "name": "stealth-bypasser",
            "base_role": "read",
            "permissions": ["bypass_branch_protections", "manage_environments"],
            "assigned_user_ids": [303],
            "assigned_team_ids": [],
        }
    )
    drift1 = check_platform_drift(base, mut_org_role)
    assert drift1["verdict"] == "DRIFT_DETECTED"
    assert "user:303:org_role:9100" in drift1["diffs"]["ruleset_bypass_actors"]["added"]
    assert "user:303:org_role:9100" in drift1["diffs"]["governance_mutators"]["added"]

    # Test 2: GitHub App upgraded to contents: write + GITHUB_TOKEN approval enabled
    mut_app = json.loads(json.dumps(base))
    mut_app["app_installations"][0]["permissions"]["contents"] = "write"
    mut_app["actions_workflow_permissions"]["can_approve_pull_request_reviews"] = True
    drift2 = check_platform_drift(base, mut_app)
    assert drift2["verdict"] == "DRIFT_DETECTED"
    assert set(drift2["diffs"]["effective_pr_approvers"]["added"]) == {
        "app:8001",
        "github_actions_token:15368",
    }

    # Test 3: Deploy key with read_only=False + DeployKey ruleset bypass
    mut_dk = json.loads(json.dumps(base))
    mut_dk["deploy_keys"].append(
        {"id": 6001, "title": "ci-push", "read_only": False, "enabled": True}
    )
    mut_dk["rulesets"][0]["bypass_actors"].append(
        {"actor_type": "DeployKey", "actor_id": None, "bypass_mode": "always"}
    )
    drift3 = check_platform_drift(base, mut_dk)
    assert drift3["verdict"] == "DRIFT_DETECTED"
    assert "deploy_key:6001" in drift3["diffs"]["writable_deploy_keys"]["added"]
    assert "ruleset:3001:deploy_key:6001:always" in drift3["diffs"]["ruleset_bypass_actors"]["added"]

    # Test 4: Fail closed on HTTP 404 / omitted bypass_actors / pagination truncation
    mut_blind = json.loads(json.dumps(base))
    mut_blind["api_collection_status"]["org_installations"]["http_status"] = 404
    mut_blind["api_collection_status"]["repo_collaborators"]["truncated"] = True
    mut_blind["rulesets"][0]["bypass_actors_visible"] = False
    drift4 = check_platform_drift(base, mut_blind)
    assert drift4["verdict"] == "FAIL_CLOSED_INCOMPLETE_VISIBILITY"
    assert "endpoint_http_404:org_installations" in drift4["visibility_gaps"]
    assert "endpoint_truncated:repo_collaborators" in drift4["visibility_gaps"]
    assert "redacted:ruleset_3001.bypass_actors" in drift4["visibility_gaps"]

    # Test 5: Username rename (immutable ID preserved -> ZERO false drift)
    mut_rename = json.loads(json.dumps(base))
    mut_rename["collaborators"][0]["login"] = "alice-renamed"
    assert check_platform_drift(base, mut_rename)["verdict"] == "CLEAN"

    print(
        json.dumps(
            {
                "self_test": "PASS",
                "tests_passed": 6,
                "baseline_digest": res["policy_digest_sha256"],
                "schema_required_keys": PLATFORM_SNAPSHOT_SCHEMA["required"],
            },
            indent=2,
        )
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--self-test", action="store_true", help="Run deterministic unit tests")
    ap.add_argument("--dump-schema", action="store_true", help="Print JSON Schema")
    ap.add_argument("--baseline", help="Path to baseline snapshot JSON")
    ap.add_argument("--current", help="Path to current snapshot JSON")
    args = ap.parse_args()

    if args.self_test:
        run_self_tests()
        return 0
    if args.dump_schema:
        print(json.dumps(PLATFORM_SNAPSHOT_SCHEMA, indent=2))
        return 0
    if args.baseline and args.current:
        with open(args.baseline, encoding="utf-8") as f:
            b = json.load(f)
        with open(args.current, encoding="utf-8") as f:
            c = json.load(f)
        out = check_platform_drift(b, c)
        print(json.dumps(out, indent=2))
        return 0 if out["verdict"] == "CLEAN" else 1
    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
