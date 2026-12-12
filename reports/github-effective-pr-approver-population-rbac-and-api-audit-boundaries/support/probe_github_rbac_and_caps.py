#!/usr/bin/env python3
"""Read-only revalidation probe for GitHub REST/GraphQL RBAC visibility boundaries
and API schema contracts.

Usage:
    python3 support/probe_github_rbac_and_caps.py --repo astral-sh/uv

Safety invariant: prints ONLY HTTP status codes, presence/omission of sensitive
fields (`default_repository_permission`, `bypass_actors`), and GraphQL union/enum
type metadata. Never dumps organization member lists or private user identities.
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
from typing import Any


def run_gh_status(endpoint: str) -> tuple[int, str, str]:
    proc = subprocess.run(
        ["gh", "api", "-i", endpoint],
        capture_output=True,
        text=True,
        check=False,
    )
    first_line = (proc.stdout or proc.stderr).splitlines()[0] if (proc.stdout or proc.stderr) else ""
    return proc.returncode, first_line, proc.stdout


def probe_repo_visibility(repo: str) -> dict[str, Any]:
    org = repo.split("/", 1)[0]
    endpoints = [
        f"repos/{repo}/collaborators?per_page=1",
        f"repos/{repo}/teams?per_page=1",
        f"orgs/{org}",
        f"orgs/{org}/custom-repository-roles",
        f"orgs/{org}/organization-roles",
        f"orgs/{org}/installations",
        f"repos/{repo}/installation",
        f"repos/{repo}/keys",
        f"repos/{repo}/rulesets?includes_parents=true",
        f"repos/{repo}/rulesets/rule-suites",
        f"orgs/{org}/rulesets",
        f"repos/{repo}/environments",
        f"repos/{repo}/actions/permissions/workflow",
        f"repos/{repo}/branches/main/protection",
        f"orgs/{org}/audit-log?per_page=1",
    ]
    results: dict[str, Any] = {"repo": repo, "endpoints": {}}
    for ep in endpoints:
        rc, status_line, raw = run_gh_status(ep)
        entry: dict[str, Any] = {"status_line": status_line, "rc": rc}
        if ep == f"orgs/{org}" and rc == 0 and "\r\n\r\n" in raw:
            body = json.loads(raw.split("\r\n\r\n", 1)[1])
            entry["has_default_repository_permission_key"] = (
                "default_repository_permission" in body
            )
            entry["has_two_factor_requirement_enabled_key"] = (
                "two_factor_requirement_enabled" in body
            )
        results["endpoints"][ep] = entry
    return results


def probe_graphql_enums() -> dict[str, Any]:
    q1 = """
    {
      actor: __type(name: "Actor") { possibleTypes { name } }
      envReviewer: __type(name: "DeploymentReviewer") { possibleTypes { name } }
    }
    """
    q2 = """
    {
      bypassActor: __type(name: "BypassActor") { possibleTypes { name } }
      permGranter: __type(name: "PermissionGranter") { possibleTypes { name } }
      repoPerm: __type(name: "RepositoryPermission") { enumValues { name } }
    }
    """
    out: dict[str, Any] = {}
    for q in (q1, q2):
        proc = subprocess.run(
            ["gh", "api", "graphql", "-f", f"query={q}"],
            capture_output=True,
            text=True,
            check=True,
        )
        out.update(json.loads(proc.stdout)["data"])
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--repo",
        action="append",
        default=[],
        help="Public GitHub repository owner/name to probe (may be repeated)",
    )
    ap.add_argument(
        "--skip-graphql",
        action="store_true",
        help="Skip GraphQL schema introspection check",
    )
    args = ap.parse_args()
    repos = args.repo or ["astral-sh/uv"]

    report: dict[str, Any] = {
        "visibility_probes": [probe_repo_visibility(r) for r in repos]
    }
    if not args.skip_graphql:
        report["graphql_types"] = probe_graphql_enums()

    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
