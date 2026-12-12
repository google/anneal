#!/usr/bin/env python3
"""Read-only probe comparing check-run app.id/app.slug between GitHub Org Required Workflows and repo workflows."""
from __future__ import annotations

import argparse
import json
import subprocess


def gh_json(endpoint: str) -> dict:
    raw = subprocess.check_output(["gh", "api", endpoint], text=True)
    return json.loads(raw)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo", default="google/zerocopy")
    ap.add_argument("--org-run-id", type=int, default=47713978111)
    ap.add_argument("--json-out")
    args = ap.parse_args()

    run_meta = gh_json(f"repos/{args.repo}/actions/runs/{args.org_run_id}")
    jobs_meta = gh_json(f"repos/{args.repo}/actions/runs/{args.org_run_id}/jobs")
    head_sha = run_meta["head_sha"]

    org_job_check_ids = {j["id"] for j in jobs_meta.get("jobs", [])}
    all_checks = []
    page = 1
    while True:
        chunk = gh_json(f"repos/{args.repo}/commits/{head_sha}/check-runs?per_page=100&page={page}")
        runs = chunk.get("check_runs", [])
        all_checks.extend(runs)
        if len(runs) < 100:
            break
        page += 1

    org_checks = []
    repo_actions_checks = []
    other_checks = []
    for cr in all_checks:
        rec = {
            "id": cr["id"],
            "name": cr["name"],
            "app_id": (cr.get("app") or {}).get("id"),
            "app_slug": (cr.get("app") or {}).get("slug"),
            "check_suite_id": (cr.get("check_suite") or {}).get("id"),
            "details_url": cr.get("details_url"),
            "conclusion": cr.get("conclusion"),
        }
        if cr["id"] in org_job_check_ids:
            org_checks.append(rec)
        elif rec["app_id"] == 15368:
            repo_actions_checks.append(rec)
        else:
            other_checks.append(rec)

    res = {
        "repo": args.repo,
        "head_sha": head_sha,
        "org_required_workflow_run": {
            "id": run_meta["id"],
            "name": run_meta.get("name"),
            "path": run_meta.get("path"),
            "event": run_meta.get("event"),
            "head_branch": run_meta.get("head_branch"),
        },
        "org_required_workflow_check_runs": org_checks,
        "repo_actions_check_run_count": len(repo_actions_checks),
        "repo_actions_app_ids": sorted({c["app_id"] for c in repo_actions_checks}),
        "org_required_workflow_app_ids": sorted({c["app_id"] for c in org_checks}),
        "other_check_runs": other_checks,
    }
    text = json.dumps(res, indent=2)
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            f.write(text + "\n")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
