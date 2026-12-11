#!/usr/bin/env python3
"""Read-only git commit-churn census classifying TCB vs. non-TCB commits and diff sizes."""

from __future__ import annotations

import argparse
import collections
import json
import re
import subprocess


def normalize_path(path: str) -> str:
    if " => " in path:
        m = re.match(r"^(.*)\{[^}]* => ([^}]*)\}(.*)$", path)
        if m:
            return m.group(1) + m.group(2) + m.group(3)
        return path.split(" => ", 1)[1]
    return path


def is_tcb_path(path: str) -> bool:
    return (
        path.startswith("trusted/")
        or path.startswith(".github/")
        or path.startswith("ci/")
        or path in ("Cargo.toml", "Cargo.lock", "flake.nix", "flake.lock")
    )


def median(values: list[int]) -> float:
    if not values:
        return 0.0
    s = sorted(values)
    n = len(s)
    return float(s[n // 2]) if n % 2 else (s[n // 2 - 1] + s[n // 2]) / 2.0


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, help="Path to a git checkout")
    parser.add_argument("--rev", default="HEAD", help="Git revision to inspect")
    args = parser.parse_args()

    head = subprocess.check_output(["git", "-C", args.repo, "rev-parse", args.rev], text=True).strip()
    log = subprocess.check_output(
        ["git", "-C", args.repo, "log", "--numstat", "--format=COMMIT:%H|%ad|%s", "--date=short", head],
        text=True,
    )

    commits: list[dict[str, object]] = []
    cur: dict[str, object] | None = None
    for line in log.splitlines():
        if line.startswith("COMMIT:"):
            if cur is not None:
                commits.append(cur)
            sha, date, subj = line[7:].split("|", 2)
            cur = {"sha": sha, "date": date, "subject": subj, "files": []}
        elif "\t" in line and cur is not None:
            a, d, path = line.split("\t", 2)
            files = cur["files"]
            assert isinstance(files, list)
            files.append((int(a) if a.isdigit() else 0, int(d) if d.isdigit() else 0, normalize_path(path)))
    if cur is not None:
        commits.append(cur)

    counts = collections.Counter()
    tcb_only_diffs: list[int] = []
    mixed_tcb_diffs: list[int] = []
    mixed_total_diffs: list[int] = []
    loc_tcb = loc_vendor = loc_nontcb_novendor = 0

    for c in commits:
        files = c["files"]
        assert isinstance(files, list)
        t_loc = sum(a + d for a, d, p in files if is_tcb_path(p))
        v_loc = sum(a + d for a, d, p in files if p.startswith("vendor/"))
        nv_loc = sum(a + d for a, d, p in files if not is_tcb_path(p) and not p.startswith("vendor/"))
        loc_tcb += t_loc
        loc_vendor += v_loc
        loc_nontcb_novendor += nv_loc

        has_t = any(is_tcb_path(p) for _, _, p in files)
        has_nt = any(not is_tcb_path(p) for _, _, p in files)
        if has_t and has_nt:
            counts["mixed"] += 1
            mixed_tcb_diffs.append(t_loc)
            mixed_total_diffs.append(t_loc + v_loc + nv_loc)
        elif has_t:
            counts["tcb_only"] += 1
            tcb_only_diffs.append(t_loc)
        elif has_nt:
            counts["nontcb_only"] += 1
        else:
            counts["empty"] += 1

    print(json.dumps({
        "revision": head,
        "total_commits": len(commits),
        "date_range": [commits[-1]["date"], commits[0]["date"]] if commits else [],
        "commit_counts": dict(counts),
        "line_churn": {
            "tcb": loc_tcb,
            "nontcb_excluding_vendor": loc_nontcb_novendor,
            "vendor": loc_vendor,
            "tcb_pct_total": round(100.0 * loc_tcb / max(1, loc_tcb + loc_nontcb_novendor + loc_vendor), 2),
            "tcb_pct_excluding_vendor": round(100.0 * loc_tcb / max(1, loc_tcb + loc_nontcb_novendor), 2),
        },
        "tcb_only_diff_stats": {
            "median_loc": median(tcb_only_diffs),
            "gt_400": sum(1 for x in tcb_only_diffs if x > 400),
            "gt_1000": sum(1 for x in tcb_only_diffs if x > 1000),
        },
        "mixed_diff_stats": {
            "median_tcb_loc": median(mixed_tcb_diffs),
            "median_total_loc": median(mixed_total_diffs),
            "total_gt_400": sum(1 for x in mixed_total_diffs if x > 400),
            "total_gt_1000": sum(1 for x in mixed_total_diffs if x > 1000),
        },
    }, indent=2))


if __name__ == "__main__":
    main()
