#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Require a code owner's approval on pull requests from external forks.

A pull request that touches no `CODEOWNERS` path needs no approving review
to merge, so a maintainer who approves a fork's workflow run could merge
outside code without reviewing it. `anneal-pr-hygiene.yml` closes that gap:
for every `pull_request` event whose head repository is not this repository,
it runs this script, which passes only if a user listed in
`[tcb].owner_user_ids` has an `APPROVED` review on the PR's current head
commit that is still in effect, and no listed user's review in effect
requests changes.

An owner's latest submitted `APPROVED`, `CHANGES_REQUESTED`, or `DISMISSED`
review is in effect; comments do not change it. The workflow reads this
script and `ci/checks.toml` from the PR's base branch and runs it with
`python3 -I -B` before any code from the fork's checkout runs, so no file
from the fork is imported or executed.

Review events do not re-run this check. After an owner approves, re-run the
failed `PR hygiene` job; if an owner later dismisses an approval or requests
changes, re-run it before enqueueing the pull request.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
import tomllib
from typing import Any, Iterable
import urllib.request

PER_PAGE = 100
MAX_PAGES = 30
EFFECTIVE_STATES = frozenset({"APPROVED", "CHANGES_REQUESTED", "DISMISSED"})
REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")


def load_owner_ids(checks_path: str) -> frozenset[int]:
    """Return `[tcb].owner_user_ids` from `ci/checks.toml`."""
    with open(checks_path, "rb") as fh:
        ids = tomllib.load(fh)["tcb"]["owner_user_ids"]
    if not ids or not all(type(i) is int for i in ids):
        raise ValueError("`[tcb].owner_user_ids` must be a non-empty int list")
    return frozenset(ids)


def review_decision(
    reviews: Iterable[dict[str, Any]], owners: frozenset[int], head_sha: str
) -> tuple[list[int], list[int]]:
    """Return `(approvers, objectors)` among `owners`.

    Approvers' latest effective review approves `head_sha`; objectors' latest
    effective review requests changes. Reviews are ordered by submission
    time, then ID, since GitHub lists them by creation.
    """
    effective = []
    for review in reviews:
        uid = (review.get("user") or {}).get("id")
        state = review.get("state")
        if type(uid) is not int or uid not in owners:
            continue
        if state not in EFFECTIVE_STATES:
            continue
        submitted, rid = review.get("submitted_at"), review.get("id")
        if (not isinstance(submitted, str) or not submitted
                or type(rid) is not int):
            raise ValueError(
                f"owner review {rid!r} lacks `submitted_at` or `id`")
        effective.append((submitted, rid, uid, state, review.get("commit_id")))
    latest: dict[int, tuple[str, Any]] = {}
    for _, _, uid, state, sha in sorted(effective):
        latest[uid] = (state, sha)
    approvers = sorted(
        uid for uid, s in latest.items() if s == ("APPROVED", head_sha)
    )
    objectors = sorted(
        uid for uid, (state, _) in latest.items()
        if state == "CHANGES_REQUESTED"
    )
    return approvers, objectors


def fetch_reviews(
    api_url: str, repo: str, number: str, token: str
) -> list[dict[str, Any]]:
    """List every review on the pull request, oldest first."""
    reviews: list[dict[str, Any]] = []
    for page in range(1, MAX_PAGES + 1):
        req = urllib.request.Request(
            f"{api_url}/repos/{repo}/pulls/{number}/reviews"
            f"?per_page={PER_PAGE}&page={page}",
            headers={
                "Accept": "application/vnd.github+json",
                "Authorization": f"Bearer {token}",
                "X-GitHub-Api-Version": "2022-11-28",
            },
        )
        with urllib.request.urlopen(req, timeout=30) as resp:
            batch = json.load(resp)
        if not isinstance(batch, list):
            raise ValueError("reviews response is not a JSON list")
        reviews.extend(batch)
        if len(batch) < PER_PAGE:
            return reviews
    raise ValueError(
        f"pull request has more than {MAX_PAGES * PER_PAGE} reviews"
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--checks", required=True,
        help="`ci/checks.toml` extracted from the PR's base branch",
    )
    args = parser.parse_args(argv)
    env = os.environ
    repo = env.get("REPO", "")
    number = env.get("PR_NUMBER", "")
    head_sha = env.get("PR_HEAD_SHA", "")
    token = env.get("GH_TOKEN", "")
    api_url = env.get("API_URL", "https://api.github.com").rstrip("/")
    if not (REPO_RE.fullmatch(repo) and number.isascii() and number.isdigit()
            and SHA_RE.fullmatch(head_sha) and token):
        print("error: REPO, PR_NUMBER, PR_HEAD_SHA, and GH_TOKEN must be set",
              file=sys.stderr)
        return 1
    try:
        owners = load_owner_ids(args.checks)
        reviews = fetch_reviews(api_url, repo, number, token)
    except (OSError, ValueError, KeyError) as exc:
        # `urllib.error.URLError` is an `OSError`; malformed JSON or TOML is a
        # `ValueError`. Either way the approval cannot be confirmed.
        print(f"error: cannot confirm owner approval: {exc}", file=sys.stderr)
        return 1
    try:
        approvers, objectors = review_decision(reviews, owners, head_sha)
    except ValueError as exc:
        print(f"error: cannot confirm owner approval: {exc}", file=sys.stderr)
        return 1
    if objectors:
        print(f"::error::Code owners with user IDs {objectors} requested "
              f"changes on this fork pull request.")
        return 1
    if approvers:
        print(f"Fork pull request approved at {head_sha} by owner user IDs "
              f"{approvers}.")
        return 0
    print(f"::error::Pull requests from forks need an APPROVED review from a "
          f"code owner on head commit {head_sha}. After approving, re-run "
          f"this job.")
    return 1


if __name__ == "__main__":
    sys.exit(main())
