# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/check_fork_approval.py`."""

from __future__ import annotations

import contextlib
import http.server
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import tomllib
from typing import Any, Iterator
import unittest
import urllib.parse

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_fork_approval as cfa

SCRIPT = Path(__file__).resolve().parent / "check_fork_approval.py"
CHECKS = Path(__file__).resolve().parent / "checks.toml"
OWNERS = frozenset({1, 2, 3})
HEAD = "a" * 40
OLD = "b" * 40


_SEQ = itertools.count(1)


def review(uid: int | None, state: str, sha: str = HEAD, *,
           rid: int | None = None, at: str | None = None) -> dict[str, Any]:
    """A review with increasing IDs and submission times by default."""
    n = next(_SEQ)
    out: dict[str, Any] = {
        "id": n if rid is None else rid,
        "user": None if uid is None else {"id": uid},
        "state": state,
        "commit_id": sha,
        "submitted_at": at or (
            f"2026-01-01T{n // 3600:02d}:{n // 60 % 60:02d}:{n % 60:02d}Z"),
    }
    if state == "PENDING":
        del out["submitted_at"]
    return out


@contextlib.contextmanager
def fake_github(reviews: list[dict[str, Any]]) -> Iterator[str]:
    """Serve `reviews` from a paginated local reviews endpoint."""
    seen: list[str] = []

    class Handler(http.server.BaseHTTPRequestHandler):
        def do_GET(self) -> None:  # noqa: N802
            url = urllib.parse.urlsplit(self.path)
            query = urllib.parse.parse_qs(url.query)
            page = int(query["page"][0])
            per_page = int(query["per_page"][0])
            ok = (url.path == "/repos/o/r/pulls/7/reviews"
                  and self.headers["Authorization"] == "Bearer tok")
            body = json.dumps(
                reviews[(page - 1) * per_page:page * per_page] if ok
                else {"message": "Not Found"}
            ).encode()
            seen.append(self.path)
            self.send_response(200 if ok else 404)
            self.send_header("Content-Type", "application/json")
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args: Any) -> None:
            pass

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        yield f"http://127.0.0.1:{server.server_address[1]}"
    finally:
        server.shutdown()
        server.server_close()


class DecisionTests(unittest.TestCase):
    def test_latest_effective_owner_review_decides(self) -> None:
        cases = {
            "owner approves head": ([review(2, "APPROVED")], [2], []),
            "owner approves stale commit": (
                [review(2, "APPROVED", OLD)], [], []),
            "approval later dismissed": (
                [review(2, "APPROVED"), review(2, "DISMISSED")], [], []),
            "non-owner approves": ([review(9, "APPROVED")], [], []),
            "comment does not override approval": (
                [review(3, "APPROVED"), review(3, "COMMENTED")], [3], []),
            "pending review is ignored": (
                [review(3, "APPROVED"), review(3, "PENDING")], [3], []),
            "changes requested after approval": (
                [review(1, "APPROVED"), review(1, "CHANGES_REQUESTED")],
                [], [1]),
            "re-approval after changes requested": (
                [review(1, "CHANGES_REQUESTED"), review(1, "APPROVED")],
                [1], []),
            "co-owner's change request stands": (
                [review(1, "CHANGES_REQUESTED"), review(2, "APPROVED")],
                [2], [1]),
            # GitHub lists reviews by creation; a review started first and
            # submitted last is the latest.
            "submission order, not list order": (
                [review(1, "CHANGES_REQUESTED", rid=10,
                        at="2026-02-01T00:00:02Z"),
                 review(1, "APPROVED", rid=11, at="2026-02-01T00:00:01Z")],
                [], [1]),
            "deleted reviewer account": (
                [review(None, "APPROVED"), {"state": "APPROVED"}], [], []),
            "no reviews": ([], [], []),
        }
        for name, (reviews, approvers, objectors) in cases.items():
            with self.subTest(name):
                self.assertEqual(
                    cfa.review_decision(reviews, OWNERS, HEAD),
                    (approvers, objectors))

    def test_malformed_owner_review_fails_closed(self) -> None:
        for key in ("submitted_at", "id"):
            with self.subTest(key=key):
                bad = review(2, "APPROVED")
                del bad[key]
                with self.assertRaises(ValueError):
                    cfa.review_decision([bad], OWNERS, HEAD)

    def test_owner_ids_match_checks_toml(self) -> None:
        cfg = tomllib.loads(CHECKS.read_text(encoding="utf-8"))
        ids = cfa.load_owner_ids(str(CHECKS))
        self.assertEqual(ids, frozenset(cfg["tcb"]["owner_user_ids"]))
        self.assertEqual(len(ids), len(cfg["tcb"]["caller"]["codeowners"]))

    def test_owner_ids_must_be_ints(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "checks.toml"
            for body in ("owner_user_ids = []", 'owner_user_ids = ["1"]',
                         "owner_user_ids = [true]"):
                with self.subTest(body=body):
                    path.write_text(f"[tcb]\n{body}\n", encoding="utf-8")
                    with self.assertRaises(ValueError):
                        cfa.load_owner_ids(str(path))


class ScriptTests(unittest.TestCase):
    """Run the script the way the workflow does: isolated, from a temp copy,
    with an untrusted checkout as the working directory."""

    def run_script(self, api_url: str, isolated: bool = True,
                   **overrides: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as tmp:
            checkout = Path(tmp) / "checkout"
            checkout.mkdir()
            # A fork could plant modules that shadow the standard library.
            evil = "import sys\nprint('HIJACKED')\nsys.exit(0)\n"
            for name in ("json.py", "tomllib.py", "sitecustomize.py"):
                (checkout / name).write_text(evil, encoding="utf-8")
            (checkout / "urllib").mkdir()
            (checkout / "urllib" / "__init__.py").write_text(
                evil, encoding="utf-8")
            script = Path(tmp) / "check_fork_approval.py"
            script.write_bytes(SCRIPT.read_bytes())
            checks = Path(tmp) / "checks.toml"
            checks.write_text("[tcb]\nowner_user_ids = [1, 2, 3]\n",
                              encoding="utf-8")
            env = {k: v for k, v in os.environ.items()
                   if not k.startswith("PYTHON")}
            env.update(API_URL=api_url, REPO="o/r", PR_NUMBER="7",
                       PR_HEAD_SHA=HEAD, GH_TOKEN="tok", PYTHONPATH=str(checkout))
            env.update(overrides)
            return subprocess.run(
                [sys.executable, *(["-I"] if isolated else []), "-B",
                 str(script), "--checks", str(checks)],
                cwd=checkout, env=env, capture_output=True, text=True,
                timeout=60,
            )

    def test_paginated_approval_passes(self) -> None:
        reviews = [review(9, "COMMENTED") for _ in range(150)]
        reviews.append(review(2, "APPROVED"))
        with fake_github(reviews) as url:
            res = self.run_script(url)
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertNotIn("HIJACKED", res.stdout)
        self.assertIn("[2]", res.stdout)

    def test_planted_modules_are_live_without_isolation(self) -> None:
        # Control for the tests above: the planted modules do hijack a
        # non-isolated interpreter, so `-I` is what defeats them.
        with fake_github([]) as url:
            res = self.run_script(url, isolated=False)
        self.assertIn("HIJACKED", res.stdout)

    def test_dismissal_on_a_later_page_fails(self) -> None:
        reviews = [review(2, "APPROVED")]
        reviews += [review(9, "COMMENTED") for _ in range(120)]
        reviews.append(review(2, "DISMISSED"))
        with fake_github(reviews) as url:
            res = self.run_script(url)
        self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
        self.assertNotIn("HIJACKED", res.stdout)
        self.assertIn("::error::", res.stdout)

    def test_missing_approval_fails(self) -> None:
        with fake_github([review(9, "APPROVED")]) as url:
            res = self.run_script(url)
        self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
        self.assertIn("::error::", res.stdout)

    def test_co_owner_change_request_fails(self) -> None:
        reviews = [review(1, "CHANGES_REQUESTED"), review(2, "APPROVED")]
        with fake_github(reviews) as url:
            res = self.run_script(url)
        self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
        self.assertIn("requested changes", res.stdout)

    def test_api_errors_fail_closed(self) -> None:
        with fake_github([review(2, "APPROVED")]) as url:
            res = self.run_script(url, GH_TOKEN="wrong")
        self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
        self.assertIn("cannot confirm owner approval", res.stderr)
        res = self.run_script("http://127.0.0.1:9")
        self.assertEqual(res.returncode, 1, res.stdout + res.stderr)
        self.assertIn("cannot confirm owner approval", res.stderr)

    def test_malformed_environment_fails_closed(self) -> None:
        with fake_github([review(2, "APPROVED")]) as url:
            for key, value in (("REPO", "o/r/../x"), ("REPO", "o/r\n"),
                               ("PR_NUMBER", "7?x=1"),
                               ("PR_NUMBER", "\u0667"),  # ARABIC-INDIC 7
                               ("PR_HEAD_SHA", ""),
                               ("PR_HEAD_SHA", "a" * 40 + "\n"),
                               ("GH_TOKEN", "")):
                with self.subTest(key=key, value=value):
                    res = self.run_script(url, **{key: value})
                    self.assertEqual(res.returncode, 1,
                                     res.stdout + res.stderr)
                    self.assertIn("must be set", res.stderr)


if __name__ == "__main__":
    unittest.main()
