# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Tests for `third-party-notices` (blocking) and `acknowledgments` (advisory)."""

from __future__ import annotations

import os
import subprocess
import sys

from .support import (
    ambient_env,
    GOOD_MESSAGE,
    HEADER_LEAN,
    HEADER_MD,
    HEADER_PY,
    HEADER_RS,
    SCRIPT,
    TRAILER,
    git,
)


class ThirdPartyNoticesCases:
    """Blocking full-tree `third-party-notices` checks."""

    def test_missing_notices_file_fails_closed(self):
        git(self.repo, "rm", "THIRD_PARTY_NOTICES.md")
        self.commit()
        self.assert_finding("third-party-notices",
                            "missing `THIRD_PARTY_NOTICES.md`")

    def test_unlisted_vendor_and_font_roots_fail_and_cannot_be_waived(self):
        self.write("vendor/foo/spec.md", "upstream spec\n")
        self.write("site/static/fonts/serif/font.ttf", "ttf\n")
        self.commit(
            "[ci] Add vendored files\n\n"
            "Add vendored files to test non-waivable notices.\n\n"
            "Skip-pr-hygiene: third-party-notices -- Try to waive.\n"
            f"{TRAILER}\n"
        )
        found = self.findings()
        checks = {(f["check"], f["message"]) for f in found}
        self.assertTrue(
            any(c == "third-party-notices" and "`vendor/foo/`" in m
                for c, m in checks),
            found,
        )
        self.assertTrue(
            any(c == "third-party-notices"
                and "`site/static/fonts/serif/`" in m
                for c, m in checks),
            found,
        )
        self.assertTrue(
            any(c == "skip-pr-hygiene" for c, _ in checks),
            found,
        )

    def test_prose_mention_does_not_satisfy_heading_requirement(self):
        self.write("vendor/bar/lib.rs", "fn main() {}\n")
        self.write(
            "THIRD_PARTY_NOTICES.md",
            HEADER_MD + "\n# Third-Party Notices\n\n"
            "We do not use `vendor/bar/` here.\n",
        )
        self.commit()
        self.assert_finding("third-party-notices", "`vendor/bar/`")

        self.write(
            "THIRD_PARTY_NOTICES.md",
            HEADER_MD + "\n# Third-Party Notices\n\n"
            "### `vendor/bar/` (`bar`)\n\n"
            "Upstream MIT license.\n",
        )
        self.commit()
        self.assert_clean()

    def test_fallback_license_scan_and_false_positive_exclusions(self):
        # First-party crate copies match Fuchsia root licenses or live in
        # explicit first-party crate dirs (even if root LICENSE-* drifts).
        root_mit = "MIT License Copyright 2026 The Fuchsia Authors\n"
        root_apache = "Apache License Version 2.0\n"
        self.write("LICENSE-MIT", root_mit)
        self.write("LICENSE-APACHE", root_apache)
        self.write("trusted/cargo-anneal/LICENSE-MIT", root_mit)
        self.write("trusted/cargo-anneal/LICENSE-APACHE",
                   root_apache + "extra\n")
        self.write("crates/first_party/LICENSE-MIT", root_mit)
        self.write("crates/first_party/LICENSE-APACHE", root_apache)
        # Source, config, docs, and site template files never trigger.
        self.write("trusted/cargo-anneal/src/license.rs",
                   HEADER_RS + "\npub fn ok() {}\n")
        self.write("theory/Anneal/Copying.lean", HEADER_LEAN + "\ndef x := 1\n")
        self.write("ci/notice_board.py", HEADER_PY + "\nX = 1\n")
        self.write("ci/license.json", "{}\n")
        self.write("docs/license.md", HEADER_MD + "\n# License\n")
        self.write("docs/NOTICE.md", HEADER_MD + "\n# Notice\n")
        self.write("site/templates/partials/license.html", "<p>License</p>\n")
        self.commit()
        self.assert_clean()

        # Genuine third-party license/notice variants—including dotted versioned
        # names, `OFL-1.1.txt`, and generic ASF Apache-2.0 files without a
        # Fuchsia license—are caught deterministically.
        for rel, body in (
            ("third_party/a/LICENCE", "Third-party license text\n"),
            ("third_party/b/COPYRIGHT", "Third-party license text\n"),
            ("third_party/c/UNLICENSE", "Third-party license text\n"),
            ("third_party/d/License.md", "Third-party license text\n"),
            ("third_party/e/LICENSE.APACHE", "Third-party license text\n"),
            ("third_party/f/copying.txt", "Third-party license text\n"),
            ("third_party/g/LICENSE-2.0", "Third-party license text\n"),
            ("third_party/h/LICENSE-APACHE-2.0", "Third-party license text\n"),
            ("third_party/i/LICENSE-MPL-2.0", "Third-party license text\n"),
            ("third_party/j/LICENSE-GPL-3.0", "Third-party license text\n"),
            ("third_party/k/LICENSE.BSD-3-Clause", "Third-party license text\n"),
            ("third_party/l/OFL-1.1.txt", "SIL OFL 1.1\n"),
            ("third_party/m/LICENSE-APACHE", root_apache),
        ):
            self.write(rel, body)
        self.commit()
        found = self.findings()
        for letter in "abcdefghijklm":
            root = f"third_party/{letter}/"
            self.assertTrue(
                any(f["check"] == "third-party-notices"
                    and f"`{root}`" in f["message"]
                    for f in found),
                f"expected finding for {root}: {found}",
            )


class AcknowledgmentsAdvisoryCases:
    """Advisory non-blocking `acknowledgments` checks."""

    def ack_warnings(self, report: dict[str, object]) -> list[dict]:
        return [w for w in report["warnings"] if w["check"] == "acknowledgments"]

    def test_structural_addition_warns_without_failing_and_emits_gha_warning(
        self,
    ):
        self.write("theory/Anneal/NewAlg.lean", HEADER_LEAN + "\ndef x := 1\n")
        self.commit()
        report = self.assert_clean()
        warns = self.ack_warnings(report)
        self.assertEqual(len(warns), 1, warns)
        self.assertIn("theory/Anneal/NewAlg.lean", warns[0]["message"])

        res = subprocess.run(
            [sys.executable, "-I", "-B", str(SCRIPT), "--repo",
             str(self.repo), "--base", "base"],
            capture_output=True, text=True, check=False,
            env={**ambient_env(), "GITHUB_ACTIONS": "true"},
        )
        self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
        self.assertIn("::warning title=Acknowledgments check::", res.stdout)

    def test_canaries_and_renames_do_not_warn(self):
        self.write("theory/Anneal/Existing.lean",
                   HEADER_LEAN + "\ndef x := 1\n")
        self.commit()
        git(self.repo, "branch", "-f", "base")
        git(self.repo, "mv", "theory/Anneal/Existing.lean",
            "theory/Anneal/Renamed.lean")
        self.write("theory/Anneal/FooCanaries.lean",
                   HEADER_LEAN + "\ndef c := 1\n")
        self.commit()
        report = self.assert_clean()
        self.assertEqual(self.ack_warnings(report), [])

    def test_net_new_external_urls_and_dedupe_against_removed_and_credited(
        self,
    ):
        self.write(
            "ACKNOWLEDGMENTS.md",
            HEADER_MD + "\n# Acknowledgments\n\n"
            "Already credited: https://github.com/example-org/credited-lib\n",
        )
        self.write(
            "docs/move_src.md",
            HEADER_MD + "\nRef https://arxiv.org/abs/2101.00001\n",
        )
        self.commit()
        git(self.repo, "branch", "-f", "base")

        # Moving an existing URL and re-citing an already-credited repo are
        # both silent.
        self.write("docs/move_src.md", HEADER_MD + "\nMoved.\n")
        self.write(
            "docs/move_dst.md",
            HEADER_MD + "\n"
            "Ref https://arxiv.org/abs/2101.00001\n"
            "Credited https://github.com/example-org/credited-lib.\n"
            "Allowlisted https://github.com/rust-lang/miri\n"
            "First-party https://github.com/google/zerocopy\n",
        )
        self.commit()
        report = self.assert_clean()
        self.assertEqual(self.ack_warnings(report), [])

        # A genuinely net-new external GitHub repo URL warns.
        self.write(
            "docs/new_ref.md",
            HEADER_MD + "\nSee https://github.com/external-org/new-tool\n",
        )
        self.commit()
        report = self.assert_clean()
        warns = self.ack_warnings(report)
        self.assertEqual(len(warns), 1, warns)
        self.assertIn("github.com/external-org/new-tool", warns[0]["message"])

        # Updating ACKNOWLEDGMENTS.md suppresses the advisory warning.
        self.write(
            "ACKNOWLEDGMENTS.md",
            HEADER_MD + "\n# Acknowledgments\n\n"
            "Already credited: https://github.com/example-org/credited-lib\n"
            "New: https://github.com/external-org/new-tool\n",
        )
        self.commit(GOOD_MESSAGE)
        report = self.assert_clean()
        self.assertEqual(self.ack_warnings(report), [])
