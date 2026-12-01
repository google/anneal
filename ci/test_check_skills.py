#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/check_skills.py` and PR hygiene skill/AGENTS rules."""

import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CI_DIR = Path(__file__).resolve().parent
REPO_ROOT = CI_DIR.parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import check_pr_hygiene  # noqa: E402
import check_skills  # noqa: E402


def _write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


def _make_minimal_repo(root: Path, *, require_vendor: bool = True) -> None:
    """Create a minimal valid standalone Anneal repository fixture."""
    crr = (
        f"{check_skills.CRR_BEGIN}\n"
        "- Follow the review rules.\n"
        f"{check_skills.CRR_END}\n"
    )
    _write(
        root / "AGENTS.md",
        "# Repository instructions\n\n"
        "## Required skills\n\nSee [skills](skills/README.md).\n\n"
        "## Code Review Rules\n\n"
        + crr,
    )
    _write(root / ".gemini" / "styleguide.md", "# Styleguide\n\n" + crr)
    _write(
        root / ".agents" / "skills.json",
        json.dumps(
            {
                "entries": [
                    {"path": "../skills"},
                    {"path": "../trusted/cargo-anneal/skills"},
                ]
            },
            indent=2,
        )
        + "\n",
    )
    _write(root / "skills" / "README.md", "# Skills\n")
    _write(
        root / "skills" / "alpha" / "SKILL.md",
        "---\n"
        "name: alpha\n"
        "description: >-\n"
        "  Validate https://github.com/google/anneal modules. Use when\n"
        "  testing alpha workflows. Don\u2019t use for unrelated tasks.\n"
        "---\n\n"
        "# Alpha\n\n"
        "See [ref A](references/a.md) and [ref B](references/b.md).\n",
    )
    _write(
        root / "skills" / "alpha" / "references" / "a.md",
        "# Ref A\n\nCross-link to [ref B](b.md).\n",
    )
    _write(
        root / "skills" / "alpha" / "references" / "b.md",
        "# Ref B\n\nCross-link to [ref A](a.md).\n",
    )
    _write(
        root / "trusted" / "cargo-anneal" / "skills" / "beta" / "SKILL.md",
        "---\n"
        "name: beta\n"
        "description: >-\n"
        "  Use when running beta checks. Not for alpha tasks.\n"
        "---\n\n"
        "# Beta\n",
    )
    if require_vendor:
        vend_text = (
            "---\n"
            "name: vendored-one\n"
            "description: Generic upstream guidance without clauses.\n"
            "---\n\n"
            "# Vendored\n"
        )
        vend_path = root / "skills" / "vendored-one" / "SKILL.md"
        _write(vend_path, vend_text)
        raw = vend_path.read_bytes()
        lock = {
            "schema": 1,
            "packages": {
                "vendored-one": {
                    "upstream_repo": "https://github.com/joshlf/skills",
                    "upstream_path": "vendored-one",
                    "upstream_commit": "a" * 40,
                    "omitted_upstream_paths": [],
                    "local_modifications": [],
                    "files": [
                        {
                            "path": "SKILL.md",
                            "mode": "100644",
                            "bytes": len(raw),
                            "sha256": hashlib.sha256(raw).hexdigest(),
                        }
                    ],
                }
            },
        }
        _write(
            root / "skills" / "vendor-lock.json",
            json.dumps(lock, indent=2) + "\n",
        )


def _fixture_layout(*, require_vendor: bool = True) -> check_skills.RepoLayout:
    return check_skills.RepoLayout(
        require_root_vendor_lock=require_vendor,
        repo_owned_root_skills=frozenset({"alpha"}),
    )


class TestCheckSkillsLiveRepo(unittest.TestCase):
    def test_live_repository_passes(self) -> None:
        check_skills.check_repository(REPO_ROOT)


class TestFrontmatterInvariants(unittest.TestCase):
    def test_valid_clauses_and_public_urls_pass(self) -> None:
        check_skills.validate_skill_frontmatter(
            "skills/demo/SKILL.md",
            "demo",
            {
                "name": "demo",
                "description": (
                    "Check https://github.com/google/zerocopy and "
                    "https://github.com/google/anneal. Use when auditing "
                    "crates. Don\u2019t use for unrelated prose."
                ),
            },
            is_vendored=False,
        )

    def test_missing_use_when_fails_non_vendored(self) -> None:
        with self.assertRaisesRegex(
            check_skills.SkillCheckError, "activation clause"
        ):
            check_skills.validate_skill_frontmatter(
                "skills/demo/SKILL.md",
                "demo",
                {
                    "name": "demo",
                    "description": "Audit crates. Not for unrelated tasks.",
                },
                is_vendored=False,
            )

    def test_missing_dont_use_fails_non_vendored(self) -> None:
        with self.assertRaisesRegex(
            check_skills.SkillCheckError, "exclusion clause"
        ):
            check_skills.validate_skill_frontmatter(
                "skills/demo/SKILL.md",
                "demo",
                {
                    "name": "demo",
                    "description": "Use when auditing crates.",
                },
                is_vendored=False,
            )

    def test_vendored_exempt_from_routing_clauses(self) -> None:
        check_skills.validate_skill_frontmatter(
            "skills/vend/SKILL.md",
            "vend",
            {"name": "vend", "description": "Generic upstream prose."},
            is_vendored=True,
        )

    def test_forbidden_provenance_key_rejected(self) -> None:
        with self.assertRaisesRegex(
            check_skills.SkillCheckError, "forbidden frontmatter"
        ):
            check_skills.validate_skill_frontmatter(
                "skills/demo/SKILL.md",
                "demo",
                {
                    "name": "demo",
                    "description": "Use when testing. Not for prod.",
                    "sha256": "0" * 64,
                },
                is_vendored=False,
            )

    def test_description_length_cap(self) -> None:
        long_desc = "Use when testing. Not for prod. " + ("x" * 1020)
        with self.assertRaisesRegex(
            check_skills.SkillCheckError, "exceeding limit of 1024"
        ):
            check_skills.validate_skill_frontmatter(
                "skills/demo/SKILL.md",
                "demo",
                {"name": "demo", "description": long_desc},
                is_vendored=False,
            )

    def test_desc_path_leak_regex_cases(self) -> None:
        bad_samples = [
            "Use when running ~/.local/bin/tool. Not for other tools.",
            "Use when $HOME/workspace is ready. Not for other tasks.",
            "Use when ${ANNEAL_DIR} is set. Not for other tasks.",
            "Use when reading /home/user/data. Not for other tasks.",
            "Use when reading /tmp/cache. Not for other tasks.",
            "Use when reading /var/tmp/work. Not for other tasks.",
            "Use when reading /etc/hosts. Not for other tasks.",
            "Use when editing .local/share/app. Not for other tasks.",
            "Use when running --VERBOSE mode. Not for other tasks.",
        ]
        for desc in bad_samples:
            with self.subTest(desc=desc):
                with self.assertRaisesRegex(
                    check_skills.SkillCheckError, "leaks host path"
                ):
                    check_skills.validate_skill_frontmatter(
                        "skills/demo/SKILL.md",
                        "demo",
                        {"name": "demo", "description": desc},
                        is_vendored=False,
                    )

        clean_desc = (
            "Use when verifying https://github.com/google/zerocopy or "
            "https://github.com/google/anneal modules. Not for unrelated docs."
        )
        check_skills.validate_skill_frontmatter(
            "skills/demo/SKILL.md",
            "demo",
            {"name": "demo", "description": clean_desc},
            is_vendored=False,
        )


class TestFixtureRepositoryInvariants(unittest.TestCase):
    def test_minimal_fixture_with_sibling_cross_links_passes(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_minimal_repo(root)
            check_skills.check_repository(root, _fixture_layout())

    def test_orphan_reference_file_fails_bfs_depth_one(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_minimal_repo(root)
            _write(
                root / "skills" / "alpha" / "references" / "orphan.md",
                "# Orphan\n",
            )
            with self.assertRaisesRegex(
                check_skills.SkillCheckError, "not directly linked"
            ):
                check_skills.check_repository(root, _fixture_layout())

    def test_hop_two_only_reference_fails_bfs_depth_one(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_minimal_repo(root)
            _write(
                root / "skills" / "alpha" / "references" / "deep.md",
                "# Deep\n",
            )
            _write(
                root / "skills" / "alpha" / "references" / "a.md",
                "# Ref A\n\nSee [deep](deep.md).\n",
            )
            with self.assertRaisesRegex(
                check_skills.SkillCheckError, "BFS hop-distance > 1"
            ):
                check_skills.check_repository(root, _fixture_layout())

    def test_repo_escape_in_skills_json_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_minimal_repo(root)
            _write(
                root / ".agents" / "skills.json",
                json.dumps(
                    {
                        "entries": [
                            {"path": "../skills"},
                            {"path": "../trusted/cargo-anneal/skills"},
                            {"path": "../../skills"},
                        ]
                    },
                    indent=2,
                )
                + "\n",
            )
            with self.assertRaisesRegex(
                check_skills.SkillCheckError, "escapes repository root"
            ):
                check_skills.check_repository(root, _fixture_layout())

    def test_vendor_lock_sha256_mismatch_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _make_minimal_repo(root)
            vend = root / "skills" / "vendored-one" / "SKILL.md"
            vend.write_text(vend.read_text(encoding="utf-8") + "\ntampered\n")
            with self.assertRaisesRegex(
                check_skills.SkillCheckError, "does not match locked"
            ):
                check_skills.check_repository(root, _fixture_layout())

    def test_agents_file_budget_and_crr_last_invariant(self) -> None:
        crr = f"{check_skills.CRR_BEGIN}\n- Rule.\n{check_skills.CRR_END}\n"
        # Trailing section after CRR_END fails on grandfathered AGENTS.md.
        bad_trailing = (
            "# Title\n\n## Code Review Rules\n\n"
            + crr
            + "\n## Required skills\n\nTruncated on host.\n"
        )
        with self.assertRaisesRegex(
            check_skills.SkillCheckError, "CRR-last structural invariant"
        ):
            check_skills.validate_agents_file_budget(
                "AGENTS.md", bad_trailing.encode("utf-8"), bad_trailing
            )

        # Non-grandfathered AGENTS.md over 24,000 B fails.
        oversized_sub = "# Sub\n\n" + ("a" * 24_050) + "\n"
        with self.assertRaisesRegex(
            check_skills.SkillCheckError, "exceeding per-file"
        ):
            check_skills.validate_agents_file_budget(
                "sub/AGENTS.md", oversized_sub.encode("utf-8"), oversized_sub
            )


class TestPrHygieneSkillRules(unittest.TestCase):
    def _init_git_repo(self, root: Path) -> check_pr_hygiene.Git:
        subprocess.run(
            ["git", "init", "-q", "-b", "main"], cwd=root, check=True
        )
        subprocess.run(
            ["git", "config", "user.name", "Test User"], cwd=root, check=True
        )
        subprocess.run(
            ["git", "config", "user.email", "test@google.com"],
            cwd=root,
            check=True,
        )
        return check_pr_hygiene.Git(root)

    def _commit(self, root: Path, message: str) -> str:
        subprocess.run(["git", "add", "-A"], cwd=root, check=True)
        subprocess.run(
            ["git", "commit", "-q", "-m", message], cwd=root, check=True
        )
        return subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=root, text=True
        ).strip()

    def test_skill_addition_audit_and_agents_file_budget(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            git = self._init_git_repo(root)
            crr = (
                f"{check_pr_hygiene.CRR_BEGIN}\n"
                "- Rule.\n"
                f"{check_pr_hygiene.CRR_END}\n"
            )
            _write(root / "AGENTS.md", "# Root\n\n## Code Review Rules\n\n" + crr)
            _write(root / ".gemini" / "styleguide.md", "# SG\n\n" + crr)
            base_sha = self._commit(root, "Initial commit\n\nSetup.\n")

            # Adding a new SKILL.md without Skill-audit trailer fails.
            _write(
                root / "skills" / "new-skill" / "SKILL.md",
                "---\nname: new-skill\ndescription: Use when testing. Not for prod.\n---\n\n# New\n",
            )
            head_no_trailer = self._commit(
                root,
                "Add new skill\n\n"
                "Adds a skill without an audit trailer.\n\n"
                "Agent-authored-by: AI agent acting on test's behalf\n",
            )
            rep, _ = check_pr_hygiene.check(git, base_sha, head_no_trailer)
            checks = {f.check for f in rep.findings}
            self.assertIn("skill-addition-audit", checks)

            # Adding Skill-audit: vendor-sync clears the finding.
            subprocess.run(
                [
                    "git",
                    "commit",
                    "--amend",
                    "-q",
                    "-m",
                    "Add new skill\n\n"
                    "Adds a vendored skill.\n\n"
                    "Skill-audit: vendor-sync\n"
                    "Agent-authored-by: AI agent acting on test's behalf\n",
                ],
                cwd=root,
                check=True,
            )
            head_with_trailer = subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=root, text=True
            ).strip()
            rep2, _ = check_pr_hygiene.check(git, base_sha, head_with_trailer)
            checks2 = {f.check for f in rep2.findings}
            self.assertNotIn("skill-addition-audit", checks2)

            # Trailing content after CRR_END fails non-waivable file check.
            _write(
                root / "AGENTS.md",
                "# Root\n\n## Code Review Rules\n\n"
                + crr
                + "\n## Trailing\n\nHidden.\n",
            )
            head_bad_agents = self._commit(
                root,
                "Append trailing section\n\n"
                "Appends a section after CRR.\n\n"
                "Skip-pr-hygiene: agents-file-budget -- cannot waive\n"
                "Agent-authored-by: AI agent acting on test's behalf\n",
            )
            rep3, _ = check_pr_hygiene.check(git, base_sha, head_bad_agents)
            checks3 = {f.check for f in rep3.findings}
            self.assertIn("agents-file-budget", checks3)


if __name__ == "__main__":
    unittest.main()
