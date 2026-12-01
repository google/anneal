# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for public agent-facing documentation sync, hygiene, and bundles."""

from __future__ import annotations

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

_CI_DIR = str(Path(__file__).resolve().parent)
if _CI_DIR not in sys.path:
    sys.path.insert(0, _CI_DIR)

import build_site_agent_bundle
import check_docs_hygiene
import check_pr_hygiene
import check_skills
import sync_public_docs

REPO_ROOT = Path(__file__).resolve().parent.parent


class SyncPublicDocsTests(unittest.TestCase):
    """Test strict Lean parsing, count-free JSON, and index link guards."""

    def test_strict_lean_parser_handles_nested_comments_and_fails_closed(self):
        good = (
            "inductive Demo where\n"
            "  /- outer /- nested -/ comment -/\n"
            "  | alpha (x : Nat) -- inline comment\n"
            "  /-- doc comment -/\n"
            "  | beta\n"
            "      (y : Bool)\n"
            "  deriving Repr\n"
        )
        self.assertEqual(
            sync_public_docs.extract_lean_inductive_ctors(good, "Demo"),
            ["alpha", "beta"],
        )

        unterminated = "inductive Demo where\n  /- oops\n  | alpha\n"
        with self.assertRaises(sync_public_docs.SyncError):
            sync_public_docs.extract_lean_inductive_ctors(unterminated, "Demo")

        unexpected = "inductive Demo where\n  | alpha\n  surprise_line\n"
        with self.assertRaises(sync_public_docs.SyncError):
            sync_public_docs.extract_lean_inductive_ctors(unexpected, "Demo")

    def test_live_capabilities_are_count_free_and_complete(self):
        caps = sync_public_docs.extract_capabilities(REPO_ROOT)
        rendered = sync_public_docs.render_capabilities_json(caps)
        parsed = json.loads(rendered)
        self.assertEqual(parsed["schema_version"], 1)
        self.assertEqual(parsed["repository"], "google/anneal")
        self.assertEqual(
            parsed["tcb_and_receipt"]["experimental_flag_rule"],
            "!candidate_features.is_empty()",
        )
        self.assertGreaterEqual(len(parsed["mir_surface"]["core_call_ops"]), 50)
        self.assertGreaterEqual(
            len(parsed["mir_surface"]["sysroot_num_kinds"]), 6
        )
        self.assertGreaterEqual(
            len(parsed["bundled_theory"]["bundled_modules"]), 50
        )

    def test_rejects_count_fields_and_protected_front_doors(self):
        with self.assertRaises(sync_public_docs.SyncError):
            sync_public_docs.render_capabilities_json({"module_count": 60})
        for protected in (
            "README.md",
            "docs/how-anneal-earns-trust.md",
            "skills/proof-scaling/SKILL.md",
        ):
            with self.assertRaises(sync_public_docs.SyncError):
                sync_public_docs.apply_managed_blocks(protected, "text", {})

    def test_missing_llms_txt_fails_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "site/templates").mkdir(parents=True)
            (root / "site/templates/index.html").write_text(
                '<link rel="alternate" type="text/plain" '
                'href="{{ get_url(path=\'llms.txt\') }}">\n',
                encoding="utf-8",
            )
            with self.assertRaises(sync_public_docs.SyncError):
                sync_public_docs.verify_index_alternate_link(root)


class CheckSkillsAndDocsHygieneTests(unittest.TestCase):
    """Test skill containment, spinout guards, privacy firewall, and lexicon."""

    def test_live_skills_and_docs_hygiene_pass(self):
        self.assertEqual(check_skills.check_skills(REPO_ROOT), [])
        self.assertEqual(check_docs_hygiene.scan_repo(REPO_ROOT), [])

    def test_context_aware_cd_anneal_and_share_path_allowlists(self):
        good_clone = (
            "git clone https://github.com/google/anneal\n"
            "cd anneal\n"
        )
        self.assertEqual(
            check_docs_hygiene.scan_text("docs/example.md", good_clone), []
        )
        good_gh = "gh repo clone google/anneal\ncd anneal\n"
        self.assertEqual(
            check_docs_hygiene.scan_text("docs/example.md", good_gh), []
        )
        bad_cd = "cd anneal\n"
        self.assertTrue(
            any(
                f.check == "stale-cd"
                for f in check_docs_hygiene.scan_text("docs/example.md", bad_cd)
            )
        )
        bad_subshell = "(cd anneal && python3 ci/test.py)\n"
        self.assertTrue(
            any(
                f.check == "stale-cd"
                for f in check_docs_hygiene.scan_text(
                    "docs/example.md", bad_subshell
                )
            )
        )

    def test_internal_leak_firewall_and_lexicon_scoping(self):
        leaks = [
            "see example.corp/foo",
            "read host.internal/bar",
            "path /home/alice/project",
            "shortlink " + "go" + "/internal-doc",
            "filed " + "b" + "/123456",
        ]
        for sample in leaks:
            with self.subTest(sample=sample):
                hits = check_docs_hygiene.scan_text("docs/x.md", sample)
                self.assertTrue(
                    any(f.check == "internal-leak" for f in hits), sample
                )

        # Public repository slugs remain permitted.
        self.assertEqual(
            check_docs_hygiene.scan_text(
                "docs/x.md", "uses google/anneal workflow"
            ),
            [],
        )

        # Backticked `DisclosedGap` allowed in technical trust/architecture docs
        # but blocked in plain prose or non-technical guides.
        self.assertEqual(
            check_docs_hygiene.scan_text(
                "docs/trust-model.md", "The Lean type `DisclosedGap` records it."
            ),
            [],
        )
        self.assertTrue(
            any(
                f.check == "lexicon"
                for f in check_docs_hygiene.scan_text(
                    "docs/guide/faq.md", "The Lean type `DisclosedGap`."
                )
            )
        )
        self.assertTrue(
            any(
                f.check == "lexicon"
                for f in check_docs_hygiene.scan_text(
                    "docs/trust-model.md", "A DisclosedGap appears here."
                )
            )
        )


class SiteAgentBundleTests(unittest.TestCase):
    """Test offline static bundle budgets and Pages output assembly."""

    def test_static_bundle_is_deterministic_and_within_budget(self):
        manifest = build_site_agent_bundle.load_manifest(REPO_ROOT)
        self.assertEqual(
            build_site_agent_bundle.check_guide_caps(REPO_ROOT, manifest), []
        )
        first = build_site_agent_bundle.assemble_static_bundle(
            REPO_ROOT, manifest
        )
        second = build_site_agent_bundle.assemble_static_bundle(
            REPO_ROOT, manifest
        )
        self.assertEqual(first, second)
        self.assertLessEqual(
            len(first.encode("utf-8")),
            manifest["budgets"]["llms_full_static_max_bytes"],
        )

    def test_pages_outputs_sanitize_untrusted_commits_and_enforce_total_cap(self):
        self.assertEqual(
            build_site_agent_bundle.sanitize_public_text(
                "Fix parser (see example.corp/secret)"
            ),
            "[redacted commit metadata]",
        )
        with tempfile.TemporaryDirectory() as tmp:
            out_dir = Path(tmp) / "pages"
            recent_md = Path(tmp) / "recent.md"
            recent_md.write_text(
                "# Anneal Recent Changes\n\n"
                + build_site_agent_bundle.UNTRUSTED_DATA_BANNER
                + "\n\n## Other\n\n- `2026-12-01` (`deadbeef0000`): Test\n",
                encoding="utf-8",
            )
            sizes = build_site_agent_bundle.build_pages_outputs(
                REPO_ROOT,
                out_dir,
                "https://anneal.rs",
                commit_sha="0123456789abcdef0123456789abcdef01234567",
                latest_release="anneal-v0.2.0-alpha.1",
                recent_changes_md_path=recent_md,
            )
            self.assertIn("llms.txt", sizes)
            self.assertIn("llms-full.txt", sizes)
            self.assertIn("capabilities.json", sizes)
            self.assertIn("cli-schema.json", sizes)
            self.assertLessEqual(sizes["llms-full.txt"], 204800)
            llms = (out_dir / "llms.txt").read_text(encoding="utf-8")
            self.assertIn("https://anneal.rs/capabilities.json", llms)
            self.assertIn("https://anneal.rs/llms-full.txt", llms)


class DocImpactTripwireTests(unittest.TestCase):
    """Test content-aware Doc-impact check in check_pr_hygiene.py."""

    def _init_repo(self, root: Path) -> check_pr_hygiene.Git:
        subprocess.run(["git", "init", "-q", "-b", "main"], cwd=root, check=True)
        subprocess.run(
            ["git", "config", "user.name", "Test User"], cwd=root, check=True
        )
        subprocess.run(
            ["git", "config", "user.email", "test@example.com"],
            cwd=root,
            check=True,
        )
        (root / "theory").mkdir()
        (root / "docs").mkdir()
        (root / "theory/bundle-manifest.json").write_text(
            '{\n  "modules": [\n'
            '    {"path": "theory/Anneal/A.lean", "sha256": "aaa"}\n'
            '  ]\n}\n',
            encoding="utf-8",
        )
        (root / "docs/alpha.md").write_text("# Alpha\n", encoding="utf-8")
        subprocess.run(["git", "add", "."], cwd=root, check=True)
        subprocess.run(
            ["git", "commit", "-q", "-m", "Initial commit"],
            cwd=root,
            check=True,
        )
        return check_pr_hygiene.Git(root)

    def test_sha256_only_rehash_does_not_fire_but_membership_change_does(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            git = self._init_repo(root)
            base = git.commit("HEAD")

            # 1. sha256-only rehash must NOT fire.
            (root / "theory/bundle-manifest.json").write_text(
                '{\n  "modules": [\n'
                '    {"path": "theory/Anneal/A.lean", "sha256": "bbb"}\n'
                '  ]\n}\n',
                encoding="utf-8",
            )
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            subprocess.run(
                ["git", "commit", "-q", "-m", "Rehash manifest"],
                cwd=root,
                check=True,
            )
            head = git.commit("HEAD")
            commits = check_pr_hygiene.load_commits(git, base, head)
            self.assertEqual(
                check_pr_hygiene.doc_impact_findings(
                    git, base, head, commits, {"theory/bundle-manifest.json"}
                ),
                [],
            )

            # 2. Adding a module path without doc update MUST fire.
            (root / "theory/bundle-manifest.json").write_text(
                '{\n  "modules": [\n'
                '    {"path": "theory/Anneal/A.lean", "sha256": "bbb"},\n'
                '    {"path": "theory/Anneal/B.lean", "sha256": "ccc"}\n'
                '  ]\n}\n',
                encoding="utf-8",
            )
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            subprocess.run(
                ["git", "commit", "-q", "-m", "Add module B"],
                cwd=root,
                check=True,
            )
            head = git.commit("HEAD")
            commits = check_pr_hygiene.load_commits(git, base, head)
            findings = check_pr_hygiene.doc_impact_findings(
                git, base, head, commits, {"theory/bundle-manifest.json"}
            )
            self.assertEqual(len(findings), 1)
            self.assertEqual(findings[0].check, "doc-impact")

            # 3. Adding `Doc-impact: none -- <reason>` satisfies the check.
            subprocess.run(
                [
                    "git",
                    "commit",
                    "--amend",
                    "-q",
                    "-m",
                    "Add module B\n\nDoc-impact: none -- internal helper only",
                ],
                cwd=root,
                check=True,
            )
            head = git.commit("HEAD")
            commits = check_pr_hygiene.load_commits(git, base, head)
            self.assertEqual(
                check_pr_hygiene.doc_impact_findings(
                    git, base, head, commits, {"theory/bundle-manifest.json"}
                ),
                [],
            )


if __name__ == "__main__":
    unittest.main()
