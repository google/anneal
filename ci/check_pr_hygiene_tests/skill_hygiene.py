# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""`skill-hygiene` unit and tree tests for `check_pr_hygiene`."""

from __future__ import annotations

from pathlib import Path
import re

from check_pr_hygiene_tests.support import GOOD_MESSAGE, cph

REPO_ROOT = Path(__file__).resolve().parents[2]


class SkillHygieneCases:
    def test_scope1_and_scope2_line_matcher(self):
        # Synthetic tokens assembled via concatenation so this test file itself
        # carries no literal internal shortlink patterns.
        cases = [
            ("Run the audit after verification succeeds.", True, []),
            ("The UnitTheorem banner names the claim.", True, []),
            ("Use cargo/go/bin paths when needed.", True, []),
            ("See " + "go/" + "main.go and " + "go/" + "lib.rs for examples.", True, []),
            (
                "Read `<toolchain_prefix>/share/anneal/trusted/lean/Trusted/M.lean`.",
                True,
                [],
            ),
            (
                "Sources live in `$XDG_CACHE_HOME/anneal/toolchain/<slug>/share/anneal/trusted/lean/`.",
                True,
                [],
            ),
            (
                "See https://github.com/google/anneal/blob/anneal-v<version>/docs/alpha.md",
                True,
                [],
            ),
            (
                "See https://github.com/google/anneal/blob/anneal-v<version>/theory/bundle-manifest.json",
                True,
                [],
            ),
            (
                "See https://github.com/google/anneal/blob/anneal-v<version>/theory/Anneal/PureLift.lean",
                True,
                [],
            ),
            (
                "|https://github.com/google/anneal/blob/anneal-v0.2.0/docs/alpha.md|",
                True,
                [],
            ),
            (
                "<https://github.com/google/anneal/tree/anneal-v0.2.0>",
                True,
                [],
            ),
            (
                "See https://github.com/google/anneal/blob/anneal-v0.2.0-alpha.15/THREAT_MODEL.md",
                True,
                [],
            ),
            (
                "See <https://github.com/google/anneal/blob/anneal-v<version>/docs/alpha.md>",
                True,
                [],
            ),
            (
                "See https://github.com/google/anneal/blob/anneal-v\u2014abcd/docs/alpha.md",
                True,
                [],
            ),
            (
                "Fall back to https://github.com/google/anneal/tree/anneal-v<version>/trusted/lean/",
                True,
                [],
            ),
            (
                "See https://github.com/google/zerocopy/blob/anneal-v0.2.0-alpha.14/anneal/docs/alpha.md",
                True,
                [],
            ),
            (
                "See https://github.com/google/zerocopy/blob/anneal-v<version>/anneal/theory/bundle-manifest.json",
                True,
                [],
            ),
            (
                "See https://github.com/google/zerocopy/blob/anneal-v<version>/anneal/THREAT_MODEL.md",
                True,
                [],
            ),
            (
                "Fall back to https://github.com/google/zerocopy/tree/anneal-v<version>/anneal/trusted/lean/",
                True,
                [],
            ),
            (
                "The installed `<toolchain_prefix>/share/anneal/theory/bundle-manifest.json` pins it.",
                True,
                [],
            ),
            ("Check each DisclosedGap before shipping.", True, ["s1:lexicon:DisclosedGap"]),
            ("\u00e9DisclosedGap", True, ["s1:lexicon:DisclosedGap"]),
            ("The Ring-0 checker is trusted.", True, ["s1:lexicon:Ring-N"]),
            ("The Ring 0 core is trusted.", True, ["s1:lexicon:Ring-N"]),
            ("The Ring 1 shell is untrusted.", True, ["s1:lexicon:Ring-N"]),
            ("File bugs at " + "go/" + "example-bug.", True, ["s1:leak:go"]),
            ("File bugs at " + "b/" + "123456.", True, ["s1:leak:shortlink"]),
            ("See " + "cl/" + "123456 for the fix.", True, ["s1:leak:shortlink"]),
            ("See https://" + "b/" + "123456.", True, ["s1:leak:shortlink"]),
            ("See " + "b/" + "\u0661\u0662\u0663\u0664.", True, []),
            ("Link " + "conversation" + "://abc-123", True, ["s1:leak:conversation_uri"]),
            ("Pass 1 containment applies.", True, ["s2:lexicon:bare-Pass-N"]),
            ("Pass 2 audit runs.", True, ["s2:lexicon:bare-Pass-N"]),
            ("Pass 1 containment applies.", False, []),
            (
                "Read anneal/docs/alpha.md on local disk.",
                True,
                ["s2:path:anneal/{docs,trusted,ci,theory}", "s2:path:unpinned-local-doc"],
            ),
            ("Run anneal/ci/anneal-lean-run first.", True, ["s2:path:anneal/{docs,trusted,ci,theory}"]),
            ("Check anneal/theory/ checkout.", True, ["s2:path:anneal/{docs,trusted,ci,theory}"]),
            ("\u2014 see docs/alpha.md", True, ["s2:path:unpinned-local-doc"]),
            (
                "\u2014 see anneal/docs/alpha.md",
                True,
                ["s2:path:anneal/{docs,trusted,ci,theory}", "s2:path:unpinned-local-doc"],
            ),
            ("\u2014 read local theory/Anneal.lean", True, ["s2:path:theory/"]),
            (
                "Check theory/bundle-manifest.json for the pin.",
                True,
                ["s2:path:theory/bundle-manifest", "s2:path:theory/"],
            ),
            ("See theory/Anneal/BitVec.lean.", True, ["s2:path:theory/"]),
            ("And PureLift in theory/.", True, ["s2:path:theory/"]),
            ("See [the threat model](../../THREAT_MODEL.md).", True, ["s2:path:../../THREAT_MODEL.md"]),
            ("See ../../docs/alpha.md.", True, ["s2:path:unpinned-local-doc"]),
            ("Load ../../skills/proof-scaling/SKILL.md next.", True, ["s2:path:../../skills"]),
            ("Limits are listed in docs/alpha.md.", True, ["s2:path:unpinned-local-doc"]),
            (
                "See https://github.com/google/anneal/blob/main/trusted/lean/",
                True,
                ["s2:path:unpinned-repo-url"],
            ),
            (
                "See https://github.com/google/anneal/tree/main",
                True,
                ["s2:path:unpinned-repo-url"],
            ),
            (
                "<https://github.com/google/anneal/tree/main>",
                True,
                ["s2:path:unpinned-repo-url"],
            ),
            (
                "<https://github.com/google/anneal/tree/anneal-v>",
                True,
                ["s2:path:unpinned-repo-url"],
            ),
            (
                "|https://github.com/google/anneal/tree/anneal-v0.2.0|https://github.com/google/anneal/blob/main/trusted/lean/|",
                True,
                ["s2:path:unpinned-repo-url"],
            ),
            (
                "See https://github.com/google/anneal/blob/main/docs/alpha.md for limits.",
                True,
                ["s2:path:unpinned-repo-url", "s2:path:unpinned-local-doc"],
            ),
            (
                "See https://github.com/google/anneal/blob/v0.1.0/docs/alpha.md for limits.",
                True,
                ["s2:path:unpinned-repo-url", "s2:path:unpinned-local-doc"],
            ),
            (
                "See https://github.com/google/zerocopy/blob/main/anneal/docs/alpha.md",
                True,
                ["s2:path:anneal/{docs,trusted,ci,theory}", "s2:path:unpinned-local-doc"],
            ),
            (
                "Copy <toolchain>/share/anneal/trusted/lean/ not anneal/trusted/lean/.",
                True,
                ["s2:path:anneal/{docs,trusted,ci,theory}"],
            ),
            ("See [the threat model](../../THREAT_MODEL.md).", False, []),
        ]
        for line, scope2, expected in cases:
            with self.subTest(line=line, scope2=scope2):
                self.assertEqual(
                    cph.skill_hygiene_line_findings(line, scope2),
                    expected,
                )

    def test_tree_check_enforces_scope1_subfiles_and_auto_derives_scope2(
        self,
    ):
        self.write(
            "skills/change-review/SKILL.md",
            "---\nname: change-review\n---\n\nSee ../../THREAT_MODEL.md and Pass 1.\n",
        )
        self.write(
            "skills/trust-review/references/ci-core.md",
            "# CI core\n\nAll clean.\n",
        )
        self.write(
            "skills/boundary-audit/SKILL.md",
            "---\nname: boundary-audit\n---\n\n"
            "Read `<toolchain_prefix>/share/anneal/trusted/lean/Trusted/M.lean`.\n",
        )
        self.commit(GOOD_MESSAGE)
        report, _ = cph.check(cph.Git(self.repo), None, "HEAD")
        self.assertEqual(
            [f for f in report.findings if f.check.startswith("skill-hygiene:")],
            [],
        )

        # Scope 1 catches subfiles under skills/<name>/; Scope 2 auto-applies
        # to any newly bundled skill under trusted/cargo-anneal/ even if not in
        # the static allowlist.
        self.write(
            "skills/trust-review/references/ci-core.md",
            "# CI core\n\nCheck DisclosedGap.\n",
        )
        self.write(
            "trusted/cargo-anneal/assets/skills/future-skill/SKILL.md",
            "---\nname: future-skill\n---\n\nRead docs/alpha.md locally.\n",
        )
        self.write(
            "skills/future-skill/SKILL.md",
            "---\nname: future-skill\n---\n\nRead ../../docs/alpha.md locally.\n",
        )
        self.commit(GOOD_MESSAGE)
        report, _ = cph.check(cph.Git(self.repo), None, "HEAD")
        sh_checks = sorted(
            (f.path, f.check)
            for f in report.findings
            if f.check.startswith("skill-hygiene:")
        )
        self.assertEqual(
            sh_checks,
            [
                (
                    "skills/future-skill/SKILL.md",
                    "skill-hygiene:s2:path:unpinned-local-doc",
                ),
                (
                    "skills/trust-review/references/ci-core.md",
                    "skill-hygiene:s1:lexicon:DisclosedGap",
                ),
                (
                    "trusted/cargo-anneal/assets/skills/future-skill/SKILL.md",
                    "skill-hygiene:s2:path:unpinned-local-doc",
                ),
            ],
        )

    def test_scope2_allowlist_covers_cli_bundled_skills(self):
        cli_src = (REPO_ROOT / "trusted/cargo-anneal/src/cli.rs").read_text(
            encoding="utf-8"
        )
        block = re.search(
            r"const SKILLS: &\[\(SkillTopic, &str, &str\)\] = &\[(.*?)\];",
            cli_src,
            re.DOTALL,
        )
        self.assertIsNotNone(block)
        names = set(re.findall(r'\(\s*SkillTopic::\w+,\s*"([^"]+)"', block.group(1)))
        self.assertGreaterEqual(len(names), 3)
        self.assertTrue(
            names.issubset(cph.SKILL_HYGIENE_SCOPE2_SKILLS),
            f"cli.rs SKILLS {sorted(names)} missing from SKILL_HYGIENE_SCOPE2_SKILLS",
        )

    def test_tree_check_rejects_symlink_entries_and_uppercase_md_and_redacts_leaks(self):
        file_sym = self.repo / "skills" / "symlink-skill" / "SKILL.md"
        file_sym.parent.mkdir(parents=True, exist_ok=True)
        file_sym.symlink_to("../../README.md")
        dir_sym = self.repo / "skills" / "symlink-dir"
        dir_sym.symlink_to("../docs")
        upper_md = self.repo / "skills" / "upper-skill" / "SKILL.MD"
        upper_md.parent.mkdir(parents=True, exist_ok=True)
        secret_tok = "b/" + "987654"
        upper_md.write_text(
            f"---\nname: upper-skill\n---\n\nCheck DisclosedGap and {secret_tok}.\n",
            encoding="utf-8",
        )
        self.commit(GOOD_MESSAGE)
        report, _ = cph.check(cph.Git(self.repo), None, "HEAD")
        pairs = [(f.path, f.check) for f in report.findings]
        self.assertIn(("skills/symlink-skill/SKILL.md", "skill-hygiene:non-regular-entry"), pairs)
        self.assertIn(("skills/symlink-dir", "skill-hygiene:non-regular-entry"), pairs)
        self.assertIn(("skills/upper-skill/SKILL.MD", "skill-hygiene:s1:leak:shortlink"), pairs)
        self.assertIn(("skills/upper-skill/SKILL.MD", "skill-hygiene:s1:lexicon:DisclosedGap"), pairs)
        upper_msgs = [
            f.message for f in report.findings if f.path == "skills/upper-skill/SKILL.MD"
        ]
        self.assertEqual(len(upper_msgs), 2)
        for msg in upper_msgs:
            self.assertNotIn(secret_tok, msg)
