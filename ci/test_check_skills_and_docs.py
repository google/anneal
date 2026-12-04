# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Hermetic unit tests for `ci/check_skills_and_docs.py`."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CI_DIR = Path(__file__).resolve().parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import check_skills_and_docs as chk  # noqa: E402


def _make_clean_repo(root: Path) -> None:
    """Populate a minimal standalone `google/anneal`-shaped repo."""
    (root / ".agents").mkdir(parents=True)
    (root / ".agents" / "skills.json").write_text(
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
        encoding="utf-8",
    )
    (root / "AGENTS.md").write_text("# Agents\n", encoding="utf-8")
    (root / "Cargo.toml").write_text("[workspace]\n", encoding="utf-8")
    (root / "ci").mkdir()
    (root / "docs").mkdir()
    (root / "docs" / "guide.md").write_text(
        "# Guide\n\nSee [`AGENTS.md`](../AGENTS.md).\n",
        encoding="utf-8",
    )

    spec_skill = (
        "---\n"
        "name: spec-authoring\n"
        "description: >-\n"
        "  Author formal specifications for Anneal.\n"
        "---\n\n"
        "# Spec authoring\n\n"
        "Author `Spec.lean` before `Proof.lean`.\n"
    )
    (root / "skills" / "spec-authoring").mkdir(parents=True)
    (root / "skills" / "spec-authoring" / "SKILL.md").write_text(
        spec_skill, encoding="utf-8"
    )

    review_skill = (
        "---\n"
        "name: change-review\n"
        "description: Review Anneal changes.\n"
        "---\n\n"
        "# Change review\n\n"
        "See [`guide`](../../docs/guide.md).\n"
    )
    (root / "skills" / "change-review").mkdir(parents=True)
    (root / "skills" / "change-review" / "SKILL.md").write_text(
        review_skill, encoding="utf-8"
    )

    cli_skill = (
        "---\n"
        "name: cargo-anneal\n"
        "description: Run cargo anneal verify.\n"
        "---\n\n"
        "# Cargo anneal\n"
    )
    (root / "trusted" / "cargo-anneal" / "skills" / "cargo-anneal").mkdir(
        parents=True
    )
    (
        root / "trusted" / "cargo-anneal" / "skills" / "cargo-anneal" / "SKILL.md"
    ).write_text(cli_skill, encoding="utf-8")

    (
        root / "trusted" / "cargo-anneal" / "assets" / "skills" / "spec-authoring"
    ).mkdir(parents=True)
    (
        root
        / "trusted"
        / "cargo-anneal"
        / "assets"
        / "skills"
        / "spec-authoring"
        / "SKILL.md"
    ).write_text(spec_skill, encoding="utf-8")

    (root / "skills" / "README.md").write_text(
        "# Skills\n\n"
        "- [change-review](change-review/SKILL.md)\n"
        "- [spec-authoring](spec-authoring/SKILL.md)\n"
        "- [cargo-anneal](../trusted/cargo-anneal/skills/cargo-anneal/SKILL.md)\n",
        encoding="utf-8",
    )


class TestCheckSkillsAndDocs(unittest.TestCase):
    def test_clean_repo_passes_strict(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)
            self.assertEqual(chk.check_repo(root, strict_docs=True), [])

    def test_frontmatter_accepts_nested_yaml_maps_lists_and_indented_dashes(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)
            skill = (
                "---\n"
                "name: change-review\n"
                "description: |\n"
                "  First line.\n"
                "  ---\n"
                "  Second line.\n"
                "metadata:\n"
                "  owner: anneal\n"
                "  tier: 1\n"
                "allowed-tools:\n"
                "  - read_file\n"
                "---\n\n"
                "# Change review\n"
            )
            fields, err = chk._parse_frontmatter(skill)
            self.assertIsNone(err)
            assert fields is not None
            self.assertIn("Second line.", fields["description"])
            (root / "skills" / "change-review" / "SKILL.md").write_text(
                skill, encoding="utf-8"
            )
            self.assertEqual(chk.check_repo(root, strict_docs=True), [])

            # Indented opening delimiter must be rejected.
            bad_open = " ---\nname: change-review\ndescription: ok\n---\n"
            _, err_open = chk._parse_frontmatter(bad_open)
            self.assertIsNotNone(err_open)

    def test_manifest_failures_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)
            manifest = root / ".agents" / "skills.json"

            # Duplicate JSON key
            manifest.write_text(
                '{"entries": [{"path": "../skills"}], "entries": []}\n',
                encoding="utf-8",
            )
            errs = chk.check_repo(root, strict_docs=True)
            self.assertTrue(any("duplicate JSON key" in e for e in errs), errs)

            # Repo-escaping path
            manifest.write_text(
                json.dumps({"entries": [{"path": "../../outside"}]}),
                encoding="utf-8",
            )
            errs_esc = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("escapes repo root" in e for e in errs_esc), errs_esc
            )

            # Duplicate resolved root
            manifest.write_text(
                json.dumps(
                    {"entries": [{"path": "../skills"}, {"path": ".././skills"}]}
                ),
                encoding="utf-8",
            )
            errs_dup = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("duplicate skill root" in e for e in errs_dup), errs_dup
            )

            # Empty skill root
            (root / "empty_skills").mkdir()
            manifest.write_text(
                json.dumps({"entries": [{"path": "../empty_skills"}]}),
                encoding="utf-8",
            )
            errs_empty = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("contains no `<skill>/SKILL.md`" in e for e in errs_empty),
                errs_empty,
            )

            # Symlink-before-`..`, nonexistent-before-`..`, and file-before-`..`
            # must all fail closed rather than collapsing via normpath.
            (root / "sym_dir").symlink_to(root / "ci")
            for bad_path, needle in (
                ("../sym_dir/../skills", "resolves through a symlink"),
                ("../nonexistent/../skills", "does not exist or is not a directory"),
                ("../AGENTS.md/../skills", "does not exist or is not a directory"),
            ):
                manifest.write_text(
                    json.dumps({"entries": [{"path": bad_path}]}),
                    encoding="utf-8",
                )
                errs_walk = chk.check_repo(root, strict_docs=True)
                self.assertTrue(
                    any(needle in e for e in errs_walk),
                    (bad_path, errs_walk),
                )

    def test_frontmatter_and_duplicate_skill_name_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)

            # Mismatched frontmatter name
            skill_p = root / "skills" / "spec-authoring" / "SKILL.md"
            bad = "---\nname: wrong-name\ndescription: ok\n---\n# Hi\n"
            skill_p.write_text(bad, encoding="utf-8")
            (
                root
                / "trusted"
                / "cargo-anneal"
                / "assets"
                / "skills"
                / "spec-authoring"
                / "SKILL.md"
            ).write_text(bad, encoding="utf-8")
            errs = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("does not match directory" in e for e in errs), errs
            )

            # Missing description
            no_desc = "---\nname: spec-authoring\n---\n# Hi\n"
            skill_p.write_text(no_desc, encoding="utf-8")
            (
                root
                / "trusted"
                / "cargo-anneal"
                / "assets"
                / "skills"
                / "spec-authoring"
                / "SKILL.md"
            ).write_text(no_desc, encoding="utf-8")
            errs_nd = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("missing frontmatter `description`" in e for e in errs_nd),
                errs_nd,
            )

            # Duplicate skill name across two manifest roots must be rejected.
            dup_dir = (
                root / "trusted" / "cargo-anneal" / "skills" / "spec-authoring"
            )
            dup_dir.mkdir(parents=True)
            good = "---\nname: spec-authoring\ndescription: ok\n---\n# Hi\n"
            skill_p.write_text(good, encoding="utf-8")
            (
                root
                / "trusted"
                / "cargo-anneal"
                / "assets"
                / "skills"
                / "spec-authoring"
                / "SKILL.md"
            ).write_text(good, encoding="utf-8")
            (dup_dir / "SKILL.md").write_text(good, encoding="utf-8")
            errs_dup_name = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("duplicate skill name `spec-authoring`" in e for e in errs_dup_name),
                errs_dup_name,
            )

    def test_bundled_mirror_drift_and_orphan_caught(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)
            mirror = (
                root
                / "trusted"
                / "cargo-anneal"
                / "assets"
                / "skills"
                / "spec-authoring"
                / "SKILL.md"
            )
            mirror.write_text(
                mirror.read_text(encoding="utf-8") + "\nExtra line.\n",
                encoding="utf-8",
            )
            errs = chk.check_repo(root, strict_docs=True)
            self.assertTrue(any("drifted from" in e for e in errs), errs)

            # Orphan bundled skill without canonical `skills/<name>/SKILL.md`
            orphan_dir = (
                root / "trusted" / "cargo-anneal" / "assets" / "skills" / "ghost"
            )
            orphan_dir.mkdir(parents=True)
            (orphan_dir / "SKILL.md").write_text(
                "---\nname: ghost\ndescription: orphan\n---\n# Ghost\n",
                encoding="utf-8",
            )
            errs_orph = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("no canonical `skills/ghost/SKILL.md`" in e for e in errs_orph),
                errs_orph,
            )

    def test_skills_readme_catalog_completeness_and_broken_links(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)
            (root / "skills" / "README.md").write_text(
                "# Skills\n\n- [spec-authoring](spec-authoring/SKILL.md)\n",
                encoding="utf-8",
            )
            errs = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("missing catalog link" in e and "cargo-anneal" in e for e in errs),
                errs,
            )

            # Broken relative link in docs/
            (root / "docs" / "guide.md").write_text(
                "# Guide\n\nSee [missing](../NO_SUCH_FILE.md).\n",
                encoding="utf-8",
            )
            errs_link = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("broken relative link" in e for e in errs_link), errs_link
            )

    def test_stale_anneal_prefix_precision_and_piggyback_evasion(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)

            # Benign paths must produce zero false positives.
            (root / "docs" / "guide.md").write_text(
                "# Guide\n\n"
                "- Installed: `share/anneal/theory/Anneal.lean`\n"
                "- Crate: `cargo-anneal/skills/cargo-anneal/SKILL.md`\n"
                "- Standalone URL: `https://github.com/google/anneal/blob/main/Cargo.toml`\n"
                "- Benchmark record: `anneal/records.jsonl`\n"
                "- Cache suffix: `anneal/toolchain/bin`\n"
                "- Pinned legacy URL: "
                "`https://github.com/google/zerocopy/blob/anneal-v0.2.0-alpha.14/anneal/docs/alpha.md`\n"
                "- Non-top-level ext: `AGENTS.mdx`\n",
                encoding="utf-8",
            )
            self.assertEqual(chk.check_repo(root, strict_docs=True), [])

            # Stale prefixes, bare dir, `zerocopy/anneal/`, planned path, and
            # piggyback on the same line as a pinned legacy URL must all fail.
            (root / "docs" / "guide.md").write_text(
                "# Guide\n\n"
                "Run from `anneal/` using `anneal/Cargo.toml.` and `anneal/ci/x.py`.\n"
                "Monorepo: `zerocopy/anneal/ci/x.py` and `google/zerocopy/anneal/docs/a.md`.\n"
                "Planned: `anneal/interop/bridge/`.\n"
                "Piggyback: https://github.com/google/zerocopy/tree/anneal-v0.2.0-alpha.14/anneal/trusted/ "
                "and `anneal/docs/guide.md`.\n",
                encoding="utf-8",
            )
            errs = chk.check_repo(root, strict_docs=True)
            self.assertTrue(any("stale-bare-dir" in e for e in errs), errs)
            self.assertTrue(
                any("stale-zerocopy-anneal-prefix `zerocopy/anneal/`" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any(
                    "stale-zerocopy-anneal-prefix `google/zerocopy/anneal/`" in e
                    for e in errs
                ),
                errs,
            )
            self.assertEqual(
                sum("stale-path-prefix" in e for e in errs), 4, errs
            )

            # Skill files have zero legacy exemptions for stale `anneal/` or
            # unallowlisted `google/zerocopy` references.
            (root / "docs" / "guide.md").write_text("# Guide\n", encoding="utf-8")
            (root / "skills" / "change-review" / "SKILL.md").write_text(
                "---\n"
                "name: change-review\n"
                "description: Review Anneal changes.\n"
                "---\n\n"
                "Run `anneal/ci/x.py` against `--repo google/zerocopy`.\n",
                encoding="utf-8",
            )
            errs_skill = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any(
                    "skills/change-review/SKILL.md" in e and "stale-path-prefix" in e
                    for e in errs_skill
                ),
                errs_skill,
            )
            self.assertTrue(
                any(
                    "skills/change-review/SKILL.md" in e
                    and "unallowlisted `google/zerocopy` reference" in e
                    for e in errs_skill
                ),
                errs_skill,
            )

    def test_zerocopy_url_rules_traversal_local_redirect_and_piggyback(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)

            # Allowed cross-repo references pass.
            (root / "docs" / "guide.md").write_text(
                "# Guide\n\n"
                "- [robust-code](https://github.com/google/zerocopy/blob/main/skills/robust-code/SKILL.md)\n"
                "- [issue](https://github.com/google/zerocopy/issues/1234)\n"
                "- [pinned](https://github.com/google/zerocopy/tree/ec75fb464cda7b18581faa83a6a82d0dfdf422d9/anneal/v1)\n"
                "- [proofs](https://github.com/google/zerocopy/blob/main/zerocopy/proofs/foo.lean)\n"
                "- Baseline `google/zerocopy@74d509c852`\n"
                "- `gh skill install google/zerocopy skills/unsafe-rust/SKILL.md`\n",
                encoding="utf-8",
            )
            self.assertEqual(chk.check_repo(root, strict_docs=True), [])

            # Traversal, local-skill redirect (main and pinned SHA), mixed-case
            # URL/ref, inline and wrapped possessive, and same-line piggyback
            # all fail.
            (root / "docs" / "guide.md").write_text(
                "# Guide\n\n"
                "Traversal: https://github.com/google/zerocopy/blob/main/skills/../README.md\n"
                "Trailing dotdot: https://github.com/google/zerocopy/blob/main/zerocopy/proofs/..\n"
                "Encoded: https://github.com/google/zerocopy/blob/main/skills/%2e%2e/README.md\n"
                "Local redirect: https://github.com/google/zerocopy/blob/main/skills/spec-authoring/SKILL.md\n"
                "Pinned local: https://github.com/google/zerocopy/blob/0123abc/skills/spec-authoring/SKILL.md\n"
                "Pinned dir: https://github.com/google/zerocopy/tree/0123abc/skills/spec-authoring\n"
                "Pinned dot: https://github.com/google/zerocopy/blob/0123abc/skills/./spec-authoring/SKILL.md\n"
                "Pinned pct: https://github.com/google/zerocopy/blob/0123abc/%73kills/spec-authoring/SKILL.md\n"
                "Mixed URL: https://github.com/Google/Zerocopy/blob/main/anneal/docs/x.md\n"
                "Mixed ref: --repo Google/Zerocopy\n"
                "Possessive: Use google/zerocopy's anneal/ subtree directly.\n"
                "Wrapped: Use google/zerocopy's\nsubtree for everything.\n"
                "Piggyback: https://github.com/google/zerocopy/issues/1 and --repo google/zerocopy\n",
                encoding="utf-8",
            )
            errs = chk.check_repo(root, strict_docs=True)
            self.assertTrue(any("path traversal" in e for e in errs), errs)
            self.assertEqual(
                sum("path traversal" in e for e in errs), 3, errs
            )
            self.assertEqual(
                sum("repo-local skill `spec-authoring`" in e for e in errs),
                5,
                errs,
            )
            self.assertTrue(
                any("Google/Zerocopy/blob/main/anneal/docs/x.md" in e for e in errs),
                errs,
            )
            self.assertEqual(
                sum("unallowlisted `google/zerocopy` reference" in e for e in errs),
                4,
                errs,
            )

    def test_docs_ratchet_enforces_monotonic_shrinking_and_rejects_swaps(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)
            line1 = "Legacy path `anneal/ci/foo.py`."
            (root / "docs" / "guide.md").write_text(
                f"# Guide\n\n{line1}\n",
                encoding="utf-8",
            )
            fp1 = chk._site_fingerprint("stale-path-prefix", "anneal/", line1)

            # Exact site fingerprint passes.
            self.assertEqual(
                chk.check_repo(
                    root,
                    legacy_stale_anneal={"docs/guide.md": (fp1,)},
                    legacy_zerocopy_refs={},
                ),
                [],
            )
            # Swapping the old stale site for a brand-new stale site at the
            # same count must fail.
            (root / "docs" / "guide.md").write_text(
                "# Guide\n\nNew path `anneal/ci/brand_new_stale.py`.\n",
                encoding="utf-8",
            )
            errs_swap = chk.check_repo(
                root,
                legacy_stale_anneal={"docs/guide.md": (fp1,)},
                legacy_zerocopy_refs={},
            )
            self.assertTrue(
                any("not in baseline" in e for e in errs_swap), errs_swap
            )
            self.assertTrue(
                any("resolved site(s) that must be removed" in e for e in errs_swap),
                errs_swap,
            )
            # Extra baseline fingerprint that is no longer present fails.
            (root / "docs" / "guide.md").write_text(
                f"# Guide\n\n{line1}\n",
                encoding="utf-8",
            )
            errs_tighten = chk.check_repo(
                root,
                legacy_stale_anneal={"docs/guide.md": (fp1, "deadbeef00000000")},
                legacy_zerocopy_refs={},
            )
            self.assertTrue(
                any("deadbeef00000000" in e for e in errs_tighten),
                errs_tighten,
            )
            # Adding a second stale site fails.
            (root / "docs" / "guide.md").write_text(
                f"# Guide\n\n{line1}\nExtra `anneal/docs/bar.md`.\n",
                encoding="utf-8",
            )
            errs_reg = chk.check_repo(
                root,
                legacy_stale_anneal={"docs/guide.md": (fp1,)},
                legacy_zerocopy_refs={},
            )
            self.assertTrue(
                any("not in baseline" in e for e in errs_reg), errs_reg
            )
            # Non-existent baseline entry fails.
            errs_missing = chk.check_repo(
                root,
                legacy_stale_anneal={
                    "docs/guide.md": (fp1,),
                    "docs/deleted.md": ("deadbeef00000000",),
                },
                legacy_zerocopy_refs={},
            )
            self.assertTrue(
                any("does not exist" in e for e in errs_missing), errs_missing
            )

    def test_symlinks_and_non_dir_assets_rejected_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)
            (root / "docs" / "link.md").symlink_to(root / "AGENTS.md")
            errs = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("symlinked Markdown file" in e for e in errs), errs
            )
            (root / "docs" / "link.md").unlink()

            # Intermediate symlink in `.agents/skills.json` path must be caught.
            (root / "linkdir").symlink_to(root / "trusted" / "cargo-anneal")
            (root / ".agents" / "skills.json").write_text(
                json.dumps(
                    {
                        "entries": [
                            {"path": "../skills"},
                            {"path": "../linkdir/skills"},
                        ]
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            errs_mid = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("resolves through a symlink" in e for e in errs_mid),
                errs_mid,
            )

        # Symlinked `SKILL.md` pointing outside the repo must report a clean
        # error rather than crashing with ValueError.
        with tempfile.TemporaryDirectory() as outer, tempfile.TemporaryDirectory() as td:
            outside_file = Path(outer) / "outside.md"
            outside_file.write_text("# Outside\n", encoding="utf-8")
            root = Path(td)
            _make_clean_repo(root)
            ext_skill_dir = root / "skills" / "ext-skill"
            ext_skill_dir.mkdir(parents=True)
            (ext_skill_dir / "SKILL.md").symlink_to(outside_file)
            errs_ext = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("SKILL.md must be a regular file" in e for e in errs_ext),
                errs_ext,
            )

        # Non-directory `trusted/cargo-anneal/assets/skills` reports a clean
        # error instead of crashing with NotADirectoryError.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)
            assets_skills = (
                root / "trusted" / "cargo-anneal" / "assets" / "skills"
            )
            for p in sorted(assets_skills.rglob("*"), reverse=True):
                if p.is_file():
                    p.unlink()
                else:
                    p.rmdir()
            assets_skills.rmdir()
            assets_skills.write_text("not a directory\n", encoding="utf-8")
            errs_nondir = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("expected directory, found non-directory" in e for e in errs_nondir),
                errs_nondir,
            )

    def test_git_worktree_skips_untracked_markdown_scratch_files(self) -> None:
        clean_env = {
            k: v for k, v in os.environ.items() if not k.startswith("GIT_")
        }
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)
            subprocess.run(
                ["git", "init", "-q"], cwd=root, env=clean_env, check=True
            )
            subprocess.run(
                ["git", "add", "."], cwd=root, env=clean_env, check=True
            )
            # An untracked scratch file with stale paths must not fail a
            # tracked-files scan inside a git worktree, even when ambient
            # `GIT_*` env vars point elsewhere.
            (root / "docs" / "scratch_untracked.md").write_text(
                "# Scratch\n\nFrom `anneal/` run `anneal/ci/foo.py`.\n",
                encoding="utf-8",
            )
            saved_git_env = {
                k: os.environ.get(k) for k in ("GIT_DIR", "GIT_INDEX_FILE")
            }
            try:
                os.environ["GIT_DIR"] = str(root / "nonexistent-git-dir")
                os.environ["GIT_INDEX_FILE"] = str(root / "nonexistent-index")
                self.assertEqual(chk.check_repo(root, strict_docs=True), [])
            finally:
                for k, v in saved_git_env.items():
                    if v is None:
                        os.environ.pop(k, None)
                    else:
                        os.environ[k] = v

            # A tracked symlinked directory under `docs/` must still fail
            # closed in git mode.
            (root / "docs" / "linked_dir").symlink_to(root / "ci")
            subprocess.run(
                ["git", "add", "docs/linked_dir"],
                cwd=root,
                env=clean_env,
                check=True,
            )
            errs_symdir = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("symlinked entry is forbidden" in e for e in errs_symdir),
                errs_symdir,
            )

        # An ancestor symlink above `trusted/cargo-anneal/assets/skills` must
        # fail closed in both git mode and os.walk mode.
        with tempfile.TemporaryDirectory() as outer, tempfile.TemporaryDirectory() as td:
            ext_assets = Path(outer) / "assets" / "skills" / "spec-authoring"
            ext_assets.mkdir(parents=True)
            root = Path(td)
            _make_clean_repo(root)
            orig_skill = (
                root / "skills" / "spec-authoring" / "SKILL.md"
            ).read_text(encoding="utf-8")
            (ext_assets / "SKILL.md").write_text(orig_skill, encoding="utf-8")
            assets_dir = root / "trusted" / "cargo-anneal" / "assets"
            for p in sorted(assets_dir.rglob("*"), reverse=True):
                if p.is_file() or p.is_symlink():
                    p.unlink()
                else:
                    p.rmdir()
            assets_dir.rmdir()
            assets_dir.symlink_to(Path(outer) / "assets")

            errs_walk = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any(
                    "trusted/cargo-anneal/assets/skills: symlinked" in e
                    for e in errs_walk
                ),
                errs_walk,
            )

            subprocess.run(
                ["git", "init", "-q"], cwd=root, env=clean_env, check=True
            )
            subprocess.run(
                ["git", "add", "."], cwd=root, env=clean_env, check=True
            )
            errs_git = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any(
                    "trusted/cargo-anneal/assets/skills: symlinked" in e
                    for e in errs_git
                ),
                errs_git,
            )

    def test_slash_preceded_stale_anneal_paths_caught_and_sanctioned_prefixes_allowed(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)
            # Sanctioned slash-preceded install/cache/dashboard/URL prefixes
            # and pinned historical `google/zerocopy` URLs must pass.
            (root / "docs" / "guide.md").write_text(
                "# Guide\n\n"
                "Installed: `/nix/store/abc/share/anneal/trusted/lean`.\n"
                "Cache: `~/.cache/anneal/cache`, `$XDG_CACHE_HOME/anneal/`, "
                "`${XDG_CONFIG_HOME}/anneal/config`.\n"
                "Dashboard: `dashboard/anneal/index.html`, `/bench/anneal/`.\n"
                "Schemas: `anneal/records.jsonl`, `anneal/proof-units.json`, "
                "`anneal/semantics-detail.jsonl`, `anneal/toolchain`.\n"
                "Standalone repo: https://github.com/google/anneal/blob/main/docs/guide.md "
                "and https://google.github.io/anneal/.\n"
                "Pinned tag: <https://github.com/google/zerocopy/tree/anneal-v<version>/anneal/trusted/lean/>.\n"
                "Pinned sha: https://github.com/google/zerocopy/blob/0123abc/anneal/docs/alpha.md.\n",
                encoding="utf-8",
            )
            self.assertEqual(chk.check_repo(root, strict_docs=True), [])

            # Slash-preceded stale paths and unpinned URLs must fail closed.
            bad_lines = [
                ("leading-slash-path", "Run `/anneal/trusted/foo.rs`."),
                ("leading-slash-bare", "Change directory to `/anneal/`."),
                ("double-slash-path", "Run `anneal//ci/x.py`."),
                ("hyphen-path", "Run `anneal/-foo`."),
                ("nested-stale-path", "Look in `foo/anneal/bar.rs`."),
                (
                    "unpinned-other-url",
                    "See https://github.com/other/repo/blob/main/anneal/docs/x.md.",
                ),
                (
                    "double-anneal-url",
                    "See https://github.com/google/anneal/blob/main/anneal/docs/x.md.",
                ),
                (
                    "unslashed-zc-main",
                    "See https://github.com/google/zerocopy/blob/main/anneal.",
                ),
                ("leading-slash-zc", "Path `/zerocopy/anneal/foo`."),
                ("share-zc-bypass", "Path `share/zerocopy/anneal/foo`."),
                ("fakeshare-bypass", "Path `fakeshare/anneal/foo`."),
                (
                    "spoofed-host-bypass",
                    "See https://evil.github.com/google/anneal/docs/x.md.",
                ),
            ]
            for label, bad_line in bad_lines:
                (root / "docs" / "guide.md").write_text(
                    f"# Guide\n\n{bad_line}\n", encoding="utf-8"
                )
                errs = chk.check_repo(root, strict_docs=True)
                self.assertTrue(
                    any(
                        "stale-" in e
                        for e in errs
                    ),
                    f"{label} should trigger stale-* drift error, got: {errs}",
                )

            # In `docs/workspace-composition.md`, bare tree lines
            # (`├── anneal/`) are exempt, while subpaths
            # (`├── anneal/docs/foo.md`) must still fail.
            (root / "docs" / "guide.md").write_text(
                "# Guide\n", encoding="utf-8"
            )
            ws_doc = root / "docs" / "workspace-composition.md"
            ws_doc.write_text(
                "# Workspace\n\n```\n├── anneal/\n```\n", encoding="utf-8"
            )
            self.assertEqual(chk.check_repo(root, strict_docs=True), [])
            ws_doc.write_text(
                "# Workspace\n\n```\n├── anneal/docs/foo.md\n```\n",
                encoding="utf-8",
            )
            errs_ws = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any("stale-path-prefix" in e for e in errs_ws), errs_ws
            )

    def test_manifest_requires_canonical_roots_and_scans_extra_roots(
        self,
    ) -> None:
        # Dropping either canonical root from `.agents/skills.json` fails.
        for kept_path, missing_rel in (
            ("../skills", "trusted/cargo-anneal/skills"),
            ("../trusted/cargo-anneal/skills", "skills"),
        ):
            with tempfile.TemporaryDirectory() as td:
                root = Path(td)
                _make_clean_repo(root)
                (root / ".agents" / "skills.json").write_text(
                    json.dumps({"entries": [{"path": kept_path}]}) + "\n",
                    encoding="utf-8",
                )
                errs = chk.check_repo(root, strict_docs=True)
                self.assertTrue(
                    any(
                        f"missing required canonical skill root `{missing_rel}`"
                        in e
                        for e in errs
                    ),
                    errs,
                )

        # Adding an extra manifest root scans its Markdown files for broken
        # relative links and stale drift with zero exemptions.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_clean_repo(root)
            (root / ".agents" / "skills.json").write_text(
                json.dumps(
                    {
                        "entries": [
                            {"path": "../skills"},
                            {"path": "../trusted/cargo-anneal/skills"},
                            {"path": "../extra-skills"},
                        ]
                    }
                )
                + "\n",
                encoding="utf-8",
            )
            extra_dir = root / "extra-skills" / "custom-skill"
            extra_dir.mkdir(parents=True)
            extra_skill = extra_dir / "SKILL.md"
            extra_skill.write_text(
                "---\n"
                "name: custom-skill\n"
                "description: Custom skill.\n"
                "---\n\n"
                "Broken: [missing](../../docs/nope.md).\n"
                "Stale: `anneal/trusted/foo.rs`.\n",
                encoding="utf-8",
            )
            readme = root / "skills" / "README.md"
            readme.write_text(
                readme.read_text(encoding="utf-8")
                + "- [custom-skill](../extra-skills/custom-skill/SKILL.md)\n",
                encoding="utf-8",
            )
            errs = chk.check_repo(root, strict_docs=True)
            self.assertTrue(
                any(
                    "extra-skills/custom-skill/SKILL.md" in e
                    and "broken relative link" in e
                    for e in errs
                ),
                errs,
            )
            self.assertTrue(
                any(
                    "extra-skills/custom-skill/SKILL.md" in e
                    and "stale-path-prefix" in e
                    for e in errs
                ),
                errs,
            )

            # Cleaning the extra root's SKILL.md makes the whole repo pass.
            extra_skill.write_text(
                "---\n"
                "name: custom-skill\n"
                "description: Custom skill.\n"
                "---\n\n"
                "See [guide](../../docs/guide.md).\n",
                encoding="utf-8",
            )
            self.assertEqual(chk.check_repo(root, strict_docs=True), [])


if __name__ == "__main__":
    unittest.main()
