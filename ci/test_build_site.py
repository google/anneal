# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit and Zola-staging tests for `ci/build_site.py`."""

from __future__ import annotations

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

_CI_DIR = str(Path(__file__).resolve().parent)
if _CI_DIR not in sys.path:
    sys.path.insert(0, _CI_DIR)

import build_site  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = Path(__file__).resolve().parent / "build_site.py"


class TransformAcknowledgmentsTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory(prefix="anneal-build-site-")
        self.repo = Path(self._tmp.name)
        (self.repo / "THIRD_PARTY_NOTICES.md").write_text("Notices\n",
                                                          encoding="utf-8")
        (self.repo / "docs").mkdir()
        (self.repo / "docs" / "alpha.md").write_text("Alpha\n",
                                                     encoding="utf-8")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_strips_leading_comments_and_h1_wraps_raw_and_rewrites_links(self):
        src = (
            "<!-- Copyright 2026 The Fuchsia Authors -->\n\n"
            "<!-- Rubric\nline 2 -->\n\n"
            "# Acknowledgments\n\n"
            "See [notices](THIRD_PARTY_NOTICES.md#vendored), "
            "[docs](docs), [alpha](docs/alpha.md), and [ref].\n"
            "Cost is $5 or $10, and inline `$x+1$` code is fine.\n\n"
            "[ref]: THIRD_PARTY_NOTICES.md\n"
            "[ext]: https://example.com/paper\n"
        )
        out = build_site.transform_acknowledgments(src, self.repo)
        self.assertTrue(out.startswith(build_site.FRONTMATTER + "{% raw %}\n"))
        self.assertTrue(out.endswith("\n{% endraw %}\n"))
        self.assertNotIn("Copyright 2026", out)
        self.assertNotIn("Rubric", out)
        self.assertNotIn("# Acknowledgments", out)
        self.assertIn(
            f"[notices]({build_site.GITHUB_REPO_URL}/blob/main/"
            "THIRD_PARTY_NOTICES.md#vendored)",
            out,
        )
        self.assertIn(
            f"[docs]({build_site.GITHUB_REPO_URL}/tree/main/docs)", out
        )
        self.assertIn(
            f"[alpha]({build_site.GITHUB_REPO_URL}/blob/main/docs/alpha.md)",
            out,
        )
        self.assertIn(
            f"[ref]: {build_site.GITHUB_REPO_URL}/blob/main/"
            "THIRD_PARTY_NOTICES.md",
            out,
        )
        self.assertIn("[ext]: https://example.com/paper", out)

    def test_rejects_missing_h1_and_unterminated_comment(self):
        with self.assertRaisesRegex(build_site.BuildError, "# Acknowledgments"):
            build_site.transform_acknowledgments("No heading\n", self.repo)
        with self.assertRaisesRegex(build_site.BuildError, "unterminated"):
            build_site.transform_acknowledgments("<!-- open only\n", self.repo)

    def test_rejects_tera_delimiters_everywhere(self):
        cases = [
            "Body {{ get_env(name='SECRET') }}\n",
            "Inline `{{ config.title }}` code span\n",
            "Breakout {% endraw %}{{ 1 + 1 }}{% raw %}\n",
            "Heading {#custom-id}\n",
            "```md\n{{ config.title }}\n```\n",
        ]
        for body in cases:
            with self.subTest(body=body):
                with self.assertRaisesRegex(build_site.BuildError, "Tera"):
                    build_site.transform_acknowledgments(
                        "# Acknowledgments\n\n" + body, self.repo
                    )

    def test_math_guard_pandoc_tex_math_dollars(self):
        for bad in (
            r"Uses $\mathbb{F}_2$ math.",
            "Inline $x+1$ math.",
            "Display $$x + y$$ math.",
        ):
            with self.subTest(bad=bad):
                with self.assertRaisesRegex(build_site.BuildError, "GFM"):
                    build_site.transform_acknowledgments(
                        "# Acknowledgments\n\n" + bad + "\n", self.repo
                    )

        for good in (
            "Costs $5 or $10 per run.",
            "Escaped \\$x\\$ stays literal.",
            "Inline code `$x+1$` and `$$a$$` are allowed.",
            "```tex\n$\\mathbb{F}_2$\n```",
            "Uses Unicode 𝔽₂ cleanly.",
        ):
            with self.subTest(good=good):
                out = build_site.transform_acknowledgments(
                    "# Acknowledgments\n\n" + good + "\n", self.repo
                )
                self.assertIn("{% raw %}", out)

    def test_rejects_broken_and_traversal_relative_links(self):
        for target in (
            "../outside.md",
            "/etc/passwd",
            "does/not/exist.md",
        ):
            with self.subTest(target=target):
                with self.assertRaises(build_site.BuildError):
                    build_site.transform_acknowledgments(
                        f"# Acknowledgments\n\nSee [bad]({target}).\n",
                        self.repo,
                    )
        # Titled, whitespace-padded, and angle-bracketed links must also be
        # rewritten and checked fail-closed.
        out = build_site.transform_acknowledgments(
            "# Acknowledgments\n\n"
            'See [Notices](THIRD_PARTY_NOTICES.md "Licenses"), '
            "[Padded]( docs/alpha.md 'Alpha' ), "
            "and [Angle](<THIRD_PARTY_NOTICES.md>).\n\n"
            "[ref-angle]: <docs/alpha.md> \"Title\"\n",
            self.repo,
        )
        self.assertIn(
            f'[Notices]({build_site.GITHUB_REPO_URL}/blob/main/'
            'THIRD_PARTY_NOTICES.md "Licenses")',
            out,
        )
        self.assertIn(
            f"[Padded]( {build_site.GITHUB_REPO_URL}/blob/main/"
            "docs/alpha.md 'Alpha' )",
            out,
        )
        self.assertIn(
            f"[Angle](<{build_site.GITHUB_REPO_URL}/blob/main/"
            "THIRD_PARTY_NOTICES.md>)",
            out,
        )
        self.assertIn(
            f"[ref-angle]: <{build_site.GITHUB_REPO_URL}/blob/main/"
            'docs/alpha.md> "Title"',
            out,
        )
        for bad_md in (
            '[bad](../outside.md "x")',
            "[bad]( does/not/exist.md )",
            "[bad](<../outside.md>)",
            "[bad-ref]: <../outside.md>",
        ):
            with self.subTest(bad_md=bad_md):
                with self.assertRaises(build_site.BuildError):
                    build_site.transform_acknowledgments(
                        f"# Acknowledgments\n\n{bad_md}\n", self.repo
                    )
        # Inline code spans are not parsed as links.
        out = build_site.transform_acknowledgments(
            "# Acknowledgments\n\nLiteral `[x](../not-a-link.md)` code.\n",
            self.repo,
        )
        self.assertIn("`[x](../not-a-link.md)`", out)

    def test_stage_site_succeeds_on_read_only_source_tree(self):
        site_dir = self.repo / "site"
        content_dir = site_dir / "content"
        content_dir.mkdir(parents=True)
        index_md = content_dir / "_index.md"
        index_md.write_text("+++\ntitle = 'Anneal'\n+++\n", encoding="utf-8")
        (self.repo / "ACKNOWLEDGMENTS.md").write_text(
            "# Acknowledgments\n\nHello.\n", encoding="utf-8"
        )
        os.chmod(index_md, 0o444)
        os.chmod(content_dir, 0o555)
        os.chmod(site_dir, 0o555)
        try:
            with tempfile.TemporaryDirectory(prefix="anneal-ro-stage-") as td:
                staged = build_site.stage_site(self.repo, Path(td))
                self.assertTrue(
                    (staged / "content" / "acknowledgments.md").is_file()
                )
        finally:
            os.chmod(site_dir, 0o755)
            os.chmod(content_dir, 0o755)
            os.chmod(index_md, 0o644)


class RealZolaBuildTests(unittest.TestCase):
    def test_build_site_on_repo_root_for_both_base_urls(self):
        if shutil.which("zola") is None:
            if os.environ.get("ANNEAL_CI_STRICT") == "1":
                self.fail("zola is required when ANNEAL_CI_STRICT=1")
            self.skipTest("zola is not installed")

        for base_url in (
            "https://google.github.io/anneal",
            "https://anneal.rs",
        ):
            with self.subTest(base_url=base_url):
                with tempfile.TemporaryDirectory(prefix="anneal-zola-") as td:
                    out_dir = Path(td) / "out"
                    res = subprocess.run(
                        [
                            sys.executable, "-I", "-B", str(SCRIPT),
                            "build", "--check",
                            "--base-url", base_url,
                            "--output-dir", str(out_dir),
                        ],
                        cwd="/tmp",
                        capture_output=True,
                        text=True,
                        check=False,
                    )
                    self.assertEqual(res.returncode, 0,
                                     res.stdout + res.stderr)
                    idx = (out_dir / "index.html").read_text(encoding="utf-8")
                    ack = (
                        out_dir / "acknowledgments" / "index.html"
                    ).read_text(encoding="utf-8")
                    self.assertIn(f"{base_url}/acknowledgments/", idx)
                    self.assertIn(f'href="{base_url}/"', ack)
                    self.assertEqual(ack.count("<h1>"), 1)
                    self.assertIn("𝔽₂", ack)
                    self.assertIn(
                        "https://github.com/google/anneal/blob/main/"
                        "THIRD_PARTY_NOTICES.md",
                        ack,
                    )
                    self.assertNotIn("{% raw %}", ack)
                    self.assertNotIn("{% endraw %}", ack)


if __name__ == "__main__":
    unittest.main()
