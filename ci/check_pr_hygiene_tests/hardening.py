# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Adversarial input hardening and review surface checks."""

from __future__ import annotations

from .support import (
    cph,
    git,
    HEADER_LEAN,
    HEADER_MD,
    HEADER_PY,
    HEADER_RS,
    SHA_RUST,
)


class HardeningCases:
    """Test methods of `HardeningTests`."""

    """Inputs that once hid content from, or confused, the checks."""

    LONG = "word " * 17 + "end"

    def test_added_line_resembling_a_patch_header(self):
        self.write("docs/existing.md", HEADER_MD + "\n++ not a header\n"
                   + self.LONG + "\n")
        self.commit()
        f = self.assert_finding("wrap", "wrap prose at 80")
        self.assertEqual(f["line"], 10)

    def test_path_with_spaces_and_quotes(self):
        self.write("docs/my note.md", self.LONG + "\n")
        self.write('docs/odd"name.md', "x\n")
        self.write('docs/my "odd" note.md', "x\n")
        self.commit()
        found = self.findings()
        self.assertIn(("header", "docs/my note.md"),
                      {(f["check"], f["path"]) for f in found})
        self.assertIn(("wrap", "docs/my note.md"),
                      {(f["check"], f["path"]) for f in found})
        self.assertIn(("header", 'docs/odd"name.md'),
                      {(f["check"], f["path"]) for f in found})
        self.assertIn(("header", 'docs/my "odd" note.md'),
                      {(f["check"], f["path"]) for f in found})

    def test_gitattributes_cannot_hide_content(self):
        self.write(".gitattributes", "*.py -diff\n* whitespace=-trailing-space\n")
        self.write("ci/new.py", "# " + self.LONG + "   \n")
        self.commit()
        checks = {f["check"] for f in self.findings()}
        self.assertTrue({"header", "wrap", "diff-check"} <= checks, checks)

    def test_binary_looking_content_is_still_checked(self):
        self.write("docs/nul.md", HEADER_MD + "\x00\n" + self.LONG
                   + "\n")
        self.commit()
        self.assert_finding("wrap", "wrap prose at 80")

    def test_ambient_git_config_and_env_are_ignored(self):
        cfg = self.repo.parent / "evil.gitconfig"
        cfg.write_text("[core]\n\twhitespace = -trailing-space\n"
                       "[diff]\n\trelative = true\n")
        self.write("ci/existing.py", HEADER_PY + "\nVALUE = 2   \n")
        self.commit()
        self.assert_finding("diff-check", "trailing whitespace", env={
            "GIT_CONFIG_GLOBAL": str(cfg), "HOME": str(self.repo.parent),
            "GIT_DIR": "/nonexistent",
        })

    def test_deletions_do_not_widen_diff_check(self):
        git(self.repo, "rm", "-q", "docs/existing.md")
        self.write("vendor/lean-miri/x.lean", "x   \n")
        self.commit()
        self.assert_clean()

    def test_empty_new_file_needs_header(self):
        self.write("ci/empty.py", "")
        self.commit()
        self.assert_finding("header", "does not open with")

    def test_python_triple_quotes_in_strings_and_docstrings(self):
        self.write("ci/q.py", HEADER_PY + (
            "\nQ = ('\"\"\"', \"'''\")\n# " + self.LONG + "\n"
            'def f():\n    """Doc.\n\n    # ' + self.LONG + '\n    """\n'
        ))
        self.commit()
        found = [f["line"] for f in self.findings() if f["check"] == "wrap"]
        self.assertEqual(found, [10])

    def test_form_feed_does_not_shift_lines(self):
        self.write("ci/ff.py", HEADER_PY + '\nSEP = "\x0c"\n# '
                   + self.LONG + "\n")
        self.commit()
        found = [f["line"] for f in self.findings() if f["check"] == "wrap"]
        self.assertEqual(found, [10])

    def test_markdown_indented_code_block_spans_lines(self):
        self.write("docs/existing.md", HEADER_MD + "\nText:\n\n    "
                   + self.LONG + "\n    " + self.LONG + "\n\nAfter.\n")
        self.commit()
        self.assert_clean()

    def test_rust_string_literals_are_not_comments(self):
        self.write("src/s.rs", HEADER_RS + (
            '\nconst A: &str = r#"\n// ' + self.LONG + '\n"#;\n'
            'const B: &str = "\n// ' + self.LONG + '\n";\n'
            "fn f<'a>(x: &'a str) -> char { '\"' }\n// " + self.LONG + "\n"
            'const C: &str = r"C:\\";\n// ' + self.LONG + '\n'
            'const D: &CStr = cr#"a"b"#;\n'
            "// " + self.LONG + "\n"
        ))
        self.commit()
        found = [f["line"] for f in self.findings() if f["check"] == "wrap"]
        self.assertEqual(found, [16, 18, 20])

    def test_lean_char_literal_does_not_open_a_string(self):
        self.write("theory/C.lean", HEADER_LEAN + (
            "\ndef c := '\"' /- Start of a block comment\n" + self.LONG
            + "\n-/\n"
        ))
        self.commit()
        found = [f["line"] for f in self.findings() if f["check"] == "wrap"]
        self.assertEqual(found, [10])

    def test_pinned_link_with_fragment_or_punctuation(self):
        url = f"https://github.com/rust-lang/rust/commit/{SHA_RUST}"
        self.write("trusted/lean/T.lean", HEADER_LEAN
                   + f"\n-- See {url}.\n-- And {url}#diff-abc, too.\n")
        self.commit()
        self.assert_clean()

    def test_crr_markers_on_one_line(self):
        one = "<!-- code-review-rules:begin --><!-- code-review-rules:end -->\n"
        self.write("AGENTS.md", HEADER_MD + one)
        self.write(".gemini/styleguide.md", one)
        self.commit()
        self.assert_finding("code-review-rules-parity", "expected one",
                            base=None)


class ReviewSurfaceCases:
    """Test methods of `ReviewSurfaceTests`."""

    def surface(self) -> list[str]:
        return self.run_check()[1]["human_review_surface"]

    def test_renames_and_deletions_count_their_sources(self):
        self.write("trusted/lean/A.lean", HEADER_LEAN)
        self.write("trusted/lean/D.lean", HEADER_LEAN + "-- d\n")
        self.commit()
        git(self.repo, "branch", "-f", "base", "HEAD")
        git(self.repo, "mv", "trusted/lean/A.lean",
            "docs/A.lean")
        git(self.repo, "rm", "-q", "trusted/lean/D.lean")
        self.commit()
        self.assertEqual(self.surface(), ["trusted/lean/A.lean",
                                          "trusted/lean/D.lean"])

    def test_trust_tier_edits_anywhere(self):
        self.write("theory/T.lean", HEADER_LEAN
                   + "-- anneal-trust-tier: vetted\n")
        self.write("zerocopy/proofs/01_x/Proof.lean", HEADER_LEAN
                   + "-- anneal-trust-tier: vetted\n")
        self.write("theory/U.lean", HEADER_LEAN)
        self.commit()
        self.assertEqual(self.surface(), ["theory/T.lean",
                                          "zerocopy/proofs/01_x/Proof.lean"])
        git(self.repo, "branch", "-f", "base", "HEAD")
        self.write("theory/T.lean", HEADER_LEAN)
        self.write("theory/U.lean", HEADER_LEAN + "-- plain\n")
        self.commit()
        self.assertEqual(self.surface(), ["theory/T.lean"])
        git(self.repo, "branch", "-f", "base", "HEAD")
        git(self.repo, "rm", "-q", "zerocopy/proofs/01_x/Proof.lean")
        self.commit()
        self.assertEqual(self.surface(), ["zerocopy/proofs/01_x/Proof.lean"])

    def test_proof_unit_specs_and_requests(self):
        self.write("zerocopy/proofs/05_x/Spec.lean", HEADER_LEAN)
        self.write("zerocopy/proofs/05_x/request.json", "{}\n")
        self.write("zerocopy/proofs/05_x/Proof.lean", HEADER_LEAN)
        self.commit()
        self.assertEqual(self.surface(), ["zerocopy/proofs/05_x/Spec.lean",
                                          "zerocopy/proofs/05_x/request.json"])

    def test_review_surface_categories(self):
        for path in (".gemini/styleguide.md", ".claude/x.json",
                     "zerocopy/.vscode/settings.json", "AGENTS.md",
                     "sub/AGENTS.override.md", "vendor/x.lean",
                     "trusted/lean/lake-manifest.json",
                     ".github/workflows/anneal.yml", "skills/x/SKILL.md",
                     "rust-toolchain.toml",
                     "zerocopy/proofs/01_x/Spec.lean",
                     "zerocopy/proofs/01_x/request.json",
                     "zerocopy/proofs/01_x/SpecHelpers.lean",
                     "zerocopy/proofs/01_x/spec_sources.json",
                     "zerocopy/proofs/01_x/Specs/zerocopy/zc01.lean",
                     "zerocopy/proofs/01_x/Specs/zerocopy/Proof.lean",
                     "ci/checks.toml", ".cargo", ".cargo",
                     ".gitmodules", ".gitmodules",
                     "theory/bundle-manifest.json"):
            self.assertTrue(cph.is_hrs_path(path), path)
        for path in ("docs/guide.md", "docs/trust-model.md",
                     "docs/rustc-workarounds.md", "theory/T.lean",
                     "zerocopy/src/lib.rs", "zerocopy/proofs/01_x/Proof.lean"):
            self.assertFalse(cph.is_hrs_path(path), path)
        self.assertTrue(cph.is_hrs_path("zerocopy/proofs/01_x/Proof.lean",
                                        trust_tier_changed=True))
        self.assertFalse(cph.is_hrs_path("locks/cartridges.lock.json",
                                         trust_tier_changed=False))
        self.assertTrue(cph.is_hrs_path("locks/cartridges.lock.json",
                                        trust_tier_changed=True))
        for path in (".claude", ".gemini", ".vscode"):
            self.assertTrue(cph.is_hrs_path(path), path)

    def test_cartridges_lock_stability_edit_surfaces_hrs(self):
        lock_path = "locks/cartridges.lock.json"
        self.write(
            lock_path,
            '{\n  "reference_lean_id": "v4.34.1",\n'
            '  "stability": "candidate:foo"\n}\n',
        )
        self.commit()
        git(self.repo, "branch", "-f", "lock_base", "HEAD")

        # Non-stability edit outside `trusted/` does not enter HRS.
        self.write(
            lock_path,
            '{\n  "reference_lean_id": "v4.35.0",\n'
            '  "stability": "candidate:foo"\n}\n',
        )
        self.commit()
        _, meta_meta = cph.check(cph.Git(self.repo), "lock_base", "HEAD")
        self.assertEqual(meta_meta["human_review_surface"], [])

        # Editing `"stability"` surfaces the lock on HRS outside `trusted/`.
        self.write(
            lock_path,
            '{\n  "reference_lean_id": "v4.35.0",\n'
            '  "stability": "vetted"\n}\n',
        )
        self.commit()
        _, meta_stab = cph.check(cph.Git(self.repo), "lock_base", "HEAD")
        self.assertEqual(meta_stab["human_review_surface"], [lock_path])

        # Multiline JSON stability value edit (`-U0` has no `"stability"` line).
        self.write(
            lock_path,
            '{\n  "reference_lean_id": "v4.35.0",\n'
            '  "stability":\n    "candidate:foo"\n}\n',
        )
        self.commit()
        git(self.repo, "branch", "-f", "lock_ml_base", "HEAD")
        self.write(
            lock_path,
            '{\n  "reference_lean_id": "v4.35.0",\n'
            '  "stability":\n    "vetted"\n}\n',
        )
        self.commit()
        _, meta_ml = cph.check(cph.Git(self.repo), "lock_ml_base", "HEAD")
        self.assertEqual(meta_ml["human_review_surface"], [lock_path])

        # New file using Unicode-escaped `"stabilit\u0079"` enters HRS.
        git(self.repo, "branch", "-f", "lock_esc_base", "HEAD")
        esc_lock = "other/cartridges.lock.json"
        self.write(esc_lock, '{\n  "stabilit\\u0079": "vetted"\n}\n')
        self.commit()
        _, meta_esc = cph.check(cph.Git(self.repo), "lock_esc_base", "HEAD")
        self.assertEqual(meta_esc["human_review_surface"], [esc_lock])

        # Pure R100 rename into `cartridges.lock.json` enters HRS.
        self.write("staging/draft_lock.json", '{\n  "stability": "vetted"\n}\n')
        self.commit()
        git(self.repo, "branch", "-f", "lock_ren_base", "HEAD")
        git(self.repo, "mv", "staging/draft_lock.json", "staging/cartridges.lock.json")
        self.commit()
        _, meta_ren = cph.check(cph.Git(self.repo), "lock_ren_base", "HEAD")
        self.assertEqual(meta_ren["human_review_surface"], ["staging/cartridges.lock.json"])

        # Corrupt JSON in `cartridges.lock.json` fails closed onto HRS.
        git(self.repo, "branch", "-f", "lock_bad_base", "HEAD")
        self.write(lock_path, "{not valid json\n")
        self.commit()
        _, meta_bad = cph.check(cph.Git(self.repo), "lock_bad_base", "HEAD")
        self.assertEqual(meta_bad["human_review_surface"], [lock_path])

    def test_unstable_graduation_move_checks_full_file_and_citations(self):
        long_comment = "-- " + "word " * 18 + "end\n"
        self.write(
            "theory/Anneal/Unstable/mir_alloc/Grad.lean",
            "-- See https://github.com/rust-lang/rust/blob/main/foo.rs\n"
            + long_comment
            + "def g := 1\n",
        )
        self.commit()
        git(self.repo, "branch", "-f", "grad_base", "HEAD")

        (self.repo / "trusted/lean").mkdir(parents=True, exist_ok=True)
        git(
            self.repo,
            "mv",
            "theory/Anneal/Unstable/mir_alloc/Grad.lean",
            "trusted/lean/Grad.lean",
        )
        self.commit()
        report, meta = cph.check(cph.Git(self.repo), "grad_base", "HEAD")
        checks = {f.check for f in report.findings}
        self.assertTrue({"header", "wrap", "trusted-citation"} <= checks, checks)
        self.assertTrue(
            any(
                w.check == "trusted-citation"
                and "no pinned upstream SHA" in w.message
                for w in report.warnings
            ),
            report.warnings,
        )
        self.assertGreaterEqual(meta["review_size"]["reviewable_lines"], 3)

    def test_single_hyphen_lines_are_not_trust_tier_directives(self):
        self.write("theory/V.lean", HEADER_LEAN
                   + "/-\n- anneal-trust-tier: prose\n-/\n")
        self.commit()
        git(self.repo, "branch", "-f", "base", "HEAD")
        self.write("theory/V.lean", HEADER_LEAN + "/-\n-/\n")
        self.commit()
        self.assertEqual(self.surface(), [])

    def test_experimental_size_expiry_and_graduation_anti_laundering(self):
        import datetime
        today = datetime.datetime.now(datetime.timezone.utc).date()
        ok_exp = (today + datetime.timedelta(days=30)).isoformat()
        far_exp = (today + datetime.timedelta(days=60)).isoformat()

        self.write(
            "experimental/demo/EXPERIMENT.toml",
            '# Copyright 2026 The Fuchsia Authors\n'
            '# Licensed under a BSD-style license <LICENSE-BSD>, Apache '
            'License, Version 2.0 <LICENSE-APACHE or '
            'https://www.apache.org/licenses/LICENSE-2.0>, or the MIT '
            'license <LICENSE-MIT or https://opensource.org/licenses/MIT>, '
            'at your option. This file may not be copied, modified, or '
            'distributed except according to those terms.\n\n'
            'owners = ["@joshlf"]\n'
            'tracking_issue = "https://github.com/google/anneal/issues/1"\n'
            f'expires_on = "{ok_exp}"\n'
            'ci_command = ["./ci.sh"]\n',
        )
        self.commit()
        report, meta = cph.check(cph.Git(self.repo), "base", "HEAD")
        self.assertEqual(report.findings, [])
        self.assertGreater(
            meta["review_size"]["excluded"]["experimental"]["files"], 0
        )

        # Exceeding 45-day expiry fails closed.
        self.write(
            "experimental/demo/EXPERIMENT.toml",
            '# Copyright 2026 The Fuchsia Authors\n'
            '# Licensed under a BSD-style license <LICENSE-BSD>, Apache '
            'License, Version 2.0 <LICENSE-APACHE or '
            'https://www.apache.org/licenses/LICENSE-2.0>, or the MIT '
            'license <LICENSE-MIT or https://opensource.org/licenses/MIT>, '
            'at your option. This file may not be copied, modified, or '
            'distributed except according to those terms.\n\n'
            'owners = ["@joshlf"]\n'
            'tracking_issue = "https://github.com/google/anneal/issues/1"\n'
            f'expires_on = "{far_exp}"\n'
            'ci_command = ["./ci.sh"]\n',
        )
        self.commit()
        report, _ = cph.check(cph.Git(self.repo), "base", "HEAD")
        self.assertTrue(
            any(f.check == "experimental-expiry" for f in report.findings),
            report.findings,
        )

        # Moving a file out of `experimental/` counts 100% of its lines as
        # reviewable (anti-laundering).
        self.write(
            "experimental/demo/mod.rs",
            "// Copyright 2026 The Fuchsia Authors\n"
            "// Licensed under a BSD-style license <LICENSE-BSD>, Apache "
            "License, Version 2.0 <LICENSE-APACHE or "
            "https://www.apache.org/licenses/LICENSE-2.0>, or the MIT "
            "license <LICENSE-MIT or https://opensource.org/licenses/MIT>, "
            "at your option. This file may not be copied, modified, or "
            "distributed except according to those terms.\n"
            + "pub fn f() {}\n" * 20,
        )
        self.commit()
        git(self.repo, "branch", "-f", "grad_base", "HEAD")
        (self.repo / "theory").mkdir(exist_ok=True)
        git(self.repo, "mv", "experimental/demo/mod.rs", "theory/mod.rs")
        self.commit()
        _, grad_meta = cph.check(cph.Git(self.repo), "grad_base", "HEAD")
        self.assertGreaterEqual(
            grad_meta["review_size"]["reviewable_lines"], 20
        )

    def test_unstable_review_by_bounds_and_scoped_expiry(self):
        import datetime
        today = datetime.datetime.now(datetime.timezone.utc).date()
        ok_rev = (today + datetime.timedelta(days=60)).isoformat()
        far_rev = (today + datetime.timedelta(days=120)).isoformat()
        past_rev = (today - datetime.timedelta(days=5)).isoformat()
        hdr = (
            "# Copyright 2026 The Fuchsia Authors\n"
            "# Licensed under a BSD-style license <LICENSE-BSD>, Apache "
            "License, Version 2.0 <LICENSE-APACHE or "
            "https://www.apache.org/licenses/LICENSE-2.0>, or the MIT "
            "license <LICENSE-MIT or https://opensource.org/licenses/MIT>, "
            "at your option. This file may not be copied, modified, or "
            "distributed except according to those terms.\n\n"
        )
        toml_body = (
            hdr
            + 'owners = ["@joshlf"]\n'
            + 'tracking_issue = "https://github.com/google/anneal/issues/9"\n'
            + 'gate_test = "tests/gate.rs"\n'
        )
        self.write(
            "docs/unstable/mir_alloc.toml",
            toml_body + f'review_by = "{ok_rev}"\n',
        )
        self.commit()
        report, _ = cph.check(cph.Git(self.repo), "base", "HEAD")
        self.assertEqual(report.findings, [])

        # Setting `review_by` > 90 days out fails closed.
        self.write(
            "docs/unstable/mir_alloc.toml",
            toml_body + f'review_by = "{far_rev}"\n',
        )
        self.commit()
        report, _ = cph.check(cph.Git(self.repo), "base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" for f in report.findings),
            report.findings,
        )

        # Past `review_by` never blocks an unrelated PR.
        self.write(
            "docs/unstable/mir_alloc.toml",
            toml_body + f'review_by = "{past_rev}"\n',
        )
        self.commit()
        git(self.repo, "branch", "-f", "exp_base", "HEAD")
        self.write("theory/Other.lean", HEADER_LEAN + "def x := 1\n")
        self.commit()
        report_unrel, _ = cph.check(cph.Git(self.repo), "exp_base", "HEAD")
        self.assertEqual(report_unrel.findings, [])

        # Touching the expired feature's Unstable module fails until renewed.
        self.write(
            "theory/Anneal/Unstable/mir_alloc/M.lean",
            HEADER_LEAN + "def y := 2\n",
        )
        self.commit()
        report_rel, _ = cph.check(cph.Git(self.repo), "exp_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" for f in report_rel.findings),
            report_rel.findings,
        )

    def test_unstable_review_by_bypasses_and_structured_expiry_scoping(self):
        import datetime
        today = datetime.datetime.now(datetime.timezone.utc).date()
        ok_rev = (today + datetime.timedelta(days=30)).isoformat()
        far_rev = (today + datetime.timedelta(days=120)).isoformat()
        past_rev = (today - datetime.timedelta(days=5)).isoformat()
        hdr = (
            "# Copyright 2026 The Fuchsia Authors\n"
            "# Licensed under a BSD-style license <LICENSE-BSD>, Apache "
            "License, Version 2.0 <LICENSE-APACHE or "
            "https://www.apache.org/licenses/LICENSE-2.0>, or the MIT "
            "license <LICENSE-MIT or https://opensource.org/licenses/MIT>, "
            "at your option. This file may not be copied, modified, or "
            "distributed except according to those terms.\n\n"
        )
        base_toml = (
            hdr
            + 'owners = ["@joshlf"]\n'
            + 'tracking_issue = "https://github.com/google/anneal/issues/9"\n'
            + 'gate_test = "tests/gate.rs"\n'
        )
        # Seed baseline with an active feature, an expired common-word feature,
        # an Unstable/<id> file to test rename-out, and a draft TOML to rename.
        self.write(
            "docs/unstable/mir_alloc.toml",
            base_toml + f'review_by = "{ok_rev}"\n',
        )
        self.write(
            "docs/unstable/cpp.toml",
            base_toml + f'review_by = "{past_rev}"\n',
        )
        self.write("theory/Anneal/Unstable/cpp/Mod.lean", HEADER_LEAN + "def c := 1\n")
        self.write("docs/draft_far.toml", base_toml + f'review_by = "{far_rev}"\n')
        self.commit()
        git(self.repo, "branch", "-f", "bypass_base", "HEAD")

        # 1. Renaming a TOML into `docs/unstable/` with >90d review_by fails.
        git(self.repo, "mv", "docs/draft_far.toml", "docs/unstable/renamed.toml")
        self.commit()
        r_ren, _ = cph.check(cph.Git(self.repo), "bypass_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "exceeds" in f.message
                for f in r_ren.findings),
            r_ren.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 2. TOML quoted-key unicode escape `"review\u005fby"` cannot bypass.
        self.write(
            "docs/unstable/mir_alloc.toml",
            base_toml + f'"review\\u005fby" = "{far_rev}"\n',
        )
        self.commit()
        r_esc, _ = cph.check(cph.Git(self.repo), "bypass_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "exceeds" in f.message
                for f in r_esc.findings),
            r_esc.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 3. Multiline TOML string value edit cannot bypass.
        self.write(
            "docs/unstable/mir_alloc.toml",
            base_toml + f'review_by = """\n{ok_rev}"""\n',
        )
        self.commit()
        git(self.repo, "branch", "-f", "ml_base", "HEAD")
        self.write(
            "docs/unstable/mir_alloc.toml",
            base_toml + f'review_by = """\n{far_rev}"""\n',
        )
        self.commit()
        r_ml, _ = cph.check(cph.Git(self.repo), "ml_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "exceeds" in f.message
                for f in r_ml.findings),
            r_ml.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 4. Deleting `review_by` from an expired modified TOML fails.
        self.write("docs/unstable/cpp.toml", base_toml)
        self.commit()
        r_del, _ = cph.check(cph.Git(self.repo), "bypass_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "valid ISO date" in f.message
                for f in r_del.findings),
            r_del.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 5. Unrelated prose mentioning common word `cpp` is NOT blocked.
        self.write(
            "docs/unrelated.md",
            HEADER_MD + "\nThis unrelated note mentions cpp interoperability.\n",
        )
        self.commit()
        r_unrel, _ = cph.check(cph.Git(self.repo), "bypass_base", "HEAD")
        self.assertEqual(r_unrel.findings, [])
        git(self.repo, "reset", "--hard", "bypass_base")

        # 6. Structured reference (`-Z cpp`) IS blocked.
        self.write(
            "docs/uses_flag.md",
            HEADER_MD + "\nRun `cargo anneal -Z cpp` for preview.\n",
        )
        self.commit()
        r_flag, _ = cph.check(cph.Git(self.repo), "bypass_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "`cpp`" in f.message
                for f in r_flag.findings),
            r_flag.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 7. Renaming out of `theory/Anneal/Unstable/cpp/` blocks (`old_path`).
        git(self.repo, "mv", "theory/Anneal/Unstable/cpp/Mod.lean", "theory/Mod.lean")
        self.commit()
        r_mv, _ = cph.check(cph.Git(self.repo), "bypass_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "`cpp`" in f.message
                for f in r_mv.findings),
            r_mv.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 8. Editing the expired feature's declared `gate_test` path blocks.
        self.write("tests/gate.rs", HEADER_RS + "\nfn gate() {}\n")
        self.commit()
        r_gt, _ = cph.check(cph.Git(self.repo), "bypass_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "`cpp`" in f.message
                for f in r_gt.findings),
            r_gt.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 9. Non-`stability` edit on an expired `candidate:<id>` cartridge entry
        #    in `trusted/locks/cartridges.lock.json` still blocks.
        self.write(
            "trusted/locks/cartridges.lock.json",
            '{\n  "schema_version": 1,\n  "cartridges": [\n'
            '    {\n      "id": "C-Cpp",\n      "stability": "candidate:cpp",\n'
            '      "parents": ["Trusted.Core"],\n      "required_semantic_epoch": 1\n'
            '    }\n  ]\n}\n',
        )
        self.commit()
        git(self.repo, "branch", "-f", "lock_exp_base", "HEAD")
        self.write(
            "trusted/locks/cartridges.lock.json",
            '{\n  "schema_version": 1,\n  "cartridges": [\n'
            '    {\n      "id": "C-Cpp",\n      "stability": "candidate:cpp",\n'
            '      "parents": ["Trusted.Core"],\n      "required_semantic_epoch": 2\n'
            '    }\n  ]\n}\n',
        )
        self.commit()
        r_lock_exp, _ = cph.check(cph.Git(self.repo), "lock_exp_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "`cpp`" in f.message
                for f in r_lock_exp.findings),
            r_lock_exp.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 10. Compact `-Zcpp` flag reference to an expired unstable feature.
        self.write(
            "docs/compact_flag.md",
            HEADER_MD + "\nRun `cargo anneal -Zcpp` for preview.\n",
        )
        self.commit()
        r_cmp, _ = cph.check(cph.Git(self.repo), "bypass_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "`cpp`" in f.message
                for f in r_cmp.findings),
            r_cmp.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 11a. Expired candidate Lean module detected via trust-tier header
        #      alone (no `cartridges.lock.json`).
        self.write(
            "trusted/lean/Trusted/CppSemantics/Eval.lean",
            HEADER_LEAN
            + "-- anneal-trust-tier: candidate:cpp\n"
            + "def evalCpp := 1\n",
        )
        self.commit()
        git(self.repo, "branch", "-f", "lean_hdr_base", "HEAD")
        self.write(
            "trusted/lean/Trusted/CppSemantics/Eval.lean",
            HEADER_LEAN
            + "-- anneal-trust-tier: candidate:cpp\n"
            + "def evalCpp := 2\n",
        )
        self.commit()
        r_lean_hdr, _ = cph.check(cph.Git(self.repo), "lean_hdr_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "`cpp`" in f.message
                for f in r_lean_hdr.findings),
            r_lean_hdr.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 11b. Expired candidate Lean module detected via `cartridges.lock.json`
        #      `namespace_prefix` alone (no `-- anneal-trust-tier` header).
        self.write(
            "trusted/lean/Trusted/CppSemantics/Eval.lean",
            HEADER_LEAN + "def evalCpp := 1\n",
        )
        self.write(
            "trusted/locks/cartridges.lock.json",
            '{\n  "schema_version": 1,\n  "cartridges": [\n'
            '    {\n      "id": "C-Cpp",\n'
            '      "namespace_prefix": "Trusted.CppSemantics",\n'
            '      "stability": "candidate:cpp",\n'
            '      "parents": ["Trusted.Core"]\n    }\n  ]\n}\n',
        )
        self.commit()
        git(self.repo, "branch", "-f", "lean_ns_base", "HEAD")
        self.write(
            "trusted/lean/Trusted/CppSemantics/Eval.lean",
            HEADER_LEAN + "def evalCpp := 2\n",
        )
        self.commit()
        r_lean_ns, _ = cph.check(cph.Git(self.repo), "lean_ns_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "`cpp`" in f.message
                for f in r_lean_ns.findings),
            r_lean_ns.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 11c. Expired candidate module under `trusted/correspondence/` blocks
        #      even when only body lines change.
        self.write(
            "trusted/correspondence/Trusted/Correspondence/CppBridge.lean",
            HEADER_LEAN
            + "-- anneal-trust-tier: candidate:cpp\n"
            + "def bridge := 1\n",
        )
        self.commit()
        git(self.repo, "branch", "-f", "corr_exp_base", "HEAD")
        self.write(
            "trusted/correspondence/Trusted/Correspondence/CppBridge.lean",
            HEADER_LEAN
            + "-- anneal-trust-tier: candidate:cpp\n"
            + "def bridge := 2\n",
        )
        self.commit()
        r_corr_exp, _ = cph.check(cph.Git(self.repo), "corr_exp_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "`cpp`" in f.message
                for f in r_corr_exp.findings),
            r_corr_exp.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 12. Editing a non-`id` field of a multiline Rust struct entry (even
        #     with escaped string ID `"c\x70p"`) blocks when expired.
        self.write(
            "trusted/cargo-anneal/src/unstable.rs",
            HEADER_RS
            + "\npub const UNSTABLE_FEATURES: &[Feat] = &[\n"
            + "    Feat {\n"
            + '        id: "c\\x70p",\n'
            + '        desc: "old description",\n'
            + "    },\n"
            + "];\n",
        )
        self.commit()
        git(self.repo, "branch", "-f", "rs_exp_base", "HEAD")
        self.write(
            "trusted/cargo-anneal/src/unstable.rs",
            HEADER_RS
            + "\npub const UNSTABLE_FEATURES: &[Feat] = &[\n"
            + "    Feat {\n"
            + '        id: "c\\x70p",\n'
            + '        desc: "new description",\n'
            + "    },\n"
            + "];\n",
        )
        self.commit()
        r_rs_exp, _ = cph.check(cph.Git(self.repo), "rs_exp_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "`cpp`" in f.message
                for f in r_rs_exp.findings),
            r_rs_exp.findings,
        )
        git(self.repo, "reset", "--hard", "bypass_base")

        # 12b. Adding escaped `"c\u{70}p"` in a plain slice blocks.
        self.write(
            "trusted/cargo-anneal/src/unstable.rs",
            HEADER_RS
            + '\npub const UNSTABLE_FEATURES: &[&str] = &["c\\u{70}p"];\n',
        )
        self.commit()
        r_rs_esc, _ = cph.check(cph.Git(self.repo), "bypass_base", "HEAD")
        self.assertTrue(
            any(f.check == "unstable-review-date" and "`cpp`" in f.message
                for f in r_rs_esc.findings),
            r_rs_esc.findings,
        )

    def test_experimental_expiry_bypasses_and_pure_deletion_exempt(self):
        import datetime

        today = datetime.datetime.now(datetime.timezone.utc).date()
        ok_exp = (today + datetime.timedelta(days=20)).isoformat()
        far_exp = (today + datetime.timedelta(days=120)).isoformat()
        hdr = (
            "# Copyright 2026 The Fuchsia Authors\n"
            "# Licensed under a BSD-style license <LICENSE-BSD>, Apache "
            "License, Version 2.0 <LICENSE-APACHE or "
            "https://www.apache.org/licenses/LICENSE-2.0>, or the MIT "
            "license <LICENSE-MIT or https://opensource.org/licenses/MIT>, "
            "at your option. This file may not be copied, modified, or "
            "distributed except according to those terms.\n\n"
        )
        base_exp_toml = (
            hdr
            + 'owners = ["@joshlf"]\n'
            + 'tracking_issue = "https://github.com/google/anneal/issues/9"\n'
            + 'ci_command = ["./ci.sh"]\n'
        )
        self.write(
            "experimental/live/EXPERIMENT.toml",
            base_exp_toml + f'expires_on = "{ok_exp}"\n',
        )
        self.write(
            "docs/draft_exp.toml",
            base_exp_toml + f'expires_on = "{far_exp}"\n',
        )
        for i in range(85):
            self.write(f"experimental/old/f{i:03d}.txt", f"line {i}\n")
        self.commit()
        git(self.repo, "branch", "-f", "exp_base", "HEAD")

        # 1. Renaming into `experimental/<slug>/EXPERIMENT.toml` cannot bypass
        #    the 45-day cap.
        (self.repo / "experimental/renamed").mkdir(parents=True, exist_ok=True)
        git(
            self.repo,
            "mv",
            "docs/draft_exp.toml",
            "experimental/renamed/EXPERIMENT.toml",
        )
        self.commit()
        r_ren, _ = cph.check(cph.Git(self.repo), "exp_base", "HEAD")
        self.assertTrue(
            any(
                f.check == "experimental-expiry" and "exceeds" in f.message
                for f in r_ren.findings
            ),
            r_ren.findings,
        )
        git(self.repo, "reset", "--hard", "exp_base")

        # 2. TOML quoted-key Unicode escape cannot bypass `expires_on`.
        self.write(
            "experimental/live/EXPERIMENT.toml",
            base_exp_toml + f'"\\u0065xpires_on" = "{far_exp}"\n',
        )
        self.commit()
        r_esc, _ = cph.check(cph.Git(self.repo), "exp_base", "HEAD")
        self.assertTrue(
            any(
                f.check == "experimental-expiry" and "exceeds" in f.message
                for f in r_esc.findings
            ),
            r_esc.findings,
        )
        git(self.repo, "reset", "--hard", "exp_base")

        # 3. Multiline string edit cannot bypass `expires_on`.
        self.write(
            "experimental/live/EXPERIMENT.toml",
            base_exp_toml + f'expires_on = """\n{ok_exp}"""\n',
        )
        self.commit()
        git(self.repo, "branch", "-f", "exp_ml_base", "HEAD")
        self.write(
            "experimental/live/EXPERIMENT.toml",
            base_exp_toml + f'expires_on = """\n{far_exp}"""\n',
        )
        self.commit()
        r_ml, _ = cph.check(cph.Git(self.repo), "exp_ml_base", "HEAD")
        self.assertTrue(
            any(
                f.check == "experimental-expiry" and "exceeds" in f.message
                for f in r_ml.findings
            ),
            r_ml.findings,
        )
        git(self.repo, "reset", "--hard", "exp_base")

        # 4. Deleting `expires_on` or using non-YYYY-MM-DD formats fails.
        self.write("experimental/live/EXPERIMENT.toml", base_exp_toml)
        self.commit()
        r_del, _ = cph.check(cph.Git(self.repo), "exp_base", "HEAD")
        self.assertTrue(
            any(
                f.check == "experimental-expiry" and "valid ISO date" in f.message
                for f in r_del.findings
            ),
            r_del.findings,
        )
        git(self.repo, "reset", "--hard", "exp_base")

        for bad_fmt in ("20261215", "2026-W50-2"):
            self.write(
                "experimental/live/EXPERIMENT.toml",
                base_exp_toml + f'expires_on = "{bad_fmt}"\n',
            )
            self.commit()
            r_fmt, _ = cph.check(cph.Git(self.repo), "exp_base", "HEAD")
            self.assertTrue(
                any(
                    f.check == "experimental-expiry"
                    and "valid ISO date" in f.message
                    for f in r_fmt.findings
                ),
                r_fmt.findings,
            )
            git(self.repo, "reset", "--hard", "exp_base")

        # 5. Pure deletion of 85 files under `experimental/` passes size cap.
        git(self.repo, "rm", "-rq", "experimental/old")
        self.commit()
        r_rm, _ = cph.check(cph.Git(self.repo), "exp_base", "HEAD")
        self.assertEqual(
            [f for f in r_rm.findings if f.check == "experimental-size"],
            [],
            r_rm.findings,
        )
        git(self.repo, "reset", "--hard", "exp_base")

        # 5b. Pure zero-diff relocation (`git mv`) of >80 tracked files into
        #     `experimental/` passes `experimental-size`.
        for i in range(85):
            self.write(f"tools/moved/f{i:03d}.txt", f"{hdr}moved {i}\n")
        self.commit("seed 85 tracked files")
        git(self.repo, "branch", "-f", "mv_base", "HEAD")
        git(self.repo, "mv", "tools/moved", "experimental/moved")
        self.commit("relocate 85 tracked files into experimental")
        r_mv, _ = cph.check(cph.Git(self.repo), "mv_base", "HEAD")
        self.assertEqual(
            [f for f in r_mv.findings if f.check == "experimental-size"],
            [],
            r_mv.findings,
        )
        git(self.repo, "reset", "--hard", "exp_base")

        # 6. Past `expires_on < today` fails `experimental-expiry` and is
        #    non-waivable via `Skip-pr-hygiene:`.
        past_exp = (today - datetime.timedelta(days=1)).isoformat()
        self.write(
            "experimental/live/EXPERIMENT.toml",
            base_exp_toml + f'expires_on = "{past_exp}"\n',
        )
        self.commit(
            "past expiry\n\n"
            "Skip-pr-hygiene: experimental-expiry -- attempt bypass\n"
        )
        r_past, _ = cph.check(cph.Git(self.repo), "exp_base", "HEAD")
        self.assertTrue(
            any(
                f.check == "experimental-expiry" and "in the past" in f.message
                for f in r_past.findings
            ),
            r_past.findings,
        )
        self.assertTrue(
            any(
                f.check == "skip-pr-hygiene"
                and "experimental-expiry" in f.message
                for f in r_past.findings
            ),
            r_past.findings,
        )
        git(self.repo, "reset", "--hard", "exp_base")

        # 7. Adding >80 files under `experimental/` fails `experimental-size`
        #    and is non-waivable via `Skip-pr-hygiene:`.
        for i in range(81):
            self.write(f"experimental/big/f{i:03d}.txt", f"{hdr}line {i}\n")
        self.commit(
            "add 81 experimental files\n\n"
            "Skip-pr-hygiene: experimental-size -- attempt file cap bypass\n"
        )
        r_big, _ = cph.check(cph.Git(self.repo), "exp_base", "HEAD")
        self.assertTrue(
            any(f.check == "experimental-size" for f in r_big.findings),
            r_big.findings,
        )
        self.assertTrue(
            any(
                f.check == "skip-pr-hygiene"
                and "experimental-size" in f.message
                for f in r_big.findings
            ),
            r_big.findings,
        )
        git(self.repo, "reset", "--hard", "exp_base")

        # 8. Adding >5,000 lines under `experimental/` fails
        #    `experimental-size` and is non-waivable via `Skip-pr-hygiene:`.
        self.write(
            "experimental/huge/big.txt",
            hdr + "".join(f"line {i}\n" for i in range(5001)),
        )
        self.commit(
            "add 5001 experimental lines\n\n"
            "Skip-pr-hygiene: experimental-size -- attempt line cap bypass\n"
        )
        r_lines, _ = cph.check(cph.Git(self.repo), "exp_base", "HEAD")
        self.assertTrue(
            any(
                f.check == "experimental-size" and "5000-line" in f.message
                for f in r_lines.findings
            ),
            r_lines.findings,
        )
        self.assertTrue(
            any(
                f.check == "skip-pr-hygiene"
                and "experimental-size" in f.message
                for f in r_lines.findings
            ),
            r_lines.findings,
        )
        self.assertNotIn("experimental-size", cph.WAIVABLE_CHECKS)
        self.assertNotIn("experimental-expiry", cph.WAIVABLE_CHECKS)
