# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Hermetic unit tests for standalone fast-check runner and checkers.

Placed at top-level `ci/test_fast_checks.py` so `unittest discover -s ci -p
'test_*.py'` discovers and runs every regression test in CI without turning the
non-required live fast-check workflow into a required `ci-core` check.
"""

from __future__ import annotations

import hashlib
import pathlib
import sys
import tempfile
import unittest

CI_DIR = pathlib.Path(__file__).resolve().parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import check_fast_docs_path_sync as docs_chk  # noqa: E402
import check_fast_manifest_hygiene as man_chk  # noqa: E402
import run_fast_checks as rfc  # noqa: E402


class TestFastChecks(unittest.TestCase):
    def test_invalid_configs_and_malformed_toml_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)

            # Misnamed [[check]] table
            cfg_typo = root / "typo.toml"
            cfg_typo.write_text('[[check]]\nid = "typo"\ncommand = ["true"]\n')
            rc, rep = rfc.run_suite(root, cfg_typo)
            self.assertEqual(rc, 2)
            self.assertTrue(rep.get("config_errors"))

            # Unknown per-check key typo (budget_secs) and bool budget
            cfg_bad_key = root / "bad_key.toml"
            cfg_bad_key.write_text(
                '[suite]\ntotal_budget_sec = true\n'
                '[[checks]]\nid = "x"\ncommand = ["true"]\nbudget_secs = 5\n'
            )
            rc2, rep2 = rfc.run_suite(root, cfg_bad_key)
            self.assertEqual(rc2, 2)
            self.assertTrue(any("budget_secs" in e for e in rep2["config_errors"]), rep2)
            self.assertTrue(any("total_budget_sec" in e for e in rep2["config_errors"]), rep2)

            # Malformed TOML returns rc 2 cleanly
            cfg_mal = root / "malformed.toml"
            cfg_mal.write_text("[[checks]\nid = \n")
            rc3, rep3 = rfc.run_suite(root, cfg_mal)
            self.assertEqual(rc3, 2)
            self.assertTrue(rep3.get("config_errors"))

    def test_runner_passing_failing_and_timeout_paths(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)

            # Passing check
            cfg_ok = root / "ok.toml"
            cfg_ok.write_text(
                '[suite]\ntotal_budget_sec = 60\n'
                '[[checks]]\nid = "ok"\ncommand = ["python3", "-c", "print(1)"]\nbudget_sec = 5\n'
            )
            rc, rep = rfc.run_suite(root, cfg_ok)
            self.assertEqual(rc, 0, rep)
            self.assertFalse(rep["total_over_budget"])

            # Failing check propagates rc=1 overall and per-check exit code 3
            cfg_fail = root / "fail.toml"
            cfg_fail.write_text(
                '[[checks]]\nid = "bad"\n'
                'command = ["python3", "-c", "import sys; sys.exit(3)"]\nbudget_sec = 5\n'
            )
            rc_f, rep_f = rfc.run_suite(root, cfg_fail)
            self.assertEqual(rc_f, 1)
            self.assertEqual(rep_f["checks"][0]["rc"], 3)

            # Timeout path records rc=124 and timed_out=True
            cfg_to = root / "timeout.toml"
            cfg_to.write_text(
                '[[checks]]\nid = "hang"\n'
                'command = ["python3", "-c", "import time; time.sleep(5)"]\nbudget_sec = 0.05\n'
            )
            rc_t, rep_t = rfc.run_suite(root, cfg_to, min_timeout_sec=0.1)
            self.assertEqual(rc_t, 1)
            self.assertEqual(rep_t["checks"][0]["rc"], 124)
            self.assertTrue(rep_t["checks"][0]["timed_out"])

            # Missing executable records rc=127 and continues remaining checks
            cfg_enoent = root / "enoent.toml"
            cfg_enoent.write_text(
                '[[checks]]\nid = "missing_bin"\n'
                'command = ["/nonexistent_anneal_fast_check_binary_xyz"]\nbudget_sec = 5\n'
                '[[checks]]\nid = "after_missing"\n'
                'command = ["python3", "-c", "print(2)"]\nbudget_sec = 5\n'
            )
            rc_e, rep_e = rfc.run_suite(root, cfg_enoent)
            self.assertEqual(rc_e, 1)
            self.assertEqual(len(rep_e["checks"]), 2)
            self.assertEqual(rep_e["checks"][0]["rc"], 127)
            self.assertIn("failed to spawn", rep_e["checks"][0]["stderr"])
            self.assertEqual(rep_e["checks"][1]["rc"], 0)

    def test_manifest_hygiene_validates_workflow_pins_and_bundle_sha256(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "ci").mkdir(parents=True)
            (root / "ci" / "checks.toml").write_text(
                '[[checks]]\nid = "a"\ncommand = ["true"]\n'
                '[images.base]\ndockerfile = "ci/Dockerfile.missing"\n'
            )
            wf = root / ".github" / "workflows" / "bad.yml"
            wf.parent.mkdir(parents=True)
            wf.write_text(
                "name: Bad\non: pull_request\npermissions: {}\njobs:\n  j:\n"
                "    steps:\n      - uses: actions/checkout@v4\n"
            )
            mod = root / "theory" / "Anneal" / "Foo.lean"
            mod.parent.mkdir(parents=True)
            mod.write_text("-- demo\n")
            good_sha = hashlib.sha256(mod.read_bytes()).hexdigest()
            (root / "theory" / "bundle-manifest.json").write_text(
                f'{{"schema_version": 2, "modules": [{{"path": "theory/Anneal/Foo.lean", "sha256": "{good_sha}"}}]}}\n'
            )
            errs = man_chk.check_repo(root)
            self.assertTrue(any("unpinned workflow action" in e for e in errs), errs)
            self.assertTrue(any("dockerfile missing" in e for e in errs), errs)
            self.assertTrue(any("unexpected keys" in e and "sha256" in e for e in errs), errs)

            # Malformed manifest shapes and path traversal report errors instead
            # of raising.
            (root / "theory" / "bundle-manifest.json").write_text('["not-an-object"]\n')
            errs_bad_root = man_chk.check_repo(root)
            self.assertTrue(any("root must be a JSON object" in e for e in errs_bad_root), errs_bad_root)

            (root / "theory" / "bundle-manifest.json").write_text(
                '{"schema_version": 2, "modules": ["bad-entry", {"path": "../escape.lean"}, '
                '{"path": "/etc/hosts"}]}\n'
            )
            errs_bad_mod = man_chk.check_repo(root)
            self.assertTrue(any("modules[0] must be a JSON object" in e for e in errs_bad_mod), errs_bad_mod)
            self.assertTrue(any("../escape.lean" in e for e in errs_bad_mod), errs_bad_mod)
            self.assertTrue(any("/etc/hosts" in e for e in errs_bad_mod), errs_bad_mod)

    def test_manifest_hygiene_yaml_actions_pr_perms_and_fail_closed_empty(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "ci").mkdir(parents=True)
            # Empty checks array and non-string paths fail closed.
            (root / "ci" / "checks.toml").write_text(
                'checks = []\n'
                '[tcb.caller]\ncaller_workflows = ["", 42]\n'
                '[images.bad]\ndockerfile = ""\n'
                '[pins.bad]\npath = 123\n'
            )
            # Empty bundle-manifest fails closed, as do normalized duplicates.
            (root / "theory").mkdir(parents=True)
            (root / "theory" / "bundle-manifest.json").write_text("{}\n")
            errs_empty = man_chk.check_repo(root)
            self.assertTrue(any("non-empty `checks` array" in e for e in errs_empty), errs_empty)
            self.assertTrue(any("caller_workflows[0]" in e for e in errs_empty), errs_empty)
            self.assertTrue(any("image `bad` dockerfile" in e for e in errs_empty), errs_empty)
            self.assertTrue(any("pin `bad` path" in e for e in errs_empty), errs_empty)
            self.assertTrue(any("non-empty `modules` array" in e for e in errs_empty), errs_empty)

            mod = root / "theory" / "Anneal" / "Foo.lean"
            mod.parent.mkdir(parents=True)
            mod.write_text("-- demo\n")
            (root / "ci" / "checks.toml").write_text('[[checks]]\nid = "a"\ncommand = ["true"]\n')
            (root / "theory" / "bundle-manifest.json").write_text(
                '{"schema_version": 2, "modules": ['
                '{"path": "theory/Anneal/Foo.lean"}, '
                '{"path": "./theory/Anneal/Foo.lean"}]}\n'
            )
            errs_dup = man_chk.check_repo(root)
            self.assertTrue(any("duplicate module path: theory/Anneal/Foo.lean" in e for e in errs_dup), errs_dup)

            # Workflow YAML parsing: heredoc `uses:` is NOT flagged; flow/quoted
            # `uses:`, unpinned `docker://`, excess PR perms, and unpinned
            # composite action `uses:` ARE flagged.
            (root / "theory" / "bundle-manifest.json").write_text(
                '{"schema_version": 2, "modules": [{"path": "theory/Anneal/Foo.lean"}]}\n'
            )
            cand_mod = root / "trusted" / "lean" / "Trusted" / "MirAst.lean"
            cand_mod.parent.mkdir(parents=True, exist_ok=True)
            cand_mod.write_text("-- anneal-trust-tier: candidate:mir_ast\n")
            (root / "trusted" / "lean" / "candidate-manifest.json").write_text(
                '{"schema_version": 1, "modules": ["trusted/lean/Trusted/MirAst.lean"]}\n'
            )
            wf_ok = root / ".github" / "workflows" / "heredoc_ok.yml"
            wf_ok.parent.mkdir(parents=True)
            wf_ok.write_text(
                "name: Ok\non: pull_request\npermissions: {}\njobs:\n  j:\n"
                "    permissions:\n      contents: read\n    steps:\n"
                "      - name: Print example\n        run: |\n"
                "          cat <<'EOF'\n"
                "          - uses: actions/checkout@v4\n"
                "          EOF\n"
            )
            self.assertEqual(man_chk.check_repo(root), [])

            wf_bad = root / ".github" / "workflows" / "bad_yaml.yml"
            wf_bad.write_text(
                "name: Bad\non: pull_request\npermissions:\n  contents: write\njobs:\n  j:\n"
                "    permissions:\n      contents: read\n      issues: read\n    steps:\n"
                '      - "uses": actions/checkout@v4\n'
                "      - { uses: actions/setup-python@v5 }\n"
                "      - uses: docker://alpine:latest\n"
            )
            act_bad = root / ".github" / "actions" / "my-act" / "action.yml"
            act_bad.parent.mkdir(parents=True)
            act_bad.write_text(
                "name: Act\nruns:\n  using: composite\n  steps:\n"
                "    - uses: actions/download-artifact@v4\n"
            )
            errs_wf = man_chk.check_repo(root)
            self.assertTrue(any("top-level `permissions: {}`" in e for e in errs_wf), errs_wf)
            self.assertTrue(any("exceeds allowed least-privilege" in e for e in errs_wf), errs_wf)
            self.assertTrue(any("actions/checkout@v4" in e for e in errs_wf), errs_wf)
            self.assertTrue(any("actions/setup-python@v5" in e for e in errs_wf), errs_wf)
            self.assertTrue(any("unpinned docker action" in e for e in errs_wf), errs_wf)
            self.assertTrue(any("action.yml" in e and "download-artifact@v4" in e for e in errs_wf), errs_wf)

            # Restricted events (merge_group, workflow_run, issue_comment,
            # pull_request_review) enforce least privilege while explicit `none`
            # permissions are admitted.
            wf_bad.unlink()
            act_bad.unlink()
            wf_none = root / ".github" / "workflows" / "none_ok.yml"
            wf_none.write_text(
                "name: NoneOk\non: pull_request_review\npermissions: {}\njobs:\n  j:\n"
                "    permissions:\n      contents: read\n      issues: none\n    steps:\n"
                "      - run: echo ok\n"
            )
            self.assertEqual(man_chk.check_repo(root), [])

            wf_mg = root / ".github" / "workflows" / "mg_bad.yml"
            wf_mg.write_text(
                "name: MgBad\non: [merge_group, issue_comment]\npermissions: {}\njobs:\n  j:\n"
                "    permissions:\n      contents: write\n    steps:\n      - run: echo bad\n"
            )
            errs_mg = man_chk.check_repo(root)
            self.assertTrue(any("exceeds allowed least-privilege" in e for e in errs_mg), errs_mg)
            wf_mg.unlink()

            # Nested composite actions and repo-local actions outside
            # `.github/actions/*/` are audited recursively.
            nested_act = root / ".github" / "actions" / "group" / "sub" / "action.yml"
            nested_act.parent.mkdir(parents=True)
            nested_act.write_text(
                "name: Nested\nruns:\n  using: composite\n  steps:\n"
                "    - uses: actions/checkout@v4\n"
            )
            local_act = root / "ci" / "local-act" / "action.yml"
            local_act.parent.mkdir(parents=True)
            local_act.write_text("name: Local\nruns:\n  using: docker\n  image: docker://alpine:latest\n")
            wf_local = root / ".github" / "workflows" / "local_ref.yml"
            wf_local.write_text(
                "name: LocalRef\non: workflow_dispatch\npermissions: {}\njobs:\n  j:\n    steps:\n"
                "      - uses: ./ci/local-act\n"
            )
            errs_rec = man_chk.check_repo(root)
            self.assertTrue(any("group/sub/action.yml" in e and "checkout@v4" in e for e in errs_rec), errs_rec)
            self.assertTrue(any("ci/local-act/action.yml" in e and "unpinned docker" in e for e in errs_rec), errs_rec)

            # Missing bundle-manifest.json, bad candidate-manifest.json, and
            # blank commands fail closed.
            (root / "theory" / "bundle-manifest.json").unlink()
            (root / "trusted" / "lean" / "candidate-manifest.json").write_text(
                '{"schema_version": 1, "modules": ["trusted/lean/Trusted/Vetted/X.lean", '
                '"trusted/lean/Trusted/MirAst.lean", "trusted/lean/Trusted/MirAst.lean"]}\n'
            )
            (root / "ci" / "checks.toml").write_text('[[checks]]\nid = "blank"\ncommand = ["  "]\n')
            errs_miss = man_chk.check_repo(root)
            self.assertTrue(any("missing theory/bundle-manifest.json" in e for e in errs_miss), errs_miss)
            self.assertTrue(any("invalid candidate path" in e for e in errs_miss), errs_miss)
            self.assertTrue(any("duplicate module path: trusted/lean/Trusted/MirAst.lean" in e for e in errs_miss), errs_miss)
            self.assertTrue(any("check `blank` missing non-empty command" in e for e in errs_miss), errs_miss)

            (root / "trusted" / "lean" / "candidate-manifest.json").unlink()
            errs_no_cm = man_chk.check_repo(root)
            self.assertTrue(any("missing or non-regular trusted/lean/candidate-manifest.json" in e for e in errs_no_cm), errs_no_cm)

    def test_docs_link_checker_html_comments_unmatched_backticks_and_pre(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "docs").mkdir(parents=True)
            (root / "docs" / "edge.md").write_text(
                # Backtick-quoted HTML comments must NOT swallow middle link.
                "Between `<!-- foo:begin -->` and [BROKEN1](missing1.md) and `<!-- foo:end -->`.\n\n"
                # Single backtick-quoted comment must NOT break later code.
                "Marker `<!-- anneal:v1 -->` then `[ignored](missing_ok.md)`.\n\n"
                # Unmatched literal backtick run must NOT abort later spans.
                "Stray `` double-tick then `[also_ignored](missing_ok2.md)` and [BROKEN2](missing2.md).\n\n"
                # Unclosed `<!--` inside fence must NOT corrupt closing fence.
                "```html\n<!-- unclosed inside fence\n```\n"
                "After fence [BROKEN3](missing3.md) and <!-- closed -->.\n\n"
                # Indented code after ATX heading and <pre> block are ignored.
                "# Heading\n"
                "    indented code [ignored_after_heading](missing_ok3.md)\n\n"
                "<pre>\n"
                "[ignored_in_pre](missing_ok4.md)\n"
                "</pre>\n\n"
                # Ref-defs inside multi-line comments or code spans are ignored.
                "Intro <!-- comment\n[ref1]: missing_in_comment.md\n--> tail.\n\n"
                "Code `span\n[ref2]: missing_in_code.md\nend` tail.\n\n"
                # Tab-indented <pre> and short comments `<!-->`/`<!--->` must
                # NOT swallow later broken links.
                "\t<pre>\n\n"
                "After tab pre [BROKEN4](missing4.md).\n\n"
                "<!-->\n"
                "<!--->\n"
                "After short comments [BROKEN5](missing5.md).\n"
            )
            errs = docs_chk.check_docs_links(root)
            self.assertEqual(len(errs), 5, errs)
            self.assertTrue(any("missing1.md" in e for e in errs), errs)
            self.assertTrue(any("missing2.md" in e for e in errs), errs)
            self.assertTrue(any("missing3.md" in e for e in errs), errs)
            self.assertTrue(any("missing4.md" in e for e in errs), errs)
            self.assertTrue(any("missing5.md" in e for e in errs), errs)

    def test_stale_post_split_anneal_paths_and_sanctioned_exemptions(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "docs").mkdir(parents=True)
            (root / "skills" / "source-control").mkdir(parents=True)
            (root / "ci").mkdir(parents=True)
            (root / "theory").mkdir(parents=True)

            # Live cleaned surfaces reject stale monorepo paths and bare
            # `anneal/` directories, including slash-preceded unpinned links.
            (root / "docs" / "guide.md").write_text(
                "Run from `anneal/` or inspect `anneal/theory/bundle-manifest.json` or `anneal/**`.\n"
                "Catch `https://github.com/google/zerocopy/blob/main/anneal/docs/alpha.md`, "
                "`https://github.com/google/zerocopy/tree/main/anneal`, and `zerocopy/anneal/trusted/`.\n"
                "Allow installed `share/anneal/theory/bundle-manifest.json`, "
                "`~/.cache/anneal/x`, `${XDG_CACHE_HOME}/anneal/`, `$XDG_CACHE_HOME/anneal/`, "
                "`https://google.github.io/anneal/`, `https://github.com/google/anneal/issues/1`, "
                "`https://github.com/google/zerocopy/blob/anneal-v0.2.0/anneal/docs/alpha.md`, and "
                "`https://github.com/google/zerocopy/tree/ec75fb464cda7b18581faa83a6a82d0dfdf422d9/anneal/v1`.\n"
                "Also allow `anneal/records.jsonl` benchmark artifacts.\n",
                encoding="utf-8",
            )
            (root / "docs" / "workspace-composition.md").write_text(
                "├── anneal/\n"
                "├── anneal/docs/\n",
                encoding="utf-8",
            )
            (root / "skills" / "source-control" / "SKILL.md").write_text(
                'Strip `.removeprefix("anneal/")` cleanly, never `anneal/AGENTS.md`.\n',
                encoding="utf-8",
            )
            (root / "ci" / "anneal-lean-run").write_text(
                "# see `anneal/skills/proof-scaling/SKILL.md`\n",
                encoding="utf-8",
            )

            errs = docs_chk.check_post_split_stale_paths(root)
            self.assertEqual(len(errs), 9, errs)
            self.assertEqual(sum(1 for e in errs if "`anneal/**`" in e), 1, errs)
            self.assertTrue(any("docs/guide.md:1:" in e and "stale-bare-dir" in e for e in errs), errs)
            self.assertTrue(any("docs/guide.md:1:" in e and "anneal/theory/" in e for e in errs), errs)
            self.assertTrue(any("docs/guide.md:1:" in e and "anneal/**" in e for e in errs), errs)
            self.assertTrue(any("docs/guide.md:2:" in e and "anneal/docs/" in e for e in errs), errs)
            self.assertTrue(any("docs/guide.md:2:" in e and "tree/main/anneal`" in e for e in errs), errs)
            self.assertTrue(any("docs/guide.md:2:" in e and "anneal/trusted/" in e for e in errs), errs)
            self.assertTrue(any("docs/workspace-composition.md:2:" in e and "anneal/docs/" in e for e in errs), errs)
            self.assertTrue(any("skills/source-control/SKILL.md:1:" in e and "anneal/AGENTS.md" in e for e in errs), errs)
            self.assertTrue(any("ci/anneal-lean-run:1:" in e and "anneal/skills/" in e for e in errs), errs)
            self.assertFalse(
                any(
                    tok in e
                    for e in errs
                    for tok in (
                        "share/anneal",
                        ".cache/anneal",
                        "$XDG_CACHE_HOME",
                        "XDG_CACHE_HOME",
                        "google.github.io/anneal",
                        "google/anneal/issues",
                        "anneal-v0.2.0",
                        "ec75fb464cda7b18581faa83a6a82d0dfdf422d9",
                        "records.jsonl",
                        "removeprefix",
                        "workspace-composition.md:1:",
                    )
                ),
                errs,
            )

    def test_runner_handles_non_utf8_sys_executable_and_grandchild_timeout(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            cfg = root / "nonutf8.toml"
            cfg.write_text(
                '[[checks]]\nid = "binout"\n'
                'command = ["python3", "-c", "import sys; sys.stdout.buffer.write(bytes([255, 254, 10]))"]\n'
                'budget_sec = 5\n'
            )
            rc, rep = rfc.run_suite(root, cfg)
            self.assertEqual(rc, 0, rep)
            self.assertIn("\ufffd", rep["checks"][0]["stdout"])
            self.assertEqual(rfc._resolve_command(["python3", "-V"])[0], sys.executable)

            # Grandchild holding stdout open is reaped via process-group kill.
            cfg_gc = root / "grandchild.toml"
            cfg_gc.write_text(
                '[[checks]]\nid = "gc"\n'
                'command = ["python3", "-c", "import subprocess, time; '
                'subprocess.Popen([\'sleep\', \'30\']); time.sleep(30)"]\n'
                'budget_sec = 0.05\n'
            )
            rc_gc, rep_gc = rfc.run_suite(root, cfg_gc, min_timeout_sec=0.15)
            self.assertEqual(rc_gc, 1)
            self.assertEqual(rep_gc["checks"][0]["rc"], 124)
            self.assertTrue(rep_gc["checks"][0]["timed_out"])
            self.assertLess(rep_gc["checks"][0]["wall_s"], 3.0)

    def test_docs_link_checker_handles_fences_schemes_comments_and_refs(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            (root / "docs").mkdir(parents=True)
            (root / "docs" / "a(b).md").write_text("# ok\n")
            (root / "docs" / "my file.md").write_text("# ok\n")
            (root / "docs" / "guide.md").write_text(
                "Inline `[not a link](missing_inline.md)` is ignored.\n"
                "<!-- HTML comment [ignored](missing_comment.md) -->\n\n"
                "    Indented code after blank line [ignored](missing_indented.md)\n\n"
                "- List item with continuation:\n"
                "    broken [list continuation](missing_list_cont.md).\n\n"
                "    ```text\n"
                "    code line 1\n\n"
                "    see [ignored in list fence](missing_list_fence.md)\n"
                "    ```\n\n"
                "Wrapped [multiline\n"
                "  link](missing_multiline.md) is checked.\n\n"
                "Code-text link [`missing_code.md`](missing_code.md) is checked.\n\n"
                "[^1]: Footnote text with valid [ok](a(b).md) and no false ref-def error.\n"
                "````markdown\n"
                "```rust\n"
                "[nested fence ignored](missing_nested.md)\n"
                "```\n"
                "````\n"
                "Schemes: [a](vscode://x) [b](//cdn.example.com/x) [c](tel:123)\n"
                "Valid [parens](a(b).md 'single title') and [nested [x]](my%20file.md (p)).\n"
                "Broken [missing](does_not_exist.md).\n"
                "[refbad]: missing_ref.md\n"
            )
            errs = docs_chk.check_docs_links(root)
            self.assertEqual(len(errs), 5, errs)
            self.assertTrue(any("missing_list_cont.md" in e for e in errs), errs)
            self.assertTrue(any("missing_multiline.md" in e for e in errs), errs)
            self.assertTrue(any("missing_code.md" in e for e in errs), errs)
            self.assertTrue(any("does_not_exist.md" in e for e in errs), errs)
            self.assertTrue(any("missing_ref.md" in e for e in errs), errs)

    def test_manifest_hygiene_binds_elevated_ceilings_to_triggers_and_guards_symlinks(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td, tempfile.TemporaryDirectory() as ext_td:
            root = pathlib.Path(td)
            ext = pathlib.Path(ext_td)
            (root / "ci").mkdir(parents=True)
            (root / "ci" / "checks.toml").write_text('[[checks]]\nid = "a"\ncommand = ["true"]\n')
            mod = root / "theory" / "Anneal" / "Foo.lean"
            mod.parent.mkdir(parents=True)
            mod.write_text("-- demo\n")
            (root / "theory" / "bundle-manifest.json").write_text(
                '{"schema_version": 2, "modules": [{"path": "theory/Anneal/Foo.lean"}]}\n'
            )
            (root / "trusted" / "lean").mkdir(parents=True)
            (root / "trusted" / "lean" / "candidate-manifest.json").write_text(
                '{"schema_version": 1, "modules": []}\n'
            )
            wf_dir = root / ".github" / "workflows"
            wf_dir.mkdir(parents=True)

            # 1. docs.yml passes under workflow_run of trusted workflows
            # (branches: [main]), fails under pull_request_target, unpinned
            # branches, or PR-chained upstream workflow_run sources.
            docs_wf = wf_dir / "docs.yml"
            docs_wf.write_text(
                'name: Docs\non:\n  workflow_run:\n    workflows: ["CI (Trusted)"]\n'
                "    branches: [main]\npermissions: {}\njobs:\n  deploy:\n"
                "    permissions:\n      contents: read\n      pages: write\n"
                "      id-token: write\n    steps:\n      - run: echo ok\n"
            )
            self.assertEqual(man_chk.check_repo(root), [])

            docs_wf.write_text(
                'name: Docs\non:\n  workflow_run:\n    workflows: ["Anneal PR Hygiene"]\n'
                "    branches: [main]\npermissions: {}\njobs:\n  deploy:\n"
                "    permissions:\n      contents: read\n      pages: write\n"
                "      id-token: write\n    steps:\n      - run: echo bad\n"
            )
            errs_wr_src = man_chk.check_repo(root)
            self.assertTrue(any("pages: write" in e for e in errs_wr_src), errs_wr_src)
            self.assertTrue(any("id-token: write" in e for e in errs_wr_src), errs_wr_src)

            docs_wf.write_text(
                "name: Docs\non: pull_request_target\npermissions: {}\njobs:\n  deploy:\n"
                "    permissions:\n      contents: read\n      pages: write\n"
                "      id-token: write\n    steps:\n      - run: echo bad\n"
            )
            errs_prt = man_chk.check_repo(root)
            self.assertTrue(any("pages: write" in e for e in errs_prt), errs_prt)
            self.assertTrue(any("id-token: write" in e for e in errs_prt), errs_prt)

            docs_wf.write_text(
                'name: Docs\non:\n  workflow_run:\n    workflows: ["CI (Trusted)"]\n'
                "    branches: [main, feat]\npermissions: {}\njobs:\n  deploy:\n"
                "    permissions:\n      contents: read\n      pages: write\n"
                "    steps:\n      - run: echo bad\n"
            )
            errs_br = man_chk.check_repo(root)
            self.assertTrue(any("pages: write" in e for e in errs_br), errs_br)
            docs_wf.unlink()

            # 1b. ci-review-rerun.yml binds actions: write to CI Review Signal.
            rerun_wf = wf_dir / "ci-review-rerun.yml"
            rerun_wf.write_text(
                'name: Rerun\non:\n  workflow_run:\n    workflows: ["CI Review Signal"]\n'
                "permissions: {}\njobs:\n  rerun:\n    permissions:\n"
                "      actions: write\n      contents: read\n      pull-requests: read\n"
                "    steps:\n      - run: echo ok\n"
            )
            self.assertEqual(man_chk.check_repo(root), [])

            rerun_wf.write_text(
                'name: Rerun\non:\n  workflow_run:\n    workflows: ["Anneal PR Hygiene"]\n'
                "permissions: {}\njobs:\n  rerun:\n    permissions:\n"
                "      actions: write\n      contents: read\n    steps:\n      - run: echo bad\n"
            )
            errs_rr = man_chk.check_repo(root)
            self.assertTrue(any("actions: write" in e for e in errs_rr), errs_rr)
            rerun_wf.unlink()

            # 2. ci-core-trusted.yml passes under merge_group + push(main),
            # fails under pull_request_target or push with tags.
            trusted_wf = wf_dir / "ci-core-trusted.yml"
            trusted_wf.write_text(
                "name: Trusted\non:\n  merge_group:\n  push:\n    branches: [main]\n"
                "permissions: {}\njobs:\n  ci-core:\n    permissions:\n"
                "      contents: read\n      packages: write\n      id-token: write\n"
                "    steps:\n      - run: echo ok\n"
            )
            self.assertEqual(man_chk.check_repo(root), [])

            trusted_wf.write_text(
                "name: Trusted\non:\n  merge_group:\n  push:\n    branches: [main]\n"
                "    tags: ['v*']\npermissions: {}\njobs:\n  ci-core:\n    permissions:\n"
                "      contents: read\n      packages: write\n      id-token: write\n"
                "    steps:\n      - run: echo bad\n"
            )
            errs_tag = man_chk.check_repo(root)
            self.assertTrue(any("packages: write" in e for e in errs_tag), errs_tag)
            self.assertTrue(any("id-token: write" in e for e in errs_tag), errs_tag)

            trusted_wf.write_text(
                "name: Trusted\non: pull_request_target\npermissions: {}\njobs:\n"
                "  ci-core:\n    permissions:\n      contents: read\n"
                "      packages: write\n      id-token: write\n"
                "    steps:\n      - run: echo bad\n"
            )
            errs_tr = man_chk.check_repo(root)
            self.assertTrue(any("packages: write" in e for e in errs_tr), errs_tr)
            self.assertTrue(any("id-token: write" in e for e in errs_tr), errs_tr)
            trusted_wf.unlink()

            # 2b. Empty caller_workflows array fails closed.
            (root / "ci" / "checks.toml").write_text(
                '[[checks]]\nid = "a"\ncommand = ["true"]\n'
                "[tcb.caller]\ncaller_workflows = []\n"
            )
            errs_cw = man_chk.check_repo(root)
            self.assertTrue(any("caller_workflows" in e and "non-empty" in e for e in errs_cw), errs_cw)
            (root / "ci" / "checks.toml").write_text('[[checks]]\nid = "a"\ncommand = ["true"]\n')

            # 3. ci-review-signal.yml enforces empty `{}` job scope.
            sig_wf = wf_dir / "ci-review-signal.yml"
            sig_wf.write_text(
                "name: Signal\non: pull_request_review\npermissions: {}\njobs:\n"
                "  signal:\n    permissions:\n      contents: read\n"
                "    steps:\n      - run: echo bad\n"
            )
            errs_sig = man_chk.check_repo(root)
            self.assertTrue(any("contents: read" in e for e in errs_sig), errs_sig)
            sig_wf.unlink()

            # 3b. anneal-pr-hygiene.yml may read pull requests only on its
            # own triggers.
            hyg_wf = wf_dir / "anneal-pr-hygiene.yml"

            def write_hygiene(on: str, prs: str) -> None:
                hyg_wf.write_text(
                    f"name: Hygiene\non: {on}\npermissions: {{}}\njobs:\n"
                    "  pr-hygiene:\n    permissions:\n      contents: read\n"
                    f"      pull-requests: {prs}\n"
                    "    steps:\n      - run: echo ok\n"
                )

            write_hygiene("[pull_request, merge_group]", "read")
            self.assertEqual(man_chk.check_repo(root), [])
            for on, prs in (("[pull_request, merge_group]", "write"),
                            ("[pull_request, pull_request_review]", "read"),
                            ("pull_request_target", "read")):
                write_hygiene(on, prs)
                errs_hyg = man_chk.check_repo(root)
                self.assertTrue(
                    any(f"pull-requests: {prs}" in e for e in errs_hyg),
                    (on, prs, errs_hyg))
            hyg_wf.unlink()

            # 4. Escaping symlinks under workflows/ or actions/ report errors
            # rather than raising ValueError.
            ext_wf = ext / "outside.yml"
            ext_wf.write_text("name: Out\non: push\npermissions: {}\n")
            (wf_dir / "escape.yml").symlink_to(ext_wf)
            act_dir = root / ".github" / "actions" / "esc"
            act_dir.mkdir(parents=True)
            (act_dir / "action.yml").symlink_to(ext_wf)
            errs_sym = man_chk.check_repo(root)
            self.assertTrue(any("workflow symlink escapes" in e for e in errs_sym), errs_sym)
            self.assertTrue(any("action symlink escapes" in e for e in errs_sym), errs_sym)


if __name__ == "__main__":
    unittest.main()
