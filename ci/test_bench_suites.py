#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Schema, Zone-2 sanitizer, smoke adapter, and scaffolding tests."""

from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest

_CI_DIR = Path(__file__).resolve().parent
_REPO_ROOT = _CI_DIR.parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import bench_scaffold  # noqa: E402
import check_fast_manifest_hygiene as cfm  # noqa: E402
import perf_tracking  # noqa: E402

# Suites with generated `exec:ci/bench/adapters/<suite>.py` smoke adapters.
SCAFFOLDED_SUITES: tuple[str, ...] = (
    "mir_eval_probes",
)


class BenchSuitesAndScaffoldTests(unittest.TestCase):
    def test_repo_bench_integrity_passes(self) -> None:
        self.assertEqual(cfm.check_bench_integrity(_REPO_ROOT), [])

    def test_scaffolded_smoke_adapters_collect_and_pass_zone2(self) -> None:
        suites_cfg = perf_tracking.load_suites_manifest(
            _REPO_ROOT / "ci" / "bench" / "suites.toml"
        )
        for sid in SCAFFOLDED_SUITES:
            sdef = suites_cfg["suites"].get(sid)
            self.assertIsNotNone(sdef, f"missing suite `{sid}`")
            with tempfile.TemporaryDirectory() as td:
                td_path = Path(td)
                git_repo = td_path / "git_repo"
                git_repo.mkdir()
                (git_repo / "README.md").write_text("smoke\n", encoding="utf-8")
                for git_args in (
                    ["git", "init", "-q"],
                    ["git", "config", "user.name", "Test Author"],
                    ["git", "config", "user.email", "test@example.com"],
                    ["git", "add", "README.md"],
                    ["git", "commit", "-q", "-m", "smoke seed"],
                ):
                    subprocess.run(git_args, cwd=git_repo, check=True)
                preview_dir = td_path / "preview"
                cmd = [
                    sys.executable,
                    "-I",
                    "-B",
                    str(_REPO_ROOT / "ci" / "perf_tracking.py"),
                    "collect",
                    "--anneal-root",
                    str(_REPO_ROOT),
                    "--git-repo",
                    str(git_repo),
                    "--suite",
                    sid,
                    "--smoke",
                    "--render-preview",
                    str(preview_dir),
                ]
                run_env = None
                if sid == "mir_eval_probes":
                    candidates = [
                        _REPO_ROOT / "target" / "release" / "anneal-mir-eval",
                        _REPO_ROOT
                        / "tools"
                        / "anneal-mir-eval"
                        / "target"
                        / "release"
                        / "anneal-mir-eval",
                    ]
                    env_bin = os.environ.get("ANNEAL_MIR_EVAL_BIN", "").strip()
                    has_prebuilt = (env_bin and Path(env_bin).is_file()) or any(
                        c.is_file() and not c.is_symlink() for c in candidates
                    )
                    if not has_prebuilt:
                        # Exercise the real adapter + RSS/wall fallback + Zone-2
                        # sanitizer + dashboard compiler pipeline using a stub
                        # probe executable when no release binary is prebuilt.
                        stub = td_path / "anneal-mir-eval-stub"
                        stub.write_text(
                            "#!/usr/bin/env python3\nimport sys\nsys.exit(0)\n",
                            encoding="utf-8",
                        )
                        stub.chmod(stat.S_IRWXU)
                        run_env = os.environ.copy()
                        run_env["ANNEAL_MIR_EVAL_BIN"] = str(stub)
                res = subprocess.run(
                    cmd,
                    cwd=td_path,
                    env=run_env,
                    capture_output=True,
                    text=True,
                    timeout=30,
                    check=False,
                )
                self.assertEqual(
                    res.returncode,
                    0,
                    f"{sid} smoke failed:\n{res.stdout}\n{res.stderr}",
                )
                dash = preview_dir / "dashboard"
                self.assertTrue((dash / "manifest.json").is_file())
                self.assertTrue((dash / "index.html").is_file())

    def test_bench_scaffold_add_end_to_end_smoke(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "ci" / "bench" / "adapters").mkdir(parents=True)
            (root / "tools" / "sample_tool" / "src").mkdir(parents=True)
            (root / "tools" / "sample_tool" / "Cargo.toml").write_text(
                '[package]\nname = "sample"\nversion = "0.1.0"\n',
                encoding="utf-8",
            )
            (root / "tools" / "sample_tool" / "src" / "lib.rs").write_text(
                "pub fn f() -> u32 { 1 }\n", encoding="utf-8"
            )
            for p in (_REPO_ROOT / "ci").iterdir():
                if p.is_file() and p.suffix in (".py", ".toml"):
                    shutil.copy2(p, root / "ci" / p.name)
            shutil.copytree(
                _REPO_ROOT / "ci" / "bench" / "adapters",
                root / "ci" / "bench" / "adapters",
                dirs_exist_ok=True,
            )
            for rel in ("ci/bench/suites.toml", "ci/perf_budgets.json"):
                dst = root / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(_REPO_ROOT / rel, dst)

            (root / "ci" / "bench" / "coverage_map.toml").write_text(
                'schema = "anneal-bench-coverage-map/v1"\n'
                'exempt_globs = ["docs/**"]\n'
                '[[new_surface_rules]]\n'
                'id = "new_tool_or_crate"\n'
                'trigger_globs = ["tools/**/Cargo.toml"]\n'
                'event = "added"\n'
                '[[subsystem_rules]]\n'
                'id = "core"\n'
                'path_globs = ["tools/sample_tool/src/**"]\n'
                'covered_by_suites = ["verify_scalar"]\n'
                "trigger_on_new_source_module_loc = 450\n"
                "[unmapped_module_rule]\n"
                "enabled = true\n"
                'source_globs = ["**/src/**/*.rs"]\n'
                'exclude_globs = ["experimental/**"]\n',
                encoding="utf-8",
            )
            (root / "tools" / "new_pkg" / "src").mkdir(parents=True)
            (root / "tools" / "new_pkg" / "Cargo.toml").write_text(
                '[package]\nname = "new_pkg"\nversion = "0.1.0"\n',
                encoding="utf-8",
            )
            (root / "tools" / "new_pkg" / "src" / "lib.rs").write_text(
                "pub fn g() -> u32 { 2 }\n", encoding="utf-8"
            )
            (root / "trusted" / "cargo-anneal" / "src").mkdir(parents=True)
            (root / "trusted" / "cargo-anneal" / "src" / "cli.rs").write_text(
                "enum Command { Verify, }\n", encoding="utf-8"
            )
            for git_args in (
                ["git", "init", "-q"],
                ["git", "config", "user.name", "Test Author"],
                ["git", "config", "user.email", "test@example.com"],
                ["git", "add", "-A"],
                ["git", "commit", "-q", "-m", "init"],
            ):
                subprocess.run(git_args, cwd=root, check=True)

            # Empty cadence list fails closed before modifying manifests.
            with self.assertRaises(ValueError):
                bench_scaffold.scaffold_suite(
                    repo_root=root,
                    suite_id="empty_cadence_probe",
                    subsystem="backends_frontends",
                    cadences=[],
                    zone="z2-public",
                    adapter="exec",
                )
            with self.assertRaises(ValueError):
                bench_scaffold.main(
                    [
                        "add",
                        "empty_cadence_cli",
                        "--subsystem",
                        "backends_frontends",
                        "--cadence",
                        ",",
                        "--zone",
                        "z2-public",
                        "--adapter",
                        "exec",
                        "--repo-root",
                        str(root),
                    ]
                )

            # Failing integrity check rolls back all edits & new adapter file.
            orig_suites = (root / "ci" / "bench" / "suites.toml").read_text(encoding="utf-8")
            orig_cov = (root / "ci" / "bench" / "coverage_map.toml").read_text(encoding="utf-8")
            with self.assertRaises(RuntimeError):
                bench_scaffold.scaffold_suite(
                    repo_root=root,
                    suite_id="bad_glob_probe",
                    subsystem="backends_frontends",
                    cadences=["main"],
                    zone="z2-public",
                    adapter="exec",
                    path_globs=["tools/does_not_exist_dead_glob/src/**"],
                )
            self.assertEqual(
                (root / "ci" / "bench" / "suites.toml").read_text(encoding="utf-8"),
                orig_suites,
            )
            self.assertEqual(
                (root / "ci" / "bench" / "coverage_map.toml").read_text(encoding="utf-8"),
                orig_cov,
            )
            self.assertFalse(
                (root / "ci" / "bench" / "adapters" / "bad_glob_probe.py").exists()
            )

            bench_scaffold.scaffold_suite(
                repo_root=root,
                suite_id="new_pkg_probe",
                subsystem="backends_frontends",
                cadences=["main"],
                zone="z2-public",
                adapter="exec",
                path_globs=["tools/new_pkg/src/**"],
            )
            adapter_f = root / "ci" / "bench" / "adapters" / "new_pkg_probe.py"
            self.assertTrue(adapter_f.is_file())
            self.assertIn("run_measured_subprocess", adapter_f.read_text(encoding="utf-8"))
            self.assertIn(
                '"new_pkg_probe"',
                (root / "ci" / "test_bench_suites.py").read_text(encoding="utf-8"),
            )

            out_dir = root / "preview"
            res = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(root / "ci" / "perf_tracking.py"),
                    "collect",
                    "--suite",
                    "new_pkg_probe",
                    "--smoke",
                    "--render-preview",
                    str(out_dir),
                ],
                cwd=root,
                capture_output=True,
                text=True,
                timeout=30,
                check=False,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            parsed_rec = json.loads(res.stdout)
            self.assertEqual(parsed_rec["schema"], "anneal-perf-record/v2")
            self.assertIn("Compiled validated preview to", res.stderr)
            self.assertTrue((out_dir / "dashboard" / "manifest.json").is_file())
            self.assertTrue((out_dir / "dashboard" / "index.html").is_file())

            # External manual suites do NOT register into SCAFFOLDED_SUITES,
            # and CLI prints the manifest-hygiene verify hint, not collect.
            test_suites_file = root / "ci" / "test_bench_suites.py"
            orig_test_suites = test_suites_file.read_text(encoding="utf-8")
            import contextlib
            import io

            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc_manual = bench_scaffold.main(
                    [
                        "add",
                        "external_only_probe",
                        "--subsystem",
                        "backends_frontends",
                        "--cadence",
                        "main",
                        "--zone",
                        "z2-public",
                        "--adapter",
                        "manual:external",
                        "--repo-root",
                        str(root),
                    ]
                )
            self.assertEqual(rc_manual, 0)
            out_manual = buf.getvalue()
            self.assertIn("check_fast_manifest_hygiene.py --bench-only", out_manual)
            self.assertNotIn("perf_tracking.py collect", out_manual)
            self.assertEqual(
                test_suites_file.read_text(encoding="utf-8"), orig_test_suites
            )

            # A suite ID mentioned elsewhere in the file (e.g. a comment) is
            # still added inside the SCAFFOLDED_SUITES tuple.
            test_suites_file.write_text(
                orig_test_suites + '\n# Comment mentioning "comment_probe"\n',
                encoding="utf-8",
            )
            bench_scaffold.scaffold_suite(
                repo_root=root,
                suite_id="comment_probe",
                subsystem="backends_frontends",
                cadences=["main"],
                zone="z2-public",
                adapter="exec",
            )
            updated_ts = test_suites_file.read_text(encoding="utf-8")
            m_start = updated_ts.index("SCAFFOLDED_SUITES: tuple[str, ...] = (")
            m_end = updated_ts.index(")", m_start)
            self.assertIn('"comment_probe"', updated_ts[m_start:m_end])

            # A freshly created, untracked (not yet `git add`-ed) crate can be
            # scaffolded without a spurious dead-glob rollback.
            (root / "tools" / "untracked_pkg" / "src").mkdir(parents=True)
            (root / "tools" / "untracked_pkg" / "Cargo.toml").write_text(
                '[package]\nname = "untracked_pkg"\nversion = "0.1.0"\n',
                encoding="utf-8",
            )
            (root / "tools" / "untracked_pkg" / "src" / "lib.rs").write_text(
                "pub fn h() -> u32 { 3 }\n", encoding="utf-8"
            )
            untracked = subprocess.run(
                ["git", "ls-files", "--others", "--exclude-standard", "tools/untracked_pkg"],
                cwd=root,
                capture_output=True,
                text=True,
                check=True,
            ).stdout
            self.assertIn("tools/untracked_pkg/src/lib.rs", untracked)
            bench_scaffold.scaffold_suite(
                repo_root=root,
                suite_id="untracked_pkg_probe",
                subsystem="backends_frontends",
                cadences=["main"],
                zone="z2-public",
                adapter="exec",
                path_globs=["tools/untracked_pkg/src/**"],
            )
            self.assertTrue(
                (root / "ci" / "bench" / "adapters" / "untracked_pkg_probe.py").is_file()
            )
            self.assertEqual(cfm.check_bench_integrity(root, include_untracked=True), [])
            # CI (tracked files only) still flags the glob until the crate is
            # committed.
            self.assertTrue(
                any(
                    "tools/untracked_pkg/src/**" in e
                    for e in cfm.check_bench_integrity(root)
                )
            )
            # Nonexistent globs are still rejected even with untracked files.
            with self.assertRaises(RuntimeError):
                bench_scaffold.scaffold_suite(
                    repo_root=root,
                    suite_id="still_dead_probe",
                    subsystem="backends_frontends",
                    cadences=["main"],
                    zone="z2-public",
                    adapter="exec",
                    path_globs=["tools/still_missing/src/**"],
                )

            # CLI `add` forwards `--path-glob` and escapes TOML strings.
            rc = bench_scaffold.main(
                [
                    "add",
                    "cli_probe",
                    "--subsystem",
                    "backends_frontends",
                    "--title",
                    'CLI "quoted" \\ probe',
                    "--path-glob",
                    "tools/untracked_pkg/src/**",
                    "--repo-root",
                    str(root),
                ]
            )
            self.assertEqual(rc, 0)
            cli_cfg = perf_tracking.load_suites_manifest(
                root / "ci" / "bench" / "suites.toml"
            )
            self.assertEqual(
                cli_cfg["suites"]["cli_probe"]["title"], 'CLI "quoted" \\ probe'
            )
            self.assertIn(
                "cli_probe",
                (root / "ci" / "bench" / "coverage_map.toml").read_text(encoding="utf-8"),
            )
            with self.assertRaises(ValueError):
                bench_scaffold.scaffold_suite(
                    repo_root=root,
                    suite_id="ctrl_probe",
                    subsystem="backends_frontends",
                    cadences=["main"],
                    zone="z2-public",
                    adapter="exec",
                    title="bad\ntitle",
                )


if __name__ == "__main__":
    unittest.main()
