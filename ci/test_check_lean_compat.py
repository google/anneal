# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/check_lean_compat.py` and `anneal-lean-compat.yml`."""

from __future__ import annotations

from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

_CI_DIR = str(Path(__file__).resolve().parent)
if _CI_DIR not in sys.path:
    sys.path.insert(0, _CI_DIR)

import check_lean_compat as clc  # noqa: E402
from workflow_yaml import load_workflow_yaml  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parent.parent


class LeanCompatManifestAndDagTests(unittest.TestCase):
    def test_repo_manifest_parses_cleanly(self):
        specs = clc.parse_toolchain_manifest(REPO_ROOT / "ci/lean-compat-toolchains.txt")
        self.assertGreaterEqual(len(specs), 1)
        for spec in specs:
            self.assertTrue(spec.url.startswith("https://github.com/leanprover/"))
            self.assertRegex(spec.sha256, r"^[0-9a-f]{64}$")

    def test_manifest_rejects_untrusted_url_or_bad_hash(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "toolchains.txt"
            p.write_text(
                "leanprover/lean4:v4.37.0 https://evil.example/lean.tar.zst " + "a" * 64 + "\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                clc.parse_toolchain_manifest(p)

            p.write_text(
                "leanprover/lean4:v4.37.0 https://github.com/leanprover/lean4/releases/download/x/a.tar.zst nothex\n",
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                clc.parse_toolchain_manifest(p)

            p.write_text("# comment only\n\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                clc.parse_toolchain_manifest(p)

    def test_parse_imports_ignores_comments(self):
        src = """
        -- import Fake.LineComment
        /- block comment
           /- nested import Fake.Nested -/
           import Fake.BlockComment
        -/
        public import Trusted.Foo
        import all Anneal.Bar
        meta import Init.Core
        """
        self.assertEqual(
            clc.parse_imports(src),
            ["Trusted.Foo", "Anneal.Bar", "Init.Core"],
        )

    def test_dag_order_cycle_detection_and_incremental_keys(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "trusted/lean/Trusted").mkdir(parents=True)
            (root / "theory/Anneal").mkdir(parents=True)
            (root / "trusted/lean/Trusted/Base.lean").write_text("def a := 1\n", encoding="utf-8")
            (root / "trusted/lean/Trusted.lean").write_text("import Trusted.Base\n", encoding="utf-8")
            (root / "theory/Anneal/Mid.lean").write_text(
                "import Trusted\ndef b := a\n", encoding="utf-8"
            )
            (root / "theory/Anneal/Leaf.lean").write_text(
                "import Anneal.Mid\ndef c := b\n", encoding="utf-8"
            )
            (root / "theory/Anneal/Other.lean").write_text("def d := 2\n", encoding="utf-8")

            mods = clc.discover_modules(root)
            deps, order = clc.build_dependency_graph(mods)
            self.assertLess(order.index("Trusted.Base"), order.index("Anneal.Mid"))
            self.assertLess(order.index("Anneal.Mid"), order.index("Anneal.Leaf"))

            keys1 = clc.compute_build_keys("Lean 4.37.0", mods, deps, order)
            # Modifying Trusted.Base invalidates Mid and Leaf, but not Other.
            (root / "trusted/lean/Trusted/Base.lean").write_text("def a := 2\n", encoding="utf-8")
            keys2 = clc.compute_build_keys("Lean 4.37.0", mods, deps, order)
            self.assertNotEqual(keys1["Trusted.Base"], keys2["Trusted.Base"])
            self.assertNotEqual(keys1["Anneal.Mid"], keys2["Anneal.Mid"])
            self.assertNotEqual(keys1["Anneal.Leaf"], keys2["Anneal.Leaf"])
            self.assertEqual(keys1["Anneal.Other"], keys2["Anneal.Other"])

            # Changing canonical Lean compile flags invalidates all keys.
            keys3 = clc.compute_build_keys(
                "Lean 4.37.0",
                mods,
                deps,
                order,
                compile_flags=("-j1", "-M4096"),
            )
            self.assertNotEqual(keys2["Anneal.Other"], keys3["Anneal.Other"])

            # Cycle detection fails closed.
            (root / "trusted/lean/Trusted/Base.lean").write_text(
                "import Anneal.Leaf\ndef a := 2\n", encoding="utf-8"
            )
            with self.assertRaises(ValueError):
                clc.build_dependency_graph(mods)

    def test_validate_tar_members_rejects_traversal(self):
        clc._validate_tar_members(["lean-4.37.0/bin/lean", "lean-4.37.0/lib/lean/Init.olean"])
        with self.assertRaises(ValueError):
            clc._validate_tar_members(["../escape"])
        with self.assertRaises(ValueError):
            clc._validate_tar_members(["/etc/passwd"])

    def test_workflow_security_and_path_filtering(self):
        wf_path = REPO_ROOT / ".github/workflows/anneal-lean-compat.yml"
        wf = load_workflow_yaml(wf_path.read_text(encoding="utf-8"))
        self.assertEqual(wf.get("permissions"), {})

        on_cfg = wf["on"]
        self.assertIn("pull_request", on_cfg)
        self.assertIn("schedule", on_cfg)
        pr_paths = set(on_cfg["pull_request"]["paths"])
        push_paths = set(on_cfg["push"]["paths"])
        for paths in (pr_paths, push_paths):
            for required in (
                "trusted/lean/**",
                "trusted/audit/*.lean",
                "theory/**",
                "ci/lean-compat-toolchains.txt",
            ):
                self.assertIn(required, paths)
            self.assertNotIn("trusted/audit/**", paths)

        job = wf["jobs"]["lean-compat"]
        self.assertEqual(job.get("permissions"), {"contents": "read"})
        self.assertIn("google/anneal", str(job.get("if", "")))
        sha_pin = re.compile(r"@[0-9a-f]{40}$")
        for step in job["steps"]:
            if "uses" in step:
                self.assertRegex(step["uses"], sha_pin)
                if "cache/save" in step["uses"]:
                    cond = str(step.get("if", ""))
                    self.assertIn("refs/heads/main", cond)
                    self.assertIn("pull_request", cond)
                    if "toolchain" in str(step.get("name", "")).lower():
                        self.assertIn("!cancelled()", cond)
                        self.assertIn("steps.fetch-toolchains.outcome == 'success'", cond)
                if "cache/restore" in step["uses"] or "cache/save" in step["uses"]:
                    key = str(step.get("with", {}).get("key", ""))
                    self.assertNotIn("github.sha", key)
            if "run" in step:
                env = step.get("env", {})
                for var in (
                    "ACTIONS_CACHE_URL",
                    "ACTIONS_RESULTS_URL",
                    "ACTIONS_RUNTIME_TOKEN",
                    "ACTIONS_RUNTIME_URL",
                ):
                    self.assertEqual(env.get(var), "")

    def test_module_sorry_rejected_by_compile_and_hygiene(self):
        lean_exe = shutil.which("lean")
        if not lean_exe:
            self.skipTest("lean binary not found on PATH")
        lean_bin = Path(lean_exe)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            src_dir = root / "src"
            out_dir = root / "out"
            src_dir.mkdir()
            out_dir.mkdir()

            clean_src = src_dir / "CleanMod.lean"
            clean_src.write_text(
                "module\nprelude\npublic import Init.Core\n"
                "public section\npublic theorem okThm : True := True.intro\nend\n",
                encoding="utf-8",
            )
            clean_olean = out_dir / "CleanMod.olean"
            clc._compile_one_lean(lean_bin, clean_src, src_dir, clean_olean, out_dir, {})
            clc.check_olean_hygiene(lean_bin, out_dir, [clean_olean])

            sorry_src = src_dir / "SorryMod.lean"
            sorry_src.write_text(
                "module\nprelude\npublic import Init.Core\n"
                "public section\npublic theorem badThm : False := sorry\nend\n",
                encoding="utf-8",
            )
            sorry_olean = out_dir / "SorryMod.olean"
            with self.assertRaisesRegex(RuntimeError, "sorry"):
                clc._compile_one_lean(lean_bin, sorry_src, src_dir, sorry_olean, out_dir, {})
            self.assertFalse(sorry_olean.exists())
            self.assertFalse(Path(f"{sorry_olean}.private").exists())

            # Compile directly with lean so `.olean`/`.olean.server`/
            # `.olean.private` exist on disk, and verify `check_olean_hygiene`
            # catches `sorryAx` stored in `.olean.private` (not just the erased
            # public `.olean`).
            res = subprocess.run(
                [str(lean_bin), "--root", str(src_dir), "-o", str(sorry_olean), str(sorry_src)],
                cwd=src_dir,
                text=True,
                capture_output=True,
                check=False,
            )
            self.assertEqual(res.returncode, 0, res.stdout + res.stderr)
            self.assertTrue(Path(f"{sorry_olean}.private").is_file())
            with self.assertRaisesRegex(RuntimeError, "sorry"):
                clc.check_olean_hygiene(lean_bin, out_dir, [sorry_olean])


if __name__ == "__main__":
    unittest.main()
