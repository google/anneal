#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Static packaging and source checks for `experimental/itree-real-crate/`.

Executed inside `ci/run_experimental_ci.py`'s networkless `bwrap` container
with read-only `/workspace`. Checks only file layout, zero-dependency Cargo
manifest hygiene, `EXPERIMENT.toml` metadata, Stage 0 Alpha README disclaimers,
and required Rust/Lean safety anchors. Full Rust, Miri, Lean, and `zerocopy`
behavioral execution runs via `./run_local_verify.sh`.
"""

from __future__ import annotations

import pathlib
import tomllib
import unittest

SLUG_DIR = pathlib.Path(__file__).resolve().parent.parent


class OfflineStaticPackageChecks(unittest.TestCase):
    def test_required_files_cargo_and_experiment_metadata(self) -> None:
        required = [
            "EXPERIMENT.toml",
            "README.md",
            "Cargo.toml",
            "Cargo.lock",
            "ci.sh",
            "run_local_verify.sh",
            "lean/ShadowTbRunner.lean",
            "src/lib.rs",
            "src/main.rs",
            "src/json_mini.rs",
            "src/tb_recorder.rs",
            "src/shadow_tb.rs",
            "src/ingest.rs",
            "src/classify.rs",
            "src/shrink.rs",
            "src/telemetry.rs",
            "tests/integration.rs",
        ]
        for rel in required:
            self.assertTrue((SLUG_DIR / rel).is_file(), f"missing {rel}")

        cargo_toml = tomllib.loads((SLUG_DIR / "Cargo.toml").read_text())
        self.assertEqual(cargo_toml["package"]["publish"], False)
        self.assertEqual(cargo_toml.get("dependencies", {}), {})

        exp_toml = tomllib.loads((SLUG_DIR / "EXPERIMENT.toml").read_text())
        self.assertEqual(
            set(exp_toml.keys()),
            {"owners", "tracking_issue", "expires_on", "ci_command"},
        )
        self.assertEqual(exp_toml["ci_command"], ["./ci.sh"])

    def test_readme_honesty_and_stage0_banner(self) -> None:
        readme = (SLUG_DIR / "README.md").read_text(encoding="utf-8")
        self.assertIn("Experimental incubator", readme)
        self.assertIn("does not execute", readme)
        self.assertIn("./run_local_verify.sh", readme)

    def test_rust_and_lean_security_anchors(self) -> None:
        json_mini = (SLUG_DIR / "src/json_mini.rs").read_text()
        self.assertIn("DirBuilder::new()", json_mini)
        self.assertIn("create_private_leaf_dir_0700", json_mini)
        self.assertIn("MAX_CHILD_CAPTURE_BYTES", json_mini)
        self.assertIn("meta.uid() != current_uid", json_mini)
        self.assertIn("0o700", json_mini)
        self.assertNotIn("create_dir_all", json_mini)

        shrink_rs = (SLUG_DIR / "src/shrink.rs").read_text()
        self.assertIn("create_private_leaf_dir_0700", shrink_rs)

        tb_rec = (SLUG_DIR / "src/tb_recorder.rs").read_text()
        self.assertIn("truncated: AtomicBool", tb_rec)
        self.assertIn("TRACE_BUF.truncated.load", tb_rec)
        self.assertIn("unsupported_mixed_freeze_map", tb_rec)
        self.assertIn("unsupported_multi_root", tb_rec)

        classify_rs = (SLUG_DIR / "src/classify.rs").read_text()
        self.assertIn("pub enum LegOutcome", classify_rs)
        self.assertIn("DegradedNoLean", classify_rs)
        self.assertIn("ToolError(String)", classify_rs)
        self.assertIn("check_any_unclassified_leg", classify_rs)
        self.assertIn("miri_outcome_to_leg", classify_rs)
        self.assertIn("!matches!(s.miri_tb, LegOutcome::Ok)", classify_rs)
        self.assertIn("strip_backticked_idents", classify_rs)

        tel_rs = (SLUG_DIR / "src/telemetry.rs").read_text()
        self.assertIn("miri_tree_borrows", tel_rs)
        self.assertIn('overall_status != "FAIL"', tel_rs)

        shadow_rs = (SLUG_DIR / "src/shadow_tb.rs").read_text()
        self.assertIn('"UB:"', shadow_rs)
        self.assertIn('"TRACE_ERR:"', shadow_rs)

        shadow_lean = (SLUG_DIR / "lean/ShadowTbRunner.lean").read_text()
        self.assertIn("deallocCheckAndMark", shadow_lean)
        self.assertIn("miriProtectedTagsOnAlloc", shadow_lean)
        self.assertIn("mapTbError", shadow_lean)
        self.assertIn("TRACE_ERR:missingAlloc", shadow_lean)
        self.assertIn("UB:deadAlloc", shadow_lean)
        self.assertIn("TRACE_ERR:missingTree", shadow_lean)
        self.assertIn("TRACE_ERR:duplicateAlloc", shadow_lean)
        self.assertIn("BAD_TRACE:bad_version", shadow_lean)
        self.assertNotIn("sorry", shadow_lean)

        local_sh = (SLUG_DIR / "run_local_verify.sh").read_text()
        self.assertNotIn("/var/tmp/", local_sh)


if __name__ == "__main__":
    unittest.main()
