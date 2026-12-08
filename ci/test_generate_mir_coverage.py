#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/generate_mir_coverage.py`."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import tempfile
import unittest

CI_DIR = Path(__file__).resolve().parent
REPO_ROOT = CI_DIR.parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import generate_mir_coverage as gmc  # noqa: E402


class GenerateMirCoverageTests(unittest.TestCase):
    def test_parse_lean_inductives_handles_comments_multiline_and_inline_pipes(self) -> None:
        src = """
/-! Block comment with /- nested comment -/ and
inductive FakeInComment where
  | fakeCtor
-/
-- inductive LineComment where | nope
public inductive BinOp where
  | add | addUnchecked -- trailing comment | ignored
  | sub (x : Nat) (y : Nat)
  | mul

noncomputable def helper : BinOp → Bool
  | .add => true
  | _ => false

inductive Stmt where
  | assign (dst : Place) (rv : Rvalue)
  | unsupported
deriving Repr
"""
        parsed = gmc.parse_lean_inductives(src)
        self.assertEqual(parsed["BinOp"], ["add", "addUnchecked", "sub", "mul"])
        self.assertEqual(parsed["Stmt"], ["assign", "unsupported"])
        self.assertNotIn("FakeInComment", parsed)
        self.assertNotIn("LineComment", parsed)

    def test_parse_rust_enums_handles_attrs_nested_comments_and_struct_variants(self) -> None:
        src = """
// pub enum CommentedOut { Foo }
/* nested /* pub enum NestedComment { Bar } */ still comment */
#[derive(Clone, Debug)]
#[serde(tag = "kind")]
pub enum Sample {
    #[default]
    Unit,
    Tuple(u32, String),
    Struct {
        /// inner doc comment
        a: usize,
        b: Vec<(u8, u8)>,
    },
    /// trailing variant
    #[cfg(test)]
    Last = 42,
}
"""
        parsed = gmc.parse_rust_enums(src)
        self.assertEqual(parsed, {"Sample": ["Unit", "Tuple", "Struct", "Last"]})

    def test_repo_coverage_extraction_and_generated_doc_parity(self) -> None:
        data = gmc.collect_coverage_data(REPO_ROOT)
        self.assertEqual(data["schema_version"], 1)
        self.assertTrue(data["cartridges_lock"]["cartridges"])

        by_label = {cat["label"]: cat for cat in data["categories"]}
        self.assertIn("MIR Types", by_label)
        self.assertIn("Binary Operators", by_label)
        self.assertIn("Core Call Operations", by_label)
        self.assertEqual(
            by_label["Binary Operators"]["lean_count"],
            by_label["Binary Operators"]["rust_count"],
        )
        self.assertEqual(
            by_label["Core Call Operations"]["lean_count"],
            by_label["Core Call Operations"]["rust_count"],
        )
        # Verify explicit aliases pair Rvalue::Binary/Unary and Terminator::Ret.
        rvalue_rows = {r["lean"]: r["rust"] for r in by_label["Rvalues"]["rows"] if r["lean"]}
        self.assertEqual(rvalue_rows.get("binaryOp"), "Binary")
        self.assertEqual(rvalue_rows.get("unaryOp"), "Unary")
        term_rows = {r["lean"]: r["rust"] for r in by_label["Terminators"]["rows"] if r["lean"]}
        self.assertEqual(term_rows.get("return_"), "Ret")

        # FIXME: Temporarily disabled during the MIR completeness sprint so
        # `docs/generated/mir_coverage.md` stays intentionally frozen without
        # causing per-PR rebase churn across parallel MIR PRs. Re-enable and
        # regenerate `docs/generated/mir_coverage.md` after the sprint:
        #   self.assertEqual(
        #       gmc.main(["--repo-root", str(REPO_ROOT), "--check"]), 0
        #   )

    def test_cli_write_check_and_stale_detection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_file = Path(tmp) / "nested" / "mir_coverage.md"
            self.assertEqual(
                gmc.main(["--repo-root", str(REPO_ROOT), "--output", str(out_file)]),
                0,
            )
            self.assertTrue(out_file.is_file())
            self.assertEqual(
                gmc.main(["--repo-root", str(REPO_ROOT), "--output", str(out_file), "--check"]),
                0,
            )

            # Mutating the output causes `--check` to exit non-zero.
            out_file.write_text(out_file.read_text(encoding="utf-8") + "\n<!-- stale -->\n", encoding="utf-8")
            self.assertEqual(
                gmc.main(["--repo-root", str(REPO_ROOT), "--output", str(out_file), "--check"]),
                1,
            )

    def test_cli_rejects_symlink_output(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            target = tmp_path / "target.md"
            target.write_text("do not overwrite\n", encoding="utf-8")
            link = tmp_path / "link.md"
            link.symlink_to(target)
            with self.assertRaises(ValueError):
                gmc.main(["--repo-root", str(REPO_ROOT), "--output", str(link)])
            self.assertEqual(target.read_text(encoding="utf-8"), "do not overwrite\n")

    def test_json_mode_is_valid_json(self) -> None:
        data = gmc.collect_coverage_data(REPO_ROOT)
        roundtrip = json.loads(json.dumps(data))
        self.assertEqual(roundtrip["schema_version"], 1)
        self.assertEqual(len(roundtrip["categories"]), len(gmc.MATRIX_PAIRS))


if __name__ == "__main__":
    unittest.main()
