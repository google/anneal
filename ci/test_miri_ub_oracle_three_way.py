# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for additive Tier B sidecars, monotonic IDs, and 3-way matrix."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import run_miri_ub_oracle as oracle


CI_DIR = Path(__file__).resolve().parent
ANNEAL_ROOT = CI_DIR.parent


class ThreeWaySoundnessMatrixTests(unittest.TestCase):
    def test_every_row_of_three_way_classification_matrix(self) -> None:
        # 1. Unsound accept in Lean -> HARD_FAIL (blocks merge).
        r = oracle.classify_three_way_outcome(("ub", "overflow"), ("ok", 44), ("ub", "overflow"))
        self.assertEqual(r["disposition"], "HARD_FAIL")
        self.assertEqual(r["reason"], "unsound_accept_lean")
        self.assertTrue(r["blocks_merge"])
        self.assertFalse(r["counts_as_lean_pass"])

        # 2. Unsound accept in Rust mirror -> HARD_FAIL (blocks merge).
        r = oracle.classify_three_way_outcome(("ub", "overflow"), ("ub", "overflow"), ("ok", 44))
        self.assertEqual(r["disposition"], "HARD_FAIL")
        self.assertEqual(r["reason"], "unsound_accept_mirror")
        self.assertTrue(r["blocks_merge"])

        # 3. Value mismatch Miri vs Lean -> HARD_FAIL (blocks merge).
        r = oracle.classify_three_way_outcome(("ok", 10), ("ok", 11), ("ok", 10))
        self.assertEqual(r["disposition"], "HARD_FAIL")
        self.assertEqual(r["reason"], "value_mismatch_lean")
        self.assertTrue(r["blocks_merge"])

        # 4. Spurious Lean UB -> HARD_FAIL; intentional -> CONSERVATIVE_UB.
        r = oracle.classify_three_way_outcome(("ok", 10), ("ub", "oob"), ("ok", 10))
        self.assertEqual(r["disposition"], "HARD_FAIL")
        self.assertEqual(r["reason"], "spurious_lean_ub")
        self.assertTrue(r["blocks_merge"])
        r_cons = oracle.classify_three_way_outcome(
            ("ok", 10), ("ub", "oob"), ("ok", 10), intentional_conservative_ub=True
        )
        self.assertEqual(r_cons["disposition"], "CONSERVATIVE_UB")
        self.assertEqual(r_cons["reason"], "intentional_conservative_ub")
        self.assertFalse(r_cons["blocks_merge"])
        self.assertFalse(r_cons["counts_as_3way_pass"])
        self.assertFalse(r_cons["counts_as_lean_pass"])

        # Faithful mirror agreeing with Lean's intentional conservative UB
        # also classifies as CONSERVATIVE_UB (not spurious_mirror_ub).
        r_cons_m = oracle.classify_three_way_outcome(
            ("ok", 10), ("ub", "oob"), ("ub", "oob"), intentional_conservative_ub=True
        )
        self.assertEqual(r_cons_m["disposition"], "CONSERVATIVE_UB")
        self.assertFalse(r_cons_m["blocks_merge"])

        # Budget validator enforces 900-step cap and 10s uniform timeout.
        oracle.validate_three_way_budget(
            oracle.THREE_WAY_KERNEL_STEP_CAP, oracle.THREE_WAY_TIMEOUT_SECS
        )
        with self.assertRaises(oracle.OracleError):
            oracle.validate_three_way_budget(oracle.THREE_WAY_KERNEL_STEP_CAP + 1, 10)
        with self.assertRaises(oracle.OracleError):
            oracle.validate_three_way_budget(900, oracle.THREE_WAY_TIMEOUT_SECS + 1)

        # 5. Lean semantics refusal -> UNBRIDGED_LEAN_REFUSAL (blocks expected).
        r = oracle.classify_three_way_outcome(("ok", 10), ("unsupported", "call"), ("ok", 10))
        self.assertEqual(r["disposition"], "UNBRIDGED_LEAN_REFUSAL")
        self.assertTrue(r["blocks_merge"])
        r_ref = oracle.classify_three_way_outcome(
            ("ub", "oob"), ("unsupported", "call"), ("unsupported", "call"), expected_supported=False
        )
        self.assertEqual(r_ref["disposition"], "UNBRIDGED_LEAN_REFUSAL")
        self.assertFalse(r_ref["blocks_merge"])

        # 6. Exact 3-way agreement (ok and ub) -> PASS_3WAY.
        r = oracle.classify_three_way_outcome(("ok", 42), ("ok", 42), ("ok", 42))
        self.assertEqual(r["disposition"], "PASS_3WAY")
        self.assertFalse(r["blocks_merge"])
        self.assertTrue(r["counts_as_3way_pass"])
        self.assertTrue(r["counts_as_lean_pass"])

        r_ub = oracle.classify_three_way_outcome(("ub", "div0"), ("ub", "div0"), ("ub", "div0"))
        self.assertEqual(r_ub["disposition"], "PASS_3WAY")
        self.assertTrue(r_ub["counts_as_3way_pass"])

        # 7. Miri + Lean agree while mirror returns unsupported -> MIRROR_LAG.
        r_lag = oracle.classify_three_way_outcome(("ok", 10), ("ok", 10), ("unsupported", "v2 call"))
        self.assertEqual(r_lag["disposition"], "MIRROR_LAG")
        self.assertFalse(r_lag["blocks_merge"])
        self.assertFalse(r_lag["counts_as_3way_pass"])
        self.assertTrue(r_lag["counts_as_lean_pass"])

        r_lag_ub = oracle.classify_three_way_outcome(("ub", "ovf"), ("ub", "ovf"), ("unsupported", "v2 call"))
        self.assertEqual(r_lag_ub["disposition"], "MIRROR_LAG")
        self.assertFalse(r_lag_ub["counts_as_3way_pass"])

        # 8. Lean fuel > 900 or > 10s -> UNBRIDGED_KERNEL_BUDGET (non-pass).
        r_bud = oracle.classify_three_way_outcome(("ok", 400), ("budget_exhausted", "fuel=900"), ("ok", 400))
        self.assertEqual(r_bud["disposition"], "UNBRIDGED_KERNEL_BUDGET")
        self.assertFalse(r_bud["blocks_merge"])
        self.assertFalse(r_bud["counts_as_3way_pass"])
        self.assertFalse(r_bud["counts_as_lean_pass"])

        # 8b. Mirror value mismatch and spurious mirror UB still hard-fail when
        # Lean hits budget or refusal.
        r_mm = oracle.classify_three_way_outcome(
            ("ok", 400), ("budget_exhausted", "fuel=900"), ("ok", 401)
        )
        self.assertEqual(r_mm["disposition"], "HARD_FAIL")
        self.assertEqual(r_mm["reason"], "value_mismatch_mirror")
        self.assertTrue(r_mm["blocks_merge"])

        r_smub = oracle.classify_three_way_outcome(
            ("ok", 400),
            ("budget_exhausted", "fuel=900"),
            ("ub", "bad mirror"),
            expected_supported=False,
        )
        self.assertEqual(r_smub["disposition"], "HARD_FAIL")
        self.assertEqual(r_smub["reason"], "spurious_mirror_ub")
        self.assertTrue(r_smub["blocks_merge"])

        # 8c. Unintended Lean+mirror spurious UB prioritizes spurious_lean_ub
        # (matching Lean-first priority used for unsound_accept and mismatch).
        r_both_ub = oracle.classify_three_way_outcome(
            ("ok", 10),
            ("ub", "oob"),
            ("ub", "oob"),
            expected_supported=True,
            intentional_conservative_ub=False,
        )
        self.assertEqual(r_both_ub["disposition"], "HARD_FAIL")
        self.assertEqual(r_both_ub["reason"], "spurious_lean_ub")
        self.assertTrue(r_both_ub["blocks_merge"])

        # 9. Unknown leg kind or tool error fails closed as HARD_FAIL/UNMAPPED.
        r_unm = oracle.classify_three_way_outcome(("mystery", None), ("ok", 1), ("ok", 1))
        self.assertEqual(r_unm["disposition"], "HARD_FAIL")
        self.assertEqual(r_unm["reason"], "UNMAPPED")
        self.assertTrue(r_unm["blocks_merge"])

        r_tool = oracle.classify_three_way_outcome(
            ("tool_error", "crash"), ("budget_exhausted", "fuel=900"), ("ok", 1)
        )
        self.assertEqual(r_tool["disposition"], "HARD_FAIL")
        self.assertEqual(r_tool["reason"], "UNMAPPED")
        self.assertTrue(r_tool["blocks_merge"])

        # 9b. Mirror budget exhaustion always fails closed as UNMAPPED, even
        # when Lean returns budget_exhausted, unsupported, or conservative UB.
        for lean_out, exp_sup, cons_ub in [
            (("budget_exhausted", "fuel=900"), False, False),
            (("unsupported", "todo"), False, False),
            (("ub", "oob"), True, True),
        ]:
            r_mb = oracle.classify_three_way_outcome(
                ("ok", 1),
                lean_out,
                ("budget_exhausted", "timeout"),
                expected_supported=exp_sup,
                intentional_conservative_ub=cons_ub,
            )
            self.assertEqual(r_mb["disposition"], "HARD_FAIL")
            self.assertEqual(r_mb["reason"], "UNMAPPED")
            self.assertTrue(r_mb["blocks_merge"])

        # 9c. Bool vs int payloads (`True == 1` in Python) must NOT match.
        r_bool_lean = oracle.classify_three_way_outcome(
            ("ok", True), ("ok", 1), ("ok", True)
        )
        self.assertEqual(r_bool_lean["disposition"], "HARD_FAIL")
        self.assertEqual(r_bool_lean["reason"], "value_mismatch_lean")
        r_bool_mirror = oracle.classify_three_way_outcome(
            ("ok", 0), ("ok", 0), ("ok", False)
        )
        self.assertEqual(r_bool_mirror["disposition"], "HARD_FAIL")
        self.assertEqual(r_bool_mirror["reason"], "value_mismatch_mirror")

    def test_additive_sidecars_monotonic_ids_catches_deletion_and_substitution(self) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-tb-mono-") as tmp:
            repo = Path(tmp) / "repo"
            repo.mkdir()
            subprocess.run(["git", "-C", str(repo), "init", "-q"], check=True)
            subprocess.run(
                ["git", "-C", str(repo), "config", "user.email", "test@google.com"],
                check=True,
            )
            subprocess.run(
                ["git", "-C", str(repo), "config", "user.name", "Test"],
                check=True,
            )
            tb = repo / "tests/corpora/miri_ub"
            shutil.copytree(ANNEAL_ROOT / "tests/corpora/miri_ub", tb)
            subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
            subprocess.run(
                ["git", "-C", str(repo), "commit", "-q", "-m", "base"],
                check=True,
            )

            # Baseline passes with 0 errors (both API and standalone CLI);
            # invalid base_ref fails closed.
            self.assertEqual(oracle.check_tier_b_monotonic_ids(tb, "HEAD"), [])
            self.assertEqual(
                oracle.main(
                    ["--tier-b-dir", str(tb), "--check-monotonic-ids", "HEAD"]
                ),
                0,
            )
            bad_errs = oracle.check_tier_b_monotonic_ids(
                tb, "refs/heads/does-not-exist"
            )
            self.assertTrue(
                any("invalid base_ref" in e for e in bad_errs), bad_errs
            )

            # Empty --check-monotonic-ids must fail closed (never fall through).
            self.assertEqual(
                oracle.main(
                    ["--tier-b-dir", str(tb), "--check-monotonic-ids", ""]
                ),
                1,
            )
            flag_errs = oracle.check_tier_b_monotonic_ids(tb, "--all")
            self.assertTrue(
                any("invalid base_ref" in e for e in flag_errs), flag_errs
            )
            # Combining --tier-b with --check-monotonic-ids must fail closed.
            with self.assertRaises(SystemExit) as cm:
                oracle.main([
                    "--tier-b",
                    "--tier-b-dir",
                    str(tb),
                    "--check-monotonic-ids",
                    "HEAD",
                ])
            self.assertEqual(cm.exception.code, 2)

            # Closed floor.json schema rejects missing/typoed keys and bool
            # schema_version.
            floor_p = tb / "floor.json"
            orig_floor = floor_p.read_text(encoding="utf-8")
            bad_floor = json.loads(orig_floor)
            bad_floor["min_kind_count"] = bad_floor.pop("min_kind_counts")
            floor_p.write_text(json.dumps(bad_floor), encoding="utf-8")
            with self.assertRaisesRegex(oracle.OracleError, "keys mismatch"):
                oracle.load_tier_b_manifest(tb)
            bool_floor = json.loads(orig_floor)
            bool_floor["schema_version"] = True
            floor_p.write_text(json.dumps(bool_floor), encoding="utf-8")
            with self.assertRaisesRegex(oracle.OracleError, "schema_version"):
                oracle.load_tier_b_manifest(tb)
            floor_p.write_text(orig_floor, encoding="utf-8")

            # Closed sidecar schema rejects unknown/typoed keys and misplaced
            # expected_fault_substring on non-*_ub_caught fixtures.
            valid_sc = tb / "fixtures/rust_valid_scalar_arith.json"
            orig_valid_sc = valid_sc.read_text(encoding="utf-8")
            typo_sc = json.loads(orig_valid_sc)
            typo_sc["fuel_limit"] = 100
            valid_sc.write_text(json.dumps(typo_sc), encoding="utf-8")
            with self.assertRaisesRegex(oracle.OracleError, "unknown keys"):
                oracle.load_tier_b_manifest(tb)
            misplaced_sc = json.loads(orig_valid_sc)
            misplaced_sc["expected_fault_substring"] = "should not exist"
            valid_sc.write_text(json.dumps(misplaced_sc), encoding="utf-8")
            with self.assertRaisesRegex(
                oracle.OracleError, "expected_fault_substring"
            ):
                oracle.load_tier_b_manifest(tb)
            valid_sc.write_text(orig_valid_sc, encoding="utf-8")

            # Corrupt JSON in a base commit fails closed as an explicit error.
            sidecar = tb / "fixtures/rust_ub_unchecked_add_i8.json"
            orig_sidecar = sidecar.read_text(encoding="utf-8")
            sidecar.write_text("{corrupt-json", encoding="utf-8")
            subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
            subprocess.run(
                ["git", "-C", str(repo), "commit", "-q", "-m", "corrupt"],
                check=True,
            )
            sidecar.write_text(orig_sidecar, encoding="utf-8")
            corrupt_errs = oracle.check_tier_b_monotonic_ids(tb, "HEAD")
            self.assertTrue(
                any("invalid JSON in base" in e for e in corrupt_errs),
                corrupt_errs,
            )
            subprocess.run(
                ["git", "-C", str(repo), "reset", "--hard", "HEAD~1", "-q"],
                check=True,
            )

            # Substitute a sidecar ID while keeping the total count unchanged.
            sidecar = tb / "fixtures/rust_ub_unchecked_add_i8.json"
            obj = json.loads(sidecar.read_text(encoding="utf-8"))
            sidecar.unlink()
            obj["id"] = "rust_ub_substituted_fake"
            (tb / "fixtures/rust_ub_substituted_fake.json").write_text(
                json.dumps(obj, indent=2) + "\n", encoding="utf-8"
            )

            errs = oracle.check_tier_b_monotonic_ids(tb, "HEAD")
            self.assertTrue(
                any("rust_ub_unchecked_add_i8" in e for e in errs), errs
            )
            self.assertEqual(
                oracle.check_tier_b_monotonic_ids(
                    tb, "HEAD", id_waivers=("rust_ub_unchecked_add_i8",)
                ),
                [],
            )

            # A --tier-b-dir whose resolved path lies outside the git toplevel
            # (e.g. via symlink or GIT_DIR/GIT_WORK_TREE) returns a structured
            # error rather than raising ValueError.
            outside_tb = Path(tmp) / "outside_miri_ub"
            shutil.copytree(tb, outside_tb)
            ext_link = repo / "ext_miri_ub"
            ext_link.symlink_to(outside_tb)
            ext_errs = oracle.check_tier_b_monotonic_ids(ext_link, "HEAD")
            self.assertTrue(
                any(e.startswith("monotonic-ids:") for e in ext_errs),
                ext_errs,
            )
            old_git_dir = os.environ.get("GIT_DIR")
            old_git_wt = os.environ.get("GIT_WORK_TREE")
            try:
                os.environ["GIT_DIR"] = str(repo / ".git")
                os.environ["GIT_WORK_TREE"] = str(repo)
                outside_errs = oracle.check_tier_b_monotonic_ids(
                    outside_tb, "HEAD"
                )
            finally:
                if old_git_dir is None:
                    os.environ.pop("GIT_DIR", None)
                else:
                    os.environ["GIT_DIR"] = old_git_dir
                if old_git_wt is None:
                    os.environ.pop("GIT_WORK_TREE", None)
                else:
                    os.environ["GIT_WORK_TREE"] = old_git_wt
            self.assertTrue(
                any("is outside git repo" in e for e in outside_errs),
                outside_errs,
            )


if __name__ == "__main__":
    unittest.main()
