# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/scripts/scaffold_mir_gap.py`."""

import json
from pathlib import Path
import shutil
import sys
import tempfile
import tomllib
import unittest

CI_DIR = Path(__file__).resolve().parent
ANNEAL_ROOT = CI_DIR.parent
sys.path.insert(0, str(CI_DIR / "scripts"))

import check_v2_coverage_manifest as v2cov
import run_miri_ub_oracle as oracle
import scaffold_mir_gap


class ScaffoldMirGapTests(unittest.TestCase):
    def test_scaffold_emits_real_toml_and_stream_private_artifacts(self) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-scaffold-test-") as tmp:
            root = Path(tmp) / "anneal"
            (root / "ci/guard_mutation").mkdir(parents=True)
            (root / "ci/fixtures/guard_mutation").mkdir(parents=True)
            (root / "tests/cargo-anneal/tests").mkdir(parents=True)
            shutil.copytree(ANNEAL_ROOT / "tests/corpora/miri_ub", root / "tests/corpora/miri_ub")
            shutil.copytree(ANNEAL_ROOT / v2cov.REL_V2_DIR, root / v2cov.REL_V2_DIR)
            shutil.copytree(
                ANNEAL_ROOT / "correspondence/Anneal/MirCorrespondence",
                root / "correspondence/Anneal/MirCorrespondence",
            )

            # Missing guard catalog must fail closed (never silently skip).
            with self.assertRaisesRegex(ValueError, "guard catalog not found"):
                scaffold_mir_gap.scaffold_mir_gap(
                    anneal_root=root,
                    cluster="CoreDispatchV2",
                    gap_id="missing_cat_gap",
                    issue_number=90,
                )

            # Seed per-cluster TOML guard catalog and leaf refutation module.
            cat_p = root / "ci/guard_mutation/mir_step_core_dispatch_v2.toml"
            shutil.copy2(
                ANNEAL_ROOT / "ci/guard_mutation/mir_step_core_dispatch_v2.toml",
                cat_p,
            )
            ref_p = root / "ci/fixtures/guard_mutation/StepCoreDispatchRefutations.lean"
            ref_p.write_text("namespace GuardMutation\n\nend GuardMutation\n", encoding="utf-8")

            floor_before = (root / "tests/corpora/miri_ub/floor.json").read_text(encoding="utf-8")
            cat_before = tomllib.loads(cat_p.read_text(encoding="utf-8"))
            count_before = len(cat_before["guards"])

            report = scaffold_mir_gap.scaffold_mir_gap(
                anneal_root=root,
                cluster="CoreDispatchV2",
                gap_id="endian_from_be_bytes",
                issue_number=90,
            )

            # Shared floor.json must NOT be modified.
            self.assertEqual(
                (root / "tests/corpora/miri_ub/floor.json").read_text(encoding="utf-8"),
                floor_before,
            )
            # Real TOML catalog parses cleanly with the new [[guards]] entry.
            cat_after = tomllib.loads(cat_p.read_text(encoding="utf-8"))
            self.assertEqual(len(cat_after["guards"]), count_before + 1)
            new_guard = cat_after["guards"][-1]
            self.assertEqual(new_guard["guard_id"], "step_v2_endian_from_be_bytes")
            self.assertEqual(
                new_guard["target_file"],
                "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
            )
            self.assertEqual(
                new_guard["target_module"],
                "Trusted/MirSemantics/Step/CoreDispatchV2",
            )
            self.assertEqual(
                new_guard["fixture_module"], "StepCoreDispatchRefutations"
            )
            self.assertEqual(
                new_guard["sanity_module"], "StepCoreDispatchSanity"
            )
            self.assertFalse(new_guard["needs_wf_helper"])
            self.assertIn("theorem refute_step_v2_endian_from_be_bytes", ref_p.read_text(encoding="utf-8"))

            # V2Coverage validator accepts the newly generated fragment without
            # any placeholder litmus_fixture_id.
            frags, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertEqual(errs, [], errs)
            self.assertIn("endian_from_be_bytes", frags)
            self.assertEqual(frags["endian_from_be_bytes"]["status"], "UNBRIDGED_V2")
            self.assertNotIn("litmus_fixture_id", frags["endian_from_be_bytes"])

            # Tier B pinned corpus SHA-256 and floors remain intact after
            # scaffolding (zero unpinned placeholder fixtures emitted).
            real_pin = oracle.load_pin(ANNEAL_ROOT / "ci/miri_oracle_pin.json")
            floor_obj = json.loads(floor_before)
            loaded = oracle.load_tier_b_manifest(
                root / "tests/corpora/miri_ub",
                expected_corpus_sha256=str(real_pin["tier_b_corpus_sha256"]),
                min_kind_counts=dict(real_pin["tier_b_min_counts"]),
            )
            self.assertGreaterEqual(
                len(loaded["fixtures"]), int(floor_obj["min_total_fixtures"])
            )
            self.assertEqual(len(report["files"]), 4)

            # Step-4 collision leaves steps 1-3 untouched (atomic preflight).
            cat_snapshot = cat_p.read_text(encoding="utf-8")
            ref_snapshot = ref_p.read_text(encoding="utf-8")
            collide_cov = root / v2cov.REL_V2_DIR / "CoreDispatchV2/atomic_check.json"
            collide_cov.write_text("{}\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "V2Coverage fragment already exists"):
                scaffold_mir_gap.scaffold_mir_gap(
                    anneal_root=root,
                    cluster="CoreDispatchV2",
                    gap_id="atomic_check",
                    issue_number=91,
                )
            self.assertEqual(cat_p.read_text(encoding="utf-8"), cat_snapshot)
            self.assertEqual(ref_p.read_text(encoding="utf-8"), ref_snapshot)
            self.assertFalse(
                (root / "tests/cargo-anneal/tests/profile_v2_atomic_check.rs").exists()
            )

            # Cross-cluster op collision is rejected before any writes.
            rval_cat = root / "ci/guard_mutation/mir_step_rvalues_v2.toml"
            shutil.copy2(
                ANNEAL_ROOT / "ci/guard_mutation/mir_step_rvalues_v2.toml",
                rval_cat,
            )
            rval_ref = root / "ci/fixtures/guard_mutation/StepRvaluesRefutations.lean"
            rval_ref.write_text("namespace GuardMutation\n\nend GuardMutation\n", encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "V2Coverage op 'atomic_check' already exists"):
                scaffold_mir_gap.scaffold_mir_gap(
                    anneal_root=root,
                    cluster="RvaluesV2",
                    gap_id="atomic_check",
                    issue_number=92,
                )

            # Non-leaf cluster emits PositiveSanity + needs_wf_helper = true.
            calls_cat = root / "ci/guard_mutation/mir_step_calls_term_v2.toml"
            shutil.copy2(
                ANNEAL_ROOT / "ci/guard_mutation/mir_step_calls_term_v2.toml",
                calls_cat,
            )
            calls_ref = root / "ci/fixtures/guard_mutation/StepCallsTermRefutations.lean"
            calls_ref.write_text("namespace GuardMutation\n\nend GuardMutation\n", encoding="utf-8")
            scaffold_mir_gap.scaffold_mir_gap(
                anneal_root=root,
                cluster="CallsTermV2",
                gap_id="calls_term_probe",
                issue_number=95,
            )
            calls_after = tomllib.loads(calls_cat.read_text(encoding="utf-8"))
            calls_guard = calls_after["guards"][-1]
            self.assertEqual(
                calls_guard["fixture_module"], "StepCallsTermRefutations"
            )
            self.assertEqual(calls_guard["sanity_module"], "PositiveSanity")
            self.assertTrue(calls_guard["needs_wf_helper"])

            # Cross-shard guard_id collision is rejected before any writes.
            other_shard = root / "ci/guard_mutation/other_shard.toml"
            other_shard.write_text(
                '[[guards]]\nguard_id = "step_v2_cross_shard_dup"\n',
                encoding="utf-8",
            )
            with self.assertRaisesRegex(ValueError, "already exists in"):
                scaffold_mir_gap.scaffold_mir_gap(
                    anneal_root=root,
                    cluster="CoreDispatchV2",
                    gap_id="cross_shard_dup",
                    issue_number=93,
                )
            self.assertEqual(cat_p.read_text(encoding="utf-8"), cat_snapshot)

            # Non-BMP Unicode characters in --description must serialize as
            # valid TOML 1.0 (never UTF-16 surrogate escapes) and round-trip.
            emoji_desc = "Check \U0001F680 overflow\t\n\"quoted\"\\path"
            scaffold_mir_gap.scaffold_mir_gap(
                anneal_root=root,
                cluster="CoreDispatchV2",
                gap_id="unicode_toml_desc",
                issue_number=94,
                description=emoji_desc,
            )
            cat_parsed = tomllib.loads(cat_p.read_text(encoding="utf-8"))
            emoji_guards = [
                g
                for g in cat_parsed["guards"]
                if g.get("guard_id") == "step_v2_unicode_toml_desc"
            ]
            self.assertEqual(len(emoji_guards), 1)
            self.assertEqual(emoji_guards[0]["description"], emoji_desc)

    def test_cluster_specs_match_real_shards_and_cones(self) -> None:
        import check_guard_mutation

        for cluster, spec in scaffold_mir_gap.CLUSTER_SPECS.items():
            cat_p = ANNEAL_ROOT / "ci/guard_mutation" / str(spec["cluster_catalog"])
            tgt_p = ANNEAL_ROOT / str(spec["cluster_target_file"])
            fix_p = (
                ANNEAL_ROOT
                / "ci/fixtures/guard_mutation"
                / f"{spec['cluster_fixture_module']}.lean"
            )
            san_p = (
                ANNEAL_ROOT
                / "ci/fixtures/guard_mutation"
                / f"{spec['sanity_module']}.lean"
            )
            self.assertTrue(cat_p.is_file(), f"{cluster}: missing {cat_p}")
            self.assertTrue(tgt_p.is_file(), f"{cluster}: missing {tgt_p}")
            self.assertTrue(fix_p.is_file(), f"{cluster}: missing {fix_p}")
            self.assertTrue(san_p.is_file(), f"{cluster}: missing {san_p}")
            target_mod = str(spec["cluster_target_module"])
            downstream = check_guard_mutation.SEMANTICS_DOWNSTREAM[target_mod]
            if downstream == (target_mod,):
                self.assertFalse(spec["needs_wf_helper"], cluster)
                self.assertNotEqual(spec["sanity_module"], "PositiveSanity", cluster)
            else:
                self.assertTrue(spec["needs_wf_helper"], cluster)
                self.assertEqual(spec["sanity_module"], "PositiveSanity", cluster)


if __name__ == "__main__":
    unittest.main()
