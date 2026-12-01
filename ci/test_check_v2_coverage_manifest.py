# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/check_v2_coverage_manifest.py`."""

import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

import check_v2_coverage_manifest as v2cov


CI_DIR = Path(__file__).resolve().parent
ANNEAL_ROOT = CI_DIR.parent


class V2CoverageManifestTests(unittest.TestCase):
    def _seed_stub_validation_trees(self, root: Path) -> None:
        """Seed minimal stub correspondence/ and Tier B fixtures/ trees."""
        shutil.copytree(
            ANNEAL_ROOT / v2cov.REL_TIER_B_FIXTURES_DIR,
            root / v2cov.REL_TIER_B_FIXTURES_DIR,
        )
        corr_dir = root / "correspondence/Anneal/MirCorrespondence"
        corr_dir.mkdir(parents=True)
        (corr_dir / "ProfileV2Stub.lean").write_text(
            "namespace Anneal.MirCorrespondence\n"
            "mutual\n"
            "  def helperA : Nat := 0\n"
            "end\n"
            "section\n"
            "  def helperB : Nat := 1\n"
            "end\n"
            "theorem V2_C6_danglingLocalRef_lockstep :\n"
            "    ReachesResultV2 p q (.fault .undefined) ∧\n"
            "    RefReachesOutcomeV2 rp q ms .ub := by trivial\n"
            "theorem profileV2CanaryDomain_safetyRefinement :\n"
            "    SafetyRefinementV2On ProfileV2CanaryDomain encodeProg where\n"
            "theorem V2_C4a_entryMisalign_lockstep :\n"
            "    ReachesResultV2 p q (.fault .undefined) ∧\n"
            "    RefReachesOutcomeV2 rp q ms .ub := by trivial\n"
            "theorem profileV2ExtendedDomain_safetyRefinement :\n"
            "    SafetyRefinementV2On ProfileV2ExtendedDomain encodeProg where\n"
            "theorem V2_C3_selfPtrMetadata_lockstep :\n"
            "    WellFormedV2 p q ∧ BehaviorV2 p q out ∧\n"
            "    RefWellFormedV2 rp q ∧ RefBehaviorV2 rp q out := by trivial\n"
            "theorem op_general_universal_refinement :\n"
            "    SafetyRefinementV2On OpGeneralDomain encodeProg where\n"
            "theorem after_mutual_witness : True := trivial\n"
            "private theorem hidden_private_witness :\n"
            "    SafetyRefinementV2On OpGeneralDomain encodeProg where\n"
            "def quoteChar : Char := '\"'\n"
            "theorem after_char_literal_witness : True := trivial\n"
            "theorem primed_witness' :\n"
            "    ReachesResultV2 p q (.fault .undefined) ∧\n"
            "    RefReachesOutcomeV2 rp q ms .ub := by trivial\n"
            "theorem hyp_only_lockstep\n"
            "    (h1 : WellFormedV2 p q) (h2 : RefWellFormedV2 rp q) :\n"
            "    True := trivial\n"
            "theorem hyp_only_universal\n"
            "    (h : SafetyRefinementV2On ProfileV2CanaryDomain encodeProg) :\n"
            "    True := trivial\n"
            "theorem arrow_hyp_universal :\n"
            "    SafetyRefinementV2On ProfileV2CanaryDomain encodeProg →\n"
            "    True := fun _ => trivial\n"
            "theorem forall_hyp_universal :\n"
            "    ∀ (h : SafetyRefinementV2On ProfileV2CanaryDomain encodeProg),\n"
            "    True := fun _ => trivial\n"
            "theorem negated_biFaultEquiv :\n"
            "    ¬ BiFaultEquivV2On ProfileV2ExtendedDomain encodeProg := by\n"
            "  trivial\n"
            "theorem disj_universal :\n"
            "    False ∨ SafetyRefinementV2On ProfileV2CanaryDomain encodeProg :=\n"
            "  by trivial\n"
            "theorem bundle_toOn_proj (h : SafetyRefinementV2Bundle encodeProg) :\n"
            "    SafetyRefinementV2On ProfileV2CanaryDomain encodeProg := by\n"
            "  trivial\n"
            "theorem conservative_separation_witness :\n"
            "    ReachesResultV2 p q (.fault .undefined) ∧\n"
            "    RefWellFormedV2 rp q ∧\n"
            "    ¬ RefReachesOutcomeV2 rp q ms .ub := by trivial\n"
            "theorem iff_false_universal :\n"
            "    BiFaultEquivV2On ProfileV2CanaryDomain encodeProg ↔\n"
            "    False := by trivial\n"
            "theorem eq_false_universal :\n"
            "    SafetyRefinementV2On ProfileV2CanaryDomain encodeProg =\n"
            "    False := by trivial\n"
            "theorem false_implies_universal :\n"
            "    False → SafetyRefinementV2On ProfileV2CanaryDomain encodeProg :=\n"
            "  False.elim\n"
            "theorem negated_conjunct_lockstep :\n"
            "    (WellFormedV2 p q → False) ∧ BehaviorV2 p q out ∧\n"
            "    RefWellFormedV2 rp q ∧ RefBehaviorV2 rp q out := by trivial\n"
            "theorem forall_neg_ref_ub_divergence :\n"
            "    ReachesResultV2 p q (.fault .undefined) ∧\n"
            "    (∀ ms, ¬ RefReachesOutcomeV2 rp q ms .ub) := by trivial\n"
            "theorem forall_neg_pos_lockstep :\n"
            "    (∀ _, ¬ WellFormedV2 p q) ∧ (∀ _, ¬ BehaviorV2 p q out) ∧\n"
            "    (∀ _, ¬ RefWellFormedV2 rp q) ∧\n"
            "    (∀ _, ¬ RefBehaviorV2 rp q out) := by trivial\n"
            "theorem wrapped_non_head_lockstep :\n"
            "    Wrap (WellFormedV2 p q) ∧ Wrap (BehaviorV2 p q out) ∧\n"
            "    Wrap (RefWellFormedV2 rp q) ∧\n"
            "    Wrap (RefBehaviorV2 rp q out) := by trivial\n"
            "theorem loose_arrow_lockstep :\n"
            "    WellFormedV2 p q ∧ BehaviorV2 p q out ∧\n"
            "    RefWellFormedV2 rp q ∧ RefBehaviorV2 rp q out ∧\n"
            "    True → True := fun _ => trivial\n"
            "theorem loose_iff_lockstep :\n"
            "    WellFormedV2 p q ∧ BehaviorV2 p q out ∧\n"
            "    RefWellFormedV2 rp q ∧ RefBehaviorV2 rp q out ∧\n"
            "    True ↔ False := by trivial\n"
            "theorem exists_prop_implies_universal :\n"
            "    ∃ P : Prop, P →\n"
            "    SafetyRefinementV2On ProfileV2CanaryDomain encodeProg :=\n"
            "  ⟨False, False.elim⟩\n"
            "theorem exists_bool_implies_universal :\n"
            "    ∃ b : Bool, (b = true) →\n"
            "    SafetyRefinementV2On ProfileV2CanaryDomain encodeProg :=\n"
            "  ⟨false, by decide⟩\n"
            "theorem unparen_trailing_forall_lockstep :\n"
            "    WellFormedV2 p q ∧ BehaviorV2 p q out ∧\n"
            "    RefWellFormedV2 rp q ∧ RefBehaviorV2 rp q out ∧\n"
            "    ∀ out', RefBehaviorV2 rp q out' → out' = out := by trivial\n"
            "theorem inline_record_and_char_witness\n"
            "    (h0 : { args := [], callerMem := ⟨[]⟩ } = q)\n"
            "    (h1 : ':' = ':') :\n"
            "    ReachesResultV2 p { args := [], callerMem := ⟨[]⟩ }\n"
            "      (.fault .undefined) ∧\n"
            "    (∃ ms, RefReachesOutcomeV2 rp q ms .ub) := by trivial\n"
            "theorem over_32_line_header_witness\n"
            + "".join(f"    (b{i} : Nat)\n" for i in range(36))
            + "    : ReachesResultV2 p q (.fault .undefined) ∧\n"
            "      RefReachesOutcomeV2 rp q ms .ub := by trivial\n"
            "end Anneal.MirCorrespondence\n",
            encoding="utf-8",
        )
        mr_dir = root / "correspondence/Anneal/MiniRust"
        mr_dir.mkdir(parents=True)
        (mr_dir / "Align.lean").write_text(
            "namespace Anneal.MiniRust\n"
            "theorem alignUp_aligned : True := trivial\n"
            "end Anneal.MiniRust\n",
            encoding="utf-8",
        )

    def test_live_v2_coverage_fragments_valid(self) -> None:
        frags, errs = v2cov.load_v2_coverage_fragments(ANNEAL_ROOT)
        self.assertEqual(errs, [], f"live V2Coverage errors: {errs}")
        self.assertGreaterEqual(len(frags), 16)
        summary = v2cov.summarize_fragments(frags)
        self.assertGreaterEqual(summary["corresponded_v2"], 5)
        by_scope = summary["corresponded_v2_by_scope"]
        self.assertEqual(
            by_scope["canary_witness"] + by_scope["op_general"],
            summary["corresponded_v2"],
        )
        self.assertGreaterEqual(summary["unbridged_v2"], 0)
        self.assertEqual(
            summary["corresponded_v2"] + summary["unbridged_v2"],
            summary["total"],
        )

    def test_negative_controls_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-v2cov-neg-") as tmp:
            root = Path(tmp) / "anneal"
            v2_dir = root / v2cov.REL_V2_DIR
            shutil.copytree(ANNEAL_ROOT / v2cov.REL_V2_DIR, v2_dir)

            # 0. Missing correspondence/ and fixtures/ dirs fail closed.
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(
                any("missing or symlinked correspondence/" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any(
                    "missing or symlinked tests/corpora/miri_ub/fixtures/" in e
                    for e in errs
                ),
                errs,
            )

            self._seed_stub_validation_trees(root)
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertEqual(errs, [], errs)

            # 1. Invalid cluster directory name fails closed.
            bad_cl = v2_dir / "UnknownCluster"
            bad_cl.mkdir()
            (bad_cl / "bad_op.json").write_text(
                json.dumps({
                    "schema_version": 1,
                    "cluster": "UnknownCluster",
                    "op": "bad_op",
                    "status": "UNBRIDGED_V2",
                    "issue": "https://github.com/google/anneal/issues/90",
                    "litmus_fixture_id": "rust_valid_scalar_arith",
                }),
                encoding="utf-8",
            )
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(any("unknown cluster" in e for e in errs), errs)
            shutil.rmtree(bad_cl)

            # 2. UNBRIDGED_V2 without valid public issue URL fails closed.
            frag = v2_dir / "CoreDispatchV2/endian_byte_conversions_v2.json"
            orig = frag.read_text(encoding="utf-8")
            obj = json.loads(orig)
            obj["issue"] = "not-a-github-url"
            frag.write_text(json.dumps(obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(any("public issue URL" in e for e in errs), errs)
            frag.write_text(orig, encoding="utf-8")

            # 3. Filename / op ID mismatch fails closed.
            obj = json.loads(orig)
            obj["op"] = "different_name"
            frag.write_text(json.dumps(obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(any("must match filename" in e for e in errs), errs)
            frag.write_text(orig, encoding="utf-8")

            # 4. Unexpected schema key fails closed.
            obj = json.loads(orig)
            obj["extra_untracked_key"] = True
            frag.write_text(json.dumps(obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(
                any("unexpected schema keys" in e for e in errs), errs
            )
            frag.write_text(orig, encoding="utf-8")

            # 5. Missing litmus_fixture_id in Tier B sidecars fails closed.
            obj = json.loads(orig)
            obj["litmus_fixture_id"] = "nonexistent_fixture_id"
            frag.write_text(json.dumps(obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(any("not found" in e for e in errs), errs)
            frag.write_text(orig, encoding="utf-8")

            # 6. Bogus/private correspondence_theorem, bool schema_version, and
            # missing scope fail closed; `mutual ... end` and char literals
            # preserve namespaces.
            stub_thms = v2cov.collect_correspondence_theorems(root)
            self.assertIsNotNone(stub_thms)
            self.assertIn(
                "Anneal.MirCorrespondence.after_mutual_witness", stub_thms
            )
            self.assertIn(
                "Anneal.MirCorrespondence.after_char_literal_witness", stub_thms
            )
            self.assertNotIn("after_mutual_witness", stub_thms)
            self.assertNotIn(
                "Anneal.MirCorrespondence.hidden_private_witness", stub_thms
            )

            # Boolean schema_version=true must fail closed (`True == 1` in
            # Python).
            obj = json.loads(orig)
            obj["schema_version"] = True
            frag.write_text(json.dumps(obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(any("schema_version" in e for e in errs), errs)
            frag.write_text(orig, encoding="utf-8")

            # Live tree collects Profile v2 correspondence theorems only
            # (excluding unrelated Anneal.MiniRust.* helper lemmas).
            live_thms = v2cov.collect_correspondence_theorems(ANNEAL_ROOT)
            self.assertIsNotNone(live_thms)
            self.assertIn(
                "Anneal.MirCorrespondence.profileV2CanaryDomain_safetyRefinement",
                live_thms,
            )
            self.assertNotIn("Anneal.MiniRust.alignUp_aligned", live_thms)
            self.assertNotIn("alignUp_aligned", live_thms)

            corr_frag = v2_dir / "PlacesV2/ptr_offset_v2.json"
            corr_orig = corr_frag.read_text(encoding="utf-8")
            corr_obj = json.loads(corr_orig)
            corr_obj["correspondence_theorem"] = (
                "Anneal.MirCorrespondence.nonexistent_bogus_theorem"
            )
            corr_frag.write_text(json.dumps(corr_obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(
                any("nonexistent_bogus_theorem" in e for e in errs), errs
            )
            # Unrelated MiniRust helper lemma must fail closed even as
            # op_general.
            corr_obj = json.loads(corr_orig)
            corr_obj["correspondence_scope"] = "op_general"
            corr_obj["correspondence_theorem"] = "Anneal.MiniRust.alignUp_aligned"
            corr_frag.write_text(json.dumps(corr_obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(
                any("alignUp_aligned" in e for e in errs), errs
            )
            # Non-correspondence helper lemma inside ProfileV2* fails closed.
            corr_obj = json.loads(corr_orig)
            corr_obj["correspondence_scope"] = "canary_witness"
            corr_obj["correspondence_theorem"] = (
                "Anneal.MirCorrespondence.after_mutual_witness"
            )
            corr_frag.write_text(json.dumps(corr_obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(
                any("correspondence judgment" in e for e in errs), errs
            )
            # Canary-domain theorem cannot claim op_general scope.
            corr_obj = json.loads(corr_orig)
            corr_obj["correspondence_scope"] = "op_general"
            corr_frag.write_text(json.dumps(corr_obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(
                any("OP_GENERAL_THEOREM_ALLOWLIST" in e for e in errs), errs
            )
            # Even a neutral-named SafetyRefinementV2On theorem fails closed
            # for op_general unless explicitly allowlisted.
            corr_obj = json.loads(corr_orig)
            corr_obj["correspondence_scope"] = "op_general"
            corr_obj["correspondence_theorem"] = (
                "Anneal.MirCorrespondence.op_general_universal_refinement"
            )
            corr_frag.write_text(json.dumps(corr_obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(
                any("OP_GENERAL_THEOREM_ALLOWLIST" in e for e in errs), errs
            )
            # Explicitly allowlisted universal theorem satisfies op_general.
            _, errs = v2cov.load_v2_coverage_fragments(
                root,
                op_general_allowlist=frozenset({
                    "Anneal.MirCorrespondence.op_general_universal_refinement"
                }),
            )
            self.assertEqual(errs, [], errs)
            # Primed theorem names are captured intact (not truncated to the
            # unprimed stem).
            corr_obj = json.loads(corr_orig)
            corr_obj["correspondence_scope"] = "canary_witness"
            corr_obj["correspondence_theorem"] = (
                "Anneal.MirCorrespondence.primed_witness'"
            )
            corr_frag.write_text(json.dumps(corr_obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertEqual(errs, [], errs)
            corr_obj["correspondence_theorem"] = (
                "Anneal.MirCorrespondence.primed_witness"
            )
            corr_frag.write_text(json.dumps(corr_obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(
                any("not found" in e and "primed_witness" in e for e in errs),
                errs,
            )
            # Theorems whose V2 judgments appear only in binder hypotheses or
            # implication antecedents, negated disproofs, disjunctions,
            # assumption-taking projections, or conservative separations must
            # fail closed.
            for bogus in (
                "Anneal.MirCorrespondence.hyp_only_lockstep",
                "Anneal.MirCorrespondence.hyp_only_universal",
                "Anneal.MirCorrespondence.arrow_hyp_universal",
                "Anneal.MirCorrespondence.forall_hyp_universal",
                "Anneal.MirCorrespondence.negated_biFaultEquiv",
                "Anneal.MirCorrespondence.disj_universal",
                "Anneal.MirCorrespondence.bundle_toOn_proj",
                "Anneal.MirCorrespondence.conservative_separation_witness",
                "Anneal.MirCorrespondence.iff_false_universal",
                "Anneal.MirCorrespondence.eq_false_universal",
                "Anneal.MirCorrespondence.false_implies_universal",
                "Anneal.MirCorrespondence.negated_conjunct_lockstep",
                "Anneal.MirCorrespondence.forall_neg_ref_ub_divergence",
                "Anneal.MirCorrespondence.forall_neg_pos_lockstep",
                "Anneal.MirCorrespondence.wrapped_non_head_lockstep",
                "Anneal.MirCorrespondence.loose_arrow_lockstep",
                "Anneal.MirCorrespondence.loose_iff_lockstep",
                "Anneal.MirCorrespondence.exists_prop_implies_universal",
                "Anneal.MirCorrespondence.exists_bool_implies_universal",
            ):
                corr_obj = json.loads(corr_orig)
                corr_obj["correspondence_scope"] = "canary_witness"
                corr_obj["correspondence_theorem"] = bogus
                corr_frag.write_text(json.dumps(corr_obj), encoding="utf-8")
                _, errs = v2cov.load_v2_coverage_fragments(root)
                self.assertTrue(
                    any(
                        "correspondence judgment" in e
                        or "correspondence or vacuous hypothesis" in e
                        for e in errs
                    ),
                    f"{bogus}: {errs}",
                )
            # Inline record literals (`{ args := [], callerMem := ⟨[]⟩ }`),
            # char literals (`':'`), >32-line headers, and unparenthesized
            # trailing `∧ ∀ ..., ... → ...` conjuncts parse cleanly.
            for valid_extra in (
                "Anneal.MirCorrespondence.inline_record_and_char_witness",
                "Anneal.MirCorrespondence.over_32_line_header_witness",
                "Anneal.MirCorrespondence.unparen_trailing_forall_lockstep",
            ):
                corr_obj = json.loads(corr_orig)
                corr_obj["correspondence_scope"] = "canary_witness"
                corr_obj["correspondence_theorem"] = valid_extra
                corr_frag.write_text(json.dumps(corr_obj), encoding="utf-8")
                _, errs = v2cov.load_v2_coverage_fragments(root)
                self.assertEqual(errs, [], f"{valid_extra}: {errs}")
            corr_obj = json.loads(corr_orig)
            corr_obj.pop("correspondence_scope", None)
            corr_frag.write_text(json.dumps(corr_obj), encoding="utf-8")
            _, errs = v2cov.load_v2_coverage_fragments(root)
            self.assertTrue(any("correspondence_scope" in e for e in errs), errs)
            corr_frag.write_text(corr_orig, encoding="utf-8")

    def test_monotonic_ratchet_catches_deletion_downgrade_and_corrupt_base(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-v2cov-mono-") as tmp:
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
            shutil.copytree(
                ANNEAL_ROOT / v2cov.REL_V2_DIR, repo / v2cov.REL_V2_DIR
            )
            self._seed_stub_validation_trees(repo)
            subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
            subprocess.run(
                ["git", "-C", str(repo), "commit", "-q", "-m", "base"],
                check=True,
            )

            # Invalid base_ref must fail closed.
            bad_ref_errs = v2cov.check_v2_coverage_monotonic(
                repo, "refs/heads/does-not-exist"
            )
            self.assertTrue(
                any("invalid base_ref" in e for e in bad_ref_errs), bad_ref_errs
            )

            # Corrupt JSON in a base commit must fail closed (not skip).
            bad_p = repo / v2cov.REL_V2_DIR / "EvalStep/target_endian_layout_v2.json"
            good_text = bad_p.read_text(encoding="utf-8")
            bad_p.write_text("{corrupt-json", encoding="utf-8")
            subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
            subprocess.run(
                ["git", "-C", str(repo), "commit", "-q", "-m", "corrupt"],
                check=True,
            )
            bad_p.write_text(good_text, encoding="utf-8")
            corrupt_errs = v2cov.check_v2_coverage_monotonic(repo, "HEAD")
            self.assertTrue(
                any("invalid JSON in base" in e for e in corrupt_errs),
                corrupt_errs,
            )
            subprocess.run(
                ["git", "-C", str(repo), "reset", "--hard", "HEAD~1", "-q"],
                check=True,
            )

            # Downgrade one CORRESPONDED_V2 -> UNBRIDGED_V2 and delete another.
            corr_p = repo / v2cov.REL_V2_DIR / "PlacesV2/ptr_offset_v2.json"
            corr_obj = json.loads(corr_p.read_text(encoding="utf-8"))
            corr_obj["status"] = "UNBRIDGED_V2"
            corr_obj.pop("correspondence_theorem", None)
            corr_obj.pop("correspondence_scope", None)
            corr_obj["issue"] = "https://github.com/google/anneal/issues/47"
            corr_p.write_text(json.dumps(corr_obj, indent=2) + "\n", encoding="utf-8")

            del_p = repo / v2cov.REL_V2_DIR / "CoreDispatchV2/endian_byte_conversions_v2.json"
            del_p.unlink()

            errs = v2cov.check_v2_coverage_monotonic(repo, "HEAD")
            self.assertTrue(any("monotonic-status" in e for e in errs), errs)
            self.assertTrue(any("monotonic-ids" in e for e in errs), errs)

            waived = v2cov.check_v2_coverage_monotonic(
                repo,
                "HEAD",
                id_waivers=("endian_byte_conversions_v2",),
                status_waivers=("ptr_offset_v2",),
            )
            self.assertEqual(waived, [])

            # Flag-like base_ref must fail closed before reaching git rev-parse.
            flag_errs = v2cov.check_v2_coverage_monotonic(repo, "--all")
            self.assertTrue(
                any("invalid base_ref" in e for e in flag_errs), flag_errs
            )

    def test_monotonic_ratchet_works_in_git_subdirectory(self) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-v2cov-sub-") as tmp:
            repo = Path(tmp) / "parent_repo"
            sub = repo / "anneal"
            sub.mkdir(parents=True)
            subprocess.run(["git", "-C", str(repo), "init", "-q"], check=True)
            subprocess.run(
                ["git", "-C", str(repo), "config", "user.email", "test@google.com"],
                check=True,
            )
            subprocess.run(
                ["git", "-C", str(repo), "config", "user.name", "Test"],
                check=True,
            )
            shutil.copytree(
                ANNEAL_ROOT / v2cov.REL_V2_DIR, sub / v2cov.REL_V2_DIR
            )
            self._seed_stub_validation_trees(sub)
            subprocess.run(["git", "-C", str(repo), "add", "."], check=True)
            subprocess.run(
                ["git", "-C", str(repo), "commit", "-q", "-m", "base"],
                check=True,
            )
            self.assertEqual(v2cov.check_v2_coverage_monotonic(sub, "HEAD"), [])
            # Empty base_ref via CLI must fail closed (never silently skip).
            self.assertEqual(
                v2cov.main(["--anneal-root", str(sub), "--check-monotonic", ""]),
                1,
            )
            (sub / v2cov.REL_V2_DIR / "CoreDispatchV2/endian_byte_conversions_v2.json").unlink()
            errs = v2cov.check_v2_coverage_monotonic(sub, "HEAD")
            self.assertTrue(any("monotonic-ids" in e for e in errs), errs)

    def test_scope_validator_rejects_unparen_quantifier_and_control_flow_leakage(
        self,
    ) -> None:
        # Unparenthesized ∀/∃ binds looser than ∧ in Lean 4; conjuncts inside
        # its body must never leak out as top-level positive lockstep atoms.
        vacuous_forall = (
            "theorem t : True ∧ ∀ (_ : False), True ∧ "
            "WellFormedV2 p q ∧ BehaviorV2 p q out ∧ "
            "RefWellFormedV2 rp q ∧ RefBehaviorV2 rp q out"
        )
        self.assertIsNotNone(
            v2cov._validate_theorem_scope("t", vacuous_forall, "canary_witness")
        )
        vacuous_exists = (
            "theorem t : True ∧ ∃ (_ : True), "
            "WellFormedV2 p q ∧ BehaviorV2 p q out ∧ "
            "RefWellFormedV2 rp q ∧ RefBehaviorV2 rp q out"
        )
        self.assertIsNotNone(
            v2cov._validate_theorem_scope("t", vacuous_exists, "canary_witness")
        )
        # Depth-0 if/then/else (and parenthesized control-flow conjuncts) must
        # never bypass lockstep or universal scope validation.
        if_bypass = (
            "theorem t : if False then True ∧ "
            "WellFormedV2 p q ∧ BehaviorV2 p q out ∧ "
            "RefWellFormedV2 rp q ∧ RefBehaviorV2 rp q out ∧ True else True"
        )
        self.assertIsNotNone(
            v2cov._validate_theorem_scope("t", if_bypass, "canary_witness")
        )
        paren_if_bypass = (
            "theorem t : True ∧ (if False then "
            "WellFormedV2 p q ∧ BehaviorV2 p q out ∧ "
            "RefWellFormedV2 rp q ∧ RefBehaviorV2 rp q out else True)"
        )
        self.assertIsNotNone(
            v2cov._validate_theorem_scope(
                "t", paren_if_bypass, "canary_witness"
            )
        )
        # Vacuous False binder on a negated RefReachesOutcomeV2 conjunct must
        # not count as a genuine conservative-UB witness.
        vacuous_neg_ub = (
            "theorem t : ReachesResultV2 p q (.fault .undefined) ∧ "
            "∀ (_ : False), ¬ RefReachesOutcomeV2 rp q .ub"
        )
        self.assertIsNotNone(
            v2cov._validate_theorem_scope("t", vacuous_neg_ub, "canary_witness")
        )
        # Legitimate trailing unparenthesized ∀ conjunct still passes.
        valid_trailing_forall = (
            "theorem t : WellFormedV2 p q ∧ BehaviorV2 p q out ∧ "
            "RefWellFormedV2 rp q ∧ RefBehaviorV2 rp q out ∧ "
            "∀ k, k ≠ .undefined → True"
        )
        self.assertIsNone(
            v2cov._validate_theorem_scope(
                "t", valid_trailing_forall, "canary_witness"
            )
        )

    def test_collect_theorems_preserves_question_and_bang_identifiers(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-v2cov-qbang-") as tmp:
            root = Path(tmp)
            lean_dir = root / "correspondence/Anneal/MirCorrespondence"
            lean_dir.mkdir(parents=True)
            (lean_dir / "ProfileV2Extra.lean").write_text(
                "namespace Anneal.MirCorrespondence\n"
                "theorem readPtrProv?_map_uniform :\n"
                "    WellFormedV2 p q ∧ BehaviorV2 p q out ∧\n"
                "    RefWellFormedV2 rp q ∧ RefBehaviorV2 rp q out := by\n"
                "  trivial\n"
                "lemma checkedOp!_corresponds :\n"
                "    ReachesResultV2 p q (.fault .undefined) ∧\n"
                "    RefReachesOutcomeV2 rp q .ub := by\n"
                "  trivial\n"
                "end Anneal.MirCorrespondence\n",
                encoding="utf-8",
            )
            thms = v2cov.collect_correspondence_theorems(root)
            self.assertIn(
                "Anneal.MirCorrespondence.readPtrProv?_map_uniform", thms
            )
            self.assertIn(
                "Anneal.MirCorrespondence.checkedOp!_corresponds", thms
            )
            self.assertIsNone(
                v2cov._validate_theorem_scope(
                    "Anneal.MirCorrespondence.readPtrProv?_map_uniform",
                    thms["Anneal.MirCorrespondence.readPtrProv?_map_uniform"],
                    "canary_witness",
                )
            )
            self.assertIsNone(
                v2cov._validate_theorem_scope(
                    "Anneal.MirCorrespondence.checkedOp!_corresponds",
                    thms["Anneal.MirCorrespondence.checkedOp!_corresponds"],
                    "canary_witness",
                )
            )


if __name__ == "__main__":
    unittest.main()
