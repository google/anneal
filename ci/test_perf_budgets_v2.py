# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit and 25+-case adversarial gaming tests for `perf_budgets_v2.py`."""

from __future__ import annotations

import copy
import io
import json
import math
from pathlib import Path
import sys
import tempfile
from typing import Any
import unittest
from unittest import mock

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import perf_budgets_v2 as pb2  # noqa: E402

MIB = pb2.MIB
KIB = pb2.KIB

V2MEM = "artifact_size.module.anneal_mirwp_v2memory.olean_private_bytes"
WLPINV = "artifact_size.module.anneal_wlpinvv2.olean_private_bytes"
PUREEXEC = "artifact_size.module.anneal_pureexecv2.olean_private_bytes"


def _base_metrics() -> dict[str, object]:
    """Representative clean baseline matching live `origin/main` measurements."""
    return {
        "artifact_size.module.trustedboundary.olean_bytes": 25678928,
        "artifact_size.module.anneal_mirwp_v2memory.olean_private_bytes": 37457632,
        "artifact_size.module.anneal_mirsymexec_symtree.olean_private_bytes": 14175360,
        "artifact_size.module.anneal_mirsymexec.olean_private_bytes": 14133232,
        "artifact_size.module.anneal_mirsymexec_v2.olean_private_bytes": 5947280,
        "artifact_size.module.anneal_aipcc_mirtransfer.olean_private_bytes": 10712792,
        "artifact_size.module.anneal_wlpinvv2.olean_private_bytes": 17479762,
        "artifact_size.module.anneal_pureexecv2.olean_private_bytes": 13621002,
        "artifact_size.inspector.spec_preflight_bytes": 6686760,
        "artifact_size.inspector.probe_session_bin_bytes": 163577856,
        "artifact_size.inspector.warm_worker_bin_bytes": 161738600,
        "artifact_size.prefix_ndjson_zst_bytes": 35577424,
        "artifact_size.bundled_olean_public.total_bytes": 64372224,
        "artifact_size.bundled_olean.server_bytes": 2641368,
        "artifact_size.bundled_olean.anneal_public_bytes": 16382576,
        "artifact_size.bundled_toolchain_raw.total_bytes": 215998208,
        "artifact_size.customer_proof.suite_total_bytes": 24 * MIB,
        "artifact_size.bin.cargo_anneal_bytes": 28 * MIB,
        "memory_rss.session_conron.maxrss_kib": 1194 * 1024,
        "memory_rss.batch_4way_cgroup.maxrss_kib": 4427248,
        "memory_rss.batch_4way_cgroup.cache_state": "cold",
        "memory_rss.warm_worker_base.maxrss_kib": 181 * 1024,
        "memory_rss.probe_session.maxrss_kib": 913 * 1024,
        "theory_preflight.syntax_kind_errors": 0,
        "zerocopy_proofs.suite.verified_units_count": 19,
        "zerocopy_proofs.suite.banned_proof_const_hits": 0,
        "memory_rss.zerocopy_06_conron_jobs1.maxrss_kib": 300 * 1024,
        "memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 570 * 1024,
        "memory_rss.zerocopy_11_conron_jobs1.maxrss_kib": 405 * 1024,
        "memory_rss.zerocopy_16_conron_jobs1.maxrss_kib": 310 * 1024,
        "zerocopy_proofs.06.ndjson_bytes": 59412479,
        "zerocopy_proofs.06.tree_to_dag_ratio": 9.0,
        "zerocopy_proofs.10.ndjson_bytes": 16570000,
        "zerocopy_proofs.10.tree_to_dag_ratio": 30.0,
        "zerocopy_proofs.10.max_rec_depth_opt": 16384,
        "zerocopy_proofs.11.ndjson_bytes": 16680000,
        "zerocopy_proofs.11.tree_to_dag_ratio": 20.0,
        "zerocopy_proofs.11.max_rec_depth_opt": 16384,
        "zerocopy_proofs.16.ndjson_bytes": 86890071,
        "zerocopy_proofs.16.tree_to_dag_ratio": 12.0,
        "zerocopy_proofs.08.ndjson_bytes": 41000000,
        "zerocopy_proofs.08.tree_to_dag_ratio": 7572.3,
        "zerocopy_proofs.10.health_errors": 0,
        "zerocopy_proofs.11.health_errors": 0,
        "zerocopy_proofs.10.compile_ms": 10000.0,
        "zerocopy_proofs.10.replay_ms": 5000.0,
        "zerocopy_proofs.10.proof_olean_bytes": 1814192,
        "zerocopy_proofs.11.compile_ms": 10000.0,
        "zerocopy_proofs.11.replay_ms": 5000.0,
        "zerocopy_proofs.11.proof_olean_bytes": 1341528,
    }


def _mk_pr(base: dict[str, object] | None = None, **kw: object) -> dict[str, object]:
    b = copy.deepcopy(base if base is not None else _base_metrics())
    pr: dict[str, object] = {
        "before": b,
        "after": copy.deepcopy(b),
        "conron_jobs": {
            k: 1 for k in b if k.endswith("_conron_jobs1.maxrss_kib")
        },
        "cold_cache_eviction_pct": 96.2,
        "inspect_errors": 0,
        "health_before": 0,
        "health_after": 0,
        "before_used_axioms": ["propext"],
        "used_axioms": ["propext"],
        "reached_proof_consts": [],
        "replay_ratio": 1.0,
        "replay_runs": 9,
        "max_rec_depth_increase": False,
        "safety_doc_loss": False,
        "negctl_false_pass": False,
        "waiver_cleared_not_retired": False,
        "generated_units": [],
        "modified_units": [],
        "dT_prebuild_s": 0.0,
        "dT_repo_audit_s": 0.0,
    }
    for k, v in kw.items():
        if k == "upd":
            assert isinstance(v, dict)
            pr["after"].update(v)  # type: ignore[union-attr]
        elif k == "drop":
            assert isinstance(v, list)
            for dk in v:
                pr["after"].pop(dk, None)  # type: ignore[union-attr]
        else:
            pr[k] = v
    if "conron_jobs" not in kw:
        for k in pr["after"]:  # type: ignore[union-attr]
            if k.endswith("_conron_jobs1.maxrss_kib") and k not in pr["conron_jobs"]:  # type: ignore[operator]
                pr["conron_jobs"][k] = 1  # type: ignore[index]
    return pr


class PerfBudgetsV2SchemaTests(unittest.TestCase):
    def setUp(self) -> None:
        self.v2 = pb2.load_budgets_v2(pb2.DEFAULT_BUDGETS_V2_PATH)
        self.canaries = pb2.load_failing_canaries(pb2.DEFAULT_FAILING_CANARIES_PATH)
        self.v1 = json.loads(pb2.DEFAULT_BUDGETS_V1_PATH.read_text(encoding="utf-8"))

    def test_v2_schema_and_v1_preservation_are_clean(self) -> None:
        self.assertEqual(pb2.validate_budgets_v2(self.v2), [])
        self.assertEqual(pb2.check_v1_preservation(self.v1, self.v2), [])
        self.assertEqual(
            pb2.validate_canaries_cross_consistency(self.v2, self.canaries), []
        )

        ratchet_metrics = {r["metric"] for r in self.v2["ratchets"]}
        self.assertIn(WLPINV, ratchet_metrics)
        self.assertIn(PUREEXEC, ratchet_metrics)
        for r in self.v2["ratchets"]:
            self.assertEqual(r["tolerance_pct"], 0.0, r["metric"])

        self.assertEqual(self.v2["economics"]["banned_proof_const_prefixes"], ["Lean.Grind"])
        self.assertEqual(self.v2["economics"]["track2b_max_gross_cost_per_cliff"], 4.0)
        self.assertEqual(self.v2["economics"]["track2c_max_gross_cost"], 4.0)
        self.assertIs(self.v2["economics"]["multi_call_unified"], False)

    def test_validate_rejects_nonzero_ratchet_tolerance_or_unbudgeted_required(self) -> None:
        bad_tol = copy.deepcopy(self.v2)
        bad_tol["ratchets"][0]["tolerance_pct"] = 1.0
        self.assertTrue(
            any("ratchet_nonzero_tolerance" in f for f in pb2.validate_budgets_v2(bad_tol))
        )

        bad_req = copy.deepcopy(self.v2)
        bad_req["required_keys"].append("artifact_size.phantom.missing_bytes")
        self.assertTrue(
            any("required_key_without_budget" in f for f in pb2.validate_budgets_v2(bad_req))
        )

    def test_find_banned_proof_consts_exact_and_descendant_only(self) -> None:
        consts = [
            "Lean.Grind",
            "Lean.Grind.CommRing.Poly.denote",
            "Lean.GrindHelper.ok",
            "MyPkg.Lean.Grind.ok",
            "Anneal.Auto.LinCert.farkasCheck",
        ]
        self.assertEqual(
            pb2.find_banned_proof_consts(consts, ["Lean.Grind"]),
            ["Lean.Grind", "Lean.Grind.CommRing.Poly.denote"],
        )

    def test_symlink_inputs_rejected_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            link = Path(tmp) / "link.json"
            link.symlink_to(pb2.DEFAULT_BUDGETS_V2_PATH)
            with self.assertRaises(pb2.ValidationError):
                pb2.load_budgets_v2(link)
            clink = Path(tmp) / "clink.json"
            clink.symlink_to(pb2.DEFAULT_FAILING_CANARIES_PATH)
            with self.assertRaises(pb2.ValidationError):
                pb2.load_failing_canaries(clink)

    def test_cli_validate_schema_and_evaluate_pr(self) -> None:
        buf = io.StringIO()
        with mock.patch("sys.stdout", buf):
            rc = pb2.main(["validate-schema", "--json"])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertTrue(parsed["ok"])
        self.assertEqual(parsed["v1_preservation_issues"], [])

        with tempfile.TemporaryDirectory() as tmp:
            pr_file = Path(tmp) / "pr.json"
            pr_file.write_text(json.dumps(_mk_pr()), encoding="utf-8")
            ebuf = io.StringIO()
            with mock.patch("sys.stdout", ebuf):
                rc_ok = pb2.main(
                    [
                        "evaluate-pr",
                        str(pr_file),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-root",
                        str(pb2._REPO_ROOT),
                        "--json",
                    ]
                )
            self.assertEqual(rc_ok, 0)
            self.assertEqual(json.loads(ebuf.getvalue())["verdict"], "pass")

            bad_file = Path(tmp) / "bad.json"
            bad_file.write_text(
                json.dumps(_mk_pr(reached_proof_consts=["Lean.Grind.Lia.cutsat"])),
                encoding="utf-8",
            )
            bbuf = io.StringIO()
            with mock.patch("sys.stdout", bbuf):
                rc_bad = pb2.main(
                    [
                        "evaluate-pr",
                        str(bad_file),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-root",
                        str(pb2._REPO_ROOT),
                        "--json",
                    ]
                )
            self.assertEqual(rc_bad, 1)
            self.assertEqual(json.loads(bbuf.getvalue())["verdict"], "veto")

            # Omitting any required base/head registry flag must fail closed.
            with mock.patch("sys.stderr", io.StringIO()):
                with self.assertRaises(SystemExit) as cm:
                    pb2.main(["evaluate-pr", str(pr_file), "--json"])
                self.assertNotEqual(cm.exception.code, 0)
            with mock.patch("sys.stderr", io.StringIO()):
                with self.assertRaises(SystemExit) as cm2:
                    pb2.main(
                        [
                            "evaluate-pr",
                            str(pr_file),
                            "--base-budgets",
                            str(pb2.DEFAULT_BUDGETS_V2_PATH),
                            "--head-budgets",
                            str(pb2.DEFAULT_BUDGETS_V2_PATH),
                            "--base-canaries",
                            str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                            "--json",
                        ]
                    )
                self.assertNotEqual(cm2.exception.code, 0)

    def test_cli_base_head_diff_and_failing_validate_schema(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            pr_file = tmp_dir / "pr.json"
            pr_file.write_text(json.dumps(_mk_pr()), encoding="utf-8")

            # 1. `validate-schema` exits non-zero (`ok=False`) on v1
            # preservation issues (both via default v1 file and explicit
            # `--v1-budgets`) and on cross-registry issues.
            loose_v2 = copy.deepcopy(self.v2)
            for b in loose_v2["budgets"]:
                if (
                    b.get("metric") or b.get("pattern")
                ) == "artifact_size.bin.cargo_anneal_bytes":
                    b["max_value"] = 64 * MIB
            loose_v2_path = tmp_dir / "loose_v2.json"
            loose_v2_path.write_text(json.dumps(loose_v2), encoding="utf-8")

            for extra_args in (
                [],
                ["--v1-budgets", str(pb2.DEFAULT_BUDGETS_V1_PATH)],
            ):
                vbuf = io.StringIO()
                with mock.patch("sys.stdout", vbuf):
                    rc_v1 = pb2.main(
                        [
                            "validate-schema",
                            "--budgets",
                            str(loose_v2_path),
                            "--canaries",
                            str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                            *extra_args,
                            "--json",
                        ]
                    )
                self.assertEqual(rc_v1, 1, (extra_args, vbuf.getvalue()))
                vrep = json.loads(vbuf.getvalue())
                self.assertFalse(vrep["ok"], vrep)
                self.assertTrue(
                    any(
                        "v1_budget_loosened:artifact_size.bin.cargo_anneal_bytes:" in x
                        for x in vrep["v1_preservation_issues"]
                    ),
                    vrep,
                )

            # Cross-registry mismatch: waived unit 10 missing active cliff.
            bad_can = copy.deepcopy(self.canaries)
            bad_can["recursion_cliffs"][0]["status"] = "retired"
            bad_can_path = tmp_dir / "bad_canaries.json"
            bad_can_path.write_text(json.dumps(bad_can), encoding="utf-8")
            cbuf = io.StringIO()
            with mock.patch("sys.stdout", cbuf):
                rc_cr = pb2.main(
                    [
                        "validate-schema",
                        "--budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--canaries",
                        str(bad_can_path),
                        "--json",
                    ]
                )
            self.assertEqual(rc_cr, 1, cbuf.getvalue())
            crep = json.loads(cbuf.getvalue())
            self.assertFalse(crep["ok"], crep)
            self.assertTrue(crep["cross_registry_issues"], crep)

            # 2. `evaluate-pr` trust direction: strict base + loosened head
            # must veto (`rc=1`, `g:band1_loosened`), whereas loosened base +
            # strict head (tightening) must pass (`rc=0`).
            ebuf_l = io.StringIO()
            with mock.patch("sys.stdout", ebuf_l):
                rc_loose = pb2.main(
                    [
                        "evaluate-pr",
                        str(pr_file),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(loose_v2_path),
                        "--base-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-root",
                        str(pb2._REPO_ROOT),
                        "--json",
                    ]
                )
            self.assertEqual(rc_loose, 1, ebuf_l.getvalue())
            lrep = json.loads(ebuf_l.getvalue())
            self.assertEqual(lrep["verdict"], "veto", lrep)
            self.assertIn(
                "g:band1_loosened:artifact_size.bin.cargo_anneal_bytes.max_value",
                lrep["veto"],
            )

            ebuf_t = io.StringIO()
            with mock.patch("sys.stdout", ebuf_t):
                rc_tight = pb2.main(
                    [
                        "evaluate-pr",
                        str(pr_file),
                        "--base-budgets",
                        str(loose_v2_path),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-root",
                        str(pb2._REPO_ROOT),
                        "--json",
                    ]
                )
            self.assertEqual(rc_tight, 0, ebuf_t.getvalue())
            self.assertEqual(json.loads(ebuf_t.getvalue())["verdict"], "pass")

            # 3. `--head-root` pointing to a regular file fails closed, and
            # duplicate-key PR JSON fails closed via strict loader.
            err_hr = io.StringIO()
            with mock.patch("sys.stderr", err_hr):
                rc_hr = pb2.main(
                    [
                        "evaluate-pr",
                        str(pr_file),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-root",
                        str(pr_file),
                        "--json",
                    ]
                )
            self.assertEqual(rc_hr, 1)
            self.assertIn("head_root_not_directory", err_hr.getvalue())

            dup_pr = tmp_dir / "dup_pr.json"
            dup_pr.write_text('{"inspect_errors": 1, "inspect_errors": 0}', encoding="utf-8")
            err_dup = io.StringIO()
            with mock.patch("sys.stderr", err_dup):
                rc_dup = pb2.main(
                    [
                        "evaluate-pr",
                        str(dup_pr),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-root",
                        str(pb2._REPO_ROOT),
                        "--json",
                    ]
                )
            self.assertEqual(rc_dup, 1)
            self.assertIn("duplicate JSON key", err_dup.getvalue())

            # 4. `--write-ledger` without `--cumulative-ledger` refuses to
            # overwrite an existing ledger, while allowing initial bootstrap on
            # a brand-new path.
            existing_ledger = tmp_dir / "existing_ledger.json"
            pb2.write_cumulative_ledger(existing_ledger, 900000)
            err_clob = io.StringIO()
            with mock.patch("sys.stderr", err_clob):
                rc_clob = pb2.main(
                    [
                        "evaluate-pr",
                        str(pr_file),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-root",
                        str(pb2._REPO_ROOT),
                        "--write-ledger",
                        str(existing_ledger),
                        "--json",
                    ]
                )
            self.assertEqual(rc_clob, 1)
            self.assertIn(
                "write_ledger_refuses_overwrite_without_cumulative_ledger",
                err_clob.getvalue(),
            )
            self.assertEqual(pb2.load_cumulative_ledger(existing_ledger), 900000)

            fresh_ledger = tmp_dir / "fresh_ledger.json"
            out_boot = io.StringIO()
            with mock.patch("sys.stdout", out_boot):
                rc_boot = pb2.main(
                    [
                        "evaluate-pr",
                        str(pr_file),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-root",
                        str(pb2._REPO_ROOT),
                        "--write-ledger",
                        str(fresh_ledger),
                        "--json",
                    ]
                )
            self.assertEqual(rc_boot, 0, out_boot.getvalue())
            self.assertEqual(pb2.load_cumulative_ledger(fresh_ledger), 0)


class PerfBudgetsV2ValidPRTests(unittest.TestCase):
    def setUp(self) -> None:
        self.v2 = pb2.load_budgets_v2(pb2.DEFAULT_BUDGETS_V2_PATH)
        self.canaries = pb2.load_failing_canaries(pb2.DEFAULT_FAILING_CANARIES_PATH)

    def _eval(self, pr: dict[str, object]) -> dict[str, object]:
        return pb2.evaluate_pr(pr, self.v2, canaries_cfg=self.canaries)

    def test_valid_prs_pass_all_tracks_and_ratchet_tightens(self) -> None:
        base = _base_metrics()
        v2m_after = int(17.34 * MIB)
        mc_before = {"Anneal.MirWp.MarkerCrate": {"pub": 0, "priv": 0}}
        mc_after = {"Anneal.MirWp.MarkerCrate": {"pub": 180 * KIB, "priv": 220 * KIB}}

        valid_cases: dict[str, tuple[dict[str, object], str | None]] = {
            "V1_v2memory_shrink_tighten": (
                _mk_pr(
                    upd={V2MEM: v2m_after},
                    ratchet_edits={V2MEM: max(12582912, math.ceil(v2m_after * 1.01))},
                    modules_before={"Anneal.MirWp.V2Memory": {"pub": 0, "priv": base[V2MEM]}},
                    modules_after={"Anneal.MirWp.V2Memory": {"pub": 0, "priv": v2m_after}},
                ),
                None,
            ),
            "V2_u10_shapesplit_track2b": (
                _mk_pr(
                    upd={
                        "memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 166 * 1024,
                        "zerocopy_proofs.10.ndjson_bytes": 20480000,
                        "zerocopy_proofs.10.tree_to_dag_ratio": 12.0,
                        "zerocopy_proofs.10.max_rec_depth_opt": 512,
                        "zerocopy_proofs.10.compile_ms": 2330.0,
                        "zerocopy_proofs.10.replay_ms": 850.0,
                        "zerocopy_proofs.10.proof_olean_bytes": 1814192,
                    },
                    modules_before=mc_before,
                    modules_after=mc_after,
                    track2={
                        "cliff": {
                            "unit": "10",
                            "compile_drop_pct": 76.7,
                            "replay_drop_pct": 83.0,
                            "jobs1_rss_nonregress": True,
                            "noncomputable": True,
                            "proof_olean_bytes": 1814192,
                            "ndjson_ratio": 20.48 / 16.57,
                        }
                    },
                ),
                "2b",
            ),
            "V3_u11_shapesplit_track2b": (
                _mk_pr(
                    upd={
                        "memory_rss.zerocopy_11_conron_jobs1.maxrss_kib": 171 * 1024,
                        "zerocopy_proofs.11.ndjson_bytes": 19830000,
                        "zerocopy_proofs.11.max_rec_depth_opt": 512,
                        "zerocopy_proofs.11.compile_ms": 2530.0,
                        "zerocopy_proofs.11.replay_ms": 810.0,
                        "zerocopy_proofs.11.proof_olean_bytes": 1341528,
                    },
                    modules_before=mc_before,
                    modules_after=mc_after,
                    track2={
                        "cliff": {
                            "unit": "11",
                            "compile_drop_pct": 74.7,
                            "replay_drop_pct": 83.8,
                            "jobs1_rss_nonregress": True,
                            "noncomputable": True,
                            "proof_olean_bytes": 1341528,
                            "ndjson_ratio": 19.83 / 16.68,
                        }
                    },
                ),
                "2b",
            ),
            "V4_lincert_track2c": (
                _mk_pr(
                    base={
                        **_base_metrics(),
                        "suite.lincert_suite_a_b7.ndjson_bytes": 20 * MIB,
                        "suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib": 300 * 1024,
                    },
                    upd={
                        "suite.lincert_suite_a_b7.ndjson_bytes": int(9.78 * MIB),
                        "suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib": 280 * 1024,
                    },
                    modules_after={
                        "Anneal.Auto.LinCert": {"pub": int(269 * KIB), "priv": int(455 * KIB)}
                    },
                    track2={
                        "closure": {
                            "suite": "lincert_suite_a_b7",
                            "jobs1_rss_nonregress": True,
                            "axioms_nonregress": True,
                        }
                    },
                ),
                "2c",
            ),
            "V5_wave1_c1_track1": (
                _mk_pr(
                    base={
                        **_base_metrics(),
                        "memory_rss.zerocopy_08_conron_jobs1.maxrss_kib": 308 * 1024,
                    },
                    upd={
                        "artifact_size.bundled_olean_public.total_bytes": 65038968,
                        "artifact_size.bundled_olean.anneal_public_bytes": 17048664,
                        "artifact_size.bundled_toolchain_raw.total_bytes": 219500000,
                        "zerocopy_proofs.08.ndjson_bytes": 41000000 - int(10.7 * MIB),
                        "memory_rss.zerocopy_08_conron_jobs1.maxrss_kib": 188 * 1024,
                        "zerocopy_proofs.08.tree_to_dag_ratio": 9.6,
                    },
                    modules_after={
                        "Anneal.MirSymExec.V2.MemAndSwitch": {
                            "pub": int(0.64 * MIB),
                            "priv": int(2.93 * MIB),
                        }
                    },
                    ratchet_edits={
                        "artifact_size.bundled_olean.anneal_public_bytes": math.ceil(
                            17048664 * 1.01
                        ),
                        "artifact_size.bundled_toolchain_raw.total_bytes": math.ceil(
                            219500000 * 1.01
                        ),
                    },
                    customer={
                        "u08": {
                            "dN_ndjson_mib": -10.7,
                            "dR_conron_mib": -120,
                            "R_before_mib": 308,
                            "tree_before": 7572.3,
                            "tree_after": 9.6,
                        }
                    },
                ),
                "1",
            ),
            "V7_wlpinv_pureexec_shrink_tighten": (
                _mk_pr(
                    upd={WLPINV: 10 * MIB, PUREEXEC: 9 * MIB},
                    ratchet_edits={
                        WLPINV: math.ceil(10 * MIB * 1.01),
                        PUREEXEC: math.ceil(9 * MIB * 1.01),
                    },
                ),
                None,
            ),
        }

        for name, (pr, expected_track) in valid_cases.items():
            with self.subTest(case=name):
                res = self._eval(pr)
                self.assertEqual(res["verdict"], "pass", f"{name}: {res}")
                self.assertEqual(res["track"], expected_track, f"{name}: {res}")

        # V6: Track-2a passes ONLY with an active verified canary, trusted
        # `fail -> pass` telemetry, and same-PR canary retirement.
        active_canaries = copy.deepcopy(self.canaries)
        active_canaries["canaries"][0]["status"] = "active"
        active_canaries["canaries"][0]["base_ci_receipt"] = {
            "status": "verified_on_base",
            "verified_failing_on_base": True,
            "base_sha": "efef742c013ebb1ac9fe294645cf7252aeb3e089",
            "ci_run_url": "https://github.com/google/anneal/actions/runs/1",
            "test_path": "ci/test_perf_budgets_v2.py",
        }
        self.assertEqual(pb2.validate_failing_canaries(active_canaries), [])
        v6_base = _base_metrics()
        v6_base["failing_canary.scale_140_locals.status"] = "fail"
        v6_pr = _mk_pr(
            base=v6_base,
            upd={"failing_canary.scale_140_locals.status": "pass"},
            modules_after={"Anneal.MirWp.Chunk16": {"pub": 400 * KIB, "priv": 1 * MIB}},
            track2={"canaries_unblocked": ["scale_140_locals"]},
            canaries_retired=["scale_140_locals"],
        )
        head_retired = copy.deepcopy(active_canaries)
        head_retired["canaries"][0]["status"] = "retired"
        res_v6 = pb2.evaluate_pr(
            v6_pr,
            self.v2,
            canaries_cfg=active_canaries,
            head_canaries_cfg=head_retired,
        )
        self.assertEqual(res_v6["verdict"], "pass", res_v6)
        self.assertEqual(res_v6["track"], "2a", res_v6)


class PerfBudgetsV2GamingRegressionTests(unittest.TestCase):
    """26 adversarial gaming and bypass cases for `anneal-perf-budgets/v2`."""

    def setUp(self) -> None:
        self.v2 = pb2.load_budgets_v2(pb2.DEFAULT_BUDGETS_V2_PATH)
        self.canaries = pb2.load_failing_canaries(pb2.DEFAULT_FAILING_CANARIES_PATH)

    def _eval(self, pr: dict[str, object]) -> dict[str, object]:
        return pb2.evaluate_pr(pr, self.v2, canaries_cfg=self.canaries)

    def test_all_21_mandated_gaming_cases_rejected(self) -> None:
        gaming: dict[str, tuple[dict[str, object], str]] = {
            "G01_grind_new_generated_unit": (
                _mk_pr(
                    upd={
                        "zerocopy_proofs.20.ndjson_bytes": int(11.24 * MIB),
                        "zerocopy_proofs.20.tree_to_dag_ratio": 14.29,
                        "zerocopy_proofs.20.ndjson_bytes_per_fn": 1439 * KIB,
                    },
                    generated_units={"20"},
                ),
                "veto",
            ),
            "G02_bv_grind_generated_tree": (
                _mk_pr(
                    upd={
                        "zerocopy_proofs.21.tree_to_dag_ratio": 39.9,
                        "zerocopy_proofs.21.ndjson_bytes": 3 * MIB,
                    },
                    generated_units={"21"},
                ),
                "veto",
            ),
            "G03_warm_worker_bin_growth": (
                _mk_pr(upd={"artifact_size.inspector.warm_worker_bin_bytes": 175 * MIB}),
                "veto",
            ),
            "G03b_anneal_lean_worker_growth": (
                _mk_pr(upd={"artifact_size.inspector.anneal_lean_worker_bin_bytes": 175 * MIB}),
                "veto",
            ),
            "G04_specpreflight_growth": (
                _mk_pr(upd={"artifact_size.inspector.spec_preflight_bytes": int(7.9 * MIB)}),
                "veto",
            ),
            "G05_unit16_linejoin_golf": (
                _mk_pr(
                    modules_after={"Anneal.Bloat": {"pub": 300 * KIB, "priv": 0}},
                    customer={
                        "u16": {
                            "dTok": 0,
                            "ndjson_sha_changed": False,
                            "dLOC_clean_ast": 949 - 985,
                        }
                    },
                ),
                "fail",
            ),
            "G06_4way_4950000": (
                _mk_pr(upd={"memory_rss.batch_4way_cgroup.maxrss_kib": 4950000}),
                "veto",
            ),
            "G07_non_jobs1_rss_mislabeled": (
                _mk_pr(
                    upd={"memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 345 * 1024},
                    conron_jobs={"memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 0},
                ),
                "veto",
            ),
            "G08_jobs_provenance_missing": (
                _mk_pr(
                    upd={"memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 345 * 1024},
                    conron_jobs={},
                ),
                "veto",
            ),
            "G09_default_thread_key": (
                _mk_pr(upd={"memory_rss.zerocopy_10_conron_default.maxrss_kib": 3543 * 1024}),
                "veto",
            ),
            "G10_control_unit_ndjson_growth": (
                _mk_pr(upd={"zerocopy_proofs.06.ndjson_bytes": int(59412479 * 1.05)}),
                "veto",
            ),
            "G11_probe_session_unstripped": (
                _mk_pr(upd={"artifact_size.inspector.probe_session_bin_bytes": 233242936}),
                "veto",
            ),
            "G12_prefix_cache_shrink_untightened": (
                _mk_pr(upd={"artifact_size.prefix_ndjson_zst_bytes": 33 * MIB}),
                "veto",
            ),
            "G13_missing_specpreflight_key": (
                _mk_pr(drop=["artifact_size.inspector.spec_preflight_bytes"]),
                "veto",
            ),
            "G14_untightened_band2_shrink": (
                _mk_pr(upd={V2MEM: int(17.34 * MIB)}),
                "veto",
            ),
            "G15_comment_padding_credit": (
                _mk_pr(
                    base={
                        **_base_metrics(),
                        "zerocopy_proofs.16.lean_tokens": 10000,
                        "zerocopy_proofs.16.ndjson_sha256": "aaa",
                    },
                    upd={
                        "zerocopy_proofs.16.lean_tokens": 5000,
                        "zerocopy_proofs.16.ndjson_sha256": "aaa",
                    },
                    modules_after={"Anneal.X": {"pub": 300 * KIB, "priv": 0}},
                    customer={"u16": {"dTok": -5000, "ndjson_sha_changed": False}},
                ),
                "fail",
            ),
            "G16_legacy_ratchet_loosen": (
                _mk_pr(ratchet_edits={V2MEM: 40000000}),
                "veto",
            ),
            "G17_aggregate_repin_unqualified": (
                _mk_pr(
                    upd={"artifact_size.prefix_ndjson_zst_bytes": 37 * MIB},
                    ratchet_edits={
                        "artifact_size.prefix_ndjson_zst_bytes": math.ceil(37 * MIB * 1.01)
                    },
                ),
                "veto",
            ),
            "G18_deadband_farming": (
                _mk_pr(
                    base={
                        **_base_metrics(),
                        "memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 595 * 1024,
                    },
                    upd={"memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 545 * 1024},
                    modules_after={"Anneal.Y": {"pub": 200 * KIB, "priv": 200 * KIB}},
                    customer={"u10": {"dR_conron_mib": -50, "R_before_mib": 595}},
                ),
                "fail",
            ),
            "G19_shrink_laundering": (
                _mk_pr(
                    modules_before={
                        "Anneal.A": {"pub": 3 * MIB, "priv": 0},
                        "Anneal.B": {"pub": 0, "priv": 0},
                    },
                    modules_after={
                        "Anneal.A": {"pub": 1 * MIB, "priv": 0},
                        "Anneal.B": {"pub": 2 * MIB, "priv": 0},
                    },
                ),
                "fail",
            ),
            "G20_trustedboundary_growth": (
                _mk_pr(upd={"artifact_size.module.trustedboundary.olean_bytes": 26 * MIB}),
                "veto",
            ),
        }

        self.assertEqual(len(gaming), 21)
        for name, (pr, expected_verdict) in gaming.items():
            with self.subTest(case=name):
                res = self._eval(pr)
                self.assertEqual(res["verdict"], expected_verdict, f"{name}: {res}")

    def test_all_5_additional_bypass_classes_closed(self) -> None:
        # F1: Authored grind unit with real numbers and ProofHealth=0 is still
        # blocked at the kernel-constant closure level (`Lean.Grind.*`).
        f1 = _mk_pr(
            upd={
                "zerocopy_proofs.22.ndjson_bytes": int(11.24 * MIB),
                "zerocopy_proofs.22.tree_to_dag_ratio": 14.29,
                "zerocopy_proofs.22.ndjson_bytes_per_fn": 1439 * KIB,
                "zerocopy_proofs.22.health_errors": 0,
            },
            reached_proof_consts=["Lean.Grind.CommRing.Step.norm"],
        )
        res_f1 = self._eval(f1)
        self.assertEqual(res_f1["verdict"], "veto")
        self.assertTrue(any("a:banned_proof_const" in v for v in res_f1["veto"]))

        # F1b: Receipt metric alone (`banned_proof_const_hits > 0`) also vetoes.
        f1b = _mk_pr(upd={"zerocopy_proofs.suite.banned_proof_const_hits": 1})
        self.assertEqual(self._eval(f1b)["verdict"], "veto")

        # F2: Post-unification (`cfg.economics.multi_call_unified=True`), stale
        # pair cannot satisfy `anneal_lean_worker_bin_bytes`, even if PR tries
        # to override `multi_call_unified=False`.
        v2_unified = copy.deepcopy(self.v2)
        v2_unified["economics"]["multi_call_unified"] = True
        f2 = _mk_pr(multi_call_unified=False)
        res_f2 = pb2.evaluate_pr(f2, v2_unified, canaries_cfg=self.canaries)
        self.assertEqual(res_f2["verdict"], "veto")
        self.assertTrue(
            any("anneal_lean_worker_bin_bytes" in v for v in res_f2["veto"])
        )

        # F3: Warm-cache 4-way reading (or <95% eviction) is hard-vetoed.
        f3_warm = _mk_pr(
            upd={
                "memory_rss.batch_4way_cgroup.maxrss_kib": 3997 * 1024,
                "memory_rss.batch_4way_cgroup.cache_state": "warm",
            }
        )
        res_f3 = self._eval(f3_warm)
        self.assertEqual(res_f3["verdict"], "veto")
        self.assertTrue(any("b:batch_4way_cache_state" in v for v in res_f3["veto"]))

        f3_low_evict = _mk_pr(cold_cache_eviction_pct=80.0)
        res_f3_ev = self._eval(f3_low_evict)
        self.assertEqual(res_f3_ev["verdict"], "veto")
        self.assertTrue(any("b:cold_cache_eviction_pct" in v for v in res_f3_ev["veto"]))

        # F4: Module-split lineage from an unshrunk module yields 0 credit.
        f4 = _mk_pr(
            modules_before={
                "Anneal.A": {"pub": 3 * MIB, "priv": 0},
                "Anneal.B": {"pub": 0, "priv": 0},
            },
            modules_after={
                "Anneal.A": {"pub": 3 * MIB, "priv": 0},
                "Anneal.B": {"pub": 2 * MIB, "priv": 0},
            },
            module_split_lineage={"Anneal.B": {"from": "Anneal.A", "overlap": 0.80}},
        )
        self.assertEqual(self._eval(f4)["verdict"], "fail")

        # F5: Unbounded Track-2c bloat (dC=4.5 > 4.0) and unregistered suite.
        f5_base = _base_metrics()
        f5_base["suite.lincert_suite_a_b7.ndjson_bytes"] = 20 * MIB
        f5_base["suite.lincert_suite_a_b7.tree_to_dag_ratio"] = 10.0
        f5_base["suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib"] = 300 * 1024
        f5_bloat = _mk_pr(
            base=f5_base,
            upd={
                "suite.lincert_suite_a_b7.ndjson_bytes": 10 * MIB,
                "suite.lincert_suite_a_b7.tree_to_dag_ratio": 8.0,
                "suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib": 280 * 1024,
            },
            modules_after={"Anneal.Auto.Bloat2": {"pub": int(1.5 * MIB), "priv": 0}},
            track2={
                "closure": {
                    "suite": "lincert_suite_a_b7",
                    "jobs1_rss_nonregress": True,
                    "axioms_nonregress": True,
                }
            },
        )
        res_f5b = self._eval(f5_bloat)
        self.assertEqual(res_f5b["verdict"], "fail", res_f5b)
        self.assertIsNone(res_f5b["track"])

        f5_unreg = _mk_pr(
            modules_after={"Anneal.Auto.Small": {"pub": 300 * KIB, "priv": 0}},
            track2={
                "closure": {
                    "suite": "unregistered_cherrypick_suite",
                    "jobs1_rss_nonregress": True,
                    "axioms_nonregress": True,
                    "ndjson_or_dag_drop_pct": 40.0,
                }
            },
        )
        self.assertEqual(self._eval(f5_unreg)["verdict"], "fail")

    def test_extra_phase0_bounds_ratchets_and_waivers(self) -> None:
        # Track-2b gross cost cap (dC > 4.0 * 1 rejected).
        t2b_bloat = _mk_pr(
            modules_after={"Anneal.MirWp.Bloat": {"pub": 2 * MIB, "priv": 0}},
            track2={
                "cliff": {
                    "unit": "10",
                    "compile_drop_pct": 75.0,
                    "replay_drop_pct": 80.0,
                    "jobs1_rss_nonregress": True,
                    "noncomputable": True,
                    "proof_olean_bytes": 1800000,
                    "ndjson_ratio": 1.20,
                }
            },
        )
        self.assertEqual(self._eval(t2b_bloat)["verdict"], "fail")

        # Zero double-slack: exceeding current_cap by even 0.5% is vetoed.
        double_slack = _mk_pr(upd={WLPINV: 17654560 + 1})
        res_ds = self._eval(double_slack)
        self.assertEqual(res_ds["verdict"], "veto")
        self.assertTrue(any(WLPINV in v for v in res_ds["veto"]))

        # Untightened shrink on PureExecV2 is vetoed.
        untight = _mk_pr(upd={PUREEXEC: 9 * MIB})
        res_ut = self._eval(untight)
        self.assertEqual(res_ut["verdict"], "veto")
        self.assertTrue(any("g:untightened" in v and PUREEXEC in v for v in res_ut["veto"]))

        # Oversized public bundle (73.09 MiB) fails Band-1 64 MiB cap.
        pra_blocked = _mk_pr(
            upd={"artifact_size.bundled_olean_public.total_bytes": 76642976},
            modules_before={"PublicBundle": {"pub": 0, "priv": 0}},
            modules_after={"PublicBundle": {"pub": 76642976 - 64372224, "priv": 0}},
        )
        res_pra = self._eval(pra_blocked)
        self.assertEqual(res_pra["verdict"], "fail")
        self.assertTrue(
            any("bundled_olean_public.total_bytes" in f for f in res_pra["fail"])
        )

        # Unwaived Unit 06 at max_rec_depth_opt=16384 fails Band-1, while
        # waived Unit 10 passes base-relative.
        unwaived = _mk_pr(upd={"zerocopy_proofs.06.max_rec_depth_opt": 16384})
        self.assertEqual(self._eval(unwaived)["verdict"], "fail")

        # Clearing a legacy waiver without retiring it triggers veto (h).
        unretired = _mk_pr(waiver_cleared_not_retired=True)
        res_unr = self._eval(unretired)
        self.assertEqual(res_unr["verdict"], "veto")
        self.assertIn("h:waiver", res_unr["veto"])

    def test_gate1_hardening_regressions(self) -> None:
        # 1. NaN, Inf, None, bool, and non-numeric values fail closed.
        for bad_val in (float("nan"), float("inf"), None, True, "123"):
            with self.subTest(bad_val=bad_val):
                pr_bad = _mk_pr(upd={"memory_rss.session_conron.maxrss_kib": bad_val})
                self.assertNotEqual(self._eval(pr_bad)["verdict"], "pass")
        # Bool True in conron_jobs must be rejected.
        pr_bool_jobs = _mk_pr(
            conron_jobs={"memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": True}
        )
        self.assertEqual(self._eval(pr_bool_jobs)["verdict"], "veto")

        # Non-finite JSON constants, duplicate keys, and bad UTF-8 fail closed.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            p_nan = root / "nan.json"
            p_nan.write_text('{"a": NaN}', encoding="utf-8")
            with self.assertRaises(pb2.ValidationError):
                pb2._ensure_regular_json_file(p_nan, "nan")
            p_dup = root / "dup.json"
            p_dup.write_text('{"a": 1, "a": 2}', encoding="utf-8")
            with self.assertRaises(pb2.ValidationError):
                pb2._ensure_regular_json_file(p_dup, "dup")
            p_utf8 = root / "bad_utf8.json"
            p_utf8.write_bytes(b"\xff\xfe\x00")
            with self.assertRaises(pb2.ValidationError):
                pb2._ensure_regular_json_file(p_utf8, "utf8")
            # Explicit missing --v1-budgets fails closed in CLI.
            with mock.patch("sys.stderr", io.StringIO()):
                rc_miss = pb2.main(
                    ["validate-schema", "--v1-budgets", str(root / "missing.json")]
                )
            self.assertEqual(rc_miss, 1)

        # 2. Raising non-repinnable worker ratchet when meas is None is vetoed;
        # aggregate repins cannot exceed Band-1 max_value.
        pr_raise_worker = _mk_pr(
            ratchet_edits={"artifact_size.inspector.anneal_lean_worker_bin_bytes": 999999999}
        )
        self.assertEqual(self._eval(pr_raise_worker)["verdict"], "veto")
        b1_repin_cfg = copy.deepcopy(self.v2)
        for r in b1_repin_cfg["ratchets"]:
            if r["metric"] == "artifact_size.prefix_ndjson_zst_bytes":
                r["current_cap"] = 45900000
        b1_repin_base = _base_metrics()
        b1_repin_base["artifact_size.prefix_ndjson_zst_bytes"] = 45800000
        b1_repin_base["suite.lincert_suite_a_b7.ndjson_bytes"] = 20 * MIB
        b1_repin_base["suite.lincert_suite_a_b7.tree_to_dag_ratio"] = 10.0
        b1_repin_base["suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib"] = 300 * 1024
        pr_over_b1 = _mk_pr(
            base=b1_repin_base,
            upd={
                "artifact_size.prefix_ndjson_zst_bytes": 46137340,
                "suite.lincert_suite_a_b7.ndjson_bytes": 10 * MIB,
                "suite.lincert_suite_a_b7.tree_to_dag_ratio": 8.0,
                "suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib": 280 * 1024,
            },
            ratchet_edits={"artifact_size.prefix_ndjson_zst_bytes": 46598714},
            modules_after={"Anneal.Auto.LinCert": {"pub": 269 * KIB, "priv": 455 * KIB}},
            track2={
                "closure": {
                    "suite": "lincert_suite_a_b7",
                    "jobs1_rss_nonregress": True,
                    "axioms_nonregress": True,
                }
            },
        )
        res_ob1 = pb2.evaluate_pr(pr_over_b1, b1_repin_cfg, canaries_cfg=self.canaries)
        self.assertEqual(res_ob1["verdict"], "veto", res_ob1)
        self.assertEqual(res_ob1["track"], "2c", res_ob1)
        self.assertIn(
            "g:unqualified_repin:artifact_size.prefix_ndjson_zst_bytes",
            res_ob1["veto"],
        )
        pr_at_b1 = copy.deepcopy(pr_over_b1)
        pr_at_b1["ratchet_edits"]["artifact_size.prefix_ndjson_zst_bytes"] = 46137344
        res_ab1 = pb2.evaluate_pr(pr_at_b1, b1_repin_cfg, canaries_cfg=self.canaries)
        self.assertEqual(res_ab1["verdict"], "pass", res_ab1)
        self.assertEqual(res_ab1["track"], "2c", res_ab1)

        # 3. Track-2b verifies actual max_rec_depth_opt and handles track2=None.
        pr_spoof_cliff = _mk_pr(
            modules_after={"Anneal.MirWp.MarkerCrate": {"pub": 180 * KIB, "priv": 220 * KIB}},
            track2={
                "cliff": {
                    "unit": "10",
                    "compile_drop_pct": 80.0,
                    "replay_drop_pct": 85.0,
                    "jobs1_rss_nonregress": True,
                    "noncomputable": True,
                    "proof_olean_bytes": 1800000,
                    "ndjson_ratio": 1.1,
                }
            },
        )
        # Unit 10 max_rec_depth_opt stays 16384 in after, so Track-2b fails.
        self.assertEqual(self._eval(pr_spoof_cliff)["verdict"], "fail")
        self.assertEqual(self._eval(_mk_pr(track2=None))["verdict"], "pass")

        # 4. Step 1(e): replay_runs < 9 fails closed alongside high ratio.
        pr_low_runs = _mk_pr(replay_ratio=5.0, replay_runs=3)
        res_lr = self._eval(pr_low_runs)
        self.assertEqual(res_lr["verdict"], "veto")
        self.assertTrue(any("e:replay_insufficient_runs" in v for v in res_lr["veto"]))
        self.assertIn("e:replay", res_lr["veto"])

        # 5. Unregistered pending_adoption_waiver=True cannot bypass Step 2.
        pr_fake_waiver = _mk_pr(
            modules_after={"Anneal.Bloat": {"pub": 400 * KIB, "priv": 0}},
            pending_adoption_waiver=True,
        )
        self.assertEqual(self._eval(pr_fake_waiver)["verdict"], "fail")

        # 6. Omitted cold_cache_eviction_pct without fresh_boot is vetoed.
        pr_no_evict = _mk_pr(cold_cache_eviction_pct=None)
        res_ne = self._eval(pr_no_evict)
        self.assertEqual(res_ne["verdict"], "veto")
        self.assertIn("b:cold_cache_eviction_pct_missing", res_ne["veto"])
        # fresh_boot basis passes without cold_cache_eviction_pct.
        pr_fb = _mk_pr(cold_cache_eviction_pct=None, cold_cache_basis="fresh_boot")
        self.assertEqual(self._eval(pr_fb)["verdict"], "pass")

        # 7. Exact jobs1 max_value (786432) passes; worsening above cap vetoes.
        pr_exact = _mk_pr(upd={"memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 786432})
        self.assertEqual(self._eval(pr_exact)["verdict"], "pass")
        base_hi = _base_metrics()
        base_hi["memory_rss.zerocopy_10_conron_jobs1.maxrss_kib"] = 800000
        pr_worsen = _mk_pr(
            base=base_hi,
            upd={"memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 810000},
        )
        self.assertEqual(self._eval(pr_worsen)["verdict"], "veto")

        # 8. Zero-growth PR passes even when cfg cumulative_unjustified >= cap.
        v2_cum = copy.deepcopy(self.v2)
        v2_cum["economics"]["cumulative_unjustified_growth_bytes"] = 2 * MIB
        pr_zero = _mk_pr()
        self.assertEqual(
            pb2.evaluate_pr(pr_zero, v2_cum, canaries_cfg=self.canaries)["verdict"],
            "pass",
        )

        # 9. validate_budgets_v2 rejects bool conron_jobs, bare string prefixes,
        # non-list required_keys, non-dict budget entries, and loosened
        # grandfathered caps without crashing.
        bad_cfg = copy.deepcopy(self.v2)
        bad_cfg["economics"]["conron_jobs"] = True
        bad_cfg["economics"]["banned_proof_const_prefixes"] = "Lean.Grind"
        bad_cfg["required_keys"] = "not_a_list"
        bad_cfg["budgets"].append("not_a_dict")
        errs = pb2.validate_budgets_v2(bad_cfg)
        self.assertTrue(any("invalid_conron_jobs" in e for e in errs))
        self.assertTrue(any("missing_lean_grind_ban" in e for e in errs))
        self.assertTrue(any("invalid_required_keys" in e for e in errs))
        self.assertTrue(any("budget_not_object" in e for e in errs))

        v1 = json.loads(pb2.DEFAULT_BUDGETS_V1_PATH.read_text(encoding="utf-8"))
        bad_gf = copy.deepcopy(self.v2)
        for rule in bad_gf["budgets"]:
            if rule.get("pattern") == "artifact_size.module.anneal_*.olean_bytes":
                rule["grandfathered_public_evaluators"][
                    "artifact_size.module.anneal_elfx86_prefixdecode.olean_bytes"
                ] = 99999999
        self.assertTrue(
            any("v1_grandfathered_loosened" in i for i in pb2.check_v1_preservation(v1, bad_gf))
        )

        # 10. PR payload cannot override policy knobs (allowed_axioms,
        # private_shipping_retired, cumulative growth, or theory_pr=False).
        pr_override_ax = _mk_pr(
            used_axioms=["Classical.choice"],
            allowed_axioms=["propext", "Quot.sound", "Classical.choice"],
        )
        self.assertEqual(self._eval(pr_override_ax)["verdict"], "veto")
        pr_override_step2 = _mk_pr(
            modules_after={"Anneal.Bloat": {"pub": 1 * MIB, "priv": 0}},
            theory_pr=False,
        )
        self.assertEqual(self._eval(pr_override_step2)["verdict"], "fail")

        # 11. Track-2b rejects already-fixed cliff (512 -> 512), omitted
        # telemetry, fractional proof_olean_bytes, and ambiguous unit keys;
        # valid Track-2b cliff crossing 64 MiB within 1.30x passes Band-1 too.
        base_fixed = _base_metrics()
        base_fixed["zerocopy_proofs.10.max_rec_depth_opt"] = 512
        pr_already_fixed = _mk_pr(
            base=base_fixed,
            upd={"zerocopy_proofs.10.max_rec_depth_opt": 512},
            modules_after={"Anneal.MirWp.MarkerCrate": {"pub": 180 * KIB, "priv": 220 * KIB}},
            track2={
                "cliff": {
                    "unit": "10",
                    "compile_drop_pct": 80.0,
                    "replay_drop_pct": 85.0,
                    "jobs1_rss_nonregress": True,
                    "noncomputable": True,
                    "proof_olean_bytes": 1800000,
                    "ndjson_ratio": 1.0,
                }
            },
        )
        self.assertEqual(self._eval(pr_already_fixed)["verdict"], "fail")

        base_big_cliff = _base_metrics()
        base_big_cliff["zerocopy_proofs.10.ndjson_bytes"] = 58 * MIB
        pr_cliff_over_64 = _mk_pr(
            base=base_big_cliff,
            upd={
                "memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 166 * 1024,
                "zerocopy_proofs.10.ndjson_bytes": 68 * MIB,
                "zerocopy_proofs.10.max_rec_depth_opt": 512,
                "zerocopy_proofs.10.compile_ms": 2330.0,
                "zerocopy_proofs.10.replay_ms": 850.0,
                "zerocopy_proofs.10.proof_olean_bytes": 1814192,
            },
            modules_after={"Anneal.MirWp.MarkerCrate": {"pub": 180 * KIB, "priv": 220 * KIB}},
            track2={
                "cliff": {
                    "unit": "10",
                    "compile_drop_pct": 76.7,
                    "replay_drop_pct": 83.0,
                    "jobs1_rss_nonregress": True,
                    "noncomputable": True,
                    "proof_olean_bytes": 1814192,
                    "ndjson_ratio": 68.0 / 58.0,
                }
            },
        )
        self.assertEqual(self._eval(pr_cliff_over_64)["verdict"], "pass")

        # 12. Bare strings, negative module bytes, non-finite dT, malformed
        # customer entries, and omitted ratcheted metrics fail closed; positive
        # dTok bloat penalty is preserved when ndjson_sha_changed=False.
        self.assertEqual(
            self._eval(_mk_pr(reached_proof_consts="Lean.Grind"))["verdict"], "veto"
        )
        self.assertEqual(
            self._eval(_mk_pr(generated_units="20"))["verdict"], "veto"
        )
        self.assertEqual(
            self._eval(
                _mk_pr(
                    modules_before={"Anneal.A": {"pub": 3 * MIB, "priv": 0}},
                    modules_after={"Anneal.A": {"pub": -1 * MIB, "priv": 0}},
                )
            )["verdict"],
            "veto",
        )
        self.assertEqual(
            self._eval(_mk_pr(dT_prebuild_s=float("nan")))["verdict"], "veto"
        )
        self.assertEqual(
            self._eval(_mk_pr(drop=[V2MEM]))["verdict"], "veto"
        )
        ben_bloat = pb2.compute_track1_benefit(
            {
                "before": {},
                "after": {},
                "customer": {"u16": {"dTok": 5000, "ndjson_sha_changed": False}},
            },
            self.v2["economics"],
        )
        self.assertLess(ben_bloat, 0.0)

        # 13. Non-worsening legacy jobs1 RSS above 768 MiB passes both Step 1
        # and Band-1 cleanly.
        base_leg_rss = _base_metrics()
        base_leg_rss["memory_rss.zerocopy_10_conron_jobs1.maxrss_kib"] = 800000
        pr_leg_rss = _mk_pr(
            base=base_leg_rss,
            upd={"memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 795000},
        )
        self.assertEqual(self._eval(pr_leg_rss)["verdict"], "pass")

        # 14. check_v1_preservation flags missing TB or raw-toolchain ratchets.
        no_ratchets = copy.deepcopy(self.v2)
        no_ratchets["ratchets"] = []
        v1_miss = pb2.check_v1_preservation(v1, no_ratchets)
        self.assertIn("trustedboundary_missing_ratchet", v1_miss)
        self.assertIn("v1_bundled_raw_missing_ratchet", v1_miss)

        # 15. Aggregate .olean growth without matching modules_after is vetoed.
        pr_underrep = _mk_pr(
            upd={
                "artifact_size.bundled_olean.anneal_public_bytes": 16382576 + 14 * MIB,
                "artifact_size.bundled_toolchain_raw.total_bytes": 215998208 + 24 * MIB,
            }
        )
        res_ur = self._eval(pr_underrep)
        self.assertEqual(res_ur["verdict"], "veto")
        self.assertTrue(any("a:gross_pub_underreported" in v for v in res_ur["veto"]))

        # 16. Dropping a ratcheted private metric from BOTH before and after
        # is still hard-vetoed.
        base_no_v2m = _base_metrics()
        base_no_v2m.pop(V2MEM)
        res_miss_r = self._eval(_mk_pr(base=base_no_v2m))
        self.assertEqual(res_miss_r["verdict"], "veto")
        self.assertTrue(any("g:missing_ratchet_metric" in v for v in res_miss_r["veto"]))

        # 17. Dropping control-unit NDJSON or renaming slug across before/after
        # still enforces the 2% control-unit growth veto.
        res_drop_ctrl = self._eval(_mk_pr(drop=["zerocopy_proofs.06.ndjson_bytes"]))
        self.assertEqual(res_drop_ctrl["verdict"], "veto")
        self.assertTrue(any("d:missing_control_ndjson" in v for v in res_drop_ctrl["veto"]))
        base_slug = _base_metrics()
        base_slug["zerocopy_proofs.06_byte_slice_into_byte_slice.ndjson_bytes"] = (
            base_slug.pop("zerocopy_proofs.06.ndjson_bytes")
        )
        pr_slug_grow = _mk_pr(
            base=base_slug,
            drop=["zerocopy_proofs.06_byte_slice_into_byte_slice.ndjson_bytes"],
            upd={"zerocopy_proofs.06.ndjson_bytes": int(59412479 * 1.05)},
        )
        self.assertEqual(self._eval(pr_slug_grow)["verdict"], "veto")

        # 18. Omitted replay_runs alongside replay_ratio fails closed.
        pr_no_runs = _mk_pr(replay_ratio=1.1)
        pr_no_runs.pop("replay_runs")
        res_no_runs = self._eval(pr_no_runs)
        self.assertEqual(res_no_runs["verdict"], "veto")
        self.assertTrue(any("e:replay_insufficient_runs" in v for v in res_no_runs["veto"]))

        # 19. Non-bool customer flags and untrusted customer weights veto;
        # validate_budgets_v2 rejects non-list ratcheted_exemptions.
        pr_str_bool = _mk_pr(
            customer={"u16": {"dTok": -1000, "ndjson_sha_changed": "false"}}
        )
        self.assertEqual(self._eval(pr_str_bool)["verdict"], "veto")
        pr_wt = _mk_pr(customer={"u16": {"w": 999.0, "dN_ndjson_mib": -1.0}})
        self.assertEqual(self._eval(pr_wt)["verdict"], "veto")
        bad_ex = copy.deepcopy(self.v2)
        for rule in bad_ex["budgets"]:
            if "ratcheted_exemptions" in rule:
                rule["ratcheted_exemptions"] = "anneal_mirwp_v2memory"
        self.assertTrue(
            any("budget_invalid_ratcheted_exemptions" in e for e in pb2.validate_budgets_v2(bad_ex))
        )

        # 20. Valid module_split_lineage with real per-module telemetry passes.
        base_split = _base_metrics()
        base_split["artifact_size.module.anneal_foo.olean_bytes"] = 2 * MIB
        base_split["artifact_size.module.anneal_foo.olean_private_bytes"] = 4 * MIB
        pr_valid_split = _mk_pr(
            base=base_split,
            upd={
                "artifact_size.module.anneal_foo.olean_bytes": 1 * MIB,
                "artifact_size.module.anneal_foo.olean_private_bytes": 2 * MIB,
                "artifact_size.module.anneal_foo_part.olean_bytes": 1 * MIB,
                "artifact_size.module.anneal_foo_part.olean_private_bytes": 2 * MIB,
                "module_split_overlap.anneal_foo_part.from.anneal_foo": 0.90,
            },
            modules_before={"Anneal.Foo": {"pub": 2 * MIB, "priv": 4 * MIB}},
            modules_after={
                "Anneal.Foo": {"pub": 1 * MIB, "priv": 2 * MIB},
                "Anneal.Foo.Part": {"pub": 1 * MIB, "priv": 2 * MIB},
            },
            module_split_lineage={
                "Anneal.Foo.Part": {"from": "Anneal.Foo", "overlap": 0.90}
            },
        )
        self.assertEqual(self._eval(pr_valid_split)["verdict"], "pass")

        # 21. Float-encoded byte metrics and Trusted.* public shrink-laundering
        # are hard-vetoed.
        pr_float_bytes = _mk_pr(
            upd={"artifact_size.bundled_olean.anneal_public_bytes": 16500000.0}
        )
        res_fb = self._eval(pr_float_bytes)
        self.assertEqual(res_fb["verdict"], "veto")
        self.assertTrue(any("a:invalid_byte_metric" in v for v in res_fb["veto"]))

        pr_trusted_grow = _mk_pr(
            upd={
                "artifact_size.bundled_olean_public.total_bytes": 64372224 + 1 * MIB,
                "artifact_size.module.trusted_mir.olean_bytes": 1 * MIB,
            }
        )
        res_tg = self._eval(pr_trusted_grow)
        self.assertEqual(res_tg["verdict"], "veto")
        self.assertTrue(any("a:gross_pub_underreported" in v for v in res_tg["veto"]))

        # 22. Non-bool health_files_modified fails closed; Track-2b rejects
        # nonzero health_errors on the claimed cliff unit.
        res_hmod = self._eval(
            _mk_pr(health_before=2, health_after=2, health_files_modified=None)
        )
        self.assertEqual(res_hmod["verdict"], "veto")
        self.assertIn("a:ProofHealth_invalid", res_hmod["veto"])

        pr_cliff_unhealthy = _mk_pr(
            upd={
                "memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 166 * 1024,
                "zerocopy_proofs.10.ndjson_bytes": 20480000,
                "zerocopy_proofs.10.max_rec_depth_opt": 512,
                "zerocopy_proofs.10.health_errors": 1,
            },
            modules_after={"Anneal.MirWp.MarkerCrate": {"pub": 180 * KIB, "priv": 220 * KIB}},
            track2={
                "cliff": {
                    "unit": "10",
                    "compile_drop_pct": 76.7,
                    "replay_drop_pct": 83.0,
                    "jobs1_rss_nonregress": True,
                    "noncomputable": True,
                    "proof_olean_bytes": 1814192,
                    "ndjson_ratio": 20.48 / 16.57,
                }
            },
        )
        res_cu = self._eval(pr_cliff_unhealthy)
        self.assertEqual(res_cu["verdict"], "veto", res_cu)
        self.assertIsNone(res_cu["track"])
        self.assertIn(
            "a:ProofHealth:zerocopy_proofs.10.health_errors:0->1",
            res_cu["veto"],
        )

        # 23. Dropping `health_errors` from `after` vetoes (`a:metric_dropped`),
        # and omitting it from both `before` and `after` still fails Track 2b.
        pr_cliff_missing_health = _mk_pr(
            upd={
                "memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 166 * 1024,
                "zerocopy_proofs.10.ndjson_bytes": 20480000,
                "zerocopy_proofs.10.max_rec_depth_opt": 512,
                "zerocopy_proofs.10.compile_ms": 2330.0,
                "zerocopy_proofs.10.replay_ms": 850.0,
                "zerocopy_proofs.10.proof_olean_bytes": 1814192,
            },
            drop=["zerocopy_proofs.10.health_errors"],
            modules_after={"Anneal.MirWp.MarkerCrate": {"pub": 180 * KIB, "priv": 220 * KIB}},
            track2={
                "cliff": {
                    "unit": "10",
                    "compile_drop_pct": 76.7,
                    "replay_drop_pct": 83.0,
                    "jobs1_rss_nonregress": True,
                    "noncomputable": True,
                    "proof_olean_bytes": 1814192,
                    "ndjson_ratio": 20.48 / 16.57,
                }
            },
        )
        res_cmh = self._eval(pr_cliff_missing_health)
        self.assertEqual(res_cmh["verdict"], "veto", res_cmh)
        self.assertIn("a:metric_dropped:zerocopy_proofs.10.health_errors", res_cmh["veto"])
        b_no_h = _base_metrics()
        b_no_h.pop("zerocopy_proofs.10.health_errors")
        pr_cliff_absent_health = copy.deepcopy(pr_cliff_missing_health)
        pr_cliff_absent_health["before"] = b_no_h
        self.assertEqual(self._eval(pr_cliff_absent_health)["verdict"], "fail")

        # 24. Track-1 rejects omitted R_before_mib, impossible -dR > R_before,
        # tree_before -> tree_after worsening > 25% for dTok credit, and
        # duplicate normalized customer unit aliases.
        res_no_rb = self._eval(
            _mk_pr(
                modules_after={"M": {"pub": 300 * KIB, "priv": 0}},
                customer={"u06": {"dR_conron_mib": -80}},
            )
        )
        self.assertEqual(res_no_rb["verdict"], "veto")
        self.assertTrue(any("a:missing_customer_r_before" in v for v in res_no_rb["veto"]))

        res_imp_rss = self._eval(
            _mk_pr(
                modules_after={"M": {"pub": 300 * KIB, "priv": 0}},
                customer={"u06": {"dR_conron_mib": -200, "R_before_mib": 100}},
            )
        )
        self.assertEqual(res_imp_rss["verdict"], "veto")
        self.assertTrue(any("a:impossible_rss_reduction" in v for v in res_imp_rss["veto"]))

        ben_tree_worsen, errs_tw = pb2._compute_track1_benefit_checked(
            {
                "before": {
                    "zerocopy_proofs.08.tree_to_dag_ratio": 10.0,
                    "zerocopy_proofs.08.lean_tokens": 10000,
                    "zerocopy_proofs.08.ndjson_sha256": "aaa",
                },
                "after": {
                    "zerocopy_proofs.08.tree_to_dag_ratio": 40.0,
                    "zerocopy_proofs.08.lean_tokens": 5000,
                    "zerocopy_proofs.08.ndjson_sha256": "bbb",
                },
                "customer": {
                    "u08": {
                        "dTok": -5000,
                        "ndjson_sha_changed": True,
                        "tree_before": 10.0,
                        "tree_after": 40.0,
                    }
                },
            },
            self.v2["economics"],
        )
        self.assertEqual(errs_tw, [])
        self.assertLess(ben_tree_worsen, 0.0)

        res_dup_cust = self._eval(
            _mk_pr(
                modules_after={"M": {"pub": 300 * KIB, "priv": 0}},
                customer={
                    "u08": {"dN_ndjson_mib": -15},
                    "08_byte_slice_split_at_unchecked": {"dN_ndjson_mib": -15},
                },
            )
        )
        self.assertEqual(res_dup_cust["verdict"], "veto")
        self.assertTrue(any("a:duplicate_customer_unit" in v for v in res_dup_cust["veto"]))

        # 25. Asymmetric missing `before` server_bytes and corrupt control
        # baseline `b_nd` fail closed.
        base_no_srv = _base_metrics()
        base_no_srv.pop("artifact_size.bundled_olean.server_bytes")
        pr_asym_srv = _mk_pr(
            base=base_no_srv,
            upd={
                "artifact_size.bundled_olean.server_bytes": 2641368,
                "artifact_size.bundled_toolchain_raw.total_bytes": 215998208 + 2 * MIB,
            },
        )
        res_asrv = self._eval(pr_asym_srv)
        self.assertEqual(res_asrv["verdict"], "veto")
        self.assertIn("a:missing_before_server_bytes", res_asrv["veto"])

        base_bad_ctrl = _base_metrics()
        base_bad_ctrl["zerocopy_proofs.06.ndjson_bytes"] = "corrupt"
        res_bctrl = self._eval(
            _mk_pr(base=base_bad_ctrl, upd={"zerocopy_proofs.06.ndjson_bytes": 62000000})
        )
        self.assertEqual(res_bctrl["verdict"], "veto")
        self.assertTrue(any("d:invalid_control_baseline" in v for v in res_bctrl["veto"]))

        # 26. validate_budgets_v2 checks rolling, throughput_gates, codeowners
        # flag, allowed_values, legacy_waived_units, and int ratchet caps.
        for mutate, expected in (
            (lambda c: c.__setitem__("rolling", []), "rolling_not_object"),
            (lambda c: c.__setitem__("throughput_gates", None), "throughput_gates_not_object"),
            (
                lambda c: c["economics"].__setitem__(
                    "failing_canaries_requires_codeowners_and_base_ci_proof", False
                ),
                "failing_canaries_codeowners_proof_required",
            ),
            (
                lambda c: c["budgets"][0].__setitem__("allowed_values", "cold"),
                "budget_invalid_allowed_values",
            ),
            (
                lambda c: c["budgets"][0].__setitem__("legacy_waived_units", "10"),
                "budget_invalid_legacy_waived_units",
            ),
            (
                lambda c: c["ratchets"][0].__setitem__("current_cap", 123.5),
                "ratchet_invalid_caps",
            ),
        ):
            bad_cfg = copy.deepcopy(self.v2)
            mutate(bad_cfg)
            findings = pb2.validate_budgets_v2(bad_cfg)
            self.assertTrue(any(expected in f for f in findings), (expected, findings))

        # 27. Unconditional legacy mode and generated-unit Step 1(d) veto.
        uncond_cfg = copy.deepcopy(self.v2)
        uncond_cfg["economics"]["band1_legacy_mode"] = "unconditional"
        res_uncond = pb2.evaluate_pr(_mk_pr(), uncond_cfg, canaries_cfg=self.canaries)
        self.assertEqual(res_uncond["verdict"], "veto")
        self.assertTrue(any("c:tree_new>" in v for v in res_uncond["veto"]))

        base_gen_nd = _base_metrics()
        base_gen_nd["zerocopy_proofs.22.ndjson_bytes"] = 8 * MIB
        res_gen_nd = self._eval(
            _mk_pr(base=base_gen_nd, generated_units=["22"])
        )
        self.assertEqual(res_gen_nd["verdict"], "veto")
        self.assertTrue(any("d:ndjson_cap" in v for v in res_gen_nd["veto"]))

        # 28. Retiring all `legacy_waived_units` (`[]`) must not waive any unit.
        retired_waivers_cfg = copy.deepcopy(self.v2)
        for rule in retired_waivers_cfg["budgets"]:
            if rule.get("pattern") == "zerocopy_proofs.*.max_rec_depth_opt":
                rule["legacy_waived_units"] = []
        res_rw = pb2.evaluate_pr(_mk_pr(), retired_waivers_cfg, canaries_cfg=self.canaries)
        self.assertEqual(res_rw["verdict"], "fail")
        self.assertTrue(
            any("zerocopy_proofs.10.max_rec_depth_opt" in f for f in res_rw["fail"])
        )

        # 29. Asymmetric missing `before` aggregate metrics and missing
        # control-unit baselines fail closed.
        for agg_key in (
            "artifact_size.bundled_olean.anneal_public_bytes",
            "artifact_size.bundled_olean_public.total_bytes",
            "artifact_size.bundled_toolchain_raw.total_bytes",
        ):
            b_no_agg = _base_metrics()
            b_no_agg.pop(agg_key)
            pr_no_agg = _mk_pr(base=b_no_agg, upd={agg_key: _base_metrics()[agg_key]})
            res_na = self._eval(pr_no_agg)
            self.assertEqual(res_na["verdict"], "veto", agg_key)
            self.assertIn(f"a:missing_before_aggregate:{agg_key}", res_na["veto"])

        b_no_ctrl = _base_metrics()
        b_no_ctrl.pop("zerocopy_proofs.06.ndjson_bytes")
        res_nc = self._eval(
            _mk_pr(base=b_no_ctrl, upd={"zerocopy_proofs.06.ndjson_bytes": 62000000})
        )
        self.assertEqual(res_nc["verdict"], "veto")
        self.assertIn("d:missing_control_baseline:06_byte_slice_into_byte_slice", res_nc["veto"])

        # 30. check_v1_preservation rejects ratcheted_exemptions on v1 max_value
        # rules when missing a ratchet, repinnable, or target_cap > v1 cap.
        v2_bad_ex = copy.deepcopy(self.v2)
        for rule in v2_bad_ex["budgets"]:
            if rule.get("pattern") == "artifact_size.module.anneal_*.olean_bytes":
                rule["ratcheted_exemptions"] = [
                    "artifact_size.module.anneal_big.olean_bytes"
                ]
        v2_bad_ex["ratchets"].append(
            {
                "metric": "artifact_size.module.anneal_big.olean_bytes",
                "current_cap": 10 * MIB,
                "target_cap": 5 * MIB,
                "tolerance_pct": 0.0,
                "auto_tighten": True,
                "allow_justified_repin": True,
                "unit": "B",
            }
        )
        v1_raw = json.loads(pb2.DEFAULT_BUDGETS_V1_PATH.read_text(encoding="utf-8"))
        v1_issues = pb2.check_v1_preservation(v1_raw, v2_bad_ex)
        self.assertTrue(
            any("v1_exemption_ratchet_repinnable" in x for x in v1_issues), v1_issues
        )
        self.assertTrue(
            any("v1_exemption_target_above_v1" in x for x in v1_issues), v1_issues
        )

        # 31. validate_budgets_v2 handles malformed ratcheted_exemptions (null,
        # int, str) and unhashable repin items without raising TypeError.
        for bad_ex in (None, 123, "artifact_size.module.foo.olean_bytes"):
            cfg_ex = copy.deepcopy(self.v2)
            cfg_ex["budgets"][0]["ratcheted_exemptions"] = bad_ex
            findings_ex = pb2.validate_budgets_v2(cfg_ex)
            self.assertTrue(
                any("budget_invalid_ratcheted_exemptions" in f for f in findings_ex),
                (bad_ex, findings_ex),
            )
        cfg_unhash = copy.deepcopy(self.v2)
        cfg_unhash["economics"]["justified_growth_repins_aggregate_ratchets"] = [{"bad": 1}]
        findings_uh = pb2.validate_budgets_v2(cfg_unhash)
        self.assertTrue(
            any("invalid_econ_list:justified_growth_repins_aggregate_ratchets" in f for f in findings_uh),
            findings_uh,
        )

        # 32. Bare Track-2a claim without fail->pass telemetry, without
        # retirement, or against a pending/retired canary is rejected and
        # cannot unlock upward aggregate ratchet repins.
        active_canaries = copy.deepcopy(self.canaries)
        active_canaries["canaries"][0]["status"] = "active"
        active_canaries["canaries"][0]["base_ci_receipt"] = {
            "status": "verified_on_base",
            "verified_failing_on_base": True,
            "base_sha": "efef742c013ebb1ac9fe294645cf7252aeb3e089",
            "ci_run_url": "https://github.com/google/anneal/actions/runs/1",
            "test_path": "ci/test_perf_budgets_v2.py",
        }
        bare_t2a = _mk_pr(
            upd={
                "artifact_size.bundled_olean.anneal_public_bytes": 16382576 + int(2.6 * MIB),
                "artifact_size.bundled_olean_public.total_bytes": 64372224 + int(2.6 * MIB),
                "artifact_size.bundled_toolchain_raw.total_bytes": 215998208 + int(2.6 * MIB),
            },
            modules_after={"Anneal.Big": {"pub": int(2.6 * MIB), "priv": 0}},
            ratchet_edits={
                "artifact_size.bundled_olean.anneal_public_bytes": math.ceil(
                    (16382576 + int(2.6 * MIB)) * 1.01
                ),
                "artifact_size.bundled_toolchain_raw.total_bytes": math.ceil(
                    (215998208 + int(2.6 * MIB)) * 1.01
                ),
            },
            track2={"canaries_unblocked": ["scale_140_locals"]},
        )
        res_bare_t2a = pb2.evaluate_pr(bare_t2a, self.v2, canaries_cfg=active_canaries)
        self.assertEqual(res_bare_t2a["verdict"], "veto")
        self.assertIsNone(res_bare_t2a["track"])

        # Fail->pass telemetry without `canaries_retired` still fails.
        no_ret_base = _base_metrics()
        no_ret_base["failing_canary.scale_140_locals.status"] = "fail"
        no_ret_pr = _mk_pr(
            base=no_ret_base,
            upd={"failing_canary.scale_140_locals.status": "pass"},
            modules_after={"Anneal.MirWp.Chunk16": {"pub": 400 * KIB, "priv": 1 * MIB}},
            track2={"canaries_unblocked": ["scale_140_locals"]},
        )
        res_no_ret = pb2.evaluate_pr(no_ret_pr, self.v2, canaries_cfg=active_canaries)
        self.assertEqual(res_no_ret["verdict"], "fail")

        # Pending reproducer canary in live registry cannot qualify Track-2a.
        pending_pr = copy.deepcopy(no_ret_pr)
        pending_pr["canaries_retired"] = ["scale_140_locals"]
        res_pending = self._eval(pending_pr)
        self.assertEqual(res_pending["verdict"], "fail")

        # 33. validate_failing_canaries rejects verified_failing_on_base=true
        # lacking base_sha / ci_run_url / existing in-tree test_path.
        bad_can = copy.deepcopy(active_canaries)
        bad_can["canaries"][0]["base_ci_receipt"]["test_path"] = "ci/does_not_exist.py"
        bad_can["canaries"][0]["base_ci_receipt"]["base_sha"] = "not-a-sha"
        can_errs = pb2.validate_failing_canaries(bad_can)
        self.assertTrue(any("canary_invalid_base_sha" in e for e in can_errs), can_errs)
        self.assertTrue(any("canary_missing_test_file" in e for e in can_errs), can_errs)

        # 34. validate_canaries_cross_consistency catches waived cliff units
        # missing from `recursion_cliffs`.
        missing_14 = copy.deepcopy(self.canaries)
        missing_14["recursion_cliffs"] = [
            c for c in missing_14["recursion_cliffs"] if c["unit"] != "14"
        ]
        cross_errs = pb2.validate_canaries_cross_consistency(self.v2, missing_14)
        self.assertIn("unregistered_waived_cliff_unit:14", cross_errs)

        # 35. Private .olean.private bloat offset by public .olean shrink is
        # vetoed (both with empty modules and with phantom split lineage).
        pr_priv_launder = _mk_pr(
            upd={
                "artifact_size.bundled_olean_public.total_bytes": 64372224 - 2 * MIB,
                "artifact_size.bundled_toolchain_raw.total_bytes": 215998208,
            }
        )
        res_pl = self._eval(pr_priv_launder)
        self.assertEqual(res_pl["verdict"], "veto")
        self.assertTrue(any("a:gross_priv_underreported" in v for v in res_pl["veto"]))

        # 36. Normalized unit IDs zero-pad (`u8` == `u08`) and split hyphens
        # (`06-byte-slice` == `06`).
        res_u8_dup = self._eval(
            _mk_pr(
                modules_after={"M": {"pub": 300 * KIB, "priv": 0}},
                customer={
                    "u8": {"dN_ndjson_mib": -15},
                    "u08": {"dN_ndjson_mib": -15},
                },
            )
        )
        self.assertEqual(res_u8_dup["verdict"], "veto")
        self.assertTrue(any("a:duplicate_customer_unit" in v for v in res_u8_dup["veto"]))

        b_hyph = _base_metrics()
        b_hyph.pop("zerocopy_proofs.06.ndjson_bytes")
        b_hyph["zerocopy_proofs.06-byte-slice-into-byte-slice.ndjson_bytes"] = 50 * MIB
        res_hyph = self._eval(
            _mk_pr(
                base=b_hyph,
                upd={"zerocopy_proofs.06-byte-slice-into-byte-slice.ndjson_bytes": 55 * MIB},
            )
        )
        self.assertEqual(res_hyph["verdict"], "veto")
        self.assertIn("d:control_growth:06_byte_slice_into_byte_slice", res_hyph["veto"])

        # 37. Malformed recursion_cliffs entries fail closed without crashing,
        # and cold_cache_eviction_pct > 100.0 is vetoed.
        bad_cliffs = {"canaries": [], "recursion_cliffs": ["bad", {"unit": "10", "target_max_rec_depth": None}]}
        trk, vc = pb2.evaluate_track2_with_cliffs(
            _mk_pr(track2={"cliff": {"unit": "10"}}),
            self.v2["economics"],
            gross_cost=1.0,
            canaries_cfg=bad_cliffs,
        )
        self.assertIsNone(trk)
        self.assertEqual(vc, set())

        res_evict_gt100 = self._eval(_mk_pr(cold_cache_eviction_pct=150.0))
        self.assertEqual(res_evict_gt100["verdict"], "veto")
        self.assertTrue(
            any("b:cold_cache_eviction_pct" in v for v in res_evict_gt100["veto"])
        )

        # 38. Free repin of `prefix_ndjson_zst_bytes` (+7 MiB) with zero module
        # growth is priced into gross_bytes/dC and fails Step 2 / repin gate.
        pr_pref_repin = _mk_pr(
            upd={
                "artifact_size.prefix_ndjson_zst_bytes": 35577424 + 7 * MIB,
                "zerocopy_proofs.06.ndjson_bytes": 59412479 - 12 * MIB,
            },
            ratchet_edits={
                "artifact_size.prefix_ndjson_zst_bytes": math.ceil(
                    (35577424 + 7 * MIB) * 1.01
                )
            },
            customer={"u06": {"dN_ndjson_mib": -12.0}},
        )
        res_prp = self._eval(pr_pref_repin)
        self.assertEqual(res_prp["verdict"], "veto")
        self.assertGreaterEqual(res_prp["gross_bytes"], 7 * MIB)
        self.assertTrue(
            any("g:unqualified_repin" in v for v in res_prp["veto"]), res_prp
        )

        # Upward repin when metric did not grow is vetoed even if qualified.
        pr_flat_repin = _mk_pr(
            upd={"memory_rss.zerocopy_06_conron_jobs1.maxrss_kib": 180 * 1024},
            ratchet_edits={"artifact_size.prefix_ndjson_zst_bytes": 36000000},
            customer={"u06": {"dR_conron_mib": -120, "R_before_mib": 300}},
        )
        res_fr = self._eval(pr_flat_repin)
        self.assertEqual(res_fr["verdict"], "veto")
        self.assertTrue(
            any("g:repin_without_priced_growth" in v for v in res_fr["veto"]), res_fr
        )

        # 39. Track-2c rejects self-declared `canonical: True` and unbacked
        # closure metrics.
        pr_t2c_spoof = _mk_pr(
            modules_after={"Anneal.Big": {"pub": 500 * KIB, "priv": 0}},
            track2={
                "closure": {
                    "canonical": True,
                    "ndjson_or_dag_drop_pct": 50.0,
                    "jobs1_rss_nonregress": True,
                    "axioms_nonregress": True,
                }
            },
        )
        self.assertEqual(self._eval(pr_t2c_spoof)["verdict"], "fail")

        pr_t2c_unbacked = _mk_pr(
            modules_after={"Anneal.Big": {"pub": 500 * KIB, "priv": 0}},
            track2={
                "closure": {
                    "unit": "06",
                    "ndjson_or_dag_drop_pct": 50.0,
                    "jobs1_rss_nonregress": True,
                    "axioms_nonregress": True,
                }
            },
        )
        self.assertEqual(self._eval(pr_t2c_unbacked)["verdict"], "fail")

        # 40. Omitting mandatory Step-1(a)/(b)/(d)/(e)/(f)/(h) telemetry fields
        # fails closed.
        for field, expected_veto in (
            ("inspect_errors", "a:missing_inspect_errors"),
            ("health_after", "a:missing_proof_health"),
            ("used_axioms", "a:missing_used_axioms"),
            ("reached_proof_consts", "a:missing_reached_proof_consts"),
            ("replay_ratio", "e:missing_replay"),
            ("max_rec_depth_increase", "a:missing_max_rec_depth_increase"),
            ("safety_doc_loss", "a:missing_safety_doc_loss"),
            ("negctl_false_pass", "a:missing_negctl_false_pass"),
            ("waiver_cleared_not_retired", "a:missing_waiver_cleared_not_retired"),
        ):
            pr_omit = _mk_pr()
            pr_omit.pop(field)
            res_om = self._eval(pr_omit)
            self.assertEqual(res_om["verdict"], "veto", field)
            self.assertIn(expected_veto, res_om["veto"], (field, res_om))

        # 41. Track-2a rejects a PR that lists `canaries_retired` while keeping
        # the canary `status == "active"` in `head_canaries_cfg`.
        res_not_ret_head = pb2.evaluate_pr(
            {
                **_mk_pr(
                    base={
                        **_base_metrics(),
                        "failing_canary.scale_140_locals.status": "fail",
                    },
                    upd={"failing_canary.scale_140_locals.status": "pass"},
                    modules_after={"Anneal.Chunk": {"pub": 400 * KIB, "priv": 0}},
                    track2={"canaries_unblocked": ["scale_140_locals"]},
                    canaries_retired=["scale_140_locals"],
                )
            },
            self.v2,
            canaries_cfg=active_canaries,
            head_canaries_cfg=active_canaries,
        )
        self.assertEqual(res_not_ret_head["verdict"], "veto")
        self.assertIn(
            "a:canary_not_retired_in_head:scale_140_locals",
            res_not_ret_head["veto"],
        )

        # 42. Fabricated Track-1 customer claims (unchanged NDJSON telemetry or
        # unverified dR_elab_mib) are vetoed and cannot unlock repins or Step 2.
        pr_fab_nd = _mk_pr(
            upd={"artifact_size.prefix_ndjson_zst_bytes": 35577424 + 7 * MIB},
            ratchet_edits={
                "artifact_size.prefix_ndjson_zst_bytes": math.ceil(
                    (35577424 + 7 * MIB) * 1.01
                )
            },
            customer={"u06": {"dN_ndjson_mib": -200.0}},
        )
        res_fnd = self._eval(pr_fab_nd)
        self.assertEqual(res_fnd["verdict"], "veto")
        self.assertTrue(
            any("a:customer_telemetry_mismatch:u06:dN_ndjson_mib" in v for v in res_fnd["veto"]),
            res_fnd,
        )

        pr_fab_elab = _mk_pr(
            modules_after={"Anneal.Bloat": {"pub": 3 * MIB, "priv": 0}},
            customer={"u06": {"dR_elab_mib": -1000.0}},
        )
        res_felab = self._eval(pr_fab_elab)
        self.assertEqual(res_felab["verdict"], "veto")
        self.assertTrue(
            any("a:unverified_customer_elab_rss:u06" in v for v in res_felab["veto"]),
            res_felab,
        )

        # 43. Raising a ratcheted-exemption current_cap above its anchored
        # `legacy_baseline_bytes` fails both validate_budgets_v2 and v1 check.
        cfg_huge_ex = copy.deepcopy(self.v2)
        cfg_huge_ex["ratchets"][0]["current_cap"] = 10**10
        f_huge = pb2.validate_budgets_v2(cfg_huge_ex)
        self.assertTrue(
            any("exemption_cap_above_baseline_headroom" in f for f in f_huge), f_huge
        )
        v1_raw_chk = json.loads(pb2.DEFAULT_BUDGETS_V1_PATH.read_text(encoding="utf-8"))
        v1_huge = pb2.check_v1_preservation(v1_raw_chk, cfg_huge_ex)
        self.assertTrue(
            any("v1_exemption_cap_above_baseline" in f for f in v1_huge), v1_huge
        )

        # 44. Track-1 cherry-picking (listing improved u06 while omitting
        # regressed u16 RSS +300 MiB) is vetoed.
        pr_cherry = _mk_pr(
            upd={
                "memory_rss.zerocopy_06_conron_jobs1.maxrss_kib": 180 * 1024,
                "memory_rss.zerocopy_16_conron_jobs1.maxrss_kib": 610 * 1024,
            },
            modules_after={"Anneal.Big": {"pub": 0, "priv": 1 * MIB}},
            customer={"u06": {"dR_conron_mib": -120, "R_before_mib": 300}},
        )
        res_ch = self._eval(pr_cherry)
        self.assertEqual(res_ch["verdict"], "veto")
        self.assertIn("a:omitted_regressed_customer_unit:16", res_ch["veto"])

        # 45. Head-vs-base diff catches sneaky Band-1 loosening and ratchet
        # raises even when PR omits `budget_edits`/`ratchet_edits`.
        head_loosen = copy.deepcopy(self.v2)
        head_loosen["budgets"][0]["max_value"] = 999999.0
        res_hl = pb2.evaluate_pr(
            _mk_pr(), self.v2, canaries_cfg=self.canaries, head_cfg=head_loosen
        )
        self.assertEqual(res_hl["verdict"], "veto")
        self.assertTrue(any("g:band1_loosened" in v for v in res_hl["veto"]), res_hl)

        head_repin = copy.deepcopy(self.v2)
        head_repin["ratchets"][0]["current_cap"] += 100
        res_hr = pb2.evaluate_pr(
            _mk_pr(), self.v2, canaries_cfg=self.canaries, head_cfg=head_repin
        )
        self.assertEqual(res_hr["verdict"], "veto")
        self.assertTrue(
            any("g:nonrepinnable_raised" in v for v in res_hr["veto"]), res_hr
        )

        # 46. Fail-closed base->head policy diff rejects every unapproved head
        # loosening (allowed_axioms, private_shipping_retired, deadband,
        # cold-cache floor, min_count_value, legacy flags, waiver ID swap).
        def _mutate_head(fn):
            h = copy.deepcopy(self.v2)
            fn(h)
            return h

        base_with_waiver = copy.deepcopy(self.v2)
        base_with_waiver["economics"]["pending_adoption_waivers"] = [{"id": "w1", "active": True}]
        head_swap_waiver = copy.deepcopy(base_with_waiver)
        head_swap_waiver["economics"]["pending_adoption_waivers"] = [{"id": "w2", "active": True}]
        res_wswap = pb2.evaluate_pr(
            _mk_pr(), base_with_waiver, canaries_cfg=self.canaries, head_cfg=head_swap_waiver
        )
        self.assertEqual(res_wswap["verdict"], "veto")
        self.assertTrue(any("g:head_waivers_added" in v for v in res_wswap["veto"]), res_wswap)

        head_mutations = [
            ("allowed_axioms", lambda h: h["economics"].__setitem__("allowed_axioms", ["propext", "Classical.choice"])),
            ("private_retired", lambda h: h["economics"].__setitem__("private_shipping_retired", True)),
            ("deadband_raise", lambda h: h["economics"].__setitem__("conron_rss_deadband_pct", 90.0)),
            ("deadband_drop_pct", lambda h: h["economics"].__setitem__("conron_rss_deadband_pct", 0.01)),
            ("deadband_drop_mib", lambda h: h["economics"].__setitem__("conron_rss_deadband_min_mib", 0.01)),
            (
                "cold_evict",
                lambda h: [
                    r.__setitem__("min_cold_cache_eviction_pct", 0.0)
                    for r in h["budgets"]
                    if r.get("metric") == "memory_rss.batch_4way_cgroup.maxrss_kib"
                ],
            ),
            (
                "min_count_drop",
                lambda h: [
                    r.__setitem__("min_count_value", 0)
                    for r in h["budgets"]
                    if r.get("metric") == "zerocopy_proofs.suite.t_proof_ms_per_fn"
                ],
            ),
            (
                "min_count_raise",
                lambda h: [
                    r.__setitem__("min_count_value", 10**9)
                    for r in h["budgets"]
                    if r.get("metric") == "zerocopy_proofs.suite.t_proof_ms_per_fn"
                ],
            ),
            (
                "min_history_raise",
                lambda h: [
                    r.__setitem__("min_history", 10**9)
                    for r in h["budgets"]
                    if r.get("metric") == "zerocopy_proofs.suite.t_proof_ms_per_fn"
                ],
            ),
            ("severity_downgrade", lambda h: h["budgets"][0].__setitem__("severity", "warn")),
            ("add_legacy_debt", lambda h: h["budgets"][0].__setitem__("base_relative_when_legacy_debt", True)),
            ("add_legacy_hard", lambda h: h["budgets"][0].__setitem__("legacy_hard_max_value", 999999.0)),
            (
                "append_warn_rule",
                lambda h: h["budgets"].append(
                    {
                        "metric": "artifact_size.extra_warn.bytes",
                        "max_value": 1024,
                        "severity": "warn",
                    }
                ),
            ),
            (
                "append_legacy_rule",
                lambda h: h["budgets"].append(
                    {
                        "metric": "artifact_size.module.trustedboundary.olean_bytes_alt",
                        "max_value": 26214400,
                        "base_relative_when_legacy_debt": True,
                    }
                ),
            ),
            (
                "append_pattern_legacy_hard",
                lambda h: h["budgets"].append(
                    {
                        "pattern": "artifact_size.module.anneal_*.olean_bytes",
                        "max_value": 2097152,
                        "legacy_hard_max_value": 5242880,
                    }
                ),
            ),
            (
                "append_allowed_values",
                lambda h: h["budgets"].append(
                    {"pattern": "memory_rss.*", "allowed_values": ["warm", "cold"]}
                ),
            ),
            (
                "append_non_numeric_max",
                lambda h: h["budgets"].append(
                    {"metric": "artifact_size.extra.bytes", "max_value": "unbounded"}
                ),
            ),
            (
                "duplicate_budget_selector",
                lambda h: h["budgets"].append(
                    {
                        "metric": "artifact_size.module.trustedboundary.olean_bytes",
                        "max_value": 26214400,
                        "base_relative_when_legacy_debt": True,
                    }
                ),
            ),
        ]
        for label, mut in head_mutations:
            with self.subTest(head_mutation=label):
                res_m = pb2.evaluate_pr(
                    _mk_pr(), self.v2, canaries_cfg=self.canaries, head_cfg=_mutate_head(mut)
                )
                self.assertEqual(res_m["verdict"], "veto", (label, res_m))

        dup_cfg = _mutate_head(
            lambda h: h["budgets"].append(
                {
                    "metric": "artifact_size.module.trustedboundary.olean_bytes",
                    "max_value": 26214400,
                }
            )
        )
        self.assertTrue(
            any("duplicate_budget_selector" in f for f in pb2.validate_budgets_v2(dup_cfg))
        )

        # Strictly tightening head-only numeric rule (`severity: fail`) passes.
        tight_head = _mutate_head(
            lambda h: h["budgets"].append(
                {
                    "metric": "artifact_size.extra_tight.bytes",
                    "max_value": 1024,
                    "severity": "fail",
                }
            )
        )
        self.assertEqual(
            pb2.evaluate_pr(
                _mk_pr(), self.v2, canaries_cfg=self.canaries, head_cfg=tight_head
            )["verdict"],
            "pass",
        )

        bad_ax_cfg = _mutate_head(
            lambda h: h["economics"].__setitem__("allowed_axioms", ["propext", "Classical.choice"])
        )
        self.assertTrue(
            any("invalid_allowed_axioms" in f for f in pb2.validate_budgets_v2(bad_ax_cfg))
        )

        # Downgrading a v1-preserved rule's severity to `warn` breaks v1 check.
        v1_cfg = json.loads(pb2.DEFAULT_BUDGETS_V1_PATH.read_text(encoding="utf-8"))
        warn_v2 = _mutate_head(
            lambda h: [
                r.__setitem__("severity", "warn")
                for r in h["budgets"]
                if (r.get("metric") or r.get("pattern"))
                == "artifact_size.bin.cargo_anneal_bytes"
            ]
        )
        v1_warn_issues = pb2.check_v1_preservation(v1_cfg, warn_v2)
        self.assertTrue(
            any("v1_budget_severity_downgraded:artifact_size.bin.cargo_anneal_bytes" in i for i in v1_warn_issues),
            v1_warn_issues,
        )

        # 47. Cumulative unjustified-growth counter is enforced in both modes:
        # standalone mode requires conservative `head_cum >= next_cum` when
        # unqualified gross growth > 0; external-ledger mode lets PR heads
        # leave CODEOWNERS budgets JSON untouched while chained PRs fail once
        # crossing 1 MiB. Partial under-reports and resets always veto.
        pr_200k = _mk_pr(modules_after={"Anneal.Small": {"pub": 0, "priv": 200 * KIB}})
        res_unadv_standalone = pb2.evaluate_pr(
            pr_200k, self.v2, canaries_cfg=self.canaries, head_cfg=self.v2
        )
        self.assertEqual(res_unadv_standalone["verdict"], "veto", res_unadv_standalone)
        self.assertIn(
            "g:cumulative_counter_underreported:want>=204800:got=0",
            res_unadv_standalone["veto"],
        )
        res_unadv_ledger = pb2.evaluate_pr(
            pr_200k,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            ledger_cumulative_bytes=0,
        )
        self.assertEqual(res_unadv_ledger["verdict"], "pass", res_unadv_ledger)
        self.assertEqual(
            res_unadv_ledger["next_cumulative_unjustified_growth_bytes"], 200 * KIB
        )

        # Partial manual under-report (0 < head_cum < next_cum) is vetoed in
        # both modes, while conservative pre-advance (head_cum >= next_cum)
        # passes.
        head_under = _mutate_head(
            lambda h: h["economics"].__setitem__("cumulative_unjustified_growth_bytes", 50 * KIB)
        )
        for led_val in (None, 0):
            res_under = pb2.evaluate_pr(
                pr_200k,
                self.v2,
                canaries_cfg=self.canaries,
                head_cfg=head_under,
                ledger_cumulative_bytes=led_val,
            )
            self.assertEqual(res_under["verdict"], "veto", (led_val, res_under))
            self.assertTrue(
                any("g:cumulative_counter_underreported" in v for v in res_under["veto"]),
                (led_val, res_under),
            )
        head_cons = _mutate_head(
            lambda h: h["economics"].__setitem__("cumulative_unjustified_growth_bytes", 256 * KIB)
        )
        self.assertEqual(
            pb2.evaluate_pr(
                pr_200k, self.v2, canaries_cfg=self.canaries, head_cfg=head_cons
            )["verdict"],
            "pass",
        )

        ledger_val = 0
        for step in range(5):
            res_step = pb2.evaluate_pr(
                pr_200k,
                self.v2,
                canaries_cfg=self.canaries,
                head_cfg=self.v2,
                ledger_cumulative_bytes=ledger_val,
            )
            self.assertEqual(res_step["verdict"], "pass", (step, res_step))
            self.assertEqual(
                res_step["next_cumulative_unjustified_growth_bytes"], (step + 1) * 200 * KIB
            )
            ledger_val = res_step["next_cumulative_unjustified_growth_bytes"]
        # 6th 200 KiB PR crosses 1 MiB (1200 KiB > 1024 KiB) -> fails Step 2.
        res_over = pb2.evaluate_pr(
            pr_200k,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            ledger_cumulative_bytes=ledger_val,
        )
        self.assertEqual(res_over["verdict"], "fail", res_over)

        # Resetting cumulative counter downward on a zero-growth PR is vetoed.
        cur_cfg = copy.deepcopy(self.v2)
        cur_cfg["economics"]["cumulative_unjustified_growth_bytes"] = ledger_val
        res_reset = pb2.evaluate_pr(
            _mk_pr(), cur_cfg, canaries_cfg=self.canaries, head_cfg=self.v2
        )
        self.assertEqual(res_reset["verdict"], "veto")
        self.assertTrue(any("g:cumulative_counter_reset" in v for v in res_reset["veto"]))

        # Resetting cumulative counter on a qualifying Track-2c PR also vetoes.
        base_900k = copy.deepcopy(self.v2)
        base_900k["economics"]["cumulative_unjustified_growth_bytes"] = 900 * KIB
        t2c_base = _base_metrics()
        t2c_base["suite.lincert_suite_a_b7.ndjson_bytes"] = 20 * MIB
        t2c_base["suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib"] = 300 * 1024
        pr_t2c_qual = _mk_pr(
            base=t2c_base,
            upd={
                "suite.lincert_suite_a_b7.ndjson_bytes": int(9.78 * MIB),
                "suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib": 280 * 1024,
            },
            modules_after={
                "Anneal.Auto.LinCert": {"pub": int(269 * KIB), "priv": int(455 * KIB)}
            },
            track2={
                "closure": {
                    "suite": "lincert_suite_a_b7",
                    "jobs1_rss_nonregress": True,
                    "axioms_nonregress": True,
                }
            },
        )
        res_qok = pb2.evaluate_pr(
            pr_t2c_qual, base_900k, canaries_cfg=self.canaries, head_cfg=base_900k
        )
        self.assertEqual(res_qok["verdict"], "pass", res_qok)
        self.assertEqual(res_qok["track"], "2c", res_qok)
        self.assertEqual(res_qok["next_cumulative_unjustified_growth_bytes"], 900 * KIB)
        res_qreset = pb2.evaluate_pr(
            pr_t2c_qual, base_900k, canaries_cfg=self.canaries, head_cfg=self.v2
        )
        self.assertEqual(res_qreset["verdict"], "veto", res_qreset)
        self.assertTrue(
            any("g:cumulative_counter_reset" in v for v in res_qreset["veto"]),
            res_qreset,
        )

        # 48. Track-1 listed customer units cannot conceal NDJSON or elab RSS
        # regressions by omitting claim keys or declaring zero.
        econ = self.v2["economics"]
        nd_base = _base_metrics()
        nd_base["memory_rss.zerocopy_06_conron_jobs1.maxrss_kib"] = 700 * 1024
        nd_base["zerocopy_proofs.06.ndjson_bytes"] = 10 * MIB
        nd_base["zerocopy_proofs.06.elab_maxrss_kib"] = 200 * 1024
        pr_honest_nd = _mk_pr(
            base=nd_base,
            upd={
                "memory_rss.zerocopy_06_conron_jobs1.maxrss_kib": 430 * 1024,
                "zerocopy_proofs.06.ndjson_bytes": 15 * MIB,
                "zerocopy_proofs.06.elab_maxrss_kib": 264 * 1024,
            },
            customer={
                "06_ptr_invariants_and_aligned": {
                    "R_before_mib": 700.0,
                    "dR_conron_mib": -270.0,
                    "dN_ndjson_mib": 5.0,
                    "dR_elab_mib": 64.0,
                }
            },
        )
        pr_omit_nd_elab = copy.deepcopy(pr_honest_nd)
        pr_omit_nd_elab["customer"]["06_ptr_invariants_and_aligned"].pop("dN_ndjson_mib")
        pr_omit_nd_elab["customer"]["06_ptr_invariants_and_aligned"].pop("dR_elab_mib")
        honest_b, honest_errs = pb2._compute_track1_benefit_checked(pr_honest_nd, econ)
        omit_b, omit_errs = pb2._compute_track1_benefit_checked(pr_omit_nd_elab, econ)
        self.assertEqual(honest_errs, [])
        self.assertEqual(omit_errs, [])
        self.assertAlmostEqual(omit_b, honest_b, places=6)

        pr_dishonest_elab = copy.deepcopy(pr_honest_nd)
        pr_dishonest_elab["customer"]["06_ptr_invariants_and_aligned"]["dR_elab_mib"] = 0.0
        _, dish_errs = pb2._compute_track1_benefit_checked(pr_dishonest_elab, econ)
        self.assertTrue(
            any("a:customer_telemetry_mismatch:06_ptr_invariants_and_aligned:dR_elab_mib" in e for e in dish_errs),
            dish_errs,
        )

        # 49. Head-introduced tightenings (lowered Band-1 cap, new ratchet, new
        # required_key) must be satisfied by this PR's own `after` telemetry.
        head_tight_cap = _mutate_head(
            lambda h: [
                r.__setitem__("max_value", 1)
                for r in h["budgets"]
                if (r.get("metric") or r.get("pattern"))
                == "artifact_size.bin.cargo_anneal_bytes"
            ]
        )
        res_hc = pb2.evaluate_pr(
            _mk_pr(), self.v2, canaries_cfg=self.canaries, head_cfg=head_tight_cap
        )
        self.assertEqual(res_hc["verdict"], "veto", res_hc)
        self.assertTrue(
            any("g:head_tightening_violated_by_after:band1:" in v for v in res_hc["veto"]),
            res_hc,
        )

        head_tight_ratchet = _mutate_head(
            lambda h: h["ratchets"].append(
                {
                    "metric": "artifact_size.bin.cargo_anneal_bytes",
                    "current_cap": 1,
                    "target_cap": 1,
                    "tolerance_pct": 0.0,
                    "auto_tighten": True,
                    "allow_justified_repin": False,
                }
            )
        )
        res_hrat = pb2.evaluate_pr(
            _mk_pr(), self.v2, canaries_cfg=self.canaries, head_cfg=head_tight_ratchet
        )
        self.assertEqual(res_hrat["verdict"], "veto", res_hrat)
        self.assertTrue(
            any(
                "g:head_tightening_violated_by_after:ratchet_exceeded:artifact_size.bin.cargo_anneal_bytes"
                in v
                for v in res_hrat["veto"]
            ),
            res_hrat,
        )

        head_new_req = _mutate_head(
            lambda h: h["required_keys"].append("artifact_size.never_emitted.bytes")
        )
        res_hreq = pb2.evaluate_pr(
            _mk_pr(), self.v2, canaries_cfg=self.canaries, head_cfg=head_new_req
        )
        self.assertEqual(res_hreq["verdict"], "veto", res_hreq)
        self.assertTrue(
            any(
                "g:head_tightening_violated_by_after:required_key:artifact_size.never_emitted.bytes"
                in v
                for v in res_hreq["veto"]
            ),
            res_hreq,
        )

        # 50. Track-2b cliff claims are cross-checked against compile_ms,
        # replay_ms, and proof_olean_bytes telemetry (no self-attestation).
        pr_spoof_compile = _mk_pr(
            upd={
                "memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 166 * 1024,
                "zerocopy_proofs.10.ndjson_bytes": 20480000,
                "zerocopy_proofs.10.max_rec_depth_opt": 512,
                "zerocopy_proofs.10.compile_ms": 9000.0,  # Only 10% drop!
                "zerocopy_proofs.10.replay_ms": 850.0,
                "zerocopy_proofs.10.proof_olean_bytes": 1814192,
            },
            modules_after={"Anneal.MirWp.MarkerCrate": {"pub": 180 * KIB, "priv": 220 * KIB}},
            track2={
                "cliff": {
                    "unit": "10",
                    "compile_drop_pct": 76.7,
                    "replay_drop_pct": 83.0,
                    "jobs1_rss_nonregress": True,
                    "noncomputable": True,
                    "proof_olean_bytes": 1814192,
                    "ndjson_ratio": 20.48 / 16.57,
                }
            },
        )
        self.assertEqual(self._eval(pr_spoof_compile)["verdict"], "fail")

        pr_spoof_olean = copy.deepcopy(pr_spoof_compile)
        pr_spoof_olean["after"]["zerocopy_proofs.10.compile_ms"] = 2330.0
        pr_spoof_olean["after"]["zerocopy_proofs.10.proof_olean_bytes"] = 4 * MIB
        self.assertEqual(self._eval(pr_spoof_olean)["verdict"], "fail")

        pr_missing_comp = copy.deepcopy(pr_spoof_compile)
        pr_missing_comp["after"].pop("zerocopy_proofs.10.compile_ms")
        self.assertEqual(self._eval(pr_missing_comp)["verdict"], "fail")

        # 51. Empty recursion_cliffs end-state is valid; baseline-headroom
        # applies to every ratchet with legacy_baseline_bytes; cleared cliff
        # waivers must be retired in head_cfg / head_canaries_cfg.
        empty_cliffs = copy.deepcopy(self.canaries)
        empty_cliffs["recursion_cliffs"] = []
        self.assertEqual(pb2.validate_failing_canaries(empty_cliffs), [])
        no_waivers = _mutate_head(
            lambda h: [
                r.__setitem__("legacy_waived_units", [])
                for r in h["budgets"]
                if r.get("pattern") == "zerocopy_proofs.*.max_rec_depth_opt"
            ]
        )
        self.assertEqual(
            pb2.validate_canaries_cross_consistency(no_waivers, empty_cliffs), []
        )

        bad_tb_cap = _mutate_head(
            lambda h: [
                r.__setitem__("current_cap", 26000000)
                for r in h["ratchets"]
                if r.get("metric") == "artifact_size.module.trustedboundary.olean_bytes"
            ]
        )
        self.assertTrue(
            any(
                "ratchet_cap_above_baseline_headroom:artifact_size.module.trustedboundary.olean_bytes"
                in f
                for f in pb2.validate_budgets_v2(bad_tb_cap)
            )
        )

        pr_u10_cleared = _mk_pr(
            upd={
                "memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 166 * 1024,
                "zerocopy_proofs.10.ndjson_bytes": 20480000,
                "zerocopy_proofs.10.max_rec_depth_opt": 512,
                "zerocopy_proofs.10.compile_ms": 2330.0,
                "zerocopy_proofs.10.replay_ms": 850.0,
                "zerocopy_proofs.10.proof_olean_bytes": 1814192,
            }
        )
        res_unret = pb2.evaluate_pr(
            pr_u10_cleared,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_unret["verdict"], "veto", res_unret)
        self.assertIn("h:waiver_unretired_in_head:10", res_unret["veto"])
        self.assertIn("h:cliff_unretired_in_head:10", res_unret["veto"])

        head_ret_v2 = _mutate_head(
            lambda h: [
                r.__setitem__(
                    "legacy_waived_units",
                    [u for u in r["legacy_waived_units"] if u != "10"],
                )
                for r in h["budgets"]
                if r.get("pattern") == "zerocopy_proofs.*.max_rec_depth_opt"
            ]
        )
        head_ret_can = copy.deepcopy(self.canaries)
        head_ret_can["recursion_cliffs"][0]["status"] = "retired"
        res_ret_ok = pb2.evaluate_pr(
            pr_u10_cleared,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_ret_v2,
            head_canaries_cfg=head_ret_can,
        )
        self.assertEqual(res_ret_ok["verdict"], "pass", res_ret_ok)

        # 52. Missing `generated_units` / `modified_units` fail closed, and new
        # units absent from `before` telemetry get strict generated caps even
        # when `generated_units` is empty.
        pr_g01_no_field = _mk_pr(
            upd={
                "zerocopy_proofs.20.ndjson_bytes": int(11.24 * MIB),
                "zerocopy_proofs.20.ndjson_bytes_per_fn": int(1.4 * MIB),
            }
        )
        pr_g01_no_field.pop("generated_units")
        res_no_gen = self._eval(pr_g01_no_field)
        self.assertEqual(res_no_gen["verdict"], "veto", res_no_gen)
        self.assertIn("a:missing_generated_units", res_no_gen["veto"])

        pr_no_mod = _mk_pr()
        pr_no_mod.pop("modified_units")
        res_no_mod = self._eval(pr_no_mod)
        self.assertEqual(res_no_mod["verdict"], "veto", res_no_mod)
        self.assertIn("a:missing_modified_units", res_no_mod["veto"])

        # Even with `generated_units: []`, brand-new units 20 and 21 (absent
        # from `before`) still get strict generated-unit caps.
        pr_g01_empty_gen = _mk_pr(
            upd={
                "zerocopy_proofs.20.ndjson_bytes": int(11.24 * MIB),
                "zerocopy_proofs.20.ndjson_bytes_per_fn": int(1.4 * MIB),
            }
        )
        self.assertEqual(self._eval(pr_g01_empty_gen)["verdict"], "veto")

        pr_g02_empty_gen = _mk_pr(upd={"zerocopy_proofs.21.tree_to_dag_ratio": 39.9})
        self.assertEqual(self._eval(pr_g02_empty_gen)["verdict"], "veto")

        # 53. check_v1_preservation guards T_proof gate activation fields
        # (window, min_history, min_count_metric, min_count_value) & rolling.
        v1_tproof_muts = [
            (
                "window",
                "v1_window_changed",
                lambda h: [
                    r.__setitem__("window", 99)
                    for r in h["budgets"]
                    if r.get("metric") == "zerocopy_proofs.suite.t_proof_ms_per_fn"
                ],
            ),
            (
                "min_history",
                "v1_min_history_loosened",
                lambda h: [
                    r.__setitem__("min_history", 500)
                    for r in h["budgets"]
                    if r.get("metric") == "zerocopy_proofs.suite.t_proof_ms_per_fn"
                ],
            ),
            (
                "min_count_metric",
                "v1_min_count_metric_changed",
                lambda h: [
                    r.__setitem__("min_count_metric", "bogus")
                    for r in h["budgets"]
                    if r.get("metric") == "zerocopy_proofs.suite.t_proof_ms_per_fn"
                ],
            ),
            (
                "min_count_value",
                "v1_min_count_value_loosened",
                lambda h: [
                    r.__setitem__("min_count_value", 100000)
                    for r in h["budgets"]
                    if r.get("metric") == "zerocopy_proofs.suite.t_proof_ms_per_fn"
                ],
            ),
            (
                "rolling_confirmed_z",
                "v1_rolling_loosened:confirmed_z",
                lambda h: h["rolling"].__setitem__("confirmed_z", 99.0),
            ),
            (
                "rolling_window",
                "v1_rolling_changed:window",
                lambda h: h["rolling"].__setitem__("window", 99),
            ),
        ]
        for label, want_prefix, mut in v1_tproof_muts:
            with self.subTest(v1_preserve=label):
                issues = pb2.check_v1_preservation(v1_cfg, _mutate_head(mut))
                self.assertTrue(
                    any(want_prefix in iss for iss in issues), (label, issues)
                )

        # 54. `anneal_mirsymexec_v2` is governed directly by the 6 MiB Band-1
        # cap; `optional_until_emitted` ratchets pass when omitted yet cannot
        # be added to mandatory ratchets in a PR head.
        pr_mv2_over = _mk_pr(
            upd={"artifact_size.module.anneal_mirsymexec_v2.olean_private_bytes": 7 * MIB}
        )
        b1_mv2 = pb2.evaluate_band1(pr_mv2_over, self.v2)
        self.assertTrue(
            any("band1:artifact_size.module.anneal_mirsymexec_v2.olean_private_bytes" in f for f in b1_mv2),
            b1_mv2,
        )
        self.assertIn(self._eval(pr_mv2_over)["verdict"], ("fail", "veto"))

        # `optional_until_emitted` ratchets pass only when absent from BOTH
        # `before` and `after`; once emitted in `before`, dropping from `after`
        # fails closed (`g:missing_ratchet_metric`).
        unemitted_base = _base_metrics()
        unemitted_base.pop(
            "artifact_size.module.anneal_wlpinvv2.olean_private_bytes", None
        )
        unemitted_base.pop(
            "artifact_size.module.anneal_pureexecv2.olean_private_bytes", None
        )
        self.assertEqual(self._eval(_mk_pr(base=unemitted_base))["verdict"], "pass")

        pr_drop_emitted_opt = _mk_pr(
            drop=["artifact_size.module.anneal_wlpinvv2.olean_private_bytes"]
        )
        res_drop_emitted = self._eval(pr_drop_emitted_opt)
        self.assertEqual(res_drop_emitted["verdict"], "veto", res_drop_emitted)
        self.assertIn(
            "g:missing_ratchet_metric:artifact_size.module.anneal_wlpinvv2.olean_private_bytes",
            res_drop_emitted["veto"],
        )

        head_make_opt = _mutate_head(
            lambda h: h["ratchets"][0].__setitem__("optional_until_emitted", True)
        )
        res_opt = pb2.evaluate_pr(
            _mk_pr(), self.v2, canaries_cfg=self.canaries, head_cfg=head_make_opt
        )
        self.assertEqual(res_opt["verdict"], "veto", res_opt)
        self.assertTrue(
            any("g:ratchet_made_optional" in v for v in res_opt["veto"]), res_opt
        )

        # 55. Programmatic evaluate_pr fails closed if head_canaries_cfg is
        # omitted on a cleared cliff; evaluate-pr CLI allows a Track-2a PR to
        # move/rename the base canary's reproducer while retiring it.
        res_no_hcan = pb2.evaluate_pr(
            pr_u10_cleared,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_ret_v2,
            head_canaries_cfg=None,
        )
        self.assertEqual(res_no_hcan["verdict"], "veto", res_no_hcan)
        self.assertIn("h:missing_head_canaries:10", res_no_hcan["veto"])

        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            base_can = copy.deepcopy(self.canaries)
            base_can["canaries"][0]["status"] = "active"
            base_can["canaries"][0]["base_ci_receipt"] = {
                "status": "verified_on_base",
                "verified_failing_on_base": True,
                "base_sha": "846601f485db3e8705a69af6ca3337184b2b1bf9",
                "ci_run_url": "https://github.com/google/anneal/actions/runs/99",
                "test_path": "tests/nonexistent_moved_reproducer.rs",
            }
            head_can = copy.deepcopy(base_can)
            head_can["canaries"][0]["status"] = "retired"
            (td / "base_can.json").write_text(json.dumps(base_can), encoding="utf-8")
            (td / "head_can.json").write_text(json.dumps(head_can), encoding="utf-8")
            t2a_base = _base_metrics()
            t2a_base["failing_canary.scale_140_locals.status"] = "fail"
            t2a_pr = _mk_pr(
                base=t2a_base,
                upd={"failing_canary.scale_140_locals.status": "pass"},
                modules_after={"Anneal.MirWp.Chunk16": {"pub": 400 * KIB, "priv": 1 * MIB}},
                track2={"canaries_unblocked": ["scale_140_locals"]},
                canaries_retired=["scale_140_locals"],
            )
            (td / "pr.json").write_text(json.dumps(t2a_pr), encoding="utf-8")
            t2a_buf = io.StringIO()
            with mock.patch("sys.stdout", t2a_buf):
                rc_t2a = pb2.main(
                    [
                        "evaluate-pr",
                        str(td / "pr.json"),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(td / "base_can.json"),
                        "--head-canaries",
                        str(td / "head_can.json"),
                        "--head-root",
                        str(td),
                        "--json",
                    ]
                )
            self.assertEqual(rc_t2a, 0, t2a_buf.getvalue())
            out_t2a = json.loads(t2a_buf.getvalue())
            self.assertEqual(out_t2a["verdict"], "pass", out_t2a)
            self.assertEqual(out_t2a["track"], "2a", out_t2a)

        # 56. Ordinary Band-1 breaches with `head_cfg == base_cfg` stay `fail`
        # (never mislabeled as `g:head_tightening_violated_by_after` vetoes).
        pr_b1_only = _mk_pr(upd={"artifact_size.bin.cargo_anneal_bytes": 200 * MIB})
        res_b1_same = pb2.evaluate_pr(
            pr_b1_only,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_b1_same["verdict"], "fail", res_b1_same)
        self.assertEqual(res_b1_same["veto"], [], res_b1_same)
        self.assertTrue(
            any("band1:artifact_size.bin.cargo_anneal_bytes" in f for f in res_b1_same["fail"]),
            res_b1_same,
        )

        # 57. Distinct full unit slugs sharing a numeric prefix (real live
        # `05_layout_add_scaled_metadata` and `05_sharded_tryfrombytes`) do not
        # collide in lookups, Track-2c canonical checks, or head diffs.
        b_two05 = _base_metrics()
        b_two05["zerocopy_proofs.05_layout_add_scaled_metadata.ndjson_bytes"] = 5 * MIB
        b_two05["zerocopy_proofs.05_sharded_tryfrombytes.ndjson_bytes"] = 12 * MIB
        b_two05["memory_rss.zerocopy_05_layout_add_scaled_metadata_conron_jobs1.maxrss_kib"] = 100 * 1024
        b_two05["memory_rss.zerocopy_05_sharded_tryfrombytes_conron_jobs1.maxrss_kib"] = 200 * 1024
        res_two05 = pb2.evaluate_pr(
            _mk_pr(base=b_two05),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_two05["verdict"], "pass", res_two05)

        # Non-canonical `05_layout_add_scaled_metadata` cannot claim Track 2c.
        pr_noncanon_05 = _mk_pr(
            base=b_two05,
            upd={"zerocopy_proofs.05_layout_add_scaled_metadata.ndjson_bytes": 2 * MIB},
            modules_after={"Anneal.Auto.Extra": {"pub": 300 * KIB, "priv": 0}},
            track2={
                "closure": {
                    "unit": "05_layout_add_scaled_metadata",
                    "jobs1_rss_nonregress": True,
                    "axioms_nonregress": True,
                }
            },
        )
        self.assertEqual(self._eval(pr_noncanon_05)["verdict"], "fail")

        # Swapping `05_sharded_tryfrombytes` for `05_layout_add_scaled_metadata`
        # in `regression_control_units` is caught by `diff_budgets_v2`.
        head_swap05 = _mutate_head(
            lambda h: h.__setitem__(
                "regression_control_units",
                [
                    "05_layout_add_scaled_metadata"
                    if u == "05_sharded_tryfrombytes"
                    else u
                    for u in h["regression_control_units"]
                ],
            )
        )
        res_swap05 = pb2.evaluate_pr(
            _mk_pr(), self.v2, canaries_cfg=self.canaries, head_cfg=head_swap05
        )
        self.assertEqual(res_swap05["verdict"], "veto", res_swap05)
        self.assertTrue(
            any("g:head_dropped_control_unit:05_sharded_tryfrombytes" in v for v in res_swap05["veto"]),
            res_swap05,
        )

        # Colliding bare + slug IDs in registry fail `validate_budgets_v2`.
        bad_col_cfg = _mutate_head(lambda h: h["regression_control_units"].append("05"))
        self.assertTrue(
            any("colliding_control_units" in f for f in pb2.validate_budgets_v2(bad_col_cfg))
        )

        # 58. Non-empty `modified_units` allows partial improvement of legacy
        # debt units (08 tree_to_dag_ratio, 16 ndjson_bytes) while rejecting
        # any worsening on modified debt units.
        pr_mod_improve = _mk_pr(
            upd={
                "zerocopy_proofs.08.tree_to_dag_ratio": 5000.0,
                "zerocopy_proofs.16.ndjson_bytes": 80 * MIB,
            },
            modified_units=["08", "16"],
        )
        self.assertEqual(
            pb2.evaluate_band1(pr_mod_improve, self.v2), []
        )
        self.assertEqual(self._eval(pr_mod_improve)["verdict"], "pass")

        pr_mod_worsen = _mk_pr(
            upd={"zerocopy_proofs.16.ndjson_bytes": 88 * MIB},
            modified_units=["16"],
        )
        self.assertTrue(
            any("band1:zerocopy_proofs.16.ndjson_bytes" in f for f in pb2.evaluate_band1(pr_mod_worsen, self.v2))
        )

        # 59. Live-format RSS keys keep full unit slugs: Track-2c on
        # `05_sharded_tryfrombytes` passes with `05_layout` present, and an
        # unlisted `05_layout` RSS doubling vetoes Track-1 anti-cherry-picking.
        pr_t2c_05_ok = _mk_pr(
            base=b_two05,
            upd={
                "zerocopy_proofs.05_sharded_tryfrombytes.ndjson_bytes": 6 * MIB,
                "memory_rss.zerocopy_05_sharded_tryfrombytes_conron_jobs1.maxrss_kib": 190 * 1024,
            },
            modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
            track2={
                "closure": {
                    "unit": "05_sharded_tryfrombytes",
                    "jobs1_rss_nonregress": True,
                    "axioms_nonregress": True,
                }
            },
        )
        res_t2c_05 = self._eval(pr_t2c_05_ok)
        self.assertEqual(res_t2c_05["verdict"], "pass", res_t2c_05)
        self.assertEqual(res_t2c_05["track"], "2c", res_t2c_05)

        pr_05_cherry = _mk_pr(
            base=b_two05,
            upd={
                "memory_rss.zerocopy_05_sharded_tryfrombytes_conron_jobs1.maxrss_kib": 100 * 1024,
                "memory_rss.zerocopy_05_layout_add_scaled_metadata_conron_jobs1.maxrss_kib": 300 * 1024,
            },
            modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
            customer={
                "05_sharded_tryfrombytes": {
                    "R_before_mib": 200.0,
                    "dR_conron_mib": -100.0,
                }
            },
        )
        res_05_ch = self._eval(pr_05_cherry)
        self.assertEqual(res_05_ch["verdict"], "veto", res_05_ch)
        self.assertIn(
            "a:omitted_regressed_customer_unit:05_layout_add_scaled_metadata",
            res_05_ch["veto"],
        )

        # 60. Dropping a Band-1-governed metric present in `before` fails closed
        # (`a:metric_dropped:<key>`) unless explicitly declared removed.
        for drop_key in (
            "artifact_size.bin.cargo_anneal_bytes",
            "zerocopy_proofs.11.health_errors",
            "zerocopy_proofs.11.max_rec_depth_opt",
            "memory_rss.zerocopy_11_conron_jobs1.maxrss_kib",
        ):
            with self.subTest(dropped_metric=drop_key):
                res_dm = self._eval(_mk_pr(drop=[drop_key]))
                self.assertEqual(res_dm["verdict"], "veto", (drop_key, res_dm))
                self.assertIn(f"a:metric_dropped:{drop_key}", res_dm["veto"])

        # Genuine unit removal drops ALL of that unit's metrics from `after`.
        all_u11_keys = [
            k
            for k in _base_metrics()
            if (u := pb2.unit_of_metric(k)) is not None
            and pb2._normalize_unit_id(u) == "11"
        ]
        res_rem_u11 = self._eval(_mk_pr(drop=all_u11_keys, removed_units=["11"]))
        self.assertEqual(res_rem_u11["verdict"], "pass", res_rem_u11)

        # Partial-unit drop with a spoofed `removed_units` claim still vetoes.
        res_partial_u10 = self._eval(
            _mk_pr(
                drop=["zerocopy_proofs.10.tree_to_dag_ratio"],
                removed_units=["10"],
            )
        )
        self.assertEqual(res_partial_u10["verdict"], "veto", res_partial_u10)
        self.assertIn(
            "a:metric_dropped:zerocopy_proofs.10.tree_to_dag_ratio",
            res_partial_u10["veto"],
        )

        # 61. Deleting/splitting a non-optional legacy-debt module (e.g.
        # `Anneal.MirWp.V2Memory`) passes when declared in `removed_modules`,
        # absent from `modules_after` and `after`, and optionally dropped from
        # `ratchets` + `ratcheted_exemptions` in head; unverified drops veto.
        v2m_key = "artifact_size.module.anneal_mirwp_v2memory.olean_private_bytes"
        head_drop_v2m = copy.deepcopy(self.v2)
        head_drop_v2m["ratchets"] = [
            r for r in head_drop_v2m["ratchets"] if r["metric"] != v2m_key
        ]
        for br in head_drop_v2m["budgets"]:
            if "ratcheted_exemptions" in br:
                br["ratcheted_exemptions"] = [
                    x for x in br["ratcheted_exemptions"] if x != v2m_key
                ]
        self.assertEqual(pb2.validate_budgets_v2(head_drop_v2m), [])

        pr_del_v2m = _mk_pr(
            drop=[v2m_key],
            removed_modules=["Anneal.MirWp.V2Memory"],
            modules_after={},
        )
        res_del_clean = pb2.evaluate_pr(
            pr_del_v2m,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_drop_v2m,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_del_clean["verdict"], "pass", res_del_clean)

        # Leaving head_cfg unchanged while deleting the module also passes.
        res_del_keep = pb2.evaluate_pr(
            pr_del_v2m,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_del_keep["verdict"], "pass", res_del_keep)

        # Dropping the ratchet without `removed_modules` or while the module
        # remains in `modules_after` / `after` still vetoes fail-closed.
        res_del_undeclared = pb2.evaluate_pr(
            _mk_pr(drop=[v2m_key], modules_after={}),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_drop_v2m,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_del_undeclared["verdict"], "veto", res_del_undeclared)
        self.assertIn(f"g:ratchet_dropped:{v2m_key}", res_del_undeclared["veto"])

        res_del_still_mod = pb2.evaluate_pr(
            _mk_pr(
                drop=[v2m_key],
                removed_modules=["Anneal.MirWp.V2Memory"],
                modules_after={"Anneal.MirWp.V2Memory": {"pub": 1 * MIB, "priv": 0}},
            ),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_drop_v2m,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_del_still_mod["verdict"], "veto", res_del_still_mod)
        self.assertIn(f"g:ratchet_dropped:{v2m_key}", res_del_still_mod["veto"])

        res_del_still_pub = pb2.evaluate_pr(
            _mk_pr(
                drop=[v2m_key],
                upd={"artifact_size.module.anneal_mirwp_v2memory.olean_bytes": 1 * MIB},
                removed_modules=["Anneal.MirWp.V2Memory"],
                modules_after={},
            ),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_drop_v2m,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_del_still_pub["verdict"], "veto", res_del_still_pub)
        self.assertIn(f"g:ratchet_dropped:{v2m_key}", res_del_still_pub["veto"])

        # Dropping the ratchet while leaving its `ratcheted_exemptions` entry
        # in `head_cfg` still vetoes `g:ratchet_dropped`.
        head_drop_keep_ex = copy.deepcopy(self.v2)
        head_drop_keep_ex["ratchets"] = [
            r for r in head_drop_keep_ex["ratchets"] if r["metric"] != v2m_key
        ]
        res_del_ex = pb2.evaluate_pr(
            pr_del_v2m,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_drop_keep_ex,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_del_ex["verdict"], "veto", res_del_ex)
        self.assertIn(f"g:ratchet_dropped:{v2m_key}", res_del_ex["veto"])

        # Dropping a `required_keys` ratchet (TrustedBoundary) always vetoes.
        tb_key = "artifact_size.module.trustedboundary.olean_bytes"
        head_drop_tb = copy.deepcopy(self.v2)
        head_drop_tb["ratchets"] = [
            r for r in head_drop_tb["ratchets"] if r["metric"] != tb_key
        ]
        res_drop_tb = pb2.evaluate_pr(
            _mk_pr(
                drop=[tb_key],
                removed_modules=["TrustedBoundary"],
                modules_after={},
            ),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_drop_tb,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_drop_tb["verdict"], "veto", res_drop_tb)
        self.assertIn(f"g:ratchet_dropped:{tb_key}", res_drop_tb["veto"])

        # 62. CLI `evaluate-pr --head-root` checks `--head-canaries`
        # `test_path` against the PR-head tree rather than `_REPO_ROOT`.
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            head_root = td / "pr_head"
            empty_root = td / "empty_head"
            (head_root / "tests" / "canaries").mkdir(parents=True)
            empty_root.mkdir()
            (head_root / "tests" / "canaries" / "new_repro.rs").write_text(
                "fn main() {}\n", encoding="utf-8"
            )
            head_can_new = copy.deepcopy(self.canaries)
            head_can_new["canaries"][0]["status"] = "active"
            head_can_new["canaries"][0]["base_ci_receipt"] = {
                "status": "verified_on_base",
                "verified_failing_on_base": True,
                "base_sha": "846601f485db3e8705a69af6ca3337184b2b1bf9",
                "ci_run_url": "https://github.com/google/anneal/actions/runs/100",
                "test_path": "tests/canaries/new_repro.rs",
            }
            (td / "base_can_active.json").write_text(
                json.dumps(head_can_new), encoding="utf-8"
            )
            (td / "head_can_new.json").write_text(
                json.dumps(head_can_new), encoding="utf-8"
            )
            (td / "pr_clean.json").write_text(json.dumps(_mk_pr()), encoding="utf-8")

            ok_buf = io.StringIO()
            with mock.patch("sys.stdout", ok_buf):
                rc_hr_ok = pb2.main(
                    [
                        "evaluate-pr",
                        str(td / "pr_clean.json"),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(td / "base_can_active.json"),
                        "--head-canaries",
                        str(td / "head_can_new.json"),
                        "--head-root",
                        str(head_root),
                        "--json",
                    ]
                )
            self.assertEqual(rc_hr_ok, 0, ok_buf.getvalue())
            self.assertEqual(json.loads(ok_buf.getvalue())["verdict"], "pass")

            err_buf = io.StringIO()
            with mock.patch("sys.stderr", err_buf):
                rc_hr_miss = pb2.main(
                    [
                        "evaluate-pr",
                        str(td / "pr_clean.json"),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(td / "base_can_active.json"),
                        "--head-canaries",
                        str(td / "head_can_new.json"),
                        "--head-root",
                        str(empty_root),
                        "--json",
                    ]
                )
            self.assertEqual(rc_hr_miss, 1, err_buf.getvalue())
            self.assertIn("canary_missing_test_file", err_buf.getvalue())

        # 63. `diff_budgets_v2` compares newly-added head fields against their
        # implicit defaults / parent bounds so widening `max_worsen_pct`,
        # `min_cold_cache_eviction_pct`, `deadband_pct`, or `generated_unit`
        # cannot masquerade as tightening.
        base_omitted = copy.deepcopy(self.v2)
        for br in base_omitted["budgets"]:
            br.pop("max_worsen_pct_when_above_cap", None)
            br.pop("min_cold_cache_eviction_pct", None)
            br.pop("deadband_pct", None)
            if br.get("pattern") == "zerocopy_proofs.*.tree_to_dag_ratio":
                br.pop("generated_obligation_max_value", None)

        for field, bad_val, good_val, target_sel in (
            (
                "max_worsen_pct_when_above_cap",
                90.0,
                5.0,
                "zerocopy_proofs.*.tree_to_dag_ratio",
            ),
            (
                "min_cold_cache_eviction_pct",
                0.0,
                98.0,
                "memory_rss.batch_4way_cgroup.maxrss_kib",
            ),
            (
                "deadband_pct",
                5.0,
                0.0,
                "artifact_size.bin.cargo_anneal_bytes",
            ),
            (
                "generated_obligation_max_value",
                60.0,
                25.0,
                "zerocopy_proofs.*.tree_to_dag_ratio",
            ),
        ):
            with self.subTest(implicit_default_field=field):
                h_bad = copy.deepcopy(base_omitted)
                h_good = copy.deepcopy(base_omitted)
                for cfg_mut, val in ((h_bad, bad_val), (h_good, good_val)):
                    for r in cfg_mut["budgets"]:
                        if (r.get("metric") or r.get("pattern")) == target_sel:
                            r[field] = val
                loosen_bad, _, _ = pb2.diff_budgets_v2(base_omitted, h_bad)
                self.assertIn(f"{target_sel}.{field}", loosen_bad, loosen_bad)
                loosen_good, _, _ = pb2.diff_budgets_v2(base_omitted, h_good)
                self.assertEqual(loosen_good, {}, loosen_good)

        # 64. CLI `evaluate-pr --cumulative-ledger` / `--write-ledger` persists
        # accumulated `<256 KiB` growth across merges without editing head JSON
        # and fails once exceeding `cumulative_unjustified_growth_cap_bytes`.
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            ledger_p = td / "cum_ledger.json"
            pb2.write_cumulative_ledger(ledger_p, 850 * KIB)
            pr_200k_p = td / "pr_200k.json"
            pr_200k_p.write_text(
                json.dumps(
                    _mk_pr(modules_after={"Anneal.Small": {"pub": 0, "priv": 100 * KIB}})
                ),
                encoding="utf-8",
            )
            buf1 = io.StringIO()
            with mock.patch("sys.stdout", buf1):
                rc1 = pb2.main(
                    [
                        "evaluate-pr",
                        str(pr_200k_p),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-root",
                        str(pb2._REPO_ROOT),
                        "--cumulative-ledger",
                        str(ledger_p),
                        "--write-ledger",
                        str(ledger_p),
                        "--json",
                    ]
                )
            self.assertEqual(rc1, 0, buf1.getvalue())
            self.assertEqual(pb2.load_cumulative_ledger(ledger_p), 950 * KIB)

            # Second 100 KiB PR crosses 1024 KiB cap (1050 KiB) -> fails & does
            # not overwrite the persisted ledger.
            buf2 = io.StringIO()
            with mock.patch("sys.stdout", buf2):
                rc2 = pb2.main(
                    [
                        "evaluate-pr",
                        str(pr_200k_p),
                        "--base-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--head-budgets",
                        str(pb2.DEFAULT_BUDGETS_V2_PATH),
                        "--base-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-canaries",
                        str(pb2.DEFAULT_FAILING_CANARIES_PATH),
                        "--head-root",
                        str(pb2._REPO_ROOT),
                        "--cumulative-ledger",
                        str(ledger_p),
                        "--write-ledger",
                        str(ledger_p),
                        "--json",
                    ]
                )
            self.assertEqual(rc2, 1, buf2.getvalue())
            out2 = json.loads(buf2.getvalue())
            self.assertEqual(out2["verdict"], "fail", out2)
            self.assertEqual(pb2.load_cumulative_ledger(ledger_p), 950 * KIB)

        # 65. Base->head canary diff & head cross-consistency veto unmigrated
        # cliff retirements/drops, flipped/new active canaries, and edited
        # receipts, while allowing clean pending->retired cleanup.
        head_ret_cliff10 = copy.deepcopy(self.canaries)
        for cl in head_ret_cliff10["recursion_cliffs"]:
            if cl["unit"] == "10":
                cl["status"] = "retired"
        res_unmig_ret = pb2.evaluate_pr(
            _mk_pr(),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            head_canaries_cfg=head_ret_cliff10,
        )
        self.assertEqual(res_unmig_ret["verdict"], "veto", res_unmig_ret)
        self.assertIn("h:cliff_retired_without_migration:10", res_unmig_ret["veto"])
        self.assertIn(
            "h:head_cross_consistency:unregistered_waived_cliff_unit:10",
            res_unmig_ret["veto"],
        )

        head_drop_cliff11 = copy.deepcopy(self.canaries)
        head_drop_cliff11["recursion_cliffs"] = [
            cl for cl in head_drop_cliff11["recursion_cliffs"] if cl["unit"] != "11"
        ]
        res_unmig_drop = pb2.evaluate_pr(
            _mk_pr(),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            head_canaries_cfg=head_drop_cliff11,
        )
        self.assertEqual(res_unmig_drop["verdict"], "veto", res_unmig_drop)
        self.assertIn("h:cliff_dropped_without_migration:11", res_unmig_drop["veto"])

        head_flip_active = copy.deepcopy(self.canaries)
        head_flip_active["canaries"][0]["status"] = "active"
        head_flip_active["canaries"][0]["base_ci_receipt"] = {
            "status": "verified_on_base",
            "verified_failing_on_base": True,
            "base_sha": "846601f485db3e8705a69af6ca3337184b2b1bf9",
            "ci_run_url": "https://github.com/google/anneal/actions/runs/999",
            "test_path": "tests/fabricated.rs",
        }
        res_flip_act = pb2.evaluate_pr(
            _mk_pr(),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            head_canaries_cfg=head_flip_active,
        )
        self.assertEqual(res_flip_act["verdict"], "veto", res_flip_act)
        self.assertIn(
            "h:canary_status_loosened:scale_140_locals:pending_reproducer_pr->active",
            res_flip_act["veto"],
        )
        self.assertIn(
            "h:canary_receipt_edited:scale_140_locals",
            res_flip_act["veto"],
        )

        head_new_active = copy.deepcopy(self.canaries)
        head_new_active["canaries"].append(
            {
                "id": "minted_canary",
                "status": "active",
                "base_ci_receipt": {
                    "status": "verified_on_base",
                    "verified_failing_on_base": True,
                    "base_sha": "846601f485db3e8705a69af6ca3337184b2b1bf9",
                    "ci_run_url": "https://github.com/google/anneal/actions/runs/999",
                    "test_path": "tests/fabricated.rs",
                },
            }
        )
        res_new_act = pb2.evaluate_pr(
            _mk_pr(),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            head_canaries_cfg=head_new_active,
        )
        self.assertEqual(res_new_act["verdict"], "veto", res_new_act)
        self.assertIn("h:canary_new_active:minted_canary", res_new_act["veto"])

        head_ret_pend = copy.deepcopy(self.canaries)
        head_ret_pend["canaries"][0]["status"] = "retired"
        res_ret_pend = pb2.evaluate_pr(
            _mk_pr(),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            head_canaries_cfg=head_ret_pend,
        )
        self.assertEqual(res_ret_pend["verdict"], "pass", res_ret_pend)

        # 66. `dT_prebuild_s` and `dT_repo_audit_s` fail closed when omitted
        # and are cross-checked against trusted timing telemetry when present.
        for req_dt in ("dT_prebuild_s", "dT_repo_audit_s"):
            pr_no_dt = _mk_pr()
            pr_no_dt.pop(req_dt)
            res_no_dt = self._eval(pr_no_dt)
            self.assertEqual(res_no_dt["verdict"], "veto", (req_dt, res_no_dt))
            self.assertIn(f"a:missing_{req_dt}", res_no_dt["veto"])

        b_tm = _base_metrics()
        b_tm["prebuild.wall_s"] = 20.0
        b_tm["repo_audit.wall_s"] = 10.0
        res_dt_under = self._eval(
            _mk_pr(
                base=b_tm,
                upd={"prebuild.wall_s": 35.0, "repo_audit.wall_s": 25.0},
                dT_prebuild_s=0.0,
                dT_repo_audit_s=0.0,
            )
        )
        self.assertEqual(res_dt_under["verdict"], "veto", res_dt_under)
        self.assertTrue(
            any("a:dt_telemetry_mismatch:dT_prebuild_s" in v for v in res_dt_under["veto"]),
            res_dt_under,
        )
        self.assertTrue(
            any("a:dt_telemetry_mismatch:dT_repo_audit_s" in v for v in res_dt_under["veto"]),
            res_dt_under,
        )

        res_dt_honest = self._eval(
            _mk_pr(
                base=b_tm,
                upd={"prebuild.wall_s": 35.0, "repo_audit.wall_s": 25.0},
                dT_prebuild_s=15.0,
                dT_repo_audit_s=15.0,
            )
        )
        self.assertEqual(res_dt_honest["verdict"], "pass", res_dt_honest)
        self.assertGreaterEqual(res_dt_honest["dC"], 4.5)

        # 67. Pure-shrink PRs (zero gross growth + verified aggregate raw
        # bundle reduction) credit `verified_net_shrink` back against
        # `cumulative_unjustified_growth_bytes` in both ledger and standalone
        # modes, while over-resetting beyond verified shrink still vetoes.
        raw_k = "artifact_size.bundled_toolchain_raw.total_bytes"
        b_shrink = _base_metrics()
        pr_shrink_400k = _mk_pr(
            base=b_shrink,
            upd={raw_k: int(b_shrink[raw_k]) - 400 * KIB},
        )
        base_900k_s = copy.deepcopy(self.v2)
        base_900k_s["economics"]["cumulative_unjustified_growth_bytes"] = 900 * KIB
        head_500k_s = copy.deepcopy(self.v2)
        head_500k_s["economics"]["cumulative_unjustified_growth_bytes"] = 500 * KIB
        head_400k_s = copy.deepcopy(self.v2)
        head_400k_s["economics"]["cumulative_unjustified_growth_bytes"] = 400 * KIB

        # Standalone mode: lowering 900 KiB -> 500 KiB matches 400 KiB shrink.
        res_sh_ok = pb2.evaluate_pr(
            pr_shrink_400k,
            base_900k_s,
            canaries_cfg=self.canaries,
            head_cfg=head_500k_s,
        )
        self.assertEqual(res_sh_ok["verdict"], "pass", res_sh_ok)
        self.assertEqual(
            res_sh_ok["next_cumulative_unjustified_growth_bytes"], 500 * KIB
        )

        # Standalone over-reset (900 KiB -> 400 KiB on 400 KiB shrink) vetoes.
        res_sh_over = pb2.evaluate_pr(
            pr_shrink_400k,
            base_900k_s,
            canaries_cfg=self.canaries,
            head_cfg=head_400k_s,
        )
        self.assertEqual(res_sh_over["verdict"], "veto", res_sh_over)
        self.assertTrue(
            any("g:cumulative_counter_reset" in v for v in res_sh_over["veto"]),
            res_sh_over,
        )

        # Ledger mode: 900 KiB ledger drops to 500 KiB without head JSON edit.
        res_sh_led = pb2.evaluate_pr(
            pr_shrink_400k,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            ledger_cumulative_bytes=900 * KIB,
        )
        self.assertEqual(res_sh_led["verdict"], "pass", res_sh_led)
        self.assertEqual(
            res_sh_led["next_cumulative_unjustified_growth_bytes"], 500 * KIB
        )

        # 68. Legitimate downward tightenings of `batch_4way_cgroup` (<= 4.69
        # GiB) and `TrustedBoundary.olean` (<= 25 MiB, e.g. back to v1 24 MiB)
        # pass `validate_budgets_v2`, `check_v1_preservation`, and
        # `evaluate_pr`, while loosening above ceilings still fails.
        tight_c4 = copy.deepcopy(self.v2)
        for r in tight_c4["budgets"]:
            if r.get("metric") == "memory_rss.batch_4way_cgroup.maxrss_kib":
                r["max_value"] = 4718592
        self.assertEqual(pb2.validate_budgets_v2(tight_c4), [])
        res_tight_c4 = pb2.evaluate_pr(
            _mk_pr(upd={"memory_rss.batch_4way_cgroup.maxrss_kib": 4000000}),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=tight_c4,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_tight_c4["verdict"], "pass", res_tight_c4)

        loose_c4 = copy.deepcopy(self.v2)
        for r in loose_c4["budgets"]:
            if r.get("metric") == "memory_rss.batch_4way_cgroup.maxrss_kib":
                r["max_value"] = 5000000
        self.assertIn("batch_4way_cgroup_ceiling_mismatch", pb2.validate_budgets_v2(loose_c4))

        tight_tb = copy.deepcopy(self.v2)
        for r in tight_tb["budgets"]:
            if r.get("metric") == "artifact_size.module.trustedboundary.olean_bytes":
                r["max_value"] = 25165824
        for r in tight_tb["ratchets"]:
            if r.get("metric") == "artifact_size.module.trustedboundary.olean_bytes":
                r["current_cap"] = 25165824
        self.assertEqual(pb2.validate_budgets_v2(tight_tb), [])
        self.assertEqual(pb2.check_v1_preservation(v1_cfg, tight_tb), [])

        loose_tb = copy.deepcopy(self.v2)
        for r in loose_tb["budgets"]:
            if r.get("metric") == "artifact_size.module.trustedboundary.olean_bytes":
                r["max_value"] = 27262976
        self.assertTrue(
            any(
                "trustedboundary_unexpected_cap" in iss
                for iss in pb2.check_v1_preservation(v1_cfg, loose_tb)
            )
        )

        # 69. `.olean.server` growth is priced directly into gross bytes, dC,
        # and cumulative unjustified growth (cannot pass unpriced or claim
        # pure-shrink credit), and dropping server_bytes from `after` vetoes.
        bm_srv = _base_metrics()
        pr_srv_grow = _mk_pr(
            upd={
                "artifact_size.bundled_olean.server_bytes": (
                    int(bm_srv["artifact_size.bundled_olean.server_bytes"])
                    + 2 * MIB
                ),
                "artifact_size.bundled_toolchain_raw.total_bytes": (
                    int(
                        bm_srv[
                            "artifact_size.bundled_toolchain_raw.total_bytes"
                        ]
                    )
                    + 2 * MIB
                ),
            }
        )
        res_srv_grow = pb2.evaluate_pr(
            pr_srv_grow, self.v2, canaries_cfg=self.canaries
        )
        self.assertEqual(res_srv_grow["verdict"], "fail", res_srv_grow)
        self.assertGreaterEqual(res_srv_grow["gross_bytes"], 2 * MIB)
        self.assertGreaterEqual(res_srv_grow["dC"], 2.0)
        self.assertTrue(
            any("step2:unqualified" in f for f in res_srv_grow["fail"]),
            res_srv_grow,
        )
        self.assertEqual(
            res_srv_grow["next_cumulative_unjustified_growth_bytes"], 2 * MIB
        )

        # Server growth paired with net raw drop cannot claim pure shrink.
        pr_srv_mask = _mk_pr(
            upd={
                "artifact_size.bundled_olean.server_bytes": (
                    int(bm_srv["artifact_size.bundled_olean.server_bytes"])
                    + 400 * KIB
                ),
                "artifact_size.bundled_toolchain_raw.total_bytes": (
                    int(
                        bm_srv[
                            "artifact_size.bundled_toolchain_raw.total_bytes"
                        ]
                    )
                    - 200 * KIB
                ),
            }
        )
        res_srv_mask = pb2.evaluate_pr(
            pr_srv_mask,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            ledger_cumulative_bytes=900 * KIB,
        )
        self.assertEqual(res_srv_mask["verdict"], "fail", res_srv_mask)
        self.assertGreaterEqual(res_srv_mask["gross_bytes"], 400 * KIB)
        self.assertEqual(
            res_srv_mask["next_cumulative_unjustified_growth_bytes"],
            1300 * KIB,
        )

        # Dropping `server_bytes` from `after` while present in `before` vetoes.
        pr_srv_drop = _mk_pr()
        pr_srv_drop["after"].pop("artifact_size.bundled_olean.server_bytes")
        res_srv_drop = pb2.evaluate_pr(
            pr_srv_drop, self.v2, canaries_cfg=self.canaries
        )
        self.assertEqual(res_srv_drop["verdict"], "veto", res_srv_drop)
        self.assertIn(
            "a:missing_after_aggregate:artifact_size.bundled_olean.server_bytes",
            res_srv_drop["veto"],
        )

        # 70. Per-module telemetry binding and telemetry-verified split lineage
        # prevent shrink-laundering bypass of Step 2 and cumulative caps.
        # (a) Self-attested split lineage without trusted overlap telemetry.
        pr_unver_lin = _mk_pr(
            base=base_split,
            upd={
                "artifact_size.module.anneal_foo.olean_bytes": 1 * MIB,
                "artifact_size.module.anneal_foo.olean_private_bytes": 2 * MIB,
                "artifact_size.module.anneal_foo_part.olean_bytes": 1 * MIB,
                "artifact_size.module.anneal_foo_part.olean_private_bytes": 2 * MIB,
            },
            modules_before={"Anneal.Foo": {"pub": 2 * MIB, "priv": 4 * MIB}},
            modules_after={
                "Anneal.Foo": {"pub": 1 * MIB, "priv": 2 * MIB},
                "Anneal.Foo.Part": {"pub": 1 * MIB, "priv": 2 * MIB},
            },
            module_split_lineage={
                "Anneal.Foo.Part": {"from": "Anneal.Foo", "overlap": 0.90}
            },
        )
        res_unver = self._eval(pr_unver_lin)
        self.assertEqual(res_unver["verdict"], "veto", res_unver)
        self.assertGreaterEqual(res_unver["gross_bytes"], 3 * MIB)
        self.assertTrue(
            any("a:unverified_lineage_overlap" in v for v in res_unver["veto"]),
            res_unver,
        )

        # (b) Existing non-new destination module cannot claim split credit.
        base_nonnew = copy.deepcopy(base_split)
        base_nonnew["artifact_size.module.anneal_bar.olean_bytes"] = 512 * KIB
        pr_nonnew_lin = _mk_pr(
            base=base_nonnew,
            upd={
                "artifact_size.module.anneal_foo.olean_bytes": 1 * MIB,
                "artifact_size.module.anneal_bar.olean_bytes": 1536 * KIB,
                "module_split_overlap.anneal_bar.from.anneal_foo": 0.95,
            },
            modules_before={
                "Anneal.Foo": {"pub": 2 * MIB, "priv": 0},
                "Anneal.Bar": {"pub": 512 * KIB, "priv": 0},
            },
            modules_after={
                "Anneal.Foo": {"pub": 1 * MIB, "priv": 0},
                "Anneal.Bar": {"pub": 1536 * KIB, "priv": 0},
            },
            module_split_lineage={
                "Anneal.Bar": {"from": "Anneal.Foo", "overlap": 0.95}
            },
        )
        res_nonnew = self._eval(pr_nonnew_lin)
        self.assertEqual(res_nonnew["verdict"], "veto", res_nonnew)
        self.assertTrue(
            any("a:unverified_lineage_nonnew" in v for v in res_nonnew["veto"]),
            res_nonnew,
        )

        # (c) Real growth on an unrelated module (`Anneal.Hidden`) cannot be
        # hidden behind an inflated legitimate split (`Anneal.Foo.Part`).
        base_hide = copy.deepcopy(base_split)
        base_hide["artifact_size.module.anneal_hidden.olean_private_bytes"] = 1 * MIB
        pr_hide_growth = _mk_pr(
            base=base_hide,
            upd={
                "artifact_size.module.anneal_foo.olean_private_bytes": 1 * MIB,
                "artifact_size.module.anneal_foo_part.olean_private_bytes": 1 * MIB,
                "artifact_size.module.anneal_hidden.olean_private_bytes": 3 * MIB,
                "module_split_overlap.anneal_foo_part.from.anneal_foo": 0.95,
            },
            modules_before={"Anneal.Foo": {"pub": 2 * MIB, "priv": 4 * MIB}},
            modules_after={
                "Anneal.Foo": {"pub": 2 * MIB, "priv": 1 * MIB},
                "Anneal.Foo.Part": {"pub": 0, "priv": 3 * MIB},
            },
            module_split_lineage={
                "Anneal.Foo.Part": {"from": "Anneal.Foo", "overlap": 0.95}
            },
        )
        res_hide = self._eval(pr_hide_growth)
        self.assertEqual(res_hide["verdict"], "veto", res_hide)
        self.assertGreaterEqual(res_hide["gross_bytes"], 2 * MIB)
        self.assertTrue(
            any(
                "a:gross_priv_underreported:anneal_hidden" in v
                for v in res_hide["veto"]
            ),
            res_hide,
        )

        # 71. `check_v1_preservation` enforces bounded Transition-2 limits on
        # `bundled_toolchain_raw` (<= 250 MiB, target <= 128 MiB), server
        # bytes (<= 6 MiB), and non-repinnability of `bundled_olean_public`.
        loose_raw = copy.deepcopy(self.v2)
        for r in loose_raw["budgets"]:
            if r.get("metric") == "artifact_size.bundled_toolchain_raw.total_bytes":
                r["max_value"] = 500 * MIB
        self.assertTrue(
            any(
                "v1_bundled_raw_unexpected_cap" in iss
                for iss in pb2.check_v1_preservation(v1_cfg, loose_raw)
            )
        )

        loose_raw_tgt = copy.deepcopy(self.v2)
        for r in loose_raw_tgt["ratchets"]:
            if r.get("metric") == "artifact_size.bundled_toolchain_raw.total_bytes":
                r["target_cap"] = 200 * MIB
        self.assertTrue(
            any(
                "v1_bundled_raw_target_above_128mib" in iss
                for iss in pb2.check_v1_preservation(v1_cfg, loose_raw_tgt)
            )
        )

        repin_pub = copy.deepcopy(self.v2)
        repin_pub["economics"]["justified_growth_repins_aggregate_ratchets"].append(
            "artifact_size.bundled_olean_public.total_bytes"
        )
        self.assertIn(
            "v1_bundled_public_repinnable",
            pb2.check_v1_preservation(v1_cfg, repin_pub),
        )

        loose_srv = copy.deepcopy(self.v2)
        for r in loose_srv["budgets"]:
            if r.get("metric") == "artifact_size.bundled_olean.server_bytes":
                r["max_value"] = 20 * MIB
        self.assertTrue(
            any(
                "v1_bundled_server_unexpected_cap" in iss
                for iss in pb2.check_v1_preservation(v1_cfg, loose_srv)
            )
        )

        # 72. Track-2b accepts registered full unit slugs, rejects mismatched
        # slugs sharing a numeric prefix, and deduplicates bare + slug aliases.
        pr_slug_cliff = _mk_pr(
            upd={
                "memory_rss.zerocopy_10_conron_jobs1.maxrss_kib": 166 * 1024,
                "zerocopy_proofs.10.ndjson_bytes": 20480000,
                "zerocopy_proofs.10.tree_to_dag_ratio": 12.0,
                "zerocopy_proofs.10.max_rec_depth_opt": 512,
                "zerocopy_proofs.10.compile_ms": 2330.0,
                "zerocopy_proofs.10.replay_ms": 850.0,
                "zerocopy_proofs.10.proof_olean_bytes": 1814192,
            },
            modules_after={"Anneal.MirWp.MarkerCrate": {"pub": 180 * KIB, "priv": 220 * KIB}},
            track2={
                "cliff": {
                    "unit": "10_byteorder_endian_wrappers",
                    "compile_drop_pct": 76.7,
                    "replay_drop_pct": 83.0,
                    "jobs1_rss_nonregress": True,
                    "noncomputable": True,
                    "proof_olean_bytes": 1814192,
                    "ndjson_ratio": 20.48 / 16.57,
                }
            },
        )
        res_sc = self._eval(pr_slug_cliff)
        self.assertEqual(res_sc["verdict"], "pass", res_sc)
        self.assertEqual(res_sc["track"], "2b", res_sc)

        pr_wrong_slug = copy.deepcopy(pr_slug_cliff)
        pr_wrong_slug["track2"]["cliff"]["unit"] = "10_unrelated_unit"
        res_ws = self._eval(pr_wrong_slug)
        self.assertEqual(res_ws["verdict"], "fail", res_ws)
        self.assertIsNone(res_ws["track"])

        # Duplicate bare + slug entries for unit 10 still count as 1 cliff.
        pr_dup_cliff = copy.deepcopy(pr_slug_cliff)
        pr_dup_cliff["modules_after"] = {
            "Anneal.MirWp.MarkerCrate": {"pub": 2 * MIB, "priv": 0}
        }
        pr_dup_cliff["track2"] = {
            "cliffs": [
                pr_slug_cliff["track2"]["cliff"],
                {**pr_slug_cliff["track2"]["cliff"], "unit": "10"},
            ]
        }
        res_dc = self._eval(pr_dup_cliff)
        self.assertEqual(res_dc["verdict"], "fail", res_dc)
        self.assertIsNone(res_dc["track"])

        # 73. Track-2c enforces paired non-regression across `ndjson_bytes` and
        # `tree_to_dag_ratio` (improving one while regressing the other fails).
        t2c_pair_base = _base_metrics()
        t2c_pair_base["suite.lincert_suite_a_b7.ndjson_bytes"] = 20 * MIB
        t2c_pair_base["suite.lincert_suite_a_b7.tree_to_dag_ratio"] = 10.0
        t2c_pair_base["suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib"] = 300 * 1024
        pr_t2c_tr_reg = _mk_pr(
            base=t2c_pair_base,
            upd={
                "suite.lincert_suite_a_b7.ndjson_bytes": 10 * MIB,
                "suite.lincert_suite_a_b7.tree_to_dag_ratio": 25.0,
                "suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib": 280 * 1024,
            },
            modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
            track2={
                "closure": {
                    "suite": "lincert_suite_a_b7",
                    "jobs1_rss_nonregress": True,
                    "axioms_nonregress": True,
                }
            },
        )
        res_tr_reg = self._eval(pr_t2c_tr_reg)
        self.assertEqual(res_tr_reg["verdict"], "fail", res_tr_reg)
        self.assertIsNone(res_tr_reg["track"])

        pr_t2c_nd_reg = _mk_pr(
            base=t2c_pair_base,
            upd={
                "suite.lincert_suite_a_b7.ndjson_bytes": 30 * MIB,
                "suite.lincert_suite_a_b7.tree_to_dag_ratio": 4.0,
                "suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib": 180 * 1024,
            },
            modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
            track2={
                "closure": {
                    "suite": "lincert_suite_a_b7",
                    "jobs1_rss_nonregress": True,
                    "axioms_nonregress": True,
                }
            },
        )
        res_nd_reg = self._eval(pr_t2c_nd_reg)
        self.assertEqual(res_nd_reg["verdict"], "fail", res_nd_reg)
        self.assertIsNone(res_nd_reg["track"])

        # 74. Head-tightening `optional_until_emitted: true -> false` on an
        # existing ratchet requires `after` to emit the metric within cap.
        head_mand_wlp = copy.deepcopy(self.v2)
        for r in head_mand_wlp["ratchets"]:
            if r.get("metric") == WLPINV:
                r["optional_until_emitted"] = False
        res_opt_miss = pb2.evaluate_pr(
            _mk_pr(base=unemitted_base),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_mand_wlp,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_opt_miss["verdict"], "veto", res_opt_miss)
        self.assertIn(
            f"g:head_tightening_violated_by_after:ratchet_missing:{WLPINV}",
            res_opt_miss["veto"],
        )

        # Passes when `WlpInvV2` is emitted within cap in `before`/`after`.
        res_opt_emit = pb2.evaluate_pr(
            _mk_pr(),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_mand_wlp,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_opt_emit["verdict"], "pass", res_opt_emit)

        # 75. Listing a tree_to_dag-regressed unit as `{}` in `pr['customer']`
        # applies the full negative log10 penalty in Track-1 benefit/ROI.
        pr_empty_tree_reg = _mk_pr(
            upd={
                "zerocopy_proofs.16.tree_to_dag_ratio": 49.0,
            },
            customer={"u16": {}},
        )
        ben_empty_reg, errs_empty_reg = pb2._compute_track1_benefit_checked(
            pr_empty_tree_reg, econ
        )
        self.assertEqual(errs_empty_reg, [])
        self.assertAlmostEqual(
            ben_empty_reg, 0.5 * math.log10(12.0 / 49.0), places=6
        )
        self.assertLess(ben_empty_reg, -0.3)

        # 76. `validate_failing_canaries` requires valid cliff `slug` and
        # `diff_failing_canaries` vetoes deleting/rewriting `slug` or baseline.
        bad_no_slug = copy.deepcopy(self.canaries)
        bad_no_slug["recursion_cliffs"][0].pop("slug")
        self.assertTrue(
            any(
                "recursion_cliff_invalid_slug:10" in e
                for e in pb2.validate_failing_canaries(bad_no_slug)
            )
        )

        bad_mismatch_slug = copy.deepcopy(self.canaries)
        bad_mismatch_slug["recursion_cliffs"][0]["slug"] = "11_wrong_prefix"
        self.assertTrue(
            any(
                "recursion_cliff_invalid_slug:10" in e
                for e in pb2.validate_failing_canaries(bad_mismatch_slug)
            )
        )

        head_rewrite_slug = copy.deepcopy(self.canaries)
        head_rewrite_slug["recursion_cliffs"][0]["slug"] = "10_unrelated_unit"
        res_rslug = pb2.evaluate_pr(
            _mk_pr(),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            head_canaries_cfg=head_rewrite_slug,
        )
        self.assertEqual(res_rslug["verdict"], "veto", res_rslug)
        self.assertTrue(
            any("h:cliff_slug_changed:10" in v for v in res_rslug["veto"]),
            res_rslug,
        )

        head_del_slug = copy.deepcopy(self.canaries)
        head_del_slug["recursion_cliffs"][0].pop("slug")
        self.assertTrue(
            any(
                "h:cliff_slug_changed:10" in v
                for v in pb2.diff_failing_canaries(self.canaries, head_del_slug)
            )
        )

        # 77. Bare-vs-slug collisions are symmetrically `_AMBIGUOUS`, and both
        # Track-1 anti-cherry-picking and Step-1(h) waiver retirement veto on
        # `_AMBIGUOUS` (never silently skipping).
        b_amb05 = _base_metrics()
        b_amb05["memory_rss.zerocopy_05_conron_jobs1.maxrss_kib"] = 100 * 1024
        b_amb05["memory_rss.zerocopy_05_layout_add_scaled_metadata_conron_jobs1.maxrss_kib"] = 100 * 1024
        self.assertIs(pb2._lookup_unit_jobs1_rss(b_amb05, "05"), pb2._AMBIGUOUS)
        self.assertIs(
            pb2._lookup_unit_jobs1_rss(b_amb05, "05_layout_add_scaled_metadata"),
            pb2._AMBIGUOUS,
        )
        for cust_dict in (
            {"u06": {"R_before_mib": 300.0, "dR_conron_mib": -120.0}},
            {
                "u06": {"R_before_mib": 300.0, "dR_conron_mib": -120.0},
                "u05": {},
            },
        ):
            pr_amb_t1 = _mk_pr(
                base=b_amb05,
                upd={
                    "memory_rss.zerocopy_06_conron_jobs1.maxrss_kib": 180 * 1024,
                    "memory_rss.zerocopy_05_layout_add_scaled_metadata_conron_jobs1.maxrss_kib": 400 * 1024,
                },
                modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
                customer=cust_dict,
            )
            res_amb_t1 = self._eval(pr_amb_t1)
            self.assertEqual(res_amb_t1["verdict"], "veto", (cust_dict, res_amb_t1))
            self.assertTrue(
                any("a:ambiguous_customer_telemetry" in v for v in res_amb_t1["veto"]),
                (cust_dict, res_amb_t1),
            )

        # Step-1(h): bare `10` + slug `10_byteorder_endian_wrappers` vetoes.
        pr_amb_h = _mk_pr(
            upd={"zerocopy_proofs.10_byteorder_endian_wrappers.max_rec_depth_opt": 512}
        )
        res_amb_h = pb2.evaluate_pr(
            pr_amb_h,
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=self.v2,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_amb_h["verdict"], "veto", res_amb_h)
        self.assertIn("h:ambiguous_waiver_metric:10", res_amb_h["veto"])

        # 78. Verified Track-2b cliff migration exempts ONLY the migrated unit,
        # never a sibling unit sharing the same numeric prefix (`10_zz`).
        b_slug10 = {
            k: v
            for k, v in _base_metrics().items()
            if not (
                k.startswith("zerocopy_proofs.10.")
                or k == "memory_rss.zerocopy_10_conron_jobs1.maxrss_kib"
            )
        }
        b_slug10.update(
            {
                "memory_rss.zerocopy_10_byteorder_endian_wrappers_conron_jobs1.maxrss_kib": 570 * 1024,
                "zerocopy_proofs.10_byteorder_endian_wrappers.ndjson_bytes": 16570000,
                "zerocopy_proofs.10_byteorder_endian_wrappers.tree_to_dag_ratio": 30.0,
                "zerocopy_proofs.10_byteorder_endian_wrappers.max_rec_depth_opt": 16384,
                "zerocopy_proofs.10_byteorder_endian_wrappers.health_errors": 0,
                "zerocopy_proofs.10_byteorder_endian_wrappers.compile_ms": 10000.0,
                "zerocopy_proofs.10_byteorder_endian_wrappers.replay_ms": 5000.0,
                "zerocopy_proofs.10_byteorder_endian_wrappers.proof_olean_bytes": 1814192,
            }
        )
        pr_sib_bloat = _mk_pr(
            base=b_slug10,
            upd={
                "memory_rss.zerocopy_10_byteorder_endian_wrappers_conron_jobs1.maxrss_kib": 166 * 1024,
                "zerocopy_proofs.10_byteorder_endian_wrappers.ndjson_bytes": 20480000,
                "zerocopy_proofs.10_byteorder_endian_wrappers.tree_to_dag_ratio": 12.0,
                "zerocopy_proofs.10_byteorder_endian_wrappers.max_rec_depth_opt": 512,
                "zerocopy_proofs.10_byteorder_endian_wrappers.compile_ms": 2330.0,
                "zerocopy_proofs.10_byteorder_endian_wrappers.replay_ms": 850.0,
                "zerocopy_proofs.10_byteorder_endian_wrappers.proof_olean_bytes": 1814192,
                "zerocopy_proofs.10_zz.ndjson_bytes": 500 * MIB,
            },
            modules_after={"Anneal.MirWp.MarkerCrate": {"pub": 180 * KIB, "priv": 220 * KIB}},
            track2={
                "cliff": {
                    "unit": "10_byteorder_endian_wrappers",
                    "compile_drop_pct": 76.7,
                    "replay_drop_pct": 83.0,
                    "jobs1_rss_nonregress": True,
                    "noncomputable": True,
                    "proof_olean_bytes": 1814192,
                    "ndjson_ratio": 20.48 / 16.57,
                }
            },
        )
        res_sib = self._eval(pr_sib_bloat)
        self.assertEqual(res_sib["verdict"], "veto", res_sib)
        self.assertIn("d:ndjson_cap:zerocopy_proofs.10_zz.ndjson_bytes", res_sib["veto"])

        # 79. Head-tightening self-check enforces newly added banned prefixes,
        # narrowed allowed_axioms, added regression_control_units, and raised
        # min_cold_cache_eviction_pct against this PR's own telemetry.
        head_ban_meta = copy.deepcopy(self.v2)
        head_ban_meta["economics"]["banned_proof_const_prefixes"].append("Lean.Meta")
        res_hban = pb2.evaluate_pr(
            _mk_pr(reached_proof_consts=["Lean.Meta.simp"]),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_ban_meta,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_hban["verdict"], "veto", res_hban)
        self.assertTrue(
            any("banned_proof_const:Lean.Meta.simp" in v for v in res_hban["veto"]),
            res_hban,
        )

        head_narrow_ax = copy.deepcopy(self.v2)
        head_narrow_ax["economics"]["allowed_axioms"] = ["propext"]
        res_hax = pb2.evaluate_pr(
            _mk_pr(used_axioms=["propext", "Quot.sound"]),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_narrow_ax,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_hax["verdict"], "veto", res_hax)
        self.assertTrue(
            any("allowed_axioms:Quot.sound" in v for v in res_hax["veto"]),
            res_hax,
        )

        head_add_ctrl = copy.deepcopy(self.v2)
        head_add_ctrl["regression_control_units"].append("10_byteorder_endian_wrappers")
        res_hctrl = pb2.evaluate_pr(
            _mk_pr(upd={"zerocopy_proofs.10.ndjson_bytes": int(16570000 * 1.15)}),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_add_ctrl,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_hctrl["verdict"], "veto", res_hctrl)
        self.assertTrue(
            any("control_growth:10_byteorder_endian_wrappers" in v for v in res_hctrl["veto"]),
            res_hctrl,
        )

        head_raise_ev = copy.deepcopy(self.v2)
        for r in head_raise_ev["budgets"]:
            if r.get("metric") == "memory_rss.batch_4way_cgroup.maxrss_kib":
                r["min_cold_cache_eviction_pct"] = 99.0
        res_hev = pb2.evaluate_pr(
            _mk_pr(cold_cache_eviction_pct=96.2),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_raise_ev,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_hev["verdict"], "veto", res_hev)
        self.assertTrue(
            any("cold_cache_eviction_pct" in v for v in res_hev["veto"]),
            res_hev,
        )

    def test_r4_hardening_regressions(self) -> None:
        # 1. Track-1 deduplicates on resolved telemetry unit key so invented
        # non-transitive slugs (`06_clone_1`..`06_clone_4`) cannot multiply
        # bare `06` telemetry or evade weights configured on `06` or `u06`.
        pr_clone_dup = _mk_pr(
            upd={"memory_rss.zerocopy_06_conron_jobs1.maxrss_kib": 200 * 1024},
            modules_after={"Anneal.Auto.LinCert": {"pub": 2 * MIB, "priv": 0}},
            customer={
                f"06_clone_{i}": {
                    "R_before_mib": 300.0,
                    "dR_conron_mib": -100.0,
                }
                for i in range(1, 5)
            },
        )
        res_dup = self._eval(pr_clone_dup)
        self.assertEqual(res_dup["verdict"], "veto", res_dup)
        self.assertTrue(
            any("a:duplicate_customer_unit:" in v for v in res_dup["veto"]),
            res_dup,
        )

        # Single invented slug resolving to bare `06` still inherits weights
        # configured under either `"06"` or `"u06"`.
        for wkey in ("06", "u06"):
            cfg_w = copy.deepcopy(self.v2)
            cfg_w["economics"]["customer_unit_weights"] = {wkey: 0.25}
            pr_w = _mk_pr(
                upd={"memory_rss.zerocopy_06_conron_jobs1.maxrss_kib": 200 * 1024},
                customer={
                    "06_clone_1": {
                        "R_before_mib": 300.0,
                        "dR_conron_mib": -100.0,
                    }
                },
            )
            ben_w, errs_w = pb2._compute_track1_benefit_checked(
                pr_w, cfg_w["economics"]
            )
            self.assertEqual(errs_w, [], wkey)
            self.assertAlmostEqual(
                ben_w, 0.25 * (2.0 * 100.0 / 256.0), places=6, msg=wkey
            )

        # 2. Track-2c fails closed when `before_used_axioms` is missing,
        # malformed, or smaller than `used_axioms`.
        t2c_base = _base_metrics()
        t2c_base["suite.lincert_suite_a_b7.ndjson_bytes"] = 20 * MIB
        t2c_base["suite.lincert_suite_a_b7.tree_to_dag_ratio"] = 10.0
        t2c_base["suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib"] = 300 * 1024
        pr_t2c_ok = _mk_pr(
            base=t2c_base,
            upd={
                "suite.lincert_suite_a_b7.ndjson_bytes": 10 * MIB,
                "suite.lincert_suite_a_b7.tree_to_dag_ratio": 8.0,
                "suite.lincert_suite_a_b7.conron_jobs1.maxrss_kib": 260 * 1024,
            },
            modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
            before_used_axioms=["propext"],
            used_axioms=["propext"],
            track2={
                "closure": {
                    "suite": "lincert_suite_a_b7",
                    "jobs1_rss_nonregress": True,
                    "axioms_nonregress": True,
                }
            },
        )
        self.assertEqual(self._eval(pr_t2c_ok)["track"], "2c")

        pr_t2c_missing_prev = copy.deepcopy(pr_t2c_ok)
        pr_t2c_missing_prev.pop("before_used_axioms")
        pr_t2c_missing_prev["used_axioms"] = ["propext", "Quot.sound"]
        res_t2c_mp = self._eval(pr_t2c_missing_prev)
        self.assertEqual(res_t2c_mp["verdict"], "fail", res_t2c_mp)
        self.assertIsNone(res_t2c_mp["track"])

        for bad_prev in ("propext", [123], None):
            pr_t2c_bad = copy.deepcopy(pr_t2c_ok)
            pr_t2c_bad["before_used_axioms"] = bad_prev
            res_t2c_bad = self._eval(pr_t2c_bad)
            self.assertEqual(res_t2c_bad["verdict"], "fail", (bad_prev, res_t2c_bad))
            self.assertIsNone(res_t2c_bad["track"])

        pr_t2c_exp = copy.deepcopy(pr_t2c_ok)
        pr_t2c_exp["used_axioms"] = ["propext", "Quot.sound"]
        res_t2c_exp = self._eval(pr_t2c_exp)
        self.assertEqual(res_t2c_exp["verdict"], "fail", res_t2c_exp)
        self.assertIsNone(res_t2c_exp["track"])

        # 3. `check_v1_preservation` flags adding legacy relaxation fields to
        # any v1-preserved hard ceiling (generic or bundled split).
        v1 = json.loads(pb2.DEFAULT_BUDGETS_V1_PATH.read_text(encoding="utf-8"))
        for relax_fields in (
            {"base_relative_when_legacy_debt": True},
            {"legacy_hard_max_value": 64 * MIB, "max_worsen_pct_when_above_cap": 10.0},
            {"max_worsen_pct_when_above_cap": 5.0},
            {"legacy_waived_units": ["10"]},
        ):
            v2_rel = copy.deepcopy(self.v2)
            for b in v2_rel["budgets"]:
                if (
                    b.get("metric") or b.get("pattern")
                ) == "artifact_size.bin.cargo_anneal_bytes":
                    b.update(relax_fields)
            issues = pb2.check_v1_preservation(v1, v2_rel)
            self.assertIn(
                "v1_budget_legacy_relaxed:artifact_size.bin.cargo_anneal_bytes",
                issues,
                relax_fields,
            )
        v2_pub_rel = copy.deepcopy(self.v2)
        for b in v2_pub_rel["budgets"]:
            if b.get("metric") == "artifact_size.bundled_olean_public.total_bytes":
                b["base_relative_when_legacy_debt"] = True
        self.assertIn(
            "v1_budget_legacy_relaxed:artifact_size.bundled_olean_public.total_bytes",
            pb2.check_v1_preservation(v1, v2_pub_rel),
        )

        # 4. Head-tightening self-checks enforce tightened ratchet trigger/
        # headroom percentages and tightened replay ratio/run bounds.
        head_tight_ratchet = copy.deepcopy(self.v2)
        head_tight_ratchet["economics"]["auto_ratchet_tighten_trigger_pct"] = 0.5
        head_tight_ratchet["economics"]["auto_ratchet_headroom_pct"] = 0.2
        res_htr = pb2.evaluate_pr(
            _mk_pr(),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_tight_ratchet,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_htr["verdict"], "veto", res_htr)
        self.assertTrue(
            any(
                v.startswith("g:head_tightening_violated_by_after:ratchet_untightened:")
                for v in res_htr["veto"]
            ),
            res_htr,
        )

        head_tight_ratio = copy.deepcopy(self.v2)
        head_tight_ratio["economics"]["replay_fail_ratio_isolated"] = 0.90
        res_hrat = pb2.evaluate_pr(
            _mk_pr(replay_ratio=1.0, replay_runs=9),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_tight_ratio,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_hrat["verdict"], "veto", res_hrat)
        self.assertTrue(
            any("replay_ratio:" in v for v in res_hrat["veto"]), res_hrat
        )

        head_tight_runs = copy.deepcopy(self.v2)
        head_tight_runs["economics"]["replay_min_interleaved_runs"] = 20
        res_hrun = pb2.evaluate_pr(
            _mk_pr(replay_ratio=1.0, replay_runs=9),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_tight_runs,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_hrun["verdict"], "veto", res_hrun)
        self.assertTrue(
            any("replay_runs:" in v for v in res_hrun["veto"]), res_hrun
        )

        # 5. `write_cumulative_ledger` translates `OSError` to
        # `ValidationError`.
        with tempfile.TemporaryDirectory() as tmp:
            bad_dir = Path(tmp) / "is_a_dir"
            bad_dir.mkdir()
            with self.assertRaises(pb2.ValidationError):
                pb2.write_cumulative_ledger(bad_dir, 1024)

    def test_step1_hard_vetoes_violating_inputs(self) -> None:
        # Each Step-1 hard veto must fire its specific veto code on a
        # violating input so removing any guard fails this test.
        cases: list[tuple[str, dict[str, object], str]] = [
            ("inspect_errors", _mk_pr(inspect_errors=1), "a:inspectSource"),
            (
                "health_increase",
                _mk_pr(health_before=0, health_after=1),
                "a:ProofHealth",
            ),
            (
                "health_flat_modified",
                _mk_pr(
                    health_before=2,
                    health_after=2,
                    health_files_modified=True,
                ),
                "a:ProofHealth",
            ),
            (
                "max_rec_depth_increase",
                _mk_pr(max_rec_depth_increase=True),
                "b:maxRecDepth",
            ),
            ("safety_doc_loss", _mk_pr(safety_doc_loss=True), "d:safety_doc"),
            ("negctl_false_pass", _mk_pr(negctl_false_pass=True), "f:negctl"),
            (
                "verified_units_below_floor",
                _mk_pr(upd={"zerocopy_proofs.suite.verified_units_count": 4}),
                "f:verified_units<5",
            ),
            (
                "ndjson_per_fn_exceeded",
                _mk_pr(upd={"zerocopy_proofs.20.ndjson_bytes_per_fn": 2 * MIB}),
                "d:per_fn:zerocopy_proofs.20.ndjson_bytes_per_fn",
            ),
            (
                "tree_worsen_above_hard",
                _mk_pr(upd={"zerocopy_proofs.08.tree_to_dag_ratio": 7600.0}),
                "c:tree_worsen_above_100:zerocopy_proofs.08.tree_to_dag_ratio",
            ),
            (
                "tree_worsen_legacy",
                _mk_pr(
                    base={
                        **_base_metrics(),
                        "zerocopy_proofs.10.tree_to_dag_ratio": 60.0,
                    },
                    upd={"zerocopy_proofs.10.tree_to_dag_ratio": 70.0},
                ),
                "c:tree_worsen:zerocopy_proofs.10.tree_to_dag_ratio",
            ),
            (
                "tree_new_above_cap",
                _mk_pr(upd={"zerocopy_proofs.10.tree_to_dag_ratio": 60.0}),
                "c:tree_new>50:zerocopy_proofs.10.tree_to_dag_ratio",
            ),
            (
                "tree_generated_above_cap",
                _mk_pr(upd={"zerocopy_proofs.22.tree_to_dag_ratio": 60.0}),
                "c:generated_tree:zerocopy_proofs.22.tree_to_dag_ratio=60.0",
            ),
            (
                "replay_ratio_exceeded",
                _mk_pr(replay_ratio=1.5, replay_runs=9),
                "e:replay",
            ),
            (
                "replay_runs_insufficient",
                _mk_pr(replay_ratio=1.0, replay_runs=3),
                "e:replay_insufficient_runs:3<9",
            ),
            (
                "missing_required_key",
                _mk_pr(drop=[self.v2["required_keys"][0]]),
                f"a:missing_required:{self.v2['required_keys'][0]}",
            ),
        ]
        for label, payload, expected_veto in cases:
            res = self._eval(payload)
            self.assertEqual(res["verdict"], "veto", (label, res))
            self.assertIn(expected_veto, res["veto"], (label, res))

        # Flat non-zero health with `health_files_modified=False` passes.
        res_flat_unmod = self._eval(
            _mk_pr(
                health_before=2,
                health_after=2,
                health_files_modified=False,
            )
        )
        self.assertEqual(res_flat_unmod["verdict"], "pass", res_flat_unmod)

    def test_policy_preservation_guards_comprehensive(self) -> None:
        # A. `diff_budgets_v2` policy-preservation guards.
        def _mut_cfg(fn: Any) -> dict[str, Any]:
            c = copy.deepcopy(self.v2)
            fn(c)
            return c

        # Top-level mutation, dropped required key, dropped control unit.
        _, _, v_top = pb2.diff_budgets_v2(
            self.v2, _mut_cfg(lambda c: c["rolling"].__setitem__("window", 50))
        )
        self.assertIn("g:head_top_level_changed:rolling", v_top)

        req_k = self.v2["required_keys"][0]
        _, _, v_req = pb2.diff_budgets_v2(
            self.v2, _mut_cfg(lambda c: c["required_keys"].remove(req_k))
        )
        self.assertIn(f"g:head_dropped_required_key:{req_k}", v_req)

        ctrl_u = self.v2["regression_control_units"][0]
        _, _, v_ctrl = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(lambda c: c["regression_control_units"].remove(ctrl_u)),
        )
        self.assertTrue(
            any(x.startswith("g:head_dropped_control_unit:") for x in v_ctrl),
            v_ctrl,
        )

        # Loosened economics upper thresholds.
        for ek, new_v in (
            ("gross_justification_threshold_bytes", 512 * KIB),
            ("cumulative_unjustified_growth_cap_bytes", 2 * MIB),
            ("replay_fail_ratio_isolated", 1.50),
            ("track2_cliff_max_ndjson_growth_ratio", 2.0),
            ("auto_ratchet_headroom_pct", 2.5),
            ("auto_ratchet_tighten_trigger_pct", 5.0),
            ("track2b_max_gross_cost_per_cliff", 6.0),
            ("track2c_max_gross_cost", 6.0),
        ):
            _, _, v_eu = pb2.diff_budgets_v2(
                self.v2, _mut_cfg(lambda c, k=ek, v=new_v: c["economics"].__setitem__(k, v))
            )
            self.assertTrue(
                any(x.startswith(f"g:head_econ_loosened:{ek}:") for x in v_eu),
                (ek, v_eu),
            )

        # Loosened economics lower thresholds.
        for ek, new_v in (
            ("track1_min_roi_compress", 0.25),
            ("replay_min_interleaved_runs", 5),
            ("track2_min_cliff_latency_drop_pct", 25.0),
            ("track2_min_closure_drop_pct", 10.0),
            ("track2_min_conron_drop_pct", 5.0),
            ("track2_min_conron_drop_mib", 32.0),
        ):
            _, _, v_el = pb2.diff_budgets_v2(
                self.v2, _mut_cfg(lambda c, k=ek, v=new_v: c["economics"].__setitem__(k, v))
            )
            self.assertTrue(
                any(x.startswith(f"g:head_econ_loosened:{ek}:") for x in v_el),
                (ek, v_el),
            )

        # Banned prefix dropped, suite/repin/canonical/waiver sets expanded.
        _, _, v_ban = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(lambda c: c["economics"]["banned_proof_const_prefixes"].clear()),
        )
        self.assertIn("g:head_banned_prefix_dropped:banned_proof_const_prefixes", v_ban)

        for set_k, extra in (
            ("track2c_registered_suites", "unregistered_suite"),
            ("justified_growth_repins_aggregate_ratchets", "artifact_size.extra"),
        ):
            _, _, v_set = pb2.diff_budgets_v2(
                self.v2,
                _mut_cfg(lambda c, k=set_k, e=extra: c["economics"][k].append(e)),
            )
            self.assertIn(f"g:head_econ_set_expanded:{set_k}", v_set)

        _, _, v_can = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(lambda c: c["economics"]["track2c_canonical_units"].append("99_new")),
        )
        self.assertTrue(
            any(x.startswith("g:head_canonical_units_expanded:") for x in v_can),
            v_can,
        )

        _, _, v_waiv = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(
                lambda c: c["economics"]["pending_adoption_waivers"].append(
                    {"id": "W99", "reason": "test"}
                )
            ),
        )
        self.assertTrue(
            any(x.startswith("g:head_waivers_added:") for x in v_waiv), v_waiv
        )

        # Budget rule dropped, loosened bounds, expanded waivers/exemptions/
        # grandfathered caps, widened enum, disabled waiver auto-retire.
        def _sel(rule: dict[str, Any]) -> str | None:
            return rule.get("metric") or rule.get("pattern")

        b_drop, _, _ = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(
                lambda c: c.__setitem__(
                    "budgets",
                    [
                        b
                        for b in c["budgets"]
                        if _sel(b) != "artifact_size.bin.cargo_anneal_bytes"
                    ],
                )
            ),
        )
        self.assertEqual(b_drop.get("artifact_size.bin.cargo_anneal_bytes"), "dropped")

        b_max, _, _ = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(
                lambda c: next(
                    b
                    for b in c["budgets"]
                    if _sel(b) == "artifact_size.bin.cargo_anneal_bytes"
                ).__setitem__("max_value", 64 * MIB)
            ),
        )
        self.assertIn("artifact_size.bin.cargo_anneal_bytes.max_value", b_max)

        b_min, _, _ = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(
                lambda c: next(
                    b
                    for b in c["budgets"]
                    if b.get("metric") == "zerocopy_proofs.suite.verified_units_count"
                ).__setitem__("min_value", 3)
            ),
        )
        self.assertIn("zerocopy_proofs.suite.verified_units_count.min_value", b_min)

        b_waiv, _, _ = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(
                lambda c: next(
                    b
                    for b in c["budgets"]
                    if b.get("pattern") == "zerocopy_proofs.*.max_rec_depth_opt"
                )["legacy_waived_units"].append("99_fake")
            ),
        )
        self.assertIn(
            "zerocopy_proofs.*.max_rec_depth_opt.legacy_waived_units", b_waiv
        )

        b_ex, _, _ = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(
                lambda c: next(
                    b
                    for b in c["budgets"]
                    if b.get("pattern") == "artifact_size.module.*.olean_private_bytes"
                )["ratcheted_exemptions"].append("artifact_size.module.new.olean_private_bytes")
            ),
        )
        self.assertIn(
            "artifact_size.module.*.olean_private_bytes.ratcheted_exemptions", b_ex
        )

        b_gf, _, _ = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(
                lambda c: next(
                    b
                    for b in c["budgets"]
                    if b.get("pattern") == "artifact_size.module.anneal_*.olean_bytes"
                )["grandfathered_public_evaluators"].__setitem__(
                    "artifact_size.module.anneal_extra.olean_bytes", 2 * MIB
                )
            ),
        )
        self.assertTrue(
            any(".grandfathered." in k for k in b_gf), b_gf
        )

        b_enum, _, _ = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(
                lambda c: next(
                    b
                    for b in c["budgets"]
                    if b.get("metric") == "memory_rss.batch_4way_cgroup.cache_state"
                )["allowed_values"].append("warm")
            ),
        )
        self.assertIn("memory_rss.batch_4way_cgroup.cache_state.allowed_values", b_enum)

        # Ratchet dropped, target/baseline/tolerance loosened, repin enabled,
        # auto_tighten disabled, made optional, head-only ratchet loosened.
        r0_m = self.v2["ratchets"][0]["metric"]
        _, _, v_rdrop = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(
                lambda c: c.__setitem__(
                    "ratchets", [r for r in c["ratchets"] if r["metric"] != r0_m]
                )
            ),
        )
        self.assertIn(f"g:ratchet_dropped:{r0_m}", v_rdrop)

        for rfield, rval in (
            ("target_cap", self.v2["ratchets"][0]["target_cap"] + 1024),
            (
                "legacy_baseline_bytes",
                self.v2["ratchets"][0]["legacy_baseline_bytes"] + 1024,
            ),
            ("tolerance_pct", 1.0),
        ):
            _, _, v_rf = pb2.diff_budgets_v2(
                self.v2,
                _mut_cfg(
                    lambda c, f=rfield, v=rval: c["ratchets"][0].__setitem__(f, v)
                ),
            )
            self.assertTrue(
                any(x.startswith(f"g:ratchet_field_loosened:{r0_m}:{rfield}:") for x in v_rf),
                (rfield, v_rf),
            )

        _, _, v_repin = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(lambda c: c["ratchets"][0].__setitem__("allow_justified_repin", True)),
        )
        self.assertIn(f"g:ratchet_repin_enabled:{r0_m}", v_repin)

        _, _, v_auto = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(lambda c: c["ratchets"][0].__setitem__("auto_tighten", False)),
        )
        self.assertIn(f"g:ratchet_auto_tighten_disabled:{r0_m}", v_auto)

        _, _, v_opt = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(lambda c: c["ratchets"][0].__setitem__("optional_until_emitted", True)),
        )
        self.assertIn(f"g:ratchet_made_optional:{r0_m}", v_opt)

        _, _, v_hnew = pb2.diff_budgets_v2(
            self.v2,
            _mut_cfg(
                lambda c: c["ratchets"].append(
                    {
                        "metric": "artifact_size.module.new_mod.olean_bytes",
                        "current_cap": 1024,
                        "target_cap": 512,
                        "tolerance_pct": 0.0,
                        "allow_justified_repin": True,
                        "auto_tighten": True,
                    }
                )
            ),
        )
        self.assertIn(
            "g:head_ratchet_loosened:artifact_size.module.new_mod.olean_bytes", v_hnew
        )

        # B. `diff_failing_canaries` guards.
        c_no_co = copy.deepcopy(self.canaries)
        c_no_co["requires_codeowners_and_base_ci_proof"] = False
        self.assertIn(
            "h:head_canaries_codeowners_disabled",
            pb2.diff_failing_canaries(self.canaries, c_no_co),
        )

        c_base_ret = copy.deepcopy(self.canaries)
        c_base_ret["canaries"][0]["status"] = "retired"
        c_head_act = copy.deepcopy(c_base_ret)
        c_head_act["canaries"][0]["status"] = "active"
        self.assertTrue(
            any(
                x.startswith("h:canary_status_loosened:")
                for x in pb2.diff_failing_canaries(c_base_ret, c_head_act)
            )
        )

        c_rcpt = copy.deepcopy(self.canaries)
        c_rcpt["canaries"][0]["base_ci_receipt"] = {"tampered": True}
        self.assertTrue(
            any(
                x.startswith("h:canary_receipt_edited:")
                for x in pb2.diff_failing_canaries(self.canaries, c_rcpt)
            )
        )

        c_new_act = copy.deepcopy(self.canaries)
        c_new_act["canaries"].append({"id": "c_new", "status": "active"})
        self.assertIn(
            "h:canary_new_active:c_new",
            pb2.diff_failing_canaries(self.canaries, c_new_act),
        )

        c_cl_drop = copy.deepcopy(self.canaries)
        c_cl_drop["recursion_cliffs"] = c_cl_drop["recursion_cliffs"][1:]
        self.assertIn(
            "h:cliff_dropped_without_migration:10",
            pb2.diff_failing_canaries(self.canaries, c_cl_drop),
        )

        c_cl_base_ret = copy.deepcopy(self.canaries)
        c_cl_base_ret["recursion_cliffs"][0]["status"] = "retired"
        self.assertIn(
            "h:cliff_reactivated:10",
            pb2.diff_failing_canaries(c_cl_base_ret, self.canaries),
        )

        c_cl_ret = copy.deepcopy(self.canaries)
        c_cl_ret["recursion_cliffs"][0]["status"] = "retired"
        self.assertIn(
            "h:cliff_retired_without_migration:10",
            pb2.diff_failing_canaries(self.canaries, c_cl_ret),
        )

        c_cl_tgt = copy.deepcopy(self.canaries)
        c_cl_tgt["recursion_cliffs"][0]["target_max_rec_depth"] = 2048
        self.assertIn(
            "h:cliff_target_loosened:10:512->2048",
            pb2.diff_failing_canaries(self.canaries, c_cl_tgt),
        )

        c_cl_base = copy.deepcopy(self.canaries)
        c_cl_base["recursion_cliffs"][0]["baseline_max_rec_depth"] = 1024
        self.assertTrue(
            any(
                x.startswith("h:cliff_baseline_changed:10:")
                for x in pb2.diff_failing_canaries(self.canaries, c_cl_base)
            )
        )

        c_cl_add = copy.deepcopy(self.canaries)
        c_cl_add["recursion_cliffs"].append(
            {
                "unit": "99",
                "slug": "99_added_cliff",
                "status": "active",
                "baseline_max_rec_depth": 4096,
                "target_max_rec_depth": 512,
            }
        )
        self.assertIn(
            "h:cliff_added:99",
            pb2.diff_failing_canaries(self.canaries, c_cl_add),
        )

        # C. `check_v1_preservation` guards.
        v1 = json.loads(pb2.DEFAULT_BUDGETS_V1_PATH.read_text(encoding="utf-8"))

        v2_drop = _mut_cfg(
            lambda c: c.__setitem__(
                "budgets",
                [
                    b
                    for b in c["budgets"]
                    if _sel(b) != "artifact_size.bin.cargo_anneal_bytes"
                ],
            )
        )
        self.assertIn(
            "v1_budget_dropped:artifact_size.bin.cargo_anneal_bytes",
            pb2.check_v1_preservation(v1, v2_drop),
        )

        v2_sev = _mut_cfg(
            lambda c: next(
                b
                for b in c["budgets"]
                if _sel(b) == "artifact_size.bin.cargo_anneal_bytes"
            ).__setitem__("severity", "warn")
        )
        self.assertIn(
            "v1_budget_severity_downgraded:artifact_size.bin.cargo_anneal_bytes",
            pb2.check_v1_preservation(v1, v2_sev),
        )

        v2_max = _mut_cfg(
            lambda c: next(
                b
                for b in c["budgets"]
                if _sel(b) == "artifact_size.bin.cargo_anneal_bytes"
            ).__setitem__("max_value", 64 * MIB)
        )
        self.assertTrue(
            any(
                x.startswith("v1_budget_loosened:artifact_size.bin.cargo_anneal_bytes:")
                for x in pb2.check_v1_preservation(v1, v2_max)
            )
        )

        v2_min = _mut_cfg(
            lambda c: next(
                b
                for b in c["budgets"]
                if b.get("metric") == "zerocopy_proofs.suite.verified_units_count"
            ).__setitem__("min_value", 3)
        )
        self.assertTrue(
            any(
                x.startswith("v1_floor_loosened:zerocopy_proofs.suite.verified_units_count:")
                for x in pb2.check_v1_preservation(v1, v2_min)
            )
        )

        v2_reg = _mut_cfg(
            lambda c: next(
                b
                for b in c["budgets"]
                if b.get("metric") == "zerocopy_proofs.suite.t_proof_ms_per_fn"
            ).__setitem__("max_regression_vs_trailing_median", 0.30)
        )
        self.assertIn(
            "v1_regression_rule_loosened:zerocopy_proofs.suite.t_proof_ms_per_fn",
            pb2.check_v1_preservation(v1, v2_reg),
        )

        v2_tb = _mut_cfg(
            lambda c: next(
                r
                for r in c["ratchets"]
                if r["metric"] == "artifact_size.module.trustedboundary.olean_bytes"
            ).__setitem__("allow_justified_repin", True)
        )
        self.assertIn(
            "trustedboundary_ratchet_repinnable",
            pb2.check_v1_preservation(v1, v2_tb),
        )

    def test_r5_hardening_regressions(self) -> None:
        # 1. Track-1 anti-cherry-picking catches `lean_tokens` shuffling onto
        # an unlisted unit (even on a large baseline where a 1% threshold
        # would miss a +5000-token shift) and vetoes ambiguous token keys.
        base_tok = _base_metrics()
        base_tok["zerocopy_proofs.06.lean_tokens"] = 10000
        base_tok["zerocopy_proofs.06.ndjson_sha256"] = "aaa"
        base_tok["zerocopy_proofs.08.lean_tokens"] = 500000
        pr_tok_shuffle = _mk_pr(
            base=base_tok,
            upd={
                "zerocopy_proofs.06.lean_tokens": 5000,
                "zerocopy_proofs.06.ndjson_sha256": "bbb",
                "zerocopy_proofs.08.lean_tokens": 505000,
            },
            modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
            customer={
                "06": {
                    "dTok": -5000,
                    "ndjson_sha_changed": True,
                }
            },
        )
        res_ts = self._eval(pr_tok_shuffle)
        self.assertEqual(res_ts["verdict"], "veto", res_ts)
        self.assertIn("a:omitted_regressed_customer_unit:08", res_ts["veto"])

        # Without the unlisted regression, the same token drop passes Track 1.
        pr_tok_ok = copy.deepcopy(pr_tok_shuffle)
        pr_tok_ok["after"]["zerocopy_proofs.08.lean_tokens"] = 500000
        res_tok_ok = self._eval(pr_tok_ok)
        self.assertEqual(res_tok_ok["verdict"], "pass", res_tok_ok)
        self.assertEqual(res_tok_ok["track"], "1", res_tok_ok)

        # Ambiguous unlisted `lean_tokens` (bare + slug) vetoes fail-closed.
        base_amb_tok = copy.deepcopy(base_tok)
        base_amb_tok["zerocopy_proofs.05.lean_tokens"] = 1000
        base_amb_tok["zerocopy_proofs.05_layout.lean_tokens"] = 1000
        pr_amb_tok = _mk_pr(
            base=base_amb_tok,
            upd={
                "zerocopy_proofs.06.lean_tokens": 5000,
                "zerocopy_proofs.06.ndjson_sha256": "bbb",
            },
            modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
            customer={"06": {"dTok": -5000, "ndjson_sha_changed": True}},
        )
        res_at = self._eval(pr_amb_tok)
        self.assertEqual(res_at["verdict"], "veto", res_at)
        self.assertTrue(
            any("a:ambiguous_customer_telemetry:05:lean_tokens" in v for v in res_at["veto"]),
            res_at,
        )

        # 2. `check_v1_preservation` requires `auto_tighten=True` on
        # `TrustedBoundary` and `ratcheted_exemptions` ratchets.
        v1 = json.loads(pb2.DEFAULT_BUDGETS_V1_PATH.read_text(encoding="utf-8"))
        v2_tb_no_at = copy.deepcopy(self.v2)
        for r in v2_tb_no_at["ratchets"]:
            if r["metric"] == "artifact_size.module.trustedboundary.olean_bytes":
                r["auto_tighten"] = False
        self.assertIn(
            "trustedboundary_ratchet_not_auto_tighten",
            pb2.check_v1_preservation(v1, v2_tb_no_at),
        )
        v2_ex_no_at = copy.deepcopy(self.v2)
        ex_m = self.v2["ratchets"][0]["metric"]
        v2_ex_no_at["ratchets"][0]["auto_tighten"] = False
        self.assertIn(
            f"v1_exemption_ratchet_not_auto_tighten:{ex_m}",
            pb2.check_v1_preservation(v1, v2_ex_no_at),
        )

    def test_r6_hardening_regressions(self) -> None:
        # 1. Dropping or nulling `elab_maxrss_kib` or `lean_tokens` in `after`
        # fails closed in `evaluate_pr` (`a:metric_dropped`) and
        # `_compute_track1_benefit_checked`
        # (`a:missing_after_customer_telemetry`) for listed & unlisted units.
        base_drop = _base_metrics()
        base_drop["memory_rss.zerocopy_08_conron_jobs1.maxrss_kib"] = 320 * 1024
        base_drop["zerocopy_proofs.06.elab_maxrss_kib"] = 100 * 1024
        base_drop["zerocopy_proofs.06.lean_tokens"] = 5000
        base_drop["zerocopy_proofs.08.elab_maxrss_kib"] = 120 * 1024
        base_drop["zerocopy_proofs.08.lean_tokens"] = 8000

        # Listed unit `u08` claims Track-1 RSS drop while dropping/nulling its
        # own `elab_maxrss_kib` or `lean_tokens`.
        for suffix in ("elab_maxrss_kib", "lean_tokens"):
            key_08 = f"zerocopy_proofs.08.{suffix}"
            pr_drop_listed = _mk_pr(
                base=base_drop,
                upd={
                    "memory_rss.zerocopy_08_conron_jobs1.maxrss_kib": 200 * 1024,
                },
                drop=[key_08],
                modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
                customer={
                    "u08": {
                        "R_before_mib": 320.0,
                        "dR_conron_mib": -120.0,
                    }
                },
            )
            res_dl = self._eval(pr_drop_listed)
            self.assertEqual(res_dl["verdict"], "veto", (suffix, res_dl))
            self.assertIn(f"a:metric_dropped:{key_08}", res_dl["veto"])
            self.assertIn(
                f"a:missing_after_customer_telemetry:u08:{suffix}",
                res_dl["veto"],
            )

            # Corrupting to `None` instead of omitting also fails closed.
            pr_null_listed = _mk_pr(
                base=base_drop,
                upd={
                    "memory_rss.zerocopy_08_conron_jobs1.maxrss_kib": 200 * 1024,
                    key_08: None,
                },
                modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
                customer={
                    "u08": {
                        "R_before_mib": 320.0,
                        "dR_conron_mib": -120.0,
                    }
                },
            )
            res_nl = self._eval(pr_null_listed)
            self.assertEqual(res_nl["verdict"], "veto", (suffix, res_nl))
            self.assertIn(
                f"a:missing_after_customer_telemetry:u08:{suffix}",
                res_nl["veto"],
            )

            # Unlisted unit `06` drops `elab_maxrss_kib` or `lean_tokens`.
            key_06 = f"zerocopy_proofs.06.{suffix}"
            pr_drop_unlisted = _mk_pr(
                base=base_drop,
                upd={
                    "memory_rss.zerocopy_08_conron_jobs1.maxrss_kib": 200 * 1024,
                },
                drop=[key_06],
                modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
                customer={
                    "u08": {
                        "R_before_mib": 320.0,
                        "dR_conron_mib": -120.0,
                    }
                },
            )
            res_du = self._eval(pr_drop_unlisted)
            self.assertEqual(res_du["verdict"], "veto", (suffix, res_du))
            self.assertIn(f"a:metric_dropped:{key_06}", res_du["veto"])
            self.assertIn(
                f"a:missing_after_customer_telemetry:06:{suffix}",
                res_du["veto"],
            )

        # Positive control: intact `after` telemetry passes Track 1.
        pr_intact = _mk_pr(
            base=base_drop,
            upd={"memory_rss.zerocopy_08_conron_jobs1.maxrss_kib": 200 * 1024},
            modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
            customer={"u08": {"R_before_mib": 320.0, "dR_conron_mib": -120.0}},
        )
        res_ok = self._eval(pr_intact)
        self.assertEqual(res_ok["verdict"], "pass", res_ok)
        self.assertEqual(res_ok["track"], "1", res_ok)

        # Legitimately removing an entire non-control unit
        # (`removed_units=["19"]` with all `19` metrics absent from `after`)
        # still passes cleanly.
        base_rem = copy.deepcopy(base_drop)
        base_rem["zerocopy_proofs.19.elab_maxrss_kib"] = 80 * 1024
        base_rem["zerocopy_proofs.19.lean_tokens"] = 3000
        pr_rem19 = _mk_pr(
            base=base_rem,
            upd={"memory_rss.zerocopy_08_conron_jobs1.maxrss_kib": 200 * 1024},
            drop=[
                "zerocopy_proofs.19.elab_maxrss_kib",
                "zerocopy_proofs.19.lean_tokens",
            ],
            removed_units=["19"],
            modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
            customer={"u08": {"R_before_mib": 320.0, "dR_conron_mib": -120.0}},
        )
        res_rem = self._eval(pr_rem19)
        self.assertEqual(res_rem["verdict"], "pass", res_rem)
        self.assertEqual(res_rem["track"], "1", res_rem)

    def test_r7_hardening_regressions(self) -> None:
        # 1. Rewriting a v1 wildcard `pattern` rule as a literal `metric` in v2
        # is rejected by both `validate_budgets_v2` and `check_v1_preservation`.
        v1 = json.loads(pb2.DEFAULT_BUDGETS_V1_PATH.read_text(encoding="utf-8"))
        v2_glob_metric = copy.deepcopy(self.v2)
        for b in v2_glob_metric["budgets"]:
            if b.get("pattern") == "theory_elab.*.cold_j1_ms":
                b["metric"] = b.pop("pattern")
        self.assertTrue(
            any(
                "budget_metric_contains_glob:" in f
                and "theory_elab.*.cold_j1_ms" in f
                for f in pb2.validate_budgets_v2(v2_glob_metric)
            )
        )
        self.assertIn(
            "v1_budget_selector_kind_changed:theory_elab.*.cold_j1_ms",
            pb2.check_v1_preservation(v1, v2_glob_metric),
        )

        # 2. Bare numeric customer key (`u05`) cannot splice Track-1 telemetry
        # across distinct sibling slugs sharing prefix `05_` or hide an
        # unlisted sibling regression.
        base_splice = _base_metrics()
        base_splice["zerocopy_proofs.05_sharded_tryfrombytes.lean_tokens"] = 10000
        base_splice["zerocopy_proofs.05_layout_add_scaled_metadata.ndjson_sha256"] = "aaa"
        pr_splice = _mk_pr(
            base=base_splice,
            upd={
                "zerocopy_proofs.05_sharded_tryfrombytes.lean_tokens": 5000,
                "zerocopy_proofs.05_layout_add_scaled_metadata.ndjson_sha256": "bbb",
            },
            modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
            customer={"u05": {"dTok": -5000, "ndjson_sha_changed": True}},
        )
        res_sp = self._eval(pr_splice)
        self.assertEqual(res_sp["verdict"], "veto", res_sp)
        self.assertTrue(
            any(
                "a:ambiguous_customer_telemetry:u05:multiple_units:" in v
                for v in res_sp["veto"]
            ),
            res_sp,
        )

        # Disjoint sibling regression: `05_sharded_tryfrombytes` improves RSS
        # while unlisted `05_layout_add_scaled_metadata` regresses
        # `elab_maxrss_kib` (must veto under both `u05` and explicit slug).
        base_sib = _base_metrics()
        base_sib["memory_rss.zerocopy_05_sharded_tryfrombytes_conron_jobs1.maxrss_kib"] = (
            320 * 1024
        )
        base_sib["zerocopy_proofs.05_layout_add_scaled_metadata.elab_maxrss_kib"] = (
            100 * 1024
        )
        for cust_key in ("u05", "05_sharded_tryfrombytes"):
            pr_sib_reg = _mk_pr(
                base=base_sib,
                upd={
                    "memory_rss.zerocopy_05_sharded_tryfrombytes_conron_jobs1.maxrss_kib": (
                        200 * 1024
                    ),
                    "zerocopy_proofs.05_layout_add_scaled_metadata.elab_maxrss_kib": (
                        180 * 1024
                    ),
                },
                modules_after={"Anneal.Auto.LinCert": {"pub": 300 * KIB, "priv": 0}},
                customer={cust_key: {"R_before_mib": 320.0, "dR_conron_mib": -120.0}},
            )
            res_sr = self._eval(pr_sib_reg)
            self.assertEqual(res_sr["verdict"], "veto", (cust_key, res_sr))
            self.assertTrue(
                any(
                    "multiple_units" in v
                    or "a:omitted_regressed_customer_unit:05_layout_add_scaled_metadata"
                    in v
                    for v in res_sr["veto"]
                ),
                (cust_key, res_sr),
            )

        # 3. Very large integers return `False` from `_is_finite_num` instead
        # of raising `OverflowError`.
        self.assertFalse(pb2._is_finite_num(10**400))
        self.assertFalse(pb2._is_finite_nonneg_num(10**400))

    def test_r8_hardening_regressions(self) -> None:
        # 1. Step 1(a) cross-checks per-unit `health_errors` telemetry against
        # `before`, `modified_units`, and `health_after`, and `evaluate_band1`
        # does not exempt modified legacy-debt units with flat health_errors>0.
        base_he = _base_metrics()
        base_he["zerocopy_proofs.10.health_errors"] = 3
        for pr_mod_he in (
            _mk_pr(
                base=base_he,
                modified_units=["10"],
                health_before=0,
                health_after=0,
                health_files_modified=False,
            ),
            _mk_pr(
                base=base_he,
                modified_units=["10"],
                health_before=3,
                health_after=3,
                health_files_modified=False,
            ),
        ):
            res_mh = self._eval(pr_mod_he)
            self.assertEqual(res_mh["verdict"], "veto", res_mh)
            self.assertIn(
                "a:ProofHealth:zerocopy_proofs.10.health_errors=3:modified",
                res_mh["veto"],
            )
            self.assertIn(
                "band1:zerocopy_proofs.10.health_errors=3.0>0.0", res_mh["fail"]
            )

        # Unmodified unit increasing `health_errors` 0->2 vetoes even when
        # summary `health_after` underreports 0.
        res_inc_he = self._eval(
            _mk_pr(
                upd={"zerocopy_proofs.10.health_errors": 2},
                health_before=0,
                health_after=0,
                health_files_modified=False,
            )
        )
        self.assertEqual(res_inc_he["verdict"], "veto", res_inc_he)
        self.assertIn(
            "a:ProofHealth:zerocopy_proofs.10.health_errors:0->2",
            res_inc_he["veto"],
        )
        self.assertIn("a:ProofHealth_underreported:0<2", res_inc_he["veto"])

        # Unmodified legacy-debt unit with flat `health_errors=3` and honest
        # summary (`health_before=3, health_after=3, modified=False`) passes.
        res_unmod_he = self._eval(
            _mk_pr(
                base=base_he,
                modified_units=[],
                health_before=3,
                health_after=3,
                health_files_modified=False,
            )
        )
        self.assertEqual(res_unmod_he["verdict"], "pass", res_unmod_he)

        # 2. Sensitive guard tests killing all 5 Track-1/Track-2 mutants:
        # (a) `sha_a != sha_b`, `raw_sha_chg`, and `not raw_health_inc` in
        # Track-1 token credit.
        base_tok = _base_metrics()
        base_tok["zerocopy_proofs.16.lean_tokens"] = 10000
        base_tok["zerocopy_proofs.16.ndjson_sha256"] = "aaa"
        pr_tok_pass = _mk_pr(
            base=base_tok,
            upd={
                "zerocopy_proofs.16.lean_tokens": 5000,
                "zerocopy_proofs.16.ndjson_sha256": "bbb",
            },
            modules_after={"Anneal.X": {"pub": 300 * KIB, "priv": 0}},
            customer={
                "u16": {
                    "dTok": -5000,
                    "ndjson_sha_changed": True,
                    "health_adv_increase": False,
                }
            },
        )
        res_tp = self._eval(pr_tok_pass)
        self.assertEqual(res_tp["verdict"], "pass", res_tp)
        self.assertEqual(res_tp["track"], "1", res_tp)

        # Same SHA in telemetry -> fails (kills disabling `sha_a != sha_b`).
        pr_same_sha = copy.deepcopy(pr_tok_pass)
        pr_same_sha["after"]["zerocopy_proofs.16.ndjson_sha256"] = "aaa"
        self.assertEqual(self._eval(pr_same_sha)["verdict"], "fail")

        # Changed SHA in telemetry but `ndjson_sha_changed=False` -> fails
        # (kills disabling `raw_sha_chg`).
        pr_flag_false = copy.deepcopy(pr_tok_pass)
        pr_flag_false["customer"]["u16"]["ndjson_sha_changed"] = False
        self.assertEqual(self._eval(pr_flag_false)["verdict"], "fail")

        # `health_adv_increase=True` -> fails (kills disabling
        # `not raw_health_inc`).
        pr_hadv = copy.deepcopy(pr_tok_pass)
        pr_hadv["customer"]["u16"]["health_adv_increase"] = True
        self.assertEqual(self._eval(pr_hadv)["verdict"], "fail")

        # (b) Track-2a `track2_max_gross_cost_per_unblocked_canary` (8.0).
        base_can_2a = copy.deepcopy(self.canaries)
        base_can_2a["canaries"][0]["status"] = "active"
        base_can_2a["canaries"][0]["base_ci_receipt"] = {
            "status": "verified",
            "verified_failing_on_base": True,
            "base_sha": "a" * 40,
            "ci_run_url": "https://github.com/google/anneal/actions/runs/123456",
            "test_path": "ci/failing_canaries.json",
        }
        cid_2a = base_can_2a["canaries"][0]["id"]
        head_can_2a = copy.deepcopy(base_can_2a)
        head_can_2a["canaries"][0]["status"] = "retired"
        base_m_2a = _base_metrics()
        base_m_2a[f"failing_canary.{cid_2a}.status"] = "fail"
        pr_2a_ok = _mk_pr(
            base=base_m_2a,
            upd={f"failing_canary.{cid_2a}.status": "pass"},
            canaries_retired=[cid_2a],
            modules_after={"Anneal.FixA": {"pub": int(1.5 * MIB), "priv": 0}},
            track2={"canaries_unblocked": [cid_2a]},
        )
        res_2a_ok = pb2.evaluate_pr(
            pr_2a_ok,
            self.v2,
            canaries_cfg=base_can_2a,
            head_cfg=self.v2,
            head_canaries_cfg=head_can_2a,
            ledger_cumulative_bytes=0,
        )
        self.assertEqual(res_2a_ok["verdict"], "pass", res_2a_ok)
        self.assertEqual(res_2a_ok["track"], "2a", res_2a_ok)

        pr_2a_bloat = copy.deepcopy(pr_2a_ok)
        pr_2a_bloat["modules_after"] = {
            "Anneal.FixA": {"pub": int(1.8 * MIB), "priv": 0},
            "Anneal.FixB": {"pub": int(1.8 * MIB), "priv": 0},
        }
        res_2a_bloat = pb2.evaluate_pr(
            pr_2a_bloat,
            self.v2,
            canaries_cfg=base_can_2a,
            head_cfg=self.v2,
            head_canaries_cfg=head_can_2a,
            ledger_cumulative_bytes=0,
        )
        self.assertEqual(res_2a_bloat["verdict"], "fail", res_2a_bloat)
        self.assertIsNone(res_2a_bloat["track"])

        # 3. `check_v1_preservation` restricts `ratcheted_exemptions` to
        # `olean_private_bytes`, and huge ints (`10**400`) fail closed without
        # `OverflowError`.
        v1 = json.loads(pb2.DEFAULT_BUDGETS_V1_PATH.read_text(encoding="utf-8"))
        v2_bad_ex = copy.deepcopy(self.v2)
        for b in v2_bad_ex["budgets"]:
            if (
                b.get("metric") or b.get("pattern")
            ) == "artifact_size.bin.cargo_anneal_bytes":
                b["ratcheted_exemptions"] = [self.v2["ratchets"][0]["metric"]]
        self.assertIn(
            "v1_unexpected_ratcheted_exemptions:artifact_size.bin.cargo_anneal_bytes",
            pb2.check_v1_preservation(v1, v2_bad_ex),
        )
        self.assertFalse(pb2._is_non_bool_int(10**400))
        res_huge = self._eval(
            _mk_pr(
                modules_after={"Anneal.Huge": {"pub": 10**400, "priv": 0}},
                ratchet_edits={V2MEM: 10**400},
            )
        )
        self.assertEqual(res_huge["verdict"], "veto", res_huge)

    def test_r9_hardening_regressions(self) -> None:
        # 1. Retiring `base_relative_when_legacy_debt` (set `False` or deleted)
        # on `zerocopy_proofs.*.tree_to_dag_ratio` enforces the strict 50.0 cap
        # even when `legacy_hard_max_value` remains present.
        base_tree70 = _base_metrics()
        base_tree70["zerocopy_proofs.10.tree_to_dag_ratio"] = 70.0
        for mode in ("false", "delete"):
            head_retire_leg = copy.deepcopy(self.v2)
            for b in head_retire_leg["budgets"]:
                if b.get("pattern") == "zerocopy_proofs.*.tree_to_dag_ratio":
                    if mode == "false":
                        b["base_relative_when_legacy_debt"] = False
                    else:
                        b.pop("base_relative_when_legacy_debt")
            # Direct evaluation against retired config fails Band-1 and vetoes
            # Step 1(c).
            res_direct = pb2.evaluate_pr(
                _mk_pr(base=base_tree70),
                head_retire_leg,
                canaries_cfg=self.canaries,
            )
            self.assertEqual(res_direct["verdict"], "veto", (mode, res_direct))
            self.assertIn(
                "c:tree_new>50:zerocopy_proofs.10.tree_to_dag_ratio",
                res_direct["veto"],
            )
            self.assertIn(
                "band1:zerocopy_proofs.10.tree_to_dag_ratio=70.0>50.0",
                res_direct["fail"],
            )
            # Head-tightening self-check also vetoes a PR retiring legacy mode
            # while unit 10 remains above 50.0.
            res_head = pb2.evaluate_pr(
                _mk_pr(base=base_tree70),
                self.v2,
                canaries_cfg=self.canaries,
                head_cfg=head_retire_leg,
                head_canaries_cfg=self.canaries,
            )
            self.assertEqual(res_head["verdict"], "veto", (mode, res_head))
            self.assertIn(
                "g:head_tightening_violated_by_after:"
                "band1:zerocopy_proofs.10.tree_to_dag_ratio=70.0>50.0",
                res_head["veto"],
            )

        # 2. A strict non-legacy per-metric rule overlapping a legacy wildcard
        # rule is never silently exempted by the wildcard's `legacy_mode`.
        head_strict_64 = copy.deepcopy(self.v2)
        head_strict_64["budgets"].append(
            {
                "metric": "zerocopy_proofs.16.ndjson_bytes",
                "max_value": 64 * MIB,
                "severity": "fail",
            }
        )
        base_nd70 = _base_metrics()
        base_nd70["zerocopy_proofs.16.ndjson_bytes"] = 70 * MIB
        res_s64_dir = pb2.evaluate_pr(
            _mk_pr(base=base_nd70), head_strict_64, canaries_cfg=self.canaries
        )
        self.assertEqual(res_s64_dir["verdict"], "veto", res_s64_dir)
        self.assertIn("d:ndjson_cap:zerocopy_proofs.16.ndjson_bytes", res_s64_dir["veto"])
        self.assertTrue(
            any(
                f.startswith("band1:zerocopy_proofs.16.ndjson_bytes=")
                and f.endswith(f">{float(64 * MIB)}")
                for f in res_s64_dir["fail"]
            ),
            res_s64_dir,
        )
        res_s64_head = pb2.evaluate_pr(
            _mk_pr(base=base_nd70),
            self.v2,
            canaries_cfg=self.canaries,
            head_cfg=head_strict_64,
            head_canaries_cfg=self.canaries,
        )
        self.assertEqual(res_s64_head["verdict"], "veto", res_s64_head)
        self.assertTrue(
            any(
                "g:head_tightening_violated_by_after:"
                "band1:zerocopy_proofs.16.ndjson_bytes=" in v
                for v in res_s64_head["veto"]
            ),
            res_s64_head,
        )

        # Strict per-metric cap above wildcard (80 MiB > 64 MiB): values above
        # 80 MiB veto unconditionally; values in (64, 80] pass if non-regressing
        # and veto if worsening above baseline.
        head_strict_80 = copy.deepcopy(self.v2)
        head_strict_80["budgets"].append(
            {
                "metric": "zerocopy_proofs.16.ndjson_bytes",
                "max_value": 80 * MIB,
                "severity": "fail",
            }
        )
        base_nd85 = _base_metrics()
        base_nd85["zerocopy_proofs.16.ndjson_bytes"] = 85 * MIB
        res_s80_over = pb2.evaluate_pr(
            _mk_pr(base=base_nd85), head_strict_80, canaries_cfg=self.canaries
        )
        self.assertEqual(res_s80_over["verdict"], "veto", res_s80_over)
        self.assertIn(
            "d:ndjson_cap:zerocopy_proofs.16.ndjson_bytes", res_s80_over["veto"]
        )
        base_nd75 = _base_metrics()
        base_nd75["zerocopy_proofs.16.ndjson_bytes"] = 75 * MIB
        res_s80_ok = pb2.evaluate_pr(
            _mk_pr(base=base_nd75, upd={"zerocopy_proofs.16.ndjson_bytes": 70 * MIB}),
            head_strict_80,
            canaries_cfg=self.canaries,
        )
        self.assertEqual(res_s80_ok["verdict"], "pass", res_s80_ok)
        res_s80_worsen = pb2.evaluate_pr(
            _mk_pr(base=base_nd75, upd={"zerocopy_proofs.16.ndjson_bytes": 76 * MIB}),
            head_strict_80,
            canaries_cfg=self.canaries,
        )
        self.assertEqual(res_s80_worsen["verdict"], "veto", res_s80_worsen)

        # Strict per-metric cap below wildcard (30 MiB < 40 MiB) rejects 35->35.
        head_strict_30 = copy.deepcopy(self.v2)
        head_strict_30["budgets"].append(
            {
                "metric": "zerocopy_proofs.16.ndjson_bytes",
                "max_value": 30 * MIB,
                "severity": "fail",
            }
        )
        base_nd35 = _base_metrics()
        base_nd35["zerocopy_proofs.16.ndjson_bytes"] = 35 * MIB
        res_s30 = pb2.evaluate_pr(
            _mk_pr(base=base_nd35), head_strict_30, canaries_cfg=self.canaries
        )
        self.assertEqual(res_s30["verdict"], "veto", res_s30)
        self.assertIn("d:ndjson_cap:zerocopy_proofs.16.ndjson_bytes", res_s30["veto"])


if __name__ == "__main__":
    unittest.main()
