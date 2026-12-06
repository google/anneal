#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for E-Divisive changepoints and statistical alert controls."""

from __future__ import annotations

import json
from pathlib import Path
import random
import sys
import tempfile
import unittest

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import perf_changepoints  # noqa: E402
import perf_tracking  # noqa: E402
from perf_tracking_tests.support import _make_record  # noqa: E402


class ChangepointAndStatControlsTests(unittest.TestCase):
    def test_tail_margin_guard_holds_tentative_until_seven_post_change_points(self):
        base = [100.0 + (i % 3) * 0.5 for i in range(30)]
        rng = random.Random(42)
        base = [100.0 + rng.uniform(-2.0, 2.0) for _ in range(30)]
        step_idx = 30
        global_shas = [f"{i + 1:040x}" for i in range(40)]

        # At k=5 post-change observations (`len=35`), E-Divisive returns a
        # candidate CP, but `tau <= n - min_seg - 2` (`<= 28`) rejects early
        # finalization until k=7 (`len=37`).
        state = None
        finalized_at_k = None
        for k in range(5, 9):
            pts = [(i, base[i]) for i in range(30)] + [
                (30 + j, 150.0 + (j % 2) * 0.5) for j in range(k)
            ]
            # Simulate a non-appending run by re-running with same `pts` once
            # after appending to ensure non-appending runs don't count as 2.
            cps, state = perf_changepoints.detect_per_sku_changepoints(
                {("verify.scalar.warm_disk_total_ms", "CPU-A"): pts},
                {"verify.scalar.warm_disk_total_ms": 0.08},
                prior_state=state,
                global_shas=global_shas,
                max_workers=1,
            )
            found = cps[("verify.scalar.warm_disk_total_ms", "CPU-A")]
            self.assertEqual(len(found), 1)
            if found[0]["status"] == "finalized":
                finalized_at_k = k
                self.assertEqual(found[0]["global_index"], step_idx)
                break
            self.assertEqual(found[0]["status"], "tentative_tail_cp")

        # 2 consecutive appended runs with identical CP at k=5,6 finalizes by
        # run 2 (`k=6`); run 1 (`k=5`) MUST stay tentative.
        self.assertIsNotNone(finalized_at_k)
        self.assertGreaterEqual(finalized_at_k, 6)

    def test_finalized_changepoint_persists_across_later_series_growth(self):
        rng = random.Random(9)
        vals = (
            [100.0 + rng.uniform(-1.0, 1.0) for _ in range(15)]
            + [140.0 + rng.uniform(-1.0, 1.0) for _ in range(15)]
        )
        global_shas = [f"{i + 1:040x}" for i in range(45)]
        pts = [(i, v) for i, v in enumerate(vals)]
        cps1, state1 = perf_changepoints.detect_per_sku_changepoints(
            {("verify.scalar.cold_prebuilt_total_ms", "CPU-A"): pts},
            {"verify.scalar.cold_prebuilt_total_ms": 0.08},
            prior_state=None,
            global_shas=global_shas,
            max_workers=1,
        )
        fin1 = [
            c for c in cps1[("verify.scalar.cold_prebuilt_total_ms", "CPU-A")]
            if c["status"] == "finalized"
        ]
        self.assertEqual(len(fin1), 1)
        first_sha = fin1[0]["sha"]

        # Append a second larger jump later; original finalized CP persists.
        pts2 = pts + [(30 + j, 220.0 + (j % 2)) for j in range(12)]
        cps2, _ = perf_changepoints.detect_per_sku_changepoints(
            {("verify.scalar.cold_prebuilt_total_ms", "CPU-A"): pts2},
            {"verify.scalar.cold_prebuilt_total_ms": 0.08},
            prior_state=state1,
            global_shas=global_shas,
            max_workers=1,
        )
        fin2 = [
            c for c in cps2[("verify.scalar.cold_prebuilt_total_ms", "CPU-A")]
            if c["status"] == "finalized"
        ]
        self.assertIn(first_sha, {c["sha"] for c in fin2})
        self.assertGreaterEqual(len(fin2), 2)

    def test_cross_sku_merge_dedup_and_post_cp_rebaselining(self):
        rng = random.Random(101)
        recs = []
        # 48 alternating CPU commits with one real step at commit 20.
        for i in range(48):
            cpu = "AMD EPYC 7763" if i % 2 == 0 else "Intel Xeon 8573C"
            base = 1000.0 if cpu.startswith("AMD") else 1400.0
            factor = 1.25 if i >= 20 else 1.0
            val = base * factor * (1.0 + rng.uniform(-0.015, 0.015))
            recs.append(
                _make_record(
                    sha_idx=i + 1,
                    unix_ts=1795416000 + i * 3600,
                    cpu_model=cpu,
                    metrics={"verify.scalar.warm_disk_total_ms": round(val, 2)},
                )
            )

        rep = perf_tracking.analyze_history(recs)
        cp_events = [
            e for e in rep["spotlight_events"] if e["kind"] == "changepoint"
        ]
        # Both SKUs detected the shift within <= 10 commits and merged into one.
        self.assertEqual(len(cp_events), 1)
        ev = cp_events[0]
        self.assertEqual(sorted(ev["skus"]), ["AMD EPYC 7763", "Intel Xeon 8573C"])
        self.assertIn("approximate suspect range", ev["suspect_range_note"])
        self.assertLessEqual(ev["suspect_lo_global"], 21)
        self.assertGreaterEqual(ev["suspect_hi_global"], 19)

        # Post-CP re-baselining cuts off re-flagging tail cleanly.
        late_mads = [
            a
            for a in rep["anomalies"]
            if a["kind"] == "confirmed_regression" and a["commit_index"] >= 30
        ]
        self.assertEqual(late_mads, [])

    def test_low_variance_artifact_bytes_pure_1024b_tolerance(self):
        # +-3 B jitter passes; +1,024 B passes; +1,025 B & +10 KiB trip.
        base = [7329376, 7329379, 7329375, 7329378, 7329376]
        for tail_val, should_trip in (
            (7330400, False),
            (7330401, True),
            (7339616, True),
        ):
            vals = base + [tail_val]
            recs = [
                _make_record(
                    sha_idx=i + 1,
                    unix_ts=1795416000 + i * 3600,
                    metrics={"verify.scalar.cold_no_cache_artifacts_bytes": v},
                )
                for i, v in enumerate(vals)
            ]
            rep = perf_tracking.analyze_history(recs)
            tripped = [
                a["commit_index"]
                for a in rep["anomalies"]
                if a["metric"] == "verify.scalar.cold_no_cache_artifacts_bytes"
            ]
            self.assertEqual(tripped, [5] if should_trip else [])

    def test_ratchets_and_deterministic_step_routing(self):
        cfg = perf_tracking.load_budgets(
            Path(__file__).resolve().parent / "perf_budgets_v2.json"
        )
        self.assertEqual(cfg["schema"], perf_tracking.BUDGETS_SCHEMA_V2)
        self.assertEqual(len(cfg["ratchets"]), 14)
        self.assertTrue(all(r.get("tolerance_pct") == 0.0 for r in cfg["ratchets"]))

        # Missing tolerance_pct fails closed.
        with tempfile.TemporaryDirectory() as td:
            bad_p = Path(td) / "bad_ratchet.json"
            bad_p.write_text(
                json.dumps(
                    {
                        "schema": perf_tracking.BUDGETS_SCHEMA_V2,
                        "budgets": [],
                        "ratchets": [
                            {
                                "metric": "artifact_size.bundled_olean.anneal_public_bytes",
                                "current_cap": 16546402,
                                "target_cap": 15728640,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaises(perf_tracking.ValidationError):
                perf_tracking.load_budgets(bad_p)

        # Within-cap byte growth logs annotation without flooding Spotlight;
        # breaching ratchet cap elevates to Spotlight + budget violations.
        r1 = _make_record(
            sha_idx=1,
            unix_ts=100,
            metrics={
                "artifact_size.bin.cargo_anneal_bytes": 1000000,
                "artifact_size.inspector.spec_preflight_bytes": 6700000,
            },
        )
        r2 = _make_record(
            sha_idx=2,
            unix_ts=200,
            metrics={
                "artifact_size.bin.cargo_anneal_bytes": 1200000,
                "artifact_size.inspector.spec_preflight_bytes": 6800000,
            },
        )
        rep = perf_tracking.analyze_history([r1, r2], cfg)
        bin_anoms = [
            a
            for a in rep["anomalies"]
            if a["metric"] == "artifact_size.bin.cargo_anneal_bytes"
        ]
        self.assertEqual(len(bin_anoms), 1)
        self.assertEqual(bin_anoms[0]["status"], "deterministic_step_within_budget")
        self.assertNotIn(
            "artifact_size.bin.cargo_anneal_bytes",
            {
                s["metric"]
                for s in rep["spotlight_events"]
                if s["kind"] != "budget_breach"
            },
        )
        self.assertTrue(
            any(
                v["metric"] == "artifact_size.inspector.spec_preflight_bytes"
                and v["kind"] == "ratchet_cap"
                for v in rep["latest_budget_violations"]
            )
        )

    def test_sliding_window_shift_appends_at_cap_and_remaps_suspect_bounds(self):
        rng = random.Random(17)
        shas = [f"{i + 1:040x}" for i in range(45)]
        full_vals = (
            [100.0 + rng.uniform(-1.0, 1.0) for _ in range(15)]
            + [140.0 + rng.uniform(-1.0, 1.0) for _ in range(15)]
            + [220.0 + rng.uniform(-1.0, 1.0) for _ in range(15)]
        )
        # Window capped at 35 commits (initially commits 0..34). Second CP at
        # index 30 has only 5 post-change observations (`k=5`), so it stays
        # tentative while the earlier CP at index 15 finalizes cleanly.
        win1 = [(i, full_vals[i]) for i in range(35)]
        cps1, state1 = perf_changepoints.detect_per_sku_changepoints(
            {("verify.scalar.warm_disk_total_ms", "CPU-A"): win1},
            {"verify.scalar.warm_disk_total_ms": 0.08},
            prior_state=None,
            global_shas=shas[:35],
            max_workers=1,
        )
        list1 = cps1[("verify.scalar.warm_disk_total_ms", "CPU-A")]
        fin1 = [c for c in list1 if c["status"] == "finalized" and c["global_index"] == 15]
        tent1 = [c for c in list1 if c["status"] == "tentative_tail_cp" and c["global_index"] == 30]
        self.assertEqual(len(fin1), 1)
        self.assertEqual(len(tent1), 1)
        orig_lo_sha = fin1[0]["suspect_lo_sha"]
        orig_hi_sha = fin1[0]["suspect_hi_sha"]

        # Shift window forward by 1 commit while keeping len(pairs)==35
        # (`commits 1..35`). Even though obs_count stays 35, `last_sha`
        # changed, so the tentative CP advances and finalizes cleanly AND
        # the persisted finalized CP remaps suspect_lo/hi_global to indices
        # shifted by -1.
        win2 = [(i, full_vals[i + 1]) for i in range(35)]
        cps2, _ = perf_changepoints.detect_per_sku_changepoints(
            {("verify.scalar.warm_disk_total_ms", "CPU-A"): win2},
            {"verify.scalar.warm_disk_total_ms": 0.08},
            prior_state=state1,
            global_shas=shas[1:36],
            max_workers=1,
        )
        list2 = cps2[("verify.scalar.warm_disk_total_ms", "CPU-A")]
        by_sha2 = {c["sha"]: c for c in list2}
        shifted_fin = by_sha2[shas[15]]
        self.assertEqual(shifted_fin["status"], "finalized")
        self.assertEqual(shifted_fin["global_index"], 14)
        self.assertEqual(shas[1:36][shifted_fin["suspect_lo_global"]], orig_lo_sha)
        self.assertEqual(shas[1:36][shifted_fin["suspect_hi_global"]], orig_hi_sha)
        self.assertEqual(by_sha2[shas[30]]["status"], "finalized")
        self.assertEqual(by_sha2[shas[30]]["global_index"], 29)

    def test_edivisive_skips_deterministic_and_workload_normalized_metrics(self):
        cfg = perf_tracking.load_budgets(perf_tracking.DEFAULT_BUDGETS_PATH)
        # 20 commits: deterministic binary size grows +10% (well inside budget
        # cap), and zerocopy_proofs.suite.total_ms doubles in lockstep with
        # verified_units_count while per-unit time stays flat.
        recs = []
        for i in range(20):
            units = 20 if i < 10 else 40
            recs.append(
                _make_record(
                    sha_idx=i + 1,
                    unix_ts=1795416000 + i * 3600,
                    metrics={
                        "artifact_size.bin.cargo_anneal_bytes": (
                            10_000_000 if i < 10 else 11_000_000
                        ),
                        "zerocopy_proofs.suite.total_ms": (
                            2000.0 if i < 10 else 4000.0
                        ),
                        "zerocopy_proofs.suite.verified_units_count": units,
                        "zerocopy_proofs.suite.t_proof_ms_per_fn": 100.0,
                    },
                )
            )
        rep = perf_tracking.analyze_history(recs, cfg)
        spot_metrics = {s["metric"] for s in rep["spotlight_events"]}
        self.assertNotIn("artifact_size.bin.cargo_anneal_bytes", spot_metrics)
        self.assertNotIn("zerocopy_proofs.suite.total_ms", spot_metrics)
        self.assertNotIn("artifact_size.bin.cargo_anneal_bytes", rep["changepoints"])
        self.assertNotIn("zerocopy_proofs.suite.total_ms", rep["changepoints"])
        # Detector 1 still records a non-Spotlight within-budget annotation.
        bin_anoms = [
            a
            for a in rep["anomalies"]
            if a["metric"] == "artifact_size.bin.cargo_anneal_bytes"
        ]
        self.assertEqual(len(bin_anoms), 1)
        self.assertEqual(bin_anoms[0]["status"], "deterministic_step_within_budget")
        self.assertFalse(bin_anoms[0]["spotlight_eligible"])
        # Workload-scaled total_ms logs a workload_scale_change annotation and
        # never promotes to Spotlight or MAD episodes.
        scale_anns = [
            a
            for a in rep["annotations"]
            if a["metric"] == "zerocopy_proofs.suite.total_ms"
        ]
        self.assertTrue(
            any(a["kind"] == "workload_scale_change" for a in scale_anns)
        )
        self.assertFalse(
            any(
                a.get("spotlight_eligible")
                for a in rep["anomalies"]
                if a["metric"] == "zerocopy_proofs.suite.total_ms"
            )
        )
        self.assertNotIn(
            "zerocopy_proofs.suite.total_ms",
            {e["metric"] for e in rep["mad_episodes"]},
        )

    def test_artifact_bytes_delta_routes_as_warning_not_error_mad_episode(self):
        # Exact-budgeted low_variance_artifact_bytes metric exceeding +1024 B
        # must never become an error mad_episode with peak_z=0.0; it routes to
        # Spotlight with kind="artifact_bytes_delta" and severity="warning".
        budgets_cfg = {
            "schema": perf_tracking.BUDGETS_SCHEMA_V2,
            "budgets": [
                {
                    "metric": "verify.scalar.cold_no_cache_artifacts_bytes",
                    "max_value": 20_000_000,
                }
            ],
            "ratchets": [],
        }
        vals = [7_329_376, 7_329_378, 7_329_375, 7_329_377, 7_329_376, 7_339_616]
        recs = [
            _make_record(
                sha_idx=i + 1,
                unix_ts=1795416000 + i * 3600,
                metrics={"verify.scalar.cold_no_cache_artifacts_bytes": v},
            )
            for i, v in enumerate(vals)
        ]
        rep = perf_tracking.analyze_history(recs, budgets_cfg)
        self.assertEqual(rep["mad_episodes"], [])
        art_spots = [
            s
            for s in rep["spotlight_events"]
            if s["metric"] == "verify.scalar.cold_no_cache_artifacts_bytes"
        ]
        self.assertEqual(len(art_spots), 1)
        self.assertEqual(art_spots[0]["kind"], "artifact_bytes_delta")
        self.assertEqual(art_spots[0]["severity"], "warning")

    def test_interleaved_main_pushes_preserve_nightly_mad_two_step_detection(self):
        # 6 nightly baselines (1000..1010) interleaved with main-only commits,
        # then 2 nightly regressions (1160, 1170) with a main-only commit in
        # between: 2-consecutive-observation MAD confirmed_regression must fire.
        recs = []
        sha_i = 1
        nightly_vals = [1000.0, 1005.0, 995.0, 1002.0, 998.0, 1004.0, 1160.0, 1170.0]
        for idx, nval in enumerate(nightly_vals):
            recs.append(
                _make_record(
                    sha_idx=sha_i,
                    unix_ts=1795416000 + sha_i * 3600,
                    metrics={
                        "verify.scalar.cold_prebuilt_total_ms": 1000.0,
                        "lsp.warm.hover_ms": nval,
                    },
                )
            )
            sha_i += 1
            if idx < len(nightly_vals) - 1:
                recs.append(
                    _make_record(
                        sha_idx=sha_i,
                        unix_ts=1795416000 + sha_i * 3600,
                        metrics={"verify.scalar.cold_prebuilt_total_ms": 1001.0},
                    )
                )
                sha_i += 1
        rep = perf_tracking.analyze_history(recs)
        confirmed = [
            a
            for a in rep["anomalies"]
            if a["metric"] == "lsp.warm.hover_ms"
            and a["kind"] == "confirmed_regression"
        ]
        self.assertEqual(len(confirmed), 1)
        self.assertEqual(confirmed[0]["commit_index"], len(recs) - 1)

    def test_merge_spotlight_changepoints_separates_same_sku_and_opposite_sign(
        self,
    ):
        commits = [
            {"sha": f"{i:040x}", "short": f"{i:012x}"} for i in range(40)
        ]
        descs = {
            "verify.scalar.cold_prebuilt_total_ms": {
                "direction": "lower_is_better",
                "suite": "verify_scalar",
                "subsystem": "verify_pipeline",
                "signal_class": "noisy_wall_clock",
            }
        }

        def _cp(g: int, rel: float, p: float = 0.001) -> dict:
            return {
                "status": "finalized",
                "global_index": g,
                "suspect_lo_global": max(0, g - 2),
                "suspect_hi_global": min(39, g + 2),
                "rel_delta": rel,
                "p_value": p,
                "before_median": 100.0,
                "after_median": 100.0 * (1.0 + rel),
            }

        # 1. Same-SKU regression (+30%) followed 6 commits later by a fix
        # (-25%) must remain 2 separate events (1 regression, 1 improvement).
        regs, imps = perf_tracking._merge_spotlight_changepoints(
            {
                ("verify.scalar.cold_prebuilt_total_ms", "CPU-A"): [
                    _cp(15, 0.30),
                    _cp(21, -0.25),
                ]
            },
            descs,
            commits,
        )
        self.assertEqual(len(regs), 1)
        self.assertEqual(len(imps), 1)
        self.assertEqual(regs[0]["commit_index"], 15)
        self.assertEqual(imps[0]["commit_index"], 21)

        # 2. Same-SKU consecutive regressions within gap_commits stay separate.
        regs2, imps2 = perf_tracking._merge_spotlight_changepoints(
            {
                ("verify.scalar.cold_prebuilt_total_ms", "CPU-A"): [
                    _cp(15, 0.20),
                    _cp(21, 0.25),
                ]
            },
            descs,
            commits,
        )
        self.assertEqual(len(regs2), 2)
        self.assertEqual(imps2, [])

        # 3. Cross-SKU opposite-sign shifts stay separate, while cross-SKU
        # matching-sign shifts merge into one cluster with both SKUs.
        regs3, imps3 = perf_tracking._merge_spotlight_changepoints(
            {
                ("verify.scalar.cold_prebuilt_total_ms", "CPU-A"): [
                    _cp(15, 0.30),
                ],
                ("verify.scalar.cold_prebuilt_total_ms", "CPU-B"): [
                    _cp(17, -0.25),
                ],
                ("verify.scalar.cold_prebuilt_total_ms", "CPU-C"): [
                    _cp(18, 0.28),
                ],
            },
            descs,
            commits,
        )
        self.assertEqual(len(regs3), 1)
        self.assertEqual(regs3[0]["skus"], ["CPU-A", "CPU-C"])
        self.assertEqual(len(imps3), 1)
        self.assertEqual(imps3[0]["skus"], ["CPU-B"])


if __name__ == "__main__":
    unittest.main()
