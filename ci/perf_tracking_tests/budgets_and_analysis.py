# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Record appending, budget, history analysis, and summary tests for
`perf_tracking.py`."""

from __future__ import annotations

import copy
import json
from pathlib import Path
import tempfile

import perf_tracking
from perf_tracking_tests.support import _make_record


class AppendBudgetsAndAnalysisCases:
    def test_idempotent_append_deduplicates_by_sha_and_profile(self):
        with tempfile.TemporaryDirectory() as tmp:
            jsonl = Path(tmp) / "records.jsonl"
            r1 = _make_record(sha_idx=1, unix_ts=100, profile="p1")
            r2 = _make_record(sha_idx=2, unix_ts=200, profile="p1")
            r1_updated = copy.deepcopy(r1)
            r1_updated["metrics"]["verify.scalar.cold_prebuilt_total_ms"] = 9999.0
            r1_other_prof = _make_record(sha_idx=1, unix_ts=100, profile="p2")

            perf_tracking.append_record(jsonl, r2)
            perf_tracking.append_record(jsonl, r1)
            perf_tracking.append_record(jsonl, r1_updated)
            perf_tracking.append_record(jsonl, r1_other_prof)

            loaded = perf_tracking.load_records_jsonl(jsonl)
            self.assertEqual(len(loaded), 3)
            self.assertEqual(
                [
                    (r["commit"]["sha"], r["environment"]["profile"])
                    for r in loaded
                ],
                [
                    (r1["commit"]["sha"], "p1"),
                    (r1["commit"]["sha"], "p2"),
                    (r2["commit"]["sha"], "p1"),
                ],
            )
            self.assertEqual(
                loaded[0]["metrics"]["verify.scalar.cold_prebuilt_total_ms"],
                9999.0,
            )

    def test_check_budgets_passes_and_catches_ceilings_and_floors(self):
        budgets_path = Path(__file__).resolve().parent.parent / "perf_budgets.json"
        cfg = perf_tracking.load_budgets(budgets_path)

        ok_rec = _make_record(
            metrics={
                "theory_elab.anneal_mirwp.cold_j1_ms": 12000.0,
                "memory_rss.theory_anneal_mirwp.cold_j1_maxrss_kib": 400000,
                "artifact_size.module.anneal_mirwp.olean_bytes": 100000,
                "artifact_size.bundled_olean.total_bytes": 20000000,
                "zerocopy_proofs.suite.verified_units_count": 5,
            }
        )
        self.assertEqual(perf_tracking.evaluate_budgets(ok_rec, cfg), [])

        bad_rec = _make_record(
            metrics={
                "theory_elab.anneal_mirwp.cold_j1_ms": 80000.0,
                "artifact_size.module.trusted.olean_bytes": 4000000,
                "artifact_size.module.anneal_mirwp.olean_bytes": 4000000,
                "zerocopy_proofs.suite.verified_units_count": 3,
            }
        )
        violations = perf_tracking.evaluate_budgets(bad_rec, cfg)
        self.assertEqual(len(violations), 4)
        self.assertEqual(
            {v["metric"] for v in violations},
            {
                "theory_elab.anneal_mirwp.cold_j1_ms",
                "artifact_size.module.trusted.olean_bytes",
                "artifact_size.module.anneal_mirwp.olean_bytes",
                "zerocopy_proofs.suite.verified_units_count",
            },
        )

    def test_rolling_median_mad_distinguishes_spike_vs_step_vs_hw_shift(self):
        baseline_vals = [1000.0, 1010.0, 995.0, 1005.0, 1000.0, 998.0, 1002.0]
        # 1. Single-commit spike -> candidate_spike only
        spike_series = baseline_vals + [1150.0]
        recs_spike = [
            _make_record(
                sha_idx=i + 1,
                unix_ts=1000 + i,
                metrics={"verify.scalar.warm_disk_total_ms": v},
            )
            for i, v in enumerate(spike_series)
        ]
        rep_spike = perf_tracking.analyze_history(recs_spike)
        kinds_spike = [a["kind"] for a in rep_spike["latest_anomalies"]]
        self.assertEqual(kinds_spike, ["candidate_spike"])

        # 2. Two-commit step shift -> confirmed_regression
        step_series = baseline_vals + [1150.0, 1155.0]
        recs_step = [
            _make_record(
                sha_idx=i + 1,
                unix_ts=1000 + i,
                metrics={"verify.scalar.warm_disk_total_ms": v},
            )
            for i, v in enumerate(step_series)
        ]
        rep_step = perf_tracking.analyze_history(recs_step)
        kinds_step = [a["kind"] for a in rep_step["latest_anomalies"]]
        self.assertIn("confirmed_regression", kinds_step)

        # 3. Hardware SKU transition resets the baseline segment and `prev_z`
        # so neither commit `t` nor post-transition commit `t+1` fires a
        # spurious regression against pre-transition SKU timings.
        recs_hw = copy.deepcopy(recs_step)
        recs_hw[-2]["environment"]["cpu_model"] = "Intel Xeon 8370C"
        recs_hw[-1]["environment"]["cpu_model"] = "Intel Xeon 8370C"
        all_hw_anoms = rep_step_hw(recs_hw)
        anoms_at_shift = [
            a["kind"]
            for a in all_hw_anoms
            if a["commit_index"] == len(recs_hw) - 2
        ]
        anoms_post_shift = [
            a["kind"]
            for a in all_hw_anoms
            if a["commit_index"] == len(recs_hw) - 1
        ]
        self.assertEqual(anoms_at_shift, ["hardware_shift"])
        self.assertEqual(anoms_post_shift, [])

        # Once the new SKU accumulates >= min_history commits, real regressions
        # on the new SKU are detected cleanly.
        for offset, val in enumerate(
            [1152.0, 1148.0, 1151.0, 1149.0, 1500.0, 1510.0],
            start=1,
        ):
            recs_hw.append(
                _make_record(
                    sha_idx=100 + offset,
                    unix_ts=2000 + offset,
                    cpu_model="Intel Xeon 8370C",
                    metrics={"verify.scalar.warm_disk_total_ms": val},
                )
            )
        rep_new_sku = perf_tracking.analyze_history(recs_hw)
        self.assertIn(
            "confirmed_regression",
            [a["kind"] for a in rep_new_sku["latest_anomalies"]],
        )

        # 4. Interleaved CPU SKUs retain non-contiguous same-SKU KPI baselines
        # and confirm 2-observation non-severe step shifts via `prev_z_by_cpu`.
        alt_recs = []
        for idx in range(1, 15):
            cpu = "AMD EPYC 7763 64-Core Processor" if idx % 2 else "Intel Xeon 8370C"
            val = 1000.0 if cpu.startswith("AMD") else 2000.0
            if cpu.startswith("Intel") and idx in (12, 14):
                val = 2240.0
            alt_recs.append(
                _make_record(
                    sha_idx=200 + idx,
                    unix_ts=3000 + idx,
                    cpu_model=cpu,
                    metrics={"verify.scalar.warm_disk_total_ms": val},
                )
            )
        rep_alt = perf_tracking.analyze_history(alt_recs)
        self.assertAlmostEqual(
            rep_alt["category_geomean_vs_baseline"]["verify"], 1.12, places=3
        )
        first_shift_kinds = [
            a["kind"] for a in rep_alt["anomalies"] if a["commit_index"] == 11
        ]
        self.assertIn("candidate_spike", first_shift_kinds)
        self.assertNotIn("confirmed_regression", first_shift_kinds)
        self.assertIn(
            "confirmed_regression",
            [a["kind"] for a in rep_alt["latest_anomalies"]],
        )

    def test_med_zero_floor_handles_zero_and_positive_jumps(self):
        zero_recs = [
            _make_record(
                sha_idx=i + 1,
                unix_ts=100 + i,
                metrics={"verify.scalar.warm_disk_capture_ms": 0.0},
            )
            for i in range(6)
        ]
        self.assertEqual(perf_tracking.analyze_history(zero_recs)["anomalies"], [])

        zero_recs.append(
            _make_record(
                sha_idx=7,
                unix_ts=107,
                metrics={"verify.scalar.warm_disk_capture_ms": 10.0},
            )
        )
        rep = perf_tracking.analyze_history(zero_recs)
        self.assertEqual(
            [a["kind"] for a in rep["latest_anomalies"]],
            ["confirmed_regression"],
        )

    def test_explicit_missing_or_symlink_budgets_fails_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            jsonl = root / "records.jsonl"
            perf_tracking.append_record(jsonl, _make_record(sha_idx=1, unix_ts=100))
            missing_budgets = root / "missing_budgets.json"
            for cmd in ("analyze", "summary-markdown"):
                with self.assertRaises(perf_tracking.ValidationError):
                    perf_tracking.main(
                        [cmd, str(jsonl), "--budgets", str(missing_budgets)]
                    )
            real_budgets = Path(__file__).resolve().parent.parent / "perf_budgets.json"
            link_budgets = root / "link_budgets.json"
            link_budgets.symlink_to(real_budgets)
            for cmd in ("analyze", "summary-markdown"):
                with self.assertRaises(perf_tracking.ValidationError):
                    perf_tracking.main(
                        [cmd, str(jsonl), "--budgets", str(link_budgets)]
                    )

    def test_deterministic_growth_detection_respects_byte_floor(self):
        recs = [
            _make_record(
                sha_idx=1,
                unix_ts=100,
                metrics={"artifact_size.bin.cargo_anneal_bytes": 100000},
            ),
            _make_record(
                sha_idx=2,
                unix_ts=200,
                metrics={"artifact_size.bin.cargo_anneal_bytes": 102000},
            ),
            _make_record(
                sha_idx=3,
                unix_ts=300,
                metrics={"artifact_size.bin.cargo_anneal_bytes": 115000},
            ),
        ]
        rep = perf_tracking.analyze_history(recs)
        self.assertEqual(
            [a["commit_index"] for a in rep["anomalies"]],
            [2],
        )
        self.assertEqual(rep["anomalies"][0]["kind"], "deterministic_growth")

    def test_geomean_inversion_symmetry(self):
        a = {"m1": 100.0, "m2": 200.0, "m3": 400.0}
        b = {"m1": 200.0, "m2": 100.0, "m3": 520.0}
        r_ab = perf_tracking.compute_geomean_ratio(a, b)
        r_ba = perf_tracking.compute_geomean_ratio(b, a)
        self.assertIsNotNone(r_ab)
        self.assertIsNotNone(r_ba)
        self.assertAlmostEqual(r_ab * r_ba, 1.0, places=5)
        # Balanced [2.0x, 0.5x] pair yields exact 1.0.
        self.assertAlmostEqual(
            perf_tracking.compute_geomean_ratio(
                {"x": 10.0, "y": 20.0}, {"x": 20.0, "y": 10.0}
            ),
            1.0,
            places=6,
        )

    def test_describe_metric_and_summary_markdown(self):
        desc = perf_tracking.describe_metric(
            "artifact_size.module.anneal_mirwp.olean_private_bytes"
        )
        self.assertEqual(desc["category"], "artifact_size")
        self.assertEqual(desc["group"], "artifact_size.module.anneal_mirwp")
        self.assertTrue(desc["deterministic"])
        recs = [_make_record(sha_idx=1, unix_ts=100), _make_record(sha_idx=2, unix_ts=200)]
        md = perf_tracking.render_summary_markdown(recs)
        self.assertIn("## Anneal Performance Tracking Summary", md)
        self.assertIn("verify.scalar.cold_prebuilt_total_ms", md)

        for lower_id in (
            "differential_oracle.fuzz.unsound_accept_count",
            "differential_oracle.fuzz.authority_disagreement_count",
            "differential_oracle.fuzz.conservative_over_approx_count",
            "differential_oracle.fuzz.spurious_lean_ub_count",
            "differential_oracle.fuzz.admitted_authority_ub_count",
        ):
            d = perf_tracking.describe_metric(lower_id)
            self.assertEqual(d["direction"], "lower_is_better", lower_id)
        for higher_id in (
            "differential_oracle.fuzz.total_cases_count",
            "differential_oracle.fuzz.bi_fault_equiv_count",
            "differential_oracle.fuzz.ub_probes_agreed_count",
            "differential_oracle.fuzz.admitted_cases_count",
            "differential_oracle.fuzz.move_reinit_exercised_count",
        ):
            d = perf_tracking.describe_metric(higher_id)
            self.assertEqual(d["direction"], "higher_is_better", higher_id)

    def test_cli_validate_and_check_budgets_exit_codes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rec_path = root / "rec.json"
            rec_path.write_text(json.dumps(_make_record()), encoding="utf-8")
            self.assertEqual(perf_tracking.main(["validate", str(rec_path)]), 0)
            out_json = root / "budgets_out.json"
            self.assertEqual(
                perf_tracking.main(
                    ["check-budgets", str(rec_path), "--json-out", str(out_json)]
                ),
                0,
            )
            self.assertEqual(json.loads(out_json.read_text())["violations"], [])

    def test_t_proof_regression_gate_passes_le_15pct_and_fails_gt_15pct(self):
        budgets_path = Path(__file__).resolve().parent.parent / "perf_budgets.json"
        cfg = perf_tracking.load_budgets(budgets_path)

        # Confirm NO absolute `max_value` ceiling is configured on T_proof
        # (D2=(B): no <= 0.2 s/fn absolute gate; only 15% regression gate).
        b_min, b_max = perf_tracking.budget_bounds_for_metric(
            cfg, "zerocopy_proofs.suite.t_proof_ms_per_fn"
        )
        self.assertIsNone(b_min)
        self.assertIsNone(b_max)
        reg_rules = perf_tracking.regression_rules_for_metric(
            cfg, "zerocopy_proofs.suite.t_proof_ms_per_fn"
        )
        self.assertEqual(len(reg_rules), 1)
        self.assertAlmostEqual(reg_rules[0]["max_regression_vs_trailing_median"], 0.15)

        # Baseline of 5 commits at 1000.0 ms/fn (5x above 0.2 s/fn — proves
        # steady high absolute values pass when not regressing >15%).
        def _t_proof_rec(sha_idx: int, val: float, fn_count: int = 25, cpu: str = "AMD EPYC 7763 64-Core Processor"):
            return _make_record(
                sha_idx=sha_idx,
                unix_ts=1000 + sha_idx,
                cpu_model=cpu,
                metrics={
                    "zerocopy_proofs.suite.t_proof_ms_per_fn": val,
                    "zerocopy_proofs.suite.t_batch_ms_per_fn": val + 50.0,
                    "zerocopy_proofs.suite.verified_functions_count": fn_count,
                    "zerocopy_proofs.suite.verified_units_count": 19,
                },
            )

        base_hist = [_t_proof_rec(i, 1000.0) for i in range(1, 6)]

        # 1. Exact +15.0% delta passes evaluate_budgets and analyze_history.
        rec_15 = _t_proof_rec(6, 1150.0)
        self.assertEqual(
            perf_tracking.evaluate_budgets(rec_15, cfg, history=base_hist), []
        )
        rep_15 = perf_tracking.analyze_history(base_hist + [rec_15], cfg)
        self.assertEqual(rep_15["latest_budget_violations"], [])
        self.assertEqual(
            [
                a
                for a in rep_15["latest_anomalies"]
                if a["metric"] == "zerocopy_proofs.suite.t_proof_ms_per_fn"
            ],
            [],
        )
        self.assertEqual(
            [
                a
                for a in rep_15["latest_anomalies"]
                if a["kind"] in ("confirmed_regression", "budget_breach")
            ],
            [],
        )

        # 2. Sustained +14.0% across two commits also passes (governed by the
        # 15% budget gate, not generic 8% MAD).
        recs_14 = base_hist + [_t_proof_rec(6, 1140.0), _t_proof_rec(7, 1140.0)]
        rep_14 = perf_tracking.analyze_history(recs_14, cfg)
        self.assertEqual(rep_14["latest_budget_violations"], [])
        self.assertEqual(
            [
                a
                for a in rep_14["latest_anomalies"]
                if a["metric"] == "zerocopy_proofs.suite.t_proof_ms_per_fn"
            ],
            [],
        )

        # 3. Negative control: >15% regression (+15.5% = 1155.0 ms/fn) triggers
        # the budget gate in evaluate_budgets, analyze_history, CLI analyze
        # --fail-on-regression, and CLI check-budgets --history.
        rec_reg = _t_proof_rec(6, 1155.0)
        violations = perf_tracking.evaluate_budgets(rec_reg, cfg, history=base_hist)
        self.assertEqual(len(violations), 1)
        self.assertEqual(
            violations[0]["metric"], "zerocopy_proofs.suite.t_proof_ms_per_fn"
        )
        self.assertEqual(violations[0]["kind"], "max_regression_vs_trailing_median")
        self.assertAlmostEqual(violations[0]["baseline"], 1000.0)
        self.assertAlmostEqual(violations[0]["rel_delta"], 0.155, places=4)

        rep_reg = perf_tracking.analyze_history(base_hist + [rec_reg], cfg)
        self.assertEqual(len(rep_reg["latest_budget_violations"]), 1)
        self.assertTrue(
            any(
                a["kind"] == "budget_breach"
                and a["metric"] == "zerocopy_proofs.suite.t_proof_ms_per_fn"
                for a in rep_reg["latest_anomalies"]
            )
        )

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            jsonl_ok = root / "ok.jsonl"
            for r in base_hist + [rec_15]:
                perf_tracking.append_record(jsonl_ok, r)
            self.assertEqual(
                perf_tracking.main(
                    [
                        "analyze",
                        str(jsonl_ok),
                        "--budgets",
                        str(budgets_path),
                        "--json-out",
                        str(root / "ok_report.json"),
                        "--fail-on-regression",
                    ]
                ),
                0,
            )
            rec_15_path = root / "rec15.json"
            rec_15_path.write_text(json.dumps(rec_15), encoding="utf-8")
            self.assertEqual(
                perf_tracking.main(
                    [
                        "check-budgets",
                        str(rec_15_path),
                        "--budgets",
                        str(budgets_path),
                        "--history",
                        str(jsonl_ok),
                        "--json-out",
                        str(root / "ok_budgets.json"),
                    ]
                ),
                0,
            )

            jsonl_bad = root / "bad.jsonl"
            for r in base_hist + [rec_reg]:
                perf_tracking.append_record(jsonl_bad, r)
            self.assertEqual(
                perf_tracking.main(
                    [
                        "analyze",
                        str(jsonl_bad),
                        "--budgets",
                        str(budgets_path),
                        "--json-out",
                        str(root / "bad_report.json"),
                        "--fail-on-regression",
                    ]
                ),
                1,
            )
            rec_reg_path = root / "recreg.json"
            rec_reg_path.write_text(json.dumps(rec_reg), encoding="utf-8")
            self.assertEqual(
                perf_tracking.main(
                    [
                        "check-budgets",
                        str(rec_reg_path),
                        "--budgets",
                        str(budgets_path),
                        "--history",
                        str(jsonl_bad),
                        "--json-out",
                        str(root / "bad_budgets.json"),
                    ]
                ),
                1,
            )

        # 4. Batch below minimum 20-function floor skips the Tier A budget gate
        # with an explicit skip diagnostic, while Tier B MAD still flags a
        # sustained small-batch regression in `analyze_history`.
        rec_small_batch = _t_proof_rec(6, 2000.0, fn_count=5)
        v_small, skipped_small = perf_tracking.evaluate_budgets_with_diagnostics(
            rec_small_batch, cfg, history=base_hist
        )
        self.assertEqual(v_small, [])
        self.assertEqual(len(skipped_small), 1)
        self.assertEqual(skipped_small[0]["reason"], "below_min_count")

        small_hist = [_t_proof_rec(i, 1000.0, fn_count=5) for i in range(1, 6)]
        small_hist.append(_t_proof_rec(6, 3000.0, fn_count=5))
        rep_small = perf_tracking.analyze_history(small_hist, cfg)
        self.assertEqual(rep_small["latest_budget_violations"], [])
        self.assertTrue(
            any(
                a["kind"] == "confirmed_regression"
                and a["metric"] == "zerocopy_proofs.suite.t_proof_ms_per_fn"
                for a in rep_small["latest_anomalies"]
            )
        )

        # Historical >15% T_proof regressions remain visible in `anomalies`
        # even after a later healthy commit lands.
        hist_with_past_breach = base_hist + [
            _t_proof_rec(6, 1250.0),
            _t_proof_rec(7, 1000.0),
        ]
        rep_past = perf_tracking.analyze_history(hist_with_past_breach, cfg)
        self.assertEqual(rep_past["latest_budget_violations"], [])
        self.assertEqual(
            [
                (a["commit_index"], a["kind"])
                for a in rep_past["anomalies"]
                if a["metric"] == "zerocopy_proofs.suite.t_proof_ms_per_fn"
            ],
            [(5, "budget_breach")],
        )

        # 5. Interleaved CPU SKUs (hosted-runner alternation) still collect the
        # trailing same-SKU baseline (filter, not contiguous break) so the 15%
        # gate remains active on AMD commits while skipping on unseen SKUs.
        interleaved_hist = []
        for idx in range(1, 11):
            if idx % 2 == 1:
                interleaved_hist.append(
                    _t_proof_rec(idx, 1000.0, cpu="AMD EPYC 7763 64-Core Processor")
                )
            else:
                interleaved_hist.append(
                    _t_proof_rec(idx, 2000.0, cpu="Intel Xeon 8370C")
                )
        rec_amd_ok = _t_proof_rec(11, 1150.0, cpu="AMD EPYC 7763 64-Core Processor")
        self.assertEqual(
            perf_tracking.evaluate_budgets(rec_amd_ok, cfg, history=interleaved_hist),
            [],
        )
        rec_amd_bad = _t_proof_rec(11, 1160.0, cpu="AMD EPYC 7763 64-Core Processor")
        v_interleaved = perf_tracking.evaluate_budgets(
            rec_amd_bad, cfg, history=interleaved_hist
        )
        self.assertEqual(len(v_interleaved), 1)
        self.assertAlmostEqual(v_interleaved[0]["baseline"], 1000.0)
        self.assertEqual(v_interleaved[0]["history_count"], 5)

        # Unseen CPU SKU has 0/5 same-SKU predecessors -> explicit skip.
        rec_new_sku = _t_proof_rec(11, 2000.0, cpu="ARM Neoverse N2")
        v_sku, skipped_sku = perf_tracking.evaluate_budgets_with_diagnostics(
            rec_new_sku, cfg, history=interleaved_hist
        )
        self.assertEqual(v_sku, [])
        self.assertEqual(len(skipped_sku), 1)
        self.assertEqual(skipped_sku[0]["reason"], "insufficient_history")
        self.assertEqual(skipped_sku[0]["history_count"], 0)
        self.assertEqual(skipped_sku[0]["min_history"], 5)

        # 6. Passing a nonexistent `--history` file fails closed.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            rec_p = root / "rec.json"
            rec_p.write_text(json.dumps(rec_15), encoding="utf-8")
            with self.assertRaises(perf_tracking.ValidationError):
                perf_tracking.main(
                    [
                        "check-budgets",
                        str(rec_p),
                        "--budgets",
                        str(budgets_path),
                        "--history",
                        str(root / "does-not-exist.jsonl"),
                    ]
                )

    def test_lean_rust_line_counts_ratios_and_audit_timing_extract(self):
        lean_src = (
            "-- full line comment\n"
            "\n"
            "/- outer /- nested -/ block -/\n"
            "module\n"
            "/- multiline\n"
            "   block comment -/\n"
            "theorem t : True := trivial -- inline\n"
            'def s : String := "-- inside string"\n'
            'def s2 : String := "/- inside string -/"\n'
            "def q : Char := '\"'\n"
            "-- comment after char quote literal\n"
            "-- second comment after char quote literal\n"
            "def q2 : Char := '\\\"'\n"
            "-- comment after escaped char quote literal\n"
            'def rs : String := r#"odd " quote -- inside raw"#\n'
            "-- comment after raw string\n"
        )
        self.assertEqual(perf_tracking.count_lean_code_lines(lean_src), 7)

        rust_src = (
            "// comment\n"
            "/* nested /* block */ comment */\n"
            "\n"
            "pub fn f<'a>(s: &'a str) -> char {\n"
            '    let a = "// not comment";\n'
            '    let b = r#"/* also not comment */"#;\n'
            '    let c = br#"/* raw byte string */"#;\n'
            "    let q = '\"';\n"
            "    // comment after char quote literal\n"
            "    // second comment after char quote literal\n"
            "    let bq = b'\"';\n"
            "    // comment after byte-char quote literal\n"
            "    q\n"
            "} // trailing\n"
        )
        self.assertEqual(perf_tracking.count_rust_code_lines(rust_src), 8)

        p_ratio, s_ratio = perf_tracking.compute_proof_ratios(
            authored_proof_lines=15,
            spec_lines=10,
            verified_rust_lines=10,
        )
        self.assertEqual(p_ratio, 1.5)
        self.assertEqual(s_ratio, 1.0)
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.compute_proof_ratios(
                authored_proof_lines=10, spec_lines=5, verified_rust_lines=0
            )
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.compute_proof_ratios(
                authored_proof_lines=True, spec_lines=5, verified_rust_lines=10
            )

        extracted = perf_tracking.extract_audit_timing_ms(
            {
                "audit": {
                    "timingMs": {
                        "conRon": 100,
                        "exportExpected": 200.5,
                        "exportProof": 300,
                        "initPrimitives": 50,
                        "nanoda": 12.5,
                        "paranoidQuorum": 0,
                        "rustCompare": 25,
                        "sysrootPins": 75,
                        "targetConsts": 150,
                        "total": 913,
                    }
                }
            }
        )
        self.assertEqual(
            extracted,
            {
                "con_ron": 100.0,
                "export_expected": 200.5,
                "export_proof": 300.0,
                "init_primitives": 50.0,
                "nanoda": 12.5,
                "paranoid_quorum": 0.0,
                "rust_compare": 25.0,
                "sysroot_pins": 75.0,
                "target_consts": 150.0,
                "total": 913.0,
            },
        )
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.extract_audit_timing_ms({"audit": {"timingMs": {"conRon": -1}}})
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.extract_audit_timing_ms({"audit": {"timingMs": {"conRon": True}}})

        # Verify pre-existing `*_proof_audit_ms` metrics are NOT misclassified
        # by the `*_audit_<subphase>_ms` branch, while genuine NDJSON sub-timing
        # metrics map cleanly to `verify.scalar.audit_<subphase>`.
        pa_desc = perf_tracking.describe_metric(
            "verify.scalar.cold_prebuilt_proof_audit_ms"
        )
        self.assertEqual(pa_desc["group"], "verify.scalar.proof_audit")
        self.assertEqual(pa_desc["label"], "scalar verify (cold prebuilt, proof audit)")
        sub_desc = perf_tracking.describe_metric(
            "verify.scalar.cold_prebuilt_audit_con_ron_ms"
        )
        self.assertEqual(sub_desc["group"], "verify.scalar.audit_con_ron")
        self.assertEqual(
            sub_desc["label"], "scalar verify (cold prebuilt, audit con ron)"
        )

        # Verify descriptor semantics for new Phase 0 metrics: suite-level line
        # counts and spec ratios are informational (never gated), while per-unit
        # proof lines and proof-to-Rust ratios remain lower_is_better.
        self.assertEqual(
            perf_tracking.describe_metric("zerocopy_proofs.suite.t_proof_ms_per_fn")["unit"],
            "ms/fn",
        )
        self.assertEqual(
            perf_tracking.describe_metric("zerocopy_proofs.suite.t_batch_ms_per_fn")["unit"],
            "ms/fn",
        )
        self.assertEqual(
            perf_tracking.describe_metric("verify.scalar.f1_total_ms")["unit"],
            "ms",
        )
        self.assertEqual(
            perf_tracking.describe_metric("zerocopy_proofs.suite.t_incr_ms")["unit"],
            "ms",
        )
        self.assertEqual(
            perf_tracking.describe_metric("zerocopy_proofs.suite.proof_lines_count")[
                "direction"
            ],
            "informational",
        )
        self.assertEqual(
            perf_tracking.describe_metric("zerocopy_proofs.suite.spec_lines_count")[
                "direction"
            ],
            "informational",
        )
        self.assertEqual(
            perf_tracking.describe_metric("zerocopy_proofs.01_demo.proof_lines_count")[
                "direction"
            ],
            "lower_is_better",
        )
        self.assertEqual(
            perf_tracking.describe_metric("zerocopy_proofs.suite.proof_to_rust_ratio")["direction"],
            "lower_is_better",
        )
        self.assertEqual(
            perf_tracking.describe_metric("zerocopy_proofs.suite.spec_to_rust_ratio")["direction"],
            "informational",
        )
        self.assertEqual(
            perf_tracking.describe_metric("verify.scalar.spec_to_rust_ratio")["direction"],
            "informational",
        )

    def test_min_count_metric_fails_closed_when_missing_and_validates_category(self):
        # load_budgets rejects unknown category in min_count_metric.
        bad_cfg = {
            "schema": perf_tracking.BUDGETS_SCHEMA,
            "rolling": {"window": 20, "min_history": 3, "sigma": 3.0},
            "budgets": [
                {
                    "metric": "zerocopy_proofs.suite.t_proof_ms_per_fn",
                    "max_regression_vs_trailing_median": 0.15,
                    "min_history": 1,
                    "min_count_metric": "unknown_cat.suite.verified_functions_count",
                    "min_count_value": 20,
                }
            ],
        }
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "budgets.json"
            p.write_text(json.dumps(bad_cfg), encoding="utf-8")
            with self.assertRaises(perf_tracking.ValidationError):
                perf_tracking.load_budgets(p)

        cfg = {
            "schema": perf_tracking.BUDGETS_SCHEMA,
            "rolling": {"window": 20, "min_history": 2, "sigma": 3.0},
            "budgets": [
                {
                    "metric": "zerocopy_proofs.suite.t_proof_ms_per_fn",
                    "max_regression_vs_trailing_median": 0.15,
                    "min_history": 2,
                    "min_count_metric": "zerocopy_proofs.suite.verified_functions_count",
                    "min_count_value": 20,
                }
            ],
        }
        hist = [
            _make_record(
                sha_idx=i,
                unix_ts=1700000000 + i * 60,
                metrics={
                    "zerocopy_proofs.suite.t_proof_ms_per_fn": 500.0,
                    "zerocopy_proofs.suite.verified_functions_count": 25.0,
                },
            )
            for i in range(1, 3)
        ]
        # Current record missing min_count_metric must skip (fail closed) rather
        # than triggering a regression violation.
        uncounted_curr = _make_record(
            sha_idx=3,
            unix_ts=1700001000,
            metrics={"zerocopy_proofs.suite.t_proof_ms_per_fn": 900.0},
        )
        viols, skipped = perf_tracking.evaluate_budgets_with_diagnostics(
            uncounted_curr, cfg, history=hist
        )
        self.assertEqual(viols, [])
        self.assertEqual(len(skipped), 1)
        self.assertEqual(skipped[0]["reason"], "missing_min_count_metric")
        # analyze_history must agree (no budget_breach anomaly).
        anoms = perf_tracking.analyze_history(hist + [uncounted_curr], budgets_cfg=cfg)[
            "anomalies"
        ]
        self.assertFalse(any(a.get("kind") == "budget_breach" for a in anoms))
        # CLI `check-budgets --history` must print skip diagnostic and exit 0
        # instead of crashing on missing_min_count_metric.
        with tempfile.TemporaryDirectory() as td:
            td_p = Path(td)
            rec_p = td_p / "rec.json"
            cfg_p = td_p / "budgets.json"
            hist_p = td_p / "records.jsonl"
            rec_p.write_text(json.dumps(uncounted_curr), encoding="utf-8")
            cfg_p.write_text(json.dumps(cfg), encoding="utf-8")
            hist_p.write_text(
                "\n".join(json.dumps(r) for r in hist) + "\n", encoding="utf-8"
            )
            rc = perf_tracking.main(
                [
                    "check-budgets",
                    str(rec_p),
                    "--budgets",
                    str(cfg_p),
                    "--history",
                    str(hist_p),
                ]
            )
            self.assertEqual(rc, 0)

        # Positive control: when verified_functions_count >= 20 is present,
        # analyze_history DOES emit a `budget_breach` anomaly for the +80% jump.
        counted_breach = _make_record(
            sha_idx=5,
            unix_ts=1700001000,
            metrics={
                "zerocopy_proofs.suite.t_proof_ms_per_fn": 900.0,
                "zerocopy_proofs.suite.verified_functions_count": 25.0,
            },
        )
        anoms_pos = perf_tracking.analyze_history(
            hist + [counted_breach], budgets_cfg=cfg
        )["anomalies"]
        self.assertTrue(any(a.get("kind") == "budget_breach" for a in anoms_pos))

        # Historical records missing min_count_metric must be excluded from the
        # trailing baseline (reducing eligible history below min_history=2).
        hist_with_uncounted = [
            hist[0],
            _make_record(
                sha_idx=9,
                unix_ts=1700000200,
                metrics={"zerocopy_proofs.suite.t_proof_ms_per_fn": 500.0},
            ),
        ]
        counted_curr = _make_record(
            sha_idx=4,
            unix_ts=1700001000,
            metrics={
                "zerocopy_proofs.suite.t_proof_ms_per_fn": 900.0,
                "zerocopy_proofs.suite.verified_functions_count": 25.0,
            },
        )
        viols2, skipped2 = perf_tracking.evaluate_budgets_with_diagnostics(
            counted_curr, cfg, history=hist_with_uncounted
        )
        self.assertEqual(viols2, [])
        self.assertEqual(len(skipped2), 1)
        self.assertEqual(skipped2[0]["reason"], "insufficient_history")
        self.assertEqual(skipped2[0]["history_count"], 1)
        anoms2 = perf_tracking.analyze_history(
            hist_with_uncounted + [counted_curr], budgets_cfg=cfg
        )["anomalies"]
        self.assertFalse(any(a.get("kind") == "budget_breach" for a in anoms2))

    def test_bh_fdr_accounts_for_all_evaluated_primary_noisy_tests(self):
        # Direct denominator test: 1 borderline p=0.02 passes when m=1,
        # but is rejected at q=0.05 when 20 total noisy tests are evaluated.
        self.assertEqual(perf_tracking._bh_fdr_mask([0.02], 0.05), [True])
        self.assertEqual(
            perf_tracking._bh_fdr_mask([0.02], 0.05, total_tests=20), [False]
        )

        # End-to-end analyze_history wiring across 20 primary noisy metrics:
        # 1 mild spike (z ~ 2.0, p ~ 0.023) is suppressed by m=20, while an
        # extreme spike (z ~ 4.5, p ~ 3.4e-6) survives BH-FDR.
        cfg = {
            "schema": perf_tracking.BUDGETS_SCHEMA,
            "rolling": {
                "window": 20,
                "min_history": 5,
                "spike_z": 1.8,
                "spike_min_rel_delta": 0.01,
                "fdr_q": 0.05,
            },
            "budgets": [
                {"metric": f"verify.unit_{i:02d}.warm_total_ms", "max_value": 10000.0}
                for i in range(20)
            ],
        }
        base_seq = [98.0, 99.0, 100.0, 101.0, 102.0]
        recs = [
            _make_record(
                sha_idx=r_idx + 1,
                unix_ts=1700000000 + r_idx * 60,
                metrics={
                    f"verify.unit_{m_i:02d}.warm_total_ms": base_seq[r_idx]
                    for m_i in range(20)
                },
            )
            for r_idx in range(5)
        ]
        # Commit 6: unit_00 jumps to z ~ 2.15 (rel_delta 0.032 -> p ~ 0.016),
        # which exceeds spike_z=1.8 and would pass m=1 (0.05) but fails m=20
        # (0.0025).
        mild_metrics = {f"verify.unit_{m_i:02d}.warm_total_ms": 100.0 for m_i in range(20)}
        mild_metrics["verify.unit_00.warm_total_ms"] = 103.2
        rep_mild = perf_tracking.analyze_history(
            recs
            + [
                _make_record(
                    sha_idx=6, unix_ts=1700000600, metrics=mild_metrics
                )
            ],
            budgets_cfg=cfg,
        )
        self.assertEqual(
            [
                a
                for a in rep_mild["anomalies"]
                if a["metric"] == "verify.unit_00.warm_total_ms"
            ],
            [],
        )

        # Commit 6 extreme: unit_00 jumps to 120.0 (z >> 4.5, p << 0.0025)
        # and passes BH-FDR even with m=20.
        ext_metrics = {f"verify.unit_{m_i:02d}.warm_total_ms": 100.0 for m_i in range(20)}
        ext_metrics["verify.unit_00.warm_total_ms"] = 120.0
        rep_ext = perf_tracking.analyze_history(
            recs
            + [
                _make_record(
                    sha_idx=7, unix_ts=1700000700, metrics=ext_metrics
                )
            ],
            budgets_cfg=cfg,
        )
        self.assertEqual(
            len(
                [
                    a
                    for a in rep_ext["anomalies"]
                    if a["metric"] == "verify.unit_00.warm_total_ms"
                ]
            ),
            1,
        )

    def test_ratcheted_exemptions_legacy_waivers_and_bundled_olean_alignment(self):
        cfg = perf_tracking.load_budgets(
            Path(__file__).resolve().parent.parent / "perf_budgets_v2.json"
        )
        # Exempted private .olean module skips wildcard 6 MiB ceiling and obeys
        # its Band-2 ratchet cap.
        exempt_id = "artifact_size.module.anneal_mirwp_v2memory.olean_private_bytes"
        self.assertEqual(
            perf_tracking.budget_bounds_for_metric(cfg, exempt_id), (None, None)
        )
        ok_exempt = _make_record(metrics={exempt_id: 20_000_000})
        self.assertEqual(perf_tracking.evaluate_budgets(ok_exempt, cfg), [])

        bad_exempt = _make_record(metrics={exempt_id: 40_000_000})
        v_exempt = perf_tracking.evaluate_budgets(bad_exempt, cfg)
        self.assertEqual(len(v_exempt), 1)
        self.assertEqual(v_exempt[0]["kind"], "ratchet_cap")

        # Non-exempted module still hits Band-1 max_value ceiling (6 MiB).
        reg_priv = "artifact_size.module.anneal_mirwp.olean_private_bytes"
        self.assertEqual(
            perf_tracking.budget_bounds_for_metric(cfg, reg_priv), (None, 6291456.0)
        )
        v_reg = perf_tracking.evaluate_budgets(
            _make_record(metrics={reg_priv: 7_000_000}), cfg
        )
        self.assertEqual(len(v_reg), 1)
        self.assertEqual(v_reg[0]["kind"], "max_value")

        # Grandfathered public evaluator retains its 3 MiB override.
        self.assertEqual(
            perf_tracking.budget_bounds_for_metric(
                cfg, "artifact_size.module.anneal_elfx86_prefixdecode.olean_bytes"
            ),
            (None, 3145728.0),
        )

        # Waived zerocopy units skip the max_rec_depth_opt ceiling; others fail.
        waived_id = "zerocopy_proofs.10_slice_methods.max_rec_depth_opt"
        self.assertEqual(
            perf_tracking.budget_bounds_for_metric(cfg, waived_id), (None, None)
        )
        self.assertEqual(
            perf_tracking.evaluate_budgets(_make_record(metrics={waived_id: 800}), cfg),
            [],
        )
        unwaived_id = "zerocopy_proofs.18_must_use.max_rec_depth_opt"
        self.assertEqual(
            perf_tracking.budget_bounds_for_metric(cfg, unwaived_id), (None, 512.0)
        )
        v_unwaived = perf_tracking.evaluate_budgets(
            _make_record(metrics={unwaived_id: 800}), cfg
        )
        self.assertEqual(len(v_unwaived), 1)
        self.assertEqual(v_unwaived[0]["kind"], "max_value")

        # Bundled toolchain totals align with transitional 250 MiB ceiling and
        # public total retains strict 64 MiB ceiling.
        ok_bundled = _make_record(
            metrics={
                "artifact_size.bundled_olean.total_bytes": 150_000_000,
                "artifact_size.bundled_toolchain_raw.total_bytes": 150_000_000,
                "artifact_size.bundled_olean_public.total_bytes": 45_000_000,
                "artifact_size.bundled_olean.anneal_public_bytes": 16_000_000,
            }
        )
        self.assertEqual(perf_tracking.evaluate_budgets(ok_bundled, cfg), [])

        bad_pub = _make_record(
            metrics={
                "artifact_size.bundled_olean_public.total_bytes": 70_000_000,
                "artifact_size.bundled_toolchain_raw.total_bytes": 225_000_000,
            }
        )
        v_pub = perf_tracking.evaluate_budgets(bad_pub, cfg)
        self.assertEqual(
            {(v["metric"], v["kind"]) for v in v_pub},
            {
                ("artifact_size.bundled_olean_public.total_bytes", "max_value"),
                ("artifact_size.bundled_toolchain_raw.total_bytes", "ratchet_cap"),
            },
        )


def rep_step_hw(recs: list[dict]) -> list[dict]:
    return perf_tracking.analyze_history(recs)["anomalies"]
