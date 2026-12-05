# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for the zero-CDN sharded SPA in `render_perf_dashboard.py`."""

from __future__ import annotations

import gzip
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile
import unittest

import perf_tracking
import render_perf_dashboard


def _record(
    sha_idx: int,
    unix_ts: int,
    *,
    subject: str = "Update",
    metrics: dict[str, float | int] | None = None,
) -> dict:
    sha = f"{sha_idx:040x}"
    return {
        "schema": perf_tracking.RECORD_SCHEMA,
        "commit": {
            "sha": sha,
            "short_sha": sha[:12],
            "timestamp": "2026-11-23T06:00:00Z",
            "unix_ts": unix_ts,
            "subject": subject,
            "branch": "main",
        },
        "environment": {
            "profile": "github-ubuntu-24.04-x86_64",
            "os": "Linux",
            "arch": "x86_64",
            "cpu_model": "AMD EPYC 7763 64-Core Processor",
            "vcpu_count": 4,
            "ram_total_kib": 16374212,
            "lean_version": "4.34.1",
            "rustc_version": "rustc 1.98.0-nightly",
        },
        "sampling": {
            "verify_repeats": 3,
            "aggregation": "median",
            "rss_method": "usr_bin_time",
        },
        "metrics": metrics
        if metrics is not None
        else {
            "verify.scalar.cold_prebuilt_total_ms": 10000.0 + sha_idx,
            "artifact_size.bundled_olean.total_bytes": 12000000 + sha_idx,
        },
    }


class RenderPerfDashboardTests(unittest.TestCase):
    def test_pythonhashseed_byte_determinism_and_no_legacy_bundle(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            jsonl = root / "records.jsonl"
            for i in range(1, 6):
                perf_tracking.append_record(jsonl, _record(i, 1795400000 + i * 60))

            out_a = root / "out_a"
            out_b = root / "out_b"
            script = Path(__file__).resolve().parent / "render_perf_dashboard.py"
            budgets = Path(__file__).resolve().parent / "perf_budgets.json"

            for seed, out_dir in (("1", out_a), ("987654321", out_b)):
                env = os.environ.copy()
                env["PYTHONHASHSEED"] = seed
                subprocess.run(
                    [
                        sys.executable,
                        "-B",
                        str(script),
                        "--records",
                        str(jsonl),
                        "--budgets",
                        str(budgets),
                        "--output-dir",
                        str(out_dir),
                    ],
                    env=env,
                    check=True,
                )

            prof = "github-ubuntu-24.04-x86_64"
            for rel in (
                "index.html",
                "app.js",
                "style.css",
                "manifest.json",
                "metric-index.json",
                "latest.json",
                f"profiles/{prof}/commits.json",
                f"profiles/{prof}/summary.json",
            ):
                self.assertEqual(
                    (out_a / rel).read_bytes(),
                    (out_b / rel).read_bytes(),
                    rel,
                )
            self.assertFalse((out_a / "data.json").exists())
            html_a = (out_a / "index.html").read_text(encoding="utf-8")
            self.assertNotIn("anneal-perf-inline-data", html_a)
            self.assertIn("./app.js", html_a)
            self.assertIn("./style.css", html_a)
            self.assertNotIn("/bench/anneal", html_a)

            shell_gz = sum(
                len(gzip.compress((out_a / f).read_bytes(), 6))
                for f in ("index.html", "app.js", "style.css")
            )
            self.assertLess(shell_gz, 22 * 1024)

    def test_sparse_null_series_alignment_and_windowing(self):
        recs = [
            _record(1, 100, metrics={"verify.scalar.cold_prebuilt_total_ms": 10.0}),
            _record(2, 200, metrics={"artifact_size.bin.cargo_anneal_bytes": 2048}),
            _record(
                3,
                300,
                metrics={
                    "verify.scalar.cold_prebuilt_total_ms": 12.0,
                    "artifact_size.bin.cargo_anneal_bytes": 4096,
                },
            ),
        ]
        bundle = render_perf_dashboard.build_dashboard_bundle(recs, max_commits=3)
        self.assertEqual(len(bundle["commits"]), 3)
        self.assertEqual(
            bundle["series"]["verify.scalar.cold_prebuilt_total_ms"],
            [10.0, None, 12.0],
        )
        self.assertEqual(
            bundle["series"]["artifact_size.bin.cargo_anneal_bytes"],
            [None, 2048, 4096],
        )

        sliced = render_perf_dashboard.build_dashboard_bundle(recs, max_commits=2)
        self.assertEqual(len(sliced["commits"]), 2)
        self.assertEqual(
            sliced["series"]["verify.scalar.cold_prebuilt_total_ms"],
            [None, 12.0],
        )

    def test_inline_script_breakout_and_xss_free_dom_rendering(self):
        evil_subject = 'Fix </script><script>alert("xss")</script> & \u2028\u2029'
        encoded = render_perf_dashboard.serialize_inline_json({"s": evil_subject})
        self.assertNotIn("</script>", encoded.lower())
        self.assertNotIn("<", encoded)
        self.assertNotIn(">", encoded)
        self.assertNotIn("&", encoded)
        self.assertNotIn("\u2028", encoded)
        self.assertNotIn("\u2029", encoded)
        self.assertEqual(json.loads(encoded)["s"], evil_subject)

        # Ensure SPA script never injects markup via innerHTML.
        self.assertNotIn("innerHTML", render_perf_dashboard.render_spa_app_js())

    def test_default_repo_url_targets_google_anneal(self):
        self.assertEqual(
            render_perf_dashboard.DEFAULT_REPO_URL,
            "https://github.com/google/anneal",
        )
        bundle = render_perf_dashboard.build_dashboard_bundle([])
        self.assertEqual(bundle["repo_url"], "https://github.com/google/anneal")

    def test_rejects_bad_repo_urls(self):
        for bad_url in (
            "javascript:alert(1)",
            "http://github.com/google/zerocopy",
            "https://evil.example/google/zerocopy",
            "https://github.com/google/zerocopy/blob/main",
            "https://github.com/google",
            "https://github.com/./zerocopy",
            "https://github.com/google/.",
            "https://github.com/../zerocopy",
            "https://github.com/google/..",
        ):
            with self.subTest(bad_url=bad_url):
                with self.assertRaises(perf_tracking.ValidationError):
                    render_perf_dashboard.build_dashboard_bundle(
                        [], repo_url=bad_url
                    )

    def test_explicit_missing_or_symlink_budgets_fails_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            jsonl = root / "records.jsonl"
            perf_tracking.append_record(jsonl, _record(1, 100))
            out_dir = root / "dash"
            missing = root / "missing_budgets.json"
            with self.assertRaises(perf_tracking.ValidationError):
                render_perf_dashboard.main(
                    [
                        "--records",
                        str(jsonl),
                        "--budgets",
                        str(missing),
                        "--output-dir",
                        str(out_dir),
                    ]
                )
            real_budgets = Path(__file__).resolve().parent / "perf_budgets.json"
            symlink_budgets = root / "link_budgets.json"
            symlink_budgets.symlink_to(real_budgets)
            with self.assertRaises(perf_tracking.ValidationError):
                render_perf_dashboard.main(
                    [
                        "--records",
                        str(jsonl),
                        "--budgets",
                        str(symlink_budgets),
                        "--output-dir",
                        str(out_dir),
                    ]
                )

    def test_zero_external_http_asset_references_and_clean_subpaths(self):
        html = render_perf_dashboard.render_spa_html()
        css = render_perf_dashboard.render_spa_style_css()
        js = render_perf_dashboard.render_spa_app_js()

        no_html_comments = re.sub(r"<!--.*?-->", "", html, flags=re.DOTALL)
        no_c_comments = re.sub(r"/\*.*?\*/", "", css + "\n" + js, flags=re.DOTALL)
        for text in (no_html_comments, no_c_comments):
            self.assertNotRegex(text, r"https?://")
            self.assertNotIn("/bench/anneal", text)

    def test_cotenancy_preserves_existing_sibling_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sibling_dir = root / "external"
            sibling_dir.mkdir()
            root_index = sibling_dir / "index.html"
            root_data = sibling_dir / "data.js"
            root_index.write_text("<html>Sibling Index</html>\n", encoding="utf-8")
            root_data.write_text("window.SIBLING_DATA = {};\n", encoding="utf-8")

            jsonl = root / "anneal/records.jsonl"
            perf_tracking.append_record(jsonl, _record(1, 100))
            budgets = Path(__file__).resolve().parent / "perf_budgets.json"

            dash_out = root / "dashboard"
            render_perf_dashboard.write_dashboard(
                records_jsonl=jsonl,
                output_dir=dash_out,
                budgets_path=budgets,
            )

            self.assertEqual(
                root_index.read_text(encoding="utf-8"),
                "<html>Sibling Index</html>\n",
            )
            self.assertEqual(
                root_data.read_text(encoding="utf-8"),
                "window.SIBLING_DATA = {};\n",
            )
            self.assertTrue((dash_out / "index.html").is_file())
            self.assertTrue((dash_out / "app.js").is_file())
            self.assertTrue((dash_out / "style.css").is_file())
            self.assertTrue((dash_out / "manifest.json").is_file())
            self.assertFalse((dash_out / "data.json").exists())

    def test_phase0_metrics_ratchet_and_formatters(self):
        budgets = perf_tracking.load_budgets(
            Path(__file__).resolve().parent / "perf_budgets.json"
        )
        recs = [
            _record(
                i,
                1000 + i * 60,
                metrics={
                    "verify.scalar.f1_total_ms": 15000.0,
                    "verify.scalar.t_incr_ms": 14800.0,
                    "zerocopy_proofs.suite.t_batch_ms_per_fn": 1200.0,
                    "zerocopy_proofs.suite.t_proof_ms_per_fn": (
                        1000.0 if i < 6 else 1200.0
                    ),
                    "zerocopy_proofs.suite.t_incr_ms": 22000.0,
                    "zerocopy_proofs.suite.verified_functions_count": 25,
                    "zerocopy_proofs.suite.verified_units_count": 19,
                    "zerocopy_proofs.suite.audit_con_ron_ms": 4000.0,
                    "zerocopy_proofs.suite.proof_to_rust_ratio": 3.1,
                    "zerocopy_proofs.suite.spec_to_rust_ratio": 0.9,
                    "artifact_size.module.anneal_mirwp_v2memory.olean_private_bytes": 35000000,
                },
            )
            for i in range(1, 7)
        ]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            jsonl = root / "records.jsonl"
            for r in recs:
                perf_tracking.append_record(jsonl, r)
            dash = root / "dash"
            render_perf_dashboard.write_dashboard(
                records_jsonl=jsonl,
                output_dir=dash,
                budgets_path=Path(__file__).resolve().parent / "perf_budgets.json",
            )
            prof = recs[-1]["environment"]["profile"]
            summary = json.loads((dash / "profiles" / prof / "summary.json").read_text())
            self.assertTrue(
                any(
                    v["metric"] == "zerocopy_proofs.suite.t_proof_ms_per_fn"
                    for v in summary["latest_budget_violations"]
                )
            )
            th_kpi = summary["subsystem_kpis"]["mir_theory_auto"]
            self.assertIsNotNone(th_kpi["debt_ratchets"])
            self.assertGreaterEqual(th_kpi["debt_ratchets"]["count"], 1)

        js = render_perf_dashboard.render_spa_app_js()
        self.assertIn('if (unit === "ms/fn")', js)
        self.assertIn('if (unit === "x" || unit === "ratio")', js)
        self.assertIn('if (unit === "instructions")', js)
        self.assertIn('if (unit === "heartbeats")', js)
        self.assertIn("sIdx.metric_groups", js)
        self.assertIn("pc.loadedFeedItems", js)
        self.assertIn("isHigherBetter", js)
        self.assertIn("hvRow.budget_min", js)
        self.assertIn("activeSuitesMap()", js)
        self.assertIn("pc.metricIndex", js)
        self.assertIn("hvRow.deterministic", js)
        self.assertIn("cp.sku === activeSku", js)
        self.assertIn("primarySeries[sm]", js)
        self.assertIn("var hasGrp = (sIdx.groups || []).some", js)
        self.assertIn("bm.min !== undefined", js)
        self.assertIn("sIdxC.inline_recent200", js)
        self.assertIn("sIdxC.inline_descriptors", js)
        # Overview loads only head-vs-baseline; primary-recent200 stays lazy.
        refresh_body = js[js.index("function refreshActiveView()"):]
        refresh_body = refresh_body[: refresh_body.index("function renderSearchDropdown")]
        self.assertIn("loadHeadVsBaseline(prof).catch", refresh_body)
        self.assertEqual(refresh_body.count("loadCompareData(prof)"), 1)
        # Rolling baseline is used only when Head is HEAD.
        self.assertNotIn("(hvRow ? hvRow.base : null)", js)
        # Retry re-fetches the manifest without re-binding listeners.
        self.assertIn("showError(String(err), loadManifest)", js)
        self.assertNotIn("showError(String(err), boot)", js)
        boot_body = js[js.index("function boot()"):]
        self.assertEqual(boot_body.count("bindEvents()"), 1)
        # Metric clicks repaint `.selected` row state.
        self.assertIn("renderDetailChart(bundle);\n          paint();", js)
        self.assertIn('">= " + formatValue(bm.min, d.unit)', js)
        self.assertNotIn("#" + "889", js)
        # SPA race & navigation guards.
        jump_body = js[js.index("function jumpToMetric(") : js.index("function renderSpotlight()")]
        self.assertIn('state.stack = "";', jump_body)
        self.assertIn('state.q = "";', jump_body)
        self.assertIn("state.profile !== prof", jump_body)
        self.assertIn("clearIncompatibleFiltersForDesc", jump_body)
        self.assertIn("rowStats.observed_short", js)
        self.assertIn("hvbRow.observed_short", js)
        self.assertIn("function safeDecode(", js)
        self.assertIn("function lastObsAtOrBefore(", js)
        self.assertIn("var slotW = plotW / Math.max(1, count);", js)
        self.assertIn("var hasFinalizedCp =", js)
        self.assertIn("bm.ratchet + 1e-12", js)
        self.assertIn("hvRow.ratchet_cap + 1e-12", js)
        self.assertIn("var gen = ++_refreshGen;", refresh_body)
        self.assertIn("if (gen !== _refreshGen) return;", refresh_body)
        self.assertIn("pc.feedLoading = true;", js)
        self.assertIn("if (state.profile !== reqProf) return;", js)
        self.assertIn("ctx.rect(pad.left, pad.top, plotW, plotH);", js)
        self.assertIn("ctx.clip();", js)
        self.assertIn("if (med >= 0) loBand = Math.max(0, loBand);", js)
        self.assertIn('if (!ids.length) {\n      state.metric = "";', js)
        self.assertIn("canvas.onmousemove = null;", js)
        self.assertIn('if (state.profile === reqProf && state.view === "compare")', js)
        self.assertIn("var runStart = bIdx;", js)

    def test_empty_records_write_empty_state_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            jsonl = root / "records.jsonl"
            jsonl.write_text("", encoding="utf-8")
            dash = root / "dash"
            render_perf_dashboard.write_dashboard(
                records_jsonl=jsonl, output_dir=dash, budgets_path=None
            )
            manifest_p = dash / "manifest.json"
            manifest = json.loads(manifest_p.read_text(encoding="utf-8"))
            self.assertEqual(manifest["profiles"], [])
            self.assertEqual(manifest["zone"], "z2-public")
            self.assertEqual(stat.S_IMODE(manifest_p.stat().st_mode), 0o644)
            self.assertEqual(
                stat.S_IMODE((dash / "index.html").stat().st_mode), 0o644
            )
            self.assertTrue((dash / "index.html").is_file())
            self.assertTrue((dash / "app.js").is_file())

    def test_write_dashboard_slices_max_commits_per_profile_and_sets_0644(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            jsonl = root / "records.jsonl"
            # One early darwin record followed by 4 linux records; with
            # max_commits=2, darwin must still be retained alongside the 2
            # latest linux records.
            r_mac = _record(1, 1795416000)
            r_mac["environment"]["profile"] = "macos-arm64"
            perf_tracking.append_record(jsonl, r_mac)
            for i in range(2, 6):
                perf_tracking.append_record(jsonl, _record(i, 1795416000 + i * 60))
            dash = root / "dash"
            render_perf_dashboard.write_dashboard(
                records_jsonl=jsonl,
                output_dir=dash,
                budgets_path=None,
                max_commits=2,
            )
            manifest = json.loads(
                (dash / "manifest.json").read_text(encoding="utf-8")
            )
            self.assertEqual(
                sorted(manifest["profiles"]),
                ["github-ubuntu-24.04-x86_64", "macos-arm64"],
            )
            linux_commits = json.loads(
                (
                    dash / "profiles" / "github-ubuntu-24.04-x86_64" / "commits.json"
                ).read_text(encoding="utf-8")
            )
            mac_commits = json.loads(
                (dash / "profiles" / "macos-arm64" / "commits.json").read_text(
                    encoding="utf-8"
                )
            )
            self.assertEqual(len(linux_commits["sha"]), 2)
            self.assertEqual(len(mac_commits["sha"]), 1)
            for p in (
                dash / "manifest.json",
                dash / "profiles" / "github-ubuntu-24.04-x86_64" / "commits.json",
                dash / "profiles" / "macos-arm64" / "summary.json",
            ):
                self.assertEqual(stat.S_IMODE(p.stat().st_mode), 0o644, str(p))


if __name__ == "__main__":
    unittest.main()
