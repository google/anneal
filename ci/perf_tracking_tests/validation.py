# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Record validation tests for `perf_tracking.py`."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import tempfile

import perf_tracking
from perf_tracking_tests.support import _make_record


class ValidationCases:
    def test_valid_record_passes(self):
        rec = _make_record()
        self.assertEqual(perf_tracking.validate_record(rec), rec)

    def test_rejects_unknown_top_level_key(self):
        rec = _make_record()
        rec["extra"] = 1
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.validate_record(rec)

    def test_rejects_unsupported_schema(self):
        rec = _make_record()
        rec["schema"] = "anneal-perf-record/v99"
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.validate_record(rec)

    def test_rejects_bool_metric_value(self):
        rec = _make_record()
        rec["metrics"]["verify.scalar.cold_prebuilt_total_ms"] = True
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.validate_record(rec)

    def test_rejects_nan_inf_and_negative_metrics(self):
        for bad in (float("nan"), float("inf"), float("-inf"), -1.0, -5):
            rec = _make_record()
            rec["metrics"]["verify.scalar.cold_prebuilt_total_ms"] = bad
            with self.subTest(bad=bad):
                with self.assertRaises(perf_tracking.ValidationError):
                    perf_tracking.validate_record(rec)

    def test_rejects_invalid_commit_sha(self):
        for bad_sha in ("abc123", "A" * 40, "z" * 40, 123):
            rec = _make_record()
            rec["commit"]["sha"] = bad_sha
            with self.subTest(bad_sha=bad_sha):
                with self.assertRaises(perf_tracking.ValidationError):
                    perf_tracking.validate_record(rec)

    def test_rejects_invalid_metric_ids(self):
        for bad_id in (
            "verify.scalar",
            "Verify.scalar.total_ms",
            "unknown.scalar.total_ms",
            "verify.scalar.bad space",
        ):
            rec = _make_record(metrics={bad_id: 1.0})
            with self.subTest(bad_id=bad_id):
                with self.assertRaises(perf_tracking.ValidationError):
                    perf_tracking.validate_record(rec)

    def test_rejects_symlink_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            real = root / "real.json"
            real.write_text(json.dumps(_make_record()), encoding="utf-8")
            link = root / "link.json"
            link.symlink_to(real)
            with self.assertRaises(perf_tracking.ValidationError):
                perf_tracking.load_record(link)
            with self.assertRaises(perf_tracking.ValidationError):
                perf_tracking.append_record(link, _make_record())

    def test_load_budgets_rejects_invalid_regression_rule_fields(self):
        base = {
            "schema": perf_tracking.BUDGETS_SCHEMA,
            "budgets": [],
        }
        bad_rules = [
            {
                "metric": "zerocopy_proofs.suite.t_proof_ms_per_fn",
                "max_regression_vs_trailing_median": -0.1,
            },
            {
                "metric": "zerocopy_proofs.suite.t_proof_ms_per_fn",
                "max_regression_vs_trailing_median": True,
            },
            {
                "metric": "zerocopy_proofs.suite.t_proof_ms_per_fn",
                "max_regression_vs_trailing_median": 0.15,
                "window": 0,
            },
            {
                "metric": "zerocopy_proofs.suite.t_proof_ms_per_fn",
                "max_regression_vs_trailing_median": 0.15,
                "min_history": 0,
            },
            {
                "metric": "zerocopy_proofs.suite.t_proof_ms_per_fn",
                "max_regression_vs_trailing_median": 0.15,
                "min_count_metric": "zerocopy_proofs.suite.verified_functions_count",
            },
            {
                "metric": "zerocopy_proofs.suite.t_proof_ms_per_fn",
                "max_regression_vs_trailing_median": 0.15,
                "min_count_metric": "bad_id",
                "min_count_value": 20,
            },
        ]
        with tempfile.TemporaryDirectory() as tmp:
            for idx, rule in enumerate(bad_rules):
                p = Path(tmp) / f"bad_{idx}.json"
                p.write_text(
                    json.dumps(dict(base, budgets=[rule])),
                    encoding="utf-8",
                )
                with self.subTest(rule=rule):
                    with self.assertRaises(perf_tracking.ValidationError):
                        perf_tracking.load_budgets(p)

    def test_proof_units_and_semantics_detail_fail_closed(self):
        pt, ve = perf_tracking, perf_tracking.ValidationError
        root = Path(__file__).resolve().parents[2]
        cm = {
            "sha": "a" * 40,
            "short_sha": "a" * 12,
            "timestamp": "2026-12-01T00:00:00Z",
            "unix_ts": 1796083200,
            "subject": "Test",
            "branch": "feat/perf",
        }
        bu = {
            "verified": True,
            "manifest_valid": True,
            "specification": "S",
            "theorem": "P",
            "axioms": ["propext"],
            "sorry_count": 0,
            "spec_loc": 10,
            "proof_loc": 20,
            "dsimp_count": 0,
            "rfl_count": 2,
            "verified_fn_count": 1,
            "census_entry_count": 1,
            "peak_rss_kib": 1024,
            "verify_wall_ms": 50,
            "olean_bytes": 128,
            "model_manifest_sha256": "a" * 64,
        }
        units = [
            {**bu, "unit_id": "scalar", "unit_role": "anneal_builtin"},
            {
                **bu,
                "unit_id": "01_demo",
                "unit_role": "downstream_canary",
                "olean_bytes": None,
                "model_manifest_sha256": "",
                "dsimp_count": 1,
                "rfl_count": 3,
            },
        ]
        pu = pt.build_proof_units_payload(
            unit_entries=units,
            commit_meta=cm,
            repo="google/anneal",
            evaluated_at_utc="2026-12-01T01:00:00Z",
        )
        self.assertEqual(pu["units"][0]["unit_role"], "anneal_builtin")

        def check_muts(fn, base, muts):
            for keys, val in muts:
                cur = bad = json.loads(json.dumps(base))
                for k in keys[:-1]:
                    cur = cur[k]
                if val == "DUP":
                    cur.append(dict(cur[0]))
                else:
                    cur.__setitem__(keys[-1], val)
                self.assertRaises(ve, fn, bad)

        u0 = ("units", 0)
        check_muts(
            pt.validate_proof_units,
            pu,
            (
                (("schema",), "b/v1"),
                (("extra",), 1),
                (("units", None), "DUP"),
                (("repo",), "../.."),
                (("repo",), "google/.."),
                (("repo",), "g/a\n"),
                (("branch",), "a/../b"),
                (("branch",), "main\n"),
                (("commit_sha",), "a" * 40 + "\n"),
                (u0 + ("unit_id",), "s\n"),
                (("evaluated_at_utc",), "2026-12-01T01:00:00Z\n"),
                (u0 + ("unit_role",), "c"),
                (("evaluated_at_utc",), "2026-02-30T00:00:00Z"),
                (u0 + ("verified",), 1),
                (u0 + ("sorry_count",), 1),
                (u0 + ("manifest_valid",), False),
                (u0 + ("repo",), "o/r"),
                (u0 + ("commit_sha",), "b" * 40),
                (u0 + ("axioms",), ["bad"]),
                (u0 + ("theorem",), ""),
                (u0 + ("specification",), ""),
                (u0 + ("model_manifest_sha256",), "not-sha256"),
                (u0 + ("evaluated_at_utc",), "2026-12-01T02:00:00Z"),
            ),
        )
        self.assertRaises(
            ve, pt.main, ["collect", "--evaluated-at-utc", "2026-99-99T00:00:00Z"]
        )
        mk_sd = lambda br, ev="2026-12-01T01:00:00Z": pt.build_semantics_detail_row(
            anneal_root=root,
            commit_meta={**cm, "branch": br},
            repo="google/anneal",
            profile="linux-x86_64",
            evaluated_at_utc=ev,
            unit_entries=units,
            measured_categories=["verify", "zerocopy_proofs"],
        )
        row, row_main = mk_sd("feat/perf"), mk_sd("main")
        pin_n = len(
            json.loads(
                (root / "vendor/lean-miri/UPSTREAM_PIN.json").read_text("utf-8")
            )["patched_files"]
        )
        self.assertEqual(
            (
                row["assurance_tier"],
                row["detail"]["upstream_pin_patch_count"],
                row["detail"]["measured_proof_units"]["lean_export_included_in_collect"],
            ),
            ("alpha_unaudited", pin_n, False),
        )
        pm, mpu = ("detail", "prototype_meta"), ("detail", "measured_proof_units")
        check_muts(
            pt.validate_semantics_detail,
            row,
            (
                (("detail", "schema"), "b/v1"),
                (("unknown_k",), 1),
                (("assurance_tier",), "vetted"),
                (("overall_status",), "CUSTOM"),
                (("overall_status",), "UNVERIFIED"),
                (("measured_categories",), ["verify", "verify"]),
                (("source_url",), "javascript:alert(1)"),
                (("branch",), "main"),
                (("order_key",), 1),
                (("detail", "stability_channel"), "stable"),
                (("detail", "trusted_tree_sha256"), "x"),
                (pm + ("is_prototype",), False),
                (pm + ("stamp",), ""),
                (mpu + ("verified_count",), 0),
                (mpu + ("total_count",), 99),
            ),
        )
        with tempfile.TemporaryDirectory() as tmp:
            td = Path(tmp)
            jp, pp, ud, xd = td / "sd.jsonl", td / "pu.json", td / "u", td / "ext"
            t0, t5 = "2026-12-01T01:00:00Z", "2026-12-01T01:00:00.5Z"
            m = lambda br, ts, ev: pt.build_proof_units_payload(
                unit_entries=units,
                commit_meta={**cm, "branch": br, "unix_ts": ts},
                repo="google/anneal",
                evaluated_at_utc=ev,
            )
            m1, m2 = m("main", 10, t0), m("main", 10, t5)
            self.assertFalse(
                pt.write_proof_units(pp, pu, main_only=True) != pu or pp.exists()
            )
            self.assertEqual(pt.write_proof_units(pp, pu)["branch"], "feat/perf")
            self.assertEqual(
                pt.write_proof_units(pp, m1)["evaluated_at_utc"], t0
            )
            for pay in (m2, pu, m("main", 9, "2026-12-02T00:00:00Z"), m1):
                self.assertEqual(
                    pt.write_proof_units(pp, pay)["evaluated_at_utc"], t5
                )
            for r in (row_main, row, mk_sd("feat/perf", "2026-12-01T12:00:00Z")):
                pt.append_semantics_detail(jp, r)
            snap = jp.read_text(encoding="utf-8")
            pt.append_semantics_detail(jp, row_main)
            ld = pt.load_semantics_detail_jsonl(jp)
            self.assertEqual(
                (jp.read_text("utf-8"), len(ld), ld[1]["evaluated_at_utc"]),
                (snap, 2, "2026-12-01T12:00:00Z"),
            )
            (td / "dup.json").write_text('{"a":1,"a":2}', "utf-8")
            self.assertRaises(ve, pt.load_proof_units, td / "dup.json")
            for fn, lnk, pay in (
                (pt.write_proof_units, td / "lp.json", pu),
                (pt.append_semantics_detail, td / "ls.jsonl", row),
            ):
                lnk.symlink_to(jp)
                self.assertRaises(ve, fn, lnk, pay)
            for d in (ud / "real", xd, ud / "zc_par"):
                d.mkdir(parents=True)
            (ud / "real/Proof.lean").write_text("by rfl\n", "utf-8")
            self.assertEqual(
                pt._unit_source_stats(ud, {"proof": {"source_root": "real"}}),
                (0, 1, 0, 1),
            )
            (ud / "sub").symlink_to(xd)
            (ud / "zc_par/zerocopy").symlink_to(xd)
            for zr in (ud / "sub", ud / "zc_par"):
                self.assertRaises(ve, pt._resolve_zerocopy_dirs, zr, ud)
            bsub = {
                "proof": {
                    "source_root": "sub",
                    "sources": [{"role": "proof", "path": "P"}],
                }
            }
            for br in ({"proof": {"source_root": ".."}}, bsub):
                self.assertRaises(ve, pt._unit_source_stats, ud, br)
            sv = "selected_unit_verified"
            ms = pt.SubprocessMeasurement(0, "", "", 1, 1024, "time")
            au = {
                "replay": True,
                "exactType": True,
                "sorryDeclarations": [],
                "checkedAlternateProofs": 0,
            }
            for st, ma, exp in (
                ("proof_failed", {}, (False, True)),
                (sv, {"replay": False}, (False, False)),
                (sv, {"checkedAlternateProofs": 1}, (False, False)),
                (sv, {"checkedAlternateProofs": None}, (False, False)),
            ):
                ent = pt._extract_proof_unit_entry(
                    unit_id="u",
                    unit_role="anneal_builtin",
                    unit_dir=ud,
                    meas=ms,
                    receipt={"status": st, "audit": {**au, **ma}},
                )
                got = (
                    ent["verified"],
                    ent["manifest_valid"],
                    ent["specification"],
                    ent["theorem"],
                )
                self.assertEqual(got, (*exp, "", ""))
            (ud / "request.json").symlink_to(xd / "req.json")
            self.assertRaises(ve, pt._unit_source_stats, ud)

    def test_trusted_tree_sha256_pin_and_symlinks(self):
        pt, ve = perf_tracking, perf_tracking.ValidationError
        ct = pt.compute_trusted_tree_sha256
        with tempfile.TemporaryDirectory() as tmp:
            r = Path(tmp)
            self.assertRaises(ve, pt.read_vendor_patch_count, r)
            for sub in (
                "vendor/lean-miri",
                "trusted/a",
                "trusted/target",
                "trusted/.lake",
            ):
                (r / sub).mkdir(parents=True)
            (r / "vendor/lean-miri/UPSTREAM_PIN.json").write_bytes(b"[]")
            self.assertRaises(ve, pt.read_vendor_patch_count, r)
            self.assertRaises(ve, ct, r)
            for p in ("trusted/target/i", "trusted/.lake/i"):
                (r / p).write_bytes(b"a")
            (r / "trusted/a/f.rs").write_bytes(b"fn x() {}")
            h1 = ct(r)
            for p in ("trusted/target/i", "trusted/.lake/i"):
                (r / p).write_bytes(b"b")
            self.assertEqual(ct(r), h1)
            (r / "trusted/a/link").symlink_to(r / "trusted/a/f.rs")
            self.assertRaises(ve, ct, r)
            for cmd in (
                ["init", "-q", str(r)],
                ["-C", str(r), "add", "trusted/a/link"],
            ):
                subprocess.run(["git", *cmd], check=True)
                self.assertRaises(ve, ct, r)
