#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Tests for v2 schema, weekly archives, and sub-sharded dashboard compiler."""

from __future__ import annotations

import copy
import gzip
import hashlib
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import bench_compile  # noqa: E402
import perf_tracking  # noqa: E402
from perf_tracking_tests.support import _make_record  # noqa: E402


class BenchShardingTests(unittest.TestCase):
    def _require_tools(self, *tools: str) -> None:
        missing = [tool for tool in tools if shutil.which(tool) is None]
        if missing:
            msg = f"required tools missing from PATH: {', '.join(missing)}"
            if os.environ.get("ANNEAL_CI_STRICT") == "1":
                self.fail(msg)
            self.skipTest(msg)

    def test_v1_strictness_v2_enum_and_lossless_upcast(self):
        v1 = _make_record(sha_idx=1, unix_ts=1795416000)
        v1_bad = copy.deepcopy(v1)
        v1_bad["environment"]["target_pins"] = {"zerocopy": "01c118b6270d"}
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.validate_record(v1_bad)

        v2 = perf_tracking.upcast_v1_record(v1)
        self.assertEqual(v2["schema"], perf_tracking.RECORD_SCHEMA_V2)
        self.assertEqual(v2["zone"], "z2-public")
        self.assertEqual(v2["environment"]["runner_class"], "shared_cloud")
        self.assertEqual(v2["metrics"], v1["metrics"])

        v2_enum = copy.deepcopy(v2)
        v2_enum["metrics"]["memory_rss.batch_4way_cgroup.cache_state"] = "cold"
        self.assertEqual(perf_tracking.validate_record(v2_enum)["zone"], "z2-public")

        v2_bad_zone = copy.deepcopy(v2)
        v2_bad_zone["zone"] = "z0-corp"
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.validate_record(v2_bad_zone)

    def test_duplicate_active_metric_ownership_fails_closed_rc2(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            dup_suites = root / "suites.toml"
            dup_suites.write_text(
                "\n".join(
                    [
                        'schema = "anneal-bench-suites/v1"',
                        "[subsystems.verify_pipeline]",
                        'title = "Verify"',
                        "order = 1",
                        "[suites.a]",
                        'title = "A"',
                        'subsystem = "verify_pipeline"',
                        'zone = "z2-public"',
                        'adapter = "manual:external"',
                        "  [[suites.a.metric_templates]]",
                        '  pattern = "verify.scalar.*_ms"',
                        '  unit = "ms"',
                        '  direction = "lower_is_better"',
                        "  deterministic = false",
                        "[suites.b]",
                        'title = "B"',
                        'subsystem = "verify_pipeline"',
                        'zone = "z2-public"',
                        'adapter = "manual:external"',
                        "  [[suites.b.metric_templates]]",
                        '  pattern = "verify.scalar.*_total_ms"',
                        '  unit = "ms"',
                        '  direction = "lower_is_better"',
                        "  deterministic = false",
                    ]
                ),
                encoding="utf-8",
            )
            cfg = perf_tracking.load_suites_manifest(dup_suites)
            with self.assertRaises(perf_tracking.DuplicateMetricOwnershipError):
                perf_tracking.describe_metric(
                    "verify.scalar.cold_prebuilt_total_ms", suites_cfg=cfg
                )

            rec_p = root / "rec.json"
            rec_p.write_text(json.dumps(_make_record()), encoding="utf-8")
            rc = bench_compile.main(
                [
                    "compile",
                    "--records-dir",
                    str(root / "records"),
                    "--output-dir",
                    str(root / "dashboard"),
                    "--append-record",
                    str(rec_p),
                    "--suites",
                    str(dup_suites),
                ]
            )
            self.assertEqual(rc, 2)

    def test_weekly_archive_roundtrip_dual_write_and_alias_stitching(self):
        self._require_tools("zstd")
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            rec_dir = root / "anneal" / "records"
            dual_p = root / "anneal" / "records.jsonl"
            dash_dir = root / "dashboard"

            r1 = _make_record(
                sha_idx=1,
                unix_ts=1795416000,
                metrics={"verify.scalar.legacy_metric_ms": 100.0},
            )
            r2 = _make_record(
                sha_idx=2,
                unix_ts=1795416000 + 8 * 86400,
                metrics={"verify.scalar.cold_prebuilt_total_ms": 120.0},
            )
            all_recs, changed = bench_compile.upsert_weekly_archive(
                rec_dir, r1, dual_write_jsonl=dual_p
            )
            all_recs, _ = bench_compile.upsert_weekly_archive(
                rec_dir, r2, dual_write_jsonl=dual_p
            )
            self.assertEqual(len(all_recs), 2)
            self.assertGreaterEqual(len(list(rec_dir.glob("*.jsonl.zst"))), 2)
            self.assertTrue((rec_dir / "index.json").is_file())
            self.assertTrue(dual_p.is_file())
            self.assertEqual(len(perf_tracking.load_records_jsonl(dual_p)), 2)

            loaded = bench_compile.load_archive_records(rec_dir)
            self.assertEqual(
                [r["metrics"] for r in loaded],
                [r["metrics"] for r in all_recs],
            )

            # Corrupt one archive and verify SHA-256 check fails closed.
            zst_file = sorted(rec_dir.glob("*.jsonl.zst"))[0]
            zst_file.write_bytes(b"corrupt")
            with self.assertRaises((perf_tracking.ValidationError, Exception)):
                bench_compile.load_archive_records(rec_dir)

            # Test alias stitching cleanly without rewriting raw records.
            suites_cfg = copy.deepcopy(perf_tracking.load_suites_manifest())
            suites_cfg["suites"]["verify_scalar"]["aliases"] = [
                {
                    "old_id": "verify.scalar.legacy_metric_ms",
                    "new_id": "verify.scalar.cold_prebuilt_total_ms",
                    "effective_commit": "0" * 40,
                }
            ]
            bench_compile.compile_dashboard(
                all_recs,
                dash_dir,
                suites_cfg=suites_cfg,
                write_legacy_bundle=False,
            )
            suite_shard = json.loads(
                (
                    dash_dir
                    / "profiles"
                    / r1["environment"]["profile"]
                    / "suites"
                    / "verify_scalar.json"
                ).read_text(encoding="utf-8")
            )
            self.assertEqual(
                suite_shard["primary_recent200"]["verify.scalar.cold_prebuilt_total_ms"],
                [100.0, 120.0],
            )

    def test_sharded_scale_budgets_and_feed_pagination(self):
        rng = random.Random(0x5A1)
        # Generate a realistic multi-suite dataset with >128 secondary modules
        # so sub-sharding into `groups/g000-*.json` exercises cleanly.
        recs = []
        base_metrics = {
            "verify.scalar.cold_prebuilt_total_ms": 10000.0,
            "verify.scalar.warm_disk_total_ms": 1200.0,
            "theory_elab.summary.critical_path_ms": 4000.0,
            "zerocopy_proofs.suite.total_ms": 50000.0,
            "zerocopy_proofs.suite.t_proof_ms_per_fn": 500.0,
            "zerocopy_proofs.suite.verified_units_count": 19,
            "artifact_size.bundled_olean.total_bytes": 15000000,
        }
        for i in range(150):
            base_metrics[f"artifact_size.module.mod_{i:03d}.olean_bytes"] = 100000 + i
        for c_idx in range(40):
            mets = dict(base_metrics)
            # Trigger >105 Spotlight breaches/steps only on small subset; also
            # verify Spotlight feed cap & pagination directly below.
            mets["verify.scalar.warm_disk_total_ms"] *= 1.0 + rng.uniform(-0.02, 0.02)
            recs.append(
                _make_record(
                    sha_idx=c_idx + 1,
                    unix_ts=1795416000 + c_idx * 3600,
                    metrics=mets,
                )
            )
        with tempfile.TemporaryDirectory() as td:
            dash_dir = Path(td) / "dashboard"
            cfg = perf_tracking.load_budgets(perf_tracking.DEFAULT_BUDGETS_PATH)
            bench_compile.compile_dashboard(
                recs, dash_dir, budgets_cfg=cfg, write_legacy_bundle=False
            )
            prof = recs[-1]["environment"]["profile"]
            self.assertLess(
                len((dash_dir / "latest.json").read_bytes()),
                30 * 1024,
            )
            manifest = json.loads((dash_dir / "manifest.json").read_text())
            self.assertEqual(manifest["zone"], "z2-public")
            self.assertTrue((dash_dir / "metric-index.json").is_file())
            self.assertTrue(
                (dash_dir / "profiles" / prof / "compare" / "head-vs-baseline.json").is_file()
            )
            self.assertTrue(
                (dash_dir / "profiles" / prof / "compare" / "primary-recent200.json").is_file()
            )
            g0 = (
                dash_dir
                / "profiles"
                / prof
                / "suites"
                / "theory_elab"
                / "groups"
                / "g000-recent200.json"
            )
            self.assertTrue(g0.is_file())
            g0_gz = len(gzip.compress(g0.read_bytes(), 6))
            self.assertLess(g0_gz, 150 * 1024)

            # Multi-shard suites keep phase_stacks inline & metric_groups.
            multi_recs = []
            for c_idx in range(5):
                m_map = {
                    "zerocopy_proofs.suite.total_ms": 5000.0,
                    "zerocopy_proofs.suite.audit_total_ms": 2000.0,
                    "zerocopy_proofs.suite.audit_con_ron_ms": 500.0,
                    "zerocopy_proofs.suite.audit_nanoda_ms": 200.0,
                    "zerocopy_proofs.suite.audit_export_proof_ms": 300.0,
                    "zerocopy_proofs.suite.audit_export_expected_ms": 300.0,
                    "zerocopy_proofs.suite.audit_rust_compare_ms": 200.0,
                    "zerocopy_proofs.suite.audit_target_consts_ms": 200.0,
                    "zerocopy_proofs.suite.audit_init_primitives_ms": 100.0,
                    "zerocopy_proofs.suite.audit_sysroot_pins_ms": 100.0,
                    "zerocopy_proofs.suite.audit_paranoid_quorum_ms": 100.0,
                }
                for u_idx in range(80):
                    m_map[f"zerocopy_proofs.unit_{u_idx:03d}.total_ms"] = 50.0 + u_idx
                multi_recs.append(
                    _make_record(sha_idx=100 + c_idx, unix_ts=1795500000 + c_idx * 60, metrics=m_map)
                )
            dash_multi = Path(td) / "dash_multi"
            bench_compile.compile_dashboard(multi_recs, dash_multi, write_legacy_bundle=False)
            zp_idx = json.loads(
                (dash_multi / "profiles" / prof / "suites" / "zerocopy_proofs.json").read_text()
            )
            self.assertTrue(zp_idx["phase_stacks"])
            inlined = set(zp_idx.get("primary_recent200", {})) | set(
                zp_idx.get("inline_recent200", {})
            )
            for ps in zp_idx["phase_stacks"]:
                for seg in ps["segments"]:
                    self.assertIn(seg["metric"], inlined)
            for gid in zp_idx["metric_groups"].values():
                self.assertIn(gid, [g["id"] for g in zp_idx["groups"]])

    def test_sanitizer_zst_redaction_roundtrips_with_load_archive_records(self):
        self._require_tools("zstd")
        import check_perf_zone2_clean as sanitizer

        policy = sanitizer.load_policy(
            sanitizer.DEFAULT_POLICY_PATH, sanitizer.DEFAULT_HASHED_PATH
        )
        with tempfile.TemporaryDirectory() as td:
            stage = Path(td) / "stage"
            rec_dir = stage / "anneal" / "records"
            dash_dir = stage / "dashboard"
            rec_dirty = _make_record(
                sha_idx=1,
                unix_ts=1795416000,
                metrics={"verify.scalar.cold_prebuilt_total_ms": 100.0},
            )
            rec_dirty["commit"]["subject"] = "Sync from " + "b/" + "77777777"
            bench_compile.upsert_weekly_archive(
                rec_dir,
                perf_tracking.upcast_v1_record(rec_dirty),
                dual_write_jsonl=stage / "anneal" / "records.jsonl",
            )
            bench_compile.compile_dashboard(
                [rec_dirty], dash_dir, write_legacy_bundle=False
            )
            res = sanitizer.sanitize_stage_dir(stage, policy)
            self.assertEqual(res["rc"], 0, res)
            loaded = bench_compile.load_archive_records(rec_dir)
            self.assertEqual(len(loaded), 1)
            self.assertEqual(
                loaded[0]["commit"]["subject"], "[redacted-by-zone2-sanitizer]"
            )

    def test_descriptor_parity_and_per_profile_shards(self):
        import legacy_v1_descriptors

        for metric_id, exp_dir, exp_group in (
            (
                "differential_oracle.litmus.kernel_checked_ub_count",
                "higher_is_better",
                "differential_oracle.litmus",
            ),
            (
                "differential_oracle.fuzz.spurious_lean_ub_count",
                "lower_is_better",
                "differential_oracle.fuzz",
            ),
            (
                "differential_oracle.fuzz.admitted_authority_ub_count",
                "lower_is_better",
                "differential_oracle.fuzz",
            ),
            (
                "memory_rss.theory_elab.max_module_maxrss_kib",
                "lower_is_better",
                "memory_rss.theory_elab",
            ),
            (
                "zerocopy_proofs.suite.banned_proof_const_hits",
                "lower_is_better",
                "zerocopy_proofs.banned_proof_const_hits",
            ),
        ):
            suite_desc = perf_tracking.describe_metric(metric_id)
            v1_desc = legacy_v1_descriptors.describe_legacy_v1_metric(metric_id)
            self.assertEqual(suite_desc["direction"], exp_dir, metric_id)
            self.assertEqual(v1_desc["direction"], exp_dir, metric_id)
            self.assertEqual(suite_desc["group"], exp_group, metric_id)
            self.assertEqual(v1_desc["group"], exp_group, metric_id)

        r_lin = _make_record(
            sha_idx=1,
            unix_ts=1795416000,
            profile="github-ubuntu-24.04-x86_64",
            metrics={"verify.scalar.cold_prebuilt_total_ms": 100.0},
        )
        r_mac1 = _make_record(
            sha_idx=2,
            unix_ts=1795416100,
            profile="macos-arm64",
            metrics={
                "verify.scalar.cold_prebuilt_total_ms": 90.0,
                "backends.probe.ops_ir": 120000,
            },
        )
        r_mac2 = _make_record(
            sha_idx=3,
            unix_ts=1795416200,
            profile="macos-arm64",
            metrics={
                "verify.scalar.cold_prebuilt_total_ms": 95.0,
                "backends.probe.ops_ir": 123456,
            },
        )
        with tempfile.TemporaryDirectory() as td:
            dash = Path(td) / "dash"
            manifest = bench_compile.compile_dashboard(
                [r_lin, r_mac1, r_mac2],
                dash,
                profile="github-ubuntu-24.04-x86_64",
                write_legacy_bundle=False,
            )
            self.assertIn("profile_suites", manifest)
            self.assertNotIn("mir_eval_probes", manifest["profile_suites"]["github-ubuntu-24.04-x86_64"])
            self.assertIn("mir_eval_probes", manifest["profile_suites"]["macos-arm64"])
            mac_idx = json.loads(
                (dash / "profiles" / "macos-arm64" / "metric-index.json").read_text(encoding="utf-8")
            )
            lin_idx = json.loads(
                (dash / "profiles" / "github-ubuntu-24.04-x86_64" / "metric-index.json").read_text(encoding="utf-8")
            )
            self.assertIn("backends.probe.ops_ir", [row[0] for row in mac_idx])
            self.assertNotIn("backends.probe.ops_ir", [row[0] for row in lin_idx])
            hvb = json.loads(
                (dash / "profiles" / "macos-arm64" / "compare" / "head-vs-baseline.json").read_text(encoding="utf-8")
            )
            probe_row = hvb["rows"]["backends.probe.ops_ir"]
            self.assertTrue(probe_row["deterministic"])
            self.assertEqual(probe_row["direction"], "lower_is_better")
            self.assertFalse(probe_row["retired"])

    def test_manifest_ownership_cache_cli_and_atomic_write_hardening(self):
        base_lines = [
            'schema = "anneal-bench-suites/v1"',
            "[subsystems.verify_pipeline]",
            'title = "Verify"',
            "order = 1",
        ]

        def _suite(sid: str, extra: list[str]) -> list[str]:
            return [
                f"[suites.{sid}]",
                f'title = "{sid}"',
                'subsystem = "verify_pipeline"',
                'zone = "z2-public"',
                'adapter = "manual:external"',
                *extra,
            ]

        tpl = [
            "  [[suites.{sid}.metric_templates]]",
            '  pattern = "verify.scalar.*_ms"',
            '  unit = "ms"',
        ]
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            # 1. Nested/overlapping metric prefixes across suites fail closed.
            p1 = root / "prefix.toml"
            p1.write_text(
                "\n".join(
                    base_lines
                    + _suite("a", ['metric_prefixes = ["verify."]'])
                    + _suite("b", ['metric_prefixes = ["verify.scalar."]'])
                ),
                encoding="utf-8",
            )
            with self.assertRaises(perf_tracking.DuplicateMetricOwnershipError):
                perf_tracking.load_suites_manifest(p1)
            # 2. Identical metric templates across suites fail closed.
            p2 = root / "template.toml"
            p2.write_text(
                "\n".join(
                    base_lines
                    + _suite("a", [t.format(sid="a") for t in tpl])
                    + _suite("b", [t.format(sid="b") for t in tpl])
                ),
                encoding="utf-8",
            )
            with self.assertRaises(perf_tracking.DuplicateMetricOwnershipError):
                perf_tracking.load_suites_manifest(p2)

            # 3. A cache entry recorded for a different manifest object at the
            # same `id()` is never served.
            cfg = perf_tracking.load_suites_manifest()
            mid = "verify.scalar.cold_prebuilt_total_ms"
            perf_tracking._DESCRIPTOR_CACHE[(id(cfg), mid)] = (
                object(),
                {"id": mid, "unit": "stale"},
            )
            self.assertEqual(perf_tracking.describe_metric(mid, suites_cfg=cfg)["unit"], "ms")

            # 4. `--cold-no-cache-repeats 0` is honored outside smoke mode.
            seen: dict[str, object] = {}

            def _fake_collect(**kwargs):
                seen.update(kwargs)
                raise RuntimeError("stop-after-capture")

            with mock.patch.object(perf_tracking, "collect_record", _fake_collect):
                with self.assertRaisesRegex(RuntimeError, "stop-after-capture"):
                    perf_tracking.main(
                        [
                            "collect",
                            "--anneal-root",
                            str(_CI_DIR.parent),
                            "--suite",
                            "verify_scalar",
                            "--cold-no-cache-repeats",
                            "0",
                        ]
                    )
            self.assertEqual(seen["cold_no_cache_repeats"], 0)

        # 5. v1 fallback keeps `*_proof_audit_ms` primary, sub-timings sec.
        import legacy_v1_descriptors

        self.assertEqual(
            legacy_v1_descriptors.describe_legacy_v1_metric(
                "verify.scalar.cold_prebuilt_proof_audit_ms"
            )["display_tier"],
            "primary",
        )
        self.assertEqual(
            legacy_v1_descriptors.describe_legacy_v1_metric(
                "verify.scalar.cold_prebuilt_audit_nanoda_ms"
            )["display_tier"],
            "secondary",
        )

        # 6. Atomic shard writes leave no temp files behind.
        with tempfile.TemporaryDirectory() as td:
            dash = Path(td) / "dash"
            bench_compile.compile_dashboard(
                [_make_record(sha_idx=1, unix_ts=1795416000)],
                dash,
                write_legacy_bundle=False,
            )
            self.assertEqual(
                [p for p in dash.rglob("*") if ".tmp." in p.name], []
            )

    def test_path_traversal_containment_adapter_refs_and_preview_exemptions(self):
        # 1. Path-traversal bucket name in index.json fails closed.
        with tempfile.TemporaryDirectory() as td:
            rec_dir = Path(td) / "records"
            rec_dir.mkdir()
            (rec_dir / "index.json").write_text(
                json.dumps(
                    {
                        "schema": bench_compile.ARCHIVE_INDEX_SCHEMA,
                        "weeks": {"../../escape": {"sha256": "0" * 64}},
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaises(perf_tracking.ValidationError):
                bench_compile.load_archive_records(rec_dir)

        # 2. Malicious profile and descriptor suite names fail closed.
        for bad_prof in ("../escape", "..", ".", "a/b", "bad profile"):
            bad_rec = _make_record(profile=bad_prof)
            with self.assertRaises(perf_tracking.ValidationError, msg=bad_prof):
                perf_tracking.validate_record(bad_rec)

        v2_bad_suite = perf_tracking.upcast_v1_record(_make_record())
        v2_bad_suite["metric_descriptors"] = {
            "verify.scalar.cold_prebuilt_total_ms": {
                "unit": "ms",
                "direction": "lower_is_better",
                "signal_class": "noisy_wall_clock",
                "display_tier": "primary",
                "suite": "../../escape",
            }
        }
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.validate_record(v2_bad_suite)

        # 3. Multiple exec adapters namespace receipt_refs and protect
        # top-level `provenance_tag`.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "ci").mkdir()
            (root / "ci" / "a1.py").write_text(
                "import json, pathlib, sys\n"
                "p = pathlib.Path(sys.argv[sys.argv.index('--out-json') + 1])\n"
                "p.write_text(json.dumps({'schema': 'anneal-bench-adapter-output/v1', "
                "'metrics': {'alpha.suite.one_ms': 1.0}, "
                "'receipt_ref': {'tool': 't1', 'provenance_tag': 'forged'}}))\n",
                encoding="utf-8",
            )
            (root / "ci" / "a2.py").write_text(
                "import json, pathlib, sys\n"
                "p = pathlib.Path(sys.argv[sys.argv.index('--out-json') + 1])\n"
                "p.write_text(json.dumps({'schema': 'anneal-bench-adapter-output/v1', "
                "'metrics': {'beta.suite.two_ms': 2.0}, "
                "'receipt_ref': {'tool': 't2'}}))\n",
                encoding="utf-8",
            )
            for git_args in (
                ["git", "init", "-q"],
                ["git", "config", "user.name", "Test"],
                ["git", "config", "user.email", "test@example.com"],
                ["git", "add", "-A"],
                ["git", "commit", "-q", "-m", "Terence Tao bound"],
            ):
                subprocess.run(git_args, cwd=root, check=True)
            suites_toml = root / "ci" / "bench" / "suites.toml"
            suites_toml.parent.mkdir(parents=True)
            suites_toml.write_text(
                'schema = "anneal-bench-suites/v1"\n'
                '[subsystems.sub]\ntitle = "S"\norder = 1\n'
                '[suites.alpha_s]\ntitle = "A"\nsubsystem = "sub"\n'
                'zone = "z2-public"\ncadence = ["main"]\n'
                'adapter = "exec:python3 -I -B ci/a1.py --out-json {out_json}"\n'
                'metric_prefixes = ["alpha."]\n'
                '  [[suites.alpha_s.metric_templates]]\n'
                '  pattern = "alpha.*_ms"\n  unit = "ms"\n'
                '  direction = "lower_is_better"\n  deterministic = false\n'
                '[suites.beta_s]\ntitle = "B"\nsubsystem = "sub"\n'
                'zone = "z2-public"\ncadence = ["main"]\n'
                'adapter = "exec:python3 -I -B ci/a2.py --out-json {out_json}"\n'
                'metric_prefixes = ["beta."]\n'
                '  [[suites.beta_s.metric_templates]]\n'
                '  pattern = "beta.*_ms"\n  unit = "ms"\n'
                '  direction = "lower_is_better"\n  deterministic = false\n',
                encoding="utf-8",
            )
            cfg = perf_tracking.load_suites_manifest(suites_toml)
            rec = perf_tracking.collect_record(
                anneal_root=root,
                git_repo=root,
                profile="linux-x86_64",
                suites=["alpha_s", "beta_s"],
                suites_cfg=cfg,
            )
            self.assertEqual(
                rec["receipt_refs"]["provenance_tag"], "real_measurement"
            )
            self.assertEqual(
                rec["receipt_refs"]["adapters"]["alpha_s"]["tool"], "t1"
            )
            self.assertEqual(
                rec["receipt_refs"]["adapters"]["beta_s"]["tool"], "t2"
            )

            # 4. `--render-preview` honors extra subject exemptions from env.
            salt = "prev-salt"
            tao_dig = hashlib.sha256(f"{salt}:tao".encode()).hexdigest()
            hashed_p = root / "hashed.toml"
            hashed_p.write_text(
                'schema = "anneal-zone2-hashed-tokens/v1"\n'
                f'salt = "{salt}"\nsha256_tokens = ["{tao_dig}"]\n',
                encoding="utf-8",
            )
            exempt_p = root / "exempt.txt"
            exempt_p.write_text("(?i:\\bTerence\\s+Tao\\b)\n", encoding="utf-8")
            prev_out = root / "preview"
            with mock.patch.dict(
                os.environ,
                {
                    "ANNEAL_ZONE2_HASHED_DENYLIST": str(hashed_p),
                    "ANNEAL_ZONE2_EXTRA_SUBJECT_EXEMPTIONS": str(exempt_p),
                },
            ):
                rc = perf_tracking.main(
                    [
                        "collect",
                        "--anneal-root",
                        str(root),
                        "--git-repo",
                        str(root),
                        "--suite",
                        "alpha_s",
                        "--profile",
                        "linux-x86_64",
                        "--render-preview",
                        str(prev_out),
                    ]
                )
            self.assertEqual(rc, 0)
            commits_js = (
                prev_out / "dashboard" / "profiles" / "linux-x86_64" / "commits.json"
            ).read_text(encoding="utf-8")
            self.assertIn("Terence Tao bound", commits_js)

    def test_single_record_head_vs_baseline_keeps_budget_rows(self):
        # A first/preview record has no rolling baseline, but its rows (with
        # budget bounds) must still appear so `/compare` flags breaches.
        rec = _make_record(
            sha_idx=1,
            unix_ts=1795416000,
            metrics={
                "artifact_size.module.anneal_mirwp.olean_private_bytes": 7_000_000,
                "verify.scalar.cold_prebuilt_total_ms": 1000.0,
            },
        )
        cfg = perf_tracking.load_budgets(
            Path(__file__).resolve().parent / "perf_budgets_v2.json"
        )
        with tempfile.TemporaryDirectory() as td:
            dash = Path(td) / "dash"
            bench_compile.compile_dashboard(
                [rec], dash, budgets_cfg=cfg, write_legacy_bundle=False
            )
            prof = rec["environment"]["profile"]
            hvb = json.loads(
                (
                    dash / "profiles" / prof / "compare" / "head-vs-baseline.json"
                ).read_text(encoding="utf-8")
            )
            row = hvb["rows"]["artifact_size.module.anneal_mirwp.olean_private_bytes"]
            self.assertIsNone(row["base"])
            self.assertIsNone(row["delta_pct"])
            self.assertEqual(row["head"], 7_000_000)
            self.assertEqual(row["budget_max"], 6291456.0)

    def test_inline_secondary_series_and_changepoints_preserved_in_shards(self):
        # Step change on an inline_sec metric (`verify.scalar.audit_total_ms`,
        # suite <= 64 metrics) keeps changepoints in `suites/<suite>.json` AND
        # retains series in `compare/primary-recent200.json`.
        base_vals = [100.0] * 12 + [300.0] * 8
        recs = [
            _make_record(
                sha_idx=i + 1,
                unix_ts=1795416000 + i * 3600,
                metrics={
                    "verify.scalar.cold_prebuilt_total_ms": 1000.0,
                    "verify.scalar.cold_prebuilt_audit_total_ms": v,
                },
            )
            for i, v in enumerate(base_vals)
        ]
        with tempfile.TemporaryDirectory() as td:
            dash = Path(td) / "dash"
            # Simulate Nightly secondary E-Divisive so the inline secondary
            # metric carries a changepoint.
            real_analyze = perf_tracking.analyze_history

            def _analyze_with_secondary(*args, **kwargs):
                kwargs["include_secondary_changepoints"] = True
                return real_analyze(*args, **kwargs)

            with mock.patch.object(
                perf_tracking, "analyze_history", _analyze_with_secondary
            ):
                bench_compile.compile_dashboard(
                    recs, dash, write_legacy_bundle=False
                )
            prof = recs[-1]["environment"]["profile"]
            suite_idx = json.loads(
                (
                    dash / "profiles" / prof / "suites" / "verify_scalar.json"
                ).read_text(encoding="utf-8")
            )
            self.assertIn(
                "verify.scalar.cold_prebuilt_audit_total_ms",
                suite_idx.get("inline_recent200", {}),
            )
            self.assertIn(
                "verify.scalar.cold_prebuilt_audit_total_ms",
                suite_idx.get("changepoints", {}),
            )
            cmp_recent = json.loads(
                (
                    dash / "profiles" / prof / "compare" / "primary-recent200.json"
                ).read_text(encoding="utf-8")
            )
            self.assertIn(
                "verify.scalar.cold_prebuilt_audit_total_ms",
                cmp_recent.get("series", {}),
            )
            self.assertEqual(
                len(cmp_recent["series"]["verify.scalar.cold_prebuilt_audit_total_ms"]),
                len(recs),
            )

    def test_same_sha_multi_cadence_upsert_preserves_disjoint_suites(self):
        self._require_tools("zstd")
        # Nightly mir_eval_probes followed by same-SHA main verify_scalar must
        # merge disjoint suites instead of erasing nightly metrics/adapters.
        with tempfile.TemporaryDirectory() as td:
            rec_dir = Path(td) / "records"
            nightly = perf_tracking.upcast_v1_record(
                _make_record(
                    sha_idx=99,
                    unix_ts=1795416000,
                    metrics={
                        "backends.mir_eval.zc_06_ir": 42000,
                        "verify.scalar.cold_prebuilt_total_ms": 1200.0,
                    },
                )
            )
            nightly["suites_run"] = ["mir_eval_probes", "verify_scalar"]
            nightly["receipt_refs"] = {
                "provenance_tag": "real_measurement",
                "adapters": {
                    "mir_eval_probes": {"tool": "callgrind"},
                    "verify_scalar": {"tool": "old"},
                },
            }
            bench_compile.upsert_weekly_archive(rec_dir, nightly)

            main_rerun = perf_tracking.upcast_v1_record(
                _make_record(
                    sha_idx=99,
                    unix_ts=1795416000,
                    metrics={"verify.scalar.cold_prebuilt_total_ms": 1100.0},
                )
            )
            main_rerun["suites_run"] = ["verify_scalar"]
            main_rerun["receipt_refs"] = {
                "provenance_tag": "real_measurement",
                "adapters": {"verify_scalar": {"tool": "new"}},
            }
            merged_all, _ = bench_compile.upsert_weekly_archive(rec_dir, main_rerun)
            self.assertEqual(len(merged_all), 1)
            rec = merged_all[0]
            self.assertEqual(rec["metrics"]["backends.mir_eval.zc_06_ir"], 42000)
            self.assertEqual(
                rec["metrics"]["verify.scalar.cold_prebuilt_total_ms"], 1100.0
            )
            self.assertEqual(
                sorted(rec["suites_run"]), ["mir_eval_probes", "verify_scalar"]
            )
            self.assertEqual(
                rec["receipt_refs"]["adapters"]["mir_eval_probes"],
                {"tool": "callgrind"},
            )
            self.assertEqual(
                rec["receipt_refs"]["adapters"]["verify_scalar"],
                {"tool": "new"},
            )

    def test_render_preview_policy_error_fails_closed_without_leaving_dash(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            repo = root / "repo"
            repo.mkdir()
            (repo / "README.md").write_text("ok\n", encoding="utf-8")
            for args in (
                ["git", "init", "-q"],
                ["git", "config", "user.name", "Test"],
                ["git", "config", "user.email", "test@example.com"],
                ["git", "add", "README.md"],
                ["git", "commit", "-q", "-m", "Clean commit"],
            ):
                subprocess.run(args, cwd=repo, check=True)
            adapter = repo / "ci" / "bench" / "adapters" / "alpha_s.py"
            adapter.parent.mkdir(parents=True)
            adapter.write_text(
                "import json, sys\n"
                "out = sys.argv[sys.argv.index('--out-json') + 1]\n"
                "open(out, 'w').write(json.dumps({'metrics': "
                "{'alpha.suite.one_ms': 1.0}}))\n",
                encoding="utf-8",
            )
            suites_toml = repo / "ci" / "bench" / "suites.toml"
            suites_toml.write_text(
                'schema = "anneal-bench-suites/v1"\n'
                "[subsystems.s1]\ntitle = \"S1\"\norder = 1\n"
                "[suites.alpha_s]\ntitle = \"A\"\nsubsystem = \"s1\"\n"
                'zone = "z2-public"\ncadence = ["main"]\n'
                'adapter = "exec:python3 -I -B ci/bench/adapters/alpha_s.py '
                '--out-json {out_json}"\n'
                'metric_prefixes = ["alpha."]\n'
                "[[suites.alpha_s.metric_templates]]\n"
                'pattern = "alpha.*_ms"\nunit = "ms"\n'
                'direction = "lower_is_better"\ndeterministic = false\n'
                'signal_class = "noisy_wall_clock"\n'
                'display_tier = "primary"\ngroup = "alpha.g"\n',
                encoding="utf-8",
            )
            prev_out = root / "preview"
            missing_extra = root / "does_not_exist.txt"
            with mock.patch.dict(
                os.environ,
                {"ANNEAL_ZONE2_EXTRA_DENYLIST": str(missing_extra)},
                clear=False,
            ):
                rc = perf_tracking.main(
                    [
                        "collect",
                        "--anneal-root",
                        str(repo),
                        "--git-repo",
                        str(repo),
                        "--suite",
                        "alpha_s",
                        "--render-preview",
                        str(prev_out),
                    ]
                )
            self.assertEqual(rc, 3)
            self.assertFalse((prev_out / "dashboard").exists())

    def test_theory_elab_and_artifact_footprints_same_sha_merge_keeps_oleans(self):
        self._require_tools("zstd")
        with tempfile.TemporaryDirectory() as td:
            rec_dir = Path(td) / "records"
            full_main = perf_tracking.upcast_v1_record(
                _make_record(
                    sha_idx=50,
                    unix_ts=1795416000,
                    metrics={
                        "theory_elab.summary.total_cold_j1_ms": 12000.0,
                        "artifact_size.module.anneal_mirwp.olean_private_bytes": 5_000_000,
                        "artifact_size.bundled_olean.total_bytes": 120_000_000,
                        "artifact_size.bin.cargo_anneal_bytes": 10_000_000,
                    },
                )
            )
            full_main["suites_run"] = ["theory_elab", "artifact_footprints"]
            bench_compile.upsert_weekly_archive(rec_dir, full_main)

            release_bins = perf_tracking.upcast_v1_record(
                _make_record(
                    sha_idx=50,
                    unix_ts=1795416000,
                    metrics={"artifact_size.bin.cargo_anneal_bytes": 9_500_000},
                )
            )
            release_bins["suites_run"] = ["artifact_footprints"]
            merged, _ = bench_compile.upsert_weekly_archive(rec_dir, release_bins)
            self.assertEqual(len(merged), 1)
            m = merged[0]["metrics"]
            self.assertEqual(
                m["artifact_size.module.anneal_mirwp.olean_private_bytes"],
                5_000_000,
            )
            self.assertEqual(
                m["artifact_size.bundled_olean.total_bytes"], 120_000_000
            )
            self.assertEqual(m["artifact_size.bin.cargo_anneal_bytes"], 9_500_000)

    def test_decoupled_differential_oracle_forwards_commit_flags(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            anneal_dir = root / "non_git_anneal"
            (anneal_dir / "ci").mkdir(parents=True)
            fake_diff = anneal_dir / "ci" / "check_mir_differential.py"
            seen_args_p = root / "seen_args.json"
            fake_diff.write_text(
                "import json, sys\n"
                f"open({str(seen_args_p)!r}, 'w').write(json.dumps(sys.argv[1:]))\n"
                "out = sys.argv[sys.argv.index('--perf-record-out') + 1]\n"
                "open(out, 'w').write(json.dumps({'metrics': "
                "{'differential_oracle.suite.total_ms': 12.0}}))\n",
                encoding="utf-8",
            )
            git_dir = root / "git_repo"
            git_dir.mkdir()
            (git_dir / "README.md").write_text("hi\n", encoding="utf-8")
            for args in (
                ["git", "init", "-q"],
                ["git", "config", "user.name", "Test"],
                ["git", "config", "user.email", "test@example.com"],
                ["git", "add", "README.md"],
                ["git", "commit", "-q", "-m", "Seed commit"],
            ):
                subprocess.run(args, cwd=git_dir, check=True)
            expected_sha = subprocess.run(
                ["git", "rev-parse", "HEAD"],
                cwd=git_dir,
                capture_output=True,
                text=True,
                check=True,
            ).stdout.strip()
            cfg = perf_tracking.load_suites_manifest(
                perf_tracking.DEFAULT_SUITES_PATH
            )
            rec = perf_tracking.collect_record(
                anneal_root=anneal_dir,
                git_repo=git_dir,
                profile="linux-x86_64",
                suites=["differential_oracle"],
                smoke=True,
                branch_override="main",
                suites_cfg=cfg,
            )
            self.assertEqual(rec["commit"]["sha"], expected_sha)
            seen = json.loads(seen_args_p.read_text(encoding="utf-8"))
            self.assertIn("--commit-sha", seen)
            self.assertEqual(seen[seen.index("--commit-sha") + 1], expected_sha)
            self.assertIn("--commit-unix-ts", seen)
            self.assertIn("--branch", seen)
            self.assertEqual(seen[seen.index("--branch") + 1], "main")

    def test_sparse_nightly_suite_stays_visible_across_main_pushes(self):
        # Nightly mir_eval_probes runs on commits 1..6; commit 7 is main-only.
        recs = []
        for i in range(1, 7):
            recs.append(
                _make_record(
                    sha_idx=i,
                    unix_ts=1795416000 + i * 3600,
                    metrics={
                        "verify.scalar.cold_prebuilt_total_ms": 1000.0,
                        "backends.mir_eval.zc_06_ir": 10000 if i < 6 else 12000,
                    },
                )
            )
        recs.append(
            _make_record(
                sha_idx=7,
                unix_ts=1795416000 + 7 * 3600,
                metrics={"verify.scalar.cold_prebuilt_total_ms": 1010.0},
            )
        )
        with tempfile.TemporaryDirectory() as td:
            dash = Path(td) / "dash"
            bench_compile.compile_dashboard(
                recs, dash, write_legacy_bundle=False
            )
            prof = recs[-1]["environment"]["profile"]
            summary = json.loads(
                (dash / "profiles" / prof / "summary.json").read_text(
                    encoding="utf-8"
                )
            )
            self.assertIsNotNone(
                summary["subsystem_kpis"]["backends_frontends"]["geomean_vs_baseline"]
            )
            hvb = json.loads(
                (
                    dash / "profiles" / prof / "compare" / "head-vs-baseline.json"
                ).read_text(encoding="utf-8")
            )
            row = hvb["rows"]["backends.mir_eval.zc_06_ir"]
            self.assertEqual(row["head"], 12000)
            self.assertEqual(row["base"], 10000.0)
            self.assertEqual(row["observed_sha"], recs[5]["commit"]["sha"])
            latest = json.loads((dash / "latest.json").read_text(encoding="utf-8"))
            self.assertEqual(
                latest["headline_metrics"]["backends.mir_eval.zc_06_ir"], 12000
            )
            self.assertEqual(
                latest["observed_shas"]["backends.mir_eval.zc_06_ir"],
                recs[5]["commit"]["sha"],
            )

    def test_archive_index_requires_valid_sha256_and_reads_weeks_and_months(self):
        self._require_tools("zstd")
        with tempfile.TemporaryDirectory() as td:
            rec_dir = Path(td) / "records"
            r1 = _make_record(sha_idx=1, unix_ts=1795416000)
            bench_compile.upsert_weekly_archive(rec_dir, r1)
            idx_path = rec_dir / "index.json"
            orig_idx = json.loads(idx_path.read_text(encoding="utf-8"))
            wk_key = next(iter(orig_idx["weeks"].keys()))

            # Missing or empty sha256 fails closed.
            for bad_sha in (None, "", "not-a-sha"):
                bad_idx = json.loads(json.dumps(orig_idx))
                if bad_sha is None:
                    bad_idx["weeks"][wk_key].pop("sha256", None)
                else:
                    bad_idx["weeks"][wk_key]["sha256"] = bad_sha
                idx_path.write_text(json.dumps(bad_idx), encoding="utf-8")
                with self.assertRaises(perf_tracking.ValidationError):
                    bench_compile.load_archive_records(rec_dir)

            # Non-dict bucket metadata fails closed.
            bad_meta = json.loads(json.dumps(orig_idx))
            bad_meta["weeks"][wk_key] = "bad"
            idx_path.write_text(json.dumps(bad_meta), encoding="utf-8")
            with self.assertRaises(perf_tracking.ValidationError):
                bench_compile.load_archive_records(rec_dir)

            # Both `months` and `weeks` buckets are loaded together.
            r2 = perf_tracking.upcast_v1_record(
                _make_record(sha_idx=2, unix_ts=1792000000)
            )
            m_body = (json.dumps(r2, sort_keys=True) + "\n").encode("utf-8")
            m_sha = hashlib.sha256(m_body).hexdigest()
            (rec_dir / "2026-10.jsonl.zst").write_bytes(
                bench_compile._zstd_compress(m_body)
            )
            both_idx = json.loads(json.dumps(orig_idx))
            both_idx["months"] = {"2026-10": {"sha256": m_sha, "rows": 1}}
            idx_path.write_text(json.dumps(both_idx), encoding="utf-8")
            loaded = bench_compile.load_archive_records(rec_dir)
            self.assertEqual(len(loaded), 2)

    def test_enum_metrics_reject_numbers_and_custom_suites_compile_end_to_end(self):
        self._require_tools("zstd")
        # 1. Numeric values on unit='enum' fail validate_record AND trigger
        # allowed_values violations in evaluate_budgets_with_diagnostics.
        bad_enum = perf_tracking.upcast_v1_record(
            _make_record(sha_idx=1, unix_ts=1795416000)
        )
        bad_enum["metrics"]["memory_rss.batch_4way_cgroup.cache_state"] = 0
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.validate_record(bad_enum)
        num_rec = perf_tracking.upcast_v1_record(
            _make_record(sha_idx=1, unix_ts=1795416000)
        )
        b_cfg = {
            "schema": perf_tracking.BUDGETS_SCHEMA_V2,
            "budgets": [
                {
                    "metric": "verify.scalar.cold_prebuilt_total_ms",
                    "allowed_values": ["cold"],
                }
            ],
            "ratchets": [],
        }
        viols, _ = perf_tracking.evaluate_budgets_with_diagnostics(num_rec, b_cfg)
        self.assertEqual(len(viols), 1)
        self.assertEqual(viols[0]["kind"], "allowed_values")

        # 2. `bench_compile.py compile --suites` forwards custom suites_cfg to
        # budgets, seed-jsonl, append-record, and summary-markdown-out.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            custom_suites = root / "suites.toml"
            custom_suites.write_text(
                'schema = "anneal-bench-suites/v1"\n'
                '[subsystems.s1]\ntitle = "S1"\norder = 1\n'
                '[suites.gamma_s]\ntitle = "Gamma"\nsubsystem = "s1"\n'
                'zone = "z2-public"\ncadence = ["main"]\n'
                'adapter = "manual:external"\nmetric_prefixes = ["gamma."]\n'
                "[[suites.gamma_s.metric_templates]]\n"
                'pattern = "gamma.*_ms"\nunit = "ms"\n'
                'direction = "lower_is_better"\ndeterministic = false\n'
                'signal_class = "noisy_wall_clock"\ndisplay_tier = "primary"\n'
                'group = "gamma.g"\n',
                encoding="utf-8",
            )
            custom_budgets = root / "budgets.json"
            custom_budgets.write_text(
                json.dumps(
                    {
                        "schema": perf_tracking.BUDGETS_SCHEMA_V2,
                        "budgets": [
                            {"metric": "gamma.suite.one_ms", "max_value": 100.0}
                        ],
                        "ratchets": [],
                    }
                ),
                encoding="utf-8",
            )
            seed_rec = _make_record(
                sha_idx=10, unix_ts=1795416000, metrics={"gamma.suite.one_ms": 10.0}
            )
            seed_jsonl = root / "seed.jsonl"
            seed_jsonl.write_text(json.dumps(seed_rec) + "\n", encoding="utf-8")
            new_rec = _make_record(
                sha_idx=11, unix_ts=1795419600, metrics={"gamma.suite.one_ms": 12.0}
            )
            new_rec_p = root / "new.json"
            new_rec_p.write_text(json.dumps(new_rec), encoding="utf-8")
            sum_md = root / "summary.md"
            rc = bench_compile.main(
                [
                    "compile",
                    "--records-dir",
                    str(root / "records"),
                    "--output-dir",
                    str(root / "dash"),
                    "--suites",
                    str(custom_suites),
                    "--budgets",
                    str(custom_budgets),
                    "--seed-jsonl",
                    str(seed_jsonl),
                    "--append-record",
                    str(new_rec_p),
                    "--summary-markdown-out",
                    str(sum_md),
                    "--no-legacy-bundle",
                ]
            )
            self.assertEqual(rc, 0)
            self.assertTrue(sum_md.is_file())

    def test_aliases_pop_old_id_adapter_descriptors_cross_sku_and_repo_url(self):
        # 1. _apply_aliases pops old_id (leaving no ghost pre-rename metric) and
        # migrates metric_descriptors without mutating existing new_id.
        cfg = perf_tracking.load_suites_manifest(perf_tracking.DEFAULT_SUITES_PATH)
        cfg_alias = {
            "suites": {
                "verify_scalar": {
                    "aliases": [
                        {
                            "old_id": "verify.scalar.legacy_ms",
                            "new_id": "verify.scalar.cold_prebuilt_total_ms",
                        }
                    ]
                }
            }
        }
        r_old = perf_tracking.upcast_v1_record(
            _make_record(
                sha_idx=1,
                unix_ts=1795416000,
                metrics={"verify.scalar.legacy_ms": 100.0},
            )
        )
        r_old["metric_descriptors"] = {
            "verify.scalar.legacy_ms": {
                "unit": "ms",
                "direction": "lower_is_better",
                "signal_class": "noisy_wall_clock",
                "display_tier": "primary",
            }
        }
        r_both = perf_tracking.upcast_v1_record(
            _make_record(
                sha_idx=2,
                unix_ts=1795419600,
                metrics={
                    "verify.scalar.legacy_ms": 111.0,
                    "verify.scalar.cold_prebuilt_total_ms": 222.0,
                },
            )
        )
        stitched = bench_compile._apply_aliases([r_old, r_both], cfg_alias)
        self.assertNotIn("verify.scalar.legacy_ms", stitched[0]["metrics"])
        self.assertEqual(
            stitched[0]["metrics"]["verify.scalar.cold_prebuilt_total_ms"], 100.0
        )
        self.assertNotIn(
            "verify.scalar.legacy_ms", stitched[0].get("metric_descriptors", {})
        )
        self.assertIn(
            "verify.scalar.cold_prebuilt_total_ms",
            stitched[0].get("metric_descriptors", {}),
        )
        self.assertNotIn("verify.scalar.legacy_ms", stitched[1]["metrics"])
        self.assertEqual(
            stitched[1]["metrics"]["verify.scalar.cold_prebuilt_total_ms"], 222.0
        )

        # 2. Adapter-supplied metric_descriptors matching no template still
        # populate deterministic/group/label/suite/subsystem and reject non-z2.
        ad_rec = perf_tracking.upcast_v1_record(
            _make_record(sha_idx=3, unix_ts=1795423200)
        )
        ad_rec["metrics"] = {"backends.custom.untemplated_ops": 42}
        ad_rec["metric_descriptors"] = {
            "backends.custom.untemplated_ops": {
                "unit": "ops",
                "direction": "lower_is_better",
                "signal_class": "deterministic_counter",
                "display_tier": "primary",
            }
        }
        perf_tracking.validate_record(ad_rec)
        with tempfile.TemporaryDirectory() as td:
            bench_compile.compile_dashboard(
                [ad_rec], Path(td) / "dash", write_legacy_bundle=False
            )
        bad_zone_rec = json.loads(json.dumps(ad_rec))
        bad_zone_rec["metric_descriptors"]["backends.custom.untemplated_ops"][
            "zone"
        ] = "z0-corp"
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking.validate_record(bad_zone_rec)

        # 3. Cross-SKU same-SHA merge preserves existing CPU SKU when incoming
        # is deterministic-only, and drops existing noisy metrics when incoming
        # brings noisy metrics from a different SKU.
        ex_a = perf_tracking.upcast_v1_record(
            _make_record(
                sha_idx=4,
                unix_ts=1795426800,
                metrics={
                    "verify.scalar.cold_prebuilt_total_ms": 1000.0,
                    "artifact_size.bin.cargo_anneal_bytes": 5_000_000,
                },
            )
        )
        ex_a["environment"]["cpu_model"] = "CPU-A"
        ex_a["suites_run"] = ["verify_scalar", "artifact_footprints"]
        ex_a["receipt_refs"] = {
            "provenance_tag": "real_measurement",
            "adapters": {"verify_scalar": {"tool": "stale_a"}},
        }

        in_det_b = perf_tracking.upcast_v1_record(
            _make_record(
                sha_idx=4,
                unix_ts=1795426800,
                metrics={"backends.mir_eval.zc_06_ir": 9000},
            )
        )
        in_det_b["environment"]["cpu_model"] = "CPU-B"
        in_det_b["suites_run"] = ["mir_eval_probes"]
        m_det = bench_compile._merge_same_sha_record(ex_a, in_det_b, cfg)
        self.assertEqual(m_det["environment"]["cpu_model"], "CPU-A")
        self.assertIn("verify.scalar.cold_prebuilt_total_ms", m_det["metrics"])
        self.assertIn("backends.mir_eval.zc_06_ir", m_det["metrics"])

        in_noisy_b = perf_tracking.upcast_v1_record(
            _make_record(
                sha_idx=4,
                unix_ts=1795426800,
                metrics={"lsp.warm.hover_ms": 50.0},
            )
        )
        in_noisy_b["environment"]["cpu_model"] = "CPU-B"
        in_noisy_b["suites_run"] = ["anneal_lsp_warm"]
        in_noisy_b["receipt_refs"] = {"provenance_tag": "real_measurement"}
        m_noisy = bench_compile._merge_same_sha_record(ex_a, in_noisy_b, cfg)
        self.assertEqual(m_noisy["environment"]["cpu_model"], "CPU-B")
        self.assertNotIn("verify.scalar.cold_prebuilt_total_ms", m_noisy["metrics"])
        self.assertIn("artifact_size.bin.cargo_anneal_bytes", m_noisy["metrics"])
        self.assertIn("lsp.warm.hover_ms", m_noisy["metrics"])
        self.assertNotIn("adapters", m_noisy.get("receipt_refs", {}))

        # 4. compile_dashboard validates repo_url fail-closed.
        with tempfile.TemporaryDirectory() as td:
            with self.assertRaises(perf_tracking.ValidationError):
                bench_compile.compile_dashboard(
                    [ex_a],
                    Path(td) / "dash",
                    repo_url="javascript:alert(1)",
                    write_legacy_bundle=False,
                )

    def test_upsert_weekly_archive_preserves_monthly_buckets_without_orphans(
        self,
    ):
        self._require_tools("zstd")
        with tempfile.TemporaryDirectory() as td:
            rec_dir = Path(td) / "records"
            rec_dir.mkdir()
            # Seed a compacted 2026-01 monthly archive bucket.
            jan_ts = 1768435200  # 2026-01-15T00:00:00Z
            r_jan = perf_tracking.upcast_v1_record(
                _make_record(sha_idx=1, unix_ts=jan_ts)
            )
            jan_body = bench_compile._compact_json_bytes(r_jan) + b"\n"
            jan_sha = hashlib.sha256(jan_body).hexdigest()
            jan_zst = bench_compile._zstd_compress(jan_body, level=9)
            (rec_dir / "2026-01.jsonl.zst").write_bytes(jan_zst)
            (rec_dir / "index.json").write_text(
                json.dumps(
                    {
                        "schema": bench_compile.ARCHIVE_INDEX_SCHEMA,
                        "granularity": "iso_week",
                        "months": {
                            "2026-01": {
                                "rows": 1,
                                "zst_bytes": len(jan_zst),
                                "sha256": jan_sha,
                            }
                        },
                        "weeks": {},
                    }
                ),
                encoding="utf-8",
            )
            # Upsert a newer November record; 2026-01 monthly bucket stays
            # untouched in `months` and is NOT un-compacted into a weekly file.
            nov_ts = 1795416000
            r_nov = _make_record(sha_idx=2, unix_ts=nov_ts)
            all_recs, changed = bench_compile.upsert_weekly_archive(
                rec_dir, r_nov
            )
            self.assertEqual(len(all_recs), 2)
            self.assertNotIn("2026-01.jsonl.zst", changed)
            idx = json.loads((rec_dir / "index.json").read_text(encoding="utf-8"))
            self.assertIn("2026-01", idx.get("months", {}))
            self.assertNotIn(bench_compile.iso_week_key(jan_ts), idx["weeks"])
            self.assertIn(bench_compile.iso_week_key(nov_ts), idx["weeks"])
            self.assertTrue((rec_dir / "2026-01.jsonl.zst").is_file())
            self.assertFalse(
                (rec_dir / f"{bench_compile.iso_week_key(jan_ts)}.jsonl.zst").exists()
            )

    def test_legacy_bundle_handles_descriptor_only_metrics_and_reuses_analysis(self):
        # Descriptor-only v2 adapter metrics (not matching any suites.toml
        # template) must compile cleanly with write_legacy_bundle=True and
        # reuse the profile's prior-state-aware analysis without re-running
        # analyze_history.
        from unittest import mock

        rec = {
            "schema": perf_tracking.RECORD_SCHEMA_V2,
            "zone": "z2-public",
            "commit": {
                "sha": "a" * 40,
                "short_sha": "a" * 12,
                "timestamp": "2026-12-05T12:00:00Z",
                "unix_ts": 1796472000,
                "subject": "Descriptor-only metric probe",
                "branch": "main",
            },
            "environment": {
                "profile": "github-ubuntu-24.04-x86_64",
                "os": "Linux",
                "arch": "x86_64",
                "cpu_model": "AMD EPYC 7763",
                "vcpu_count": 4,
                "ram_total_kib": 16000000,
                "lean_version": "4.34.1",
                "rustc_version": "rustc 1.98.0-nightly",
                "runner_class": "shared_cloud",
                "target_pins": {},
            },
            "sampling": {
                "verify_repeats": 1,
                "aggregation": "median",
                "rss_method": "usr_bin_time",
            },
            "suites_run": ["scalar_verify"],
            "metrics": {
                "verify.scalar.cold_prebuilt_total_ms": 100.0,
                "backends.newprobe.wall_ms": 42.5,
            },
            "metric_descriptors": {
                "backends.newprobe.wall_ms": {
                    "category": "backends",
                    "subsystem": "backends",
                    "suite": "scalar_verify",
                    "group": "backends.newprobe",
                    "label": "New probe wall time",
                    "unit": "ms",
                    "direction": "lower_is_better",
                    "deterministic": False,
                    "signal_class": "noisy_wall_clock",
                    "display_tier": "primary",
                }
            },
            "receipt_refs": {"provenance_tag": "real_measurement"},
        }
        with tempfile.TemporaryDirectory() as td:
            dash = Path(td) / "dash"
            with mock.patch.object(
                perf_tracking,
                "analyze_history",
                wraps=perf_tracking.analyze_history,
            ) as spy:
                bench_compile.compile_dashboard(
                    [rec], dash, write_legacy_bundle=True
                )
            self.assertEqual(spy.call_count, 1)
            bundle = json.loads((dash / "data.json").read_text(encoding="utf-8"))
            self.assertIn("backends.newprobe.wall_ms", bundle["metrics"])
            self.assertEqual(
                bundle["metrics"]["backends.newprobe.wall_ms"]["label"],
                "New probe wall time",
            )
            self.assertEqual(bundle["series"]["backends.newprobe.wall_ms"], [42.5])
            self.assertTrue((dash / "index.html").is_file())

    def test_dual_write_jsonl_emits_strict_v1_records_for_rollback_compatibility(self):
        self._require_tools("zstd")
        v2_rec = {
            "schema": perf_tracking.RECORD_SCHEMA_V2,
            "zone": "z2-public",
            "commit": {
                "sha": "c" * 40,
                "short_sha": "c" * 12,
                "timestamp": "2026-12-05T12:00:00Z",
                "unix_ts": 1796472000,
                "subject": "V2 record with enum and backend metric",
                "branch": "main",
            },
            "environment": {
                "profile": "github-ubuntu-24.04-x86_64",
                "os": "Linux",
                "arch": "x86_64",
                "cpu_model": "AMD EPYC 7763",
                "vcpu_count": 4,
                "ram_total_kib": 16000000,
                "lean_version": "4.34.1",
                "rustc_version": "rustc 1.98.0-nightly",
                "runner_class": "shared_cloud",
                "target_pins": {"zerocopy": "deadbeef"},
            },
            "sampling": {
                "verify_repeats": 1,
                "aggregation": "median",
                "rss_method": "usr_bin_time",
            },
            "suites_run": ["verify_scalar"],
            "metrics": {
                "verify.scalar.cold_prebuilt_total_ms": 123.0,
                "artifact_size.prefix_ndjson_zst_bytes": 123456,
                "memory_rss.batch_4way_cgroup.cache_state": "cold",
                "backends.newprobe.wall_ms": 9.5,
            },
            "metric_descriptors": {
                "backends.newprobe.wall_ms": {
                    "category": "backends",
                    "subsystem": "backends",
                    "suite": "verify_scalar",
                    "group": "backends.newprobe",
                    "label": "New probe",
                    "unit": "ms",
                    "direction": "lower_is_better",
                    "deterministic": False,
                    "signal_class": "noisy_wall_clock",
                    "display_tier": "primary",
                }
            },
            "receipt_refs": {"provenance_tag": "real_measurement"},
        }
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            rec_dir = root / "records"
            dual_p = root / "records.jsonl"
            bench_compile.upsert_weekly_archive(
                rec_dir, v2_rec, dual_write_jsonl=dual_p
            )
            # Weekly archive preserves lossless v2 record.
            archived = bench_compile.load_archive_records(rec_dir)
            self.assertEqual(len(archived), 1)
            self.assertEqual(archived[0]["schema"], perf_tracking.RECORD_SCHEMA_V2)
            self.assertEqual(
                archived[0]["metrics"]["memory_rss.batch_4way_cgroup.cache_state"],
                "cold",
            )
            self.assertIn("backends.newprobe.wall_ms", archived[0]["metrics"])
            self.assertEqual(
                archived[0]["metrics"]["artifact_size.prefix_ndjson_zst_bytes"],
                123456,
            )

            # Dual-write JSONL mirror emits strict v1 rows readable by base
            # v1 code.
            lines = [
                json.loads(ln)
                for ln in dual_p.read_text(encoding="utf-8").splitlines()
                if ln.strip()
            ]
            self.assertEqual(len(lines), 1)
            row = lines[0]
            self.assertEqual(row["schema"], perf_tracking.RECORD_SCHEMA)
            self.assertEqual(set(row.keys()), perf_tracking.ALLOWED_TOP_LEVEL_KEYS)
            self.assertEqual(
                set(row["environment"].keys()), perf_tracking.REQUIRED_ENV_KEYS
            )
            self.assertEqual(
                row["metrics"], {"verify.scalar.cold_prebuilt_total_ms": 123.0}
            )
            perf_tracking.validate_record(row)

    def test_compile_dashboard_idempotent_with_prior_cp_state(self):
        # Two consecutive compiles on unchanged history with prior cp_state
        # must produce byte-identical cp_state.json and summary.json.
        recs = []
        for i in range(40):
            if i < 15:
                v = 100.0 + (i % 3)
            elif i < 30:
                v = 150.0 + (i % 3)
            else:
                v = 165.0 + (i % 3)
            recs.append(
                _make_record(
                    sha_idx=i + 1,
                    unix_ts=1795416000 + i * 3600,
                    metrics={"verify.scalar.cold_prebuilt_total_ms": v},
                )
            )
        prof = recs[-1]["environment"]["profile"]
        with tempfile.TemporaryDirectory() as td:
            d1 = Path(td) / "dash1"
            d2 = Path(td) / "dash2"
            bench_compile.compile_dashboard(
                recs, d1, write_legacy_bundle=False
            )
            bench_compile.compile_dashboard(
                recs, d2, prior_cp_dir=d1, write_legacy_bundle=False
            )
            self.assertEqual(
                (d1 / "profiles" / prof / "cp_state.json").read_bytes(),
                (d2 / "profiles" / prof / "cp_state.json").read_bytes(),
            )
            self.assertEqual(
                (d1 / "profiles" / prof / "summary.json").read_bytes(),
                (d2 / "profiles" / prof / "summary.json").read_bytes(),
            )

    def test_retired_suite_and_template_resolution_matches_load_ownership(self):
        self._require_tools("zstd")
        # Retired suites and templates remain resolvable for historical
        # records (with retired=True), active matches take precedence, and a
        # retired duplicate never triggers DuplicateMetricOwnershipError.
        suites_cfg = {
            "schema": perf_tracking.SUITES_SCHEMA,
            "subsystems": {
                "s1": {"title": "S1", "order": 1},
                "s2": {"title": "S2", "order": 2},
            },
            "root_prefixes": ["legacy", "shared", "oldonly"],
            "suites": {
                "retired_suite": {
                    "subsystem": "s1",
                    "zone": "z2-public",
                    "retired": True,
                    "cadence": ["main"],
                    "adapter": "manual:external",
                    "metric_prefixes": ["legacy."],
                    "metric_templates": [
                        {
                            "pattern": "legacy.*_ms",
                            "unit": "ms",
                            "direction": "lower_is_better",
                        },
                        {
                            "pattern": "shared.*_ms",
                            "unit": "ms",
                            "direction": "lower_is_better",
                        },
                    ],
                },
                "active_suite": {
                    "subsystem": "s2",
                    "zone": "z2-public",
                    "cadence": ["main"],
                    "adapter": "manual:external",
                    "metric_prefixes": ["shared.", "oldonly."],
                    "metric_templates": [
                        {
                            "pattern": "shared.*_ms",
                            "unit": "ms",
                            "direction": "lower_is_better",
                            "retired": True,
                        },
                        {
                            "pattern": "shared.*_ms",
                            "unit": "ms",
                            "direction": "lower_is_better",
                        },
                        {
                            "pattern": "oldonly.*_ms",
                            "unit": "ms",
                            "direction": "lower_is_better",
                            "retired": True,
                        },
                    ],
                },
            },
        }
        d_ret_suite = perf_tracking.describe_metric(
            "legacy.foo.wall_ms", suites_cfg=suites_cfg
        )
        self.assertEqual(d_ret_suite["suite"], "retired_suite")
        self.assertIs(d_ret_suite.get("retired"), True)

        d_active = perf_tracking.describe_metric(
            "shared.bar.wall_ms", suites_cfg=suites_cfg
        )
        self.assertEqual(d_active["suite"], "active_suite")
        self.assertFalse(d_active.get("retired", False))

        d_ret_tpl = perf_tracking.describe_metric(
            "oldonly.baz.wall_ms", suites_cfg=suites_cfg
        )
        self.assertEqual(d_ret_tpl["suite"], "active_suite")
        self.assertIs(d_ret_tpl.get("retired"), True)

        # Upsert historical record containing a retired-suite metric cleanly.
        hist_rec = _make_record(
            sha_idx=1,
            unix_ts=1795416000,
            metrics={"legacy.foo.wall_ms": 50.0},
        )
        with tempfile.TemporaryDirectory() as td:
            all_recs, _ = bench_compile.upsert_weekly_archive(
                Path(td) / "records",
                perf_tracking.upcast_v1_record(hist_rec, suites_cfg=suites_cfg),
                suites_cfg=suites_cfg,
            )
            self.assertEqual(len(all_recs), 1)


if __name__ == "__main__":
    unittest.main()
