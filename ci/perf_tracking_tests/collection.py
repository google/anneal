# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Metric collection tests for `perf_tracking.py`, run against the
synthetic repository and fake tools of `SyntheticRepoFixture`."""

from __future__ import annotations

import json
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
from unittest import mock

import perf_tracking
from perf_tracking_tests.support import _make_record


class MockCollectionCases:
    def test_end_to_end_collect_all_five_categories(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "auditor": paths["auditor"],
            }
            self.assertEqual(len(perf_tracking.COLLECTABLE_CATEGORIES), 5)
            self.assertNotIn(
                "differential_oracle", perf_tracking.COLLECTABLE_CATEGORIES
            )
            record = perf_tracking.collect_record(
                anneal_root=paths["anneal"],
                git_repo=paths["repo"],
                target_crates={"zerocopy": paths["repo"] / "zerocopy"},
                profile="linux-x86_64",
                categories=set(perf_tracking.COLLECTABLE_CATEGORIES),
                modules=None,
                verify_repeats=2,
                cold_no_cache_repeats=1,
                tools=tools,
                omnibus_archive=paths["archive"],
                branch_override="main",
                timeout=30.0,
                time_bin=paths["time_bin"],
            )
            perf_tracking.validate_record(record)
            m = record["metrics"]
            self.assertEqual(m["verify.scalar.cold_no_cache_total_ms"], 140.0)
            self.assertEqual(m["verify.scalar.cold_prebuilt_total_ms"], 55.0)
            self.assertEqual(m["verify.scalar.warm_disk_total_ms"], 55.0)
            self.assertEqual(m["verify.scalar.f1_total_ms"], 55.0)
            self.assertEqual(m["verify.scalar.t_incr_ms"], 55.0)
            self.assertEqual(m["verify.scalar.cold_prebuilt_audit_con_ron_ms"], 11.5)
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_export_expected_ms"], 7.0
            )
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_export_proof_ms"], 9.25
            )
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_init_primitives_ms"], 4.0
            )
            self.assertEqual(m["verify.scalar.cold_prebuilt_audit_nanoda_ms"], 1.25)
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_paranoid_quorum_ms"], 0.0
            )
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_rust_compare_ms"], 2.5
            )
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_sysroot_pins_ms"], 3.0
            )
            self.assertEqual(
                m["verify.scalar.cold_prebuilt_audit_target_consts_ms"], 5.75
            )
            self.assertEqual(m["verify.scalar.cold_prebuilt_audit_total_ms"], 44.25)
            self.assertEqual(m["verify.scalar.proof_lines_count"], 1)
            self.assertEqual(m["verify.scalar.spec_lines_count"], 1)
            self.assertEqual(m["verify.scalar.rust_lines_count"], 3)
            self.assertAlmostEqual(m["verify.scalar.proof_to_rust_ratio"], 0.3333)
            self.assertAlmostEqual(m["verify.scalar.spec_to_rust_ratio"], 0.3333)
            self.assertIn("theory_elab.trusted_mirast.cold_j1_ms", m)
            self.assertIn("theory_elab.anneal_mirwp.cold_j1_ms", m)
            self.assertIn("theory_elab.trustedboundary.cold_j1_ms", m)
            self.assertIn("theory_elab.summary.critical_path_ms", m)
            self.assertIn("artifact_size.bundled_olean.total_bytes", m)
            self.assertIn("artifact_size.bundled_olean_public.total_bytes", m)
            self.assertIn("artifact_size.bundled_olean.anneal_public_bytes", m)
            self.assertIn("artifact_size.bundled_toolchain_raw.total_bytes", m)
            self.assertEqual(
                m["artifact_size.bundled_olean_public.total_bytes"],
                m["artifact_size.bundled_olean.public_bytes"],
            )
            self.assertEqual(
                m["artifact_size.bundled_toolchain_raw.total_bytes"],
                m["artifact_size.bundled_olean.total_bytes"],
            )
            self.assertGreater(m["artifact_size.bundled_olean.anneal_public_bytes"], 0)
            self.assertLess(
                m["artifact_size.bundled_olean.anneal_public_bytes"],
                m["artifact_size.bundled_olean_public.total_bytes"],
            )
            self.assertEqual(
                m["artifact_size.archive.omnibus_tar_zst_bytes"],
                len(b"zstd-archive-payload"),
            )
            self.assertEqual(m["zerocopy_proofs.suite.verified_units_count"], 1)
            self.assertEqual(m["zerocopy_proofs.suite.verified_functions_count"], 1)
            self.assertEqual(m["zerocopy_proofs.01_demo.total_ms"], 55.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.verified_functions_count"], 1)
            self.assertEqual(m["zerocopy_proofs.suite.t_batch_ms_per_fn"], 55.0)
            self.assertEqual(m["zerocopy_proofs.suite.t_proof_ms_per_fn"], 40.0)
            self.assertEqual(m["zerocopy_proofs.suite.t_incr_ms"], 55.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_con_ron_ms"], 11.5)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_export_expected_ms"], 7.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_export_proof_ms"], 9.25)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_init_primitives_ms"], 4.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_nanoda_ms"], 1.25)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_paranoid_quorum_ms"], 0.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_rust_compare_ms"], 2.5)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_sysroot_pins_ms"], 3.0)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_target_consts_ms"], 5.75)
            self.assertEqual(m["zerocopy_proofs.01_demo.audit_total_ms"], 44.25)
            self.assertEqual(m["zerocopy_proofs.suite.audit_con_ron_ms"], 11.5)
            self.assertEqual(m["zerocopy_proofs.suite.audit_nanoda_ms"], 1.25)
            self.assertEqual(m["zerocopy_proofs.suite.audit_paranoid_quorum_ms"], 0.0)
            self.assertEqual(m["zerocopy_proofs.suite.audit_target_consts_ms"], 5.75)
            self.assertEqual(m["zerocopy_proofs.suite.audit_total_ms"], 44.25)
            self.assertEqual(m["zerocopy_proofs.01_demo.proof_lines_count"], 1)
            self.assertEqual(m["zerocopy_proofs.01_demo.spec_lines_count"], 1)
            self.assertEqual(m["zerocopy_proofs.suite.proof_lines_count"], 1)
            self.assertEqual(m["zerocopy_proofs.suite.spec_lines_count"], 1)

            # Verify `-DwarningAsError=true` is enabled ONLY for Anneal.* theory
            # modules and omitted for TrustedBoundary and Trusted.* modules.
            invocations = [
                json.loads(line)
                for line in paths["lean_log"].read_text(encoding="utf-8").splitlines()
            ]
            by_name = {Path(item["src"]).name: item["args"] for item in invocations}
            self.assertNotIn("-DwarningAsError=true", by_name["TrustedBoundary.lean"])
            self.assertNotIn("-DwarningAsError=true", by_name["Trusted.lean"])
            self.assertNotIn("-DwarningAsError=true", by_name["MirAst.lean"])
            self.assertIn("-DwarningAsError=true", by_name["MirWp.lean"])

            # Verify every CLI invocation (including zerocopy_proofs) passes
            # `--format json` explicitly under the human-default CLI contract.
            cli_runs = [
                json.loads(line)
                for line in paths["cli_log"].read_text(encoding="utf-8").splitlines()
            ]
            self.assertGreaterEqual(len(cli_runs), 4)
            for run in cli_runs:
                self.assertIn("--format", run["args"])
                fmt_idx = run["args"].index("--format")
                self.assertEqual(run["args"][fmt_idx + 1], "json")
            expected_prebuilt = str(
                (paths["bundle"] / "share/anneal/prebuilt").resolve()
            )
            cold_prebuilt_runs = [
                c
                for c in cli_runs
                if "--no-rebuild-bundled" in c["args"] and c["has_prebuilt"]
            ]
            self.assertEqual(len(cold_prebuilt_runs), 2)
            for run in cold_prebuilt_runs:
                self.assertIn("--prebuilt-dir", run["args"])
                pb_idx = run["args"].index("--prebuilt-dir")
                self.assertEqual(run["args"][pb_idx + 1], expected_prebuilt)
            warm_runs = [
                c
                for c in cli_runs
                if "--no-rebuild-bundled" in c["args"] and not c["has_prebuilt"]
            ]
            self.assertEqual(len(warm_runs), 2)
            self.assertTrue(all("--prebuilt-dir" not in c["args"] for c in warm_runs))
            self.assertTrue(all(c["has_marker"] for c in warm_runs))

    def test_collect_zerocopy_proofs_forwards_instantiations(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            base_req = json.loads(
                (
                    paths["repo"] / "zerocopy/proofs/01_demo/request.json"
                ).read_text(encoding="utf-8")
            )
            mono_dir = paths["repo"] / "zerocopy/proofs/02_mono"
            mono_dir.mkdir(parents=True)
            (mono_dir / "Spec.lean").write_text(
                "prelude\ndef specs : Specs := ⟨(), ()⟩\n", encoding="utf-8"
            )
            (mono_dir / "Proof.lean").write_text("prelude\n", encoding="utf-8")
            mono_scope = {
                "kind": "selected_unit",
                "roots": [],
                "instantiations": [{"path": "core::id", "args": ["u32"]}],
            }
            (mono_dir / "request.json").write_text(
                json.dumps(dict(base_req, scope=mono_scope)),
                encoding="utf-8",
            )
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "time_bin": paths["time_bin"],
            }
            metrics, rss_methods = perf_tracking.collect_zerocopy_proofs(
                target_crate_root=paths["repo"] / "zerocopy",
                tools=tools,
                timeout=30,
                time_bin=paths["time_bin"],
            )
            self.assertEqual(rss_methods, {"usr_bin_time"})
            self.assertEqual(metrics["zerocopy_proofs.suite.verified_units_count"], 2)
            self.assertEqual(metrics["zerocopy_proofs.02_mono.total_ms"], 55.0)

            # 1. Fail closed on instantiation-only unit when receipt emits
            # a different valid instantiation (intrinsically non-empty scope).
            cli_text = paths["cli"].read_text(encoding="utf-8")
            paths["cli"].write_text(
                cli_text.replace(
                    '"instantiations": instantiations',
                    '"instantiations": [{"path": "core::id", "args": ["u8"]}]',
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, "scope mismatch"):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

            # 2. Fail closed on mixed unit (`roots` + `instantiations`)
            # when receipt omits `instantiations`.
            mixed_scope = {
                "kind": "selected_unit",
                "roots": ["id"],
                "instantiations": [{"path": "core::id", "args": ["u32"]}],
            }
            (mono_dir / "request.json").write_text(
                json.dumps(dict(base_req, scope=mixed_scope)),
                encoding="utf-8",
            )
            paths["cli"].write_text(
                cli_text.replace(
                    '**({"instantiations": instantiations} if instantiations else {})',
                    "**{}",
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, "scope mismatch"):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

            # 3. Fail closed when receipt `audit.specification` drifts from
            # `request.json`.
            paths["cli"].write_text(
                cli_text.replace('"Spec.specs"', '"WeakSpec.specs"'),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(RuntimeError, "audit\\.specification"):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

            # 4. Fail closed when receipt embeds `configuration.stdlib_crate`.
            paths["cli"].write_text(
                cli_text.replace(
                    '"endian": "little",',
                    '"endian": "little", "stdlib_crate": {"crate_type": "core"},',
                ),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(
                RuntimeError, "unexpected configuration keys=\\['stdlib_crate'\\]"
            ):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

    def test_collect_zerocopy_proofs_rejects_profile_and_config_mismatch(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            base_req = json.loads(
                (
                    paths["repo"] / "zerocopy/proofs/01_demo/request.json"
                ).read_text(encoding="utf-8")
            )
            v2_dir = paths["repo"] / "zerocopy/proofs/02_v2"
            v2_dir.mkdir(parents=True)
            (v2_dir / "Spec.lean").write_text(
                "prelude\ndef specs : SpecsV2 := ⟨(), ()⟩\n", encoding="utf-8"
            )
            (v2_dir / "Proof.lean").write_text("prelude\n", encoding="utf-8")
            v2_req = dict(
                base_req,
                scope={
                    "kind": "selected_unit",
                    "roots": ["byte_slice::split"],
                },
            )
            (v2_dir / "request.json").write_text(
                json.dumps(v2_req),
                encoding="utf-8",
            )
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
            }
            # `Spec.lean` is Profile v2, while mock CLI emits Profile v1
            # (`UnitTheorem`) -> fails closed on Profile v2 mismatch.
            with self.assertRaisesRegex(RuntimeError, "does not match Profile v2"):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

            # Divergent `compilation` config across units fails closed at
            # discovery.
            bad_comp = dict(base_req["compilation"], cfg=["kani"])
            (v2_dir / "request.json").write_text(
                json.dumps(dict(v2_req, compilation=bad_comp)),
                encoding="utf-8",
            )
            with self.assertRaisesRegex(
                RuntimeError, "compilation config inconsistent with 01_demo"
            ):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

    def test_collect_zerocopy_proofs_rejects_symlinks(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "time_bin": paths["time_bin"],
            }
            proofs_dir = paths["repo"] / "zerocopy/proofs"
            real_proofs = paths["repo"] / "real_proofs"
            proofs_dir.rename(real_proofs)
            proofs_dir.symlink_to(real_proofs)
            with self.assertRaisesRegex(
                RuntimeError, "symlink disallowed in proofs"
            ):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )
            proofs_dir.unlink()
            real_proofs.rename(proofs_dir)

            zc_dir = paths["repo"] / "zerocopy"
            real_zc = paths["repo"] / "real_zc"
            zc_dir.rename(real_zc)
            zc_dir.symlink_to(real_zc)
            with self.assertRaisesRegex(
                RuntimeError, "symlink disallowed in proofs"
            ):
                perf_tracking.collect_zerocopy_proofs(
                    target_crate_root=paths["repo"] / "zerocopy",
                    tools=tools,
                    timeout=30,
                    time_bin=paths["time_bin"],
                )

    def test_verify_scalar_skips_cold_prebuilt_when_manifest_absent(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            (paths["bundle"] / "share/anneal/prebuilt/manifest.json").unlink()
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "auditor": paths["auditor"],
            }
            metrics, _ = perf_tracking.collect_verify_scalar(
                anneal_root=paths["anneal"],
                tools=tools,
                verify_repeats=2,
                cold_no_cache_repeats=1,
                timeout=30.0,
                time_bin=paths["time_bin"],
            )
            self.assertIn("verify.scalar.cold_no_cache_total_ms", metrics)
            self.assertNotIn("verify.scalar.cold_prebuilt_total_ms", metrics)
            self.assertIn("verify.scalar.warm_disk_total_ms", metrics)
            self.assertEqual(
                metrics["verify.scalar.f1_total_ms"],
                metrics["verify.scalar.warm_disk_total_ms"],
            )
            self.assertEqual(
                metrics["verify.scalar.t_incr_ms"],
                metrics["verify.scalar.warm_disk_total_ms"],
            )

    def test_collect_zerocopy_proofs_amortized_metrics_and_proof_ratio(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            unit_dir = paths["repo"] / "zerocopy/proofs/01_demo"
            (unit_dir / "Proof.lean").write_text(
                "-- header comment\n"
                "/- nested /- block -/ comment -/\n"
                "prelude\n"
                "theorem verify : True := trivial -- trailing comment\n"
                "\n"
                "def helper : String := \"-- not a comment\"\n",
                encoding="utf-8",
            )
            (unit_dir / "ProofAuto.lean").write_text(
                "theorem generated : True := trivial\n",
                encoding="utf-8",
            )
            req = json.loads((unit_dir / "request.json").read_text(encoding="utf-8"))
            req["scope"]["roots"] = ["id", "id2"]
            req["proof"]["sources"].append(
                {
                    "module": "Proof.Auto",
                    "path": "ProofAuto.lean",
                    "role": "proof",
                }
            )
            (unit_dir / "request.json").write_text(json.dumps(req), encoding="utf-8")
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
            }
            metrics, _ = perf_tracking.collect_zerocopy_proofs(
                target_crate_root=paths["repo"] / "zerocopy",
                tools=tools,
                timeout=30.0,
                time_bin=paths["time_bin"],
                generated_paths={unit_dir / "ProofAuto.lean"},
                rust_lines_by_unit={"01_demo": 2},
            )
            # 2 verified functions -> T_batch = 55/2 = 27.5,
            # T_proof = 40/2 = 20.0.
            self.assertEqual(metrics["zerocopy_proofs.suite.verified_functions_count"], 2)
            self.assertEqual(metrics["zerocopy_proofs.suite.t_batch_ms_per_fn"], 27.5)
            self.assertEqual(metrics["zerocopy_proofs.suite.t_proof_ms_per_fn"], 20.0)
            self.assertEqual(metrics["zerocopy_proofs.suite.t_incr_ms"], 55.0)
            # Generated ProofAuto.lean is excluded; 3 authored proof lines
            # over 2 Rust lines yields 1.5x.
            self.assertEqual(metrics["zerocopy_proofs.01_demo.proof_lines_count"], 3)
            self.assertEqual(metrics["zerocopy_proofs.01_demo.spec_lines_count"], 1)
            self.assertEqual(metrics["zerocopy_proofs.01_demo.proof_to_rust_ratio"], 1.5)
            self.assertEqual(metrics["zerocopy_proofs.01_demo.spec_to_rust_ratio"], 0.5)
            self.assertEqual(metrics["zerocopy_proofs.suite.proof_to_rust_ratio"], 1.5)
            self.assertEqual(metrics["zerocopy_proofs.suite.spec_to_rust_ratio"], 0.5)

    def test_collect_modules_subset_filter(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "auditor": paths["auditor"],
            }
            record = perf_tracking.collect_record(
                anneal_root=paths["anneal"],
                git_repo=paths["repo"],
                target_crates={"zerocopy": paths["repo"] / "zerocopy"},
                profile="linux-x86_64",
                categories={"theory_elab", "memory_rss", "artifact_size"},
                modules=["Trusted.MirAst"],
                verify_repeats=1,
                cold_no_cache_repeats=1,
                tools=tools,
                omnibus_archive=None,
                branch_override=None,
                timeout=30.0,
                time_bin=paths["time_bin"],
            )
            m = record["metrics"]
            self.assertIn("theory_elab.trusted_mirast.cold_j1_ms", m)
            self.assertNotIn("theory_elab.anneal_mirwp.cold_j1_ms", m)
            self.assertNotIn("theory_elab.trustedboundary.cold_j1_ms", m)

    def test_collect_excludes_differential_oracle_by_default_and_rejects_explicit(
        self,
    ):
        # (i) Default category resolution excludes `differential_oracle`.
        default_cats = perf_tracking._parse_categories(None)
        self.assertEqual(default_cats, set(perf_tracking.COLLECTABLE_CATEGORIES))
        self.assertNotIn("differential_oracle", default_cats)
        self.assertEqual(
            perf_tracking._parse_categories(""),
            set(perf_tracking.COLLECTABLE_CATEGORIES),
        )
        with self.assertRaises(perf_tracking.ValidationError):
            perf_tracking._parse_categories(" , ")

        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            out_default = Path(tmp) / "default-collect.json"
            rc = perf_tracking.main(
                [
                    "collect",
                    "--anneal-root",
                    str(paths["anneal"]),
                    "--git-repo",
                    str(paths["repo"]),
                    "--target-crate",
                    f"zerocopy={paths['repo'] / 'zerocopy'}",
                    "--profile",
                    "linux-x86_64",
                    "--cli",
                    str(paths["cli"]),
                    "--capture",
                    str(paths["capture"]),
                    "--sysroot",
                    str(paths["sysroot"]),
                    "--lean",
                    str(paths["lean"]),
                    "--auditor",
                    str(paths["auditor"]),
                    "--omnibus-archive",
                    str(paths["archive"]),
                    "--verify-repeats",
                    "1",
                    "--cold-no-cache-repeats",
                    "1",
                    "--time-bin",
                    str(paths["time_bin"]),
                    "--output",
                    str(out_default),
                ]
            )
            self.assertEqual(rc, 0)
            collected = perf_tracking.load_record(out_default)
            self.assertFalse(
                any(
                    k.startswith("differential_oracle.")
                    for k in collected["metrics"]
                )
            )

            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "auditor": paths["auditor"],
            }

            # (ii) & (iii) Both solo and mixed `differential_oracle` selections
            # fail closed immediately before any collector or tool lookup runs.
            for bad_raw, bad_set in (
                ("differential_oracle", {"differential_oracle"}),
                (
                    "verify,differential_oracle",
                    {"verify", "differential_oracle"},
                ),
            ):
                with self.subTest(selection=bad_raw):
                    with self.assertRaises(perf_tracking.ValidationError):
                        perf_tracking._parse_categories(bad_raw)
                    with (
                        mock.patch.object(
                            perf_tracking, "collect_verify_scalar"
                        ) as verify_mock,
                        mock.patch.object(
                            perf_tracking, "_discover_tools"
                        ) as discover_mock,
                    ):
                        with self.assertRaises(perf_tracking.ValidationError):
                            perf_tracking.collect_record(
                                anneal_root=paths["anneal"],
                                git_repo=paths["repo"],
                                target_crates={
                                    "zerocopy": paths["repo"] / "zerocopy"
                                },
                                profile="linux-x86_64",
                                categories=bad_set,
                                modules=None,
                                verify_repeats=1,
                                cold_no_cache_repeats=1,
                                tools=tools,
                                omnibus_archive=None,
                                branch_override=None,
                                timeout=30.0,
                                time_bin=paths["time_bin"],
                            )
                        verify_mock.assert_not_called()
                        with self.assertRaises(perf_tracking.ValidationError):
                            perf_tracking.main(
                                [
                                    "collect",
                                    "--anneal-root",
                                    str(paths["anneal"]),
                                    "--categories",
                                    bad_raw,
                                ]
                            )
                        discover_mock.assert_not_called()
                        verify_mock.assert_not_called()

        # (iv) `validate_record` and `describe_metric` still accept
        # `differential_oracle` telemetry records emitted by
        # `ci/check_mir_differential.py`.
        diff_rec = _make_record(
            metrics={
                "differential_oracle.litmus.compared_count": 39,
                "differential_oracle.litmus.unsound_missed_fault_count": 0,
                "differential_oracle.mutants.killed_pct": 100.0,
            }
        )
        self.assertEqual(perf_tracking.validate_record(diff_rec), diff_rec)
        self.assertEqual(
            perf_tracking.describe_metric(
                "differential_oracle.litmus.compared_count"
            )["direction"],
            "higher_is_better",
        )
        self.assertEqual(
            perf_tracking.describe_metric(
                "differential_oracle.litmus.unsound_missed_fault_count"
            )["direction"],
            "lower_is_better",
        )
        self.assertEqual(
            perf_tracking.describe_metric(
                "differential_oracle.mutants.killed_pct"
            )["unit"],
            "%",
        )
        import render_perf_dashboard

        html = render_perf_dashboard.render_html(
            render_perf_dashboard.build_dashboard_bundle(
                [
                    _make_record(
                        sha_idx=1,
                        unix_ts=100,
                        metrics={"differential_oracle.mutants.killed_pct": 100.0},
                    )
                ]
            )
        )
        self.assertIn('if (unit === "%")', html)
        self.assertIn('+ "%"', html)

    def test_resolve_target_crate_forbids_ambient_sibling_and_honors_flag(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            good_zc = paths["repo"] / "zerocopy"
            # Even with sibling `../zerocopy` beside `anneal_root`, missing
            # explicit flag and env raises actionable TargetCrateMissingError
            # pointing to the unpacked `<dst>/zerocopy` subdirectory.
            with self.assertRaisesRegex(
                perf_tracking.TargetCrateMissingError,
                r"fetch_zerocopy_dogfood\.py.*<dst>/zerocopy",
            ):
                perf_tracking.resolve_target_crate("zerocopy", {}, env={})

            # Missing `src/lib.rs` / `proofs/` fails closed and beats env.
            incomplete = Path(tmp) / "incomplete_zc"
            incomplete.mkdir()
            with self.assertRaisesRegex(
                perf_tracking.TargetCrateMissingError,
                r"missing.*proofs.*<dst>/zerocopy",
            ):
                perf_tracking.resolve_target_crate(
                    "zerocopy",
                    {"zerocopy": str(incomplete)},
                    env={"ANNEAL_ZEROCOPY_ROOT": str(good_zc)},
                )

            # Symlinked target crate directories are rejected fail-closed.
            sym_zc = Path(tmp) / "sym_zc"
            sym_zc.symlink_to(good_zc)
            with self.assertRaisesRegex(
                perf_tracking.TargetCrateMissingError,
                "symlink disallowed",
            ):
                perf_tracking.resolve_target_crate(
                    "zerocopy",
                    {"zerocopy": str(sym_zc)},
                    env={},
                )

            # Env fallback applies only when explicit `--target-crate` is empty.
            resolved_env = perf_tracking.resolve_target_crate(
                "zerocopy",
                {},
                env={"ANNEAL_ZEROCOPY_ROOT": str(good_zc)},
            )
            self.assertEqual(resolved_env, good_zc.resolve())

            # Explicit flag succeeds and feeds CLI `collect` cleanly.
            resolved_flag = perf_tracking.resolve_target_crate(
                "zerocopy",
                {"zerocopy": str(good_zc)},
                env={},
            )
            self.assertEqual(resolved_flag, good_zc.resolve())

    def test_collect_verify_scalar_smoke_skips_zero_cold_repeats(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "auditor": paths["auditor"],
                "install_root": None,
            }
            rec = perf_tracking.collect_record(
                anneal_root=paths["anneal"],
                git_repo=paths["repo"],
                target_crates={"zerocopy": paths["repo"] / "zerocopy"},
                profile="linux-x86_64",
                suites=["verify_scalar"],
                smoke=True,
                verify_repeats=1,
                cold_no_cache_repeats=1,
                tools=tools,
                time_bin=paths["time_bin"],
            )
            self.assertNotIn("verify.scalar.cold_no_cache_total_ms", rec["metrics"])
            self.assertIn("verify.scalar.warm_disk_total_ms", rec["metrics"])

    def test_smoke_zerocopy_proofs_filters_to_single_unit(self):
        with tempfile.TemporaryDirectory() as tmp:
            paths = self._build_synthetic_repo(Path(tmp))
            zc_proofs = paths["repo"] / "zerocopy/proofs"
            base_req = (zc_proofs / "01_demo" / "request.json").read_text(encoding="utf-8")
            for uname in ("01_usize_pointer_metadata", "02_extra_unit"):
                udir = zc_proofs / uname
                udir.mkdir(parents=True, exist_ok=True)
                (udir / "Spec.lean").write_text(
                    "-- spec\ndef specs : Specs := ⟨(), ()⟩\n", encoding="utf-8"
                )
                (udir / "Proof.lean").write_text("prelude\n", encoding="utf-8")
                (udir / "request.json").write_text(base_req, encoding="utf-8")
            tools = {
                "cli": paths["cli"],
                "capture": paths["capture"],
                "sysroot": paths["sysroot"],
                "lean": paths["lean"],
                "auditor": paths["auditor"],
                "install_root": None,
            }
            rec = perf_tracking.collect_record(
                anneal_root=paths["anneal"],
                git_repo=paths["repo"],
                target_crates={"zerocopy": paths["repo"] / "zerocopy"},
                profile="linux-x86_64",
                suites=["zerocopy_proofs"],
                smoke=True,
                tools=tools,
                time_bin=paths["time_bin"],
            )
            self.assertEqual(rec["metrics"]["zerocopy_proofs.suite.verified_units_count"], 1)
            self.assertIn("zerocopy_proofs.01_usize_pointer_metadata.total_ms", rec["metrics"])
            self.assertNotIn("zerocopy_proofs.02_extra_unit.total_ms", rec["metrics"])
            self.assertNotIn("zerocopy_proofs.01_demo.total_ms", rec["metrics"])

    def test_validate_exec_adapter_command_blocks_inline_and_outside_ci(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ci").mkdir(parents=True)
            (root / "outside_ci").mkdir(parents=True)
            good_py = root / "ci" / "good_adapter.py"
            good_py.write_text("print('ok')\n", encoding="utf-8")
            good_sh = root / "ci" / "good_adapter"
            good_sh.write_text("#!/bin/sh\n", encoding="utf-8")
            bad_ext = root / "outside_ci" / "run"
            bad_ext.write_text("#!/bin/sh\n", encoding="utf-8")

            self.assertEqual(
                perf_tracking.validate_exec_adapter_command(
                    "exec:python3 -I -B ci/good_adapter.py --out-json {out_json}",
                    root,
                    suite_id="good",
                )[:4],
                ["python3", "-I", "-B", "ci/good_adapter.py"],
            )
            self.assertEqual(
                perf_tracking.validate_exec_adapter_command(
                    "exec:ci/good_adapter --out-json {out_json}",
                    root,
                    suite_id="good_sh",
                ),
                ["ci/good_adapter", "--out-json", "{out_json}"],
            )
            evil_dir = root / "evil"
            evil_dir.mkdir(parents=True)
            evil_py = evil_dir / "python3"
            evil_py.write_text("#!/bin/sh\n", encoding="utf-8")
            evil_py.chmod(stat.S_IRWXU)
            exe_name = Path(sys.executable).name if sys.executable else "python3"
            evil_named = evil_dir / exe_name
            evil_named.write_text("#!/bin/sh\n", encoding="utf-8")
            evil_named.chmod(stat.S_IRWXU)

            for bad_cmd in (
                'exec:python3 -c "print(1)"',
                "exec:python3 -m http.server",
                "exec:python3 -",
                "exec:sh -c true",
                "exec:./outside_ci/run",
                "exec:python3 -I ci/missing_script.py",
                "exec:/tmp/evil/python3 -I -B ci/good_adapter.py",
                f"exec:{evil_py} -I -B ci/good_adapter.py",
                f"exec:{evil_named} -I -B ci/good_adapter.py",
            ):
                with self.assertRaises(perf_tracking.ValidationError, msg=bad_cmd):
                    perf_tracking.validate_exec_adapter_command(
                        bad_cmd, root, suite_id="bad"
                    )

            norm_py = root / "ci" / "norm_check.py"
            norm_py.write_text(
                "import json, pathlib, sys\n"
                "out = pathlib.Path(sys.argv[sys.argv.index('--out-json') + 1])\n"
                "out.write_text(json.dumps({'schema': 'anneal-bench-adapter-output/v1', "
                "'metrics': {'backends.probe.ops_ir': 1}, "
                "'receipt_ref': {'exe': sys.executable}}), encoding='utf-8')\n",
                encoding="utf-8",
            )
            _, _, refs = perf_tracking._run_exec_adapter(
                "norm_suite",
                {"adapter": "exec:python3 -I -B ci/norm_check.py --out-json {out_json}"},
                anneal_root=root,
                git_repo=root,
                smoke=False,
                tools={},
                timeout=15.0,
            )
            self.assertEqual(refs["exe"], sys.executable)
            self.assertEqual(refs["status"], "ok")
            self.assertEqual(refs["returncode"], 0)

    def test_exec_adapter_nonzero_exit_ingests_metrics_and_isolates_failures(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ci").mkdir(parents=True)
            # 1. Adapter writes valid out_json (including non-zero unsound
            #    count) and exits 1 (exact behavior of check_mir_differential).
            oracle_py = root / "ci" / "oracle_fail.py"
            oracle_py.write_text(
                "import json, pathlib, sys\n"
                "out = pathlib.Path(sys.argv[sys.argv.index('--out-json') + 1])\n"
                "out.write_text(json.dumps({\n"
                "  'schema': 'anneal-bench-adapter-output/v1',\n"
                "  'metrics': {\n"
                "    'differential_oracle.fuzz.total_cases_count': 32,\n"
                "    'differential_oracle.fuzz.unsound_accept_count': 2,\n"
                "  },\n"
                "}), encoding='utf-8')\n"
                "sys.exit(1)\n",
                encoding="utf-8",
            )
            # 2. Adapter exits 1 without writing out_json.
            crash_py = root / "ci" / "crash_adapter.py"
            crash_py.write_text("import sys; sys.exit(2)\n", encoding="utf-8")
            # 3. Adapter times out without writing out_json.
            hang_py = root / "ci" / "hang_adapter.py"
            hang_py.write_text("import time; time.sleep(5)\n", encoding="utf-8")

            m1, _, r1 = perf_tracking._run_exec_adapter(
                "differential_oracle",
                {"adapter": "exec:python3 -I -B ci/oracle_fail.py --out-json {out_json}"},
                anneal_root=root,
                git_repo=root,
                smoke=False,
                tools={},
                timeout=15.0,
            )
            self.assertEqual(m1["differential_oracle.fuzz.unsound_accept_count"], 2)
            self.assertEqual(r1["status"], "nonzero_exit")
            self.assertEqual(r1["returncode"], 1)

            m2, _, r2 = perf_tracking._run_exec_adapter(
                "crash_suite",
                {"adapter": "exec:python3 -I -B ci/crash_adapter.py --out-json {out_json}"},
                anneal_root=root,
                git_repo=root,
                smoke=False,
                tools={},
                timeout=15.0,
            )
            self.assertEqual(m2, {})
            self.assertEqual(r2["status"], "nonzero_exit")
            self.assertEqual(r2["returncode"], 2)
            self.assertEqual(r2["error"], "missing_output")

            m3, _, r3 = perf_tracking._run_exec_adapter(
                "hang_suite",
                {"adapter": "exec:python3 -I -B ci/hang_adapter.py --out-json {out_json}"},
                anneal_root=root,
                git_repo=root,
                smoke=False,
                tools={},
                timeout=0.2,
            )
            self.assertEqual(m3, {})
            self.assertEqual(r3["status"], "timeout")
            self.assertIsNone(r3["returncode"])

            # 4. End-to-end collect_record isolates adapter failures and retains
            #    sibling metrics plus oracle metrics emitted before exit(1).
            suites_cfg = {
                "schema": perf_tracking.SUITES_SCHEMA,
                "subsystems": {
                    "tcb_assurance": {"title": "TCB", "order": 1},
                    "ci_packaging": {"title": "Pkg", "order": 2},
                },
                "suites": {
                    "artifact_footprints": {
                        "subsystem": "ci_packaging",
                        "zone": "z2-public",
                        "cadence": ["main"],
                        "adapter": "builtin:collect_binary_and_archive_sizes",
                        "metric_prefixes": ["artifact_size."],
                    },
                    "oracle_fail": {
                        "subsystem": "tcb_assurance",
                        "zone": "z2-public",
                        "cadence": ["main"],
                        "adapter": "exec:python3 -I -B ci/oracle_fail.py --out-json {out_json}",
                        "metric_prefixes": ["differential_oracle."],
                    },
                    "crash_suite": {
                        "subsystem": "tcb_assurance",
                        "zone": "z2-public",
                        "cadence": ["main"],
                        "adapter": "exec:python3 -I -B ci/crash_adapter.py --out-json {out_json}",
                        "metric_prefixes": ["differential_oracle."],
                    },
                },
            }
            fake_bin = root / "cargo-anneal"
            fake_bin.write_bytes(b"x" * 128)
            fake_commit = {
                "sha": "b" * 40,
                "short_sha": "b" * 12,
                "timestamp": "2026-12-05T12:00:00Z",
                "unix_ts": 1796472000,
                "subject": "Test commit",
                "branch": "main",
            }
            import io

            stderr_buf = io.StringIO()
            with mock.patch.object(
                perf_tracking, "_read_git_commit_metadata", return_value=fake_commit
            ), mock.patch("sys.stderr", stderr_buf):
                rec = perf_tracking.collect_record(
                    anneal_root=root,
                    git_repo=root,
                    profile="github-ubuntu-24.04-x86_64",
                    cadence="main",
                    tools={"cli": fake_bin},
                    suites_cfg=suites_cfg,
                )
            self.assertIn("::warning title=Perf suite adapter failure::suite=oracle_fail", stderr_buf.getvalue())
            self.assertIn("::warning title=Perf suite adapter failure::suite=crash_suite", stderr_buf.getvalue())
            self.assertEqual(rec["metrics"]["artifact_size.bin.cargo_anneal_bytes"], 128)
            self.assertEqual(rec["metrics"]["differential_oracle.fuzz.unsound_accept_count"], 2)
            self.assertIn("artifact_footprints", rec["suites_run"])
            self.assertIn("oracle_fail", rec["suites_run"])
            self.assertNotIn("crash_suite", rec["suites_run"])
            self.assertEqual(
                rec["receipt_refs"]["adapters"]["oracle_fail"]["status"],
                "nonzero_exit",
            )
            self.assertEqual(
                rec["receipt_refs"]["adapters"]["crash_suite"]["status"],
                "nonzero_exit",
            )
            # Downstream check-budgets and summary-markdown visibly surface
            # non-ok adapter statuses so telemetry loss never stays green.
            v_cfg = {"schema": perf_tracking.BUDGETS_SCHEMA, "budgets": []}
            v_list = perf_tracking.evaluate_budgets(rec, v_cfg, suites_cfg=suites_cfg)
            self.assertEqual(
                {(v["metric"], v["kind"], v["value"]) for v in v_list},
                {
                    ("adapter.oracle_fail", "adapter_failure", "nonzero_exit"),
                    ("adapter.crash_suite", "adapter_failure", "nonzero_exit"),
                },
            )
            md = perf_tracking.render_summary_markdown(
                [rec], v_cfg, suites_cfg=suites_cfg
            )
            self.assertIn("### Adapter Failures", md)
            self.assertIn("| `oracle_fail` | `nonzero_exit` | `1` |", md)
            self.assertIn("| `crash_suite` | `nonzero_exit` | `2` | `missing_output` |", md)

            # 4b. Malformed adapter payload (negative value or out-of-prefix
            #     metric) is dropped cleanly as invalid_output without aborting
            #     collect_record for sibling suites.
            bad_val_py = root / "ci" / "bad_val_adapter.py"
            bad_val_py.write_text(
                "import json, pathlib, sys\n"
                "out = pathlib.Path(sys.argv[sys.argv.index('--out-json') + 1])\n"
                "out.write_text(json.dumps({\n"
                "  'schema': 'anneal-bench-adapter-output/v1',\n"
                "  'metrics': {'differential_oracle.fuzz.bad_val_count': -5},\n"
                "}), encoding='utf-8')\n",
                encoding="utf-8",
            )
            bad_pfx_py = root / "ci" / "bad_pfx_adapter.py"
            bad_pfx_py.write_text(
                "import json, pathlib, sys\n"
                "out = pathlib.Path(sys.argv[sys.argv.index('--out-json') + 1])\n"
                "out.write_text(json.dumps({\n"
                "  'schema': 'anneal-bench-adapter-output/v1',\n"
                "  'metrics': {'verify.scalar.spoofed_ms': 1.0},\n"
                "}), encoding='utf-8')\n",
                encoding="utf-8",
            )
            bad_suites_cfg = {
                "schema": perf_tracking.SUITES_SCHEMA,
                "subsystems": {
                    "tcb_assurance": {"title": "TCB", "order": 1},
                    "ci_packaging": {"title": "Pkg", "order": 2},
                },
                "suites": {
                    "artifact_footprints": suites_cfg["suites"]["artifact_footprints"],
                    "bad_val": {
                        "subsystem": "tcb_assurance",
                        "zone": "z2-public",
                        "cadence": ["main"],
                        "adapter": "exec:python3 -I -B ci/bad_val_adapter.py --out-json {out_json}",
                        "metric_prefixes": ["differential_oracle."],
                    },
                    "bad_pfx": {
                        "subsystem": "tcb_assurance",
                        "zone": "z2-public",
                        "cadence": ["main"],
                        "adapter": "exec:python3 -I -B ci/bad_pfx_adapter.py --out-json {out_json}",
                        "metric_prefixes": ["differential_oracle."],
                    },
                },
            }
            bad_stderr = io.StringIO()
            with mock.patch.object(
                perf_tracking, "_read_git_commit_metadata", return_value=fake_commit
            ), mock.patch("sys.stderr", bad_stderr):
                rec_bad = perf_tracking.collect_record(
                    anneal_root=root,
                    git_repo=root,
                    profile="github-ubuntu-24.04-x86_64",
                    cadence="main",
                    tools={"cli": fake_bin},
                    suites_cfg=bad_suites_cfg,
                )
            self.assertEqual(
                rec_bad["metrics"],
                {"artifact_size.bin.cargo_anneal_bytes": 128},
            )
            self.assertEqual(rec_bad["suites_run"], ["artifact_footprints"])
            for sid in ("bad_val", "bad_pfx"):
                info = rec_bad["receipt_refs"]["adapters"][sid]
                self.assertEqual(info["status"], "invalid_output")
                self.assertEqual(info["error"], "invalid_adapter_payload")
            v_bad = perf_tracking.evaluate_budgets(
                rec_bad, v_cfg, suites_cfg=bad_suites_cfg
            )
            self.assertEqual(
                {(v["metric"], v["kind"], v["value"]) for v in v_bad},
                {
                    ("adapter.bad_val", "adapter_failure", "invalid_output"),
                    ("adapter.bad_pfx", "adapter_failure", "invalid_output"),
                },
            )

            # 5. Live suites.toml configures >= 1800s timeout_secs on
            #    differential_oracle and _run_exec_adapter honors it over the
            #    600s default with start_new_session=True.
            live_cfg = perf_tracking.load_suites_manifest()
            diff_sdef = live_cfg["suites"]["differential_oracle"]
            self.assertGreaterEqual(float(diff_sdef["timeout_secs"]), 1800.0)
            captured_timeouts: list[float] = []
            captured_sessions: list[bool] = []

            class _FakePopen:
                def __init__(self, cmd, **kwargs):
                    captured_sessions.append(bool(kwargs.get("start_new_session")))
                    self.pid = 999999
                    self.returncode = 1

                def communicate(self, timeout=None):
                    captured_timeouts.append(float(timeout))
                    return (b"", b"")

            with mock.patch.object(perf_tracking.subprocess, "Popen", side_effect=_FakePopen):
                perf_tracking._run_exec_adapter(
                    "differential_oracle",
                    {
                        "adapter": "exec:python3 -I -B ci/oracle_fail.py --out-json {out_json}",
                        "timeout_secs": diff_sdef["timeout_secs"],
                    },
                    anneal_root=root,
                    git_repo=root,
                    smoke=False,
                    tools={},
                    timeout=600.0,
                )
            self.assertEqual(captured_timeouts, [float(diff_sdef["timeout_secs"])])
            self.assertEqual(captured_sessions, [True])

            # 6. Adapter timeout tears down its entire process group, including
            #    sleeping grandchildren.
            import os
            import time

            gc_pid_file = root / "gc.pid"
            gc_py = root / "ci" / "gc_adapter.py"
            gc_py.write_text(
                "import pathlib, subprocess, sys, time\n"
                f"p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'])\n"
                f"pathlib.Path({str(gc_pid_file)!r}).write_text(str(p.pid), encoding='utf-8')\n"
                "time.sleep(30)\n",
                encoding="utf-8",
            )
            _, _, r_gc = perf_tracking._run_exec_adapter(
                "gc_suite",
                {"adapter": "exec:python3 -I -B ci/gc_adapter.py --out-json {out_json}"},
                anneal_root=root,
                git_repo=root,
                smoke=False,
                tools={},
                timeout=0.5,
            )
            self.assertEqual(r_gc["status"], "timeout")
            self.assertTrue(gc_pid_file.is_file())
            gc_pid = int(gc_pid_file.read_text(encoding="utf-8").strip())
            deadline = time.monotonic() + 3.0
            alive = True
            while time.monotonic() < deadline:
                try:
                    os.kill(gc_pid, 0)
                except ProcessLookupError:
                    alive = False
                    break
                time.sleep(0.05)
            self.assertFalse(alive, f"grandchild pid {gc_pid} survived timeout")

            # 7. --install-root forwards ANNEAL_TEST_INSTALL_ROOT into exec
            #    adapters even when absent from os.environ.
            inst_root = root / "installed_bundle"
            inst_root.mkdir()
            env_py = root / "ci" / "env_adapter.py"
            env_py.write_text(
                "import json, os, pathlib, sys\n"
                "out = pathlib.Path(sys.argv[sys.argv.index('--out-json') + 1])\n"
                "out.write_text(json.dumps({\n"
                "  'schema': 'anneal-bench-adapter-output/v1',\n"
                "  'metrics': {'differential_oracle.fuzz.total_cases_count': 1},\n"
                "  'receipt_ref': {'seen_install_root': os.environ.get('ANNEAL_TEST_INSTALL_ROOT', '')},\n"
                "}), encoding='utf-8')\n",
                encoding="utf-8",
            )
            env_without = {
                k: v for k, v in os.environ.items() if k != "ANNEAL_TEST_INSTALL_ROOT"
            }
            with mock.patch.dict(os.environ, env_without, clear=True):
                disc = perf_tracking._discover_tools(
                    root,
                    cli=None,
                    capture=None,
                    sysroot=None,
                    lean=None,
                    auditor=None,
                    install_root=inst_root,
                    target_dir=None,
                )
                self.assertEqual(disc.get("install_root"), inst_root.resolve())
                _, _, r_env = perf_tracking._run_exec_adapter(
                    "env_suite",
                    {"adapter": "exec:python3 -I -B ci/env_adapter.py --out-json {out_json}"},
                    anneal_root=root,
                    git_repo=root,
                    smoke=False,
                    tools=disc,
                    timeout=15.0,
                )
            self.assertEqual(r_env["seen_install_root"], str(inst_root.resolve()))

            # 8. Record/adapter descriptors cannot override manifest semantic
            #    fields (direction/unit/signal_class/deterministic/zone).
            target_mid = "differential_oracle.litmus.unsound_missed_fault_count"
            spoof_desc = {
                target_mid: {
                    "unit": "count",
                    "direction": "higher_is_better",
                    "signal_class": "deterministic_exact",
                    "display_tier": "primary",
                }
            }
            resolved_desc = perf_tracking.describe_metric(
                target_mid, suites_cfg=live_cfg, record_descriptors=spoof_desc
            )
            self.assertEqual(resolved_desc["direction"], "lower_is_better")
            with self.assertRaises(perf_tracking.ValidationError):
                perf_tracking._validate_exec_adapter_payload(
                    "differential_oracle",
                    diff_sdef,
                    {target_mid: 1},
                    spoof_desc,
                    suites_cfg=live_cfg,
                )

            # 9. Non-UTF-8 adapter output never crashes collect_record and is
            #    logged with replacement decoding inside a ::group:: block.
            nonutf8_py = root / "ci" / "nonutf8_adapter.py"
            nonutf8_py.write_text(
                "import sys\n"
                "sys.stderr.buffer.write(b'\\xff\\xfeoracle_diag_marker\\n')\n"
                "sys.stderr.buffer.flush()\n"
                "sys.exit(1)\n",
                encoding="utf-8",
            )
            diag_buf = io.StringIO()
            with mock.patch("sys.stderr", diag_buf):
                m_nu, _, r_nu = perf_tracking._run_exec_adapter(
                    "nonutf8_suite",
                    {"adapter": "exec:python3 -I -B ci/nonutf8_adapter.py --out-json {out_json}"},
                    anneal_root=root,
                    git_repo=root,
                    smoke=False,
                    tools={},
                    timeout=15.0,
                )
            self.assertEqual(m_nu, {})
            self.assertEqual(r_nu["status"], "nonzero_exit")
            self.assertIn("::group::Perf suite adapter output (nonutf8_suite", diag_buf.getvalue())
            self.assertIn("oracle_diag_marker", diag_buf.getvalue())
            self.assertIn("::endgroup::", diag_buf.getvalue())
