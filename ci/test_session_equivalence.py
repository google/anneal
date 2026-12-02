#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/session_equivalence.py`."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import anneal_ci_lib  # noqa: E402
import session_equivalence  # noqa: E402


def _sample_receipt(
    *,
    status: str = "selected_unit_verified",
    capture_ms: int = 10,
    con_ron_ms: int = 25,
    artifacts: str | None = "/tmp/run-a",
    axiom: str = "propext",
) -> dict:
    rec = {
        "schema_version": 3,
        "status": status,
        "taint_reasons": [],
        "request_sha256": "a" * 64,
        "timing_ms": {"capture": capture_ms, "proof_and_audit": 100, "total": 110},
        "audit": {
            "axioms": [axiom],
            "replay": True,
            "exactType": True,
            "sources": [
                {
                    "module": "Proof",
                    "artifacts": [{"sha256": "b" * 64}],
                }
            ],
            "timingMs": {"conRon": con_ron_ms, "total": 50},
        },
    }
    if artifacts is not None:
        rec["artifacts"] = artifacts
    return rec


class SessionEquivalenceTests(unittest.TestCase):
    def test_normalize_receipt_strips_timing_and_volatile_keys(self) -> None:
        r1 = _sample_receipt(capture_ms=10, con_ron_ms=25, artifacts="/tmp/a")
        r2 = _sample_receipt(capture_ms=999, con_ron_ms=1, artifacts="/tmp/b")
        self.assertEqual(
            session_equivalence.normalize_receipt(r1),
            session_equivalence.normalize_receipt(r2),
        )
        # Nested audit.sources[].artifacts digests must be preserved so
        # compiled-artifact contamination is never masked.
        norm = session_equivalence.normalize_receipt(r1)
        self.assertNotIn("artifacts", norm)
        self.assertEqual(
            norm["audit"]["sources"][0]["artifacts"],
            [{"sha256": "b" * 64}],
        )

    def test_compare_does_not_ignore_unlisted_provenance_keys(self) -> None:
        r_base = _sample_receipt()
        r_extra = _sample_receipt()
        r_extra["audit"]["prefixSeal"] = "unreviewed-field"
        mismatches = session_equivalence.compare_unit_results(
            session_equivalence.UnitRunResult("u1", 0, r_base, 1.0),
            session_equivalence.UnitRunResult("u1", 0, r_extra, 1.0),
            mode_label="batch",
        )
        self.assertTrue(
            any("normalized receipt mismatch" in m for m in mismatches),
            mismatches,
        )

    def test_compare_detects_nested_artifact_digest_mutation(self) -> None:
        r_base = _sample_receipt()
        r_tampered = _sample_receipt()
        r_tampered["audit"]["sources"][0]["artifacts"][0]["sha256"] = "c" * 64
        mismatches = session_equivalence.compare_unit_results(
            session_equivalence.UnitRunResult("u1", 0, r_base, 1.0),
            session_equivalence.UnitRunResult("u1", 0, r_tampered, 1.0),
            mode_label="batch",
        )
        self.assertTrue(
            any("normalized receipt mismatch" in m for m in mismatches),
            mismatches,
        )

    def test_compare_detects_ms_named_module_identity_mutation(self) -> None:
        r_base = _sample_receipt()
        r_base["audit"]["moduleIdentities"] = {
            "Proof.Helper_ms": {"sha256": "d" * 64},
            "Spec.ParamsMs": {"sha256": "e" * 64},
        }
        r_tampered = json.loads(json.dumps(r_base))
        r_tampered["audit"]["moduleIdentities"]["Proof.Helper_ms"]["sha256"] = (
            "f" * 64
        )
        mismatches = session_equivalence.compare_unit_results(
            session_equivalence.UnitRunResult("u1", 0, r_base, 1.0),
            session_equivalence.UnitRunResult("u1", 0, r_tampered, 1.0),
            mode_label="batch",
        )
        self.assertTrue(
            any("normalized receipt mismatch" in m for m in mismatches),
            mismatches,
        )
        r_tampered2 = json.loads(json.dumps(r_base))
        r_tampered2["audit"]["moduleIdentities"]["Spec.ParamsMs"]["sha256"] = (
            "0" * 64
        )
        mismatches2 = session_equivalence.compare_unit_results(
            session_equivalence.UnitRunResult("u1", 0, r_base, 1.0),
            session_equivalence.UnitRunResult("u1", 0, r_tampered2, 1.0),
            mode_label="batch",
        )
        self.assertTrue(
            any("normalized receipt mismatch" in m for m in mismatches2),
            mismatches2,
        )

    def test_compare_detects_claim_field_mutation_negative_control(self) -> None:
        base = session_equivalence.UnitRunResult(
            unit_id="u1",
            exit_code=0,
            receipt=_sample_receipt(axiom="propext"),
            wall_seconds=1.0,
        )
        mutated = session_equivalence.UnitRunResult(
            unit_id="u1",
            exit_code=0,
            receipt=_sample_receipt(axiom="Classical.choice"),
            wall_seconds=0.8,
        )
        mismatches = session_equivalence.compare_unit_results(
            base, mutated, mode_label="batch"
        )
        self.assertTrue(mismatches, "mutated axiom must be reported as mismatch")
        self.assertTrue(
            any("normalized receipt mismatch" in m for m in mismatches),
            mismatches,
        )

    def test_compare_detects_verdict_flip_negative_control(self) -> None:
        base = session_equivalence.UnitRunResult(
            unit_id="u1",
            exit_code=0,
            receipt=_sample_receipt(status="selected_unit_verified"),
            wall_seconds=1.0,
        )
        rejected = session_equivalence.UnitRunResult(
            unit_id="u1",
            exit_code=1,
            receipt={
                "schema_version": 3,
                "status": "proof_failed",
                "phase": "audit",
                "detail": "rejected",
            },
            wall_seconds=0.5,
        )
        mismatches = session_equivalence.compare_unit_results(
            base, rejected, mode_label="batch"
        )
        self.assertTrue(
            any("exit code mismatch" in m for m in mismatches), mismatches
        )

    def test_run_equivalence_isolated_and_batch_with_stub_runner(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            req_a = root / "a/request.json"
            req_b = root / "b/request.json"
            req_a.parent.mkdir()
            req_b.parent.mkdir()
            req_a.write_text("{}\n", encoding="utf-8")
            req_b.write_text("{}\n", encoding="utf-8")
            targets = [
                session_equivalence.TargetUnit("unit_a", req_a, req_a.parent),
                session_equivalence.TargetUnit("unit_b", req_b, req_b.parent),
            ]
            receipts = {
                str(req_a): (0, _sample_receipt(capture_ms=11)),
                str(req_b): (
                    1,
                    {
                        "schema_version": 3,
                        "status": "proof_failed",
                        "phase": "audit",
                        "detail": "synthetic reject",
                    },
                ),
            }

            def fake_runner(cmd, *, cwd, env, timeout):
                if "--batch" in cmd:
                    manifest_idx = cmd.index("--batch") + 1
                    manifest = json.loads(
                        Path(cmd[manifest_idx]).read_text(encoding="utf-8")
                    )
                    unit_entries = []
                    for u in manifest["units"]:
                        rc, rec = receipts[u["request"]]
                        rec_copy = json.loads(json.dumps(rec))
                        if "timing_ms" in rec_copy:
                            rec_copy["timing_ms"]["capture"] = 999
                        Path(u["receipt_out"]).write_text(
                            json.dumps(rec_copy) + "\n", encoding="utf-8"
                        )
                        Path(u["timing_sidecar_out"]).write_text(
                            json.dumps(
                                {
                                    "schema_version": 1,
                                    "status": rec_copy["status"],
                                    "subprocess_count": 9,
                                }
                            )
                            + "\n",
                            encoding="utf-8",
                        )
                        unit_entries.append(
                            {
                                "id": u["id"],
                                "exit_code": rc,
                                "status": rec_copy["status"],
                                "receipt": rec_copy,
                            }
                        )
                    payload = {
                        "schema_version": 1,
                        "mode": "batch",
                        "batch_jobs": 1,
                        "unit_count": len(unit_entries),
                        "passed_count": 1,
                        "failed_count": 1,
                        "elapsed_ms": 50,
                        "units": unit_entries,
                    }
                    return subprocess.CompletedProcess(
                        cmd, 1, stdout=json.dumps(payload), stderr=""
                    )
                req_idx = cmd.index("--request") + 1
                rc, rec = receipts[cmd[req_idx]]
                if "--timing-sidecar-out" in cmd:
                    so_idx = cmd.index("--timing-sidecar-out") + 1
                    Path(cmd[so_idx]).write_text(
                        json.dumps(
                            {
                                "schema_version": 1,
                                "status": rec["status"],
                                "subprocess_count": 11,
                            }
                        )
                        + "\n",
                        encoding="utf-8",
                    )
                return subprocess.CompletedProcess(
                    cmd, rc, stdout=json.dumps(rec), stderr=""
                )

            report = session_equivalence.run_equivalence(
                base_cli=root / "cargo-anneal",
                candidate_cli=root / "cargo-anneal",
                targets=targets,
                modes=("isolated", "batch"),
                batch_jobs=2,
                runner=fake_runner,
            )
            self.assertTrue(report["equivalent"], report)
            self.assertEqual(report["unit_count"], 2)
            self.assertEqual(
                report["modes"]["isolated"]["units"]["unit_a"]["timing_sidecar"][
                    "subprocess_count"
                ],
                11,
            )
            self.assertEqual(
                report["modes"]["batch"]["units"]["unit_a"]["timing_sidecar"][
                    "subprocess_count"
                ],
                9,
            )
            self.assertEqual(
                report["modes"]["batch"]["units"]["unit_b"]["candidate_exit_code"],
                1,
            )

    def test_run_batch_mode_rejects_embedded_vs_disk_receipt_mismatch(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            req_a = root / "a/request.json"
            req_a.parent.mkdir()
            req_a.write_text("{}\n", encoding="utf-8")
            targets = [
                session_equivalence.TargetUnit("unit_a", req_a, req_a.parent)
            ]

            def divergent_runner(cmd, *, cwd, env, timeout):
                manifest = json.loads(
                    Path(cmd[cmd.index("--batch") + 1]).read_text(
                        encoding="utf-8"
                    )
                )
                u = manifest["units"][0]
                disk_rec = _sample_receipt(axiom="propext")
                embedded_rec = _sample_receipt(axiom="Classical.choice")
                Path(u["receipt_out"]).write_text(
                    json.dumps(disk_rec) + "\n", encoding="utf-8"
                )
                payload = {
                    "schema_version": 1,
                    "mode": "batch",
                    "batch_jobs": 1,
                    "unit_count": 1,
                    "passed_count": 1,
                    "failed_count": 0,
                    "elapsed_ms": 10,
                    "units": [
                        {
                            "id": u["id"],
                            "exit_code": 0,
                            "status": "selected_unit_verified",
                            "receipt": embedded_rec,
                        }
                    ],
                }
                return subprocess.CompletedProcess(
                    cmd, 0, stdout=json.dumps(payload), stderr=""
                )

            with self.assertRaisesRegex(
                RuntimeError, "on-disk receipt_out differs"
            ):
                session_equivalence.run_batch_mode(
                    cli=root / "cargo-anneal",
                    targets=targets,
                    batch_jobs=1,
                    work_dir=root / "work",
                    runner=divergent_runner,
                )

    def test_parse_request_arg_rejects_unsafe_unit_ids(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            req = Path(tmp) / "request.json"
            req.write_text("{}\n", encoding="utf-8")
            for bad_id in ("../escape", "sub/unit", ".hidden", "a..b", ""):
                with self.assertRaises(ValueError, msg=f"id={bad_id!r}"):
                    session_equivalence.parse_request_arg(f"{bad_id}={req}")
            parsed = session_equivalence.parse_request_arg(f"unit_1.a-b={req}")
            self.assertEqual(parsed.unit_id, "unit_1.a-b")

    def test_run_batch_mode_rejects_wrong_proc_exit_duplicates_bool_and_counts(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            req_a = root / "a/request.json"
            req_a.parent.mkdir()
            req_a.write_text("{}\n", encoding="utf-8")
            targets = [
                session_equivalence.TargetUnit("unit_a", req_a, req_a.parent)
            ]

            def run_forged(proc_rc: int, mutator):
                work_dir = root / f"work_{proc_rc}_{id(mutator)}"

                def runner(cmd, *, cwd, env, timeout):
                    manifest = json.loads(
                        Path(cmd[cmd.index("--batch") + 1]).read_text(
                            encoding="utf-8"
                        )
                    )
                    u = manifest["units"][0]
                    rec = _sample_receipt()
                    Path(u["receipt_out"]).write_text(
                        json.dumps(rec) + "\n", encoding="utf-8"
                    )
                    payload = {
                        "schema_version": 1,
                        "mode": "batch",
                        "batch_jobs": 1,
                        "unit_count": 1,
                        "passed_count": 1,
                        "failed_count": 0,
                        "elapsed_ms": 10,
                        "units": [
                            {
                                "id": u["id"],
                                "exit_code": 0,
                                "status": "selected_unit_verified",
                                "receipt": rec,
                            }
                        ],
                    }
                    mutator(payload, rec)
                    return subprocess.CompletedProcess(
                        cmd, proc_rc, stdout=json.dumps(payload), stderr=""
                    )

                session_equivalence.run_batch_mode(
                    cli=root / "cargo-anneal",
                    targets=targets,
                    batch_jobs=1,
                    work_dir=work_dir,
                    runner=runner,
                )

            # Wrong process exit code: candidate exited 0 despite failing unit.
            def failing_unit_payload(payload, _rec):
                payload["passed_count"] = 0
                payload["failed_count"] = 1
                payload["units"][0]["exit_code"] = 1
                payload["units"][0]["status"] = "proof_failed"
                payload["units"][0]["receipt"]["status"] = "proof_failed"

            with self.assertRaisesRegex(
                RuntimeError, "batch process exit code 0 disagrees"
            ):
                run_forged(0, failing_unit_payload)

            # Wrong process exit code: process exited 2 with passing unit.
            with self.assertRaisesRegex(
                RuntimeError, "batch process exit code 2 disagrees"
            ):
                run_forged(2, lambda _p, _r: None)

            # Duplicate unit IDs overwriting an earlier failing entry.
            def dup_unit_payload(payload, rec):
                payload["units"] = [
                    {
                        "id": "unit_a",
                        "exit_code": 1,
                        "status": "proof_failed",
                        "receipt": _sample_receipt(status="proof_failed"),
                    },
                    {
                        "id": "unit_a",
                        "exit_code": 0,
                        "status": "selected_unit_verified",
                        "receipt": rec,
                    },
                ]

            with self.assertRaisesRegex(
                RuntimeError, "unit count mismatch|duplicate unit id"
            ):
                run_forged(0, dup_unit_payload)

            # Boolean exit_code (False == 0 in Python) must be rejected.
            def bool_exit_payload(payload, _rec):
                payload["units"][0]["exit_code"] = False

            with self.assertRaisesRegex(
                RuntimeError, "non-integer or negative exit_code"
            ):
                run_forged(0, bool_exit_payload)

            # Bad schema_version and mismatched counts must be rejected.
            with self.assertRaisesRegex(RuntimeError, "schema_version"):
                run_forged(
                    0, lambda p, _r: p.__setitem__("schema_version", 999)
                )
            with self.assertRaisesRegex(RuntimeError, "passed_count"):
                run_forged(0, lambda p, _r: p.__setitem__("passed_count", 0))

            # build_cargo_anneal_verify_batch_cmd rejects non-positive/bool
            # batch_jobs.
            for bad_jobs in (0, -2, False, True):
                with self.assertRaises(ValueError, msg=f"jobs={bad_jobs!r}"):
                    anneal_ci_lib.build_cargo_anneal_verify_batch_cmd(
                        cli=root / "cargo-anneal",
                        batch_manifest=root / "batch.json",
                        batch_jobs=bad_jobs,
                    )

            # validate_receipt_v3_envelope rejects boolean returncode=False.
            failures = anneal_ci_lib.validate_receipt_v3_envelope(
                {
                    "schema_version": 3,
                    "status": "selected_unit_verified",
                    "taint_reasons": [],
                    "elaboration_sandbox": "linux_bwrap_seccomp",
                },
                returncode=False,
            )
            self.assertIn("exit=False", failures)

            # Same-length 2-unit duplicate ID directly triggers duplicate guard.
            req_b = root / "b/request.json"
            req_b.parent.mkdir()
            req_b.write_text("{}\n", encoding="utf-8")
            two_targets = [
                session_equivalence.TargetUnit("unit_a", req_a, req_a.parent),
                session_equivalence.TargetUnit("unit_b", req_b, req_b.parent),
            ]

            def two_unit_dup_runner(cmd, *, cwd, env, timeout):
                rec = _sample_receipt()
                payload = {
                    "schema_version": 1,
                    "mode": "batch",
                    "batch_jobs": 1,
                    "unit_count": 2,
                    "passed_count": 2,
                    "failed_count": 0,
                    "elapsed_ms": 10,
                    "units": [
                        {
                            "id": "unit_a",
                            "exit_code": 0,
                            "status": "selected_unit_verified",
                            "receipt": rec,
                        },
                        {
                            "id": "unit_a",
                            "exit_code": 0,
                            "status": "selected_unit_verified",
                            "receipt": rec,
                        },
                    ],
                }
                return subprocess.CompletedProcess(
                    cmd, 0, stdout=json.dumps(payload), stderr=""
                )

            with self.assertRaisesRegex(RuntimeError, "duplicate unit id"):
                session_equivalence.run_batch_mode(
                    cli=root / "cargo-anneal",
                    targets=two_targets,
                    batch_jobs=1,
                    work_dir=root / "work_two_dup",
                    runner=two_unit_dup_runner,
                )

            # On-disk vs embedded JSON type divergence (True vs 1) must fail.
            def bool_int_disk_divergence(payload, _rec):
                payload["units"][0]["receipt"] = dict(
                    payload["units"][0]["receipt"],
                    schema_version=3.0,
                    audit=dict(
                        payload["units"][0]["receipt"]["audit"],
                        replay=1,
                    ),
                )

            with self.assertRaisesRegex(
                RuntimeError, "on-disk receipt_out differs"
            ):
                run_forged(0, bool_int_disk_divergence)

    def test_compare_unit_results_rejects_bool_int_float_type_divergence(
        self,
    ) -> None:
        base_rec = _sample_receipt()
        cand_rec = _sample_receipt()
        cand_rec["schema_version"] = 3.0
        cand_rec["audit"]["replay"] = 1
        cand_rec["audit"]["exactType"] = 1
        base = session_equivalence.UnitRunResult("u", 0, base_rec, 1.0)
        cand = session_equivalence.UnitRunResult("u", 0, cand_rec, 1.0)
        mismatches = session_equivalence.compare_unit_results(
            base, cand, mode_label="batch"
        )
        self.assertTrue(
            any("normalized receipt mismatch" in m for m in mismatches),
            mismatches,
        )
        # Boolean exit_code False must not match integer 0.
        bool_exit = session_equivalence.UnitRunResult(
            "u", False, _sample_receipt(), 1.0  # type: ignore[arg-type]
        )
        exit_mismatches = session_equivalence.compare_unit_results(
            base, bool_exit, mode_label="batch"
        )
        self.assertTrue(
            any("exit code mismatch" in m for m in exit_mismatches),
            exit_mismatches,
        )


if __name__ == "__main__":
    unittest.main()
