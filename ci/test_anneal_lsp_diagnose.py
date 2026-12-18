# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/anneal_lsp/diagnose.py`."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shlex
import sys
import tempfile
import threading
import time
import unittest
from unittest import mock

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

from anneal_lsp import diagnose as dg  # noqa: E402
from anneal_lsp import attribution as attr  # noqa: E402


class _FakeLsp:
    def __init__(self) -> None:
        self.closed = False

    def is_alive(self) -> bool:
        return True

    def notify(self, method: str, params: dict) -> None:
        pass

    def request(self, method: str, params: dict, timeout_s: float) -> dict:
        return {
            "rendered": (
                "frame : FrameState := { blockIdx := 0, stmtIdx := 2 }\n"
                "|- evalStepV2 p s = .done r"
            )
        }

    def close(self) -> None:
        self.closed = True


def _fake_worker_factory(
    scripted_steps: list[tuple[float, list[dict], list[dict]]],
):
    """Build a fake WorkspaceWorker emitting scripted fileProgress/diags."""

    class _FakeWorker:
        def __init__(self, ctx, **kwargs) -> None:
            self.ctx = ctx
            self.sandboxed = True
            self._cond = threading.Condition()
            self._docs: dict = {}
            self._prog: dict = {}
            self._diags: dict = {}
            self.lsp = _FakeLsp()
            self._stop = threading.Event()
            self._t = threading.Thread(target=self._run, daemon=True)
            self._t.start()

        def _run(self) -> None:
            for delay, prog, diags in scripted_steps:
                if self._stop.wait(delay):
                    return
                with self._cond:
                    for uri in list(self._docs):
                        self._prog[uri] = (1, prog)
                        self._diags[uri] = (1, 1, diags)
                    self._cond.notify_all()

        def open_document(self, path: Path, text: str) -> str:
            uri = dg.path_to_uri(path)
            with self._cond:
                self._docs[uri] = (1, text)
            return uri

        def wait_progress(
            self, uri: str, *, timeout_s: float = 0.05
        ) -> tuple[bool, object, list[dict] | None]:
            with self._cond:
                alive = self.lsp.is_alive()
                self._cond.wait(timeout=timeout_s)
                prog = self._prog.get(uri)
                dg_ent = self._diags.get(uri)
            return alive, prog, (
                list(dg_ent[2]) if dg_ent is not None else None
            )

        def diags(self, uri: str) -> list[dict]:
            with self._cond:
                dg_ent = self._diags.get(uri)
                return list(dg_ent[2]) if dg_ent is not None else []

        def close(self) -> None:
            self._stop.set()
            self.lsp.close()

    return _FakeWorker


class DiagnoseTests(unittest.TestCase):
    def test_pre_lsp_router_skips_server_on_replay_or_ndjson_timeouts(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            art = Path(td)
            (art / "authored").mkdir()
            (art / "authored/Proof.lean").write_text(
                "theorem ok : True := trivial\n", encoding="utf-8"
            )
            (art / "receipt.json").write_text(
                json.dumps(
                    {
                        "schema_version": 3,
                        "status": "tool_failed",
                        "phase": "sandbox-timeout",
                        "detail": (
                            "sandboxed child exceeded wall-clock timeout of 30s"
                        ),
                    }
                ),
                encoding="utf-8",
            )
            sidecar = art / "timing-sidecar.json"
            sidecar.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "status": "tool_failed",
                        "total_ms": 18560,
                        "phases_ms": {
                            "capture": 100,
                            "elaborate": 14100,
                            "audit": 3000,
                            "ndjson_total": 900,
                        },
                    }
                ),
                encoding="utf-8",
            )
            with mock.patch.object(
                dg,
                "WorkspaceWorker",
                side_effect=AssertionError("must skip LSP"),
            ):
                res = dg.diagnose_progress(
                    artifacts_dir=art, timing_sidecar=sidecar, caller_home=td
                )
            self.assertEqual(
                res["localization"]["status"], "timeout_in_replay_or_audit"
            )
            self.assertEqual(
                res["localization"]["timeout_subphase"], "ndjson_audit"
            )
            self.assertFalse(res["localization"]["sandboxed"])
            self.assertIn(
                "lean_elab_ms=14100ms", res["remediation"]["summary"]
            )

    def test_proof_attribution_and_hardened_sidecar(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            art = Path(td)
            (art / "capture").mkdir()
            (art / "authored").mkdir()
            cap = {
                "program": {
                    "bodies": [
                        {"identity": "crate::generic::<i32>"},
                        {"identity": "crate::generic::<u64>"},
                    ]
                },
                "selected": [
                    {
                        "body_index": 0,
                        "def_id": 188,
                        "path": "crate::generic",
                    },
                    {
                        "body_index": 1,
                        "def_id": 188,
                        "path": "crate::generic",
                    },
                ],
            }
            cap_bytes = json.dumps(cap).encode("utf-8")
            (art / "capture/capture.json").write_bytes(cap_bytes)
            cap_sha = hashlib.sha256(cap_bytes).hexdigest()

            proof_text = (
                "def prefixSlice := Captured.program.bodies.take 1\n"
                "theorem second_ok : True := by\n"
                "  have _ := Captured.body_1\n"
                "  trivial\n"
            )
            proof_path = art / "authored/Proof.lean"
            proof_path.write_text(proof_text, encoding="utf-8")

            sidecar_path = art / "capture/capture_spans_v1.json"
            # Missing sidecar -> closed status "missing".
            attr_miss = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=3,
            )
            self.assertEqual(attr_miss["span_map_status"], "missing")
            self.assertEqual(
                attr_miss["items"][0]["canonical_item_path"],
                "crate::generic::<u64>",
            )

            # Non-string capture_sha256 -> "invalid_sidecar".
            sidecar_path.write_text(
                json.dumps({"capture_sha256": 123, "bodies": {}}),
                encoding="utf-8",
            )
            meta_bad, doc_bad = attr.read_capture_spans_sidecar(
                sidecar_path, cap_sha, art
            )
            self.assertEqual(meta_bad["span_map_status"], "invalid_sidecar")
            self.assertIsNone(doc_bad)

            # Symlinked capture/ directory -> "invalid_sidecar".
            real_cap = art / "capture_real"
            real_cap.mkdir()
            good_sc = {
                "capture_sha256": cap_sha,
                "bodies": {
                    "crate::generic::<u64>": {
                        "fn_span": {
                            "origin": "local",
                            "file": "src/lib.rs",
                            "lo_line": 10,
                            "lo_col": 1,
                        },
                        "blocks": {
                            "0": {
                                "stmts": {
                                    "0": {
                                        "origin": "local",
                                        "file": "src/lib.rs",
                                        "lo_line": 11,
                                        "lo_col": 5,
                                    },
                                    "2": {"origin": "dummy"},
                                },
                                "terminator": {
                                    "origin": "local",
                                    "file": "src/lib.rs",
                                    "lo_line": 12,
                                    "lo_col": 5,
                                },
                            }
                        },
                    }
                },
            }
            (real_cap / "capture_spans_v1.json").write_text(
                json.dumps(good_sc), encoding="utf-8"
            )
            os.symlink(real_cap, art / "capture_link")
            meta_sym, doc_sym = attr.read_capture_spans_sidecar(
                art / "capture_link/capture_spans_v1.json", cap_sha, art
            )
            self.assertEqual(meta_sym["span_map_status"], "invalid_sidecar")
            self.assertIsNone(doc_sym)

            # Valid sidecar + real FrameState goal excerpt -> dummy walk-back.
            sidecar_path.write_text(json.dumps(good_sc), encoding="utf-8")
            real_goal = (
                "body : Body\n"
                "frame : FrameState := { defId := 1, blockIdx := 0,\n"
                "  stmtIdx := 2, locals := [] }\n"
                "|- evalStepV2 p { frames := [frame], mem := m } = .done r"
            )
            attr_ok = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=3,
                excerpt=real_goal,
            )
            self.assertEqual(attr_ok["span_map_status"], "loaded")
            self.assertEqual(
                attr_ok["items"][0]["span_resolution"],
                "dummy_walk_back_to_stmt_0",
            )
            self.assertEqual(attr_ok["items"][0]["rust_span"]["lo_line"], 11)

            # Stale capture_sha256 -> "stale_digest" without spans.
            stale_sc = {**good_sc, "capture_sha256": "0" * 64}
            sidecar_path.write_text(json.dumps(stale_sc), encoding="utf-8")
            attr_stale = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=3,
                excerpt=real_goal,
            )
            self.assertEqual(attr_stale["span_map_status"], "stale_digest")
            self.assertNotIn("rust_span", attr_stale["items"][0])

            # Restore valid sidecar for e2e diagnose_progress check.
            sidecar_path.write_text(json.dumps(good_sc), encoding="utf-8")
            fake_ctx = mock.MagicMock()
            fake_ctx.package_root = art
            worker_cls = _fake_worker_factory(
                [
                    (
                        0.02,
                        [{"range": {"start": {"line": 2}, "end": {"line": 2}}}],
                        [],
                    )
                ]
            )
            with (
                mock.patch.object(
                    dg, "discover_workspace", return_value=fake_ctx
                ),
                mock.patch.object(dg, "WorkspaceWorker", worker_cls),
            ):
                e2e = dg.diagnose_progress(
                    artifacts_dir=art, stall_window=0.12, budget=5.0
                )
            e2e_loc = e2e["localization"]
            self.assertEqual(e2e_loc["status"], "stalled_localized")
            self.assertEqual(e2e_loc["lean_decl"], "second_ok")
            self.assertEqual(
                e2e["rust_attribution"]["attribution_via"],
                "direct_body_ref",
            )
            self.assertEqual(
                e2e["rust_attribution"]["items"][0]["rust_span"]["lo_line"],
                11,
            )

    def test_lsp_detector_earliest_range_and_completed_with_errors(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            proof = root / "Proof.lean"
            proof.write_text(
                "import Init.Prelude\n"
                "set_option maxHeartbeats 10 in\n"
                "theorem early_slow : True := by\n"
                "  trivial\n"
                "theorem later_fast : True := trivial\n",
                encoding="utf-8",
            )
            fake_ctx = mock.MagicMock()
            fake_ctx.lean_bin = Path("/bin/true")

            # Earliest range (line 2 set_option) wins over higher range
            # (line 5) and resolves L3 early_slow.
            worker_cls = _fake_worker_factory(
                [
                    (
                        0.02,
                        [
                            {"range": {"start": {"line": 1}, "end": {"line": 1}}},
                            {"range": {"start": {"line": 4}, "end": {"line": 4}}},
                        ],
                        [],
                    )
                ]
            )
            with (
                mock.patch.object(
                    dg, "discover_workspace", return_value=fake_ctx
                ),
                mock.patch.object(dg, "WorkspaceWorker", worker_cls),
            ):
                res = dg.diagnose_progress(
                    file=proof, stall_window=0.12, budget=5.0
                )
            self.assertEqual(
                res["localization"]["status"], "stalled_localized"
            )
            self.assertEqual(res["localization"]["resolved_decl_line"], 3)
            self.assertEqual(res["localization"]["lean_decl"], "early_slow")

            # Empty processing[] with error -> completed_with_errors.
            err_worker = _fake_worker_factory(
                [
                    (
                        0.02,
                        [],
                        [
                            {
                                "severity": 1,
                                "range": {"start": {"line": 2, "character": 0}},
                                "message": "(kernel) excessive memory consumption",
                            }
                        ],
                    )
                ]
            )
            with (
                mock.patch.object(
                    dg, "discover_workspace", return_value=fake_ctx
                ),
                mock.patch.object(dg, "WorkspaceWorker", err_worker),
            ):
                res_err = dg.diagnose_progress(file=proof, budget=5.0)
            self.assertEqual(
                res_err["localization"]["status"], "completed_with_errors"
            )

            # Missing lean-lib import error fast-fails immediately (< 2s).
            imp_worker = _fake_worker_factory(
                [
                    (
                        0.01,
                        [{"range": {"start": {"line": 0}, "end": {"line": 0}}}],
                        [
                            {
                                "severity": 1,
                                "range": {"start": {"line": 0, "character": 0}},
                                "message": "unknown module prefix 'Captured'",
                            }
                        ],
                    )
                ]
            )
            with (
                mock.patch.object(
                    dg, "discover_workspace", return_value=fake_ctx
                ),
                mock.patch.object(dg, "WorkspaceWorker", imp_worker),
            ):
                t0 = time.monotonic()
                res_imp = dg.diagnose_progress(file=proof, budget=60.0)
                dt = time.monotonic() - t0
            self.assertEqual(
                res_imp["localization"]["status"], "stalled_in_imports"
            )
            self.assertEqual(
                res_imp["localization"]["stall_detector_trigger"],
                "import_error_fast_fail",
            )
            self.assertLess(dt, 2.0)

    def test_pre_lsp_router_handles_audit_phase_and_standalone_timing_sidecar(
        self,
    ) -> None:
        # Replay timeout (no NDJSON phases) must NOT skip LSP, because default
        # pinned runs defer Proof kernel checking to stage [6/6] replay.
        with tempfile.TemporaryDirectory() as td:
            art = Path(td)
            (art / "authored").mkdir()
            (art / "authored/Proof.lean").write_text(
                "theorem ok : True := trivial\n", encoding="utf-8"
            )
            (art / "receipt.json").write_text(
                json.dumps(
                    {
                        "schema_version": 3,
                        "status": "tool_failed",
                        "phase": "audit",
                        "detail": (
                            "sandboxed child exceeded wall-clock timeout of "
                            "12s while finalizing"
                        ),
                    }
                ),
                encoding="utf-8",
            )
            sidecar = art / "timing-sidecar.json"
            sidecar.write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "status": "tool_failed",
                        "phases_ms": {"elaborate": 5000, "audit": 7000},
                    }
                ),
                encoding="utf-8",
            )
            self.assertIsNone(
                dg.route_receipt_timeout(
                    json.loads((art / "receipt.json").read_text("utf-8")),
                    timing_sidecar=json.loads(sidecar.read_text("utf-8")),
                )
            )
            fake_ctx = mock.MagicMock()
            fake_ctx.package_root = art
            stall_worker = _fake_worker_factory(
                [(0.02, [{"range": {"start": {"line": 0}, "end": {"line": 0}}}], [])]
            )
            ok_worker = _fake_worker_factory([(0.01, [], [])])
            with (
                mock.patch.object(
                    dg, "discover_workspace", return_value=fake_ctx
                ),
                mock.patch.object(dg, "WorkspaceWorker", stall_worker),
            ):
                res_stall = dg.diagnose_progress(
                    artifacts_dir=art,
                    timing_sidecar=sidecar,
                    caller_home=td,
                    stall_window=0.1,
                    budget=5.0,
                )
            self.assertEqual(
                res_stall["localization"]["status"], "stalled_localized"
            )
            self.assertEqual(res_stall["localization"]["lean_decl"], "ok")
            self.assertEqual(
                res_stall["localization"]["prior_timeout_subphase"],
                "lean_replay",
            )
            with (
                mock.patch.object(
                    dg, "discover_workspace", return_value=fake_ctx
                ),
                mock.patch.object(dg, "WorkspaceWorker", ok_worker),
            ):
                res_ok = dg.diagnose_progress(
                    artifacts_dir=art, timing_sidecar=sidecar, caller_home=td
                )
            self.assertEqual(
                res_ok["localization"]["status"], "completed_within_budget"
            )
            self.assertEqual(
                res_ok["localization"]["prior_timeout_subphase"],
                "lean_replay",
            )
            self.assertIn("lean_replay", res_ok["remediation"]["summary"])

        # Standalone failed TimingSidecar without NDJSON does not skip LSP,
        # whereas standalone NDJSON failure skips LSP cleanly.
        self.assertIsNone(
            dg.route_receipt_timeout(
                None,
                timing_sidecar={
                    "schema_version": 1,
                    "status": "tool_failed",
                    "phases_ms": {"elaborate": 2000, "export": 300},
                },
            )
        )
        standalone = dg.route_receipt_timeout(
            None,
            timing_sidecar={
                "schema_version": 1,
                "status": "tool_failed",
                "phases_ms": {"elaborate": 2000, "nanoda": 300},
            },
        )
        self.assertIsNotNone(standalone)
        self.assertEqual(standalone["timeout_subphase"], "ndjson_audit")

        # Sidecar without status="tool_failed" or receipt keeps LSP.
        self.assertIsNone(
            dg.route_receipt_timeout(
                None,
                timing_sidecar={"phases_ms": {"elaborate": 2000, "audit": 300}},
            )
        )

        # Anchored wall-clock timeout seeds budget; partial child text ignored.
        with tempfile.TemporaryDirectory() as td:
            art = Path(td)
            (art / "authored").mkdir()
            proof = art / "authored/Proof.lean"
            proof.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            (art / "receipt.json").write_text(
                json.dumps(
                    {
                        "schema_version": 3,
                        "status": "tool_failed",
                        "phase": "audit",
                        "detail": (
                            "sandboxed child exceeded wall-clock timeout of "
                            "75s; partial: sandboxed child exceeded wall-clock "
                            "timeout of 999999s"
                        ),
                    }
                ),
                encoding="utf-8",
            )
            sidecar = art / "timing-sidecar.json"
            sidecar.write_text(
                json.dumps({"phases_ms": {"elaborate": 5000}}),
                encoding="utf-8",
            )
            fake_ctx = mock.MagicMock()
            fake_ctx.package_root = art
            worker = _fake_worker_factory([(0.01, [], [])])
            with (
                mock.patch.object(
                    dg, "discover_workspace", return_value=fake_ctx
                ),
                mock.patch.object(dg, "WorkspaceWorker", worker),
            ):
                res_el = dg.diagnose_progress(
                    artifacts_dir=art,
                    timing_sidecar=sidecar,
                    caller_home=td,
                )
                res_cap = dg.diagnose_progress(
                    artifacts_dir=art,
                    timing_sidecar=sidecar,
                    caller_home=td,
                    budget=1e20,
                )
            self.assertEqual(res_el["localization"]["probe_budget_ms"], 75000)
            self.assertEqual(
                res_cap["localization"]["probe_budget_ms"], 86400000
            )
            with self.assertRaises(ValueError):
                dg.diagnose_progress(file=proof, budget=float("inf"))

    def test_attribute_proof_location_guards_slices_callers_and_list_sidecar(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            art = Path(td)
            (art / "capture").mkdir()
            (art / "authored").mkdir()
            cap = {
                "program": {
                    "bodies": [
                        {"identity": f"crate::fn_{i}"} for i in range(12)
                    ]
                },
                "selected": [
                    {
                        "body_index": i,
                        "def_id": 100 + i,
                        "path": f"crate::fn_{i}",
                    }
                    for i in range(12)
                ],
            }
            cap_bytes = json.dumps(cap).encode("utf-8")
            (art / "capture/capture.json").write_bytes(cap_bytes)
            cap_sha = hashlib.sha256(cap_bytes).hexdigest()

            proof_text = (
                "def shared_helper : Prop := by\n"
                "  let _ := Captured.program.bodies\n"
                "  trivial\n"
                "def only_fine_helper : Prop := by\n"
                "  let _ := Captured.program.bodies\n"
                "  trivial\n"
                "theorem fine_caller : True := by\n"
                "  have _ := Captured.body_1\n"
                "  have _ := shared_helper\n"
                "  exact only_fine_helper\n"
                "theorem coarse_caller : True := by\n"
                "  let _ := Captured.program.bodies\n"
                "  exact shared_helper\n"
                "theorem idx_ok : True := by\n"
                "  have _ := Captured.program.bodies[5]\n"
                "  have _ := Captured.program.bodies[6]\n"
                "  trivial\n"
            )
            proof_path = art / "authored/Proof.lean"
            proof_path.write_text(proof_text, encoding="utf-8")

            # List-form sidecar resolves spans cleanly.
            sidecar_path = art / "capture/capture_spans_v1.json"
            sidecar_path.write_text(
                json.dumps(
                    {
                        "capture_sha256": cap_sha,
                        "bodies": [
                            {
                                "canonical_item_path": "crate::fn_5",
                                "fn_span": {
                                    "origin": "local",
                                    "file": "src/lib.rs",
                                    "lo_line": 42,
                                    "lo_col": 1,
                                },
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            attr_idx = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=15,
            )
            self.assertEqual(
                attr_idx["attribution_via"], "direct_body_refs"
            )
            self.assertEqual(attr_idx["body_indices"], [5, 6])
            self.assertEqual(attr_idx["span_map_status"], "loaded")
            self.assertEqual(attr_idx["items"][0]["rust_span"]["lo_line"], 42)

            # Shared helper with qualified coarse caller stays coarse.
            attr_shared = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
            )
            self.assertEqual(attr_shared["scope"], "coarse_slice")
            self.assertEqual(attr_shared["attribution_via"], "slice_expr")

            # Helper called solely by a fine caller narrows cleanly.
            attr_narrow = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=5,
            )
            self.assertEqual(attr_narrow["scope"], "exact_rust_fn")
            self.assertEqual(
                attr_narrow["attribution_via"], "caller_narrowed"
            )
            self.assertEqual(attr_narrow["body_indices"], [1])

            # Duplicate keys or non-dict entries fail closed as invalid_sidecar.
            sidecar_path.write_text(
                json.dumps(
                    {
                        "capture_sha256": cap_sha,
                        "bodies": [
                            {"canonical_item_path": "crate::fn_0"},
                            {"canonical_item_path": "crate::fn_0"},
                        ],
                    }
                ),
                encoding="utf-8",
            )
            meta_dup, doc_dup = attr.read_capture_spans_sidecar(
                sidecar_path, cap_sha, art
            )
            self.assertEqual(meta_dup["span_map_status"], "invalid_sidecar")
            self.assertIsNone(doc_dup)

            sidecar_path.write_text(
                json.dumps({"capture_sha256": cap_sha, "bodies": ["bad"]}),
                encoding="utf-8",
            )
            meta_bad, doc_bad = attr.read_capture_spans_sidecar(
                sidecar_path, cap_sha, art
            )
            self.assertEqual(meta_bad["span_map_status"], "invalid_sidecar")
            self.assertIsNone(doc_bad)

    def test_cli_diagnose_guards_and_env_parity(
        self,
    ) -> None:
        from anneal_lsp import cli as lsp_cli  # noqa: E402
        import contextlib
        import io
        import os

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            real_lean = root / "Real.lean"
            real_lean.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            sym_lean = root / "Link.lean"
            sym_lean.symlink_to(real_lean)
            real_dir = root / "lean_dir"
            real_dir.mkdir()
            sym_dir = root / "link_dir"
            sym_dir.symlink_to(real_dir)

            with (
                mock.patch.object(lsp_cli, "caller_homes", return_value=[root]),
                mock.patch.object(
                    dg,
                    "discover_workspace",
                    side_effect=AssertionError("must fail before discovery"),
                ),
            ):
                err1 = io.StringIO()
                with contextlib.redirect_stderr(err1):
                    rc1 = lsp_cli.main(["diagnose", str(sym_lean)])
                self.assertEqual(rc1, 1)
                self.assertIn("Refusing symlinked", err1.getvalue())

                err2 = io.StringIO()
                with contextlib.redirect_stderr(err2):
                    rc2 = lsp_cli.main(
                        ["diagnose", str(real_lean), "--lean-path", str(sym_dir)]
                    )
                self.assertEqual(rc2, 1)
                self.assertIn("Refusing symlinked", err2.getvalue())

                non_lean = root / "Cargo.toml"
                non_lean.write_text("[package]\n", encoding="utf-8")
                err3 = io.StringIO()
                with contextlib.redirect_stderr(err3):
                    rc_nl = lsp_cli.main(["diagnose", str(non_lean)])
                self.assertEqual(rc_nl, 1)
                self.assertIn("Expected a `.lean` target file", err3.getvalue())

            captured: dict = {}

            def _fake_diag(**kwargs):
                captured.update(kwargs)
                return {"schema": "anneal-diagnosis/v1", "text": "ok"}

            with (
                mock.patch.object(lsp_cli, "caller_homes", return_value=[root]),
                mock.patch.object(lsp_cli, "diagnose_progress", side_effect=_fake_diag),
                mock.patch.dict(
                    os.environ,
                    {
                        "ANNEAL_LSP_MEMORY_MB": "512",
                        "LEAN_PATH": str(real_dir),
                        "LEAN_SRC_PATH": str(real_dir),
                    },
                    clear=True,
                ),
                contextlib.redirect_stdout(io.StringIO()),
            ):
                rc3 = lsp_cli.main(["diagnose", str(real_lean)])
                self.assertEqual(rc3, 0)
                self.assertEqual(captured["memory_mb"], 512)
                self.assertEqual(
                    captured["extra_lean_path"], [real_dir.resolve()]
                )
                self.assertEqual(
                    captured["extra_lean_src_path"], [real_dir.resolve()]
                )

                rc4 = lsp_cli.main(
                    ["diagnose", str(real_lean), "--memory-mb", "16"]
                )
                self.assertEqual(rc4, 0)
                self.assertEqual(captured["memory_mb"], 256)

    def test_explicit_sidecar_and_receipt_fail_loudly_and_ndjson_routing(
        self,
    ) -> None:
        from anneal_lsp import cli as lsp_cli  # noqa: E402
        import contextlib
        import io

        with tempfile.TemporaryDirectory() as td:
            art = Path(td)
            (art / "authored").mkdir()
            proof = art / "authored/Proof.lean"
            proof.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            (art / "receipt.json").write_text(
                json.dumps({"status": "tool_failed", "phase": "sandbox-timeout"}),
                encoding="utf-8",
            )
            (art / "timing-sidecar.json").write_text(
                json.dumps(
                    {
                        "status": "tool_failed",
                        "phases_ms": {"elaborate": 1000, "audit": 2000},
                    }
                ),
                encoding="utf-8",
            )
            bad_json = art / "bad.json"
            bad_json.write_text("{not json", encoding="utf-8")
            list_json = art / "list.json"
            list_json.write_text("[]", encoding="utf-8")
            missing = art / "missing.json"
            for cand in (missing, bad_json, list_json):
                with self.assertRaises(ValueError):
                    dg.diagnose_progress(
                        artifacts_dir=art, timing_sidecar=cand, caller_home=td
                    )
                with self.assertRaises(ValueError):
                    dg.diagnose_progress(
                        artifacts_dir=art, receipt=cand, caller_home=td
                    )
            with mock.patch.object(dg, "MAX_TEXT_ARTIFACT_BYTES", 4):
                big = art / "big.json"
                big.write_text('{"status": "tool_failed"}', encoding="utf-8")
                with self.assertRaises(ValueError):
                    dg.load_timing_sidecar(big, art)
                tiny_proof = art / "Tiny.lean"
                tiny_proof.write_text("--\n", encoding="utf-8")
                with self.assertRaises(ValueError):
                    dg.diagnose_progress(
                        file=tiny_proof,
                        artifacts_dir=art,
                        timing_sidecar=big,
                        caller_home=td,
                    )
            err = io.StringIO()
            with (
                mock.patch.object(lsp_cli, "caller_homes", return_value=[art]),
                contextlib.redirect_stderr(err),
            ):
                rc_cli = lsp_cli.main(
                    [
                        "diagnose",
                        str(proof),
                        "--artifacts",
                        str(art),
                        "--timing-sidecar",
                        str(missing),
                    ]
                )
            self.assertEqual(rc_cli, 1)
            self.assertIn("Cannot load timing sidecar", err.getvalue())

        # NDJSON sub-phases stay in ndjson_audit, not lean_replay.
        nd = dg.route_receipt_timeout(
            {"status": "tool_failed", "phase": "sandbox-timeout"},
            timing_sidecar={
                "status": "tool_failed",
                "phases_ms": {
                    "elaborate": 500,
                    "export": 500,
                    "audit": 3000,
                    "export_proof": 600000,
                    "export_expected": 10,
                    "sysroot_pins": 5,
                    "target_consts": 2,
                    "ndjson_total": 600200,
                },
            },
        )
        self.assertIsNotNone(nd)
        self.assertEqual(nd["timeout_subphase"], "ndjson_audit")
        self.assertEqual(nd["timing_ms"]["lean_replay_ms"], 3500)
        self.assertEqual(nd["timing_ms"]["ndjson_audit_ms"], 600200)

        nd_no_total = dg.route_receipt_timeout(
            None,
            timing_sidecar={
                "status": "tool_failed",
                "phases_ms": {"elaborate": 500, "export_proof": 4200},
            },
        )
        self.assertIsNotNone(nd_no_total)
        self.assertEqual(nd_no_total["timeout_subphase"], "ndjson_audit")
        self.assertNotIn("lean_replay_ms", nd_no_total["timing_ms"])
        self.assertEqual(nd_no_total["timing_ms"]["ndjson_audit_ms"], 4200)

        with tempfile.TemporaryDirectory() as td:
            art = Path(td)
            proof = art / "Proof.lean"
            proof.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            sc = art / "sc.json"
            sc.write_text(
                json.dumps(
                    {
                        "status": "tool_failed",
                        "phases_ms": {"elaborate": 2000, "export_proof": 300},
                    }
                ),
                encoding="utf-8",
            )
            res_sc = dg.diagnose_progress(
                file=proof, timing_sidecar=sc, caller_home=td
            )
            self.assertEqual(
                res_sc["localization"]["status"], "failed_in_replay_or_audit"
            )
            self.assertNotIn("Timed out", res_sc["remediation"]["summary"])
            self.assertIn("lean_elab_ms=2000ms", res_sc["remediation"]["summary"])

    def test_imports_comments_logical_lines_lookahead_and_symlink_home(
        self,
    ) -> None:
        text = (
            "/-\nimport FakeComment\n-/\n"
            "import Init.Prelude\n"
            'def str_lit := "\nimport FakeString"\n'
            "theorem first_fast : True := by\n"
            "  -- import FakeBody\n"
            "  trivial\n"
            "/-- Docstring with\n"
            "import FakeDoc\n"
            "-/\n"
            "@[\n  simp\n] @[inline]\n"
            "open scoped Nat in\n"
            "theorem second_slow : True := trivial\n"
            "@[simp] @[inline]\n"
            "theorem third_attrs : True := trivial\n"
            "@[simp] theorem fourth_inline : True := trivial\n"
        )
        self.assertEqual(dg._last_import_line(text), 4)
        clean = dg._logical_lines(dg.mask_lean_comments(text))
        self.assertEqual(dg._resolve_decl_line_with_lookahead(clean, 10), 17)
        self.assertEqual(dg._resolve_decl_line_with_lookahead(clean, 13), 17)
        self.assertEqual(dg._resolve_decl_line_with_lookahead(clean, 16), 17)
        self.assertEqual(dg._resolve_decl_line_with_lookahead(clean, 18), 19)
        self.assertEqual(dg._resolve_decl_line_with_lookahead(clean, 20), 20)

        # Form feed / U+2028 must not split logical lines.
        ff_text = "import Init\ntheorem a : True := by -- \f\u2028ok\n  trivial\n"
        self.assertEqual(len(dg._logical_lines(ff_text)), 4)

        # Symlinked $HOME accepts lexical home paths for receipt/sidecar/file.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            real_home = root / "real_home"
            real_home.mkdir()
            lex_home = root / "lex_home"
            lex_home.symlink_to(real_home)
            proof = lex_home / "Proof.lean"
            proof.write_text("theorem ok : True := trivial\n", encoding="utf-8")
            sc = lex_home / "sidecar.json"
            sc.write_text(
                json.dumps(
                    {
                        "status": "tool_failed",
                        "phases_ms": {"elaborate": 1000, "nanoda": 500},
                    }
                ),
                encoding="utf-8",
            )
            rc = lex_home / "receipt.json"
            rc.write_text(
                json.dumps({"status": "tool_failed", "phase": "sandbox-timeout"}),
                encoding="utf-8",
            )
            res = dg.diagnose_progress(
                file=proof,
                receipt=rc,
                timing_sidecar=sc,
                caller_home=lex_home,
            )
            self.assertEqual(
                res["localization"]["status"], "timeout_in_replay_or_audit"
            )

    def test_real_workspace_worker_delay_diag_fatal_and_window_scaling(
        self,
    ) -> None:
        mock_srv = r"""
import json, sys, time
state = {"text": ""}
def read_msg():
    hdr = {}
    while True:
        ln = sys.stdin.buffer.readline()
        if not ln:
            return None
        if ln in (b"\r\n", b"\n"):
            break
        k, v = ln.decode("ascii").split(":", 1)
        hdr[k.strip().lower()] = v.strip()
    return json.loads(sys.stdin.buffer.read(int(hdr["content-length"])).decode("utf-8"))
def send(obj):
    raw = json.dumps(obj).encode("utf-8")
    sys.stdout.buffer.write(f"Content-Length: {len(raw)}\r\n\r\n".encode("ascii") + raw)
    sys.stdout.buffer.flush()
while True:
    msg = read_msg()
    if msg is None:
        break
    m, rid, p = msg.get("method"), msg.get("id"), msg.get("params") or {}
    if m == "initialize":
        send({"jsonrpc": "2.0", "id": rid, "result": {"capabilities": {}}})
    elif m == "textDocument/didOpen":
        td = p["textDocument"]
        uri, ver, txt = td["uri"], td["version"], td["text"]
        state["text"] = txt
        if "fatal_crash" in txt:
            send({"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {"textDocument": {"uri": uri, "version": ver}, "processing": [{"kind": 2, "range": {"start": {"line": 0}, "end": {"line": 4}}}]}})
        elif "silent_exit" in txt:
            send({"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {"textDocument": {"uri": uri, "version": ver}, "processing": []}})
        elif "lru_test" in txt or "delay_diag" in txt or "delay_imp" in txt:
            send({"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {"textDocument": {"uri": uri, "version": ver}, "processing": []}})
        elif "fallback_wfd" in txt:
            send({"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {"textDocument": {"uri": uri, "version": ver}, "processing": []}})
        elif "advance_then_hang" in txt:
            send({"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {"textDocument": {"uri": uri, "version": ver}, "processing": [{"kind": 1, "range": {"start": {"line": 1}, "end": {"line": 2}}}]}})
            time.sleep(0.12)
            send({"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {"textDocument": {"uri": uri, "version": ver}, "processing": [{"kind": 1, "range": {"start": {"line": 3}, "end": {"line": 5}}}]}})
    elif m == "textDocument/waitForDiagnostics":
        if "silent_exit" in state["text"]:
            sys.exit(0)
        elif "delay_diag" in state["text"]:
            time.sleep(0.15)
            send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": p["uri"], "version": p["version"], "diagnostics": [{"severity": 1, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}, "message": "delayed real worker error"}]}})
            send({"jsonrpc": "2.0", "id": rid, "result": {}})
        elif "delay_imp" in state["text"]:
            time.sleep(0.08)
            send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": p["uri"], "version": p["version"], "diagnostics": [{"severity": 1, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}, "message": "unknown module prefix 'Captured'"}]}})
            send({"jsonrpc": "2.0", "id": rid, "result": {}})
        elif "fallback_wfd" in state["text"]:
            send({"jsonrpc": "2.0", "id": rid, "error": {"code": -32601, "message": "Method not found"}})
            time.sleep(0.06)
            send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": p["uri"], "version": p["version"], "diagnostics": [{"severity": 1, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}, "message": "async fallback error"}]}})
        elif "fatal_crash" in state["text"]:
            send({"jsonrpc": "2.0", "id": rid, "error": {"code": -32603, "message": "worker crashed"}})
        else:
            send({"jsonrpc": "2.0", "id": rid, "result": {}})
    elif m == "$/lean/plainGoal":
        send({"jsonrpc": "2.0", "id": rid, "result": {"rendered": "|- goal"}})
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            srv_py = root / "mock_lsp.py"
            srv_py.write_text(mock_srv, encoding="utf-8")
            fake_lean = root / "fake_lean.sh"
            fake_lean.write_text(
                f"#!/bin/sh\nexec {shlex.quote(sys.executable)} -u {shlex.quote(str(srv_py))}\n",
                encoding="utf-8",
            )
            fake_lean.chmod(0o755)
            (root / "lean-toolchain").write_text(
                "leanprover/lean4:v4.35.0\n", encoding="utf-8"
            )
            # 1. Real WorkspaceWorker drains delayed publishDiagnostics.
            p_delay = root / "Delay.lean"
            p_delay.write_text(
                "-- delay_diag\ntheorem ok : True := trivial\n",
                encoding="utf-8",
            )
            res_delay = dg.diagnose_progress(
                file=p_delay,
                explicit_lean=fake_lean,
                caller_home=td,
                sandbox=False,
                budget=5.0,
            )
            self.assertEqual(
                res_delay["localization"]["status"], "completed_with_errors"
            )
            self.assertIn(
                "delayed real worker error",
                res_delay["localization"]["early_diagnostics"][0]["message"],
            )

            # 1b. Real WorkspaceWorker fallback drain on -32601.
            p_fb = root / "Fallback.lean"
            p_fb.write_text(
                "-- fallback_wfd\ntheorem ok : True := trivial\n",
                encoding="utf-8",
            )
            res_fb = dg.diagnose_progress(
                file=p_fb,
                explicit_lean=fake_lean,
                caller_home=td,
                sandbox=False,
                budget=5.0,
            )
            self.assertEqual(
                res_fb["localization"]["status"], "completed_with_errors"
            )
            self.assertIn(
                "async fallback error",
                res_fb["localization"]["early_diagnostics"][0]["message"],
            )

            # 1c. Missing-import error after empty processing[] still routes to
            # stalled_in_imports (no 50ms poll race).
            p_imp = root / "DelayImp.lean"
            p_imp.write_text(
                "import Captured\n-- delay_imp\ntheorem ok : True := trivial\n",
                encoding="utf-8",
            )
            res_imp = dg.diagnose_progress(
                file=p_imp,
                explicit_lean=fake_lean,
                caller_home=td,
                sandbox=False,
                budget=5.0,
            )
            self.assertEqual(
                res_imp["localization"]["status"], "stalled_in_imports"
            )
            self.assertEqual(
                res_imp["localization"]["stall_detector_trigger"],
                "import_error_fast_fail",
            )

            # 2. Real WorkspaceWorker exits promptly on kind=2 fatalError.
            p_fatal = root / "Fatal.lean"
            p_fatal.write_text(
                "import Init.Prelude\n-- fatal_crash\ntheorem ok : True := trivial\n",
                encoding="utf-8",
            )
            t0 = time.monotonic()
            res_fatal = dg.diagnose_progress(
                file=p_fatal,
                explicit_lean=fake_lean,
                caller_home=td,
                sandbox=False,
                budget=60.0,
            )
            self.assertLess(time.monotonic() - t0, 5.0)
            self.assertEqual(res_fatal["localization"]["status"], "server_died")
            self.assertEqual(
                res_fatal["localization"]["stall_detector_trigger"],
                "fatal_progress",
            )

            # 3. Default stall window scales with budget (0.5 * budget) so an
            # advancing 0.18s first decl is NOT blamed at budget=1.0.
            p_adv = root / "Advance.lean"
            p_adv.write_text(
                "import Init.Prelude\n"
                "theorem fast_ish : True := by\n"
                "  trivial\n"
                "/-- advance_then_hang doc -/\n"
                "open Nat in\n"
                "theorem real_stall : True := trivial\n",
                encoding="utf-8",
            )
            res_adv = dg.diagnose_progress(
                file=p_adv,
                explicit_lean=fake_lean,
                caller_home=td,
                sandbox=False,
                budget=3.0,
            )
            self.assertEqual(
                res_adv["localization"]["status"], "stalled_localized"
            )
            self.assertEqual(
                res_adv["localization"]["lean_decl"], "real_stall"
            )
            self.assertEqual(
                res_adv["localization"]["resolved_decl_line"], 6
            )

            # 4. Non-fatal post-completion server exit reports server_exited
            # (not fatal_progress), and sync_text LRU eviction pops _prog_seq.
            p_exit = root / "Exit.lean"
            p_exit.write_text(
                "import Init.Prelude\n-- silent_exit\ntheorem ok : True := trivial\n",
                encoding="utf-8",
            )
            res_exit = dg.diagnose_progress(
                file=p_exit,
                explicit_lean=fake_lean,
                caller_home=td,
                sandbox=False,
                budget=5.0,
            )
            self.assertEqual(res_exit["localization"]["status"], "server_died")
            self.assertEqual(
                res_exit["localization"]["stall_detector_trigger"],
                "server_exited",
            )

            ctx_lru = dg.discover_workspace(
                p_delay, explicit_lean=fake_lean, home=root
            )
            worker_lru = dg.WorkspaceWorker(
                ctx_lru, sandbox=False, caller_home=root
            )
            try:
                first_uri = None
                for i in range(9):
                    f_i = root / f"Lru{i}.lean"
                    txt_i = f"-- lru_test\ndef x{i} := {i}\n"
                    f_i.write_text(txt_i, encoding="utf-8")
                    u_i = dg.path_to_uri(f_i)
                    if i == 0:
                        first_uri = u_i
                    worker_lru.sync_text(f_i, txt_i, wait_s=1.0)
                    if i == 0:
                        self.assertIn(first_uri, worker_lru._prog_seq)
                self.assertNotIn(first_uri, worker_lru._prog_seq)
            finally:
                worker_lru.close()

    def test_read_regular_bytes_strict_negative_controls(self) -> None:
        import os

        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "art"
            ext = Path(td) / "ext"
            root.mkdir()
            ext.mkdir()
            reg = root / "ok.txt"
            reg.write_bytes(b"hello")
            self.assertEqual(
                dg._read_regular_bytes_strict(reg, root=root, max_bytes=3)[1],
                "size 5 exceeds cap (3 bytes)",
            )
            sym_leaf = root / "sym.txt"
            sym_leaf.symlink_to(reg)
            self.assertEqual(
                dg._read_regular_bytes_strict(sym_leaf, root=root)[1],
                "symlink rejected",
            )
            sym_dir = root / "symdir"
            sym_dir.symlink_to(ext)
            (ext / "in.txt").write_bytes(b"x")
            self.assertIn(
                "symlinked parent",
                dg._read_regular_bytes_strict(sym_dir / "in.txt", root=root)[1] or "",
            )
            (ext / "escape.txt").write_bytes(b"out")
            self.assertEqual(
                dg._read_regular_bytes_strict(ext / "escape.txt", root=root)[1],
                "outside artifacts root",
            )
            sub = root / "adir"
            sub.mkdir()
            self.assertEqual(
                dg._read_regular_bytes_strict(sub, root=root)[1],
                "not a regular file",
            )
            if hasattr(os, "mkfifo"):
                fifo = root / "pipe"
                os.mkfifo(fifo)
                self.assertEqual(
                    dg._read_regular_bytes_strict(fifo, root=root)[1],
                    "not a regular file",
                )


    def test_attribution_shards_slices_conservatism_and_crash_guards(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            art = Path(td)
            (art / "capture").mkdir()
            (art / "authored").mkdir()
            bodies = [{"identity": f"crate::fn_{i}"} for i in range(15)]
            cap = {
                "program": {"bodies": bodies},
                "selected": [
                    {"body_index": i, "def_id": 200 + i, "path": f"crate::fn_{i}"}
                    for i in range(15)
                ],
            }
            cap_bytes = json.dumps(cap).encode("utf-8")
            (art / "capture/capture.json").write_bytes(cap_bytes)
            cap_sha = hashlib.sha256(cap_bytes).hexdigest()

            # Shard map: Shard_1.body_2 -> global index 12.
            shards_doc = {
                "shards": [
                    {
                        "shard_idx": 1,
                        "global_def_id_range": [10, 15],
                        "identities": [f"crate::fn_{i}" for i in range(10, 15)],
                    }
                ]
            }
            (art / "capture/capture_shards.json").write_text(
                json.dumps(shards_doc), encoding="utf-8"
            )

            # Aligned Spec.lean base list.
            spec_items = ",\n".join(f'  "{b["identity"]}"' for b in bodies)
            (art / "authored/Spec.lean").write_text(
                f"def targets : List String := [\n{spec_items}\n]\n",
                encoding="utf-8",
            )

            # Lone CR line breaks + qualified callers + slices + inheritance.
            proof_text = (
                "def shared_helper : Prop := by\r"
                "  let _ := Captured.program.bodies\n"
                "  trivial\n"
                "def prefixSlice := Spec.targets.drop 2 |>.take 3\n"
                "def chainSlice := prefixSlice.drop 1 |>.map id\n"
                "theorem shard_hit : True := by\n"
                "  have _ := Captured.Shard_1.body_2\n"
                "  trivial\n"
                "theorem alias_chain_hit : True := by\n"
                "  let _ := chainSlice\n"
                "  trivial\n"
                "theorem wide_plus_narrow_slice : True := by\n"
                "  let _ := Captured.program.bodies.take 1\n"
                "  let _ := Captured.program.bodies\n"
                "  trivial\n"
                "theorem direct_plus_wide_slice : True := by\n"
                "  have _ := Captured.body_0\n"
                "  let _ := Captured.program.bodies\n"
                "  trivial\n"
                "theorem qual_coarse_caller : True := by\n"
                "  let _ := Captured.program.bodies\n"
                "  exact Ns.shared_helper\n"
                "lemma unit_helper : True := trivial\n"
                "theorem fine_user : True := by\n"
                "  have _ := Captured.body_4\n"
                "  exact unit_helper\n"
                "axiom spec_prop : Spec.targets_ok\n"
                "lemma spec_helper : True := trivial\n"
                "theorem spec_user : True := by\n"
                "  have _ := Spec.targets_ok\n"
                "  exact spec_helper\n"
            )
            proof_path = art / "authored/Proof.lean"
            proof_path.write_text(proof_text, encoding="utf-8")

            # Deeply nested callsite (>40 levels) + terminator span.
            nested: dict = {"origin": "local", "file": "src/top.rs", "lo_line": 9, "lo_col": 1}
            for lv in range(42):
                nested = {
                    "origin": "local",
                    "file": f"src/m_{lv}.rs",
                    "lo_line": 10 + lv,
                    "lo_col": 2,
                    "callsite": nested,
                }
            sc = {
                "capture_sha256": cap_sha,
                "bodies": {
                    "crate::fn_12": {
                        "fn_span": {
                            "origin": "local",
                            "file": "src/shard.rs",
                            "lo_line": 88,
                            "lo_col": 3,
                        },
                        "blocks": {
                            "1": {
                                "stmts": {},
                                "terminator": nested,
                            }
                        },
                    }
                },
            }
            (art / "capture/capture_spans_v1.json").write_text(
                json.dumps(sc), encoding="utf-8"
            )

            # 1. Shard + terminator + iterative deep callsite + summary.
            r_shard = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=7,
                excerpt=(
                    "frame : FrameState := { blockIdx := 1, stmtIdx := 4 }\n"
                    "|- evalTerminatorV2 body bb frame mem callerMem = r"
                ),
            )
            self.assertEqual(r_shard["scope"], "exact_rust_fn")
            self.assertEqual(r_shard["body_indices"], [12])
            self.assertEqual(
                r_shard["items"][0]["span_resolution"], "terminator"
            )
            self.assertEqual(
                r_shard["items"][0]["rust_span"]["file"], "src/m_41.rs"
            )
            fake_doc = {
                "schema": dg.SCHEMA_VERSION,
                "localization": {
                    "status": "stalled_localized",
                    "probe_elapsed_ms": 1,
                    "lean_decl": "shard_hit\n\x1b[31mbad",
                    "resolved_decl_line": 7,
                    "range": {"start_line": 7, "end_line": 7},
                },
                "rust_attribution": {
                    "scope": "exact_rust_fn",
                    "attribution_via": "direct_body_ref",
                    "span_map_status": "loaded",
                    "items": [
                        {
                            "body_index": 12,
                            "canonical_item_path": "crate::fn_12\r\nBAD",
                            "rust_span": {
                                "file": "src/m.rs\x1b[0m",
                                "lo_line": 1,
                                "lo_col": 1,
                                "callsite": {
                                    "file": "src/c.rs\n",
                                    "lo_line": 2,
                                    "lo_col": 1,
                                },
                            },
                        }
                    ],
                },
                "remediation": {"summary": "ok"},
            }
            rendered = dg._render_human_summary(fake_doc)
            self.assertNotIn("\x1b", rendered)

            # 2. Chained drop/map/Spec.* alias resolves to [3, 4].
            r_alias = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=10,
            )
            self.assertEqual(r_alias["scope"], "bounded_shard_slice")
            self.assertEqual(r_alias["attribution_via"], "slice_expr")
            self.assertEqual(r_alias["body_indices"], [3, 4])

            # 3. Union conservatism: wide+narrow and direct+wide stay coarse.
            r_wn = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=13,
            )
            self.assertEqual(r_wn["scope"], "coarse_slice")
            r_dw = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=17,
            )
            self.assertEqual(r_dw["scope"], "coarse_slice")
            self.assertEqual(
                r_dw["attribution_via"], "direct_and_wide_slice"
            )

            # 4. Qualified coarse caller Ns.shared_helper blocks narrowing.
            r_qual = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
            )
            self.assertEqual(r_qual["scope"], "coarse_slice")

            # 5. Caller-inherited and spec-inherited helpers.
            r_ci = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=23,
            )
            self.assertEqual(r_ci["attribution_via"], "caller_inherited")
            self.assertEqual(r_ci["body_indices"], [4])
            r_si = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=28,
            )
            self.assertEqual(r_si["attribution_via"], "spec_inherited")
            self.assertEqual(r_si["spec_refs"], ["targets_ok"])

            # 6. Malformed capture_shards.json (non-list shards) does not crash.
            (art / "capture/capture_shards.json").write_text(
                json.dumps({"shards": 1}), encoding="utf-8"
            )
            r_mal_sh = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=7,
            )
            self.assertEqual(r_mal_sh["scope"], "unit_wide")

            # 7. diagnose_progress isolates unexpected attribution exceptions.
            fake_ctx = mock.MagicMock()
            fake_ctx.package_root = art
            worker_cls = _fake_worker_factory(
                [(0.02, [{"range": {"start": {"line": 2}, "end": {"line": 2}}}], [])]
            )
            with (
                mock.patch.object(
                    dg, "discover_workspace", return_value=fake_ctx
                ),
                mock.patch.object(dg, "WorkspaceWorker", worker_cls),
                mock.patch(
                    "anneal_lsp.attribution.attribute_proof_location",
                    side_effect=RuntimeError("boom"),
                ),
            ):
                err_out = dg.diagnose_progress(
                    artifacts_dir=art, stall_window=0.12, budget=5.0
                )
            self.assertEqual(
                err_out["rust_attribution"]["attribution_via"],
                "attribution_error",
            )

    def test_attribution_defid_bounds_mixed_callers_and_span_sanitization(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            art = Path(td)
            (art / "capture").mkdir()
            (art / "authored").mkdir()
            cap = {
                "program": {
                    "bodies": [
                        {"identity": "crate::callee"},
                        {"identity": "crate::caller"},
                    ]
                },
                "selected": [
                    {"body_index": 0, "def_id": 10, "path": "crate::callee"},
                    {"body_index": 1, "def_id": 11, "path": "crate::caller"},
                    {"body_index": True, "def_id": 999, "path": "crate::bad"},
                ],
            }
            cap_bytes = json.dumps(cap).encode("utf-8")
            (art / "capture/capture.json").write_bytes(cap_bytes)
            cap_sha = hashlib.sha256(cap_bytes).hexdigest()

            (art / "authored/Spec.lean").write_text(
                "axiom spec_ok : Prop\n", encoding="utf-8"
            )
            proof_text = (
                "lemma mixed_helper : True := trivial\n"
                "theorem body_caller : True := by\n"
                "  have _ := Captured.body_0\n"
                "  exact mixed_helper\n"
                "theorem spec_caller : True := by\n"
                "  have _ := Spec.spec_ok\n"
                "  exact mixed_helper\n"
                "theorem caller_only : True := by\n"
                "  have _ := Captured.body_1\n"
                "  trivial\n"
                "theorem both_bodies : True := by\n"
                "  have _ := Captured.body_0\n"
                "  have _ := Captured.body_1\n"
                "  trivial\n"
            )
            proof_path = art / "authored/Proof.lean"
            proof_path.write_text(proof_text, encoding="utf-8")

            sc = {
                "capture_sha256": cap_sha,
                "bodies": {
                    "crate::callee": {
                        "fn_span": {
                            "origin": "local",
                            "file": "src/callee.rs",
                            "lo_line": 120,
                            "lo_col": 1,
                        },
                        "blocks": {
                            "3": {
                                "stmts": {
                                    "1": {
                                        "origin": "local",
                                        "file": "src/callee.rs",
                                        "lo_line": 133,
                                        "lo_col": 5,
                                    },
                                    "2": {
                                        "origin": "local",
                                        "file": "src/callee.rs",
                                        "lo_line": 135,
                                        "lo_col": 7,
                                    },
                                    "03": {
                                        "origin": "local",
                                        "file": "src/zero_pad.rs",
                                        "lo_line": 999,
                                        "lo_col": 1,
                                    },
                                    "\u00b3": {
                                        "origin": "local",
                                        "file": "src/unicode_digit.rs",
                                        "lo_line": 888,
                                        "lo_col": 1,
                                    },
                                },
                                "terminator": {
                                    "origin": "local",
                                    "file": "src/callee.rs",
                                    "lo_line": 140,
                                    "lo_col": 3,
                                },
                            }
                        },
                    },
                    "crate::caller": {
                        "fn_span": {
                            "origin": "local",
                            "file": "src/caller.rs",
                            "lo_line": "7\x1b]0;PWNED\x07\n  Summary    : forged",
                            "lo_col": "\x1b[2J",
                        },
                        "blocks": {
                            "3": {
                                "stmts": {
                                    "1": {
                                        "origin": "local",
                                        "file": "src/caller.rs",
                                        "lo_line": 77,
                                        "lo_col": 9,
                                    }
                                }
                            }
                        },
                    },
                },
            }
            (art / "capture/capture_spans_v1.json").write_text(
                json.dumps(sc), encoding="utf-8"
            )

            # 1. Mixed body + spec caller stays unit_wide (never spec_lemma).
            r_mix = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=1,
            )
            self.assertEqual(r_mix["scope"], "unit_wide")
            self.assertEqual(r_mix["attribution_via"], "fallback")
            self.assertEqual(
                r_mix["dependent_theorems"], ["body_caller", "spec_caller"]
            )

            # 2. Callee defId mismatch stays on caller fn_span; bad lo_line/col
            #    become None and render safely without escape/forged lines.
            r_mismatch = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=8,
                excerpt=(
                    "frame : FrameState := "
                    "{ defId := 0, blockIdx := 3, stmtIdx := 1 }\n"
                    "|- evalStatementV2 body frame"
                ),
            )
            self.assertEqual(r_mismatch["body_indices"], [1])
            item1 = r_mismatch["items"][0]
            self.assertEqual(item1["def_id"], 11)
            self.assertEqual(
                item1["span_resolution"], "fn_span(frame_def_id_mismatch)"
            )
            self.assertEqual(item1["rust_span"]["file"], "src/caller.rs")
            self.assertEqual(item1["rust_span"]["lo_line"], None)
            self.assertEqual(item1["rust_span"]["lo_col"], None)

            raw_doc = {
                "schema": dg.SCHEMA_VERSION,
                "localization": {
                    "status": "stalled_localized",
                    "probe_elapsed_ms": 1,
                    "lean_decl": "caller_only\u202e\u2028bad",
                    "resolved_decl_line": 8,
                    "range": {"start_line": 8, "end_line": 10},
                },
                "rust_attribution": {
                    "scope": "exact_rust_fn",
                    "attribution_via": "direct_body_ref",
                    "span_map_status": "loaded",
                    "items": [
                        {
                            "body_index": 1,
                            "canonical_item_path": "crate::caller",
                            "rust_span": {
                                "file": "src/caller.rs",
                                "lo_line": (
                                    "7\x1b]0;PWNED\x07\n  Summary    : forged"
                                ),
                                "lo_col": "\x9b[2J",
                                "callsite": {
                                    "file": "src/mac.rs",
                                    "lo_line": "9\nforged",
                                    "lo_col": "\x1b[31m",
                                },
                            },
                        }
                    ],
                },
                "remediation": {"summary": "ok\x1b[0m\x9b\u2060\U000e0001"},
            }
            summary_txt = dg._render_human_summary(raw_doc)
            self.assertNotIn("\x1b", summary_txt)
            self.assertNotIn("\x07", summary_txt)
            self.assertNotIn("\x9b", summary_txt)
            self.assertNotIn("\u202e", summary_txt)
            self.assertNotIn("\u2028", summary_txt)
            self.assertNotIn("\u2060", summary_txt)
            self.assertNotIn("\U000e0001", summary_txt)
            self.assertNotIn("forged", summary_txt)
            self.assertIn("src/mac.rs:?:? (macro src/caller.rs:?)", summary_txt)
            self.assertEqual(summary_txt.count("Summary    :"), 1)

            # 3. Multi-body applies site strictly to matching defId; omits
            #    when defId is absent; sysrootOp? blocks MIR-site mapping.
            r_multi = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=11,
                excerpt="FrameState.mk 0 3 1 [] none none none",
            )
            self.assertEqual(r_multi["items"][0]["span_resolution"], "stmt")
            self.assertEqual(
                r_multi["items"][0]["rust_span"]["lo_line"], 133
            )
            self.assertEqual(
                r_multi["items"][1]["span_resolution"],
                "fn_span(frame_def_id_mismatch)",
            )
            self.assertEqual(
                r_multi["items"][1]["rust_span"]["file"], "src/caller.rs"
            )

            r_ambig = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=11,
                excerpt="{ blockIdx := 3, stmtIdx := 1 }",
            )
            self.assertEqual(
                [it["span_resolution"] for it in r_ambig["items"]],
                [
                    "fn_span(ambiguous_body_for_mir_site)",
                    "fn_span(ambiguous_body_for_mir_site)",
                ],
            )

            for sys_excerpt in (
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := some op }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := Option.some op }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := .some op }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := ((some op)) }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := (@some _ op) }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := sysrootOp? }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "locals := [LocalSlot.live 0",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := none",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := (none)",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := none ",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := none.orElse op }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := none_fn }",
                "{ frame with defId := 0, blockIdx := 3, stmtIdx := 1 }",
                "{ frame with blockIdx := 3, stmtIdx := 1 }",
                "{ let f := frame; f with blockIdx := 3, stmtIdx := 1 }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, sysrootOp? }",
                "{ { base with sysrootOp? := none } with "
                "defId := 0, blockIdx := 3, stmtIdx := 1 }",
                "{ { defId := 0, blockIdx := 3, stmtIdx := 1 } with "
                "blockIdx := 3, sysrootOp? := some op }",
                "defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := none }",
                "FrameState.mk 0 3 1 locals (some op) none none",
                "FrameState.mk 0 3 1 [LocalSlot.live 0] "
                "(Option.some op) none none",
                "FrameState.mk 0 3 1 (f x).locals (some op) none none",
                "FrameState.mk 0 3 1 s.frames[idx none].locals "
                "(some op) none none",
                "FrameState.mk 0 3 1 locals ((some op)) none none",
                "FrameState.mk 0 3 1 locals (@some _ op) none none",
                "FrameState.mk 0 3 1 locals op? none none",
                "FrameState.mk 0 3 1 []",
                "FrameState.mk 0 3 1 [] none",
                "FrameState.mk 0 3 1 [] (none)",
                "FrameState.mk 0 3 1 [] none   ",
                "FrameState.mk 0 3 1 [] none |",
                "FrameState.mk 0 3 1 locals (.some op) none none",
            ):
                r_sys = attr.attribute_proof_location(
                    artifacts_dir=art,
                    proof_path=proof_path,
                    proof_text=proof_text,
                    target_line=11,
                    excerpt=sys_excerpt,
                )
                self.assertEqual(
                    [it["span_resolution"] for it in r_sys["items"]],
                    ["fn_span(sysroot_op)", "fn_span(sysroot_op)"],
                    msg=sys_excerpt,
                )

            # Single-body theorem MUST also fail closed on structure updates,
            # inherited defId (with explicit sysrootOp? := none), and EOF
            # truncation of `sysrootOp? := none`.
            for single_sys in (
                "{ frame with blockIdx := 3, stmtIdx := 1 }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := none",
            ):
                r_single_sys = attr.attribute_proof_location(
                    artifacts_dir=art,
                    proof_path=proof_path,
                    proof_text=proof_text,
                    target_line=2,
                    excerpt=single_sys,
                )
                self.assertEqual(
                    r_single_sys["items"][0]["span_resolution"],
                    "fn_span(sysroot_op)",
                    msg=single_sys,
                )
            for ambig_single in (
                "{ frame with blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := none }",
                "{ defId := callee, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := none }",
                "{ defId := 0 + x, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := none }",
                "{ blockIdx := 3, stmtIdx := 1, sysrootOp? := none, "
                "locals := [",
            ):
                r_upd_inh = attr.attribute_proof_location(
                    artifacts_dir=art,
                    proof_path=proof_path,
                    proof_text=proof_text,
                    target_line=2,
                    excerpt=ambig_single,
                )
                self.assertEqual(
                    r_upd_inh["items"][0]["span_resolution"],
                    "fn_span(ambiguous_body_for_mir_site)",
                    msg=ambig_single,
                )
            for sym_stmt in (
                "{ defId := 0, blockIdx := 3, stmtIdx := n, "
                "sysrootOp? := none }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1 + k, "
                "sysrootOp? := none }",
                "{ defId := 0, blockIdx := 3, sysrootOp? := none, "
                "stmtIdx := 1",
                "{ blockIdx := 3, lo := 0, hi := 100 }",
                "{ defId := 0, blockIdx := 3, locals := [], "
                "sysrootOp? := none }",
                "{ defId := 0, blockIdx := 3, stmtIdx, sysrootOp? := none }",
                "FrameState.mk 0 3 n [] none none none",
            ):
                r_sym_stmt = attr.attribute_proof_location(
                    artifacts_dir=art,
                    proof_path=proof_path,
                    proof_text=proof_text,
                    target_line=2,
                    excerpt=sym_stmt,
                )
                self.assertEqual(
                    r_sym_stmt["items"][0]["span_resolution"],
                    "fn_span(unknown_stmt_idx)",
                    msg=sym_stmt,
                )
            for plain_fn in (
                "{ { defId := 0, blockIdx := 3, stmtIdx := 1 } with "
                "sysrootOp? := some op }",
                "{ defId := 0, blockIdx := 3 + b, stmtIdx := 1, "
                "sysrootOp? := none }",
            ):
                r_plain = attr.attribute_proof_location(
                    artifacts_dir=art,
                    proof_path=proof_path,
                    proof_text=proof_text,
                    target_line=2,
                    excerpt=plain_fn,
                )
                self.assertEqual(
                    r_plain["items"][0]["span_resolution"],
                    "fn_span",
                    msg=plain_fn,
                )
            r_upd_ok = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "{ frame with defId := 0, blockIdx := 3, "
                    "stmtIdx := 1, sysrootOp? := none }"
                ),
            )
            self.assertEqual(
                r_upd_ok["items"][0]["span_resolution"], "stmt"
            )

            # Negative controls: explicit `none` sysrootOp? (even with
            # projection 4th arg or non-none retDst?/retTarget?) resolves
            # body 0's statement span.
            for ok_excerpt in (
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := none }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := (Option.none) }",
                "{ defId := 0, blockIdx := 3, stmtIdx := 1, "
                "sysrootOp? := none, retDst? := some ",
                "FrameState.mk 0 3 1 [] none (some p) (some 2)",
                "FrameState.mk 0 3 1 (f x).locals (Option.none) (some p) none",
            ):
                r_ret = attr.attribute_proof_location(
                    artifacts_dir=art,
                    proof_path=proof_path,
                    proof_text=proof_text,
                    target_line=11,
                    excerpt=ok_excerpt,
                )
                self.assertEqual(
                    r_ret["items"][0]["span_resolution"],
                    "stmt",
                    msg=ok_excerpt,
                )
                self.assertEqual(
                    r_ret["items"][1]["span_resolution"],
                    "fn_span(frame_def_id_mismatch)",
                    msg=ok_excerpt,
                )

            # 4. Huge dummy stmtIdx walk-back is O(|stmts|), ignores
            #    non-canonical keys, absent key with unknown stmt_count fails
            #    closed, and stmtIdx == bb.statements.length resolves to
            #    terminator (both from capture.json blocks and stmt_count).
            sc["bodies"]["crate::callee"]["blocks"]["3"]["stmts"][
                "1000000000000"
            ] = {"origin": "dummy"}
            sc["bodies"]["crate::callee"]["blocks"]["1"] = {
                "stmt_count": 3,
                "stmts": {
                    "0": {
                        "origin": "local",
                        "file": "src/callee.rs",
                        "lo_line": 121,
                        "lo_col": 5,
                    },
                    "1": {
                        "origin": "local",
                        "file": "src/callee.rs",
                        "lo_line": 122,
                        "lo_col": 5,
                    },
                    "2": {
                        "origin": "dummy",
                        "file": "src/callee.rs",
                        "lo_line": 123,
                        "lo_col": 5,
                    },
                },
                "terminator": {
                    "origin": "local",
                    "file": "src/callee.rs",
                    "lo_line": 129,
                    "lo_col": 3,
                },
            }
            (art / "capture/capture_spans_v1.json").write_text(
                json.dumps(sc), encoding="utf-8"
            )
            t0 = time.monotonic()
            r_big = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "{ defId := 0, blockIdx := 3, stmtIdx := 1000000000000 }"
                ),
            )
            self.assertLess(time.monotonic() - t0, 1.0)
            self.assertEqual(
                r_big["items"][0]["span_resolution"],
                "dummy_walk_back_to_stmt_2",
            )
            self.assertEqual(r_big["items"][0]["rust_span"]["lo_line"], 135)

            # Absent stmtIdx beyond all keys with unknown stmt_count fails
            # closed (never misattributed to stmt_2).
            r_unk = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "{ defId := 0, blockIdx := 3, stmtIdx := 1000000000001 }"
                ),
            )
            self.assertEqual(
                r_unk["items"][0]["span_resolution"],
                "fn_span(unknown_stmt_count)",
            )

            # >4300-digit key in stmts does not crash int() conversion.
            sc["bodies"]["crate::callee"]["blocks"]["3"]["stmts"][
                "1" * 5000
            ] = {"origin": "local", "file": "src/big.rs", "lo_line": 1}
            (art / "capture/capture_spans_v1.json").write_text(
                json.dumps(sc), encoding="utf-8"
            )
            r_big_key = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "{ defId := 0, blockIdx := 3, stmtIdx := 1000000000000 }"
                ),
            )
            self.assertEqual(
                r_big_key["items"][0]["span_resolution"],
                "dummy_walk_back_to_stmt_2",
            )

            # Explicit dummy statement inside block 1 walks back to stmt 1,
            # while stmtIdx == stmt_count (3) resolves evalStepV2 to terminator
            # and out-of-bounds stmtIdx > 3 fails closed.
            r_dummy1 = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "evalStepV2 p { frames := "
                    "[{ defId := 0, blockIdx := 1, stmtIdx := 2 }] }"
                ),
            )
            self.assertEqual(
                r_dummy1["items"][0]["span_resolution"],
                "dummy_walk_back_to_stmt_1",
            )
            self.assertEqual(r_dummy1["items"][0]["rust_span"]["lo_line"], 122)
            r_sc_term = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "evalStepV2 p { frames := "
                    "[{ defId := 0, blockIdx := 1, stmtIdx := 3 }] }"
                ),
            )
            self.assertEqual(
                r_sc_term["items"][0]["span_resolution"], "terminator"
            )
            self.assertEqual(r_sc_term["items"][0]["rust_span"]["lo_line"], 129)
            r_oob = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "evalStepV2 p { frames := "
                    "[{ defId := 0, blockIdx := 1, stmtIdx := 4 }] }"
                ),
            )
            self.assertEqual(
                r_oob["items"][0]["span_resolution"],
                "fn_span(stmt_out_of_bounds)",
            )

            # Terminator token in hypotheses/branches must NOT override a known
            # stmtIdx < stmt_count (either from sidecar stmt_count or capture
            # blocks), nor an out-of-bounds stmtIdx > stmt_count.
            r_hyp_stmt = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "h : step = evalCallTerminator p s\n"
                    "frame : FrameState := { defId := 0, blockIdx := 1, "
                    "stmtIdx := 0, locals := [], sysrootOp? := none }"
                ),
            )
            self.assertEqual(
                r_hyp_stmt["items"][0]["span_resolution"], "stmt"
            )
            self.assertEqual(
                r_hyp_stmt["items"][0]["rust_span"]["lo_line"], 121
            )

            # Real capture.json `blocks` without sidecar `stmt_count` also
            # resolves stmtIdx == len(statements) to terminator (including
            # empty blocks with 0 statements).
            cap_with_blocks = {
                "program": {
                    "bodies": [
                        {
                            "identity": "crate::callee",
                            "blocks": [
                                {"statements": []},
                                {"statements": [{}, {}, {}]},
                            ],
                        },
                        {"identity": "crate::caller"},
                    ]
                },
                "selected": cap["selected"],
            }
            cb_bytes = json.dumps(cap_with_blocks).encode("utf-8")
            (art / "capture/capture.json").write_bytes(cb_bytes)
            sc["capture_sha256"] = hashlib.sha256(cb_bytes).hexdigest()
            del sc["bodies"]["crate::callee"]["blocks"]["1"]["stmt_count"]
            sc["bodies"]["crate::callee"]["blocks"]["0"] = {
                "stmts": {},
                "terminator": {
                    "origin": "local",
                    "file": "src/callee.rs",
                    "lo_line": 120,
                    "lo_col": 9,
                },
            }
            (art / "capture/capture_spans_v1.json").write_text(
                json.dumps(sc), encoding="utf-8"
            )
            r_cap_hyp_stmt = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "h : step = evalCallTerminator p s\n"
                    "frame : FrameState := { defId := 0, blockIdx := 1, "
                    "stmtIdx := 0, locals := [], sysrootOp? := none }"
                ),
            )
            self.assertEqual(
                r_cap_hyp_stmt["items"][0]["span_resolution"], "stmt"
            )
            self.assertEqual(
                r_cap_hyp_stmt["items"][0]["rust_span"]["lo_line"], 121
            )
            r_cap_hyp_oob = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "h : step = evalCallTerminator p s\n"
                    "frame : FrameState := { defId := 0, blockIdx := 1, "
                    "stmtIdx := 4, locals := [], sysrootOp? := none }"
                ),
            )
            self.assertEqual(
                r_cap_hyp_oob["items"][0]["span_resolution"],
                "fn_span(stmt_out_of_bounds)",
            )
            r_cap_sym_term = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "h : step = evalCallTerminator p s\n"
                    "frame : FrameState := { defId := 0, blockIdx := 1, "
                    "stmtIdx := n, locals := [], sysrootOp? := none }"
                ),
            )
            self.assertEqual(
                r_cap_sym_term["items"][0]["span_resolution"], "terminator"
            )
            self.assertEqual(
                r_cap_sym_term["items"][0]["rust_span"]["lo_line"], 129
            )
            r_omit_stmt_with_term = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "h : step = evalCallTerminator p s\n"
                    "{ defId := 0, blockIdx := 1, locals := [], "
                    "sysrootOp? := none }"
                ),
            )
            self.assertEqual(
                r_omit_stmt_with_term["items"][0]["span_resolution"],
                "terminator",
            )
            self.assertEqual(
                r_omit_stmt_with_term["items"][0]["rust_span"]["lo_line"], 129
            )
            r_cap_term = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "evalStepV2 p { frames := "
                    "[{ defId := 0, blockIdx := 1, stmtIdx := 3 }] }"
                ),
            )
            self.assertEqual(
                r_cap_term["items"][0]["span_resolution"], "terminator"
            )
            self.assertEqual(
                r_cap_term["items"][0]["rust_span"]["lo_line"], 129
            )
            r_empty_term = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "evalStepV2 p { frames := "
                    "[{ defId := 0, blockIdx := 0, stmtIdx := 0 }] }"
                ),
            )
            self.assertEqual(
                r_empty_term["items"][0]["span_resolution"], "terminator"
            )
            self.assertEqual(
                r_empty_term["items"][0]["rust_span"]["lo_line"], 120
            )
            # Restore original capture + sidecar digests for remaining checks.
            (art / "capture/capture.json").write_bytes(cap_bytes)
            sc["capture_sha256"] = cap_sha
            (art / "capture/capture_spans_v1.json").write_text(
                json.dumps(sc), encoding="utf-8"
            )

            r_term = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof_path,
                proof_text=proof_text,
                target_line=2,
                excerpt=(
                    "{ defId := 0, blockIdx := 3, stmtIdx := 1 }\n"
                    "|- evalCallTerminator body bb"
                ),
            )
            self.assertEqual(r_term["items"][0]["span_resolution"], "terminator")
            self.assertEqual(r_term["items"][0]["rust_span"]["lo_line"], 140)
            self.assertNotIn(True, [it["body_index"] for it in r_big["items"]])
            self.assertNotIn("bad", str(r_big))

            # 5. Coarse helper combining explicit slice + bare
            #    Captured.program.bodies is NOT narrowed to its fine caller.
            cap_big = {
                "program": {
                    "bodies": [
                        {"identity": f"crate::fn_{i}"} for i in range(12)
                    ]
                }
            }
            (art / "capture/capture.json").write_bytes(
                json.dumps(cap_big).encode("utf-8")
            )
            proof_mixed_slice = (
                "lemma mixed_slice_helper : True := by\n"
                "  let _ := Captured.program.bodies.take 2\n"
                "  let _ := Captured.program.bodies\n"
                "  trivial\n"
                "theorem fine_only : True := by\n"
                "  have _ := Captured.body_11\n"
                "  exact mixed_slice_helper\n"
            )
            p_ms = art / "authored/ProofMixed.lean"
            p_ms.write_text(proof_mixed_slice, encoding="utf-8")
            r_ms = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=p_ms,
                proof_text=proof_mixed_slice,
                target_line=2,
            )
            self.assertEqual(r_ms["scope"], "coarse_slice")
            self.assertEqual(r_ms["attribution_via"], "slice_expr")
            self.assertEqual(r_ms["body_indices"], list(range(12)))
            self.assertEqual(r_ms["dependent_theorems"], [])

            # 6. Sanitizer strips U+061C, ZWSP, FEFF, and lone surrogates.
            raw_doc["remediation"]["summary"] = (
                "safe\u061c\u200b\ufeff\ud800end"
            )
            clean_txt = dg._render_human_summary(raw_doc)
            clean_txt.encode("utf-8")
            for bad_ch in ("\u061c", "\u200b", "\ufeff", "\ud800"):
                self.assertNotIn(bad_ch, clean_txt)

    def test_hardening_fixes_and_completed_with_errors_attribution(
        self,
    ) -> None:
        from anneal_lsp import cli as lsp_cli  # noqa: E402
        import contextlib
        import io

        # Stacked `public meta import` / `meta public import` headers.
        imp_txt = (
            "prelude\n"
            "public meta import Init.Prelude\n"
            "meta public import Init.Core\n"
            "theorem after_imps : True := trivial\n"
        )
        self.assertEqual(dg._last_import_line(imp_txt), 3)

        # Preserve 0ms cached elaboration in sidecar, and distinguish
        # confirmed timeouts from non-timeout tool_failed sidecars.
        sc_zero = {
            "status": "tool_failed",
            "phases_ms": {"elaborate": 0, "ndjson_total": 120},
        }
        r_to = dg.route_receipt_timeout(
            {"status": "tool_failed", "phase": "sandbox-timeout"},
            timing_sidecar=sc_zero,
        )
        self.assertIsNotNone(r_to)
        self.assertEqual(r_to["status"], "timeout_in_replay_or_audit")
        self.assertEqual(r_to["timing_ms"]["lean_elab_ms"], 0)
        r_fail = dg.route_receipt_timeout(None, timing_sidecar=sc_zero)
        self.assertIsNotNone(r_fail)
        self.assertEqual(r_fail["status"], "failed_in_replay_or_audit")

        with tempfile.TemporaryDirectory() as td:
            art = Path(td)
            (art / "capture").mkdir()
            (art / "authored").mkdir()
            cap = {
                "program": {"bodies": [{"identity": "crate::fn_a"}]},
                "selected": [
                    {"body_index": 0, "def_id": 7, "path": "crate::fn_a"}
                ],
            }
            cap_bytes = json.dumps(cap).encode("utf-8")
            (art / "capture/capture.json").write_bytes(cap_bytes)
            cap_sha = hashlib.sha256(cap_bytes).hexdigest()
            sc_doc = {
                "capture_sha256": cap_sha,
                "bodies": {
                    "crate::fn_a": {
                        "fn_span": {
                            "origin": "local",
                            "file": "src/lib.rs",
                            "lo_line": 10,
                            "lo_col": 1,
                        },
                        "blocks": {
                            "0": {
                                "stmt_count": 3,
                                "stmts": {
                                    "2": {
                                        "origin": "local",
                                        "file": "src/lib.rs",
                                        "lo_line": 42,
                                        "lo_col": 9,
                                    }
                                },
                                "terminator": {
                                    "origin": "local",
                                    "file": "src/lib.rs",
                                    "lo_line": 50,
                                    "lo_col": 3,
                                },
                            }
                        },
                    }
                },
            }
            (art / "capture/capture_spans_v1.json").write_text(
                json.dumps(sc_doc), encoding="utf-8"
            )
            proof = art / "authored/Proof.lean"
            huge = "9" * 5000
            proof_txt = (
                "import Init.Prelude\n"
                "theorem ok_with_warnings : True := by\n"
                "  have _ := Captured.body_0\n"
                f"  -- huge ref literal check follows\n"
                f"  have _big1 := Captured.body_{huge}\n"
                f"  have _big2 := Captured.Shard_{huge}.body_0\n"
                f"  let _big3 := Captured.program.bodies.drop {huge}\n"
                "  sorry\n"
            )
            proof.write_text(proof_txt, encoding="utf-8")

            # Empty-string explicit path flags must fail loudly.
            for kw in (
                {"receipt": ""},
                {"timing_sidecar": ""},
                {"artifacts_dir": ""},
            ):
                with self.assertRaises(ValueError):
                    dg.diagnose_progress(file=proof, caller_home=td, **kw)
            err_cli = io.StringIO()
            with (
                mock.patch.object(lsp_cli, "caller_homes", return_value=[art]),
                contextlib.redirect_stderr(err_cli),
            ):
                rc_empty = lsp_cli.main(
                    ["diagnose", str(proof), "--timing-sidecar", ""]
                )
            self.assertEqual(rc_empty, 1)

            # Invalid ANNEAL_LEAN must not block cached short-circuiting.
            (art / "receipt.json").write_text(
                json.dumps({"status": "tool_failed", "phase": "sandbox-timeout"}),
                encoding="utf-8",
            )
            (art / "timing-sidecar.json").write_text(
                json.dumps(
                    {
                        "status": "tool_failed",
                        "phases_ms": {"elaborate": 0, "ndjson_total": 90},
                    }
                ),
                encoding="utf-8",
            )
            out_s = io.StringIO()
            with (
                mock.patch.object(lsp_cli, "caller_homes", return_value=[art]),
                mock.patch.dict(
                    os.environ, {"ANNEAL_LEAN": "/nonexistent/lean"}, clear=True
                ),
                contextlib.redirect_stdout(out_s),
            ):
                rc_sc = lsp_cli.main(
                    ["--artifacts", str(art), "--json", "diagnose"]
                )
            self.assertEqual(rc_sc, 0)
            self.assertEqual(
                json.loads(out_s.getvalue())["localization"]["status"],
                "timeout_in_replay_or_audit",
            )
            (art / "receipt.json").unlink()
            (art / "timing-sidecar.json").unlink()

            # Guard >4300-digit integer literals and in-memory proof scanning.
            r_huge = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=art / "authored/MissingOnDisk.lean",
                proof_text=proof_txt,
                target_line=3,
            )
            self.assertEqual(r_huge["body_indices"], [0])

            # Non-FrameState `{ blockIdx := 0 }` avoids terminator guess.
            r_non_fs = attr.attribute_proof_location(
                artifacts_dir=art,
                proof_path=proof,
                proof_text=proof_txt,
                target_line=3,
                excerpt="node : OverflowCastCutNode := { blockIdx := 0, src := 1 }",
            )
            self.assertEqual(
                r_non_fs["items"][0]["span_resolution"],
                "fn_span(unknown_stmt_idx)",
            )

            # Error diagnostics precede warnings under flooding, and
            # completed_with_errors resolves plainGoal + Rust attribution spans.
            warn_diags = [
                {
                    "severity": 2,
                    "range": {"start": {"line": 1, "character": 0}},
                    "message": f"warn {i}",
                }
                for i in range(15)
            ] + [
                {
                    "severity": 1,
                    "range": {"start": {"line": 7, "character": 2}},
                    "message": "tactic 'rfl' failed",
                }
            ]
            err_worker = _fake_worker_factory([(0.01, [], warn_diags)])
            fake_ctx = mock.MagicMock()
            with (
                mock.patch.object(dg, "discover_workspace", return_value=fake_ctx),
                mock.patch.object(dg, "WorkspaceWorker", err_worker),
            ):
                res_err = dg.diagnose_progress(
                    file=proof, artifacts_dir=art, caller_home=td, budget=5.0
                )
            self.assertEqual(
                res_err["localization"]["status"], "completed_with_errors"
            )
            self.assertEqual(
                res_err["localization"]["lean_decl"], "ok_with_warnings"
            )
            self.assertEqual(res_err["localization"]["resolved_decl_line"], 2)
            self.assertEqual(
                res_err["localization"]["early_diagnostics"][0]["severity"],
                "error",
            )
            self.assertEqual(
                res_err["rust_attribution"]["items"][0]["rust_span"]["lo_line"],
                42,
            )
            self.assertNotIn("active range None", res_err["text"])

            # Real-goal memory-word false positive vs real Lean memory error.
            long_hyp = "hMem : validCallerMemory q.callerMem = true\n" * 60
            tail_err = (
                f"unsolved goals\n{long_hyp}"
                "|- { defId := 0, blockIdx := 0, stmtIdx := 2, sysrootOp? := none }"
            )
            fake_mem_w = _fake_worker_factory(
                [
                    (
                        0.01,
                        [],
                        [
                            {
                                "severity": 1,
                                "range": {"start": {"line": 7, "character": 2}},
                                "message": tail_err,
                            }
                        ],
                    )
                ]
            )
            fake_mem_w_base = fake_mem_w

            class _LongGoalLsp(_FakeLsp):
                def request(self, method: str, params: dict, timeout_s: float):
                    # Simulate Lean returning the opening stmtIdx=0 goal at `by`
                    # to verify unsolved-goals prefers the leftover goal.
                    return {
                        "rendered": (
                            "|- { defId := 0, blockIdx := 0, "
                            "stmtIdx := 0, sysrootOp? := none }"
                        )
                    }

            class _LongWorker(fake_mem_w_base):
                def __init__(self, ctx, **kwargs) -> None:
                    super().__init__(ctx, **kwargs)
                    self.lsp = _LongGoalLsp()

            with (
                mock.patch.object(dg, "discover_workspace", return_value=fake_ctx),
                mock.patch.object(dg, "WorkspaceWorker", _LongWorker),
            ):
                res_tail = dg.diagnose_progress(
                    file=proof, artifacts_dir=art, caller_home=td, budget=5.0
                )
            self.assertNotIn(
                "memory error", res_tail["remediation"]["summary"]
            )
            self.assertEqual(
                res_tail["rust_attribution"]["items"][0]["rust_span"]["lo_line"],
                42,
            )
            self.assertEqual(
                res_tail["rust_attribution"]["items"][0]["span_resolution"],
                "stmt",
            )
            self.assertIn(
                "stmtIdx := 2",
                res_tail["localization"]["plain_goal_excerpt"],
            )

            oom_w = _fake_worker_factory(
                [
                    (
                        0.01,
                        [],
                        [
                            {
                                "severity": 1,
                                "range": {"start": {"line": 7, "character": 0}},
                                "message": "(kernel) excessive memory consumption",
                            }
                        ],
                    )
                ]
            )
            with (
                mock.patch.object(dg, "discover_workspace", return_value=fake_ctx),
                mock.patch.object(dg, "WorkspaceWorker", oom_w),
            ):
                res_oom = dg.diagnose_progress(
                    file=proof, caller_home=td, budget=5.0
                )
            self.assertIn("memory error", res_oom["remediation"]["summary"])

            # >64 KiB unsolved-goals and plainGoal outputs preserve goal tails.
            long_70k = ("h70k : q.valid = true\n" * 3500) + (
                "|- { defId := 0, blockIdx := 0, stmtIdx := 2, "
                "sysrootOp? := none }"
            )
            self.assertGreater(len(long_70k), 65536)
            w_70k_msg = _fake_worker_factory(
                [
                    (
                        0.01,
                        [],
                        [
                            {
                                "severity": 1,
                                "range": {"start": {"line": 7, "character": 2}},
                                "message": f"unsolved goals\n{long_70k}",
                            }
                        ],
                    )
                ]
            )

            class _Stale70kWorker(w_70k_msg):
                def __init__(self, ctx, **kwargs) -> None:
                    super().__init__(ctx, **kwargs)
                    self.lsp = _LongGoalLsp()

            with (
                mock.patch.object(dg, "discover_workspace", return_value=fake_ctx),
                mock.patch.object(
                    dg, "WorkspaceWorker", _Stale70kWorker
                ),
            ):
                res_70k_msg = dg.diagnose_progress(
                    file=proof, artifacts_dir=art, caller_home=td, budget=5.0
                )
            self.assertIn(
                "stmtIdx := 2", res_70k_msg["localization"]["plain_goal_excerpt"]
            )
            self.assertEqual(
                res_70k_msg["rust_attribution"]["items"][0]["rust_span"][
                    "lo_line"
                ],
                42,
            )

            class _Tail70kLsp(_FakeLsp):
                def request(self, method: str, params: dict, timeout_s: float):
                    return {"rendered": long_70k}

            w_70k_pg = _fake_worker_factory(
                [
                    (
                        0.01,
                        [],
                        [
                            {
                                "severity": 1,
                                "range": {"start": {"line": 7, "character": 2}},
                                "message": "tactic 'rfl' failed",
                            }
                        ],
                    )
                ]
            )

            class _Pg70kWorker(w_70k_pg):
                def __init__(self, ctx, **kwargs) -> None:
                    super().__init__(ctx, **kwargs)
                    self.lsp = _Tail70kLsp()

            with (
                mock.patch.object(dg, "discover_workspace", return_value=fake_ctx),
                mock.patch.object(dg, "WorkspaceWorker", _Pg70kWorker),
            ):
                res_70k_pg = dg.diagnose_progress(
                    file=proof, artifacts_dir=art, caller_home=td, budget=5.0
                )
            self.assertIn(
                "stmtIdx := 2", res_70k_pg["localization"]["plain_goal_excerpt"]
            )
            self.assertEqual(
                res_70k_pg["rust_attribution"]["items"][0]["rust_span"][
                    "lo_line"
                ],
                42,
            )

            # Missing or non-directory `--artifacts` fails loudly even when
            # cached sidecar short-circuiting applies.
            rc_p = art / "cached-rc.json"
            sc_p = art / "cached-sc.json"
            rc_p.write_text(
                json.dumps({"status": "tool_failed", "phase": "sandbox-timeout"}),
                encoding="utf-8",
            )
            sc_p.write_text(
                json.dumps(
                    {
                        "status": "tool_failed",
                        "phases_ms": {"elaborate": 0, "ndjson_total": 90},
                    }
                ),
                encoding="utf-8",
            )
            with self.assertRaises(FileNotFoundError):
                dg.diagnose_progress(
                    file=proof,
                    artifacts_dir=art / "missing-artifacts-dir",
                    receipt=rc_p,
                    timing_sidecar=sc_p,
                    caller_home=td,
                )
            not_dir_art = art / "regular-file-art"
            not_dir_art.write_text("x", encoding="utf-8")
            with self.assertRaises(NotADirectoryError):
                dg.diagnose_progress(
                    file=proof,
                    artifacts_dir=not_dir_art,
                    receipt=rc_p,
                    timing_sidecar=sc_p,
                    caller_home=td,
                )

            # Scope boundaries prevent leaked `lean_decl`, and header
            # lookahead attributes `@[...]` / `open ... in` errors forward.
            scoped_proof = art / "authored/ScopedProof.lean"
            scoped_proof.write_text(
                "namespace Ns\n"
                "theorem inner_ok : True := trivial\n"
                "end Ns\n"
                "#check unknown_ident\n"
                "@[bad_attr]\n"
                "open Ns in\n"
                "theorem second_thm : True := by\n"
                "  have _ := Captured.body_0\n"
                "  trivial\n",
                encoding="utf-8",
            )
            w_after_end = _fake_worker_factory(
                [
                    (
                        0.01,
                        [],
                        [
                            {
                                "severity": 1,
                                "range": {"start": {"line": 3, "character": 0}},
                                "message": "unknown identifier 'unknown_ident'",
                            }
                        ],
                    )
                ]
            )
            w_header_err = _fake_worker_factory(
                [
                    (
                        0.01,
                        [],
                        [
                            {
                                "severity": 1,
                                "range": {"start": {"line": 4, "character": 2}},
                                "message": "unknown attribute `[bad_attr]`",
                            }
                        ],
                    )
                ]
            )
            with (
                mock.patch.object(dg, "discover_workspace", return_value=fake_ctx),
                mock.patch.object(dg, "WorkspaceWorker", w_after_end),
            ):
                res_after_end = dg.diagnose_progress(
                    file=scoped_proof,
                    artifacts_dir=art,
                    caller_home=td,
                    budget=5.0,
                )
            self.assertIsNone(res_after_end["localization"].get("lean_decl"))
            self.assertEqual(
                res_after_end["rust_attribution"]["attribution_via"],
                "outside_decl",
            )
            with (
                mock.patch.object(dg, "discover_workspace", return_value=fake_ctx),
                mock.patch.object(dg, "WorkspaceWorker", w_header_err),
            ):
                res_hdr = dg.diagnose_progress(
                    file=scoped_proof,
                    artifacts_dir=art,
                    caller_home=td,
                    budget=5.0,
                )
            self.assertEqual(res_hdr["localization"]["lean_decl"], "second_thm")
            self.assertEqual(
                res_hdr["localization"]["resolved_decl_line"], 7
            )
            self.assertEqual(res_hdr["rust_attribution"]["body_indices"], [0])

            # Summary preserves `lean_elab_ms=0ms` on cached `lean_replay` runs.
            sum_zero = dg._build_remediation_summary(
                {
                    "status": "completed_within_budget",
                    "prior_timeout_subphase": "lean_replay",
                    "timing_ms": {"lean_elab_ms": 0, "lean_replay_ms": 200},
                },
                {"scope": "unavailable", "items": []},
            )
            self.assertIn("lean_elab_ms=0ms", sum_zero)


if __name__ == "__main__":
    unittest.main()
