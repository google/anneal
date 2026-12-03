# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/anneal_lsp/diagnose.py`."""

from __future__ import annotations

import json
from pathlib import Path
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


class _FakeLsp:
    def __init__(self) -> None:
        self.closed = False

    def is_alive(self) -> bool:
        return True

    def notify(self, method: str, params: dict) -> None:
        pass

    def request(self, method: str, params: dict, timeout_s: float) -> dict:
        return {"rendered": "bb := 0\nstmtIdx := 2\n|- goal"}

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
                    lsp_cli,
                    "find_lean_binary_optional",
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
                mock.patch.object(
                    lsp_cli, "find_lean_binary_optional", return_value=(None, None)
                ),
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
            time.sleep(0.06)
            send({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics", "params": {"uri": uri, "version": ver, "diagnostics": [{"severity": 1, "range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 1}}, "message": "async fallback error"}]}})
        elif "advance_then_hang" in txt:
            send({"jsonrpc": "2.0", "method": "$/lean/fileProgress", "params": {"textDocument": {"uri": uri, "version": ver}, "processing": [{"kind": 1, "range": {"start": {"line": 1}, "end": {"line": 2}}}]}})
            time.sleep(0.18)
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
                f"#!/bin/sh\nexec {sys.executable} -u {srv_py}\n",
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
                budget=1.0,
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


if __name__ == "__main__":
    unittest.main()
