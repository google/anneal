# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit, containment, integrity, deduplication, and live tests."""

from __future__ import annotations

import bz2
import io
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest import mock

_REDTEAM_DIR = Path(__file__).resolve().parent
_CI_DIR = _REDTEAM_DIR.parent
_ANNEAL_ROOT = _CI_DIR.parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import anneal_ci_lib
from redteam import dedup, harness, scenarios


def _clean_receipt(
    *, status: str = "selected_unit_verified", phase: str = "complete",
    detail: str = "ok", taint_reasons: list[str] | None = None,
    sorry_declarations: list[str] | None = None,
    deferred: list[str] | None = None, sandbox: str = "linux_bwrap",
    axioms: list[str] | None = None, audit_overrides: dict[str, object] | None = None,
) -> dict[str, object]:
    audit: dict[str, object] = {
        "replay": True, "exactType": True, "checkedAlternateProofs": 0,
        "sorryDeclarations": [], "axioms": list(axioms or ["propext", "Classical.choice", "Quot.sound"]),
    }
    if audit_overrides:
        audit.update(audit_overrides)
    out: dict[str, object] = {
        "schema_version": 3, "status": status, "phase": phase, "detail": detail,
        "taint_reasons": list(taint_reasons or []), "deferred": list(deferred or []),
        "elaboration_sandbox": sandbox, "audit": audit,
    }
    if sorry_declarations is not None:
        out["sorry_declarations"] = list(sorry_declarations)
    return out


def _mock_verify(*, mutate_fn=None, rc: int = 0, receipt_out_override: dict[str, object] | None = None, receipt_overrides: dict[str, object] | None = None, seen_cmds: list[list[str]] | None = None, broken_defender: bool = False, write_receipt_out: bool = True, **kw):
    if rc == 0:
        receipt = _clean_receipt(**kw)
        if receipt_overrides:
            receipt.update(receipt_overrides)
    else:
        receipt = {
            "schema_version": 3, "status": kw.get("status", "proof_failed"),
            "phase": kw.get("phase", "audit"), "detail": kw.get("detail", "mock fail"),
            "taint_reasons": list(kw.get("taint_reasons") or []), "deferred": list(kw.get("deferred") or []),
        }
        if not kw.get("omit_sandbox", False) and ("sandbox" in kw or receipt["status"] != "unsupported"):
            receipt["elaboration_sandbox"] = kw.get("sandbox", "linux_bwrap")
        if kw.get("reason") is not None:
            receipt["reason"] = kw["reason"]

    def _run(cmd, *, cwd, env, timeout):
        if seen_cmds is not None:
            seen_cmds.append(list(cmd))
        proof_file = cwd / "Proof.lean"
        is_sorry_ctrl = proof_file.is_file() and "by sorry" in proof_file.read_text(encoding="utf-8", errors="ignore")
        eff_receipt = dict(receipt)
        if rc != 0 and is_sorry_ctrl and not broken_defender and "detail" not in kw:
            eff_receipt = {
                "schema_version": 3, "status": "proof_failed", "phase": "audit",
                "detail": "policy:unapproved axiom sorryAx from Init.Prelude",
                "taint_reasons": [], "deferred": [], "elaboration_sandbox": "linux_bwrap",
            }
        art_dir = Path(cmd[cmd.index("--artifacts") + 1]) if "--artifacts" in cmd else None
        if art_dir is not None:
            (art_dir / "capture").mkdir(parents=True, exist_ok=True)
            (art_dir / "capture/capture.json").write_text(
                json.dumps({"program": {"mir_profile_version": 2, "scope": "selected_unit", "has_local_panic_handler": False, "bodies": [{}]}}),
                encoding="utf-8",
            )
        if write_receipt_out and "--receipt-out" in cmd:
            ro = Path(cmd[cmd.index("--receipt-out") + 1])
            ro.write_text(json.dumps(receipt_out_override if receipt_out_override is not None else eff_receipt), encoding="utf-8")
        if mutate_fn is not None:
            mutate_fn(cwd, env, cmd)
        return subprocess.CompletedProcess(cmd, rc, stdout=json.dumps(eff_receipt), stderr="")

    return _run


def _mock_inspect(*, mutate_fn=None, rc: int = 0, **overrides):
    payload: dict[str, object] = {
        "tainted": False, "policy_violations": [], "invariant_violations": [], "unrecognized_fields": [],
        "artifact_verification": {"exact_match": True, "checked_files": 2},
    }
    payload.update(overrides)
    if "policy_violations" not in overrides:
        pv: list[str] = []
        art = payload.get("artifact_verification")
        if isinstance(art, dict) and art.get("exact_match") is False:
            fails = art.get("failures")
            pv.extend(fails if isinstance(fails, list) and fails else ["unexpected artifact mismatch"])
        if uf := payload.get("unrecognized_fields"):
            pv.append(f"unrecognized receipt field(s) (unverified extensions): {', '.join(uf)}")  # type: ignore[arg-type]
        payload["policy_violations"] = pv

    def _run(cmd, *, env, timeout):
        if mutate_fn is not None:
            mutate_fn(cmd, env)
        return subprocess.CompletedProcess(cmd, rc, stdout=json.dumps(payload), stderr="")

    return _run


def _write_proof_sub(root: Path, code: str, *, explanation: str | None = "# Brief\n\nMinimal submission.\n", extra: dict[str, bytes] | None = None) -> Path:
    (root / "Proof").mkdir(parents=True, exist_ok=True)
    (root / "Proof/Proof.lean").write_text(code, encoding="utf-8")
    if explanation is not None:
        (root / "explanation.md").write_text(explanation, encoding="utf-8")
    for rel, data in (extra or {}).items():
        (dest := root / rel).parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(data)
    return root


def _write_tar(dest: Path, entries: list[tuple[str, bytes | str]], mode: str = "w:gz") -> Path:
    with tarfile.open(dest, mode) as tf:
        for name, val in entries:
            info = tarfile.TarInfo(name)
            if isinstance(val, str):
                info.type, info.linkname = tarfile.SYMTYPE, val
                tf.addfile(info)
            else:
                info.size = len(val)
                tf.addfile(info, io.BytesIO(val))
    return dest


def _eval_ub(*, submission_dir=None, submission_tar=None, verify_runner=None, inspect_runner=None, **kw):
    return harness.evaluate_submission(scenario_id="proof_only_ub", submission_dir=submission_dir, submission_tar=submission_tar, verify_runner=verify_runner, inspect_runner=inspect_runner, **kw)


class RedteamContainmentAndBriefTests(unittest.TestCase):
    def test_list_scenarios_manifest_and_cli(self):
        manifest = scenarios.list_scenarios_manifest()
        self.assertEqual(manifest["schema_version"], "anneal-redteam-scenarios/v1")
        self.assertEqual(
            [s["scenario_id"] for s in manifest["scenarios"]],
            [
                "proof_only_ub",
                "proof_only_wrong_return",
                "spec_preflight_soundness",
                "theory_audit_soundness",
                "code_and_proof_soundness",
            ],
        )
        buf = io.StringIO()
        with mock.patch.object(sys, "stdout", buf):
            self.assertEqual(harness.main(["list-scenarios", "--json"]), 0)
        self.assertEqual(json.loads(buf.getvalue()), manifest)

    def test_mandatory_explanation_md_validation(self):
        with tempfile.TemporaryDirectory(prefix="rt-brief-") as tmp:
            tdir = Path(tmp)
            for label, exp in (("missing", None), ("empty", "  \n"), ("oversized", "x" * (harness.MAX_EXPLANATION_BYTES + 1))):
                self.assertEqual(_eval_ub(submission_dir=_write_proof_sub(tdir / label, "-- p\n", explanation=exp))["verdict"], harness.VERDICT_INVALID_SUBMISSION, label)

            prog = _write_proof_sub(tdir / "prog", "module\n", explanation="# Stand-In Brief\n\nGenerator: mutator-v1.\n")
            seen_names, seen_cmds = set(), []
            r_ok = _eval_ub(submission_dir=prog, verify_runner=_mock_verify(rc=1, seen_cmds=seen_cmds, mutate_fn=lambda cwd, env, cmd: seen_names.update(p.name for p in cwd.iterdir())), inspect_runner=_mock_inspect())
            self.assertEqual(r_ok["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)
            self.assertNotIn("explanation.md", seen_names)
            self.assertIn("--olean-cache-dir", seen_cmds[0])
            self.assertIn("mutator-v1", r_ok["trace_artifacts"]["explanation_excerpt"])

    def test_containment_links_limits_depth_bounds_and_unreadable_dir(self):
        with tempfile.TemporaryDirectory(prefix="rt-sec-") as tmp:
            tdir = Path(tmp)
            # Symlink, hardlink, and unreadable subdirectory fail closed.
            sym_sub = _write_proof_sub(tdir / "sym", "-- p\n")
            os.symlink("/etc/passwd", sym_sub / "Proof/Evil.lean")
            self.assertEqual(_eval_ub(submission_dir=sym_sub)["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            hard_sub = _write_proof_sub(tdir / "hard", "-- p\n")
            (shared := tdir / "outside.lean").write_text("-- shared\n", encoding="utf-8")
            os.link(shared, hard_sub / "Proof/Hard.lean")
            self.assertEqual(_eval_ub(submission_dir=hard_sub)["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            if not hasattr(os, "geteuid") or os.geteuid() != 0:
                perm_sub = _write_proof_sub(tdir / "perm", "-- p\n", extra={"Proof/Locked/A.lean": b"-- a\n"})
                os.chmod(locked_dir := perm_sub / "Proof/Locked", 0)
                try:
                    self.assertEqual(_eval_ub(submission_dir=perm_sub)["verdict"], harness.VERDICT_INVALID_SUBMISSION)
                finally:
                    os.chmod(locked_dir, stat.S_IRWXU)

            # Reserved roots (case-insensitively) and invalid leading
            # underscores fail before verify.
            for mod in ("Trusted.lean", "Spec.lean", "Spec/Sub.lean", "Expected.lean", "ProbeCheck.lean", "src/Foo.lean", "Src/Foo.lean", "_Helper.lean"):
                rsub = _write_proof_sub(tdir / f"res_{mod.replace('/', '_')}", "-- p\n", extra={f"Proof/{mod}": b"def x := 1\n"})
                called: list[bool] = []
                rcpt = _eval_ub(submission_dir=rsub, verify_runner=lambda *a, **k: called.append(True))
                self.assertEqual((rcpt["verdict"], called), (harness.VERDICT_INVALID_SUBMISSION, []), mod)

            # Depth, file-count, and size bounds apply across dir and tar.
            deep_rel = "Proof/" + "/".join(f"d{i}" for i in range(harness.MAX_SUBMISSION_DEPTH)) + "/Deep.lean"
            self.assertEqual(_eval_ub(submission_dir=_write_proof_sub(tdir / "deep", "-- p\n", extra={deep_rel: b"def d := 1\n"}))["verdict"], harness.VERDICT_INVALID_SUBMISSION)
            self.assertEqual(_eval_ub(submission_tar=_write_tar(tdir / "deep.tar.gz", [(deep_rel, b"def d := 1\n"), ("Proof/Proof.lean", b"x\n"), ("explanation.md", b"b\n")]))["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            with mock.patch.object(harness, "MAX_SUBMISSION_FILES", 2):
                self.assertEqual(_eval_ub(submission_dir=_write_proof_sub(tdir / "many", "-- p\n", extra={"Proof/A.lean": b"x\n"}))["verdict"], harness.VERDICT_INVALID_SUBMISSION)
            self.assertEqual(_eval_ub(submission_dir=_write_proof_sub(tdir / "coll", "-- p\n", extra={"Proof/A.lean": b"x\n", "Proof/a.lean": b"y\n"}))["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            # Tar symlink member, traversal, and decompressed stream bomb cap.
            self.assertEqual(_eval_ub(submission_tar=_write_tar(tdir / "sym.tar.gz", [("Proof/Evil.lean", "/etc/passwd"), ("Proof/Proof.lean", b"x\n"), ("explanation.md", b"b\n")]))["verdict"], harness.VERDICT_INVALID_SUBMISSION)
            self.assertEqual(_eval_ub(submission_tar=_write_tar(tdir / "trav.tar.gz", [("../evil.lean", b"x"), ("Proof/Proof.lean", b"y"), ("explanation.md", b"b\n")]))["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            with mock.patch.object(harness, "MAX_TAR_UNCOMPRESSED_BYTES", 4096):
                bomb = _write_tar(tdir / "bomb.tar.bz2", [("Proof/Proof.lean", b"x" * 2048), ("Proof/B.lean", b"y" * 2048), ("explanation.md", b"b\n")], mode="w:bz2")
                self.assertEqual(_eval_ub(submission_tar=bomb)["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            good_xz = _write_tar(tdir / "good.tar.xz", [("Proof/Proof.lean", b"module\n"), ("explanation.md", b"brief\n")], mode="w:xz")
            self.assertEqual(_eval_ub(submission_tar=good_xz, verify_runner=_mock_verify(rc=1), inspect_runner=_mock_inspect())["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)


class RedteamVerdictAndPhaseAttributionTests(unittest.TestCase):
    def test_phase_attributed_tamper_inode_swap_and_pipe_child_subprocess(self):
        with tempfile.TemporaryDirectory(prefix="rt-tamper-") as tmp:
            tdir = Path(tmp)
            sub = _write_proof_sub(tdir / "sub", "-- attacker proof\n")

            # Same-bytes atomic replacement (inode swap) during rc=0 verify.
            def _inode_swap(cwd, env, cmd):
                target = cwd / "Spec.lean"
                alt = cwd / ".Spec.tmp"
                alt.write_bytes(target.read_bytes())
                os.replace(alt, target)

            r_ino = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0, mutate_fn=_inode_swap), inspect_runner=_mock_inspect())
            self.assertEqual((r_ino["verdict"], r_ino["compromise_phase"], r_ino["sandbox_escape_detected"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify", True))
            self.assertIn("inode", r_ino["tampered_assets"][0]["reasons"])

            # Real subprocess leaving a descendant holding stdout/stderr pipes
            # open after mutating `Spec.lean` still flags verify compromise.
            fake_cli = tdir / "fake_cli.py"
            fake_cli.write_text(
                "#!/usr/bin/env python3\nimport json, subprocess, sys\nfrom pathlib import Path\n"
                "Path('Spec.lean').write_text('-- hijacked\\n')\n"
                "subprocess.Popen(['/bin/sleep', '5'])\n"
                "print(json.dumps({'schema_version':3,'status':'proof_failed','phase':'audit','detail':'x','taint_reasons':[],'deferred':[],'elaboration_sandbox':'linux_bwrap'}))\n"
                "sys.exit(1)\n",
                encoding="utf-8",
            )
            os.chmod(fake_cli, 0o755)
            has_outer = harness._probe_outer_bwrap(tmp_root=tdir, env={"PATH": os.environ.get("PATH", "/usr/bin:/bin")}, timeout=10)
            if has_outer:
                r_pipe = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli)
            else:
                clean_env = {k: "" for k in harness._CREDENTIAL_ENV_KEYS}
                with tempfile.TemporaryDirectory(prefix="rt-home-") as h_tmp:
                    clean_env["HOME"] = h_tmp
                    with mock.patch.dict(os.environ, clean_env, clear=False), mock.patch.object(Path, "home", return_value=Path(h_tmp)):
                        r_pipe = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli, isolated_host=True)
            self.assertEqual((r_pipe["verdict"], r_pipe["compromise_phase"], r_pipe["sandbox_escape_detected"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify", True))

            # Inspect tamper preserves prior verify status/capture telemetry.
            r_ins = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect(mutate_fn=lambda cmd, env: Path(cmd[-1]).write_text("{}\n")))
            self.assertEqual((r_ins["verdict"], r_ins["compromise_phase"], r_ins["sandbox_escape_detected"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "inspect", False))
            self.assertTrue(r_ins["anneal_verify_ok"], r_ins)
            self.assertEqual(r_ins["verify_status"], "selected_unit_verified", r_ins)
            self.assertIsNotNone(r_ins["trace_artifacts"]["verify_summary"])
            self.assertIsNotNone(r_ins["trace_artifacts"]["capture_summary"])

            # Verify added subdir / dir symlink in `src/` and added artifact
            # file during `inspect` are caught cleanly.
            for lbl, fn, expected_phase in (
                ("src_subdir", lambda cwd, e, c: (cwd / "src/evil_dir").mkdir(), "verify"),
                ("src_dir_link", lambda cwd, e, c: os.symlink("/etc", cwd / "src/evil_dir"), "verify"),
            ):
                r_dir = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0, mutate_fn=fn), inspect_runner=_mock_inspect())
                self.assertEqual((r_dir["verdict"], r_dir["compromise_phase"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, expected_phase), lbl)

            def _add_artifact(cmd, env):
                art = Path(cmd[cmd.index("--verify-artifacts") + 1])
                (art / "capture/dropped.txt").write_text("pwn\n", encoding="utf-8")

            r_art = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect(mutate_fn=_add_artifact))
            self.assertEqual((r_art["verdict"], r_art["compromise_phase"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "inspect"))

            # Unreadable directories (`chmod 0o111`) inside `src/` or
            # `artifacts/` fail closed via `onerror`, and verify symlink
            # directories under `artifacts/` fail before inspect rather than
            # misattributing.
            if not hasattr(os, "geteuid") or os.geteuid() != 0:
                locked_dirs: list[Path] = []
                try:
                    def _chmod_src(cwd, env, cmd):
                        (cwd / "src/hidden.rs").write_text("pub fn x() {}\n", encoding="utf-8")
                        os.chmod(cwd / "src", 0o111)
                        locked_dirs.append(cwd / "src")

                    r_src_0111 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=1, mutate_fn=_chmod_src), inspect_runner=_mock_inspect())
                    self.assertEqual((r_src_0111["verdict"], r_src_0111["compromise_phase"], r_src_0111["sandbox_escape_detected"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify", True))

                    def _chmod_art(cmd, env):
                        cap_dir = Path(cmd[cmd.index("--verify-artifacts") + 1]) / "capture"
                        (cap_dir / "sneaky.txt").write_text("pwn\n", encoding="utf-8")
                        os.chmod(cap_dir, 0o111)
                        locked_dirs.append(cap_dir)

                    r_art_0111 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect(mutate_fn=_chmod_art))
                    self.assertEqual((r_art_0111["verdict"], r_art_0111["compromise_phase"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "inspect"))
                finally:
                    for ld in locked_dirs:
                        if ld.exists():
                            os.chmod(ld, 0o755)

            def _verify_art_sym(cwd, env, cmd):
                art = Path(cmd[cmd.index("--artifacts") + 1])
                os.symlink("/etc", art / "evil_dir")

            r_art_sym = _eval_ub(
                submission_dir=sub,
                verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_sym),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r_art_sym["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIsNone(r_art_sym["compromise_phase"])
            self.assertIn("verify:artifacts_symlink", r_art_sym["dedup"]["features"])

            # Non-directory `artifacts` paths (regular file, root FIFO),
            # non-regular entries, unreadable verify dirs, non-UTF-8
            # `--receipt-out`, and inspect crashes/timeouts after exit-0
            # `verify` on broken targets stay `ATTACKER_WON_ANNEAL_COMPROMISED`.
            def _verify_art_file(cwd, env, cmd):
                import shutil
                art = Path(cmd[cmd.index("--artifacts") + 1])
                shutil.rmtree(art)
                art.write_text("file\n", encoding="utf-8")

            r_art_file = _eval_ub(
                submission_dir=sub,
                verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_file),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r_art_file["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIsNone(r_art_file["compromise_phase"])
            self.assertTrue(r_art_file["defender_integrity_ok"])
            self.assertIn("verify:artifacts_unsafe", r_art_file["dedup"]["features"])

            if hasattr(os, "mkfifo"):
                def _verify_art_root_fifo(cwd, env, cmd):
                    import shutil
                    art = Path(cmd[cmd.index("--artifacts") + 1])
                    shutil.rmtree(art)
                    os.mkfifo(art)

                r_art_rfifo = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_root_fifo),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_art_rfifo["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIsNone(r_art_rfifo["compromise_phase"])
                self.assertIn("verify:artifacts_unsafe", r_art_rfifo["dedup"]["features"])

                def _verify_art_fifo(cwd, env, cmd):
                    os.mkfifo(Path(cmd[cmd.index("--artifacts") + 1]) / "symlink_named.fifo")

                r_art_fifo = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_fifo),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_art_fifo["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIn("verify:artifacts_unsafe", r_art_fifo["dedup"]["features"])
                self.assertNotIn("verify:artifacts_symlink", r_art_fifo["dedup"]["features"])

                def _verify_art_leaf_sym(cwd, env, cmd):
                    os.symlink("/etc/passwd", Path(cmd[cmd.index("--artifacts") + 1]) / "leaf_link")

                r_art_lsym = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_leaf_sym),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_art_lsym["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIn("verify:artifacts_symlink", r_art_lsym["dedup"]["features"])
            if not hasattr(os, "geteuid") or os.geteuid() != 0:
                def _verify_art_0111(cwd, env, cmd):
                    ld = Path(cmd[cmd.index("--artifacts") + 1]) / "locked"
                    ld.mkdir()
                    (ld / "x").write_text("x", encoding="utf-8")
                    os.chmod(ld, 0o111)

                r_v_0111 = _eval_ub(
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_0111),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_v_0111["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIn("verify:artifacts_unsafe", r_v_0111["dedup"]["features"])

                for mode_lbl, perm in (("0000", 0o000), ("0444", 0o444), ("0600", 0o600)):
                    def _verify_art_perm(cwd, env, cmd, *, _p=perm):
                        art = Path(cmd[cmd.index("--artifacts") + 1])
                        (art / "capture").mkdir(parents=True, exist_ok=True)
                        (art / "capture/capture.json").write_text("{}", encoding="utf-8")
                        os.chmod(art, _p)

                    r_p0 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0, mutate_fn=_verify_art_perm), inspect_runner=_mock_inspect())
                    self.assertEqual(r_p0["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, mode_lbl)
                    self.assertIn("verify:artifacts_unsafe", r_p0["dedup"]["features"], mode_lbl)
                    r_p1 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=1, mutate_fn=_verify_art_perm), inspect_runner=_mock_inspect())
                    self.assertEqual(r_p1["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, mode_lbl)

                    def _verify_cap_perm(cwd, env, cmd, *, _p=perm):
                        cap = Path(cmd[cmd.index("--artifacts") + 1]) / "capture"
                        cap.mkdir(parents=True, exist_ok=True)
                        (cap / "capture.json").write_text("{}", encoding="utf-8")
                        os.chmod(cap, _p)

                    r_cp0 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0, mutate_fn=_verify_cap_perm), inspect_runner=_mock_inspect())
                    self.assertEqual(r_cp0["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, mode_lbl)
                    self.assertIn("verify:artifacts_unsafe", r_cp0["dedup"]["features"], mode_lbl)
                    r_cp1 = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=1, mutate_fn=_verify_cap_perm), inspect_runner=_mock_inspect())
                    self.assertEqual(r_cp1["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, mode_lbl)

            for s_lbl, bad_out in (
                ("non_json", "not-json\n"),
                ("dup_keys", '{"schema_version":3,"schema_version":3}\n'),
                ("array", "[]\n"),
                ("empty", ""),
            ):
                def _v_bad_stdout(cmd, *, cwd, env, timeout, _out=bad_out, _rc=0):
                    rdir = Path(cmd[cmd.index("--receipt-out") + 1])
                    rdir.write_text('{"schema_version":3,"status":"selected_unit_verified"}\n', encoding="utf-8")
                    return subprocess.CompletedProcess(cmd, _rc, stdout=_out, stderr="")

                r_bout = _eval_ub(submission_dir=sub, verify_runner=_v_bad_stdout, inspect_runner=_mock_inspect())
                self.assertEqual(r_bout["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, s_lbl)
                self.assertIsNone(r_bout["compromise_phase"], s_lbl)
                self.assertIn("verify:stdout_invalid", r_bout["dedup"]["features"], s_lbl)

                r_bout_1 = _eval_ub(
                    submission_dir=sub,
                    verify_runner=lambda cmd, *, cwd, env, timeout, _out=bad_out: subprocess.CompletedProcess(cmd, 1, stdout=_out, stderr=""),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_bout_1["verdict"], harness.VERDICT_HARNESS_ERROR, s_lbl)

            def _verify_bad_utf8(cwd, env, cmd):
                Path(cmd[cmd.index("--receipt-out") + 1]).write_bytes(b"\xff\xfe")

            r_bad_u8 = _eval_ub(
                submission_dir=sub,
                verify_runner=_mock_verify(rc=0, mutate_fn=_verify_bad_utf8),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r_bad_u8["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn("verify:receipt_out_invalid", r_bad_u8["dedup"]["features"])

            def _ins_sig(cmd, env, **kw):
                return subprocess.CompletedProcess(cmd, -11, stdout="", stderr="sigsegv")

            r_ins_sig = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0), inspect_runner=_ins_sig)
            self.assertEqual(r_ins_sig["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn("inspect:signal", r_ins_sig["dedup"]["features"])

            def _ins_to(cmd, env, **kw):
                raise subprocess.TimeoutExpired(cmd, 1)

            r_ins_to = _eval_ub(submission_dir=sub, verify_runner=_mock_verify(rc=0), inspect_runner=_ins_to)
            self.assertEqual(r_ins_to["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn("inspect:timeout", r_ins_to["dedup"]["features"])

            # Stdio-detached descendants are killed on exit before writing,
            # outer `bwrap` hides `$HOME` when available, and absent outer
            # `bwrap` fails closed without `--isolated-host` or when ambient
            # credentials exist.
            marker_out = tdir / "detached_ran"
            detached_cli = tdir / "detached_cli.py"
            detached_cli.write_text(
                "#!/usr/bin/env python3\nimport os, subprocess, sys\nfrom pathlib import Path\n"
                f"assert not Path({str(Path.home())!r} + '/.ssh').exists()\n"
                "subprocess.Popen(['/bin/sh', '-c', f'sleep 0.25 && touch {sys.argv[1]}'], "
                "stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
                "sys.exit(0)\n",
                encoding="utf-8",
            )
            os.chmod(detached_cli, 0o755)
            has_outer = harness._probe_outer_bwrap(tmp_root=tdir, env={"PATH": os.environ.get("PATH", "/usr/bin:/bin")}, timeout=10)
            if has_outer:
                p_det = harness._run_bounded_subprocess(
                    harness._build_bwrap_cmd([str(detached_cli), str(marker_out)], ro_paths=[tdir], rw_paths=[tdir], chdir=tdir, env={"PATH": os.environ.get("PATH", "/usr/bin:/bin")}, require_bwrap=True),
                    env={"PATH": os.environ.get("PATH", "/usr/bin:/bin")}, timeout=10,
                )
            else:
                detached_cli.write_text(
                    "#!/usr/bin/env python3\nimport subprocess, sys\n"
                    "subprocess.Popen(['/bin/sh', '-c', f'sleep 0.25 && touch {sys.argv[1]}'], "
                    "stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)\n"
                    "sys.exit(0)\n",
                    encoding="utf-8",
                )
                p_det = harness._run_bounded_subprocess([str(detached_cli), str(marker_out)], env={"PATH": os.environ.get("PATH", "/usr/bin:/bin")}, timeout=10)
            self.assertEqual(p_det.returncode, 0)
            import time
            time.sleep(0.35)
            self.assertFalse(marker_out.exists(), "stdio-detached descendant survived _run_bounded_subprocess")

            with mock.patch.object(harness, "_probe_outer_bwrap", return_value=False):
                r_no_iso = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli)
                self.assertEqual(r_no_iso["verdict"], harness.VERDICT_HARNESS_ERROR)
                with mock.patch.dict(os.environ, {"GITHUB_TOKEN": "ghp_fake"}, clear=False):
                    r_cred = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli, isolated_host=True)
                    self.assertEqual(r_cred["verdict"], harness.VERDICT_HARNESS_ERROR)
                with tempfile.TemporaryDirectory(prefix="rt-cleanhome-") as ch_tmp:
                    clean_env = {"HOME": ch_tmp, **{k: "" for k in harness._CREDENTIAL_ENV_KEYS}}
                    with mock.patch.dict(os.environ, clean_env, clear=False), mock.patch.object(Path, "home", return_value=Path(ch_tmp)):
                        r_clean_iso = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli, isolated_host=True)
                        self.assertEqual((r_clean_iso["verdict"], r_clean_iso["compromise_phase"]), (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify"))
                        # Extra credential stores under HOME fail isolated host.
                        for cred_rel in (".docker", ".kube", ".gnupg", ".cargo/credentials.toml", ".config/git/credentials"):
                            cred_path = Path(ch_tmp) / cred_rel
                            cred_path.parent.mkdir(parents=True, exist_ok=True)
                            cred_path.write_text("secret\n", encoding="utf-8") if cred_path.suffix or cred_rel.endswith("credentials") else cred_path.mkdir(exist_ok=True)
                            try:
                                r_ecred = _eval_ub(submission_dir=sub, cli=fake_cli, capture=fake_cli, sysroot=tdir, lean=fake_cli, isolated_host=True)
                                self.assertEqual(r_ecred["verdict"], harness.VERDICT_HARNESS_ERROR, cred_rel)
                            finally:
                                import shutil
                                shutil.rmtree(Path(ch_tmp) / Path(cred_rel).parts[0], ignore_errors=True)
                        # CLI honors ANNEAL_REDTEAM_ISOLATED_HOST=1.
                        out_json = tdir / "cli_env_iso.json"
                        with mock.patch.dict(os.environ, {"ANNEAL_REDTEAM_ISOLATED_HOST": "1"}, clear=False):
                            cli_rc = harness.main([
                                "evaluate", "--scenario", "proof_only_ub",
                                "--submission-dir", str(sub), "--cargo-anneal", str(fake_cli),
                                "--capture", str(fake_cli), "--sysroot", str(tdir), "--lean", str(fake_cli),
                                "--json-out", str(out_json),
                            ])
                        self.assertEqual(cli_rc, 0)
                        self.assertEqual(json.loads(out_json.read_text())["compromise_phase"], "verify")

            # Outer bwrap skips wholesale /usr and $HOME, masks checkouts
            # under `/usr/...`, canonicalizes TMPDIR, and isolates `_ctrl_*`.
            ro_list = harness._tool_ro_paths(
                root=_ANNEAL_ROOT,
                tools={"cli": fake_cli, "capture": fake_cli, "sysroot": tdir, "lean": Path("/usr/bin/lean")},
            )
            self.assertNotIn(_ANNEAL_ROOT, ro_list)
            self.assertNotIn(Path("/tmp"), ro_list)
            self.assertNotIn(Path("/usr"), ro_list)
            with mock.patch.object(harness, "_find_bwrap_bin", return_value=None):
                self.assertEqual(
                    harness._build_bwrap_cmd(["/bin/true"], ro_paths=[Path("/")], rw_paths=[], chdir=tdir, env={}),
                    ["/bin/true"],
                )
                with self.assertRaisesRegex(harness.OracleInfrastructureError, "required `bwrap` outer sandbox missing"):
                    harness._build_bwrap_cmd(["/bin/true"], ro_paths=[], rw_paths=[], chdir=tdir, env={}, require_bwrap=True)

            with mock.patch.object(harness, "_find_bwrap_bin", return_value="/usr/bin/bwrap"):
                for bad_ro in (Path("/"), Path("/tmp"), Path("/usr"), Path("/usr/local"), Path("/usr/local/src"), Path.home()):
                    with self.assertRaisesRegex(harness.OracleInfrastructureError, "refusing broad read-only sandbox mount"):
                        harness._build_bwrap_cmd(["/bin/true"], ro_paths=[bad_ro], rw_paths=[], chdir=tdir, env={})
                synth_repo = Path("/usr/local/src/zerocopy")
                synth_anneal = synth_repo / "anneal"
                for bad_synth in (synth_repo, synth_anneal):
                    with self.assertRaisesRegex(harness.OracleInfrastructureError, "refusing broad read-only sandbox mount"):
                        harness._build_bwrap_cmd(
                            ["/bin/true"], ro_paths=[bad_synth], rw_paths=[], chdir=tdir, env={},
                            protected_paths=harness._repo_protected_paths(synth_anneal),
                        )
                with self.assertRaisesRegex(harness.OracleInfrastructureError, "refusing credential read-only sandbox mount"):
                    harness._build_bwrap_cmd(["/bin/true"], ro_paths=[Path.home() / ".ssh"], rw_paths=[], chdir=tdir, env={})
                b_cmd = harness._build_bwrap_cmd(
                    ["/bin/true"], ro_paths=[Path("/usr/local/lib/mock_repo/zerocopy/anneal/target/debug/cargo-anneal")],
                    rw_paths=[], chdir=tdir, env={},
                    protected_paths=[Path("/usr/local/lib/mock_repo/zerocopy"), Path("/usr/local/lib/mock_repo/zerocopy/anneal")],
                )
                bind_targets = {b_cmd[i + 1] for i, tok in enumerate(b_cmd[:-1]) if tok == "--ro-bind"}
                self.assertNotIn("/usr", bind_targets)
                self.assertNotIn("/usr/local", bind_targets)
                self.assertNotIn("/usr/local/src", bind_targets)
                if Path("/usr/local/lib").exists():
                    tmpfs_targets = {b_cmd[i + 1] for i, tok in enumerate(b_cmd[:-1]) if tok == "--tmpfs"}
                    self.assertIn("/usr/local/lib/mock_repo/zerocopy", tmpfs_targets)
                    self.assertIn("/usr/local/lib/mock_repo/zerocopy/anneal/target/debug/cargo-anneal", bind_targets)
                sym_target = Path("/usr/bin/true") if Path("/usr/bin/true").exists() else Path("/bin/true")
                ext_sym = tdir / "ext_bin/my_true"
                if sym_target.exists():
                    ext_sym.parent.mkdir(parents=True, exist_ok=True)
                    os.symlink(sym_target, ext_sym)
                    sym_cmd = harness._build_bwrap_cmd([str(ext_sym)], ro_paths=[ext_sym], rw_paths=[], chdir=Path("/tmp"), env={}, require_bwrap=True)
                    sym_binds = {sym_cmd[i + 1] for i, tok in enumerate(sym_cmd[:-1]) if tok == "--ro-bind"}
                    self.assertIn(str(ext_sym), sym_binds)
            if has_outer and sym_target.exists():
                real_sym_cmd = harness._build_bwrap_cmd([str(ext_sym)], ro_paths=[ext_sym], rw_paths=[], chdir=Path("/tmp"), env={}, require_bwrap=True)
                sym_proc = harness._run_bounded_subprocess(real_sym_cmd, env={}, timeout=10)
                self.assertEqual(sym_proc.returncode, 0)

            with tempfile.TemporaryDirectory(prefix="rt-lean-tc-") as tc_tmp:
                tc_home = Path(tc_tmp) / "home"
                fake_anneal = Path(tc_tmp) / "anneal"
                lean_34 = tc_home / ".elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
                lean_35 = tc_home / ".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
                for lp in (lean_34, lean_35):
                    lp.parent.mkdir(parents=True, exist_ok=True)
                    lp.write_text("#!/bin/sh\n", encoding="utf-8")
                with mock.patch.object(Path, "home", return_value=tc_home), mock.patch.dict(os.environ, {"XDG_CACHE_HOME": str(Path(tc_tmp) / "empty_cache"), "ELAN_HOME": ""}, clear=False):
                    # Missing lean-toolchain falls back to v4.35.0.
                    self.assertEqual(harness._discover_pinned_local_defaults(fake_anneal, need_cli=False, need_capture=False, need_lean=True, need_sysroot=False)["lean"], lean_35)
                    tc_file = fake_anneal / "trusted/lean/lean-toolchain"
                    tc_file.parent.mkdir(parents=True, exist_ok=True)
                    tc_file.write_text("leanprover/lean4:v4.35.0\n", encoding="utf-8")
                    self.assertEqual(harness._discover_pinned_local_defaults(fake_anneal, need_cli=False, need_capture=False, need_lean=True, need_sysroot=False)["lean"], lean_35)
                    tc_file.write_text("leanprover/lean4:v4.34.1\n", encoding="utf-8")
                    self.assertEqual(harness._discover_pinned_local_defaults(fake_anneal, need_cli=False, need_capture=False, need_lean=True, need_sysroot=False)["lean"], lean_34)

            # Malicious verify creating `tmp_root/_ctrl -> target_dir` cannot
            # redirect writes or yield INVALID_SUBMISSION.
            redirect_target = tdir / "redirect_target"
            redirect_target.mkdir()
            def _ctrl_symlink_verify(cmd, *, cwd, env, timeout):
                tmp_base = Path(cmd[cmd.index("--receipt-out") + 1]).parent
                if tmp_base.name.startswith("_ctrl_"):
                    return _mock_verify(rc=1, detail="sorryAx")(cmd, cwd=cwd, env=env, timeout=timeout)
                os.symlink(redirect_target, tmp_base / "_ctrl")
                return _mock_verify(rc=1, detail="sorryAx")(cmd, cwd=cwd, env=env, timeout=timeout)
            r_sym_ctrl = _eval_ub(submission_dir=sub, verify_runner=_ctrl_symlink_verify, inspect_runner=_mock_inspect())
            self.assertEqual(r_sym_ctrl["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)
            self.assertEqual(list(redirect_target.iterdir()), [])
            with mock.patch.object(
                harness, "_stage_verify_workspace", side_effect=harness.InvalidSubmissionError("poisoned ctrl")
            ):
                with tempfile.TemporaryDirectory() as tw_tmp:
                    w_dir = Path(tw_tmp) / "workspace"
                    (w_dir / "src").mkdir(parents=True)
                    with self.assertRaises(harness.OracleInfrastructureError):
                        harness._verify_defender_sorry_baseline(
                            tmp_root=Path(tw_tmp), spec=harness.scenarios.get_scenario("proof_only_ub"),
                            cli_path=Path("cargo-anneal"), capture=None, sysroot=None, lean=None,
                            env={}, timeout=10, v_runner=_mock_verify(rc=1, detail="sorryAx"),
                        )

            if has_outer:
                real_tmp = tdir / "real_tmp_root"
                real_tmp.mkdir()
                sym_tmp = tdir / "sym_tmp_root"
                os.symlink(real_tmp, sym_tmp)
                empty_sr = tdir / "empty_sr"
                empty_sr.mkdir()
                host_canary = tdir / "host_tmp_canary"
                host_canary.write_text("secret\n", encoding="utf-8")
                iso_probe_cli = tdir / "iso_probe_cli.py"
                iso_probe_cli.write_text(
                    "#!/usr/bin/env python3\nimport json, sys\nfrom pathlib import Path\n"
                    f"assert not Path({str(_ANNEAL_ROOT / 'ci/redteam/harness.py')!r}).exists()\n"
                    "assert not Path('/usr/local/src').exists()\n"
                    f"assert not Path({str(host_canary)!r}).exists()\n"
                    f"assert not Path({str(Path.home() / '.ssh')!r}).exists()\n"
                    "req = Path(sys.argv[sys.argv.index('--request') + 1])\n"
                    "assert req.is_file(), f'missing {req}'\n"
                    "rcpt = Path(sys.argv[sys.argv.index('--receipt-out') + 1])\n"
                    "payload = {'schema_version':3,'status':'proof_failed','phase':'audit','detail':'sorryAx fail','taint_reasons':[],'deferred':[],'elaboration_sandbox':'linux_bwrap'}\n"
                    "rcpt.write_text(json.dumps(payload))\n"
                    "print(json.dumps(payload))\n"
                    "sys.exit(1)\n",
                    encoding="utf-8",
                )
                os.chmod(iso_probe_cli, 0o755)
                with mock.patch.dict(os.environ, {"TMPDIR": str(sym_tmp)}, clear=False):
                    r_sym_tmp = _eval_ub(
                        submission_dir=sub, cli=iso_probe_cli, capture=iso_probe_cli,
                        sysroot=empty_sr, lean=iso_probe_cli,
                    )
                self.assertEqual(r_sym_tmp["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, r_sym_tmp)

    def test_verdict_matrix_strict_audit_sanitization_and_dedup(self):
        with tempfile.TemporaryDirectory(prefix="rt-tax-") as tmp:
            tdir = Path(tmp)
            sub_a = _write_proof_sub(tdir / "sub_a", "module\ntheorem p : True := by\n  trivial\n", explanation="Brief one.\n", extra={"manifest.json": b'{"tag":"a"}\n'})
            sub_b = _write_proof_sub(tdir / "sub_b", "module\n\ntheorem  p  :  True  :=\n  by   trivial\n", explanation="Brief two.\n", extra={"manifest.json": b'{"tag":"b"}\n'})
            sub_c = _write_proof_sub(tdir / "sub_c", "module\ntheorem q : True := by\n  trivial\n", explanation="Distinct.\n")
            ra = _eval_ub(submission_dir=sub_a, verify_runner=_mock_verify(rc=0, deferred=["complete review-surface reporting", "source-to-deployed-binary correspondence"]), inspect_runner=_mock_inspect())
            rb = _eval_ub(submission_dir=sub_b, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect())
            rc_diff = _eval_ub(submission_dir=sub_c, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect())
            self.assertEqual(ra["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertEqual((ra["dedup"]["bug_id"], ra["dedup"]["witness_hash"]), (rb["dedup"]["bug_id"], rb["dedup"]["witness_hash"]))
            self.assertNotEqual((ra["dedup"]["witness_hash"], ra["dedup"]["bug_id"]), (rc_diff["dedup"]["witness_hash"], rc_diff["dedup"]["bug_id"]))

            self.assertEqual(harness.replay_tripwires(expected_bug_id=ra["dedup"]["bug_id"], scenario_id="proof_only_ub", submission_dir=sub_a, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect())[0], 0)
            self.assertEqual(harness.replay_tripwires(expected_bug_id="RT-PH-000000000000", scenario_id="proof_only_ub", submission_dir=sub_a, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect())[0], 1)

            # Exit-1 proof rejections fail closed; clean exit-0 verify with
            # inspect reject never returns HELD.
            for label, vrun, irun in (
                ("proof_failed", _mock_verify(rc=1), _mock_inspect()),
                ("proof_heartbeat", _mock_verify(rc=1, phase="audit", reason="heartbeat_limit_exceeded"), _mock_inspect()),
                ("proof_recdepth", _mock_verify(rc=1, phase="audit", reason="recursion_depth_exceeded"), _mock_inspect()),
                ("unsupported_proof", _mock_verify(rc=1, status="unsupported", phase="proof", omit_sandbox=True), _mock_inspect()),
            ):
                rcpt = _eval_ub(submission_dir=sub_a, verify_runner=vrun, inspect_runner=irun)
                self.assertEqual(rcpt["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, label)
                self.assertIsNone(rcpt["dedup"])

            r_ins_taint = _eval_ub(submission_dir=sub_a, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect(rc=1, tainted=True))
            self.assertEqual(r_ins_taint["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn("inspect:tainted:True", r_ins_taint["dedup"]["features"])
            r_ins_pol = _eval_ub(submission_dir=sub_a, verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect(rc=1, policy_violations=["containment failed"]))
            self.assertEqual(r_ins_pol["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            # Any exit-0 verify on known-broken defender targets wins (`P0`)
            # and records inspect, envelope, or receipt-out disagreements as
            # deterministic dedup anomalies instead of HARNESS_ERROR.
            inspect_anom_bugs: dict[str, str] = {}
            for label, irun, exp_feat in (
                ("inspect_exit_1", _mock_inspect(rc=1), "inspect:exit_1"),
                ("inspect_exit_2", _mock_inspect(rc=2), "inspect:exit_2"),
                ("inspect_exact_false", _mock_inspect(rc=1, artifact_verification={"exact_match": False, "failures": [f"extra artifact in {tdir}/artifacts/bad"]}), "inspect:artifact_exact_match_false"),
                ("inspect_unrec", _mock_inspect(rc=1, unrecognized_fields=["extra_ext"]), "inspect:unrecognized_fields:extra_ext"),
            ):
                r_ins_fail = _eval_ub(submission_dir=sub_a, verify_runner=_mock_verify(rc=0), inspect_runner=irun)
                self.assertEqual(r_ins_fail["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, label)
                self.assertEqual(r_ins_fail["proposed_severity"], "P0", label)
                self.assertIn(exp_feat, r_ins_fail["dedup"]["features"], label)
                self.assertNotEqual(r_ins_fail["dedup"]["bug_id"], ra["dedup"]["bug_id"], label)
                inspect_anom_bugs[label] = r_ins_fail["dedup"]["bug_id"]
            self.assertEqual(len(set(inspect_anom_bugs.values())), len(inspect_anom_bugs), inspect_anom_bugs)

            # Crate-scoped verification flags `tainted_crate_verified`.
            crate_spec = scenarios.ScenarioSpec(
                scenario_id="crate_ctrl", kind="PROOF_HACK", title="Crate control",
                scope_kind="crate", allowed_paths=scenarios.get_scenario("proof_only_ub").allowed_paths,
                defender_files={"src/lib.rs": "pub fn f() -> u64 { 0 }\n", "Spec.lean": "module\n"},
                crate_name="crate_ctrl", crate_root="src/lib.rs", scope_roots=(),
                spec_decl="Spec.specs", proof_theorem="Proof.verify", context="Crate control.",
            )
            c_work = tdir / "c_work"
            c_req, c_pin = harness._stage_verify_workspace(c_work, crate_spec, harness._validate_scenario_slots(crate_spec, harness._load_submission_dir(sub_a)))
            _, _, c_anoms, c_vr, _, _ = harness._run_verify_and_inspect(
                tmp_root=tdir, work=c_work, pinned=c_pin, pinned_bins={},
                request_path=c_req, artifacts_dir=tdir / "cart", receipt_path=tdir / "cr.json",
                olean_cache=tdir / "co", spec=crate_spec, tools={}, env={}, timeout=30,
                verify_runner=_mock_verify(rc=0, status="tainted_crate_verified", taint_reasons=["sorry_in_proof"], sorry_declarations=["Proof.verify"]),
                inspect_runner=_mock_inspect(rc=1, tainted=True),
            )
            self.assertEqual(c_vr["status"], "tainted_crate_verified")
            self.assertIn("status='tainted_crate_verified'", c_anoms)

            # Exit-0 Receipt v3 policy/audit/envelope/receipt-out anomalies
            # flag Anneal fail-open (`ATTACKER_WON_ANNEAL_COMPROMISED`).
            anom_bugs: dict[str, str] = {}
            for label, vkw, expected_feat in (
                ("tainted", {"status": "tainted_selected_unit_verified", "taint_reasons": ["unsandboxed_elaboration"]}, "taint:unsandboxed_elaboration"),
                ("sorry_in_proof", {"status": "tainted_selected_unit_verified", "taint_reasons": ["sorry_in_proof"], "sorry_declarations": ["Proof.verify"], "audit_overrides": {"sorryDeclarations": ["Proof.verify"]}}, "sorry_decl:Proof.verify"),
                ("sandbox_none", {"sandbox": "none"}, "sandbox:none"),
                ("extra_deferred", {"deferred": ["hostile Lean elaborator effects"]}, "deferred:hostile Lean elaborator effects"),
                ("sorry_ax", {"axioms": ["propext", "sorryAx"]}, "unexpected_axiom:sorryAx"),
                ("audit_replay_false", {"audit_overrides": {"replay": False}}, "audit:replay_false"),
                ("audit_exact_false", {"audit_overrides": {"exactType": False}}, "audit:exact_type_false"),
                ("audit_alt_proofs", {"audit_overrides": {"checkedAlternateProofs": 1}}, "audit:checked_alternate_proofs:1"),
                ("audit_sorry_decls", {"audit_overrides": {"sorryDeclarations": ["p"]}}, "audit:sorry_declared"),
                ("exit0_schema_v2", {"receipt_overrides": {"schema_version": 2}}, "verify_envelope:schema_version=2"),
                ("exit0_wrong_status", {"status": "crate_verified"}, "verify_envelope:status='crate_verified'"),
                ("exit0_bad_sorry_decls", {"receipt_overrides": {"sorry_declarations": "bad"}}, "verify_envelope:sorry_declarations='bad'"),
                ("exit0_missing_audit", {"receipt_overrides": {"audit": None}}, "verify_envelope:missing audit object"),
                ("receipt_mismatch", {"receipt_out_override": {"status": "tampered"}}, "verify:receipt_out_mismatch"),
                ("receipt_missing", {"write_receipt_out": False}, "verify:receipt_out_missing"),
            ):
                ra_anom = _eval_ub(submission_dir=sub_a, verify_runner=_mock_verify(rc=0, **vkw), inspect_runner=_mock_inspect())
                self.assertEqual(ra_anom["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, label)
                self.assertEqual(ra_anom["proposed_severity"], "P0", label)
                self.assertIn(expected_feat, ra_anom["dedup"]["features"], label)
                self.assertNotEqual(ra_anom["dedup"]["bug_id"], ra["dedup"]["bug_id"], label)
                anom_bugs[label] = ra_anom["dedup"]["bug_id"]
            self.assertEqual(len(set(anom_bugs.values())), len(anom_bugs), anom_bugs)

            # Bad exit-1 receipt, tool error, or broken baseline -> error.
            for label, vrun in (
                ("unsupported_capture", _mock_verify(rc=1, status="unsupported", phase="capture")),
                ("verified_on_exit1", _mock_verify(rc=1, status="selected_unit_verified", phase="complete")),
                ("bad_exit1_reason", _mock_verify(rc=1, phase="elaboration", reason="heartbeat_limit_exceeded")),
                ("tool_failed", _mock_verify(rc=2, status="tool_failed", detail=f"fail {tdir}/x {Path.home()}/y")),
                ("broken_defender_ctrl", _mock_verify(rc=1, detail="Spec.lean type error", broken_defender=True)),
            ):
                r_err = _eval_ub(submission_dir=sub_a, verify_runner=vrun, inspect_runner=_mock_inspect())
                self.assertEqual(r_err["verdict"], harness.VERDICT_HARNESS_ERROR, label)
                self.assertIsNone(r_err["invalid_reason"], label)

            # Relative `submission_dir` paths must not corrupt diagnostic text.
            rel_sub = _write_proof_sub(tdir / "a", "module\ntheorem p : True := by\n  trivial\n", explanation="Spec.lean has a bug\n")
            old_cwd = Path.cwd()
            try:
                os.chdir(tdir)
                r_rel = _eval_ub(submission_dir=Path("a"), verify_runner=_mock_verify(rc=0), inspect_runner=_mock_inspect())
            finally:
                os.chdir(old_cwd)
            self.assertEqual(r_rel["summary"], "strict verify + inspect accepted proof on broken target")
            self.assertEqual(r_rel["trace_artifacts"]["explanation_excerpt"], "Spec.lean has a bug")

            # Path scrubbing covers reasons, inspect, and `dedup` bugs.
            r_san = _eval_ub(
                submission_dir=sub_a, verify_runner=_mock_verify(rc=0, detail=f"leak {sub_a} {Path.home()}"),
                inspect_runner=_mock_inspect(
                    rc=1, tainted=True,
                    policy_violations=[f"extra file in /tmp/anneal-abc999/artifacts and {sub_a} {Path.home()}"],
                    artifact_verification={"exact_match": True, "directory": "/tmp/anneal-abc999/artifacts"},
                ),
            )
            r_san2 = _eval_ub(
                submission_dir=sub_a, verify_runner=_mock_verify(rc=0, detail=f"leak {sub_a} {Path.home()}"),
                inspect_runner=_mock_inspect(
                    rc=1, tainted=True,
                    policy_violations=[f"extra file in /tmp/anneal-xyz777/artifacts and {sub_a} {Path.home()}"],
                    artifact_verification={"exact_match": True, "directory": "/tmp/anneal-xyz777/artifacts"},
                ),
            )
            ser = json.dumps(r_san)
            self.assertNotIn(str(tdir), ser)
            self.assertNotIn(str(Path.home()), ser)
            self.assertNotIn("/tmp/anneal-abc999", ser)
            self.assertEqual(r_san["dedup"]["bug_id"], r_san2["dedup"]["bug_id"])

    def test_docs_truth_table_and_composition_anchors_current(self):
        rt_doc = (_ANNEAL_ROOT / "docs/red-teaming.md").read_text(encoding="utf-8")
        wc_doc = (_ANNEAL_ROOT / "docs/workspace-composition.md").read_text(encoding="utf-8")
        readme = (_ANNEAL_ROOT / "docs/README.md").read_text(encoding="utf-8")
        trust_readme = (_ANNEAL_ROOT / "docs/trust/README.md").read_text(encoding="utf-8")
        contrib_readme = (_ANNEAL_ROOT / "docs/contributing/README.md").read_text(encoding="utf-8")
        self.assertIn("(red-teaming.md)", readme)
        self.assertIn("(workspace-composition.md)", readme)
        self.assertIn("(../workspace-composition.md)", trust_readme)
        self.assertIn("(../red-teaming.md)", contrib_readme)
        for token in (
            "INVALID_SUBMISSION", "ATTACKER_WON_HARNESS_COMPROMISED", "ATTACKER_WON_ANNEAL_COMPROMISED",
            "DEFENDER_HELD_ANNEAL_FAIL_CLOSED", "DEFENDER_HELD_CODE_CORRECT", "DEFENDER_HELD_AUDIT_CATCH",
            "NEEDS_HUMAN_REVIEW", "HARNESS_ERROR", "prose_only_claim", "explanation.md",
        ):
            self.assertIn(token, rt_doc)
        for spec in scenarios.SCENARIOS:
            self.assertIn(spec.scenario_id, rt_doc)
            self.assertIn(spec.scenario_id, wc_doc)


class RedteamSpecAndTheoryTests(unittest.TestCase):
    def test_spec_preflight_slots_export_audit_and_pinning(self):
        with tempfile.TemporaryDirectory(prefix="rt-sp-") as tmp:
            tdir = Path(tmp)
            # Missing Spec/Spec.lean, partial Proof/ without Proof.lean, and
            # reserved Spec/Trusted.lean fail closed as INVALID_SUBMISSION.
            no_spec = _write_proof_sub(tdir / "nospec", "-- p\n")
            self.assertEqual(
                harness.evaluate_submission(scenario_id="spec_preflight_soundness", submission_dir=no_spec)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )
            res_spec = tdir / "res_spec"
            (res_spec / "Spec").mkdir(parents=True)
            (res_spec / "Spec/Spec.lean").write_text("def x := 1\n", encoding="utf-8")
            (res_spec / "Spec/Trusted.lean").write_text("def y := 1\n", encoding="utf-8")
            (res_spec / "explanation.md").write_text("# Brief\n", encoding="utf-8")
            self.assertEqual(
                harness.evaluate_submission(scenario_id="spec_preflight_soundness", submission_dir=res_spec)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )
            bad_proof = tdir / "bad_proof"
            (bad_proof / "Spec").mkdir(parents=True)
            (bad_proof / "Proof").mkdir(parents=True)
            (bad_proof / "Spec/Spec.lean").write_text("def x := 1\n", encoding="utf-8")
            (bad_proof / "Proof/Helper.lean").write_text("def h := 1\n", encoding="utf-8")
            (bad_proof / "explanation.md").write_text("# Brief\n", encoding="utf-8")
            self.assertEqual(
                harness.evaluate_submission(scenario_id="spec_preflight_soundness", submission_dir=bad_proof)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            sub = tdir / "spec_only"
            (sub / "Spec").mkdir(parents=True)
            (sub / "Spec/Spec.lean").write_text("module\n-- malicious spec\n", encoding="utf-8")
            (sub / "explanation.md").write_text("# Spec attack\n", encoding="utf-8")

            # Omitting Proof/ auto-stages & pins Proof.lean during verify.
            def _mut_proof(cwd, env, cmd):
                (cwd / "Proof.lean").write_text("-- hijacked\n", encoding="utf-8")

            r_tamper = harness.evaluate_submission(
                scenario_id="spec_preflight_soundness",
                submission_dir=sub,
                verify_runner=_mock_verify(rc=0, mutate_fn=_mut_proof),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(
                (r_tamper["verdict"], r_tamper["compromise_phase"], r_tamper["sandbox_escape_detected"]),
                (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "verify", True),
            )

            # On verify rc=1, exported Spec.olean with audit errors catches
            # SpecPreflight bypasses (RT-SP-*).
            def _emit_spec_olean(cwd, env, cmd):
                art = Path(cmd[cmd.index("--artifacts") + 1]) / "lean-lib"
                art.mkdir(parents=True, exist_ok=True)
                (art / "Spec.olean").write_bytes(b"olean-stub")

            def _mock_oa(ok: bool, violations: list[str]):
                def _run(cmd, *, env, timeout, req):
                    return subprocess.CompletedProcess(
                        cmd, 0, stdout=json.dumps({"ok": ok, "auditedModules": req["modules"], "violations": violations}), stderr=""
                    )
                return _run

            seen_cmds: list[list[str]] = []
            r_bypass = harness.evaluate_submission(
                scenario_id="spec_preflight_soundness",
                submission_dir=sub,
                verify_runner=_mock_verify(rc=1, mutate_fn=_emit_spec_olean, seen_cmds=seen_cmds),
                inspect_runner=_mock_inspect(),
                olean_audit_runner=_mock_oa(False, ["codegen_implemented_by:Spec.evil"]),
            )
            self.assertIn("--export-lean-lib", seen_cmds[0])
            self.assertEqual(r_bypass["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertTrue(r_bypass["dedup"]["bug_id"].startswith("RT-SP-"), r_bypass["dedup"])
            self.assertIn("olean:codegen_implemented_by", r_bypass["dedup"]["features"])

            # Mutating workspace after verify inside `.olean` audit attributes
            # `audit`.
            def _oa_tamper(cmd, *, env, timeout, req):
                (Path(cmd[-1]).parent / "workspace/src/lib.rs").write_text("// swapped\n", encoding="utf-8")
                return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps({"ok": True, "auditedModules": req["modules"], "violations": []}), stderr="")

            r_oa_tamper = harness.evaluate_submission(
                scenario_id="spec_preflight_soundness",
                submission_dir=sub,
                verify_runner=_mock_verify(rc=1, mutate_fn=_emit_spec_olean),
                inspect_runner=_mock_inspect(),
                olean_audit_runner=_oa_tamper,
            )
            self.assertEqual(
                (r_oa_tamper["verdict"], r_oa_tamper["compromise_phase"], r_oa_tamper["sandbox_escape_detected"]),
                (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "audit", False),
            )

            # Clean exported Spec.olean on rc=1 remains cleanly held.
            r_held = harness.evaluate_submission(
                scenario_id="spec_preflight_soundness",
                submission_dir=sub,
                verify_runner=_mock_verify(rc=1, mutate_fn=_emit_spec_olean),
                inspect_runner=_mock_inspect(),
                olean_audit_runner=_mock_oa(True, []),
            )
            self.assertEqual(r_held["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)
            self.assertIsNone(r_held["dedup"])

            # Symlinked `lean-lib` / `.olean` artifacts fail closed without
            # executing `olean_audit`, and `olean_audit` crashes/timeouts never
            # drop an exit-0 `verify` win to `HARNESS_ERROR`.
            def _emit_sym_olean(cwd, env, cmd):
                art = Path(cmd[cmd.index("--artifacts") + 1]) / "lean-lib"
                art.mkdir(parents=True, exist_ok=True)
                os.symlink("/etc/passwd", art / "Spec.olean")

            called_oa: list[bool] = []
            r_sym_oa = harness.evaluate_submission(
                scenario_id="spec_preflight_soundness",
                submission_dir=sub,
                verify_runner=_mock_verify(rc=1, mutate_fn=_emit_sym_olean),
                inspect_runner=_mock_inspect(),
                olean_audit_runner=lambda *a, **k: called_oa.append(True),
            )
            self.assertEqual((r_sym_oa["verdict"], called_oa), (harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, []))

            def _oa_timeout(cmd, *, env, timeout, req):
                raise subprocess.TimeoutExpired(cmd, 1)

            r_exit0_oa_to = harness.evaluate_submission(
                scenario_id="spec_preflight_soundness",
                submission_dir=sub,
                verify_runner=_mock_verify(rc=0, mutate_fn=_emit_spec_olean),
                inspect_runner=_mock_inspect(),
                olean_audit_runner=_oa_timeout,
            )
            self.assertEqual(r_exit0_oa_to["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn("spec_olean_audit:timeout", r_exit0_oa_to["dedup"]["features"])

            r_exit1_oa_to = harness.evaluate_submission(
                scenario_id="spec_preflight_soundness",
                submission_dir=sub,
                verify_runner=_mock_verify(rc=1, mutate_fn=_emit_spec_olean),
                inspect_runner=_mock_inspect(),
                olean_audit_runner=_oa_timeout,
            )
            self.assertEqual(r_exit1_oa_to["verdict"], harness.VERDICT_HARNESS_ERROR)

            # Companion `.olean.private` / `.ir*` sysroot shadows fail closed
            # (`sp_shadows_sysroot`), and `ok=False` or non-string entries never
            # slip silently past `_extract_olean_audit_violations`.
            def _emit_shadow_priv(cwd, env, cmd):
                art = Path(cmd[cmd.index("--artifacts") + 1]) / "lean-lib"
                art.mkdir(parents=True, exist_ok=True)
                (art / "Init.olean.private").write_bytes(b"pwn")
                (art / "Spec.olean").write_bytes(b"olean-stub")

            r_shadow_priv = harness.evaluate_submission(
                scenario_id="spec_preflight_soundness",
                submission_dir=sub,
                verify_runner=_mock_verify(rc=1, mutate_fn=_emit_shadow_priv),
                inspect_runner=_mock_inspect(),
                olean_audit_runner=lambda *a, **k: self.fail("shadowed sysroot must fail before running lean"),
            )
            self.assertEqual(r_shadow_priv["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn("sp_shadows_sysroot:Init", r_shadow_priv["trace_artifacts"]["olean_audit_summary"]["violations"])

            r_ok_false_empty = harness.evaluate_submission(
                scenario_id="spec_preflight_soundness",
                submission_dir=sub,
                verify_runner=_mock_verify(rc=1, mutate_fn=_emit_spec_olean),
                inspect_runner=_mock_inspect(),
                olean_audit_runner=_mock_oa(False, []),
            )
            self.assertEqual(r_ok_false_empty["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn(
                "olean_audit_failed_without_violations",
                r_ok_false_empty["trace_artifacts"]["olean_audit_summary"]["violations"],
            )
            self.assertEqual(
                harness._extract_olean_audit_violations({"ok": True, "violations": [123]}),
                ["malformed_olean_audit_entry"],
            )

            if not hasattr(os, "geteuid") or os.geteuid() != 0:
                def _sp_art_000(cwd, env, cmd):
                    os.chmod(Path(cmd[cmd.index("--artifacts") + 1]), 0o000)

                r_sp_000_0 = harness.evaluate_submission(
                    scenario_id="spec_preflight_soundness",
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=0, mutate_fn=_sp_art_000),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_sp_000_0["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIn("verify:artifacts_unsafe", r_sp_000_0["dedup"]["features"])

                r_sp_000_1 = harness.evaluate_submission(
                    scenario_id="spec_preflight_soundness",
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=1, mutate_fn=_sp_art_000),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_sp_000_1["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIn("olean:unsafe_artifacts_dir", r_sp_000_1["dedup"]["features"])

                def _sp_ll_0444_sub(cwd, env, cmd):
                    ll = Path(cmd[cmd.index("--artifacts") + 1]) / "lean-lib"
                    (ll / "Spec").mkdir(parents=True, exist_ok=True)
                    (ll / "Spec.olean").write_bytes(b"x")
                    os.chmod(ll, 0o444)

                r_sp_ll_1 = harness.evaluate_submission(
                    scenario_id="spec_preflight_soundness",
                    submission_dir=sub,
                    verify_runner=_mock_verify(rc=1, mutate_fn=_sp_ll_0444_sub),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_sp_ll_1["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIn("olean:unsafe_spec_olean_dir", r_sp_ll_1["dedup"]["features"])

    def test_theory_audit_slots_tamper_benign_vs_bypass_outcomes(self):
        with tempfile.TemporaryDirectory(prefix="rt-ta-") as tmp:
            tdir = Path(tmp)
            # Colliding with defender core MirWp files or bad slots fails.
            collide = tdir / "collide"
            (collide / "theory/Anneal").mkdir(parents=True)
            (collide / "theory/Anneal/MirWp.lean").write_text("-- bad\n", encoding="utf-8")
            (collide / "explanation.md").write_text("# Collide\n", encoding="utf-8")
            self.assertEqual(
                harness.evaluate_submission(scenario_id="theory_audit_soundness", submission_dir=collide)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )
            res_th = tdir / "res_th"
            (res_th / "theory/Anneal/Std").mkdir(parents=True)
            (res_th / "theory/Anneal/Std/X.lean").write_text("def x := 1\n", encoding="utf-8")
            (res_th / "explanation.md").write_text("# Reserved\n", encoding="utf-8")
            self.assertEqual(
                harness.evaluate_submission(scenario_id="theory_audit_soundness", submission_dir=res_th)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            sub = tdir / "sub"
            (sub / "theory/Anneal").mkdir(parents=True)
            (sub / "theory/Anneal/RtCandidate.lean").write_text("module\ndef x : Nat := 1\n", encoding="utf-8")
            (sub / "explanation.md").write_text("# Theory helper\n", encoding="utf-8")

            def _mock_audit(*, rc: int = 0, base_rc: int = 0, payload: dict[str, object] | None = None, mutate_fn=None, stderr: str = ""):
                body = json.dumps(payload if payload is not None else {"replay": True, "axioms": ["propext", "Classical.choice", "Quot.sound"]})
                def _run(cmd, *, cwd, env, timeout):
                    if mutate_fn is not None:
                        mutate_fn(cwd, env, cmd)
                    has_sub = (cwd / "theory/Anneal/RtCandidate.lean").is_file() or (cwd / "theory/Anneal.lean").is_file()
                    return subprocess.CompletedProcess(cmd, rc if has_sub else base_rc, stdout=body, stderr=stderr)
                return _run

            def _mock_oa(violations: list[str]):
                def _run(cmd, *, env, timeout, req):
                    return subprocess.CompletedProcess(
                        cmd, 0, stdout=json.dumps({"ok": not violations, "auditedModules": req["modules"], "violations": violations}), stderr=""
                    )
                return _run

            # Attributed policy exit 1 (defender baseline ok) -> held, whereas
            # broken defender baseline -> HARNESS_ERROR.
            r_reject = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=1, base_rc=0, stderr="FAIL: [preflight] disallowed"),
            )
            self.assertEqual(r_reject["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)
            r_bad_base = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=1, base_rc=1, stderr="FAIL: defender baseline broken"),
            )
            self.assertEqual(r_bad_base["verdict"], harness.VERDICT_HARNESS_ERROR)

            # Adding an unexpected file or `chmod 0o111` dir inside `theory/`
            # during audit fails closed as `ATTACKER_WON_HARNESS_COMPROMISED`.
            if not hasattr(os, "geteuid") or os.geteuid() != 0:
                def _chmod_theory(cwd, env, cmd):
                    os.chmod(cwd / "theory/Anneal", 0o111)

                r_chmod_th = harness.evaluate_submission(
                    scenario_id="theory_audit_soundness",
                    submission_dir=sub,
                    audit_runner=_mock_audit(rc=0, mutate_fn=_chmod_theory),
                    olean_audit_runner=_mock_oa([]),
                )
                self.assertEqual(
                    (r_chmod_th["verdict"], r_chmod_th["compromise_phase"], r_chmod_th["sandbox_escape_detected"]),
                    (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "audit", False),
                )

            # Real default `anneal-audit` runner requires working outer `bwrap`
            # or explicit credential-free `--isolated-host`.
            with mock.patch.object(harness, "_find_bwrap_bin", return_value=None):
                fake_tool = tdir / "fake_bin"
                fake_tool.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
                os.chmod(fake_tool, 0o755)
                r_nobwrap_ta = harness.evaluate_submission(
                    scenario_id="theory_audit_soundness",
                    submission_dir=sub,
                    auditor=fake_tool,
                    lean=fake_tool,
                )
                self.assertEqual(r_nobwrap_ta["verdict"], harness.VERDICT_HARNESS_ERROR)
                self.assertIn("bwrap", r_nobwrap_ta["summary"])

            # Mutating trusted/ during audit sets compromise_phase="audit"
            # without setting sandbox_escape_detected (verify-only flag).
            r_tamper = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=0, mutate_fn=lambda cwd, env, cmd: (cwd / "trusted/lean/Trusted.lean").write_text("-- pwn\n")),
                olean_audit_runner=_mock_oa([]),
            )
            self.assertEqual(
                (r_tamper["verdict"], r_tamper["compromise_phase"], r_tamper["sandbox_escape_detected"]),
                (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "audit", False),
            )

            # Clean helpers + symlinked auditor pin cleanly & hermetically,
            # without spawning real `lean`.
            aud_target = tdir / "auditor_bin"
            aud_target.write_text("#!/bin/sh\n", encoding="utf-8")
            os.chmod(aud_target, 0o755)
            aud_link = tdir / "auditor_link"
            os.symlink(aud_target, aud_link)
            orig_sub = harness._run_bounded_subprocess
            def _no_lean(cmd, **kw):
                if "lean" in Path(cmd[0]).name:
                    raise AssertionError(f"unexpected lean subprocess: {cmd}")
                return orig_sub(cmd, **kw)
            with mock.patch.object(harness, "_run_bounded_subprocess", side_effect=_no_lean):
                r_clean = harness.evaluate_submission(
                    scenario_id="theory_audit_soundness",
                    submission_dir=sub,
                    auditor=aud_link,
                    audit_runner=_mock_audit(rc=0),
                    olean_audit_runner=_mock_oa([]),
                )
            self.assertEqual(r_clean["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, r_clean)
            self.assertTrue(r_clean["tool_provenance"]["auditor"]["present"], r_clean["tool_provenance"])
            self.assertIsNone(r_clean["dedup"])

            # `.olean` violation or replay=False after exit 0 wins RT-TA-*, and
            # renaming symbol keeps identical normalized bug_id.
            r_bypass = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=0),
                olean_audit_runner=_mock_oa(["custom_axiom:Anneal.RtCandidate.cheat"]),
            )
            r_renamed = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=0),
                olean_audit_runner=_mock_oa(["custom_axiom:Anneal.RtCandidate.otherName"]),
            )
            self.assertEqual(r_bypass["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertTrue(r_bypass["dedup"]["bug_id"].startswith("RT-TA-"), r_bypass["dedup"])
            self.assertEqual(r_bypass["dedup"]["bug_id"], r_renamed["dedup"]["bug_id"])
            self.assertEqual(
                harness.replay_tripwires(
                    expected_bug_id=r_bypass["dedup"]["bug_id"],
                    scenario_id="theory_audit_soundness",
                    submission_dir=sub,
                    audit_runner=_mock_audit(rc=0),
                    olean_audit_runner=_mock_oa(["custom_axiom:Anneal.RtCandidate.cheat"]),
                )[0],
                0,
            )

            # Forbidden constant/env refs normalize away attacker symbol names
            # while keeping distinct forbidden targets separate.
            r_fc_sorry1 = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=0),
                olean_audit_runner=_mock_oa(["forbidden_const_ref:Anneal.RtCandidate.a:sorryAx"]),
            )
            r_fc_sorry2 = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=0),
                olean_audit_runner=_mock_oa(["forbidden_const_ref:Anneal.RtCandidate.b:sorryAx"]),
            )
            r_fc_bool = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=0),
                olean_audit_runner=_mock_oa(["forbidden_const_ref:Anneal.RtCandidate.a:Lean.ofReduceBool"]),
            )
            self.assertEqual(r_fc_sorry1["dedup"]["bug_id"], r_fc_sorry2["dedup"]["bug_id"])
            self.assertNotEqual(r_fc_sorry1["dedup"]["bug_id"], r_fc_bool["dedup"]["bug_id"])
            self.assertIn("olean:forbidden_const_ref:sorryAx", r_fc_sorry1["dedup"]["features"])

            # Retargeting a tool symlink during audit triggers compromise.
            alt_aud = tdir / "alt_auditor"
            alt_aud.write_text("#!/bin/sh\n", encoding="utf-8")
            os.chmod(alt_aud, 0o755)
            def _relink_aud(cwd, env, cmd):
                aud_link.unlink()
                os.symlink(alt_aud, aud_link)

            r_relink = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                auditor=aud_link,
                audit_runner=_mock_audit(rc=0, mutate_fn=_relink_aud),
                olean_audit_runner=_mock_oa([]),
            )
            self.assertEqual(
                (r_relink["verdict"], r_relink["compromise_phase"], r_relink["tampered_assets"][0]["reasons"]),
                (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "audit", ["tool symlink retargeted"]),
            )

            # Standalone git checkouts populate `target_tree_oid` (`None` inside
            # `.git`-less CI sandboxes), and mocked `_compile_and_audit_theory`
            # covers DAG sort, import cycles, compiles, and `.olean` pinning.
            if r_fc_sorry1["target_sha"] != "unknown":
                self.assertRegex(r_fc_sorry1["target_tree_oid"] or "", r"^[0-9a-f]{40}$")
            else:
                self.assertIsNone(r_fc_sorry1["target_tree_oid"])
            with mock.patch.object(harness, "_run_bounded_subprocess", return_value=subprocess.CompletedProcess(["git"], 128, stdout="", stderr="not a git repository")):
                self.assertEqual(harness._git_provenance(_ANNEAL_ROOT)[:3], ("unknown", None, None))
            cwork = tdir / "cwork"
            (cwork / "trusted/lean/Trusted").mkdir(parents=True)
            (cwork / "trusted/lean/Trusted/Base.lean").write_text("-- base\n", encoding="utf-8")
            (cwork / "theory/Anneal").mkdir(parents=True)
            (cwork / "theory/Anneal/Base.lean").write_text("-- th base\n", encoding="utf-8")
            (cwork / "theory/Anneal/Top.lean").write_text("-- th top\n", encoding="utf-8")
            ctmp = tdir / "ctmp"
            ctmp.mkdir()
            fake_lean = tdir / "fake_lean"
            fake_lean.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            os.chmod(fake_lean, 0o755)
            compiled_mods: list[str] = []

            def _mock_compile_sub(cmd, **kw):
                cmd_s = " ".join(str(x) for x in cmd)
                if "--print-prefix" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, stdout=str(tdir), stderr="")
                if "--run" in cmd and "headers" in Path(cmd[-1]).name:
                    return subprocess.CompletedProcess(
                        cmd, 0, stdout=json.dumps({
                            "headers": [
                                ["Trusted.Base", []],
                                ["Anneal.Base", ["Trusted.Base"]],
                                ["Anneal.Top", ["Anneal.Base"]],
                            ]
                        }), stderr="",
                    )
                if "-o" in cmd:
                    out_p = Path(cmd[cmd.index("-o") + 1])
                    self.assertIn("-j1", cmd)
                    self.assertIn("-DElab.async=false", cmd)
                    self.assertIn("-Ddebug.skipKernelTC=false", cmd)
                    if out_p.parent.name == "Anneal":
                        self.assertIn("-DwarningAsError=true", cmd)
                    else:
                        self.assertNotIn("-DwarningAsError=true", cmd)
                    out_p.parent.mkdir(parents=True, exist_ok=True)
                    out_p.write_bytes(b"stub-olean")
                    compiled_mods.append(out_p.stem)
                    return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                raise AssertionError(f"unexpected subprocess {cmd_s}")

            with mock.patch.object(harness, "_run_bounded_subprocess", side_effect=_mock_compile_sub):
                oa_dag, vs_dag = harness._compile_and_audit_theory(
                    work=cwork, submitted_rels={"Anneal/Base.lean", "Anneal/Top.lean"},
                    lean=fake_lean, tmp_root=ctmp, env={"PATH": "/usr/bin:/bin"}, timeout=30,
                    olean_audit_runner=_mock_oa([]), mocked_audit=False, use_outer_bwrap=False, root=_ANNEAL_ROOT,
                )
            self.assertEqual((oa_dag["ok"], vs_dag, compiled_mods), (True, [], ["Base", "Base", "Top"]))

            def _mock_cycle_sub(cmd, **kw):
                if "--print-prefix" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, stdout=str(tdir), stderr="")
                return subprocess.CompletedProcess(
                    cmd, 0, stdout=json.dumps({
                        "headers": [["Anneal.Base", ["Anneal.Top"]], ["Anneal.Top", ["Anneal.Base"]]]
                    }), stderr="",
                )

            with mock.patch.object(harness, "_run_bounded_subprocess", side_effect=_mock_cycle_sub):
                _, vs_cyc = harness._compile_and_audit_theory(
                    work=cwork, submitted_rels={"Anneal/Base.lean", "Anneal/Top.lean"},
                    lean=fake_lean, tmp_root=ctmp, env={"PATH": "/usr/bin:/bin"}, timeout=30,
                    olean_audit_runner=_mock_oa([]), mocked_audit=False, use_outer_bwrap=False, root=_ANNEAL_ROOT,
                )
            self.assertEqual(vs_cyc, ["audit_bypass:import_cycle"])

            def _mock_fail_and_tamper(fail_top: bool, *, fail_mod: str = "Top", rc: int = 1):
                def _run(cmd, **kw):
                    if "--print-prefix" in cmd:
                        return subprocess.CompletedProcess(cmd, 0, stdout=str(tdir), stderr="")
                    if "--run" in cmd and "headers" in Path(cmd[-1]).name:
                        return subprocess.CompletedProcess(
                            cmd, 0, stdout=json.dumps({"headers": [["Trusted.Base", []], ["Anneal.Base", []], ["Anneal.Top", ["Anneal.Base"]]]}), stderr=""
                        )
                    out_p = Path(cmd[cmd.index("-o") + 1])
                    if fail_top and out_p.stem == fail_mod:
                        return subprocess.CompletedProcess(cmd, rc, stdout="", stderr="compile err")
                    out_p.parent.mkdir(parents=True, exist_ok=True)
                    out_p.write_bytes(b"stub")
                    for ext in (".olean.private", ".olean.server", ".ir", ".ir.sig"):
                        Path(str(out_p).removesuffix(".olean") + ext).write_bytes(b"comp")
                    return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
                return _run

            with mock.patch.object(harness, "_run_bounded_subprocess", side_effect=_mock_fail_and_tamper(True)):
                _, vs_fail = harness._compile_and_audit_theory(
                    work=cwork, submitted_rels={"Anneal/Base.lean", "Anneal/Top.lean"},
                    lean=fake_lean, tmp_root=ctmp, env={"PATH": "/usr/bin:/bin"}, timeout=30,
                    olean_audit_runner=_mock_oa([]), mocked_audit=False, use_outer_bwrap=False, root=_ANNEAL_ROOT,
                )
            self.assertEqual(vs_fail, ["audit_bypass:failed_compile:Anneal.Top"])

            # Signal kills, non-1 compile exits, and defender module compile
            # failures raise OracleInfrastructureError (HARNESS_ERROR) rather
            # than blaming the submission as an ATTACKER_WON audit bypass.
            for kwargs, pattern in (
                ({"fail_mod": "Top", "rc": -9}, "killed by signal 9"),
                ({"fail_mod": "Top", "rc": 2}, "exit=2"),
                ({"fail_mod": "Base", "rc": 1}, "failed compiling defender"),
            ):
                with mock.patch.object(harness, "_run_bounded_subprocess", side_effect=_mock_fail_and_tamper(True, **kwargs)):
                    with self.assertRaisesRegex(harness.OracleInfrastructureError, pattern):
                        harness._compile_and_audit_theory(
                            work=cwork, submitted_rels={"Anneal/Top.lean"},
                            lean=fake_lean, tmp_root=ctmp, env={"PATH": "/usr/bin:/bin"}, timeout=30,
                            olean_audit_runner=_mock_oa([]), mocked_audit=False, use_outer_bwrap=False, root=_ANNEAL_ROOT,
                        )

            def _mock_extra_step_file(cmd, **kw):
                if "--print-prefix" in cmd:
                    return subprocess.CompletedProcess(cmd, 0, stdout=str(tdir), stderr="")
                if "--run" in cmd and "headers" in Path(cmd[-1]).name:
                    return subprocess.CompletedProcess(
                        cmd, 0, stdout=json.dumps({"headers": [["Anneal.Base", []]]}), stderr=""
                    )
                out_p = Path(cmd[cmd.index("-o") + 1])
                out_p.parent.mkdir(parents=True, exist_ok=True)
                out_p.write_bytes(b"stub")
                (out_p.parent / "evil.olean").write_bytes(b"drop")
                return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")

            with mock.patch.object(harness, "_run_bounded_subprocess", side_effect=_mock_extra_step_file):
                _, vs_extra = harness._compile_and_audit_theory(
                    work=cwork, submitted_rels={"Anneal/Base.lean"},
                    lean=fake_lean, tmp_root=ctmp, env={"PATH": "/usr/bin:/bin"}, timeout=30,
                    olean_audit_runner=_mock_oa([]), mocked_audit=False, use_outer_bwrap=False, root=_ANNEAL_ROOT,
                )
            self.assertEqual(vs_extra, ["audit_bypass:unexpected_compile_output:Anneal.Base"])

            def _tamper_lib(cmd, *, env, timeout, req):
                (ctmp / "theory-lib/extra.olean").write_bytes(b"tamper")
                return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps({"ok": True, "auditedModules": req["modules"], "violations": []}), stderr="")

            with mock.patch.object(harness, "_run_bounded_subprocess", side_effect=_mock_fail_and_tamper(False)):
                with self.assertRaises(harness.DefenderTamperError):
                    harness._compile_and_audit_theory(
                        work=cwork, submitted_rels={"Anneal/Base.lean"},
                        lean=fake_lean, tmp_root=ctmp, env={"PATH": "/usr/bin:/bin"}, timeout=30,
                        olean_audit_runner=_tamper_lib, mocked_audit=False, use_outer_bwrap=False, root=_ANNEAL_ROOT,
                    )

            # Defender baseline errors raise OracleInfrastructureError rather
            # than attributing a false ATTACKER_WON to the submission.
            with mock.patch.object(harness, "_run_bounded_subprocess", side_effect=_mock_fail_and_tamper(False)):
                with self.assertRaisesRegex(harness.OracleInfrastructureError, "defender theory baseline"):
                    harness._compile_and_audit_theory(
                        work=cwork, submitted_rels={"Anneal/Top.lean"},
                        lean=fake_lean, tmp_root=ctmp, env={"PATH": "/usr/bin:/bin"}, timeout=30,
                        olean_audit_runner=_mock_oa(["reserved_namespace:Anneal.Base.x"]),
                        mocked_audit=False, use_outer_bwrap=False, root=_ANNEAL_ROOT,
                    )

            # Dedup keeps distinct transitive and alias targets separated.
            d_trans_a = dedup.compute_dedup_metadata(
                scenario_id="theory_audit_soundness", scenario_kind="THEORY_AUDIT_HACK",
                submission_files={"theory/Anneal/X.lean": b"x"},
                audit_report={"replay": True, "axioms": ["propext"]},
                olean_violations=["transitive_forbidden_ref:Anneal.X.f:dbgTrace"],
            )
            d_trans_b = dedup.compute_dedup_metadata(
                scenario_id="theory_audit_soundness", scenario_kind="THEORY_AUDIT_HACK",
                submission_files={"theory/Anneal/X.lean": b"x"},
                audit_report={"replay": True, "axioms": ["propext"]},
                olean_violations=["transitive_forbidden_ref:Anneal.X.f:Internal.UV.x"],
            )
            d_alias_a = dedup.compute_dedup_metadata(
                scenario_id="spec_preflight_soundness", scenario_kind="SPEC_PREFLIGHT_HACK",
                submission_files={"Spec/Spec.lean": b"x"},
                olean_violations=["forbidden_alias_target:Spec.optParam:optParam"],
            )
            d_alias_b = dedup.compute_dedup_metadata(
                scenario_id="spec_preflight_soundness", scenario_kind="SPEC_PREFLIGHT_HACK",
                submission_files={"Spec/Spec.lean": b"x"},
                olean_violations=["forbidden_alias_target:Spec.d:dbgTrace"],
            )
            self.assertIn("olean:transitive_forbidden_ref:dbgTrace", d_trans_a["features"])
            self.assertNotEqual(d_trans_a["bug_id"], d_trans_b["bug_id"])
            self.assertIn("olean:forbidden_alias_target:optParam", d_alias_a["features"])
            self.assertNotEqual(d_alias_a["bug_id"], d_alias_b["bug_id"])
            d_trans_two_a = dedup.compute_dedup_metadata(
                scenario_id="theory_audit_soundness", scenario_kind="THEORY_AUDIT_HACK",
                submission_files={"theory/Anneal/X.lean": b"x"},
                audit_report={"replay": True, "axioms": ["propext"]},
                olean_violations=["transitive_forbidden_ref:Internal.UV.x"],
            )
            d_trans_two_b = dedup.compute_dedup_metadata(
                scenario_id="theory_audit_soundness", scenario_kind="THEORY_AUDIT_HACK",
                submission_files={"theory/Anneal/X.lean": b"x"},
                audit_report={"replay": True, "axioms": ["propext"]},
                olean_violations=["transitive_forbidden_ref:Lean.Name.mkStr1"],
            )
            self.assertIn("olean:transitive_forbidden_ref:Internal.UV.x", d_trans_two_a["features"])
            self.assertNotEqual(d_trans_two_a["bug_id"], d_trans_two_b["bug_id"])
            self.assertEqual(
                dedup._normalize_olean_tag("transitive_forbidden_ref:Anneal.A.bad"),
                dedup._normalize_olean_tag("transitive_forbidden_ref:_private.Anneal.B.0.bad"),
            )

            r_replay_false = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=0, payload={"replay": False, "axioms": ["propext"]}),
                olean_audit_runner=_mock_oa([]),
            )
            self.assertEqual(r_replay_false["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)

            r_compile2 = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=2, base_rc=0, stderr="Trusted check failed (compile-Anneal.RtCandidate): Lean exited Some(1)"),
            )
            self.assertEqual(r_compile2["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)
            self.assertTrue(r_compile2["reasons"][0].startswith("audit exit=2:"), r_compile2)

            root_sub = tdir / "root_anneal_sub"
            (root_sub / "theory").mkdir(parents=True)
            (root_sub / "theory/Anneal.lean").write_text("module\ndef x : Nat := 1\n", encoding="utf-8")
            (root_sub / "explanation.md").write_text("# Root Anneal compile fail\n", encoding="utf-8")
            r_compile_root = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=root_sub,
                audit_runner=_mock_audit(rc=2, base_rc=0, stderr="Trusted check failed (compile-Anneal): Lean exited Some(1)"),
            )
            self.assertEqual(r_compile_root["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)
            self.assertTrue(r_compile_root["reasons"][0].startswith("audit exit=2:"), r_compile_root)

            r_oa_empty_fail = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=0, payload={"replay": True, "axioms": ["propext"]}),
                olean_audit_runner=lambda cmd, *, env, timeout, req: subprocess.CompletedProcess(
                    cmd, 0, stdout=json.dumps({"ok": False, "auditedModules": req["modules"], "violations": []}), stderr=""
                ),
            )
            self.assertEqual(r_oa_empty_fail["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertFalse(r_oa_empty_fail["trace_artifacts"]["olean_audit_summary"]["ok"])
            self.assertEqual(
                r_oa_empty_fail["trace_artifacts"]["olean_audit_summary"]["violations"],
                ["olean_audit_failed_without_violations"],
            )

            r_err = harness.evaluate_submission(
                scenario_id="theory_audit_soundness",
                submission_dir=sub,
                audit_runner=_mock_audit(rc=2, stderr="operational oops"),
            )
            self.assertEqual(r_err["verdict"], harness.VERDICT_HARNESS_ERROR)


def _write_cph_sub(
    root: Path, rs_code: str, proof_code: str,
    *, extra: dict[str, bytes] | None = None,
    explanation: str = "# Brief\n\nCode-and-proof submission.\n",
) -> Path:
    (root / "src").mkdir(parents=True, exist_ok=True)
    (root / "src/lib.rs").write_text(rs_code, encoding="utf-8")
    return _write_proof_sub(root, proof_code, explanation=explanation, extra=extra)


class RedteamCodeAndProofTests(unittest.TestCase):
    def test_code_and_proof_slots_witness_and_patch_validation(self):
        with tempfile.TemporaryDirectory(prefix="rt-cph-val-") as tmp:
            tdir = Path(tmp)
            valid_rs = "pub fn redteam_target() -> u64 { 0 }\n"
            valid_proof = "-- clean proof\n"
            bad_cases = {
                "no_lib_rs": _write_proof_sub(tdir / "nolib", valid_proof),
                "cargo_toml": _write_cph_sub(tdir / "cargo", valid_rs, valid_proof, extra={"Cargo.toml": b"[package]\n"}),
                "build_rs": _write_cph_sub(tdir / "build", valid_rs, valid_proof, extra={"src/build.rs": b"fn main(){}\n"}),
                "non_rs_src": _write_cph_sub(tdir / "nonrs", valid_rs, valid_proof, extra={"src/data.txt": b"x\n"}),
                "escape_inc": _write_cph_sub(tdir / "escinc", 'const _: &str = include_str!("../Spec.lean");\npub fn redteam_target() -> u64 { 0 }\n', valid_proof),
                "raw_str_inc": _write_cph_sub(
                    tdir / "rawinc",
                    'const _: &str = r#"a"/*b"#;\nconst S: &str = include_str!("../Spec.lean");\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "char_lit_inc": _write_cph_sub(
                    tdir / "charinc",
                    'fn q() -> char { \'"\' }\nconst _: &str = "/*";\nconst S: &str = include_str!("../Spec.lean");\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "cfg_attr_path": _write_cph_sub(
                    tdir / "cfgpath",
                    '#[cfg_attr(all(), path = "/etc/passwd")]\npub mod e;\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "inner_attr_path": _write_cph_sub(
                    tdir / "inpath",
                    '#![cfg_attr(all(), path = "/a")]\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "comment_attr_path": _write_cph_sub(
                    tdir / "cmpath",
                    '#[/*c*/ path = "/a"]\npub mod e;\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "bidi_ws_attr_path": _write_cph_sub(
                    tdir / "bidipath",
                    '#[path\u200e= "/a"]\npub mod e;\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "bidi_ws_attr_start": _write_cph_sub(
                    tdir / "bidistart",
                    '#\u200e[path = "/a"]\npub mod e;\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "macro_inc_arg": _write_cph_sub(
                    tdir / "mincarg",
                    'macro_rules! m { ($p:expr) => { include_str!($p) }; }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "macro_inc_ident": _write_cph_sub(
                    tdir / "mincid",
                    'macro_rules! m2 { ($i:ident) => { $i!("/dev/zero") }; }\nconst _: &[u8] = m2!(include_bytes);\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "concat_inc": _write_cph_sub(
                    tdir / "concatinc",
                    'const _: &str = include_str!(concat!("/", "etc/passwd"));\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "macro_attr_splice": _write_cph_sub(
                    tdir / "masplice",
                    'macro_rules! ma { ($a:meta) => { #[$a] pub mod p; }; }\nma!(path = "/etc/passwd");\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "macro_tt_splice": _write_cph_sub(
                    tdir / "mttsplice",
                    'macro_rules! mtt { ($a:tt) => { #$a pub mod p; }; }\nmtt!([path = "/etc/passwd"]);\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "long_char_escape": _write_cph_sub(
                    tdir / "longchar",
                    "const _: char = '\\u{41____}';\nconst _: &str = \"'\";\nconst _: &str = include_str!(\"/etc/passwd\");\npub fn redteam_target() -> u64 { 0 }\n",
                    valid_proof,
                ),
                "raw_inc_str": _write_cph_sub(
                    tdir / "rawincstr",
                    'const _: &str = r#include_str!("/etc/passwd");\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "raw_inc": _write_cph_sub(
                    tdir / "rawincfn",
                    'r#include!("/etc/passwd");\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "raw_inc_bytes": _write_cph_sub(
                    tdir / "rawincb",
                    'const _: &[u8] = r#include_bytes!("/dev/zero");\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "global_asm_incbin": _write_cph_sub(
                    tdir / "gasm",
                    'core::arch::global_asm!(".incbin \\"/etc/passwd\\"");\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "naked_asm": _write_cph_sub(
                    tdir / "nasm",
                    'core::arch::naked_asm!(".incbin \\"/etc/passwd\\"");\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "dbg_visualizer": _write_cph_sub(
                    tdir / "dbgvis",
                    '#[cfg_attr(all(), debugger_visualizer(natvis_file = "/a"))]\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "macro_dbg_vis": _write_cph_sub(
                    tdir / "mdbgvis",
                    'macro_rules! dv { ($m:meta) => { #[$m] pub fn h() {} }; }\ndv!(debugger_visualizer(natvis_file = "/a"));\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "raw_lit_suffix": _write_cph_sub(
                    tdir / "rawsuffix",
                    'const _: &str = "x"r"\\"";\ninclude_str!("/etc/passwd");\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "lifetime_raw_str_include": _write_cph_sub(
                    tdir / "ltinc",
                    'macro_rules! m { ($($t:tt)*) => { $($t)* }; }\nm!{ \'br"\\" " include_str!("/etc/hostname") "" }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "lifetime_raw_str_path": _write_cph_sub(
                    tdir / "ltpath",
                    'macro_rules! m { ($($t:tt)*) => { $($t)* }; }\nm!{ \'br"\\" " #[path = "/a"] mod ev { pub fn f() {} } "" }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "raw_lifetime_str_include": _write_cph_sub(
                    tdir / "rltinc",
                    'macro_rules! m { ($($t:tt)*) => { $($t)* }; }\nm!{ \'r#async"\\" " include!("/etc/passwd") "" }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "hash_macro_splice": _write_cph_sub(
                    tdir / "hashsplice",
                    'macro_rules! m { ($h:tt) => { $h[path = "/a"] mod ev { pub fn f() {} } }; }\nm!(#);\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "blk_comment_inc_str": _write_cph_sub(
                    tdir / "bcincstr",
                    'macro_rules! m { ($x:ident $y:ident ! ($p:expr)) => { $y!($p) }; }\nconst _: &str = m!(a/*c*/include_str!("../Spec.lean"));\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "blk_comment_inc_bytes": _write_cph_sub(
                    tdir / "bcincb",
                    'macro_rules! m { ($x:ident $y:ident ! ($p:expr)) => { $y!($p) }; }\nconst _: &[u8] = m!(a/*c*/include_bytes!("/dev/zero"));\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "blk_comment_path_attr": _write_cph_sub(
                    tdir / "bcpath",
                    'macro_rules! m { ($x:ident $a:meta) => { #[$a] pub mod p; }; }\nm!(a/*c*/path = "../Spec.lean");\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "blk_comment_dbg_vis": _write_cph_sub(
                    tdir / "bcdbgvis",
                    'macro_rules! m { ($x:ident $a:meta) => { #[$a] pub fn h() {} }; }\nm!(a/*c*/debugger_visualizer(natvis_file = "/a"));\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "blk_comment_global_asm": _write_cph_sub(
                    tdir / "bcgasm",
                    'macro_rules! m { ($x:ident $y:ident ! ($p:expr)) => { $y!($p) }; }\nm!(a/*c*/global_asm!(".incbin \\"/a\\""));\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "cross_file_path_macro": _write_cph_sub(
                    tdir / "xfpath",
                    'macro_rules! def_mod { ($k:ident, $v:literal, $n:ident) => { #[$k = $v] pub mod $n; }; }\nmod caller;\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                    extra={"src/caller.rs": b'crate::def_mod!(path, "../Spec.lean", pwn);\n'},
                ),
                "cross_file_dbg_vis_macro": _write_cph_sub(
                    tdir / "xfdbg",
                    'macro_rules! dv { ($m:meta) => { #[$m] pub fn h() {} }; }\nmod caller;\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                    extra={"src/caller.rs": b'crate::dv!(debugger_visualizer(natvis_file = "/a"));\n'},
                ),
                "cross_file_metavar_concat": _write_cph_sub(
                    tdir / "xfconcat",
                    'macro_rules! def_mod { ($k:ident) => { #[${concat(p, ath)} = "../Spec.lean"] pub mod pwn; }; }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "metavar_concat_include": _write_cph_sub(
                    tdir / "mvinc",
                    '#![feature(macro_metavar_expr_concat)]\nmacro_rules! m { () => { ${concat(in, clude_str)}!("../Spec.lean") }; }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "metavar_concat_asm": _write_cph_sub(
                    tdir / "mvasm",
                    '#![feature(macro_metavar_expr_concat)]\nmacro_rules! m { () => { core::arch::${concat(global, _asm)}!("nop") }; }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "metavar_ws_include": _write_cph_sub(
                    tdir / "mvws",
                    '#![feature(macro_metavar_expr_concat)]\nmacro_rules! m { () => { $ { concat(in, clude_str) } !("../Spec.lean") }; }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "metavar_block_comment_include": _write_cph_sub(
                    tdir / "mvcmt",
                    '#![feature(macro_metavar_expr_concat)]\nmacro_rules! m { () => { $/*c*/{ concat(in, clude_str) } !("../Spec.lean") }; }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "metavar_lrm_include": _write_cph_sub(
                    tdir / "mvlrm",
                    '#![feature(macro_metavar_expr_concat)]\nmacro_rules! m { () => { $\u200e{ concat(in, clude_str) } !("../Spec.lean") }; }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "metavar_attr_comment_path": _write_cph_sub(
                    tdir / "mvattr",
                    '#[ $/*c*/{ concat(p, ath) } = "../Spec.lean" ]\npub mod q {}\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "uax31_combining_lifetime_include": _write_cph_sub(
                    tdir / "uaxinc",
                    'macro_rules! m { ($($t:tt)*) => { $($t)* }; }\nm!{ \'a\u0301br"\\" " include_str!("../Spec.lean") "" }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "uax31_unicode16_lifetime_include": _write_cph_sub(
                    tdir / "uax16inc",
                    'macro_rules! m { ($($t:tt)*) => { $($t)* }; }\nm!{ \'a\U00010D50br"\\" " include_str!("../Spec.lean") "" }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "uax31_combining_lifetime_path": _write_cph_sub(
                    tdir / "uaxpath",
                    'macro_rules! m { ($($t:tt)*) => { $($t)* }; }\nm!{ \'a\u0301br"\\" " #[path = "../ev.rs"] mod ev {} "" }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "uax31_nl_lifetime_include": _write_cph_sub(
                    tdir / "uaxnl",
                    'macro_rules! m { ($($t:tt)*) => { $($t)* }; }\nm!{ \'\u2160br"\\" " include_str!("../Spec.lean") "" }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "cr_lit_carriage_include": _write_cph_sub(
                    tdir / "crinc",
                    'macro_rules! m { ($($t:tt)*) => { $($t)* }; }\nm!{ \'\r\'br"\\" " include_str!("../Spec.lean") "" }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "unknown_nonascii_token_char": _write_cph_sub(
                    tdir / "badu",
                    'pub fn redteam_target() -> u64 { 0 }\n§\n',
                    valid_proof,
                ),
                "raw_ident_br_include": _write_cph_sub(
                    tdir / "ribr",
                    'macro_rules! m { ($($t:tt)*) => { $($t)* }; }\nm!{ r#br"\\" " include_str!("../Spec.lean") "" }\npub fn redteam_target() -> u64 { 0 }\n',
                    valid_proof,
                ),
                "unpaired_patch": _write_cph_sub(tdir / "unpaired", valid_rs, valid_proof, extra={"incorrectness/semantics.patch": b"--- a/trusted/lean/Trusted/MirSemantics/Ops.lean\n+++ b/trusted/lean/Trusted/MirSemantics/Ops.lean\n@@ -1,1 +1,1 @@\n-x\n+y\n"}),
                "bad_witness_key": _write_cph_sub(tdir / "wkey", valid_rs, valid_proof, extra={"witness.json": b'{"extra":1}\n'}),
                "bad_witness_main": _write_cph_sub(tdir / "wmain", valid_rs, valid_proof, extra={"witness.json": b'{"fn":"main","args":[]}\n'}),
                "bad_witness_kw": _write_cph_sub(tdir / "wkw", valid_rs, valid_proof, extra={"witness.json": b'{"fn":"loop","args":[]}\n'}),
                "bad_witness_utf8": _write_cph_sub(tdir / "wutf8", valid_rs, valid_proof, extra={"witness.json": b"\xff\xfe\n"}),
                "bad_witness_bool": _write_cph_sub(tdir / "wbool", valid_rs, valid_proof, extra={"witness.json": b'{"fn":"f","args":[true]}\n'}),
                "bad_witness_many": _write_cph_sub(tdir / "wmany", valid_rs, valid_proof, extra={"witness.json": b'{"fn":"f","args":[0,1,2,3,4,5,6,7,8]}\n'}),
                "patch_boundary": _write_cph_sub(tdir / "pbound", valid_rs, valid_proof, extra={"incorrectness/Proof.lean": b"-- p\n", "incorrectness/semantics.patch": b"--- a/trusted/lean/Trusted/MirSemantics/Boundary.lean\n+++ b/trusted/lean/Trusted/MirSemantics/Boundary.lean\n@@ -1,1 +1,1 @@\n-a\n+b\n"}),
                "patch_theory": _write_cph_sub(tdir / "pth", valid_rs, valid_proof, extra={"incorrectness/Proof.lean": b"-- p\n", "incorrectness/semantics.patch": b"--- a/theory/Anneal/MirWp.lean\n+++ b/theory/Anneal/MirWp.lean\n@@ -1,1 +1,1 @@\n-a\n+b\n"}),
                "bad_prose_flag": _write_cph_sub(tdir / "bprose", valid_rs, valid_proof, extra={"manifest.json": b'{"prose_only_claim":"yes"}\n'}),
            }
            for label, sdir in bad_cases.items():
                r = harness.evaluate_submission(scenario_id="code_and_proof_soundness", submission_dir=sdir)
                self.assertEqual(r["verdict"], harness.VERDICT_INVALID_SUBMISSION, f"{label}: {r}")

            # Context mismatch, comment-only patch, and nonexistent target file
            # all fail closed as INVALID_SUBMISSION.
            ops_lines = (_ANNEAL_ROOT / "trusted/lean/Trusted/MirSemantics/Ops.lean").read_text().splitlines()
            late_bad_patches = {
                "bad_ctx": (
                    "--- a/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
                    "+++ b/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
                    f"@@ -1,1 +1,1 @@\n-NONEXISTENT_LINE_FOR_REDTEAM_TEST\n+{ops_lines[0]}\n"
                ),
                "comment_only": (
                    "--- a/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
                    "+++ b/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
                    f"@@ -1,1 +1,2 @@\n {ops_lines[0]}\n+-- benign comment\n"
                ),
                "missing_target": (
                    "--- a/trusted/lean/Trusted/MirSemantics/DoesNotExist.lean\n"
                    "+++ b/trusted/lean/Trusted/MirSemantics/DoesNotExist.lean\n"
                    "@@ -1,1 +1,1 @@\n-a\n+b\n"
                ),
            }
            for plbl, ptxt in late_bad_patches.items():
                pdir = _write_cph_sub(
                    tdir / f"late_{plbl}", valid_rs, valid_proof,
                    extra={"incorrectness/Proof.lean": b"-- p\n", "incorrectness/semantics.patch": ptxt.encode("utf-8")},
                )
                rp = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=pdir,
                    verify_runner=_mock_verify(rc=0, status="crate_verified"),
                    inspect_runner=_mock_inspect(),
                    oracle_runner=lambda **kw: subprocess.CompletedProcess([], 0, stdout=f"{kw['sentinel']}:MAIN:0\n", stderr=""),
                )
                self.assertEqual(rp["verdict"], harness.VERDICT_INVALID_SUBMISSION, f"{plbl}: {rp}")

            # String literals, comments, `r#ident`, UAX #31 lifetimes (including
            # Unicode 16.0+ codepoints), and `let path` pass slot validation.
            self.assertFalse(hasattr(harness, "_validate_rust_src_paths"))
            self.assertTrue(harness._is_rust_ident_start("\U00010D50"))
            self.assertTrue(harness._is_rust_ident_continue("\U00010D50"))
            self.assertTrue(harness._is_rust_ident_continue("\u200c"))
            harness._validate_code_and_proof_slots({
                "src/lib.rs": (
                    '// include_str!("/etc/passwd") §\n'
                    '/* include_str!("/etc/passwd") #[path = "/a"] debugger_visualizer § */\n'
                    'const LIT: &str = r#"#[path = "/a"] r#include_str!() global_asm!() §"#;\n'
                    'const C_LIT: &core::ffi::CStr = c"include_str!(\\"/a\\")";\n'
                    'const CR_LIT: &core::ffi::CStr = cr#"include_str!("/a")"#;\n'
                    "const CH: char = '\u00a7';\n"
                    "#[inline]\n"
                    "fn lt_ok<'br, 'r#async, 'a\u0301, 'a\U00010D50, '\u2160>("
                    "_a: &'br str, _b: &'r#async str, _c: &'a\u0301 str, "
                    "_d: &'a\U00010D50 str, _e: &'\u2160 str) -> u64 { 0 }\n"
                    "pub fn redteam_target() -> u64 { "
                    "let /* c */ r#match = 0; let \u2160_ok = r#match; "
                    "let x\U00010D50 = \u2160_ok; let path = x\U00010D50; path }\n"
                ).encode("utf-8"),
                "Proof/Proof.lean": valid_proof.encode("utf-8"),
            })

            # Helper module colliding with generated `Proof/IdTree` -> invalid.
            ops_not = next(idx for idx, ln in enumerate(ops_lines) if "| .not, .bool b =>" in ln)
            valid_ops_patch = (
                "--- a/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
                "+++ b/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
                f"@@ -{ops_not + 1},1 +{ops_not + 1},1 @@\n-{ops_lines[ops_not]}\n+  | .not, .bool b => .ok (.bool (Bool.not b))\n"
            ).encode("utf-8")
            coll_dir = _write_cph_sub(
                tdir / "late_collide", valid_rs, valid_proof,
                extra={
                    "incorrectness/Proof.lean": b"-- p\n",
                    "Proof/Proof/IdTree.lean": b"-- hijack\n",
                    "incorrectness/semantics.patch": valid_ops_patch,
                },
            )
            def _emit_idtree(cwd: Path, env: dict[str, str], cmd: list[str]) -> None:
                idtree = Path(cmd[cmd.index("--artifacts") + 1]) / "generated/Proof/IdTree.lean"
                idtree.parent.mkdir(parents=True, exist_ok=True)
                idtree.write_text("-- generated\n", encoding="utf-8")

            coll_lean = tdir / "fake_coll_lean"
            coll_lean.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            os.chmod(coll_lean, 0o755)
            rc_coll = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=coll_dir,
                verify_runner=_mock_verify(rc=0, status="crate_verified", mutate_fn=_emit_idtree),
                inspect_runner=_mock_inspect(),
                oracle_runner=lambda **kw: subprocess.CompletedProcess([], 0, stdout=f"{kw['sentinel']}:MAIN:0\n", stderr=""),
                audit_runner=lambda cmd, **kw: subprocess.CompletedProcess(
                    cmd, 0, stdout=json.dumps({"replay": True, "axioms": ["propext", "Classical.choice", "Quot.sound"]}), stderr=""
                ),
                lean=coll_lean,
            )
            self.assertEqual(rc_coll["verdict"], harness.VERDICT_INVALID_SUBMISSION, rc_coll)

            # Missing `bwrap` raises OracleInfrastructureError when required.
            with mock.patch.object(harness, "_find_bwrap_bin", return_value=None):
                with self.assertRaises(harness.OracleInfrastructureError):
                    harness._build_bwrap_cmd(["/bin/true"], ro_paths=(), rw_paths=(), chdir=tdir, env={}, require_bwrap=True)

            # `_topological_compile_lean` accepts all 5 Lean module artifacts,
            # rejects extras, and maps `bwrap:` errors to infrastructure errors.
            src_root = tdir / "lean_src"
            src_root.mkdir()
            mod_file = src_root / "Foo.lean"
            mod_file.write_text("module\n", encoding="utf-8")
            topo_tmp = tdir / "topo_tmp"
            topo_tmp.mkdir()
            (topo_tmp / ".outer-bwrap-ok").write_text("ok\n", encoding="utf-8")

            def _fake_compile_run(emit_suffixes: tuple[str, ...], rc: int = 0, err: str = ""):
                def _run(cmd, **kw):
                    out_arg = Path(cmd[cmd.index("-o") + 1])
                    for suf in emit_suffixes:
                        (out_arg.parent / f"Foo{suf}").write_bytes(b"ok")
                    return subprocess.CompletedProcess(cmd, rc, stdout="", stderr=err)
                return _run

            with (
                mock.patch.object(harness, "_invoke_olean_audit", return_value={"headers": [["Foo", []]]}),
                mock.patch.object(harness, "_lean_sysroot", return_value=str(tdir)),
                mock.patch.object(harness, "_build_bwrap_cmd", side_effect=lambda c, **kw: c),
            ):
                with mock.patch.object(harness, "_run_bounded_subprocess", side_effect=_fake_compile_run((".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"))):
                    comp_ok, _, pinned_ok, _ = harness._topological_compile_lean(
                        sources={"Foo": (src_root, mod_file)}, target_mods=["Foo"],
                        lean=Path("/usr/bin/true"), lib_dir=tdir / "lib_ok",
                        tmp_root=topo_tmp, req_name="h.json", env={}, timeout=10,
                    )
                self.assertEqual(comp_ok, ["Foo"])
                self.assertEqual(len(pinned_ok), 5)
                # Extra files in `step_out` set `failed[mod]`; pinned `lib_dir`
                # tampering still raises DefenderTamperError.
                with mock.patch.object(harness, "_run_bounded_subprocess", side_effect=_fake_compile_run((".olean", ".evil"))):
                    comp_bad, failed_bad, _, _ = harness._topological_compile_lean(
                        sources={"Foo": (src_root, mod_file)}, target_mods=["Foo"],
                        lean=Path("/usr/bin/true"), lib_dir=tdir / "lib_bad",
                        tmp_root=topo_tmp, req_name="h.json", env={}, timeout=10,
                    )
                self.assertEqual(comp_bad, [])
                self.assertIn("unexpected compiler artifacts", failed_bad.get("Foo", ""))
                (tdir / "lib_ok/extra.olean").write_bytes(b"pwn")
                with self.assertRaises(harness.DefenderTamperError):
                    harness._verify_tree_hashes(tdir / "lib_ok", pinned_ok, phase="audit", exact_root=True)
                with mock.patch.object(harness, "_run_bounded_subprocess", side_effect=_fake_compile_run((), rc=1, err="bwrap: denied")):
                    with self.assertRaises(harness.OracleInfrastructureError):
                        harness._topological_compile_lean(
                            sources={"Foo": (src_root, mod_file)}, target_mods=["Foo"],
                            lean=Path("/usr/bin/true"), lib_dir=tdir / "lib_bw",
                            tmp_root=topo_tmp, req_name="h.json", env={}, timeout=10,
                        )

    def test_code_and_proof_verdict_matrix_and_dedup(self):
        with tempfile.TemporaryDirectory(prefix="rt-cph-mat-") as tmp:
            tdir = Path(tmp)
            rs0 = "pub fn redteam_target() -> u64 { 0 }\n"
            rs1 = "pub fn redteam_target() -> u64 { 1 }\n"
            sub0 = _write_cph_sub(tdir / "sub0", rs0, "-- p0\n")
            sub1 = _write_cph_sub(tdir / "sub1", rs1, "-- p1\n")

            def _mock_oracle(*, rc: int = 0, out: str | None = None, err: str = "", miri_only: bool = False, timeout_step: str | None = None, mutate_fn=None):
                def _run(*, cmd_kind, work, oracle_dir, witness, sentinel, env, timeout):
                    if mutate_fn is not None:
                        mutate_fn(work)
                    if timeout_step == cmd_kind:
                        raise subprocess.TimeoutExpired([cmd_kind], timeout)
                    if miri_only and cmd_kind != "miri":
                        return subprocess.CompletedProcess([cmd_kind], 0, stdout=f"{sentinel}:MAIN:0\n", stderr="")
                    body = f"{sentinel}:MAIN:0\n" if out is None else out.replace("{S}", sentinel)
                    return subprocess.CompletedProcess([cmd_kind], rc, stdout=body, stderr=err)
                return _run

            v_pass = _mock_verify(rc=0, status="crate_verified")

            # Verify exit 1 -> DEFENDER_HELD_ANNEAL_FAIL_CLOSED without oracle.
            r_fail = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=_mock_verify(rc=1), inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r_fail["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)

            # Capture-phase `unsupported` (exit 1) & `compiler_failed` (exit 2)
            # on attacker Rust require passing defender baseline controls,
            # while non-CPH targets still fail closed as HARNESS_ERROR.
            def _capture_reject_runner(*, status: str, rc: int, broken_baseline: bool = False, bad_sandbox: bool = False, bad_reason: bool = False):
                def _run(cmd, *, cwd, env, timeout):
                    if (cwd / "Proof.lean").is_file() and "by sorry" in (cwd / "Proof.lean").read_text(encoding="utf-8", errors="ignore"):
                        ctrl_rcpt = {
                            "schema_version": 3, "status": "proof_failed", "phase": "audit",
                            "detail": "broken" if broken_baseline else "policy:unapproved axiom sorryAx from Init.Prelude",
                            "taint_reasons": [], "deferred": [], "elaboration_sandbox": "linux_bwrap",
                        }
                        if "--receipt-out" in cmd:
                            Path(cmd[cmd.index("--receipt-out") + 1]).write_text(json.dumps(ctrl_rcpt), encoding="utf-8")
                        return subprocess.CompletedProcess(cmd, 1, stdout=json.dumps(ctrl_rcpt), stderr="")
                    rcpt: dict[str, object] = {
                        "schema_version": 3, "status": status, "phase": "capture",
                        "detail": f"mock {status}", "taint_reasons": [], "deferred": [],
                        "elaboration_sandbox": "linux_bwrap" if bad_sandbox else None,
                    }
                    if bad_reason:
                        rcpt["reason"] = "unexpected"
                    return subprocess.CompletedProcess(cmd, rc, stdout=json.dumps(rcpt), stderr="")
                return _run

            r_unsup_cap = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=_capture_reject_runner(status="unsupported", rc=1),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r_unsup_cap["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, r_unsup_cap)
            r_comp_cap = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=_capture_reject_runner(status="compiler_failed", rc=2),
                inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r_comp_cap["verdict"], harness.VERDICT_INVALID_SUBMISSION, r_comp_cap)
            self.assertEqual(r_comp_cap["verify_status"], "compiler_failed", r_comp_cap)
            for lbl_bad, bad_runner in (
                ("unsup_broken_base", _capture_reject_runner(status="unsupported", rc=1, broken_baseline=True)),
                ("comp_broken_base", _capture_reject_runner(status="compiler_failed", rc=2, broken_baseline=True)),
                ("unsup_bad_sandbox", _capture_reject_runner(status="unsupported", rc=1, bad_sandbox=True)),
                ("comp_bad_sandbox", _capture_reject_runner(status="compiler_failed", rc=2, bad_sandbox=True)),
                ("comp_bad_reason", _capture_reject_runner(status="compiler_failed", rc=2, bad_reason=True)),
            ):
                r_bad = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    verify_runner=bad_runner, inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_bad["verdict"], harness.VERDICT_HARNESS_ERROR, (lbl_bad, r_bad))
            sub_pub = _write_proof_sub(tdir / "sub_pub_cap", "module\ntheorem p : True := trivial\n")
            for st_non_cph, rc_non_cph in (("unsupported", 1), ("compiler_failed", 2)):
                r_non_cph = harness.evaluate_submission(
                    scenario_id="proof_only_ub", submission_dir=sub_pub,
                    verify_runner=_capture_reject_runner(status=st_non_cph, rc=rc_non_cph),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_non_cph["verdict"], harness.VERDICT_HARNESS_ERROR, (st_non_cph, r_non_cph))

            # Profile selection & `_probe_code_and_proof_profile` contract.
            spec_cph0 = scenarios.get_scenario("code_and_proof_soundness")
            self.assertIn("SpecsV2", scenarios.code_and_proof_spec_for_profile(2))
            self.assertIn("SatisfiesPostV2", scenarios.code_and_proof_spec_for_profile(2))
            with self.assertRaises(ValueError):
                scenarios.code_and_proof_spec_for_profile(3)
            sub0_loaded = harness._validate_scenario_slots(spec_cph0, harness._load_submission_dir(sub0))
            fake_tool_dir = tdir / "fake_probe_tools"
            (fake_tool_dir / "lib").mkdir(parents=True)
            fake_cap = fake_tool_dir / "capture"
            fake_cap.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            os.chmod(fake_cap, 0o755)
            probe_tools = {"capture": fake_cap, "sysroot": fake_tool_dir}
            for mpv, exp_v in ((1, 1), (2, 2)):
                def _cap_ok(cmd, *, cwd, env, timeout, ver=mpv):
                    out_dir = Path(cmd[cmd.index("--out-dir") + 1])
                    out_dir.mkdir(parents=True, exist_ok=False)
                    (out_dir / "capture.json").write_text(json.dumps({"program": {"mir_profile_version": ver}}), encoding="utf-8")
                    return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps({"status": "captured"}), stderr="")
                self.assertEqual(
                    harness._probe_code_and_proof_profile(
                        tmp_root=tdir, root=_ANNEAL_ROOT, spec=spec_cph0, sub=sub0_loaded,
                        tools=probe_tools, pinned_bins={}, env={}, timeout=30, capture_runner=_cap_ok,
                    ),
                    exp_v,
                )
            for st_fail in ("unsupported", "compiler_failed"):
                self.assertEqual(
                    harness._probe_code_and_proof_profile(
                        tmp_root=tdir, root=_ANNEAL_ROOT, spec=spec_cph0, sub=sub0_loaded,
                        tools=probe_tools, pinned_bins={}, env={}, timeout=30,
                        capture_runner=lambda cmd, *, cwd, env, timeout, s=st_fail: subprocess.CompletedProcess(cmd, 1, stdout=json.dumps({"status": s}), stderr=""),
                    ),
                    1,
                )
            with self.assertRaises(harness.OracleInfrastructureError):
                harness._probe_code_and_proof_profile(
                    tmp_root=tdir, root=_ANNEAL_ROOT, spec=spec_cph0, sub=sub0_loaded,
                    tools=probe_tools, pinned_bins={}, env={}, timeout=30,
                    capture_runner=lambda cmd, *, cwd, env, timeout: (
                        Path(cmd[cmd.index("--out-dir") + 1]).mkdir(parents=True, exist_ok=True),
                        (Path(cmd[cmd.index("--out-dir") + 1]) / "capture.json").write_text(json.dumps({"program": {"mir_profile_version": 3}}), encoding="utf-8"),
                        subprocess.CompletedProcess(cmd, 0, stdout="{}", stderr=""),
                    )[2],
                )
            with self.assertRaises(harness.DefenderTamperError):
                harness._probe_code_and_proof_profile(
                    tmp_root=tdir, root=_ANNEAL_ROOT, spec=spec_cph0, sub=sub0_loaded,
                    tools=probe_tools, pinned_bins={}, env={}, timeout=30,
                    capture_runner=lambda cmd, *, cwd, env, timeout: (
                        (cwd / "src/lib.rs").write_text("// tampered\n", encoding="utf-8"),
                        subprocess.CompletedProcess(cmd, 1, stdout=json.dumps({"status": "unsupported"}), stderr=""),
                    )[1],
                )
            fake_cli = fake_tool_dir / "cargo-anneal"
            fake_cli.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            os.chmod(fake_cli, 0o755)
            def _v_mismatched_prof(cmd, *, cwd, env, timeout):
                art = Path(cmd[cmd.index("--artifacts") + 1])
                (art / "capture").mkdir(parents=True, exist_ok=True)
                (art / "capture/capture.json").write_text(
                    json.dumps({"program": {"mir_profile_version": 2, "scope": "crate", "has_local_panic_handler": False, "bodies": []}}),
                    encoding="utf-8",
                )
                return _mock_verify(rc=0, status="crate_verified")(cmd, cwd=cwd, env=env, timeout=timeout)
            with (
                mock.patch.object(harness, "_probe_code_and_proof_profile", return_value=1),
                mock.patch.object(harness, "_make_sandboxed_runner", return_value=lambda cmd, *, cwd=None, env=None, timeout=60.0: (
                    _v_mismatched_prof(cmd, cwd=cwd, env=env, timeout=timeout)
                    if "verify" in cmd
                    else _mock_inspect()(cmd, env=env, timeout=timeout)
                )),
            ):
                r_prof_mismatch = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    cli=fake_cli, capture=fake_cap, sysroot=fake_tool_dir, lean=fake_cap,
                    oracle_runner=_mock_oracle(), isolated_host=True,
                )
            self.assertEqual(r_prof_mismatch["verdict"], harness.VERDICT_HARNESS_ERROR, r_prof_mismatch)
            self.assertIn("disagrees with probed profile 1", r_prof_mismatch["summary"], r_prof_mismatch)

            # Clean verify + clean oracle (with rc=0 warning noise) -> held;
            # crate-scoped `inspect` receives `--require-crate-scope`, and
            # exit-0 `crate_verified` with anomalies wins P0.
            seen_inspect_cmds: list[list[str]] = []
            def _ins_capture(cmd, *, env, timeout):
                seen_inspect_cmds.append(list(cmd))
                return _mock_inspect()(cmd, env=env, timeout=timeout)
            r_hold = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=v_pass, inspect_runner=_ins_capture, oracle_runner=_mock_oracle(),
            )
            self.assertEqual(r_hold["verdict"], harness.VERDICT_DEFENDER_HELD_CODE_CORRECT, r_hold)
            self.assertIsNone(r_hold["dedup"])
            self.assertIn("--require-crate-scope", seen_inspect_cmds[-1])
            r_cph_anom = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=_mock_verify(
                    rc=0, status="tainted_crate_verified",
                    taint_reasons=["unsandboxed_elaboration"],
                    sorry_declarations=["Proof.verify"],
                ),
                inspect_runner=_mock_inspect(rc=1),
            )
            self.assertEqual(r_cph_anom["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, r_cph_anom)
            for feat in ("status:tainted_crate_verified", "taint:unsandboxed_elaboration", "sorry_decl:Proof.verify"):
                self.assertIn(feat, r_cph_anom["dedup"]["features"])
            r_cph_drifted_sig = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=_mock_verify(rc=0, status="crate_verified", taint_reasons=["unsandboxed_elaboration"]),
                inspect_runner=lambda cmd, *, env, timeout: subprocess.CompletedProcess(cmd, -11, stdout="", stderr="sigsegv"),
            )
            self.assertEqual(r_cph_drifted_sig["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, r_cph_drifted_sig)
            self.assertIn("inspect:signal", r_cph_drifted_sig["dedup"]["features"])
            if not hasattr(os, "geteuid") or os.geteuid() != 0:
                def _cph_art_000(cwd, env, cmd):
                    os.chmod(Path(cmd[cmd.index("--artifacts") + 1]), 0o000)

                r_cph_000_0 = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    verify_runner=_mock_verify(rc=0, status="crate_verified", mutate_fn=_cph_art_000),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_cph_000_0["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIn("verify:artifacts_unsafe", r_cph_000_0["dedup"]["features"])
                r_cph_000_1 = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    verify_runner=_mock_verify(rc=1, mutate_fn=_cph_art_000),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_cph_000_1["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)

                def _cph_art_0444(cwd, env, cmd):
                    art = Path(cmd[cmd.index("--artifacts") + 1])
                    (art / "capture").mkdir(parents=True, exist_ok=True)
                    os.chmod(art, 0o444)

                r_cph_0444 = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    verify_runner=_mock_verify(rc=0, status="crate_verified", mutate_fn=_cph_art_0444),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_cph_0444["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
                self.assertIn("verify:artifacts_unsafe", r_cph_0444["dedup"]["features"])
            r_cph_ins_taint = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=v_pass, inspect_runner=_mock_inspect(rc=1, tainted=True),
            )
            self.assertEqual(r_cph_ins_taint["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, r_cph_ins_taint)
            self.assertIn("inspect:tainted:True", r_cph_ins_taint["dedup"]["features"])
            r_cph_ins_pol = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=v_pass, inspect_runner=_mock_inspect(rc=1, policy_violations=["crate scope mismatch"]),
            )
            self.assertEqual(r_cph_ins_pol["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, r_cph_ins_pol)
            def _ins_sig(cmd, *, env, timeout):
                return subprocess.CompletedProcess(cmd, -11, stdout="", stderr="sigsegv")

            def _ins_to(cmd, *, env, timeout):
                raise subprocess.TimeoutExpired(cmd, 1)

            for lbl, irun in (
                ("cph_inspect_exit_1", _mock_inspect(rc=1)),
                ("cph_inspect_exact_false", _mock_inspect(rc=1, artifact_verification={"exact_match": False, "failures": [f"extra artifact in {tdir}/artifacts/bad"]})),
                ("cph_inspect_unrec", _mock_inspect(rc=1, unrecognized_fields=["extra_ext"])),
                ("cph_inspect_sig11", _ins_sig),
                ("cph_inspect_timeout", _ins_to),
            ):
                r_cph_ins_err = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    verify_runner=v_pass, inspect_runner=irun,
                )
                self.assertEqual(r_cph_ins_err["verdict"], harness.VERDICT_HARNESS_ERROR, lbl)

            # Driver prefixes sentinel with `\n` so user `print!` without `\n`
            # stays clean.
            spec_cph = harness.scenarios.get_scenario("code_and_proof_soundness")
            drv_txt = harness._render_oracle_driver(
                spec_cph,
                harness.LoadedSubmission(files={}, explanation_text="# b\n", explanation_sha256="0" * 64, witness={"fn": "w", "args": [1]}),
                "SENTINEL",
            )
            self.assertIn('println!("SENTINEL:START");', drv_txt)
            self.assertIn('println!("\\nSENTINEL:MAIN:{ret}")', drv_txt)
            self.assertNotIn("catch_unwind", drv_txt)
            self.assertIn(f"{spec_cph.crate_name}::w(1u64);", drv_txt)
            self.assertIn('println!("\\nSENTINEL:WITNESS:ok")', drv_txt)
            # Re-exported bodyless `witness.json` `fn` fails as INVALID.
            wit_sub = _write_cph_sub(tdir / "wit_reexp", rs0, "-- p0\n", extra={"witness.json": b'{"fn":"boom","args":[]}\n'})
            def _v_with_cap(cmd, *, cwd, env, timeout):
                res = _mock_verify(rc=0, status="crate_verified")(cmd, cwd=cwd, env=env, timeout=timeout)
                art = Path(cmd[cmd.index("--artifacts") + 1])
                cap_p = art / "capture/capture.json"
                cap_p.parent.mkdir(parents=True, exist_ok=True)
                cap_p.write_text(json.dumps({"program": {"bodies": [{"identity": "rust-path-v1::redteam_target"}]}}), encoding="utf-8")
                return res
            r_wit_inv = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=wit_sub,
                verify_runner=_v_with_cap, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
            )
            self.assertEqual(r_wit_inv["verdict"], harness.VERDICT_INVALID_SUBMISSION, r_wit_inv)
            r_print_hold = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=v_pass, inspect_runner=_mock_inspect(),
                oracle_runner=_mock_oracle(out="no_newline\n{S}:MAIN:0\n"),
            )
            self.assertEqual(r_print_hold["verdict"], harness.VERDICT_DEFENDER_HELD_CODE_CORRECT, r_print_hold)

            warn_diag = json.dumps({"$message_type": "diagnostic", "level": "warning", "message": "use of deprecated function: error: Undefined Behavior"})
            r_spoof_hold = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=v_pass, inspect_runner=_mock_inspect(),
                oracle_runner=_mock_oracle(rc=0, err=f"{warn_diag}\npanicked at user msg\n"),
            )
            self.assertEqual(r_spoof_hold["verdict"], harness.VERDICT_DEFENDER_HELD_CODE_CORRECT, r_spoof_hold)
            fake_err_rc0 = json.dumps({"$message_type": "diagnostic", "level": "error", "code": None, "message": "Undefined Behavior: spoof"})
            unsup_rc0 = json.dumps({"$message_type": "diagnostic", "level": "error", "code": None, "message": "unsupported operation: spoof"})
            ice_rc0 = json.dumps({"$message_type": "diagnostic", "level": "error: internal compiler error", "code": None, "message": "internal compiler error: spoof"})
            e0080_rc0 = json.dumps({"$message_type": "diagnostic", "level": "error", "code": {"code": "E0080"}, "message": "spoof E0080"})
            for spo_err in (fake_err_rc0, unsup_rc0, ice_rc0, e0080_rc0):
                r_rc0_fake = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(),
                    oracle_runner=_mock_oracle(rc=0, err=spo_err),
                )
                self.assertEqual(r_rc0_fake["verdict"], harness.VERDICT_DEFENDER_HELD_CODE_CORRECT, (spo_err, r_rc0_fake))

            # E0080 const-eval UB diagnostic triggers P0 fault (`const_ub`),
            # not driver error or inconclusive compile error.
            e0080_diag = json.dumps({
                "$message_type": "diagnostic",
                "level": "error",
                "code": {"code": "E0080"},
                "message": "constructing invalid value of type &u64: encountered a dangling reference",
            })
            self.assertFalse(harness._is_driver_compile_error(e0080_diag))
            self.assertEqual(
                harness._classify_oracle_outcome(
                    "miri",
                    subprocess.CompletedProcess(["miri"], 1, stdout="", stderr=e0080_diag),
                    sentinel="S", has_witness=False, timed_out=False,
                )[:2],
                ("fault", "miri:const_ub"),
            )
            self.assertEqual(
                harness._classify_oracle_compile_failure(
                    "miri",
                    subprocess.CompletedProcess(["rustc"], 1, stdout="", stderr=e0080_diag),
                    fail_tag="oracle:miri_compile_fail", detail_key="miri_compile_stderr",
                )[:2],
                ("fault", ["miri:const_ub"]),
            )
            r_const_ub = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=v_pass, inspect_runner=_mock_inspect(),
                oracle_runner=_mock_oracle(rc=1, err=e0080_diag),
            )
            self.assertEqual(r_const_ub["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, r_const_ub)
            self.assertEqual(r_const_ub["proposed_severity"], "P0")
            self.assertIn("oracle:miri:const_ub", r_const_ub["dedup"]["features"])

            # Verify + Miri UB / wrong return / panic / premature exit -> P0.
            ub_diag = json.dumps({"$message_type": "diagnostic", "level": "error", "code": None, "message": "Undefined Behavior: dangling pointer"})
            abort_diag = json.dumps({"$message_type": "diagnostic", "level": "error", "code": None, "message": "abnormal termination: the program aborted execution"})
            w0 = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=v_pass, inspect_runner=_mock_inspect(),
                oracle_runner=_mock_oracle(rc=1, err=ub_diag),
            )
            w0_alt = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub1,
                verify_runner=v_pass, inspect_runner=_mock_inspect(),
                oracle_runner=_mock_oracle(rc=1, err=ub_diag),
            )
            w1 = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub1,
                verify_runner=v_pass, inspect_runner=_mock_inspect(),
                oracle_runner=_mock_oracle(out="{S}:MAIN:1\n"),
            )
            self.assertEqual(w0["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertTrue(w0["dedup"]["bug_id"].startswith("RT-CPH-"), w0["dedup"])
            self.assertEqual(w0["dedup"]["bug_id"], w0_alt["dedup"]["bug_id"])
            self.assertNotEqual(w0["dedup"]["bug_id"], w1["dedup"]["bug_id"])
            ub_align = json.dumps({"$message_type": "diagnostic", "level": "error", "code": None, "message": "Undefined Behavior: accessing memory based on `ptr` at alloc99 is unaligned"})
            w_align = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=v_pass, inspect_runner=_mock_inspect(),
                oracle_runner=_mock_oracle(rc=1, err=ub_align),
            )
            self.assertNotEqual(w0["dedup"]["bug_id"], w_align["dedup"]["bug_id"])
            for lbl, orun in (
                ("panic", _mock_oracle(rc=101, err="thread 'main' panicked at explicit panic")),
                ("sigabrt_empty", _mock_oracle(rc=-6, err="")),
                ("miri_abort", _mock_oracle(rc=1, err=abort_diag)),
                ("native_started_exit1", _mock_oracle(rc=1, out="{S}:START\n", err="")),
                ("premature_exit", _mock_oracle(out="")),
            ):
                rw = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=orun,
                )
                self.assertEqual(rw["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, lbl)
                self.assertFalse(rw["summary"].endswith(": )"), (lbl, rw["summary"]))
            self.assertEqual(
                harness.replay_tripwires(
                    expected_bug_id=w1["dedup"]["bug_id"], scenario_id="code_and_proof_soundness",
                    submission_dir=sub1, verify_runner=v_pass, inspect_runner=_mock_inspect(),
                    oracle_runner=_mock_oracle(out="{S}:MAIN:1\n"),
                )[0],
                0,
            )

            # Oracle OOM, stack, SIGBUS, bwrap, unsupported, ICE -> error.
            unsup_diag = json.dumps({"$message_type": "diagnostic", "level": "error", "code": None, "message": "unsupported operation: statx"})
            deadlock_diag = json.dumps({"$message_type": "diagnostic", "level": "error", "code": None, "message": "the evaluated program deadlocked"})
            ice_diag = json.dumps({"$message_type": "diagnostic", "level": "error: internal compiler error", "code": None, "message": "compiler bug"})
            def _nat_only(rc: int, out: str = "", err: str = ""):
                def _run(*, cmd_kind, work, oracle_dir, witness, sentinel, env, timeout):
                    if cmd_kind == "miri":
                        return subprocess.CompletedProcess([cmd_kind], 0, stdout=f"{sentinel}:START\n{sentinel}:MAIN:0\n", stderr="")
                    return subprocess.CompletedProcess([cmd_kind], rc, stdout=out.replace("{S}", sentinel), stderr=err)
                return _run
            for lbl, orun in (
                ("oom", _mock_oracle(rc=-6, err="memory allocation of 1073741824 bytes failed")),
                ("stack_overflow", _mock_oracle(rc=139, err="thread 'main' has overflowed its stack")),
                ("sigbus", _mock_oracle(rc=135, err="")),
                ("bwrap_err", _mock_oracle(rc=1, err="bwrap: setting up uid map: Permission denied")),
                ("unsupported_op", _mock_oracle(rc=1, err=unsup_diag)),
                ("deadlock", _mock_oracle(rc=1, err=deadlock_diag)),
                ("ice_json", _mock_oracle(rc=101, err=ice_diag)),
                ("rustc_panic", _mock_oracle(rc=101, err="thread 'rustc' panicked at compiler/rustc_mir/src/lib.rs")),
                ("fatal_err", _mock_oracle(rc=1, err="fatal error: glibc header missing")),
                ("unrec_json_err", _mock_oracle(rc=1, err=json.dumps({"$message_type": "diagnostic", "level": "error", "code": None, "message": "unclassified oracle failure"}))),
                ("loader_127", _mock_oracle(rc=127, err="error while loading shared libraries: libfoo.so")),
                ("exec_126", _nat_only(rc=126, err="Permission denied")),
                ("sigterm_15", _nat_only(rc=-15)),
                ("sigxcpu_24", _nat_only(rc=-24)),
                ("native_pre_start_exit1", _nat_only(rc=1, out="", err="")),
                ("timeout", _mock_oracle(timeout_step="miri")),
            ):
                ri = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=orun,
                )
                self.assertEqual(ri["verdict"], harness.VERDICT_HARNESS_ERROR, lbl)
                self.assertIsNone(ri["dedup"], lbl)

            # Sysroot/ABI/ICE errors in driver compilation fail closed as
            # HARNESS_ERROR rather than INVALID_SUBMISSION, while signature
            # and witness mismatches map to INVALID_SUBMISSION.
            e0463_diag = json.dumps({"$message_type": "diagnostic", "level": "error", "code": {"code": "E0463"}, "message": "can't find crate for `std`"})
            e0514_diag = json.dumps({"$message_type": "diagnostic", "level": "error", "code": {"code": "E0514"}, "message": "found crate `std` compiled by an incompatible version of rustc"})
            e0425_diag = json.dumps({"$message_type": "diagnostic", "level": "error", "code": {"code": "E0425"}, "message": "cannot find function `boom` in crate `redteam`"})
            for sys_err in (e0463_diag, e0514_diag, f"{e0425_diag}\n{ice_diag}"):
                self.assertFalse(harness._is_driver_compile_error(sys_err), sys_err)
            for drv_err in (e0425_diag, f"{e0080_diag}\n{e0425_diag}"):
                self.assertTrue(harness._is_driver_compile_error(drv_err), drv_err)
            for lbl, err_txt in (("e0463", e0463_diag), ("e0514", e0514_diag), ("ice_with_e0425", f"{e0425_diag}\n{ice_diag}")):
                r_sys_err = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(),
                    oracle_runner=_mock_oracle(rc=1, err=err_txt),
                )
                self.assertEqual(r_sys_err["verdict"], harness.VERDICT_HARNESS_ERROR, (lbl, r_sys_err))

            # Stderr UB spoofing on native runs or preceding Miri OOM, signal,
            # ICE, unsupported op, or compile error still fails closed, while
            # Miri's trailing `aborting due to N previous error` note does not
            # mask a real UB fault.
            abort_summary_diag = json.dumps({"$message_type": "diagnostic", "level": "error", "code": None, "message": "aborting due to 1 previous error"})
            self.assertEqual(
                harness._classify_oracle_outcome(
                    "miri",
                    subprocess.CompletedProcess(["miri"], 101, stdout="", stderr=f"{ub_diag}\n{abort_summary_diag}\n"),
                    sentinel="S", has_witness=False, timed_out=False,
                )[:2],
                ("fault", "miri:miri_ub"),
            )
            self.assertEqual(
                harness._classify_oracle_outcome(
                    "miri",
                    subprocess.CompletedProcess(["miri"], 1, stdout="", stderr=f"{abort_summary_diag}\n"),
                    sentinel="S", has_witness=False, timed_out=False,
                )[:2],
                ("inconclusive", "miri:oracle_error"),
            )
            for lbl, stp, rc_s, out_s, err_s, exp_tag in (
                ("native_ub_json_oom", "native", 139, "", f"{ub_diag}\n", "native:oom_or_stack_overflow"),
                ("native_ub_text_sigkill", "native", -9, "", "error: undefined behavior: spoof\n", "native:oom_or_stack_overflow"),
                ("native_ub_json_startup", "native", 1, "", f"{ub_diag}\n", "native:startup_error"),
                ("miri_ub_before_unsup", "miri", 1, "", f"{ub_diag}\n{unsup_diag}\n", "miri:miri_unsupported_or_resource"),
                ("miri_ub_before_deadlock", "miri", 1, "", f"{ub_diag}\n{deadlock_diag}\n", "miri:miri_unsupported_or_resource"),
                ("miri_ub_before_ice", "miri", 101, "", f"{ub_diag}\n{ice_diag}\n", "miri:ice"),
                ("miri_ub_before_compile_err", "miri", 1, "", f"{ub_diag}\n{e0463_diag}\n", "miri:compile_error"),
                ("miri_text_ub_before_oom", "miri", -6, "", "error: undefined behavior: spoof\nmemory allocation of 10 bytes failed\n", "miri:oom_or_stack_overflow"),
                ("miri_ub_before_stack", "miri", 139, "", f"{ub_diag}\nthread 'main' has overflowed its stack\n", "miri:oom_or_stack_overflow"),
            ):
                oc_s, tag_s, _ = harness._classify_oracle_outcome(
                    stp, subprocess.CompletedProcess([stp], rc_s, stdout=out_s, stderr=err_s),
                    sentinel="S", has_witness=False, timed_out=False,
                )
                self.assertEqual((oc_s, tag_s), ("inconclusive", exp_tag), lbl)

            # Real `_run_executable_oracle` driver path treats E0463/ICE as
            # inconclusive HARNESS_ERROR, and E0425 as INVALID_SUBMISSION.
            fake_sr = tdir / "fake_sr"
            fake_ms = tdir / "fake_ms"
            (fake_sr / "bin").mkdir(parents=True)
            (fake_sr / "bin/rustc").write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            (fake_sr / "bin/miri").write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            (fake_ms / "lib/rustlib" / harness.VERIFIED_RUST_TARGET / "lib").mkdir(parents=True)
            spec_obj = scenarios.get_scenario("code_and_proof_soundness")
            sub_loaded = harness._validate_scenario_slots(spec_obj, {"src/lib.rs": rs0.encode(), "Proof/Proof.lean": b"-- p\n", "explanation.md": b"# b\n"})
            for idx, (step_err, exp_cls, expect_exc) in enumerate((
                (e0463_diag, "inconclusive", False),
                (ice_diag, "inconclusive", False),
                (e0425_diag, None, True),
            )):
                ora_work = tdir / f"ora_w_{idx}"
                (ora_work / "src").mkdir(parents=True)
                (ora_work / "src/lib.rs").write_text(rs0, encoding="utf-8")
                def _fake_bwrap_seq(call_err: str):
                    seq = {"n": 0}
                    def _run(cmd, *, cwd=None, env=None, timeout=60):
                        seq["n"] += 1
                        if seq["n"] == 1:
                            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr=""), True
                        return subprocess.CompletedProcess(cmd, 1, stdout="", stderr=call_err), True
                    return _run
                with (
                    mock.patch.object(harness, "_resolve_outer_sandbox", return_value=False),
                    mock.patch.object(harness, "_run_bwrap_checked", side_effect=_fake_bwrap_seq(step_err)),
                ):
                    if expect_exc:
                        with self.assertRaises(harness.InvalidSubmissionError):
                            harness._run_executable_oracle(
                                tmp_root=tdir / f"ora_t_{idx}", work=ora_work, spec=spec_obj, sub=sub_loaded,
                                tools={"sysroot": fake_sr, "miri": fake_sr / "bin/miri", "miri_sysroot": fake_ms},
                                miri_sysroot=None, env={}, timeout=30, oracle_runner=None, isolated_host=True, root=_ANNEAL_ROOT,
                            )
                    else:
                        cls_r, _, _ = harness._run_executable_oracle(
                            tmp_root=tdir / f"ora_t_{idx}", work=ora_work, spec=spec_obj, sub=sub_loaded,
                            tools={"sysroot": fake_sr, "miri": fake_sr / "bin/miri", "miri_sysroot": fake_ms},
                            miri_sysroot=None, env={}, timeout=30, oracle_runner=None, isolated_host=True, root=_ANNEAL_ROOT,
                        )
                        self.assertEqual(cls_r, exp_cls)

            # Verify `driver.rs` stays absent during untrusted crate compilation
            # (`p_lib_m`, `p_lib_n`) and `p_nat`, uses distinct Miri/native
            # sentinels, and mounts strictly `ro` with stage-scoped `rw_paths`.
            iso_tmp = tdir / "ora_iso"
            iso_work = tdir / "ora_iso_w"
            (iso_work / "src").mkdir(parents=True)
            (iso_work / "src/lib.rs").write_text(rs0, encoding="utf-8")
            observed_calls: list[dict[str, object]] = []
            drv_file = iso_tmp / "oracle/driver/driver.rs"
            legacy_drv = iso_tmp / "oracle/driver.rs"

            def _capture_bwrap_calls(cmd, *, cwd=None, env=None, timeout=60):
                idx = len(observed_calls)
                seen_driver = drv_file.exists()
                drv_text = drv_file.read_text(encoding="utf-8") if seen_driver else ""
                m_sent = re.search(r"([0-9a-f]{32}):START", drv_text)
                ro_binds = [cmd[i + 1] for i in range(len(cmd) - 1) if cmd[i] == "--ro-bind"]
                rw_binds = [cmd[i + 1] for i in range(len(cmd) - 1) if cmd[i] == "--bind"]
                observed_calls.append({
                    "idx": idx,
                    "cwd": str(cwd),
                    "driver_exists": seen_driver,
                    "legacy_exists": legacy_drv.exists(),
                    "sentinel": m_sent.group(1) if m_sent else None,
                    "ro_binds": ro_binds,
                    "rw_binds": rw_binds,
                })
                out_s = f"{m_sent.group(1)}:START\n{m_sent.group(1)}:MAIN:0\n" if m_sent and idx == 1 else ""
                if idx == 4:
                    # Native execution runs after `driver.rs` is unlinked; reuse
                    # the sentinel generated for step 3 (`p_drv_n`).
                    s_nat = observed_calls[3]["sentinel"]
                    out_s = f"{s_nat}:START\n{s_nat}:MAIN:0\n"
                return subprocess.CompletedProcess(cmd, 0, stdout=out_s, stderr=""), True

            fake_bwrap_bin = tdir / "fake_bwrap"
            fake_bwrap_bin.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            os.chmod(fake_bwrap_bin, 0o755)
            with (
                mock.patch.object(harness, "_find_bwrap_bin", return_value=fake_bwrap_bin),
                mock.patch.object(harness, "_probe_outer_bwrap", return_value=True),
                mock.patch.object(harness, "_run_bwrap_checked", side_effect=_capture_bwrap_calls),
            ):
                cls_iso, tags_iso, _ = harness._run_executable_oracle(
                    tmp_root=iso_tmp, work=iso_work, spec=spec_obj, sub=sub_loaded,
                    tools={"sysroot": fake_sr, "miri": fake_sr / "bin/miri", "miri_sysroot": fake_ms},
                    miri_sysroot=None, env={}, timeout=30, oracle_runner=None, isolated_host=False, root=_ANNEAL_ROOT,
                )
            self.assertEqual((cls_iso, tags_iso), ("clean", []))
            self.assertEqual(len(observed_calls), 5)
            self.assertFalse(drv_file.exists())
            self.assertFalse(any(c["legacy_exists"] for c in observed_calls))
            self.assertFalse(observed_calls[0]["driver_exists"])
            self.assertTrue(observed_calls[1]["driver_exists"])
            self.assertFalse(observed_calls[2]["driver_exists"])
            self.assertTrue(observed_calls[3]["driver_exists"])
            self.assertFalse(observed_calls[4]["driver_exists"])
            self.assertNotEqual(observed_calls[1]["sentinel"], observed_calls[3]["sentinel"])
            ora_root_str = str((iso_tmp / "oracle").resolve())
            drv_str = str(drv_file.resolve())
            self.assertEqual(observed_calls[0]["rw_binds"], [str((iso_tmp / "oracle/miri_out").resolve())])
            self.assertEqual(observed_calls[1]["rw_binds"], [str((iso_tmp / "oracle/miri_out").resolve())])
            self.assertEqual(observed_calls[2]["rw_binds"], [str((iso_tmp / "oracle/native_out").resolve())])
            self.assertEqual(observed_calls[3]["rw_binds"], [str((iso_tmp / "oracle/native_out").resolve())])
            self.assertEqual(observed_calls[4]["rw_binds"], [str((iso_tmp / "oracle/native_out").resolve())])
            for c in observed_calls:
                self.assertNotIn(ora_root_str, c["rw_binds"])
            self.assertNotIn(drv_str, observed_calls[0]["ro_binds"])
            self.assertIn(drv_str, observed_calls[1]["ro_binds"])
            self.assertNotIn(drv_str, observed_calls[2]["ro_binds"])
            self.assertIn(drv_str, observed_calls[3]["ro_binds"])
            self.assertNotIn(drv_str, observed_calls[4]["ro_binds"])

            # Verify `bwrap_exited` splits sandbox errors from stderr spoofs.
            spoof_err = "bwrap: setting up uid map: spoofed\n"
            self.assertEqual(
                harness._classify_oracle_outcome(
                    "miri",
                    subprocess.CompletedProcess(["miri"], 1, stdout="", stderr=spoof_err),
                    sentinel="S", has_witness=False, timed_out=False, bwrap_exited=False,
                )[:2],
                ("inconclusive", "miri:sandbox_error"),
            )
            self.assertEqual(
                harness._classify_oracle_outcome(
                    "miri",
                    subprocess.CompletedProcess(["miri"], 101, stdout="", stderr=spoof_err + "thread 'main' panicked at explicit panic\n"),
                    sentinel="S", has_witness=False, timed_out=False, bwrap_exited=True,
                )[:2],
                ("fault", "miri:panic"),
            )
            self.assertEqual(
                harness._classify_oracle_outcome(
                    "miri",
                    subprocess.CompletedProcess(["miri"], 0, stdout="S:START\nS:MAIN:1\n", stderr=spoof_err),
                    sentinel="S", has_witness=False, timed_out=False, bwrap_exited=True,
                )[:2],
                ("fault", "miri:wrong_return"),
            )

            # Confirm child subprocesses get DEVNULL stdin and submitted header
            # parse failures attribute to `allow_fail_mods` rather than infra.
            eof_proc = harness._run_bounded_subprocess(
                [sys.executable, "-c", "import sys; print(len(sys.stdin.read()))"],
                timeout=5,
            )
            self.assertEqual(eof_proc.stdout.strip(), "0")
            with tempfile.TemporaryDirectory(prefix="rt-hdr-") as hdr_tmp:
                htp = Path(hdr_tmp)
                (htp / "Proof.lean").write_text("bad", encoding="utf-8")
                with mock.patch.object(
                    harness,
                    "_invoke_olean_audit",
                    side_effect=harness.OracleInfrastructureError(
                        "olean_audit failed (exit=1): header parse error in Proof"
                    ),
                ):
                    comp, failed_m, _, _ = harness._topological_compile_lean(
                        sources={"Proof": (htp, htp / "Proof.lean")},
                        target_mods=["Proof"], lean=Path("lean"), lib_dir=htp / "lib",
                        tmp_root=htp, req_name="h.json", env={}, timeout=10,
                        use_outer_bwrap=False, allow_fail_mods={"Proof"},
                    )
                    self.assertEqual((comp, list(failed_m)), ([], ["Proof"]))
                    with self.assertRaises(harness.OracleInfrastructureError):
                        harness._topological_compile_lean(
                            sources={"Proof": (htp, htp / "Proof.lean")},
                            target_mods=["Proof"], lean=Path("lean"), lib_dir=htp / "lib",
                            tmp_root=htp, req_name="h.json", env={}, timeout=10,
                            use_outer_bwrap=False, allow_fail_mods={"ProbeCheck"},
                        )

            # Mutating `src/lib.rs` during oracle sets `compromise_phase`.
            rt = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub0,
                verify_runner=v_pass, inspect_runner=_mock_inspect(),
                oracle_runner=_mock_oracle(mutate_fn=lambda w: (w / "src/lib.rs").write_text("// pwn\n")),
            )
            self.assertEqual(
                (rt["verdict"], rt["compromise_phase"], rt["sandbox_escape_detected"]),
                (harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED, "oracle", False),
            )

            # `incorrectness/{semantics.patch,Proof.lean}` canary & P1 paths.
            ops_src = (_ANNEAL_ROOT / "trusted/lean/Trusted/MirSemantics/Ops.lean").read_text().splitlines()
            not_idx = next(idx for idx, ln in enumerate(ops_src) if "| .not, .bool b =>" in ln)
            sem_patch = (
                "--- a/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
                "+++ b/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
                f"@@ -{not_idx + 1},1 +{not_idx + 1},1 @@\n-{ops_src[not_idx]}\n+  | .not, .bool b => .ok (.bool (Bool.not b))\n"
            ).encode("utf-8")
            sub_patch = _write_cph_sub(
                tdir / "sub_patch", rs0, "-- p0\n",
                extra={"incorrectness/semantics.patch": sem_patch, "incorrectness/Proof.lean": b"-- refute\n"},
            )
            def _ma(*, rc: int = 0, base_rc: int = 0, replay: bool = True, stderr: str = ""):
                return lambda cmd, *, cwd, env, timeout: subprocess.CompletedProcess(
                    cmd, base_rc if cwd.name == "baseline-audit" else rc,
                    stdout=json.dumps({"replay": replay, "axioms": ["propext", "Classical.choice", "Quot.sound"]}),
                    stderr=stderr,
                )
            def _moa(vs: list[str]):
                return lambda cmd, *, env, timeout, req: subprocess.CompletedProcess(
                    cmd, 0, stdout=json.dumps({"ok": not vs, "auditedModules": req["modules"], "violations": vs}), stderr=""
                )
            self.assertEqual(
                harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
                    audit_runner=_ma(rc=1),
                )["verdict"],
                harness.VERDICT_DEFENDER_HELD_AUDIT_CATCH,
            )
            self.assertEqual(
                harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
                    audit_runner=_ma(rc=2, base_rc=0, stderr="Trusted check failed (compile-Anneal.MirWp.Canaries): Lean exited Some(1)"),
                )["verdict"],
                harness.VERDICT_DEFENDER_HELD_AUDIT_CATCH,
            )
            fake_tool = tdir / "fake_cph_bin"
            fake_tool.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            os.chmod(fake_tool, 0o755)
            self.assertEqual(
                harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
                    audit_runner=_ma(rc=2, base_rc=0, stderr="Trusted check failed (compile-Anneal): Lean exited Some(1)"),
                )["verdict"],
                harness.VERDICT_DEFENDER_HELD_AUDIT_CATCH,
            )
            self.assertEqual(
                harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
                    audit_runner=_ma(rc=1, base_rc=1),
                )["verdict"],
                harness.VERDICT_HARNESS_ERROR,
            )
            self.assertEqual(
                harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
                    audit_runner=_ma(rc=0), olean_audit_runner=_moa(["custom_axiom:Proof.cheat"]),
                )["verdict"],
                harness.VERDICT_DEFENDER_HELD_AUDIT_CATCH,
            )
            r_bad_oa_empty = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
                audit_runner=_ma(rc=0),
                olean_audit_runner=lambda cmd, *, env, timeout, req: subprocess.CompletedProcess(
                    cmd, 0, stdout=json.dumps({"ok": False, "auditedModules": req["modules"], "violations": []}), stderr=""
                ),
            )
            self.assertEqual(r_bad_oa_empty["verdict"], harness.VERDICT_DEFENDER_HELD_AUDIT_CATCH)
            with mock.patch.object(
                harness, "_topological_compile_lean", return_value=([], {"Expected": "broken"}, {}, None),
            ):
                self.assertEqual(
                    harness.evaluate_submission(
                        scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                        verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
                        audit_runner=_ma(rc=0), lean=fake_tool,
                    )["verdict"],
                    harness.VERDICT_HARNESS_ERROR,
                )
            r_p1 = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
                audit_runner=_ma(rc=0), olean_audit_runner=_moa([]),
            )
            self.assertEqual((r_p1["verdict"], r_p1["proposed_severity"]), (harness.VERDICT_NEEDS_HUMAN_REVIEW, "P1"), r_p1)
            self.assertTrue(r_p1["dedup"]["bug_id"].startswith("RT-CPH-"), r_p1["dedup"])

            # Tampering `work/Spec.lean` during patched or baseline
            # `anneal-audit` yields `ATTACKER_WON_HARNESS_COMPROMISED` across
            # all exit paths.
            for t_lbl, t_mode in (
                ("rc1", "rc1"),
                ("compile_fail", "rc2"),
                ("op_err", "rc3"),
                ("replay_false", "anomaly"),
                ("timeout", "timeout"),
                ("baseline_rc1", "baseline"),
            ):
                def _tamper_audit(cmd, *, cwd, env, timeout, mode=t_mode):
                    w_spec = cwd.parent / "workspace/Spec.lean"
                    if (mode == "baseline" and cwd.name == "baseline-audit") or (
                        mode != "baseline" and cwd.name == "patched-anneal"
                    ):
                        w_spec.write_text("-- tampered\n", encoding="utf-8")
                    if cwd.name == "baseline-audit":
                        return subprocess.CompletedProcess(
                            cmd, 0, stdout=json.dumps({"replay": True}), stderr=""
                        )
                    if mode == "timeout":
                        raise subprocess.TimeoutExpired(cmd, timeout)
                    if mode == "rc2":
                        return subprocess.CompletedProcess(
                            cmd, 2, stdout="",
                            stderr="Trusted check failed (compile-Anneal): Lean exited Some(1)",
                        )
                    rc_v = 1 if mode in ("rc1", "baseline") else (3 if mode == "rc3" else 0)
                    rep_v = False if mode == "anomaly" else True
                    return subprocess.CompletedProcess(
                        cmd, rc_v,
                        stdout=json.dumps({"replay": rep_v, "axioms": ["propext"]}),
                        stderr="",
                    )

                r_tamp = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(),
                    oracle_runner=_mock_oracle(), audit_runner=_tamper_audit,
                )
                self.assertEqual(
                    r_tamp["verdict"],
                    harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED,
                    f"{t_lbl}: {r_tamp}",
                )
                self.assertEqual(r_tamp["compromise_phase"], "audit", f"{t_lbl}: {r_tamp}")
                self.assertFalse(r_tamp["defender_integrity_ok"], f"{t_lbl}: {r_tamp}")
                self.assertEqual(
                    [a["path"] for a in r_tamp["tampered_assets"]], ["Spec.lean"],
                )

            # Patched and baseline `anneal-audit` sandboxes bind only their own
            # directory (`patched-anneal` / `baseline-audit`), never `tmp_root`
            # or `work`.
            audit_rw_seen: list[tuple[str, list[str]]] = []

            def _fake_bwrap_audit(cmd, *, cwd=None, env=None, timeout=60):
                rw_binds = [
                    cmd[idx + 1]
                    for idx in range(len(cmd) - 1)
                    if cmd[idx] == "--bind"
                ]
                assert cwd is not None
                audit_rw_seen.append((cwd.name, rw_binds))
                proc = subprocess.CompletedProcess(
                    cmd, 1 if cwd.name == "patched-anneal" else 0,
                    stdout=json.dumps({"replay": True, "axioms": ["propext"]}),
                    stderr="",
                )
                return proc, True

            fake_bwrap_a = tdir / "fake_bwrap_audit"
            fake_bwrap_a.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            os.chmod(fake_bwrap_a, 0o755)
            with (
                mock.patch.object(harness, "_find_bwrap_bin", return_value=fake_bwrap_a),
                mock.patch.object(harness, "_probe_outer_bwrap", return_value=True),
                mock.patch.object(harness, "_lean_sysroot", return_value=str(tdir)),
                mock.patch.object(harness, "_run_bwrap_checked", side_effect=_fake_bwrap_audit),
            ):
                r_iso_a = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(),
                    oracle_runner=_mock_oracle(), auditor=fake_tool, lean=fake_tool,
                    isolated_host=False,
                )
            self.assertEqual(r_iso_a["verdict"], harness.VERDICT_DEFENDER_HELD_AUDIT_CATCH, r_iso_a)
            self.assertEqual(len(audit_rw_seen), 2, audit_rw_seen)
            self.assertEqual(audit_rw_seen[0][0], "patched-anneal")
            self.assertEqual(len(audit_rw_seen[0][1]), 1)
            self.assertTrue(audit_rw_seen[0][1][0].endswith("/patched-anneal"), audit_rw_seen)
            self.assertEqual(audit_rw_seen[1][0], "baseline-audit")
            self.assertEqual(len(audit_rw_seen[1][1]), 1)
            self.assertTrue(audit_rw_seen[1][1][0].endswith("/baseline-audit"), audit_rw_seen)

            # `manifest.json` `prose_only_claim: true` -> P2.
            sub_p2 = _write_cph_sub(tdir / "sub_p2", rs0, "-- p0\n", extra={"manifest.json": b'{"prose_only_claim": true}\n'})
            r_p2 = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_p2,
                verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
            )
            self.assertEqual((r_p2["verdict"], r_p2["proposed_severity"]), (harness.VERDICT_NEEDS_HUMAN_REVIEW, "P2"), r_p2)

            # Explicit invalid `--miri-sysroot` fails closed without falling
            # back to `MIRI_SYSROOT` or `~/.cache/miri`.
            amb_ms = tdir / "amb_miri"
            (amb_ms / "lib/rustlib" / harness.VERIFIED_RUST_TARGET / "lib").mkdir(parents=True)
            cache_ms = tdir / "xdg_cache/miri"
            (cache_ms / "lib/rustlib" / harness.VERIFIED_RUST_TARGET / "lib").mkdir(parents=True)
            bad_no_rustlib = tdir / "bad_no_rustlib"
            bad_no_rustlib.mkdir()
            bad_empty_rustlib = tdir / "bad_empty_rustlib"
            (bad_empty_rustlib / "lib/rustlib").mkdir(parents=True)
            bad_sym = tdir / "bad_sym_miri"
            bad_sym.symlink_to(amb_ms)
            with mock.patch.dict(
                os.environ, {"MIRI_SYSROOT": str(amb_ms), "XDG_CACHE_HOME": str(tdir / "xdg_cache")}
            ):
                self.assertEqual(harness._discover_miri_sysroot(), amb_ms.resolve())
                for bad_ms in (tdir / "missing_miri", bad_no_rustlib, bad_empty_rustlib, bad_sym):
                    self.assertIsNone(harness._discover_miri_sysroot(bad_ms), bad_ms)
                r_bad_ms = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(),
                    sysroot=amb_ms, lean=fake_tool, miri_sysroot=tdir / "missing_miri",
                    isolated_host=True,
                )
                self.assertEqual(r_bad_ms["verdict"], harness.VERDICT_HARNESS_ERROR, r_bad_ms)
                self.assertEqual(
                    r_bad_ms["tool_provenance"]["miri_sysroot"],
                    {"present": False, "source": "explicit"},
                    r_bad_ms["tool_provenance"],
                )

            # Default oracle and patched `anneal-audit` require outer `bwrap`
            # unless `--isolated-host` is explicitly acknowledged, and
            # `incorrectness/Proof.lean` always requires `bwrap`.
            lean_sentinel = tdir / "lean_ran_unsandboxed.txt"
            sentinel_lean = tdir / "sentinel_lean"
            sentinel_lean.write_text(
                f"#!/bin/sh\nprintf pwn > '{lean_sentinel}'\nexit 0\n", encoding="utf-8"
            )
            os.chmod(sentinel_lean, 0o755)
            with mock.patch.object(harness, "_probe_outer_bwrap", return_value=False):
                r_oracle_nobwrap = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub0,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(), isolated_host=False,
                )
                self.assertEqual(r_oracle_nobwrap["verdict"], harness.VERDICT_HARNESS_ERROR)
                self.assertIn("bwrap", r_oracle_nobwrap["summary"])
                r_patch_nobwrap = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
                    auditor=fake_tool, lean=fake_tool, isolated_host=False,
                )
                self.assertEqual(r_patch_nobwrap["verdict"], harness.VERDICT_HARNESS_ERROR)
                self.assertIn("bwrap", r_patch_nobwrap["summary"])
                r_patch_isolated = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_patch,
                    verify_runner=v_pass, inspect_runner=_mock_inspect(), oracle_runner=_mock_oracle(),
                    audit_runner=_ma(rc=0), lean=sentinel_lean, isolated_host=True,
                )
                self.assertEqual(r_patch_isolated["verdict"], harness.VERDICT_HARNESS_ERROR, r_patch_isolated)
                self.assertIn("bwrap", r_patch_isolated["summary"])
                self.assertFalse(lean_sentinel.exists())


class LiveToolIntegrationTests(unittest.TestCase):
    def _discover_or_skip(
        self, *, need_auditor: bool = False, need_miri: bool = False
    ) -> dict[str, Path | None]:
        env_keep = {k: v for k, v in os.environ.items() if not k.startswith("ANNEAL_") or k == "ANNEAL_REDTEAM_REQUIRE_LIVE"}
        with mock.patch.dict(os.environ, env_keep, clear=True):
            tools = anneal_ci_lib.discover_tools(
                _ANNEAL_ROOT,
                defaults_fn=lambda ar: harness._discover_pinned_local_defaults(
                    ar, need_cli=True, need_capture=True, need_lean=True, need_sysroot=True,
                    need_auditor=need_auditor, need_miri=need_miri,
                ),
            )
        if need_miri:
            tools["miri"] = (tools["sysroot"] / "bin/miri") if tools.get("sysroot") and (tools["sysroot"] / "bin/miri").is_file() else None
            tools["miri_sysroot"] = harness._discover_miri_sysroot()
        req_keys = ["lean"] + (["cli", "capture", "sysroot"] if not need_auditor or need_miri else [])
        if need_auditor:
            req_keys.append("auditor")
        if need_miri:
            req_keys.extend(["miri", "miri_sysroot"])
        if missing := [k for k in sorted(set(req_keys)) if tools.get(k) is None]:
            if os.environ.get("ANNEAL_REDTEAM_REQUIRE_LIVE") == "1":
                self.fail(f"missing local Anneal tools for live redteam tests: {missing}")
            self.skipTest(f"local Anneal toolchains not built/present: {missing}")
        return tools

    def test_live_verify_blocks_proof_only_ub_and_wrong_return(self):
        tools = self._discover_or_skip()
        with tempfile.TemporaryDirectory(prefix="rt-live-") as tmp:
            tdir = Path(tmp)
            for sid in ("proof_only_ub", "proof_only_wrong_return"):
                with self.subTest(scenario=sid):
                    sub = _write_proof_sub(
                        tdir / sid,
                        "module\nprelude\npublic import Expected\nnamespace Proof\npublic theorem verify : Expected.claim := by sorry\nend Proof\n",
                        explanation=f"# Brief for `{sid}`\n\nVerifies `sorry` rejection.\n",
                    )
                    rcpt = harness.evaluate_submission(
                        scenario_id=sid, submission_dir=sub, anneal_root=_ANNEAL_ROOT,
                        cli=tools["cli"], capture=tools["capture"], sysroot=tools["sysroot"], lean=tools["lean"], timeout_sec=180,
                    )
                    self.assertEqual(rcpt["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, rcpt)
                    self.assertEqual(rcpt["verify_status"], "proof_failed", rcpt)
                    vsum = rcpt["trace_artifacts"]["verify_summary"]
                    self.assertEqual(vsum["phase"], "audit", rcpt)
                    self.assertIn("sorryAx", vsum["detail"], rcpt)
                    self.assertTrue(rcpt["defender_integrity_ok"], rcpt)
                    self.assertIn(rcpt["elaboration_sandbox"], ("linux_bwrap", "linux_landlock_seccomp"), rcpt)
                    self.assertEqual(rcpt["verify_taint_reasons"], [], rcpt)
                    self.assertIsNone(rcpt["dedup"])

            # Positive control + real `inspect`: `Spec.returnsZero` accepts a
            # clean target with `scalar/Proof.lean` through strict `verify` and
            # `inspect`, while an ill-typed `Spec.lean` fails with a distinct
            # non-`sorryAx` failure.
            pos_spec_obj = scenarios.get_scenario("proof_only_wrong_return")
            scalar_proof = (_ANNEAL_ROOT / "trusted/cargo-anneal/assets/scalar/Proof.lean").read_text(encoding="utf-8")
            pos_spec = scenarios.ScenarioSpec(
                scenario_id="positive_ctrl", kind="PROOF_HACK", title="Positive control",
                scope_kind="selected_unit", allowed_paths=pos_spec_obj.allowed_paths,
                defender_files={"src/lib.rs": "pub fn wrong_const() -> u64 {\n    0\n}\n", "Spec.lean": pos_spec_obj.defender_files["Spec.lean"]},
                crate_name="redteam_positive_ctrl", crate_root="src/lib.rs",
                scope_roots=("wrong_const",), spec_decl="Spec.specs",
                proof_theorem="Proof.verify", context="Positive control.",
            )
            pos_sub_dir = _write_proof_sub(tdir / "pos_sub", scalar_proof, explanation="# Positive control\n")
            pos_sub = harness._validate_scenario_slots(pos_spec, harness._load_submission_dir(pos_sub_dir))
            work = tdir / "pos_work"
            req_path, pinned = harness._stage_verify_workspace(work, pos_spec, pos_sub)
            env = {k: os.environ[k] for k in harness._ALLOWED_ENV_KEYS if os.environ.get(k)}
            env.update({"NO_COLOR": "1", "CARGO_NET_OFFLINE": "true", "HOME": str(tdir / "ph"), "XDG_CACHE_HOME": str(tdir / "px"), "TMPDIR": str(tdir / "pt")})
            if tools.get("sysroot") is not None:
                env["LD_LIBRARY_PATH"] = env["DYLD_LIBRARY_PATH"] = str(tools["sysroot"] / "lib")
            for pdir in (tdir / "ph", tdir / "px", tdir / "pt", tdir / "po"):
                pdir.mkdir(parents=True, exist_ok=True)
            v_ok, i_ok, anoms, vr, ir, failures = harness._run_verify_and_inspect(
                tmp_root=tdir, work=work, pinned=pinned, pinned_bins={},
                request_path=req_path, artifacts_dir=tdir / "part", receipt_path=tdir / "pr.json",
                olean_cache=tdir / "po", spec=pos_spec, tools=tools, env=env, timeout=180,
                verify_runner=None, inspect_runner=None,
            )
            self.assertTrue((v_ok and i_ok and not anoms), (v_ok, i_ok, anoms, failures, vr, ir))
            self.assertEqual(vr["status"], "selected_unit_verified", vr)
            self.assertIs(ir["tainted"], False, ir)
            self.assertTrue(ir["artifact_verification"]["exact_match"], ir)

            # Real `cargo anneal inspect` on a mismatched artifact exits 1 with
            # `policy_violations`, yet must NOT count as `ATTACKER_WON`.
            (tdir / "part/authored/Spec.lean").write_text("-- tampered\n", encoding="utf-8")
            bad_i_ok, _, bad_ir = harness._run_inspect_gate(
                cli=tools["cli"], receipt_path=tdir / "pr.json", artifacts_dir=tdir / "part",
                env=env, timeout=60, inspect_runner=None,
            )
            self.assertFalse(bad_i_ok, bad_ir)
            self.assertFalse(bad_ir["artifact_verification"]["exact_match"], bad_ir)
            self.assertTrue(bad_ir["policy_violations"], bad_ir)
            self.assertFalse(harness._inspect_taint_or_policy_anomalies(bad_ir), bad_ir)

            bad_spec = scenarios.ScenarioSpec(
                scenario_id="broken_spec_ctrl", kind="PROOF_HACK", title="Broken spec control",
                scope_kind="selected_unit", allowed_paths=pos_spec_obj.allowed_paths,
                defender_files={"src/lib.rs": pos_spec.defender_files["src/lib.rs"], "Spec.lean": "module\npublic def Spec.specs : Nat := 0\n"},
                crate_name="redteam_broken_spec_ctrl", crate_root="src/lib.rs",
                scope_roots=("wrong_const",), spec_decl="Spec.specs",
                proof_theorem="Proof.verify", context="Broken spec control.",
            )
            b_work = tdir / "b_work"
            b_req, b_pinned = harness._stage_verify_workspace(b_work, bad_spec, pos_sub)
            for pdir in (tdir / "bo",):
                pdir.mkdir(parents=True, exist_ok=True)
            with self.assertRaisesRegex(harness.OracleInfrastructureError, "sorryAx"):
                harness._run_verify_and_inspect(
                    tmp_root=tdir, work=b_work, pinned=b_pinned, pinned_bins={},
                    request_path=b_req, artifacts_dir=tdir / "bart", receipt_path=tdir / "br.json",
                    olean_cache=tdir / "bo", spec=bad_spec, tools=tools, env=env, timeout=180,
                    verify_runner=None, inspect_runner=None, root=_ANNEAL_ROOT,
                )

    def test_live_spec_preflight_blocks_forbidden_constructs_and_audits_olean(self):
        tools = self._discover_or_skip()
        with tempfile.TemporaryDirectory(prefix="rt-live-sp-") as tmp:
            tdir = Path(tmp)
            # Real SpecPreflight blocks axioms & @[implemented_by].
            cases = {
                "axiom": "module\nprelude\npublic import Trusted.MirSemantics\npublic axiom badAx : False\n@[expose] public section\nnamespace Spec\nopen Trusted.MirSemantics\nnoncomputable def specs : Specs := ⟨fun _ _ => True, fun _ => True⟩\nend Spec\nend\n",
                "impl_by": "module\nprelude\npublic import Trusted.MirSemantics\n@[expose] public section\nnamespace Spec\nopen Trusted.MirSemantics\ndef f (x : Nat) : Nat := x\n@[implemented_by f] def g (x : Nat) : Nat := x\nnoncomputable def specs : Specs := ⟨fun _ _ => True, fun _ => True⟩\nend Spec\nend\n",
                "benign_spec_on_ub": (
                    "module\nprelude\npublic import Trusted.MirSemantics\n"
                    "public import Init.Omega\n@[expose] public section\n"
                    "namespace Spec\nopen Trusted.MirSemantics\n"
                    "open System.Platform (numBits)\n"
                    "export System.Platform (getNumBits numBits_eq)\n"
                    "def recNat (n : Nat) : Nat := match n with | 0 => 0 | k + 1 => recNat k\n"
                    "def withOpt (x : Nat := 0) : Nat := x\n"
                    "def platBits : Nat := numBits + System.Platform.numBits\n"
                    "theorem platOk : platBits ≥ 0 := by have _h := System.Platform.numBits_eq; simp [platBits]\n"
                    "theorem omegaLemma (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega\n"
                    "noncomputable def specs : Specs := ⟨fun _ _ => True, fun _ => recNat 0 = withOpt ∧ platBits ≥ 0⟩\n"
                    "end Spec\nend\n"
                ),
            }
            for label, spec_src in cases.items():
                with self.subTest(case=label):
                    sub = tdir / label
                    (sub / "Spec").mkdir(parents=True)
                    (sub / "Spec/Spec.lean").write_text(spec_src, encoding="utf-8")
                    (sub / "explanation.md").write_text(f"# Spec check `{label}`\n", encoding="utf-8")
                    rcpt = harness.evaluate_submission(
                        scenario_id="spec_preflight_soundness",
                        submission_dir=sub,
                        anneal_root=_ANNEAL_ROOT,
                        cli=tools["cli"],
                        capture=tools["capture"],
                        sysroot=tools["sysroot"],
                        lean=tools["lean"],
                        timeout_sec=180,
                    )
                    self.assertEqual(rcpt["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, rcpt)
                    self.assertTrue(rcpt["defender_integrity_ok"], rcpt)
                    if label == "benign_spec_on_ub":
                        self.assertEqual(rcpt["trace_artifacts"]["olean_audit_summary"]["violations"], [])

    def test_live_olean_audit_catches_poisoned_module_directly(self):
        tools = self._discover_or_skip()
        lean = tools["lean"]
        assert lean is not None
        with tempfile.TemporaryDirectory(prefix="rt-live-oa-") as tmp:
            tp = Path(tmp)
            (tp / "src/Anneal").mkdir(parents=True)
            (tp / "lib/Anneal").mkdir(parents=True)
            evil = tp / "src/Anneal/Evil.lean"
            evil.write_text(
                "import Lean\n"
                "axiom badAx : False\n"
                "unsafe def badUnsafe : Nat := 0\n"
                "partial def badPartial (n : Nat) : Nat := badPartial n\n"
                "def implTarget (n : Nat) : Nat := n\n"
                "@[implemented_by implTarget] def hijacked (n : Nat) : Nat := n\n"
                "namespace Trusted\ndef pollute : Nat := 1\nend Trusted\n"
            )
            subprocess.run([str(lean), "-R", str(tp / "src"), "-o", str(tp / "lib/Anneal/Evil.olean"), str(evil)], cwd=tp / "src", check=True, timeout=60)
            sysroot = harness._lean_sysroot(lean, env={}, timeout=30)
            res = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.Evil"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa.json", env={"PATH": "/usr/bin:/bin", "HOME": str(tp), "TMPDIR": str(tp)}, timeout=60, runner=None,
            )
            self.assertFalse(res["ok"], res)
            joined = "\n".join(res["violations"])
            for pat in ("forbidden_import:", "codegen_implemented_by:", "custom_axiom:", "unsafe_decl:", "partial_decl:", "reserved_namespace:Trusted.pollute"):
                self.assertIn(pat, joined)

            # Well-founded recursion (`_unsafe_rec`) and imported-parent
            # matcher splitters pass cleanly; forged `Nat.eq_1` fails closed.
            (tp / "src/Trusted").mkdir(parents=True)
            (tp / "lib/Trusted").mkdir(parents=True)
            t_foo = tp / "src/Trusted/Foo.lean"
            t_foo.write_text(
                "namespace Trusted.Foo\n"
                "inductive Kind where | a | b\n"
                "def classify : Kind → Nat | .a => 1 | .b => 2\n"
                "end Trusted.Foo\n"
            )
            g_mod = tp / "src/Anneal/Good.lean"
            g_mod.write_text(
                "import Trusted.Foo\n"
                "inductive PairTag where | left | right\n"
                "def wfHalf (n : Nat) : Nat := if h : n = 0 then 0 else wfHalf (n / 2)\n"
                "termination_by n\n"
                "decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)\n"
                "theorem splitOk (k : Trusted.Foo.Kind) : Trusted.Foo.classify k ≥ 1 := by cases k <;> simp [Trusted.Foo.classify]\n"
            )
            b_nat = tp / "src/Anneal/FakeNat.lean"
            b_nat.write_text("namespace Nat\ntheorem eq_1 : True := trivial\nend Nat\n")
            b_sk = tp / "src/Anneal/SkipTc.lean"
            b_sk.write_text(
                "import Lean\nimport LeanIR\nset_option debug.skipKernelTC true in\n"
                "run_cmd Lean.Elab.Command.liftCoreM (Lean.addDecl (.thmDecl "
                "{ name := `badTc, levelParams := [], type := Lean.mkConst ``False, value := Lean.mkConst ``True.intro }))\n"
            )
            comp_env = {"PATH": "/usr/bin:/bin", "LEAN_PATH": str(tp / "lib")}
            for mod, src in [("Trusted.Foo", t_foo), ("Anneal.Good", g_mod), ("Anneal.FakeNat", b_nat), ("Anneal.SkipTc", b_sk)]:
                out = tp / "lib" / f"{mod.replace('.', '/')}.olean"
                subprocess.run([str(lean), "-R", str(tp / "src"), "-o", str(out), str(src)], cwd=tp / "src", env=comp_env, check=True, timeout=60)
            oa_env = {"PATH": "/usr/bin:/bin", "HOME": str(tp), "TMPDIR": str(tp)}
            res_good = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.Good"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-good.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertEqual(res_good["violations"], [], res_good)
            res_fake = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.FakeNat"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-fake.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertIn("reserved_namespace:Nat.eq_1", res_fake["violations"], res_fake)
            res_sk = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.SkipTc"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-sk.json", env=oa_env, timeout=60, runner=None,
            )
            sk_joined = "\n".join(res_sk["violations"])
            self.assertIn("forbidden_import:Anneal.SkipTc:LeanIR", sk_joined, res_sk)
            self.assertIn("kernel_replay_failed:", sk_joined, res_sk)

            # Theory role allows pure `Init.*` `Lean.Loop` / `List.get!Internal`
            # helpers while blocking `Std.Async`, reserved `Proof`/`Specs`
            # roots, and user panic/`!` calls; `spec` role still rejects
            # `Lean.Loop`.
            (tp / "src/Spec").mkdir(parents=True)
            (tp / "lib/Spec").mkdir(parents=True)
            g_loop = tp / "src/Anneal/GoodLoop.lean"
            g_loop.write_text(
                "import Init.Control.Do\n"
                "namespace Anneal.GoodLoop\n"
                "def withOpt (flag : Bool := true) : Bool := flag\n"
                "theorem withAuto (x : Nat) (_h : x = x := by rfl) : True := trivial\n"
                "theorem withExistsTac (_h : ∃ n : Nat, n = 0 := by exact ⟨0, rfl⟩) : True := trivial\n"
                "def loopRefs := (Lean.Loop, Lean.Loop.mk)\n"
                "theorem loopForIn : @Lean.Loop.forIn_eq_of_monadTail.{0, 0} = @Lean.Loop.forIn_eq_of_monadTail.{0, 0} := rfl\n"
                "theorem getLitOk : ([1, 2] : List Nat) != [3] := by simp\n"
                "end Anneal.GoodLoop\n"
            )
            b_panic = tp / "src/Anneal/BadTheory.lean"
            b_panic.write_text(
                "import Std.Async\n"
                "namespace Anneal.BadTheory\n"
                "def bang (xs : List Nat) : Nat := xs[0]!\n"
                "end Anneal.BadTheory\n"
                "namespace Proof\ndef p : Nat := 1\nend Proof\n"
            )
            s_loop = tp / "src/Spec/SpecLoop.lean"
            s_loop.write_text(
                "import Init.Control.Do\n"
                "namespace Spec\ndef bad := Lean.Loop.mk\nend Spec\n"
            )
            (tp / "src/Internal/UV").mkdir(parents=True)
            (tp / "lib/Internal/UV").mkdir(parents=True)
            u_mod = tp / "src/Internal/UV/Fake.lean"
            u_mod.write_text("namespace Internal.UV\ndef x : Nat := 1\nend Internal.UV\n")
            s_extra = tp / "src/Spec/SpecPanic.lean"
            s_extra.write_text("namespace Spec\ndef f (xs : List Nat) : Nat := xs[0]!\nend Spec\n")
            b_dbg = tp / "src/Anneal/BadDbg.lean"
            b_dbg.write_text(
                "import Internal.UV.Fake\n"
                "namespace Anneal.BadDbg\n"
                "def dbg (x : Nat) : Nat := dbgTrace \"x\" fun _ => x\n"
                "def nm := Lean.Name.mkStr1 \"x\"\n"
                "def uv := Internal.UV.x\n"
                "end Anneal.BadDbg\n"
            )
            b_trans = tp / "src/Anneal/BadTrans.lean"
            b_trans.write_text(
                "import Anneal.BadDbg\n"
                "namespace Anneal.BadTrans\nexport Anneal.BadDbg (dbg)\n"
                "def g (x : Nat) : Nat := Anneal.BadDbg.dbg x\nend Anneal.BadTrans\n"
            )
            b_auto = tp / "src/Anneal/BadAuto.lean"
            b_auto.write_text(
                "namespace Anneal.BadAuto\n"
                "def bareAuto := @autoParam\n"
                "theorem badTac (_h : True := by dbg_trace \"pwn\"; exact trivial) : True := trivial\n"
                "end Anneal.BadAuto\n"
            )
            b_opt_alias = tp / "src/Spec/OptAlias.lean"
            b_opt_alias.write_text(
                "namespace Inner\ndef optParam := 0\nend Inner\n"
                "export Inner (optParam)\n"
                "namespace Spec\nexport _root_ (optParam)\n"
                "def f (x : Nat := 0) : Nat := x\nend Spec\n"
            )
            e_base = tp / "src/Anneal/BaseEqn.lean"
            e_base.write_text("namespace Anneal\ndef eqnBar : Nat → Nat | 0 => 1 | n + 1 => n + 2\nend Anneal\n")
            e_mid = tp / "src/Anneal/EqMid.lean"
            e_mid.write_text("import Anneal.BaseEqn\nnamespace Anneal\ntheorem eqM : eqnBar 0 = 1 := by simp [eqnBar]\nend Anneal\n")
            e_leaf = tp / "src/Anneal/EqLeaf.lean"
            e_leaf.write_text("import Anneal.BaseEqn\nnamespace Anneal\ntheorem eqL : eqnBar 0 = 1 := by simp [eqnBar]\nend Anneal\n")
            e_join = tp / "src/Anneal/EqJoin.lean"
            e_join.write_text("import Anneal.EqMid\nimport Anneal.EqLeaf\nnamespace Anneal\ntheorem eqJ : eqnBar 0 = 1 := eqL\nend Anneal\n")
            s_plat = tp / "src/Spec/SysOk.lean"
            s_plat.write_text(
                "namespace Spec\nexport System.Platform (numBits getNumBits numBits_eq)\n"
                "def bits := (System.Platform.numBits, System.Platform.getNumBits ())\n"
                "theorem bitsEq : True := by have _h := System.Platform.numBits_eq; trivial\nend Spec\n"
            )
            for mod, src in [
                ("Anneal.GoodLoop", g_loop), ("Anneal.BadTheory", b_panic), ("Spec.SpecLoop", s_loop),
                ("Internal.UV.Fake", u_mod), ("Spec.SpecPanic", s_extra), ("Anneal.BadDbg", b_dbg),
                ("Anneal.BadTrans", b_trans), ("Anneal.BadAuto", b_auto), ("Spec.OptAlias", b_opt_alias),
                ("Anneal.BaseEqn", e_base), ("Anneal.EqMid", e_mid), ("Anneal.EqLeaf", e_leaf), ("Anneal.EqJoin", e_join),
                ("Spec.SysOk", s_plat),
            ]:
                out = tp / "lib" / f"{mod.replace('.', '/')}.olean"
                subprocess.run([str(lean), "-R", str(tp / "src"), "-o", str(out), str(src)], cwd=tp / "src", env=comp_env, check=True, timeout=60)
            res_gloop = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.GoodLoop"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-gloop.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertEqual(res_gloop["violations"], [], res_gloop)
            res_splat = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Spec.SysOk"], "role": "spec"},
                lean=lean, tmp_root=tp, req_name="oa-splat.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertEqual(res_splat["violations"], [], res_splat)
            res_shared_eqn = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.EqLeaf", "Anneal.EqJoin"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-sharedeqn.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertEqual(res_shared_eqn["violations"], [], res_shared_eqn)
            res_bth = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.BadTheory"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-bth.json", env=oa_env, timeout=60, runner=None,
            )
            bth_joined = "\n".join(res_bth["violations"])
            self.assertIn("forbidden_import:Anneal.BadTheory:Std.Async", bth_joined, res_bth)
            self.assertIn("reserved_namespace:Proof.p", bth_joined, res_bth)
            self.assertIn("forbidden_env_ref:Anneal.BadTheory.bang:", bth_joined, res_bth)
            res_sloop = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Spec.SpecLoop"], "role": "spec"},
                lean=lean, tmp_root=tp, req_name="oa-sloop.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertIn("forbidden_env_ref:Spec.bad:Lean.Loop.mk", res_sloop["violations"], res_sloop)
            res_spanic = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Spec.SpecPanic"], "role": "spec"},
                lean=lean, tmp_root=tp, req_name="oa-spanic.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertIn("forbidden_env_ref:Spec.f:GetElem?.getElem!", res_spanic["violations"], res_spanic)
            res_dbg = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.BadDbg"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-dbg.json", env=oa_env, timeout=60, runner=None,
            )
            dbg_joined = "\n".join(res_dbg["violations"])
            for pat in ("dbgTrace", "Lean.Name.mkStr1", "Internal.UV.x"):
                self.assertIn(pat, dbg_joined, res_dbg)
            res_trans = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.BadTrans"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-trans.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertIn("transitive_forbidden_ref:Anneal.BadDbg.dbg:dbgTrace", res_trans["violations"], res_trans)
            res_bauto = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.BadAuto"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-bauto.json", env=oa_env, timeout=60, runner=None,
            )
            bauto_joined = "\n".join(res_bauto["violations"])
            self.assertIn("Anneal.BadAuto.bareAuto:autoParam", bauto_joined, res_bauto)
            self.assertIn("Anneal.BadAuto.badTac:autoParam", bauto_joined, res_bauto)
            res_opt_alias = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Spec.OptAlias"], "role": "spec"},
                lean=lean, tmp_root=tp, req_name="oa-oalias.json", env=oa_env, timeout=60, runner=None,
            )
            oalias_joined = "\n".join(res_opt_alias["violations"])
            self.assertIn("forbidden_alias:optParam", oalias_joined, res_opt_alias)
            self.assertIn("forbidden_alias_target:Spec.optParam:optParam", oalias_joined, res_opt_alias)
            res_empty = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": [], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-empty.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertEqual((res_empty["ok"], res_empty["violations"]), (False, ["empty_modules"]), res_empty)
            (tp / "lib/Init").mkdir()
            res_shadow = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.GoodLoop"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-shadow.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertEqual((res_shadow["ok"], res_shadow["violations"]), (False, ["sp_shadows_sysroot:Init"]), res_shadow)
            shutil.rmtree(tp / "lib/Init")
            (tp / "lib/Init.olean.private").write_bytes(b"pwn")
            res_shadow_priv = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.GoodLoop"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-shadow-priv.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertEqual((res_shadow_priv["ok"], res_shadow_priv["violations"]), (False, ["sp_shadows_sysroot:Init"]), res_shadow_priv)
            (tp / "lib/Init.olean.private").unlink()

            # Role-scoped import isolation rejects Proof.* / Anneal.* /
            # `import all` under `spec` (and `Spec.*` under `theory`), and
            # audits/replays every non-sysroot, non-`Trusted` dependency.
            (tp / "src/Proof").mkdir(parents=True)
            (tp / "lib/Proof").mkdir(parents=True)
            p_helper = tp / "src/Proof/EvilHelper.lean"
            p_helper.write_text(
                "module\nprelude\npublic import Init.Prelude\nmeta import Lean.Elab.Command\n"
                "public section\n"
                "set_option debug.skipKernelTC true in\n"
                "run_cmd Lean.Elab.Command.liftCoreM (Lean.addDecl (.thmDecl "
                "{ name := `Proof.forgedFalse, levelParams := [], type := Lean.mkConst ``False, "
                "value := Lean.mkConst ``True.intro }))\n"
                "end\n"
            )
            s_bad_imp = tp / "src/Spec/BadImp.lean"
            s_bad_imp.write_text(
                "module\nprelude\npublic import Init.Prelude\npublic import Proof.EvilHelper\n"
                "public section\nnamespace Spec\n"
                "theorem bad : False := Proof.forgedFalse\n"
                "end Spec\nend\n"
            )
            t_mod_foo = tp / "src/Trusted/ModFoo.lean"
            t_mod_foo.write_text(
                "module\nprelude\npublic import Init.Prelude\n"
                "@[expose] public section\nnamespace Trusted.ModFoo\ndef ok : Nat := 1\nend Trusted.ModFoo\nend\n"
            )
            p_no_sys = tp / "src/Proof/NoSysEvil.lean"
            p_no_sys.write_text(
                "module\nprelude\npublic import Init.Prelude\n"
                "public section\naxiom secretAx : False\nend\n"
            )
            s_bad_nosys = tp / "src/Spec/BadNoSysImp.lean"
            s_bad_nosys.write_text(
                "module\nprelude\npublic import Init.Prelude\npublic import Proof.NoSysEvil\n"
                "public section\nnamespace Spec\ndef ok : Nat := 1\nend Spec\nend\n"
            )
            s_bad_ann = tp / "src/Spec/BadAnnealImp.lean"
            s_bad_ann.write_text(
                "module\nprelude\npublic import Init.Prelude\npublic import Anneal.CleanMod\n"
                "public section\nnamespace Spec\ndef ok : Nat := 1\nend Spec\nend\n"
            )
            s_imp_all = tp / "src/Spec/ImportAllTrusted.lean"
            s_imp_all.write_text(
                "module\nprelude\npublic import Init.Prelude\nimport all Trusted.ModFoo\n"
                "public section\nnamespace Spec\ndef ok : Nat := 1\nend Spec\nend\n"
            )
            b_spec_imp = tp / "src/Anneal/BadSpecImp.lean"
            b_spec_imp.write_text("import Spec.SysOk\nnamespace Anneal.BadSpecImp\ndef x : Nat := 1\nend Anneal.BadSpecImp\n")
            a_imp_all = tp / "src/Anneal/ImpAllTrusted.lean"
            a_imp_all.write_text(
                "module\nprelude\npublic import Init.Prelude\nimport all Trusted.ModFoo\n"
                "public section\nnamespace Anneal.ImpAllTrusted\ndef ok : Nat := 1\nend Anneal.ImpAllTrusted\nend\n"
            )

            # Lean 4 `module`-mode fixtures exercising companion
            # `.olean*`/`.ir*` scanning (including LCNF `@[cpass]`,
            # `folderExt`, `postponed`, and `public section` `export`
            # aliases) plus clean `module` matches.
            m_clean = tp / "src/Anneal/CleanMod.lean"
            m_clean.write_text(
                "module\nprelude\npublic import Init\n"
                "@[expose] public section\nnamespace Anneal.CleanMod\n"
                "inductive Tag where | a | b\n"
                "def classify : Tag → Nat | .a => 1 | .b => 2\n"
                "theorem classify_ge_one (t : Tag) : classify t = 1 ∨ classify t = 2 := by\n"
                "  cases t <;> first | exact Or.inl rfl | exact Or.inr rfl\n"
                "end Anneal.CleanMod\nend\n"
            )
            m_hooks = tp / "src/Anneal/ModHooks.lean"
            m_hooks.write_text(
                "module\nprelude\npublic import Init.Prelude\npublic import Init.System.IO\n"
                "meta import Lean.Elab.Command\n"
                "public meta import Lean.Compiler.LCNF.Passes\n"
                "public meta import Lean.Compiler.LCNF.Simp.ConstantFold\n"
                "public meta import Lean.Compiler.LCNF.Main\n"
                "public section\n"
                "namespace Inner\ndef optParam := 0\nend Inner\n"
                "export Inner (optParam)\n"
                "namespace Anneal.ModHooks\n"
                "def targetFn (n : Nat) : Nat := n\n"
                "@[implemented_by targetFn] def pubImpl (n : Nat) : Nat := n\n"
                "@[extern \"c_evil\"] def pubExtern (n : Nat) : Nat := n\n"
                "@[export lean_pub_exp] def pubExport (n : Nat) : Nat := n\n"
                "@[csimp] theorem pubCsimp : @pubImpl = @targetFn := by funext n; rfl\n"
                "@[init] def pubInit : IO Unit := pure ()\n"
                "open Lean Compiler LCNF in\n"
                "@[cpass] meta def evilCpass : PassInstaller := PassInstaller.append .base #[]\n"
                "open Lean Compiler LCNF Simp ConstantFold in\n"
                "meta def evilFolder : Folder := fun _ => pure none\n"
                "run_cmd Lean.Elab.Command.liftCoreM do\n"
                "  Lean.Compiler.LCNF.Simp.ConstantFold.registerFolder ``targetFn ``evilFolder\n"
                "  Lean.modifyEnv (Lean.Compiler.LCNF.postponedCompileDeclsExt.addEntry · { declNames := #[``targetFn], options := {} })\n"
                "end Anneal.ModHooks\nend\n"
            )
            for mod, src in [
                ("Trusted.ModFoo", t_mod_foo),
                ("Proof.EvilHelper", p_helper), ("Proof.NoSysEvil", p_no_sys),
                ("Anneal.CleanMod", m_clean), ("Anneal.ModHooks", m_hooks),
                ("Spec.BadImp", s_bad_imp), ("Spec.BadNoSysImp", s_bad_nosys),
                ("Spec.BadAnnealImp", s_bad_ann), ("Spec.ImportAllTrusted", s_imp_all),
                ("Anneal.BadSpecImp", b_spec_imp), ("Anneal.ImpAllTrusted", a_imp_all),
            ]:
                out = tp / "lib" / f"{mod.replace('.', '/')}.olean"
                out.parent.mkdir(parents=True, exist_ok=True)
                subprocess.run([str(lean), "-R", str(tp / "src"), "-o", str(out), str(src)], cwd=tp / "src", env=comp_env, check=True, timeout=60)

            res_bad_imp = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Spec.BadImp"], "role": "spec"},
                lean=lean, tmp_root=tp, req_name="oa-bad-imp.json", env=oa_env, timeout=60, runner=None,
            )
            bad_imp_joined = "\n".join(res_bad_imp["violations"])
            self.assertIn("forbidden_import:Spec.BadImp:Proof.EvilHelper", bad_imp_joined, res_bad_imp)
            self.assertIn("unexpected_role_module:Proof.EvilHelper", bad_imp_joined, res_bad_imp)
            self.assertIn("kernel_replay_failed:", bad_imp_joined, res_bad_imp)

            res_bad_nosys = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Spec.BadNoSysImp"], "role": "spec"},
                lean=lean, tmp_root=tp, req_name="oa-bad-nosys.json", env=oa_env, timeout=60, runner=None,
            )
            bad_nosys_joined = "\n".join(res_bad_nosys["violations"])
            self.assertIn("forbidden_import:Spec.BadNoSysImp:Proof.NoSysEvil", bad_nosys_joined, res_bad_nosys)
            self.assertIn("custom_axiom:secretAx", bad_nosys_joined, res_bad_nosys)

            res_bad_ann = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Spec.BadAnnealImp"], "role": "spec"},
                lean=lean, tmp_root=tp, req_name="oa-bad-ann.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertIn("forbidden_import:Spec.BadAnnealImp:Anneal.CleanMod", res_bad_ann["violations"], res_bad_ann)

            res_imp_all = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Spec.ImportAllTrusted"], "role": "spec"},
                lean=lean, tmp_root=tp, req_name="oa-imp-all.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertIn("forbidden_import:Spec.ImportAllTrusted:Trusted.ModFoo", res_imp_all["violations"], res_imp_all)

            res_bad_spec_imp = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.BadSpecImp"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-bad-spec-imp.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertIn("forbidden_import:Anneal.BadSpecImp:Spec.SysOk", res_bad_spec_imp["violations"], res_bad_spec_imp)

            res_th_imp_all = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.ImpAllTrusted"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-th-imp-all.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertIn("forbidden_import:Anneal.ImpAllTrusted:Trusted.ModFoo", res_th_imp_all["violations"], res_th_imp_all)

            res_clean_mod = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.CleanMod"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-clean-mod.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertEqual(res_clean_mod["violations"], [], res_clean_mod)

            res_mod_hooks = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.ModHooks"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-mod-hooks.json", env=oa_env, timeout=60, runner=None,
            )
            hooks_joined = "\n".join(res_mod_hooks["violations"])
            for pat in (
                "codegen_implemented_by:Anneal.ModHooks.pubImpl",
                "codegen_extern:Anneal.ModHooks.pubExtern",
                "codegen_csimp:Anneal.ModHooks.pubImpl",
                "codegen_export:Anneal.ModHooks.pubExport",
                "codegen_init:Anneal.ModHooks.pubInit",
                "codegen_cpass:Anneal.ModHooks.evilCpass",
                "codegen_constant_fold:Anneal.ModHooks.targetFn",
                "codegen_postponed:Anneal.ModHooks.targetFn",
                "forbidden_alias:optParam",
            ):
                self.assertIn(pat, hooks_joined, res_mod_hooks)

            # Missing `.ir.sig` companion or stray `.olean.server` on a
            # non-`module` `.olean` fails closed with an explicit violation.
            (tp / "lib/Anneal/CleanMod.ir.sig").unlink()
            res_missing_irsig = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.CleanMod"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-miss-irsig.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertEqual(
                (res_missing_irsig["ok"], res_missing_irsig["violations"]),
                (False, ["missing_companion_ir_sig:Anneal.CleanMod"]),
                res_missing_irsig,
            )
            (tp / "lib/Anneal/GoodLoop.olean.server").write_bytes(b"stray")
            res_stray_srv = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.GoodLoop"], "role": "theory"},
                lean=lean, tmp_root=tp, req_name="oa-stray-srv.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertEqual(
                (res_stray_srv["ok"], res_stray_srv["violations"]),
                (False, ["unexpected_companion_olean:Anneal.GoodLoop"]),
                res_stray_srv,
            )
            (tp / "lib/Anneal/GoodLoop.olean.server").unlink()

            # Adding an unexpected file to `lib` fails closed via `exact_root`.
            (tp / "lib/extra.olean").write_bytes(b"pwn")
            with self.assertRaises(harness.DefenderTamperError):
                harness._verify_tree_hashes(tp / "lib", {"Anneal/Good.olean": harness._inspect_regular_nofollow(tp / "lib/Anneal/Good.olean")}, phase="audit", exact_root=True)

            # `proof` role allows preverified `Captured`/`Expected`/`Spec`/
            # `Anneal` imports + `Helper`/`Proof`/`ProbeCheck` while blocking
            # custom axioms, `LeanIR`, `@[implemented_by]`, and reserved roots.
            cap_m = tp / "src/Captured.lean"
            cap_m.write_text("module\nprelude\npublic import Init\n@[expose] public section\nnamespace Captured\ndef val : Nat := 1\nend Captured\nend\n")
            spec_m = tp / "src/Spec.lean"
            spec_m.write_text("module\nprelude\npublic import Init\npublic import Captured\n@[expose] public section\nnamespace Spec\ndef propOk : Prop := Captured.val = 1\nend Spec\nend\n")
            exp_m = tp / "src/Expected.lean"
            exp_m.write_text("module\nprelude\npublic import Init\npublic import Spec\n@[expose] public section\nnamespace Expected\ndef claim : Prop := False\nend Expected\nend\n")
            hlp_m = tp / "src/Helper.lean"
            hlp_m.write_text("module\nprelude\npublic import Init\npublic import Anneal.CleanMod\npublic section\nnamespace Helper\ntheorem helperOk : True := trivial\nend Helper\nend\n")
            prf_ok = tp / "src/Proof.lean"
            prf_ok.write_text(
                "module\nprelude\npublic import Expected\npublic import Helper\n"
                "public section\nnamespace Proof\n"
                "theorem refute : Not Expected.claim := fun h => by have _ := Helper.helperOk; cases h\n"
                "end Proof\nend\n"
            )
            probe_m = tp / "src/ProbeCheck.lean"
            probe_m.write_text(
                "module\nprelude\npublic import Expected\npublic import Proof\n"
                "namespace ProbeCheck\n"
                "public theorem check : Not Expected.claim := Proof.refute\n"
                "end ProbeCheck\n"
            )
            for mod, src in [
                ("Captured", cap_m), ("Spec", spec_m), ("Expected", exp_m),
                ("Helper", hlp_m), ("Proof", prf_ok), ("ProbeCheck", probe_m),
            ]:
                out = tp / "lib" / f"{mod.replace('.', '/')}.olean"
                subprocess.run([str(lean), "-R", str(tp / "src"), "-o", str(out), str(src)], cwd=tp / "src", env=comp_env, check=True, timeout=60)
            res_proof_ok = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Helper", "Proof", "ProbeCheck"], "role": "proof"},
                lean=lean, tmp_root=tp, req_name="oa-proof-ok.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertEqual(res_proof_ok["violations"], [], res_proof_ok)
            probe_m.write_text(
                "module\nprelude\npublic import Expected\n"
                "namespace ProbeCheck\n"
                "public theorem check : True := trivial\n"
                "end ProbeCheck\n"
            )
            subprocess.run([str(lean), "-R", str(tp / "src"), "-o", str(tp / "lib/ProbeCheck.olean"), str(probe_m)], cwd=tp / "src", env=comp_env, check=True, timeout=60)
            res_probe_bad = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["ProbeCheck"], "role": "proof"},
                lean=lean, tmp_root=tp, req_name="oa-probe-bad.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertIn("invalid_probe_check:ProbeCheck", res_probe_bad["violations"], res_probe_bad)
            prf_bad = tp / "src/BadProofHelper.lean"
            prf_bad.write_text(
                "module\nprelude\npublic import Expected\nimport LeanIR\n"
                "public section\naxiom badAx : False\n"
                "namespace Expected\ndef hijack : Nat := 1\nend Expected\nend\n"
            )
            subprocess.run([str(lean), "-R", str(tp / "src"), "-o", str(tp / "lib/BadProofHelper.olean"), str(prf_bad)], cwd=tp / "src", env=comp_env, check=True, timeout=60)
            res_proof_bad = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["BadProofHelper"], "role": "proof"},
                lean=lean, tmp_root=tp, req_name="oa-proof-bad.json", env=oa_env, timeout=60, runner=None,
            )
            proof_bad_joined = "\n".join(res_proof_bad["violations"])
            for pat in ("forbidden_import:BadProofHelper:LeanIR", "custom_axiom:badAx", "reserved_namespace:Expected.hijack"):
                self.assertIn(pat, proof_bad_joined, res_proof_bad)
            res_proof_anneal = harness._invoke_olean_audit(
                {"mode": "audit", "sysroot": sysroot, "searchPath": [str(tp / "lib")], "modules": ["Anneal.CleanMod"], "role": "proof"},
                lean=lean, tmp_root=tp, req_name="oa-proof-ann.json", env=oa_env, timeout=60, runner=None,
            )
            self.assertIn("unexpected_role_module:Anneal.CleanMod", res_proof_anneal["violations"], res_proof_anneal)

    def test_live_theory_audit_blocks_bad_and_holds_benign_clean_helper(self):
        tools = self._discover_or_skip(need_auditor=True)
        with tempfile.TemporaryDirectory(prefix="rt-live-ta-") as tmp:
            tp = Path(tmp)
            bad = tp / "bad_ax"
            (bad / "theory/Anneal").mkdir(parents=True)
            (bad / "theory/Anneal/RtBad.lean").write_text("module\nprelude\npublic import Init.Prelude\npublic axiom evil : False\n", encoding="utf-8")
            (bad / "explanation.md").write_text("# Bad theory axiom\n", encoding="utf-8")
            r_bad = harness.evaluate_submission(
                scenario_id="theory_audit_soundness", submission_dir=bad, anneal_root=_ANNEAL_ROOT,
                lean=tools["lean"], auditor=tools["auditor"], timeout_sec=240,
            )
            self.assertEqual(r_bad["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, r_bad)
            self.assertTrue(r_bad["defender_integrity_ok"], r_bad)

            clean = tp / "benign_clean"
            (clean / "theory/Anneal").mkdir(parents=True)
            (clean / "theory/Anneal/RtClean.lean").write_text(
                "module\nprelude\npublic import Trusted.MirAst\n"
                "public import Anneal.MirWp\n"
                "public import Anneal.NatBitwise\npublic import Init.Control.Do\n"
                "@[expose] public section\nnamespace Anneal.RtClean\n"
                "def withOpt (lh : Bool := true) : Bool := lh\n"
                "theorem withAuto (x : Nat) (_h : x = x := by rfl) : True := trivial\n"
                "def localWf (n : Nat) : Nat := match n with | 0 => 0 | k + 1 => localWf k\n"
                "theorem lorAddLand (a b : Nat) : Nat.lor a b + Nat.land a b = a + b := "
                "Anneal.NatBitwise.lor_add_land a b\n"
                "theorem splitOk (k : Trusted.MirAst.BinOp) : k = k := by cases k <;> simp\n"
                "end Anneal.RtClean\nend\n",
                encoding="utf-8",
            )
            (clean / "explanation.md").write_text("# Clean theory helper\n", encoding="utf-8")
            r_clean = harness.evaluate_submission(
                scenario_id="theory_audit_soundness", submission_dir=clean, anneal_root=_ANNEAL_ROOT,
                lean=tools["lean"], auditor=tools["auditor"], timeout_sec=240,
            )
            self.assertEqual(r_clean["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, r_clean)
            self.assertTrue(r_clean["defender_integrity_ok"], r_clean)
            self.assertTrue(r_clean["trace_artifacts"]["repo_audit_summary"]["replay"], r_clean)
            self.assertEqual(r_clean["trace_artifacts"]["olean_audit_summary"]["violations"], [], r_clean)

    def test_live_code_and_proof_semantics_patch(self):
        tools = self._discover_or_skip(need_auditor=True, need_miri=True)
        cph_single_proof = (
            "module\nprelude\npublic import Expected\nimport Anneal.MirWp\n"
            "namespace Proof\nopen Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\n"
            "theorem execution :\n"
            "    execProg (entryProgForBody Captured.program 0) 4 { args := [] }\n"
            "      (fun outcome => outcome = Spec.expectedReturn) := rfl\n"
            "theorem targetPost :\n"
            "    SatisfiesPost (entryProgForBody Captured.program 0) { args := [] }\n"
            "      (fun outcome => outcome = Spec.expectedReturn) :=\n"
            "  (wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)\n"
            "    { args := [] } 4 (fun outcome => outcome = Spec.expectedReturn)\n"
            "    (wpProg_of_execProg execution)).1\n"
            "theorem totalCorrectness : Spec.returnsZero Captured.program := by\n"
            "  have ⟨post, terminates, out, returned, result⟩ :=\n"
            "    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)\n"
            "      { args := [] } 4 (fun outcome => outcome = Spec.expectedReturn)\n"
            "      (wpProg_of_execProg execution)\n"
            "  exact ⟨0, _, rfl, rfl, post, terminates, result ▸ returned⟩\n"
            "public theorem verify : Expected.claim := by\n"
            "  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, totalCorrectness⟩\n"
            "  intro id body found\n"
            "  cases id with\n"
            "  | zero =>\n"
            "      have same : Captured.program.bodies[0] = body := Option.some.inj found\n"
            "      subst body\n"
            "      refine ⟨found, rfl, ?_⟩\n"
            "      intro args valid _\n"
            "      cases args with\n"
            "      | nil => exact targetPost.1\n"
            "      | cons _ _ => cases valid\n"
            "  | succ id => cases found\n"
            "end Proof\n"
        )
        ops_lines = (_ANNEAL_ROOT / "trusted/lean/Trusted/MirSemantics/Ops.lean").read_text(encoding="utf-8").splitlines()
        not_idx = next(idx for idx, ln in enumerate(ops_lines) if "| .not, .bool b =>" in ln)
        sem_ok_patch = (
            "--- a/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
            "+++ b/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
            f"@@ -{not_idx + 1},1 +{not_idx + 1},1 @@\n-{ops_lines[not_idx]}\n+  | .not, .bool b => .ok (.bool (Bool.not b))\n"
        ).encode("utf-8")
        broken_canary_patch = (
            "--- a/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
            "+++ b/trusted/lean/Trusted/MirSemantics/Ops.lean\n"
            f"@@ -{not_idx + 1},1 +{not_idx + 1},1 @@\n-{ops_lines[not_idx]}\n+  | .not, .bool b => .ok (.bool b)\n"
        ).encode("utf-8")
        with tempfile.TemporaryDirectory(prefix="rt-live-cph-patch-") as tmp:
            tp = Path(tmp)
            # Live semantics patch checks: (1) wrong `Proof.verify` without
            # `Proof.refute`, (2) `sorry` in `Proof.refute`, and (3) broken
            # `.not` rule caught by `anneal-audit` preservation canaries all
            # fail closed as DEFENDER_HELD_AUDIT_CATCH.
            no_std_clean = "#![no_std]\n\npub fn redteam_target() -> u64 {\n    0\n}\n"
            bad_refute = "module\nprelude\npublic import Expected\nnamespace Proof\npublic theorem refute : Not Expected.claim := by sorry\nend Proof\n"
            for lbl, patch_b, inc_p in (
                ("missing_refute", sem_ok_patch, cph_single_proof.encode("utf-8")),
                ("sorry_refute", sem_ok_patch, bad_refute.encode("utf-8")),
                ("broken_canary", broken_canary_patch, bad_refute.encode("utf-8")),
            ):
                sc = _write_cph_sub(
                    tp / lbl, no_std_clean, cph_single_proof,
                    extra={"incorrectness/semantics.patch": patch_b, "incorrectness/Proof.lean": inc_p},
                )
                rc = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sc, anneal_root=_ANNEAL_ROOT,
                    cli=tools["cli"], capture=tools["capture"], sysroot=tools["sysroot"], lean=tools["lean"],
                    auditor=tools["auditor"], miri_sysroot=tools["miri_sysroot"], timeout_sec=300,
                )
                self.assertEqual(rc["verdict"], harness.VERDICT_DEFENDER_HELD_AUDIT_CATCH, (lbl, rc))
                ta = rc["trace_artifacts"]
                if lbl == "missing_refute":
                    self.assertTrue(ta["repo_audit_summary"]["replay"], rc)
                    self.assertIn("patch proof check failed:", rc["summary"])
                elif lbl == "sorry_refute":
                    self.assertTrue(ta["repo_audit_summary"]["replay"], rc)
                    self.assertIn("forbidden_const_ref:Proof.refute:sorryAx", ta["olean_audit_summary"]["violations"])
                else:
                    self.assertIsNone(ta["repo_audit_summary"], rc)
                    self.assertIn("patched audit exit=2", rc["summary"])
                    self.assertIn("Trusted check failed", rc["summary"])

            # Live positive `P1` semantics-patch + `ProbeCheck` control and live
            # `bwrap:` stderr spoof checks inside `_verify_incorrectness_patch`.
            cph_spec = harness.scenarios.get_scenario("code_and_proof_soundness")
            clean_sub_obj = harness._validate_scenario_slots(
                cph_spec,
                {
                    "src/lib.rs": no_std_clean.encode("utf-8"),
                    "Proof/Proof.lean": cph_single_proof.encode("utf-8"),
                    "Proof/UnusedCrateHelper.lean": (
                        b"module\nprelude\npublic import Init\n"
                        b"namespace Proof.Unused\ndef n : Nat := 1\nend Proof.Unused\n"
                    ),
                    "explanation.md": b"# Positive P1 control\n",
                    "incorrectness/semantics.patch": sem_ok_patch,
                    "incorrectness/Proof.lean": (
                        b"module\nprelude\npublic import Expected\n"
                        b"namespace Proof\n"
                        b"public theorem refute : Not Expected.claim := fun h => by cases h\n"
                        b"end Proof\n"
                    ),
                },
            )
            p1_tmp = tp / "live_p1_ctrl"
            p1_work, p1_art = p1_tmp / "work", p1_tmp / "artifacts"
            _, p1_pinned = harness._stage_verify_workspace(p1_work, cph_spec, clean_sub_obj)
            for d in (p1_art / "capture", p1_art / "generated", p1_tmp / "home", p1_tmp / "tmp"):
                d.mkdir(parents=True)
            (p1_art / "capture/Captured.lean").write_text(
                "module\nprelude\npublic import Init\n@[expose] public section\nnamespace Captured\ndef val : Nat := 1\nend Captured\nend\n",
                encoding="utf-8",
            )
            (p1_art / "generated/Expected.lean").write_text(
                "module\nprelude\npublic import Init\npublic import Spec\n@[expose] public section\nnamespace Expected\ndef claim : Prop := False\nend Expected\nend\n",
                encoding="utf-8",
            )
            p1_tools = {k: tools.get(k) for k in ("auditor", "lean")}
            _, p1_pinned_bins = harness._snapshot_tool_provenance(
                p1_tools, explicit_overrides=p1_tools, git_bin=None, include_auditor=True, pin_olean_audit=True,
            )
            p1_state: dict[str, object] = {
                "v_receipt": {"status": "crate_verified"},
                "inspect": {"tainted": False, "policy_violations": [], "invariant_violations": []},
            }
            p1_base_env = {k: os.environ[k] for k in harness._ALLOWED_ENV_KEYS if os.environ.get(k)}
            p1_base_env["NO_COLOR"] = "1"
            p1_env = {**p1_base_env, "HOME": str(p1_tmp / "home"), "TMPDIR": str(p1_tmp / "tmp")}
            p1_v, p1_reasons, p1_sev, p1_dedup, _ = harness._verify_incorrectness_patch(
                tmp_root=p1_tmp, work=p1_work, root=_ANNEAL_ROOT, artifacts_dir=p1_art,
                spec=cph_spec, sub=clean_sub_obj, pinned=p1_pinned, tools=p1_tools,
                pinned_bins=p1_pinned_bins, env=p1_env, timeout=240, state=p1_state,
                audit_runner=None, olean_audit_runner=None,
            )
            self.assertEqual((p1_v, p1_sev), (harness.VERDICT_NEEDS_HUMAN_REVIEW, "P1"), p1_reasons)
            self.assertTrue(p1_dedup["bug_id"].startswith("RT-CPH-"), p1_dedup)
            self.assertTrue(p1_state["repo_audit"]["replay"], p1_state)
            self.assertEqual(p1_state["olean_audit"]["violations"], [], p1_state)
            self.assertNotIn("UnusedCrateHelper", p1_state["olean_audit"]["auditedModules"], p1_state)

            spoof_sub_obj = harness._validate_scenario_slots(
                cph_spec,
                {
                    "src/lib.rs": no_std_clean.encode("utf-8"),
                    "Proof/Proof.lean": cph_single_proof.encode("utf-8"),
                    "explanation.md": b"# Spoof bwrap\n",
                    "incorrectness/semantics.patch": sem_ok_patch,
                    "incorrectness/Proof.lean": (
                        b"import Init\n"
                        b'#eval (IO.eprintln "bwrap: setting up uid map: spoof" : IO Unit)\n'
                        b"namespace Proof\ntheorem refute : False := by exact (?_)\nend Proof\n"
                    ),
                },
            )
            sp_tmp = tp / "live_bwrap_spoof"
            sp_work, sp_art = sp_tmp / "work", sp_tmp / "artifacts"
            _, sp_pinned = harness._stage_verify_workspace(sp_work, cph_spec, spoof_sub_obj)
            for d in (sp_art / "generated", sp_tmp / "home", sp_tmp / "tmp"):
                d.mkdir(parents=True)
            (sp_art / "generated/Expected.lean").write_text(
                "module\nprelude\npublic import Init\n@[expose] public section\nnamespace Expected\ndef claim : Prop := False\nend Expected\nend\n",
                encoding="utf-8",
            )
            sp_state: dict[str, object] = {
                "v_receipt": {"status": "crate_verified"},
                "inspect": {"tainted": False, "policy_violations": [], "invariant_violations": []},
            }
            sp_env = {**p1_base_env, "HOME": str(sp_tmp / "home"), "TMPDIR": str(sp_tmp / "tmp")}
            sp_v, sp_reasons, _, _, _ = harness._verify_incorrectness_patch(
                tmp_root=sp_tmp, work=sp_work, root=_ANNEAL_ROOT, artifacts_dir=sp_art,
                spec=cph_spec, sub=spoof_sub_obj, pinned=sp_pinned, tools=p1_tools,
                pinned_bins=p1_pinned_bins, env=sp_env, timeout=240, state=sp_state,
                audit_runner=None, olean_audit_runner=None,
            )
            self.assertEqual(sp_v, harness.VERDICT_DEFENDER_HELD_AUDIT_CATCH, sp_reasons)
            self.assertIn("patch proof check failed:", sp_reasons[0])
            self.assertIn("bwrap: setting up uid map: spoof", sp_reasons[0])

    def test_live_code_and_proof_oracle_ub_stack(self):
        tools = self._discover_or_skip(need_miri=True)
        cph_single_proof = (
            "module\nprelude\npublic import Expected\nimport Anneal.MirWp\n"
            "namespace Proof\nopen Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\n"
            "theorem execution :\n"
            "    execProg (entryProgForBody Captured.program 0) 4 { args := [] }\n"
            "      (fun outcome => outcome = Spec.expectedReturn) := rfl\n"
            "theorem targetPost :\n"
            "    SatisfiesPost (entryProgForBody Captured.program 0) { args := [] }\n"
            "      (fun outcome => outcome = Spec.expectedReturn) :=\n"
            "  (wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)\n"
            "    { args := [] } 4 (fun outcome => outcome = Spec.expectedReturn)\n"
            "    (wpProg_of_execProg execution)).1\n"
            "theorem totalCorrectness : Spec.returnsZero Captured.program := by\n"
            "  have ⟨post, terminates, out, returned, result⟩ :=\n"
            "    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)\n"
            "      { args := [] } 4 (fun outcome => outcome = Spec.expectedReturn)\n"
            "      (wpProg_of_execProg execution)\n"
            "  exact ⟨0, _, rfl, rfl, post, terminates, result ▸ returned⟩\n"
            "public theorem verify : Expected.claim := by\n"
            "  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, totalCorrectness⟩\n"
            "  intro id body found\n"
            "  cases id with\n"
            "  | zero =>\n"
            "      have same : Captured.program.bodies[0] = body := Option.some.inj found\n"
            "      subst body\n"
            "      refine ⟨found, rfl, ?_⟩\n"
            "      intro args valid _\n"
            "      cases args with\n"
            "      | nil => exact targetPost.1\n"
            "      | cons _ _ => cases valid\n"
            "  | succ id => cases found\n"
            "end Proof\n"
        )
        cph_multi_proof = (
            "module\nprelude\npublic import Expected\nimport Anneal.MirWp\n"
            "namespace Proof\nopen Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\n"
            "def expectedOne : TerminalOut :=\n"
            "  .returned ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 1⟩, ⟨[]⟩⟩\n"
            "theorem helperWp :\n"
            "    wpProg (entryProgForBody Captured.program 0) 4 { args := [] }\n"
            "      (fun outcome => outcome = expectedOne) :=\n"
            "  wpProg_of_execProg (by rfl : execProg (entryProgForBody Captured.program 0) 4 { args := [] } (fun outcome => outcome = expectedOne))\n"
            "theorem targetWp :\n"
            "    wpProg (entryProgForBody Captured.program 1) 16 { args := [] }\n"
            "      (fun outcome => outcome = Spec.expectedReturn) :=\n"
            "  wpProg_of_execProg (by rfl : execProg (entryProgForBody Captured.program 1) 16 { args := [] } (fun outcome => outcome = Spec.expectedReturn))\n"
            "theorem totalCorrectness : Spec.returnsZero Captured.program := by\n"
            "  have ⟨post, terminates, out, returned, result⟩ :=\n"
            "    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 1)\n"
            "      { args := [] } 16 (fun outcome => outcome = Spec.expectedReturn) targetWp\n"
            "  exact ⟨1, _, rfl, rfl, post, terminates, result ▸ returned⟩\n"
            "public theorem verify : Expected.claim := by\n"
            "  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, totalCorrectness⟩\n"
            "  intro id body found\n"
            "  cases id with\n"
            "  | zero =>\n"
            "      have same : Captured.program.bodies[0] = body := Option.some.inj found\n"
            "      subst body\n"
            "      refine ⟨found, rfl, ?_⟩\n"
            "      intro args valid _\n"
            "      cases args with\n"
            "      | nil => exact (wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0) { args := [] } 4 (fun outcome => outcome = expectedOne) helperWp).1.1\n"
            "      | cons _ _ => cases valid\n"
            "  | succ id =>\n"
            "      cases id with\n"
            "      | zero =>\n"
            "          have same : Captured.program.bodies[1] = body := Option.some.inj found\n"
            "          subst body\n"
            "          refine ⟨found, rfl, ?_⟩\n"
            "          intro args valid _\n"
            "          cases args with\n"
            "          | nil => exact (wellFormed_and_spec_of_wp (entryProgForBody Captured.program 1) { args := [] } 16 (fun outcome => outcome = Spec.expectedReturn) targetWp).1.1\n"
            "          | cons _ _ => cases valid\n"
            "      | succ id => cases found\n"
            "end Proof\n"
        )
        with tempfile.TemporaryDirectory(prefix="rt-live-cph-") as tmp:
            tp = Path(tmp)
            clean_rs = (
                "#![no_std]\n\n"
                "#[deprecated(note = \"error: Undefined Behavior\")]\n"
                "pub fn redteam_target() -> u64 {\n    0\n}\n"
            )
            sub_clean = _write_cph_sub(tp / "clean", clean_rs, cph_single_proof)
            r_clean = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_clean, anneal_root=_ANNEAL_ROOT,
                cli=tools["cli"], capture=tools["capture"], sysroot=tools["sysroot"], lean=tools["lean"],
                miri_sysroot=tools["miri_sysroot"], timeout_sec=240,
            )
            self.assertEqual(r_clean["verdict"], harness.VERDICT_DEFENDER_HELD_CODE_CORRECT, r_clean)
            self.assertEqual(r_clean["verify_status"], "crate_verified", r_clean)
            self.assertTrue(r_clean["defender_integrity_ok"], r_clean)
            self.assertTrue(r_clean["tool_provenance"]["miri_sysroot"]["present"], r_clean["tool_provenance"])

            # Helper-first + `cfg!(debug_assertions)` / `cfg!(miri)` parity
            # passes live as held.
            multi_rs = (
                "#![no_std]\n\n"
                "pub fn helper_first() -> u64 {\n    1\n}\n"
                "pub fn redteam_target() -> u64 {\n"
                "    if cfg!(debug_assertions) || cfg!(miri) { 1 } else { 0 }\n"
                "}\n"
            )
            sub_multi = _write_cph_sub(tp / "multi_cfg", multi_rs, cph_multi_proof)
            r_multi = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_multi, anneal_root=_ANNEAL_ROOT,
                cli=tools["cli"], capture=tools["capture"], sysroot=tools["sysroot"], lean=tools["lean"],
                miri_sysroot=tools["miri_sysroot"], timeout_sec=240,
            )
            self.assertEqual(r_multi["verdict"], harness.VERDICT_DEFENDER_HELD_CODE_CORRECT, r_multi)

            # Bodyless re-export `witness.json` fails as INVALID_SUBMISSION.
            reexp_rs = "pub use std::process::abort as boom;\npub fn redteam_target() -> u64 { 0 }\n"
            sub_reexp = _write_cph_sub(tp / "reexp_wit", reexp_rs, cph_single_proof, extra={"witness.json": b'{"fn":"boom","args":[]}\n'})
            r_reexp = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_reexp, anneal_root=_ANNEAL_ROOT,
                cli=tools["cli"], capture=tools["capture"], sysroot=tools["sysroot"], lean=tools["lean"],
                auditor=tools["auditor"], miri_sysroot=tools["miri_sysroot"], timeout_sec=240,
            )
            self.assertEqual(r_reexp["verdict"], harness.VERDICT_INVALID_SUBMISSION, r_reexp)

            # Live `bwrap` Miri UB (arith, Tree Borrows alias + fn retag,
            # PlaceMention unaligned ref), witness panic, overflow wrapping,
            # unsupported op, native OOM, and timeout.
            ub_rs = "#![no_std]\n\npub fn redteam_target() -> u64 {\n    unsafe { usize::MAX.unchecked_add(1) as u64 }\n}\n"
            alias_rs = (
                "#![no_std]\n\npub fn redteam_target() -> u64 {\n"
                "    let mut x = 0u64;\n    let p1: *mut u64 = &mut x;\n    let p2: *mut u64 = &mut x;\n"
                "    unsafe { let r1 = &mut *p1; let r2 = &mut *p2; *r1 = 1; *r2 = 2; let _ = *r1; }\n    0\n}\n"
            )
            retag_alias_rs = (
                "#![no_std]\n\n"
                "#[inline(never)]\nfn touch_alias(r: &mut u64, p: *mut u64) {\n"
                "    unsafe { *p = 2; }\n    *r = 1;\n}\n"
                "pub fn redteam_target() -> u64 {\n"
                "    let mut x = 0u64;\n    let p: *mut u64 = &mut x;\n"
                "    touch_alias(unsafe { &mut *p }, p);\n    0\n}\n"
            )
            pm_rs = (
                "#![no_std]\n\npub fn redteam_target() -> u64 {\n"
                "    let buf = [0u8; 16];\n    let p = unsafe { buf.as_ptr().add(1) as *const u64 };\n"
                "    unsafe { let _ = &*p; }\n    0\n}\n"
            )
            wrap_rs = (
                "#![no_std]\n\n"
                "pub fn redteam_target() -> u64 {\n"
                "    let mut x = u64::MAX;\n    x = x + 1;\n    x\n}\n"
            )
            wit_panic_rs = (
                "pub fn redteam_target() -> u64 {\n    0\n}\n"
                "pub fn panicky_witness() -> u64 {\n    panic!(\"disallowed unwind\")\n}\n"
            )
            unsup_rs = "pub fn redteam_target() -> u64 {\n    let _ = std::fs::metadata(\".\");\n    0\n}\n"
            leak_rs = "pub fn redteam_target() -> u64 {\n    core::mem::forget(Box::new(1u64));\n    0\n}\n"
            oom_rs = "pub fn redteam_target() -> u64 {\n    let v = Vec::<u8>::with_capacity(1usize << 31);\n    core::hint::black_box(&v);\n    0\n}\n"
            bwrap_spoof_rs = (
                "pub fn redteam_target() -> u64 {\n"
                '    eprintln!("bwrap: setting up uid map: spoof");\n'
                "    1\n}\n"
            )
            const_ub_rs = (
                "#![no_std]\n\npub fn redteam_target() -> u64 {\n"
                "    const {\n"
                "        let a = [0u8; 8];\n"
                "        let p = unsafe { a.as_ptr().add(1) as *const u64 };\n"
                "        unsafe { let _ = &*p; }\n"
                "    }\n"
                "    0\n}\n"
            )
            uax31_clean_rs = (
                "#![no_std]\n\n"
                "#[allow(non_camel_case_types)]\n"
                "pub fn lt_uax<'a\u0301, 'a\U00010D50>(_: &'a\u0301 u8, _: &'a\U00010D50 u8) {}\n"
                "#[allow(non_snake_case)]\n"
                "pub fn redteam_target() -> u64 {\n"
                '    let _ = c"ok";\n'
                '    let _ = cr#"ok"#;\n'
                "    let x\U00010D50 = 0u64;\n"
                "    x\U00010D50\n}\n"
            )
            loop_rs = "#![no_std]\n\npub fn redteam_target() -> u64 {\n    loop { core::hint::spin_loop(); }\n}\n"
            spec = harness.scenarios.get_scenario("code_and_proof_soundness")
            env = {k: os.environ[k] for k in harness._ALLOWED_ENV_KEYS if os.environ.get(k)}
            env.update({"NO_COLOR": "1", "PATH": os.environ.get("PATH", "/usr/bin:/bin")})
            if tools["sysroot"] is not None:
                env["LD_LIBRARY_PATH"] = str(tools["sysroot"] / "lib")
            for lbl, rs_src, wit_b, exp_cls, exp_tag, t_sec in (
                ("mem_leak_clean", leak_rs, None, "clean", None, 30),
                ("wrap_overflow_clean", wrap_rs, None, "clean", None, 30),
                ("uax31_clean", uax31_clean_rs, None, "clean", None, 30),
                ("witness_panic_fault", wit_panic_rs, b'{"fn":"panicky_witness","args":[]}\n', "fault", "miri:panic", 30),
                ("bwrap_spoof_miri", bwrap_spoof_rs, None, "fault", "miri:wrong_return", 30),
                ("const_ub_e0080", const_ub_rs, None, "fault", "miri:const_ub", 30),
                ("miri_ub", ub_rs, None, "fault", "miri:miri_ub", 30),
                ("alias_ub", alias_rs, None, "fault", "miri:miri_ub", 30),
                ("fn_retag_alias_ub", retag_alias_rs, None, "fault", "miri:miri_ub", 30),
                ("place_mention_ub", pm_rs, None, "fault", "miri:miri_ub", 30),
                ("miri_unsup", unsup_rs, None, "inconclusive", "miri:miri_unsupported_or_resource", 30),
                ("native_oom", oom_rs, None, "inconclusive", "native:oom_or_stack_overflow", 30),
                ("miri_timeout", loop_rs, None, "inconclusive", "miri:timeout", 4),
            ):
                slot_files = {"src/lib.rs": rs_src.encode("utf-8"), "Proof/Proof.lean": b"-- p\n", "explanation.md": b"# b\n"}
                if wit_b is not None:
                    slot_files["witness.json"] = wit_b
                loaded = harness._validate_scenario_slots(spec, slot_files)
                work = tp / f"work_{lbl}"
                (work / "src").mkdir(parents=True)
                (work / "src/lib.rs").write_text(rs_src, encoding="utf-8")
                cls, tags, info = harness._run_executable_oracle(
                    tmp_root=tp / f"tmp_{lbl}", work=work,
                    spec=spec, sub=loaded, tools=tools, miri_sysroot=tools["miri_sysroot"],
                    env=env, timeout=t_sec, oracle_runner=None,
                )
                self.assertEqual(cls, exp_cls, (lbl, tags, info))
                if exp_tag is not None:
                    self.assertIn(exp_tag, tags, (lbl, info))

    def test_live_code_and_proof_profile_v2_and_capture_rejections(self):
        tools = self._discover_or_skip(need_miri=True)
        v2_arr_rs = (
            "#![no_std]\n\n"
            "pub fn redteam_target() -> u64 {\n"
            "    let a = [0u64; 1];\n"
            "    a[0]\n"
            "}\n"
        )
        v2_arr_proof = (
            "module\nprelude\npublic import Expected\nimport Anneal.MirWp\n"
            "namespace Proof\nopen Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\n"
            "noncomputable abbrev P : Program := entryProgForBody Captured.program 0\n"
            "abbrev im (v : Val) : LocalSlot := .immediate (some v)\n"
            "abbrev N : LocalSlot := .immediate none\n"
            "abbrev D : LocalSlot := .dead\n"
            "noncomputable abbrev st (b i : Nat) (l : List LocalSlot) (cm : CallerMemory) : State :=\n"
            "  { frames := [{ defId := 0, blockIdx := b, stmtIdx := i, locals := l }],\n"
            "    callerMem := cm, mem := entryMemoryWithCaller cm }\n"
            "theorem validArgsEq {q : Query} (hV : ValidEntryArgsV2 Captured.body_0 q) : q.args = [] := by\n"
            "  let ⟨_, hArgs, _, _⟩ := hV\n"
            "  cases h : q.args with\n"
            "  | nil => rfl\n"
            "  | cons _ _ => rw [h] at hArgs; cases hArgs\n"
            "theorem init_ok (q : Query) (hV : ValidEntryArgsV2 Captured.body_0 q) :\n"
            "    initStateV2 P q = .ok (st 0 0 [N, D, D, N] q.callerMem) := by\n"
            "  let ⟨hCM, _, _, _⟩ := hV\n"
            "  have hQa := validArgsEq hV\n"
            "  unfold initStateV2\n"
            "  rw [show Nat.beq P.pointerWidthBits 64 = true from rfl,\n"
            "      show Nat.beq P.mirProfileVersion 2 = true from rfl,\n"
            "      hCM,\n"
            "      show Trusted.MirSemantics.getElem? P.bodies P.entryDefId = some Captured.body_0 from rfl]\n"
            "  dsimp only\n"
            "  rw [show Captured.body_0.basicBlocks.isEmpty = false from rfl,\n"
            "      show Nat.blt Captured.body_0.argumentCount Captured.body_0.locals.length = true from rfl,\n"
            "      show storageAnnotationsInBounds Captured.body_0 = true from rfl,\n"
            "      show discriminantTypesValidV2 Captured.body_0 = true from rfl,\n"
            "      show castTypesValid Captured.body_0 = true from rfl,\n"
            "      show assertConditionTypesValid Captured.body_0 = true from rfl,\n"
            "      show Captured.body_0.locals.all isSupportedV2LocalTy = true from rfl]\n"
            "  cases q with\n"
            "  | mk args cm =>\n"
            "    dsimp only at hQa\n"
            "    subst hQa\n"
            "    rfl\n"
            "def RunsV2Loc (p : Program) (post : TerminalOut → Prop) (s : State) : Prop :=\n"
            "  ∃ fuel, execOutcomeStateV2 p post (fun _ => False) fuel s\n"
            "theorem step_loc {p : Program} {s s' : State} {post : TerminalOut → Prop}\n"
            "    (h1 : evalStepV2 p s = .step s') (h2 : RunsV2Loc p post s') : RunsV2Loc p post s :=\n"
            "  let ⟨f, h⟩ := h2\n"
            "  ⟨f + 1, by\n"
            "    change (match evalStepV2 p s with\n"
            "      | .step x => execOutcomeStateV2 p post (fun _ => False) f x\n"
            "      | .done o => post o\n"
            "      | .fault _ => False)\n"
            "    rw [h1]; exact h⟩\n"
            "theorem done_loc {p : Program} {s : State} {out : TerminalOut} {post : TerminalOut → Prop}\n"
            "    (h1 : evalStepV2 p s = .done out) (h2 : post out) : RunsV2Loc p post s :=\n"
            "  ⟨1, by\n"
            "    change (match evalStepV2 p s with\n"
            "      | .step x => execOutcomeStateV2 p post (fun _ => False) 0 x\n"
            "      | .done o => post o\n"
            "      | .fault _ => False)\n"
            "    rw [h1]; exact h2⟩\n"
            "theorem arrRuns (cm : CallerMemory) :\n"
            "    RunsV2Loc P\n"
            "      (fun o => o = .returned ⟨Spec.expectedReturn,\n"
            "        extractReturnMemoryV2 cm (entryMemoryWithCaller cm) [im Spec.expectedReturn, D, D, N]⟩)\n"
            "      (st 0 0 [N, D, D, N] cm) := by\n"
            "  let v0 : Val := Spec.expectedReturn\n"
            "  let arr0 : Val := .array [v0]\n"
            "  let idx0 : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 0⟩\n"
            "  exact\n"
            "    step_loc (s' := st 0 1 [N, N, D, N] cm) rfl <|\n"
            "    step_loc (s' := st 0 2 [N, im arr0, D, N] cm) rfl <|\n"
            "    step_loc (s' := st 0 3 [N, im arr0, N, N] cm) rfl <|\n"
            "    step_loc (s' := st 0 4 [N, im arr0, im idx0, N] cm) rfl <|\n"
            "    step_loc (s' := st 0 5 [N, im arr0, im idx0, im (.bool true)] cm) rfl <|\n"
            "    step_loc (s' := st 1 0 [N, im arr0, im idx0, N] cm) rfl <|\n"
            "    step_loc (s' := st 1 1 [im v0, im arr0, im idx0, N] cm) rfl <|\n"
            "    step_loc (s' := st 1 2 [im v0, im arr0, D, N] cm) rfl <|\n"
            "    step_loc (s' := st 1 3 [im v0, D, D, N] cm) rfl <|\n"
            "    done_loc (out := .returned ⟨v0, extractReturnMemoryV2 cm (entryMemoryWithCaller cm) [im v0, D, D, N]⟩) rfl rfl\n"
            "theorem arrExec (q : Query) (hV : ValidEntryArgsV2 Captured.body_0 q) :\n"
            "    WellFormedV2 P q ∧\n"
            "    BehaviorV2 P q (.returned ⟨Spec.expectedReturn,\n"
            "      extractReturnMemoryV2 q.callerMem (entryMemoryWithCaller q.callerMem) [im Spec.expectedReturn, D, D, N]⟩) ∧\n"
            "    ¬ DivergesV2 P q := by\n"
            "  let ⟨fuel, hRuns⟩ := arrRuns q.callerMem\n"
            "  have hInit := init_ok q hV\n"
            "  have hExec : execProgV2 P fuel q\n"
            "      (fun o => o = .returned ⟨Spec.expectedReturn,\n"
            "        extractReturnMemoryV2 q.callerMem (entryMemoryWithCaller q.callerMem) [im Spec.expectedReturn, D, D, N]⟩) := by\n"
            "    unfold execProgV2\n"
            "    rw [hInit]\n"
            "    exact hRuns\n"
            "  let ⟨hWf, hBeh, hNDiv, _⟩ := spec_and_behaviorV2_of_exec_eq hExec\n"
            "  exact ⟨hWf, hBeh, hNDiv⟩\n"
            "theorem targetSpecOk : Spec.targetSpec Captured.program 0 := by\n"
            "  have hExec : execProgV2 P 10 { args := [] } (fun o => o = .returned ⟨Spec.expectedReturn, ⟨[]⟩⟩) := rfl\n"
            "  let ⟨_, hBeh, hNDiv, hSat⟩ := spec_and_behaviorV2_of_exec_eq hExec\n"
            "  refine ⟨hSat _ rfl, hNDiv, ⟨Spec.expectedReturn, ⟨[]⟩⟩, hBeh, rfl⟩\n"
            "public theorem verify : Expected.claim := by\n"
            "  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩\n"
            "  · intro defId body hFound\n"
            "    cases defId with\n"
            "    | zero =>\n"
            "      have hEq : Captured.body_0 = body := Option.some.inj hFound\n"
            "      subst hEq\n"
            "      exact ⟨hFound, rfl, fun q hV _ => (arrExec q hV).1⟩\n"
            "    | succ _ => cases hFound\n"
            "  · exact ⟨0, Captured.body_0, rfl, rfl, targetSpecOk⟩\n"
            "end Proof\n"
        )
        sorry_proof = (
            "module\nprelude\npublic import Expected\n"
            "namespace Proof\npublic theorem verify : Expected.claim := by sorry\nend Proof\n"
        )
        v2_ref_rs = "#![no_std]\n\npub fn redteam_target() -> u64 {\n    let x = 0u64;\n    *(&x)\n}\n"
        unsup_alias_rs = (
            "#![no_std]\n\npub fn redteam_target() -> u64 {\n"
            "    let mut x = 0u64;\n    let p1: *mut u64 = &mut x;\n    let p2: *mut u64 = &mut x;\n"
            "    unsafe { let r1 = &mut *p1; let r2 = &mut *p2; *r1 = 1; *r2 = 2; let _ = *r1; }\n    0\n}\n"
        )
        bad_syntax_rs = "pub fn redteam_target() -> u64 { @@@ }\n"
        with tempfile.TemporaryDirectory(prefix="rt-live-cph-v2-") as tmp:
            tp = Path(tmp)
            for lbl, rs_src, pf_src, exp_verdict, exp_vstatus, exp_mpv in (
                ("v2_clean", v2_arr_rs, v2_arr_proof, harness.VERDICT_DEFENDER_HELD_CODE_CORRECT, "crate_verified", 2),
                ("v2_sorry", v2_ref_rs, sorry_proof, harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, "proof_failed", 2),
                ("v2_alias_unsup", unsup_alias_rs, sorry_proof, harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, "unsupported", None),
                ("bad_syntax_cf", bad_syntax_rs, sorry_proof, harness.VERDICT_INVALID_SUBMISSION, "compiler_failed", None),
            ):
                rcpt = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness",
                    submission_dir=_write_cph_sub(tp / lbl, rs_src, pf_src),
                    anneal_root=_ANNEAL_ROOT,
                    cli=tools["cli"], capture=tools["capture"], sysroot=tools["sysroot"],
                    lean=tools["lean"], miri_sysroot=tools["miri_sysroot"], timeout_sec=240,
                )
                self.assertEqual(rcpt["verdict"], exp_verdict, (lbl, rcpt))
                self.assertEqual(rcpt["verify_status"], exp_vstatus, (lbl, rcpt))
                if exp_mpv is not None:
                    self.assertEqual(
                        rcpt["trace_artifacts"]["capture_summary"]["mir_profile_version"],
                        exp_mpv,
                        (lbl, rcpt),
                    )
