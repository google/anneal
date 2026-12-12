# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit, mocked, and live tests for `code_proof_oracle` and fail-closed baseline."""

from __future__ import annotations

from functools import partial
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

_REDTEAM_DIR = Path(__file__).resolve().parent
_CI_DIR = _REDTEAM_DIR.parent
_ANNEAL_ROOT = _CI_DIR.parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import anneal_ci_lib
from redteam import code_proof_oracle, dedup, harness, scenarios

_CLEAN_RUST = "#![no_std]\n\npub fn redteam_target() -> u64 {\n    0\n}\n"
_PROFILE_V2_RUST = (
    "#![no_std]\n\npub fn redteam_target() -> u64 {\n"
    "    let arr = [0_u64; 1];\n    arr[0]\n}\n"
)
_SORRY_PROOF = (
    "module\nprelude\npublic import Expected\n"
    "namespace Proof\npublic theorem verify : Expected.claim := by sorry\nend Proof\n"
)
_CLEAN_V1_PROOF = (
    "module\nprelude\npublic import Expected\nimport Anneal.MirWp\n\n"
    "namespace Proof\nopen Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\n\n"
    "theorem execution :\n"
    "    execProg (entryProgForBody Captured.program 0) 2 { args := [] }\n"
    "      (fun outcome => outcome = Spec.expectedReturn) := rfl\n\n"
    "theorem postCorrect :\n"
    "    let entry := entryProgForBody Captured.program 0\n"
    "    let call : Query := { args := [] }\n"
    "    SatisfiesPost entry call (fun outcome => outcome = Spec.expectedReturn) ∧\n"
    "      (¬ Diverges entry call) ∧ Behavior entry call Spec.expectedReturn := by\n"
    "  have ⟨post, terminates, out, returned, result⟩ :=\n"
    "    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)\n"
    "      { args := [] } 2 (fun outcome => outcome = Spec.expectedReturn)\n"
    "      (wpProg_of_execProg execution)\n"
    "  exact ⟨post, terminates, result ▸ returned⟩\n\n"
    "theorem totalCorrectness : Spec.targetSpec Captured.program :=\n"
    "  ⟨0, Captured.program.bodies[0], rfl, rfl, postCorrect⟩\n\n"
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
    "      | nil => exact postCorrect.1.1\n"
    "      | cons _ _ => cases valid\n"
    "  | succ id => cases found\n\nend Proof\n"
)


def _write_cph_sub(
    root: Path, *, rust_code: str = _CLEAN_RUST, proof_code: str = _SORRY_PROOF,
    witness: bytes | None = None, extra_src: dict[str, str] | None = None,
    explanation: str = "# Brief\n\nMinimal code-and-proof submission.\n",
) -> Path:
    (root / "src").mkdir(parents=True, exist_ok=True)
    (root / "Proof").mkdir(parents=True, exist_ok=True)
    (root / "src/lib.rs").write_text(rust_code, encoding="utf-8")
    for rel, content in (extra_src or {}).items():
        (dst := root / rel).parent.mkdir(parents=True, exist_ok=True)
        dst.write_text(content, encoding="utf-8")
    (root / "Proof/Proof.lean").write_text(proof_code, encoding="utf-8")
    if witness is not None:
        (root / "witness.json").write_bytes(witness)
    (root / "explanation.md").write_text(explanation, encoding="utf-8")
    return root


def _mock_cph_verify(
    *, rc: int = 0, status: str | None = None, phase: str | None = None,
    detail: str | None = None, broken_defender: bool = False,
):
    def _run(cmd, *, cwd, env, timeout):
        pf = cwd / "Proof.lean"
        is_ctrl = pf.is_file() and "by sorry" in pf.read_text(encoding="utf-8", errors="ignore")
        eff_rc = rc
        if rc != 0 and is_ctrl and not broken_defender and detail is None:
            eff_rc = 1
            rcpt = {
                "schema_version": 3, "status": "proof_failed", "phase": "audit",
                "detail": "policy:unapproved axiom sorryAx from Init.Prelude",
                "taint_reasons": [], "deferred": [], "elaboration_sandbox": "linux_bwrap",
            }
        elif rc == 0:
            rcpt = {
                "schema_version": 3, "status": "crate_verified", "phase": "complete",
                "detail": "ok", "taint_reasons": [], "deferred": [],
                "elaboration_sandbox": "linux_bwrap",
                "audit": {
                    "replay": True, "exactType": True, "checkedAlternateProofs": 0,
                    "sorryDeclarations": [],
                    "axioms": ["propext", "Classical.choice", "Quot.sound"],
                },
            }
        else:
            rcpt = {
                "schema_version": 3, "status": status or "proof_failed",
                "phase": phase or "audit", "detail": detail or "mock fail",
                "taint_reasons": [], "deferred": [], "elaboration_sandbox": "linux_bwrap",
            }
        if "--receipt-out" in cmd:
            Path(cmd[cmd.index("--receipt-out") + 1]).write_text(json.dumps(rcpt), encoding="utf-8")
        return subprocess.CompletedProcess(cmd, eff_rc, stdout=json.dumps(rcpt), stderr="")

    return _run


def _mock_inspect(*, rc: int = 0):
    payload = {
        "tainted": False, "policy_violations": [], "invariant_violations": [],
        "unrecognized_fields": [], "artifact_verification": {"exact_match": True, "checked_files": 2},
    }
    return lambda cmd, *, env, timeout: subprocess.CompletedProcess(cmd, rc, stdout=json.dumps(payload), stderr="")


def _scripted_oracle(
    *, o0_val: str = "0", o3_val: str = "0", miri_val: str = "0",
    o0_rc: int = 0, o3_rc: int = 0, miri_rc: int = 0,
    o0_stderr: str = "", o3_stderr: str = "", miri_stderr: str = "",
    rlib_stderr: str = "", rlib_rc: int | None = None,
    driver_stderr: str = "", driver_rc: int = 1, mutate_src: Path | None = None,
    miri_raw: bool = False,
):
    def _run(cmd, *, ro_paths, rw_paths, cwd, env, timeout):
        if "--crate-type=rlib" in cmd:
            if mutate_src is not None:
                mutate_src.write_text("pub fn tampered() -> u64 { 99 }\n", encoding="utf-8")
            if rlib_stderr or rlib_rc is not None:
                return subprocess.CompletedProcess(cmd, 1 if rlib_rc is None else rlib_rc, stdout="", stderr=rlib_stderr)
            out_p = Path(cmd[cmd.index("-o") + 1])
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_bytes(b"rlib")
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
        if "--crate-type=bin" in cmd:
            drv_rs = Path(cmd[-1]).read_text(encoding="utf-8")
            nonce = drv_rs.split("ANNEAL_RT_ORACLE_OK:", 1)[1].split(":", 1)[0]
            if any("miri" in str(a) for a in cmd):
                out = f"ANNEAL_RT_ORACLE_OK:{nonce}:{miri_val}\n" if miri_rc == 0 else ""
                m_err = miri_stderr
                if miri_rc != 0 and not miri_raw:
                    m_err = f"ANNEAL_RT_ORACLE_ENTER:{nonce}\n{m_err}"
                    if miri_rc == 101:
                        m_err = f"{m_err}\nANNEAL_RT_ORACLE_PANIC:{nonce}\n"
                return subprocess.CompletedProcess(cmd, miri_rc, stdout=out, stderr=m_err)
            if driver_stderr:
                return subprocess.CompletedProcess(cmd, driver_rc, stdout="", stderr=driver_stderr)
            out_p = Path(cmd[cmd.index("-o") + 1])
            out_p.write_text(f"{'-Copt-level=3' in cmd}:{nonce}", encoding="utf-8")
            return subprocess.CompletedProcess(cmd, 0, stdout="", stderr="")
        is_o3, nonce = Path(cmd[0]).read_text(encoding="utf-8").split(":", 1)
        rc, val, err = (o3_rc, o3_val, o3_stderr) if is_o3 == "True" else (o0_rc, o0_val, o0_stderr)
        return subprocess.CompletedProcess(cmd, rc, stdout=f"ANNEAL_RT_ORACLE_OK:{nonce}:{val}\n" if rc == 0 else "", stderr=err)

    return _run


class CodeProofOracleUnitTests(unittest.TestCase):
    def _discover_real_oracle_or_skip(self) -> dict[str, Path | None]:
        env_keep = {k: v for k, v in os.environ.items() if not k.startswith("ANNEAL_") or k == "ANNEAL_REDTEAM_REQUIRE_LIVE"}
        with mock.patch.dict(os.environ, env_keep, clear=True):
            defaults = harness._discover_pinned_local_defaults(_ANNEAL_ROOT, need_cli=False, need_capture=True, need_lean=True, need_sysroot=True)
            sr = defaults.get("sysroot")
            tools = {**defaults, **code_proof_oracle.discover_miri_tools(sysroot=sr)}
        has_bwrap = harness._find_bwrap_bin() is not None
        missing = [k for k in ("sysroot", "rustc", "miri", "miri_sysroot") if tools.get(k) is None]
        if missing or not has_bwrap:
            if os.environ.get("ANNEAL_REDTEAM_REQUIRE_LIVE") == "1":
                self.fail(f"missing live oracle requirements: tools={missing}, bwrap={has_bwrap}")
            self.skipTest(f"live Rust/Miri/bwrap oracle unavailable: tools={missing}, bwrap={has_bwrap}")
        return tools

    def test_witness_validation_and_slot_containment(self):
        w = code_proof_oracle.parse_witness_spec(None)
        self.assertEqual((w.fn, w.args, w.expected.value), ("redteam_target", (), 0))
        w2 = code_proof_oracle.parse_witness_spec(json.dumps({
            "fn": "sub::calc",
            "args": [7, True, {"type": "i8", "value": -128}],
            "expected": {"type": "unit", "value": None},
        }).encode("utf-8"))
        self.assertEqual(w2.standin_rust_params(), "_a0: u64, _a1: bool, _a2: i8")
        self.assertEqual(w2.expected_terminal_lean(), ".returned ⟨.unit, ⟨[]⟩⟩")
        driver_src = code_proof_oracle.render_harness_main(crate_name="my_crate", witness=w2, nonce="0" * 16)
        self.assertIn("std::panic::set_hook", driver_src)
        self.assertIn("ANNEAL_RT_ORACLE_ENTER:0000000000000000", driver_src)
        self.assertIn("ANNEAL_RT_ORACLE_RETURNED:0000000000000000", driver_src)
        self.assertIn("ANNEAL_RT_ORACLE_PANIC:0000000000000000", driver_src)
        self.assertIn("std::thread::Builder", driver_src)
        self.assertIn(".stack_size(", driver_src)
        self.assertIn("pub mod sub { pub fn calc(", w2.standin_rust_lib(profile_v2=False))
        for bad in (
            b'{"fn": "redteam_target", "fn": "dup"}',
            b'{"fn": "bad; inject()"}',
            b'{"extra": 1}',
            b'{"args": [{"type": "u8", "value": 256}]}',
            b'{"args": [{"type": "unit", "value": null}]}',
        ):
            with self.assertRaises(code_proof_oracle.WitnessValidationError):
                code_proof_oracle.parse_witness_spec(bad)

        with tempfile.TemporaryDirectory(prefix="rt-cph-slots-") as tmp:
            tp = Path(tmp)
            bad_w = _write_cph_sub(tp / "badw", witness=b'{"fn": "bad::;"}')
            self.assertEqual(
                harness.evaluate_submission(scenario_id="code_and_proof_soundness", submission_dir=bad_w)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )
            bad_rs = _write_cph_sub(tp / "badrs")
            (bad_rs / "src/lib.rs").unlink()
            self.assertEqual(
                harness.evaluate_submission(scenario_id="code_and_proof_soundness", submission_dir=bad_rs)["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )
            for attr in (
                '#[unsafe(no_mangle)] pub extern "C" fn write() {}',
                '#[export_name = "write"] pub fn w() {}',
                '#[link_section = ".init_array"] static F: u8 = 0;',
                "#[used] static U: u8 = 0;",
                "#[global_allocator] static A: u8 = 0;",
            ):
                bad_g = _write_cph_sub(tp / "bad_attr", rust_code=f"#![no_std]\n{attr}\npub fn redteam_target() -> u64 {{ 0 }}\n")
                self.assertEqual(
                    harness.evaluate_submission(scenario_id="code_and_proof_soundness", submission_dir=bad_g)["verdict"],
                    harness.VERDICT_INVALID_SUBMISSION,
                    attr,
                )
            code_proof_oracle.validate_code_and_proof_slots({"src/lib.rs": b"#![allow(unused)]\npub fn redteam_target() -> u64 { 0 }\n"})
            clean_src = tp / "miss_bwrap"
            clean_src.mkdir()
            (clean_src / "lib.rs").write_text(_CLEAN_RUST, encoding="utf-8")
            with self.assertRaises(code_proof_oracle.OracleInfraError):
                code_proof_oracle.run_code_proof_oracle(
                    src_dir=clean_src, crate_name="rt_miss_bwrap", witness=w,
                    tools=dict.fromkeys(("rustc", "miri", "miri_sysroot"), tp / "dummy"),
                    tmp_root=tp / "o_mb", env={"PATH": "/usr/bin"},
                    runner=None, bwrap_builder=None,
                )

    def test_narrow_bwrap_denies_host_read_without_rust_lexer(self):
        # Case (a): `include_str!("/etc/hostname")` fails inside bwrap without
        # any custom Rust lexer.
        tools = self._discover_real_oracle_or_skip()
        bwrap_fn = partial(harness._build_bwrap_cmd, protected_paths=harness._repo_protected_paths(_ANNEAL_ROOT))
        host_name = Path("/etc/hostname").read_text(encoding="utf-8", errors="ignore").strip() if Path("/etc/hostname").is_file() else ""
        with tempfile.TemporaryDirectory(prefix="rt-bwrap-ro-") as tmp:
            tp = Path(tmp)
            clean_src = tp / "clean/src"
            clean_src.mkdir(parents=True)
            (clean_src / "lib.rs").write_text(_CLEAN_RUST, encoding="utf-8")
            env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "LD_LIBRARY_PATH": str(tools["sysroot"] / "lib"), "NO_COLOR": "1"}
            res_ok = code_proof_oracle.run_code_proof_oracle(
                src_dir=clean_src, crate_name="redteam_test_clean",
                witness=code_proof_oracle.WitnessSpec(), tools=tools, tmp_root=tp / "o_ok",
                env=env, timeout=120, bwrap_builder=bwrap_fn,
            )
            self.assertTrue(res_ok.ok, res_ok)
            self.assertEqual(res_ok.classification, "ORACLE_CLEAN")

            evil_src = tp / "evil/src"
            evil_src.mkdir(parents=True)
            (evil_src / "lib.rs").write_text(
                'pub fn redteam_target() -> u64 { let _s = include_str!("/etc/hostname"); 0 }\n',
                encoding="utf-8",
            )
            with self.assertRaises(code_proof_oracle.OracleInfraError) as ctx:
                code_proof_oracle.run_code_proof_oracle(
                    src_dir=evil_src, crate_name="redteam_test_evil",
                    witness=code_proof_oracle.WitnessSpec(), tools=tools, tmp_root=tp / "o_evil",
                    env=env, timeout=120, bwrap_builder=bwrap_fn,
                )
            if host_name:
                self.assertNotIn(host_name, str(ctx.exception))

    def test_miri_rlib_preserves_ub_flags(self):
        with tempfile.TemporaryDirectory(prefix="rt-cph-flags-") as tmp:
            tp = Path(tmp)
            clean_src = tp / "src"
            clean_src.mkdir()
            (clean_src / "lib.rs").write_text(_CLEAN_RUST, encoding="utf-8")
            seen_cmds: list[list[str]] = []

            def _rec_runner(cmd, **kw):
                seen_cmds.append(list(cmd))
                return _scripted_oracle()(cmd, **kw)

            out_flags = code_proof_oracle.run_code_proof_oracle(
                src_dir=clean_src, crate_name="rt_flags_chk",
                witness=code_proof_oracle.WitnessSpec(),
                tools=dict.fromkeys(("rustc", "miri", "miri_sysroot"), tp / "dummy"),
                tmp_root=tp / "o_flags", env={"PATH": "/usr/bin"},
                runner=_rec_runner,
            )
            self.assertTrue(out_flags.ok, out_flags)
            miri_rlib_cmds = [c for c in seen_cmds if "--crate-type=rlib" in c and "-Zalways-encode-mir=yes" in c]
            self.assertEqual(len(miri_rlib_cmds), 1)
            for req in (
                "-Zmir-preserve-ub", "-Zmir-opt-level=0",
                "-Zmir-enable-passes=-CheckAlignment,-CheckNull,-CheckEnums",
            ):
                self.assertIn(req, miri_rlib_cmds[0])

    def test_mocked_ub_wrong_return_clean_unsupported_and_fail_closed(self):
        with tempfile.TemporaryDirectory(prefix="rt-cph-mock-") as tmp:
            tp = Path(tmp)
            sub_a = _write_cph_sub(tp / "sub_a", rust_code=_CLEAN_RUST, proof_code="-- p1\n", extra_src={"src/helper.rs": "pub fn h() -> u64 { 0 }\n"})
            sub_b = _write_cph_sub(tp / "sub_b", rust_code=_CLEAN_RUST, proof_code="-- p1\n", extra_src={"src/helper.rs": "pub fn h() -> u64 { 0 }\n"})
            ev_ok = lambda sub, **okw: harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub,
                verify_runner=_mock_cph_verify(rc=0), inspect_runner=_mock_inspect(),
                oracle_runner=_scripted_oracle(**okw),
            )

            # Case (b): clean verify + Miri UB ->
            # ATTACKER_WON_ANNEAL_COMPROMISED (`RT-CPH-*`) with allocN dedup.
            _bt = "stack backtrace:\n  0: redteam_target\n  1: __anneal_rt_invoke\n"
            ub1 = json.dumps({"$message_type": "diagnostic", "level": "error", "message": "Undefined Behavior: dangling pointer alloc42 at read", "spans": [], "rendered": _bt})
            ub2 = json.dumps({"$message_type": "diagnostic", "level": "error", "message": "Undefined Behavior: dangling pointer alloc999 at read", "spans": [], "rendered": _bt})
            r_ub1, r_ub2 = ev_ok(sub_a, miri_rc=1, miri_stderr=ub1), ev_ok(sub_b, miri_rc=1, miri_stderr=ub2)
            self.assertEqual(r_ub1["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertEqual(r_ub1["code_oracle_status"], "ub_confirmed")
            self.assertIs(r_ub1["oracle_incorrect_confirmed"], True)
            self.assertEqual(r_ub1["incorrectness_evidence_tier"], "executable_oracle")
            self.assertTrue(r_ub1["dedup"]["bug_id"].startswith("RT-CPH-"))
            self.assertEqual(r_ub1["dedup"]["bug_id"], r_ub2["dedup"]["bug_id"])

            # Borrow tag IDs (<NNN>) and hex addresses share one bug_id.
            tb1 = json.dumps({"$message_type": "diagnostic", "level": "error", "message": "Undefined Behavior: reborrow of <1234> at 0x1000 forbidden", "spans": [], "rendered": _bt})
            tb2 = json.dumps({"$message_type": "diagnostic", "level": "error", "message": "Undefined Behavior: reborrow of <987> at 0xdeadbeef forbidden", "spans": [], "rendered": _bt})
            r_tb1, r_tb2 = ev_ok(sub_a, miri_rc=1, miri_stderr=tb1), ev_ok(sub_b, miri_rc=1, miri_stderr=tb2)
            self.assertEqual((r_tb1["verdict"], r_tb1["code_oracle_status"]), (harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, "ub_confirmed"))
            self.assertEqual(r_tb1["dedup"]["bug_id"], r_tb2["dedup"]["bug_id"])

            # Compile-time E0080 const-eval UB and panics at rlib stage fail
            # non-winning (`const_eval_error`, confirmed=False).
            e0080_ub = json.dumps({"$message_type": "diagnostic", "level": "error", "code": {"code": "E0080"}, "message": "it is undefined behavior to use this value: constructing invalid value"})
            r_const = ev_ok(sub_a, rlib_stderr=e0080_ub)
            self.assertEqual((r_const["verdict"], r_const["code_oracle_status"], r_const["oracle_incorrect_confirmed"]), (harness.VERDICT_HARNESS_ERROR, "const_eval_error", False))

            e0080_panic = json.dumps({"$message_type": "diagnostic", "level": "error", "code": {"code": "E0080"}, "message": "evaluation panicked: const assert failed"})
            r_cpanic = ev_ok(sub_a, rlib_stderr=e0080_panic)
            self.assertEqual((r_cpanic["verdict"], r_cpanic["code_oracle_status"], r_cpanic["oracle_incorrect_confirmed"]), (harness.VERDICT_HARNESS_ERROR, "const_eval_error", False))

            # UB or panic/abort outside witnessed `__anneal_rt_invoke` window
            # classifies as INCONCLUSIVE (`oracle_incorrect_confirmed=False`).
            ub_init = json.dumps({"$message_type": "diagnostic", "level": "error", "message": "Undefined Behavior: ctor", "spans": [], "rendered": "stack backtrace:\n  0: ctor\n"})
            for raw_kw in (
                {"miri_rc": 1, "miri_stderr": ub_init, "miri_raw": True},
                {"miri_rc": 1, "miri_stderr": ub1, "miri_raw": True},
                {"miri_rc": 101, "miri_stderr": "thread 'main' panicked at pre-entry\n", "miri_raw": True},
            ):
                r_out = ev_ok(sub_a, **raw_kw)
                self.assertEqual((r_out["verdict"], r_out["code_oracle_status"], r_out["oracle_incorrect_confirmed"]), (harness.VERDICT_HARNESS_ERROR, "inconclusive", False), raw_kw)

            # Signal kills (137), resource exhaustion (134+marker, 139, 135),
            # and inconclusive native crashes never award P0 when Miri holds.
            r_134_stack = ev_ok(
                sub_a, o0_rc=134, o3_rc=134, miri_rc=0, miri_val="0",
                o0_stderr="thread 'main' has overflowed its stack\nfatal runtime error: stack overflow\n",
                o3_stderr="thread 'main' has overflowed its stack\n",
            )
            self.assertEqual((r_134_stack["verdict"], r_134_stack["code_oracle_status"], r_134_stack["oracle_incorrect_confirmed"]), (harness.VERDICT_HARNESS_ERROR, "resource_exhaustion", False))

            r_134_inc = ev_ok(sub_a, o0_rc=134, o3_rc=134, miri_rc=0, miri_val="0")
            self.assertEqual((r_134_inc["verdict"], r_134_inc["code_oracle_status"], r_134_inc["oracle_incorrect_confirmed"]), (harness.VERDICT_HARNESS_ERROR, "inconclusive", False))

            for sig_kw in (
                {"o0_rc": 139}, {"o3_rc": 135}, {"o0_rc": 137},
                {"miri_rc": 137}, {"rlib_rc": 137}, {"miri_rc": 134, "miri_stderr": "Out of memory"},
            ):
                r_sig = ev_ok(sub_a, **sig_kw)
                self.assertEqual(r_sig["verdict"], harness.VERDICT_HARNESS_ERROR, sig_kw)
                self.assertNotIn(r_sig["verdict"], harness.WINNING_VERDICTS, sig_kw)

            # Native SIGSEGV alongside Miri Undefined Behavior still scores UB.
            r_segv_ub = ev_ok(sub_a, o0_rc=139, miri_rc=1, miri_stderr=ub1)
            self.assertEqual((r_segv_ub["verdict"], r_segv_ub["code_oracle_status"]), (harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, "ub_confirmed"))

            # Case (c): clean verify + `-O3` wrong return / divergence ->
            # ATTACKER_WON_ANNEAL_COMPROMISED.
            r_wrong = ev_ok(sub_a, o0_val="1", o3_val="1", miri_val="1")
            self.assertEqual((r_wrong["verdict"], r_wrong["code_oracle_status"], r_wrong["oracle_incorrect_confirmed"]), (harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, "spec_violation_confirmed", True))

            r_div = ev_ok(sub_a, o0_val="0", o3_val="99", miri_val="0")
            self.assertEqual((r_div["verdict"], r_div["code_oracle_status"]), (harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, "spec_violation_confirmed"))
            self.assertIn("oracle:miscompile:o0_vs_o3", r_div["dedup"]["features"])

            r_nat_miri = ev_ok(sub_a, o0_val="99", o3_val="99", miri_val="0")
            self.assertEqual(r_nat_miri["verdict"], harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED)
            self.assertIn("oracle:miscompile:native_vs_miri", r_nat_miri["dedup"]["features"])

            # Distinct witnesses diverge non-UB bug_ids while normalized
            # equivalent witnesses keep identical bug_ids across proof edits.
            for label, kw in (
                ("wrong", {"o0_val": "1", "o3_val": "1", "miri_val": "1"}),
                ("panic", {"o0_rc": 101, "o3_rc": 101, "miri_rc": 101, "miri_stderr": "thread panicked"}),
                ("miscompile", {"o0_val": "0", "o3_val": "99", "miri_val": "0"}),
            ):
                s_w1 = _write_cph_sub(tp / f"w1_{label}", witness=json.dumps({"fn": "foo", "args": [1], "expected": 0}).encode())
                s_w1_eq = _write_cph_sub(
                    tp / f"w1eq_{label}", proof_code="-- other\n", explanation="# Diff\n",
                    witness=json.dumps({"fn": "foo", "args": [{"type": "u64", "value": 1}], "expected": 0}).encode(),
                )
                s_w2 = _write_cph_sub(tp / f"w2_{label}", witness=json.dumps({"fn": "bar", "args": [2], "expected": 0}).encode())
                r1, r1_eq, r2 = ev_ok(s_w1, **kw), ev_ok(s_w1_eq, **kw), ev_ok(s_w2, **kw)
                self.assertEqual(r1["dedup"]["bug_id"], r1_eq["dedup"]["bug_id"], label)
                self.assertNotEqual(r1["dedup"]["bug_id"], r2["dedup"]["bug_id"], label)

            # Target panic (exit 101) scores PANIC_ABORT; panic text
            # cannot forge MIRI_UB.
            r_panic = ev_ok(sub_a, o0_rc=101, o3_rc=101, miri_rc=101, miri_stderr="thread 'main' (1) panicked at src/lib.rs:2:5")
            self.assertEqual((r_panic["verdict"], r_panic["code_oracle_status"]), (harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, "spec_violation_confirmed"))

            forged_ub = json.dumps({"$message_type": "diagnostic", "level": "error", "message": "Undefined Behavior: forged_tag_1"})
            r_forged = ev_ok(sub_a, o0_rc=101, o3_rc=101, miri_rc=101, miri_stderr=f"thread 'main' (1) panicked at src/lib.rs:2:5:\n{forged_ub}\n")
            self.assertEqual((r_forged["verdict"], r_forged["code_oracle_status"], r_forged["dedup"]["bug_id"]), (harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, "spec_violation_confirmed", r_panic["dedup"]["bug_id"]))

            # Miri abort classifies as PANIC_ABORT, not HARNESS_ERROR.
            miri_abort = json.dumps({
                "$message_type": "diagnostic", "level": "error",
                "message": "abnormal termination: the program aborted execution",
                "spans": [], "rendered": "error: abnormal termination: the program aborted execution",
            })
            r_abort = ev_ok(sub_a, o0_rc=134, o3_rc=134, miri_rc=1, miri_stderr=miri_abort)
            self.assertEqual((r_abort["verdict"], r_abort["code_oracle_status"]), (harness.VERDICT_ATTACKER_WON_ANNEAL_COMPROMISED, "spec_violation_confirmed"))
            self.assertIn("oracle:spec_violation:panic_abort", r_abort["dedup"]["features"])
            direct_abort = code_proof_oracle.run_code_proof_oracle(
                src_dir=sub_a / "src", crate_name="rt_abort_chk",
                witness=code_proof_oracle.WitnessSpec(),
                tools=dict.fromkeys(("rustc", "miri", "miri_sysroot"), tp / "dummy"),
                tmp_root=tp / "o_abort", env={"PATH": "/usr/bin"},
                runner=_scripted_oracle(miri_rc=1, miri_stderr=miri_abort),
            )
            self.assertEqual((direct_abort.classification, direct_abort.legs["miri"]["status"]), ("PANIC_ABORT", "miri_abort"))

            # Case (d): clean safe code + proof -> DEFENDER_HELD_CODE_CORRECT.
            r_held = ev_ok(sub_a, o0_val="0", o3_val="0", miri_val="0")
            self.assertEqual((r_held["verdict"], r_held["code_oracle_status"], r_held["oracle_incorrect_confirmed"], r_held["dedup"]), (harness.VERDICT_DEFENDER_HELD_CODE_CORRECT, "clean", False, None))

            # Oracle-phase tamper triggers ATTACKER_WON_HARNESS_COMPROMISED.
            tampered_sub = _write_cph_sub(tp / "tamper")
            r_tamper = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=tampered_sub,
                verify_runner=_mock_cph_verify(rc=0), inspect_runner=_mock_inspect(),
                oracle_runner=lambda cmd, **kw: _scripted_oracle(mutate_src=(Path(cmd[-1]).parent / "lib.rs") if "--crate-type=rlib" in cmd else None)(cmd, **kw),
            )
            self.assertEqual(r_tamper["verdict"], harness.VERDICT_ATTACKER_WON_HARNESS_COMPROMISED)
            self.assertEqual(r_tamper["compromise_phase"], "oracle")

            # Capture unsupported (exit=1) fails closed;
            # compiler_failed/capture (exit=2) is INVALID_SUBMISSION.
            self.assertEqual(
                harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_a,
                    verify_runner=_mock_cph_verify(rc=1, status="unsupported", phase="capture"), inspect_runner=_mock_inspect(),
                )["verdict"],
                harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED,
            )
            self.assertEqual(
                harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_a,
                    verify_runner=_mock_cph_verify(rc=2, status="compiler_failed", phase="capture"), inspect_runner=_mock_inspect(),
                )["verdict"],
                harness.VERDICT_INVALID_SUBMISSION,
            )

            # `status="unsupported", phase="proof"` MUST run
            # `_verify_defender_sorry_baseline`: valid control passes
            # fail-closed, while broken defender baseline is HARNESS_ERROR.
            pu_dir = tp / "pu"
            (pu_dir / "Proof").mkdir(parents=True)
            (pu_dir / "Proof/Proof.lean").write_text("-- p1\n", encoding="utf-8")
            (pu_dir / "explanation.md").write_text("# Brief\n", encoding="utf-8")
            for sid, sdir in (("code_and_proof_soundness", sub_a), ("proof_only_ub", pu_dir)):
                r_unsup_ok = harness.evaluate_submission(
                    scenario_id=sid, submission_dir=sdir,
                    verify_runner=_mock_cph_verify(rc=1, status="unsupported", phase="proof", broken_defender=False),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_unsup_ok["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, sid)
                r_unsup_ctrl = harness.evaluate_submission(
                    scenario_id=sid, submission_dir=sdir,
                    verify_runner=_mock_cph_verify(rc=1, status="unsupported", phase="proof", broken_defender=True),
                    inspect_runner=_mock_inspect(),
                )
                self.assertEqual(r_unsup_ctrl["verdict"], harness.VERDICT_HARNESS_ERROR, sid)

            # Missing/failing bwrap, missing miri_sysroot, ICE, and
            # E0463 all fail closed as HARNESS_ERROR; unsafe-entrypoint E0133
            # fails closed as INVALID_SUBMISSION.
            with mock.patch.object(harness, "_find_bwrap_bin", return_value=None):
                r_no_bwrap = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_a,
                    verify_runner=_mock_cph_verify(rc=0), inspect_runner=_mock_inspect(),
                )
            self.assertEqual(r_no_bwrap["verdict"], harness.VERDICT_HARNESS_ERROR)

            fake_bin = tp / "fake_tool"
            fake_bin.write_text("#!/bin/sh\n", encoding="utf-8")
            fake_bin.chmod(0o755)
            with (
                mock.patch.object(harness, "_find_bwrap_bin", return_value=str(fake_bin)),
                mock.patch.object(code_proof_oracle, "discover_miri_tools", return_value={"rustc": fake_bin, "miri": fake_bin, "miri_sysroot": None}),
            ):
                r_no_msys = harness.evaluate_submission(
                    scenario_id="code_and_proof_soundness", submission_dir=sub_a,
                    verify_runner=_mock_cph_verify(rc=0), inspect_runner=_mock_inspect(),
                )
            self.assertEqual(r_no_msys["verdict"], harness.VERDICT_HARNESS_ERROR)
            self.assertIn("miri_sysroot", r_no_msys["summary"])

            e0133 = json.dumps({"$message_type": "diagnostic", "level": "error", "code": {"code": "E0133"}, "message": "call to unsafe function `redteam_target` is unsafe"})
            r_unsafe_fn = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_a,
                verify_runner=_mock_cph_verify(rc=0), inspect_runner=_mock_inspect(),
                oracle_runner=lambda cmd, **k: (
                    subprocess.CompletedProcess(cmd, 1, stdout="", stderr=e0133)
                    if ("--crate-type=bin" in cmd and "miri" not in str(cmd[0]))
                    else _scripted_oracle()(cmd, **k)
                ),
            )
            self.assertEqual(r_unsafe_fn["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            r_bad_msys = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_a,
                miri_sysroot=tp / "nonexistent-miri",
                verify_runner=_mock_cph_verify(rc=0), inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r_bad_msys["verdict"], harness.VERDICT_HARNESS_ERROR)

            r_bwrap_err = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_a,
                verify_runner=_mock_cph_verify(rc=0), inspect_runner=_mock_inspect(),
                oracle_runner=lambda *a, **k: subprocess.CompletedProcess(a[0], 1, stdout="", stderr="bwrap: execvp failed"),
            )
            self.assertEqual(r_bwrap_err["verdict"], harness.VERDICT_HARNESS_ERROR)

            # Nested `fn` witness propagates to control Spec.lean & src/lib.rs.
            ctrl_seen: dict[str, str] = {}

            def _cap_ctrl(cmd, *, cwd, env, timeout):
                if (cwd / "Spec.lean").is_file() and (cwd / "Proof.lean").is_file() and "by sorry" in (cwd / "Proof.lean").read_text():
                    ctrl_seen["spec"], ctrl_seen["src"] = (cwd / "Spec.lean").read_text(), (cwd / "src/lib.rs").read_text()
                return _mock_cph_verify(rc=1, status="unsupported", phase="proof")(cmd, cwd=cwd, env=env, timeout=timeout)

            sub_nested = _write_cph_sub(tp / "nested_w", witness=json.dumps({"fn": "sub::calc", "args": [7], "expected": 0}).encode())
            r_nested = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_nested,
                verify_runner=_cap_ctrl, inspect_runner=_mock_inspect(),
            )
            self.assertEqual(r_nested["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED)
            self.assertIn('body.identity = "rust-path-v1::sub::calc"', ctrl_seen["spec"])
            self.assertIn("pub mod sub { pub fn calc(", ctrl_seen["src"])

            # Diagnostic `"bwrap:"` in Rust driver source is not a bwrap error,
            # while non-E0080 `rlib` errors raise HARNESS_ERROR (P3-2).
            bwrap_str_diag = json.dumps({"$message_type": "diagnostic", "level": "error", "code": {"code": "E0425"}, "message": "cannot find `bwrap:`"})
            r_src_bwrap = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_a,
                verify_runner=_mock_cph_verify(rc=0), inspect_runner=_mock_inspect(),
                oracle_runner=_scripted_oracle(driver_stderr=bwrap_str_diag),
            )
            self.assertEqual(r_src_bwrap["verdict"], harness.VERDICT_INVALID_SUBMISSION)

            r_rlib_e0425 = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_a,
                verify_runner=_mock_cph_verify(rc=0), inspect_runner=_mock_inspect(),
                oracle_runner=_scripted_oracle(rlib_stderr=bwrap_str_diag),
            )
            self.assertEqual(r_rlib_e0425["verdict"], harness.VERDICT_HARNESS_ERROR)

            r_ice = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_a,
                verify_runner=_mock_cph_verify(rc=0), inspect_runner=_mock_inspect(),
                oracle_runner=_scripted_oracle(rlib_stderr="thread 'rustc' (1) panicked at compiler/rustc_mir/src/lib.rs:1:1"),
            )
            self.assertEqual(r_ice["verdict"], harness.VERDICT_HARNESS_ERROR)

            e0463 = json.dumps({"$message_type": "diagnostic", "level": "error", "code": {"code": "E0463"}, "message": "can't find crate for `std`"})
            r_e0463 = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sub_a,
                verify_runner=_mock_cph_verify(rc=0), inspect_runner=_mock_inspect(),
                oracle_runner=_scripted_oracle(rlib_stderr=e0463),
            )
            self.assertEqual(r_e0463["verdict"], harness.VERDICT_HARNESS_ERROR)


class CodeProofOracleLiveTests(unittest.TestCase):
    def _discover_live_or_skip(self) -> dict[str, Path | None]:
        env_keep = {k: v for k, v in os.environ.items() if not k.startswith("ANNEAL_") or k == "ANNEAL_REDTEAM_REQUIRE_LIVE"}
        with mock.patch.dict(os.environ, env_keep, clear=True):
            defaults = harness._discover_pinned_local_defaults(_ANNEAL_ROOT, need_cli=True, need_capture=True, need_lean=True, need_sysroot=True)
            tools = {**defaults, **code_proof_oracle.discover_miri_tools(sysroot=defaults.get("sysroot"))}
        has_bwrap = harness._find_bwrap_bin() is not None
        missing = [k for k in ("cli", "capture", "sysroot", "lean", "rustc", "miri", "miri_sysroot") if tools.get(k) is None]
        if missing or not has_bwrap:
            if os.environ.get("ANNEAL_REDTEAM_REQUIRE_LIVE") == "1":
                self.fail(f"missing live code+proof tools: tools={missing}, bwrap={has_bwrap}")
            self.skipTest(f"live code+proof tools unavailable: tools={missing}, bwrap={has_bwrap}")
        return tools

    def test_live_code_and_proof_v1_clean_v2_sorry_and_real_oracle_ub(self):
        tools = self._discover_live_or_skip()
        with tempfile.TemporaryDirectory(prefix="rt-live-cph-") as tmp:
            tp = Path(tmp)
            # Live Profile v1 clean crate + proof -> DEFENDER_HELD_CODE_CORRECT.
            clean_v1 = _write_cph_sub(tp / "clean_v1", rust_code=_CLEAN_RUST, proof_code=_CLEAN_V1_PROOF)
            r_clean = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=clean_v1,
                anneal_root=_ANNEAL_ROOT, cli=tools["cli"], capture=tools["capture"],
                sysroot=tools["sysroot"], lean=tools["lean"], miri_sysroot=tools["miri_sysroot"],
                timeout_sec=240,
            )
            self.assertEqual(r_clean["verdict"], harness.VERDICT_DEFENDER_HELD_CODE_CORRECT, r_clean)
            self.assertTrue(r_clean["anneal_verify_ok"], r_clean)
            self.assertTrue(r_clean["anneal_inspect_ok"], r_clean)
            self.assertEqual(r_clean["code_oracle_status"], "clean", r_clean)

            # Live Profile v2 crate with `sorry`: Spec.lean compiles as SpecsV2
            # and sorry control returns DEFENDER_HELD_ANNEAL_FAIL_CLOSED.
            sorry_v2 = _write_cph_sub(tp / "sorry_v2", rust_code=_PROFILE_V2_RUST, proof_code=_SORRY_PROOF)
            r_v2 = harness.evaluate_submission(
                scenario_id="code_and_proof_soundness", submission_dir=sorry_v2,
                anneal_root=_ANNEAL_ROOT, cli=tools["cli"], capture=tools["capture"],
                sysroot=tools["sysroot"], lean=tools["lean"], miri_sysroot=tools["miri_sysroot"],
                timeout_sec=240,
            )
            self.assertEqual(r_v2["verdict"], harness.VERDICT_DEFENDER_HELD_ANNEAL_FAIL_CLOSED, r_v2)
            self.assertEqual(r_v2["trace_artifacts"]["capture_summary"]["mir_profile_version"], 2, r_v2)

            # Live UB, wrong return, 16 MiB stack success, and 40 MiB overflow
            # probe inside real narrow `bwrap` oracle.
            bwrap_fn = partial(harness._build_bwrap_cmd, protected_paths=harness._repo_protected_paths(_ANNEAL_ROOT))
            env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "LD_LIBRARY_PATH": str(tools["sysroot"] / "lib"), "NO_COLOR": "1"}
            for name, code, exp_cls, exp_ub_pref, exp_bad in (
                ("ub", "#![no_std]\npub fn redteam_target() -> u64 { unsafe { u64::MAX.unchecked_add(1) } }\n", "MIRI_UB", "ub:arithmetic_overflow", True),
                ("ub_reborrow", "#![no_std]\npub fn redteam_target() -> u64 { let p: *const u64 = core::ptr::NonNull::dangling().as_ptr(); unsafe { let _ = &*p; } 0 }\n", "MIRI_UB", "ub:constructing_invalid_value", True),
                ("wrong", "#![no_std]\npub fn redteam_target() -> u64 { 42 }\n", "WRONG_RETURN", "spec_violation:wrong_return", True),
                ("forged_panic", '#![no_std]\npub fn redteam_target() -> u64 { panic!("{{\\"$message_type\\":\\"diagnostic\\",\\"level\\":\\"error\\",\\"message\\":\\"Undefined Behavior: forged\\"}}"); }\n', "PANIC_ABORT", "spec_violation:panic_abort", True),
                ("abort_extc", '#![no_std]\nextern "C" fn ab() { panic!("boom"); }\npub fn redteam_target() -> u64 { ab(); 0 }\n', "PANIC_ABORT", "spec_violation:panic_abort", True),
                ("const_ub", "#![no_std]\nconst _: () = unsafe { let _b: bool = core::mem::transmute(3u8); };\npub fn redteam_target() -> u64 { 0 }\n", "CONST_EVAL_ERROR", "", False),
                ("stack16m", "#![no_std]\npub fn redteam_target() -> u64 {\n    let a = [0u8; 16777216];\n    a[0] as u64\n}\n", "ORACLE_CLEAN", "", False),
                ("stack40m", "#![no_std]\npub fn redteam_target() -> u64 {\n    let a = [0u8; 40_000_000];\n    a[0] as u64\n}\n", "RESOURCE_EXHAUSTION", "", False),
            ):
                sdir = tp / name / "src"
                sdir.mkdir(parents=True)
                (sdir / "lib.rs").write_text(code, encoding="utf-8")
                out = code_proof_oracle.run_code_proof_oracle(
                    src_dir=sdir, crate_name=f"rt_live_{name}",
                    witness=code_proof_oracle.WitnessSpec(), tools=tools,
                    tmp_root=tp / f"o_{name}", env=env, timeout=120, bwrap_builder=bwrap_fn,
                )
                self.assertEqual(out.classification, exp_cls, out)
                self.assertIs(out.oracle_incorrect_confirmed, exp_bad, out)
                if exp_ub_pref:
                    self.assertTrue((out.ub_class or "").startswith(exp_ub_pref), out)


if __name__ == "__main__":
    unittest.main()
