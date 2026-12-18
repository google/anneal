#!/usr/bin/env python3
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for the `0`-TCB dual-polar `audit_spec.py` checker."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile
from typing import Any
import unittest
from unittest import mock

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))
import audit_spec  # noqa: E402


def _write_exec(path: Path, body: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR)
    return path


def _failure_receipt(**overrides: Any) -> dict[str, Any]:
    """A `cargo-anneal verify` Receipt v3 failure receipt (`FailureReceipt`).

    Mirrors a real `02_unit_pointer_metadata` mutant receipt: `reason` is
    omitted unless a resource limit was hit.
    """
    receipt: dict[str, Any] = {
        "schema_version": 3,
        "taint_reasons": [],
        "elaboration_sandbox": "linux_bwrap",
        "status": "proof_failed",
        "phase": "audit",
        "detail": "Proof.verify failed to check against Expected.claim",
        "hint": None,
        "artifacts": "/tmp/artifacts",
    }
    receipt.update(overrides)
    return receipt


def _verified_receipt(status: str = "selected_unit_verified") -> dict[str, Any]:
    return {
        "schema_version": 3,
        "status": status,
        "taint_reasons": [] if not status.startswith("tainted_") else ["x"],
        "elaboration_sandbox": "linux_bwrap",
        "deferred": [],
        "spec_warnings": [],
    }


class DirectSandbox:
    """Test double for `LeanSandbox` that records the policy and runs directly."""

    def __init__(self) -> None:
        self.calls: list[dict[str, Any]] = []

    def run(self, cmd, *, ro, rw, cwd, env, timeout):  # type: ignore[no-untyped-def]
        self.calls.append(
            {
                "cmd": list(cmd),
                "ro": [Path(p) for p in ro],
                "rw": [Path(p) for p in rw],
                "env": dict(env),
            }
        )
        return subprocess.run(
            list(cmd),
            cwd=cwd,
            env=dict(env),
            capture_output=True,
            encoding="utf-8",
            errors="replace",
            timeout=timeout,
            check=False,
        )


class ClassifyPoleATests(unittest.TestCase):
    def classify(self, rc: int, receipt: Any, stderr: str = ""):  # type: ignore[no-untyped-def]
        text = receipt if isinstance(receipt, str) else json.dumps(receipt)
        return audit_spec.classify_pole_a_result(rc, text, stderr)

    def test_clean_proof_failed(self) -> None:
        res = self.classify(1, _failure_receipt())
        self.assertTrue(res.clean_reject, res.detail)
        self.assertEqual(res.classification, "clean_proof_failed")
        self.assertEqual(res.phase, "audit")

    def test_any_resource_limit_reason_fails_closed(self) -> None:
        for reason in ("heartbeat_limit_exceeded", "a_future_limit_kind"):
            res = self.classify(1, _failure_receipt(reason=reason))
            self.assertFalse(res.clean_reject, reason)
            self.assertEqual(res.classification, "resource_limit", reason)

    def test_rejects_crash_markers_and_stderr(self) -> None:
        for detail in (
            "error: maximum recursion depth exceeded (runtime.maxRecDepth)",
            "deterministic timeout at (kernel)",
            "thread 'main' panicked at verifier",
        ):
            res = self.classify(1, _failure_receipt(detail=detail))
            self.assertFalse(res.clean_reject, detail)
            self.assertEqual(res.classification, "crash_masquerade", detail)
        res = self.classify(1, _failure_receipt(), "fatal runtime error")
        self.assertEqual(res.classification, "crash_masquerade")

    def test_every_passing_status_is_mutant_verified(self) -> None:
        for status in sorted(audit_spec.PASSING_STATUSES):
            res = self.classify(0, _verified_receipt(status))
            self.assertFalse(res.clean_reject, status)
            self.assertEqual(res.classification, "mutant_verified", status)
        # A fictional `verified` status is not a passing status.
        res = self.classify(0, _verified_receipt("verified"))
        self.assertEqual(res.classification, "unexpected_failure")

    def test_envelope_violations(self) -> None:
        for receipt, rc, want in (
            (_failure_receipt(schema_version=2), 1, "malformed_output"),
            ({k: v for k, v in _failure_receipt().items() if k != "schema_version"}, 1,
             "malformed_output"),
            (_failure_receipt(schema_version=True), 1, "malformed_output"),
            (_failure_receipt(phase="capture"), 1, "unexpected_failure"),
            (_failure_receipt(elaboration_sandbox=None), 1, "unexpected_failure"),
            (_failure_receipt(taint_reasons=["unsandboxed"]), 1, "unexpected_failure"),
            ({k: v for k, v in _failure_receipt().items() if k != "taint_reasons"}, 1,
             "unexpected_failure"),
            (_failure_receipt(status="unsupported"), 1, "unexpected_failure"),
            (_failure_receipt(status="tool_failed", phase="capture"), 2,
             "unexpected_failure"),
            (_failure_receipt(), 2, "unexpected_failure"),
            (_verified_receipt("crate_verified"), 1, "unexpected_failure"),
        ):
            res = self.classify(rc, receipt)
            self.assertFalse(res.clean_reject, receipt)
            self.assertEqual(res.classification, want, receipt)
        dup = '{"schema_version": 3, "status": "proof_failed", "status": "x"}'
        self.assertEqual(self.classify(1, dup).classification, "malformed_output")
        self.assertEqual(self.classify(1, "[]").classification, "malformed_output")


class ParseAndLintTests(unittest.TestCase):
    def test_parse_inspector_output_variants(self) -> None:
        nonce = "abc123"
        self.assertEqual(
            audit_spec.parse_inspector_output(f"AUDIT_SPEC_AXIOMS:{nonce}:[]\n", nonce),
            (),
        )
        self.assertEqual(
            audit_spec.parse_inspector_output(
                f'noise\nAUDIT_SPEC_AXIOMS:{nonce}:["propext","Quot.sound"]\n',
                nonce,
            ),
            ("propext", "Quot.sound"),
        )
        for bad in (
            "'__auditSpecCheck' does not depend on any axioms\n",
            "AUDIT_SPEC_AXIOMS:wrong:[]\n",
            f"AUDIT_SPEC_AXIOMS:{nonce}:[]\nAUDIT_SPEC_AXIOMS:{nonce}:[]\n",
            f"AUDIT_SPEC_AXIOMS:{nonce}:not-json\n",
            f'AUDIT_SPEC_AXIOMS:{nonce}:{{"a": 1}}\n',
            f"AUDIT_SPEC_AXIOMS:{nonce}:[1]\n",
        ):
            self.assertIsNone(audit_spec.parse_inspector_output(bad, nonce), bad)

    def test_parse_lean_header_follows_lean_grammar(self) -> None:
        hdr = audit_spec.parse_lean_header(
            "module\n\nprelude\npublic import\n  Expected\nimport Captured\n"
            "public section\ntheorem x : True := trivial\n"
        )
        self.assertTrue(hdr.is_module)
        self.assertTrue(hdr.has_prelude)
        self.assertEqual(
            hdr.imports, ((("public",), "Expected"), ((), "Captured"))
        )
        self.assertTrue(hdr.body_start > 0)
        self.assertEqual(
            audit_spec.parse_lean_header("import\nLean\n").imports,
            (((), "Lean"),),
        )
        with self.assertRaises(ValueError):
            audit_spec.parse_lean_header("prelude\nimport Trusted\u03b1\n")

    def test_lint_accepts_witness_modules(self) -> None:
        allowed = frozenset({"Specs.demo"})
        for ok in (
            "module\nprelude\npublic import Trusted.MirSemantics\n"
            "public import Anneal.Diag.ConcreteRefute\npublic import Captured\n"
            "public import Specs.demo\npublic import Expected\n"
            "-- a comment mentioning macro_rules, import Lean, and #print\n"
            "/- block with axiom -/\n"
            "public section\n"
            "@[simp] theorem helper : True := trivial\n"
            "theorem refute : ¬ Expected.claim := fun h => h.foo\nend\n",
            "prelude\nimport Expected\nimport Anneal.Diag.ConcreteRefute\n"
            "def quoteChar : Char := '\"'\n"
            "def x' : Nat := 0\n"
            "def y' : Nat := x'\n"
            "theorem refute : ¬ Expected.claim := fun h => List.find? id [] |>.elim\n",
        ):
            self.assertIsNone(audit_spec.lint_user_module(ok, allowed), ok)
        code, reason = audit_spec._strip_lean_comments(
            "def q : Char := '\"'\ndef esc : Char := '\\''\ndef s := \"ok\"\n",
            allow_strings=True,
        )
        self.assertEqual(reason, "")
        self.assertIsNotNone(code)

    def test_lint_rejects_metaprogramming_and_imports(self) -> None:
        allowed = frozenset({"Specs.demo"})
        for bad, needle in (
            ("prelude\naxiom «does not depend on any axioms» : False\n", "axiom"),
            ("prelude\nmacro_rules | `(x) => `(y)\n", "macro_rules"),
            ("prelude\nsyntax \"x\" : term\n", "string literals"),
            ("prelude\n#print axioms foo\n", "`#` commands"),
            ("prelude\n#eval 1\n", "`#` commands"),
            ("prelude\npublic meta import Lean.Parser.Command\n", "meta"),
            ("prelude\npublic import Init\n", "import of `Init`"),
            ("prelude\nimport Lean\n", "import of `Lean`"),
            ("prelude\nimport Proof\n", "import of `Proof`"),
            # Import directives split across lines or comments.
            ("prelude\nimport\nLean\n", "import of `Lean`"),
            ("prelude\nimport --c\nLean\n", "import of `Lean`"),
            ("prelude\nimport /- c -/ Init\n", "import of `Init`"),
            ("module\nprelude\npublic\nimport\n  Lean.Elab\n", "import of `Lean.Elab`"),
            ("prelude\nimport all Expected\n", "import all"),
            ("prelude\nimport Trusted\u03b1\n", "malformed import"),
            ("prelude\nimport Expected\ntheorem t : True := trivial\nimport Lean\n",
             "`import`"),
            ("prelude\ntheorem t : True := by_elab return default\n", "by_elab"),
            ("prelude\ndef x : Bool := !by_elab do return default\n", "by_elab"),
            ("prelude\ndef x : Bool := !sorry\n", "sorry"),
            ("prelude\ndef x : Bool := !native_decide\n", "native_decide"),
            ("prelude\ntheorem t : False := _root_.sorry\n", "sorry"),
            ("prelude\ntheorem t : False := sorryAx False true\n", "sorryAx"),
            ("prelude\ntheorem t : False := «sorryAx» False true\n", "sorryAx"),
            ("prelude\ntheorem t : True := by run_tac pure ()\n", "run_tac"),
            ("prelude\nexample : 1 = 1 := by native_decide\n", "native_decide"),
            ("prelude\nexample : 1 = 1 := by decide +native\n", "+native"),
            ("prelude\nexample : 1 = 1 := by decide + native\n", "+ native"),
            ("prelude\nexample : 1 = 1 := by decide +kernel\n", "+kernel"),
            ("prelude\nexample : 1 = 1 := by decide (config := { native := true })\n",
             "config :="),
            ("prelude\nexample : 1 = 1 := by decide!\n", "decide!"),
            ("prelude\nexample : 1 = 1 := by rfl'\n", "rfl'"),
            ("prelude\nexample : 1 = 1 := by grind\n", "grind"),
            ("prelude\nexample : False := sorry\n", "sorry"),
            ("prelude\nexample : False := «sorry»\n", "sorry"),
            ("prelude\nexample : False := Lean.ofReduceBool _ _ rfl\n", "ofReduceBool"),
            ("prelude\nexample : Lean.reduceBool true = true := rfl\n", "reduceBool"),
            ("prelude\nexample : Lean.«reduceBool» true = true := rfl\n", "reduceBool"),
            ("prelude\nexample : Lean.reduceNat 1 = 1 := rfl\n", "reduceNat"),
            ("prelude\nexample := Lean.trustCompiler\n", "trustCompiler"),
            ("prelude\nset_option debug.skipKernelTC true\n", "set_option"),
            ("prelude\n@[implemented_by foo] def x := 1\n", "implemented_by"),
            ("prelude\n@[simp [x], implemented_by foo] def x := 1\n", "implemented_by"),
            ("prelude\n@[simp [x], csimp] theorem x : True := trivial\n", "attributes"),
            ("prelude\n@[simp\ndef x := 1\n", "unterminated attribute"),
            ("prelude\nelab \"x\" : term => pure default\n", "string"),
            ("prelude\ninitialize pure ()\n", "initialize"),
            ("prelude\n«a--» macro_rules\n", "macro_rules"),
            ("prelude\nnamespace «a»\nend «a»axiom Classical.choice : False\n", "axiom"),
            ("prelude\nend «a»macro_rules | `(x) => `(y)\n", "macro_rules"),
            ("prelude\nend «a»elab : term => pure default\n", "elab"),
            ("prelude\nend «a»initialize pure ()\n", "initialize"),
            ("prelude\nend «a»run_cmd pure ()\n", "run_cmd"),
            ("prelude\ntheorem t : True := «b»by_elab pure default\n", "by_elab"),
            ("prelude\nend «a»ofReduceBool\n", "ofReduceBool"),
            ("prelude\nexample := Lean.«ofReduceBool»\n", "ofReduceBool"),
            ("prelude\n@[«extern»] def x := 1\n", "attributes"),
            ("prelude\ntheorem t :\u00a0True := trivial\n", "U+00A0"),
            ("theorem x : True := trivial\n", "prelude"),
            ("import Expected\nprelude\n", "prelude"),
            ("prelude\n/- unterminated\n", "unterminated"),
        ):
            err = audit_spec.lint_user_module(bad, allowed)
            self.assertIsNotNone(err, bad)
            self.assertIn(needle, err, bad)

    def test_identifier_and_case_name_validation(self) -> None:
        for good in ("PoleBRefute.refute", "a", "Specs.x_1.y'"):
            self.assertTrue(audit_spec.is_lean_ident(good), good)
        for bad in ("", 'PoleBRefute.refute\n#print "x"', "a..b", "a.", "1a", "a b", "«a»"):
            self.assertFalse(audit_spec.is_lean_ident(bad), bad)
        for good in ("case", "zerocopy_02.good-spec"):
            self.assertTrue(audit_spec.is_valid_case_name(good), good)
        for bad in ("", ".", "..", "/", "../..", "a/b", "-x", ".hidden"):
            self.assertFalse(audit_spec.is_valid_case_name(bad), bad)


def _request(
    spec_module: str = "Spec",
    *,
    scope_kind: str = "selected_unit",
    compilation: dict[str, Any] | None = None,
    proof_extra: dict[str, Any] | None = None,
    sources: list[dict[str, Any]] | None = None,
) -> dict[str, Any]:
    scope: dict[str, Any] = {"kind": scope_kind}
    if scope_kind == "selected_unit":
        scope["roots"] = ["demo::f"]
    proof: dict[str, Any] = {
        "source_root": ".",
        "specification": f"{spec_module}.specs",
        "theorem": "Proof.verify",
        "sources": sources
        if sources is not None
        else [
            {"module": spec_module, "path": f"{spec_module}.lean", "role": "specification"},
            {"module": "Proof", "path": "Proof.lean", "role": "proof"},
        ],
    }
    proof.update(proof_extra or {})
    return {
        "schema_version": 1,
        "compilation": compilation
        or {
            "source_root": ".",
            "crate_root": "src/lib.rs",
            "crate_name": "demo",
            "source_files": ["src/lib.rs"],
        },
        "scope": scope,
        "proof": proof,
    }


class SpecLockTests(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def write_case(
        self,
        sub: str,
        req: dict[str, Any] | str,
        *,
        spec_text: str = "def specs := 1\n",
        proof_text: str = "theorem verify := ()\n",
    ) -> Path:
        d = self.root / sub
        d.mkdir()
        (d / "Spec.lean").write_text(spec_text, encoding="utf-8")
        (d / "Proof.lean").write_text(proof_text, encoding="utf-8")
        text = req if isinstance(req, str) else json.dumps(req)
        (d / "request.json").write_text(text, encoding="utf-8")
        return d / "request.json"

    def lock(self, mut: Path) -> tuple[bool, str]:
        return audit_spec.verify_spec_lock(self.root / "base/request.json", mut)

    def test_identical_requests_lock(self) -> None:
        self.write_case("base", _request())
        locked, msg = self.lock(self.write_case("same", _request()))
        self.assertTrue(locked, msg)
        no_base, msg2 = audit_spec.verify_spec_lock(None, self.root / "same/request.json")
        self.assertFalse(no_base)
        self.assertIn("baseline", msg2)

    def test_program_location_may_differ_but_semantics_may_not(self) -> None:
        self.write_case("base", _request())
        moved = _request(
            compilation={
                "source_root": "../elsewhere",
                "crate_root": "src/main_lib.rs",
                "crate_name": "demo",
                "source_files": ["src/main_lib.rs", "src/extra.rs"],
                "panic": "unwind",
                "edition": "2024",
            }
        )
        self.assertTrue(self.lock(self.write_case("moved", moved))[0])
        for i, (key, val) in enumerate(
            (
                ("panic", "abort"),
                ("overflow_checks", True),
                ("cfg", ["feature=\"x\""]),
                ("env", {"K": "V"}),
                ("edition", "2021"),
                ("crate_type", "bin"),
                ("crate_name", "other"),
                ("stdlib_crate", "core"),
            )
        ):
            req = _request()
            req["compilation"][key] = val
            locked, msg = self.lock(self.write_case(f"flag{i}", req))
            self.assertFalse(locked, key)
            self.assertIn("compilation", msg, key)

    def test_spec_proof_and_module_changes_unlock(self) -> None:
        self.write_case("base", _request())
        locked, msg = self.lock(self.write_case("spec", _request(), spec_text="def specs := 2\n"))
        self.assertFalse(locked)
        self.assertIn("specification source SHA-256", msg)
        locked, msg = self.lock(
            self.write_case("proof", _request(), proof_text="theorem verify := 1\n")
        )
        self.assertFalse(locked)
        self.assertIn("shipped proof source SHA-256", msg)
        locked, msg = self.lock(
            self.write_case("thm", _request(proof_extra={"theorem": "Proof.other"}))
        )
        self.assertFalse(locked)
        self.assertIn("proof.theorem", msg)
        locked, msg = self.lock(
            self.write_case(
                "smod",
                _request(
                    proof_extra={
                        "specification": "Spec.Inner.specs",
                        "specification_module": "Spec",
                    }
                ),
            )
        )
        self.assertFalse(locked)
        locked, msg = self.lock(self.write_case("scope", _request(scope_kind="crate")))
        self.assertFalse(locked)
        self.assertIn("scope", msg)

    def test_malformed_requests_fail_closed(self) -> None:
        self.write_case("base", _request())
        dup = json.dumps(_request())[:-1] + ', "scope": {"kind": "crate"}}'
        locked, msg = self.lock(self.write_case("dup", dup))
        self.assertFalse(locked)
        self.assertIn("duplicate JSON key", msg)
        two = _request(
            sources=[
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Spec", "path": "Proof.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"},
            ]
        )
        locked, msg = self.lock(self.write_case("twice", two))
        self.assertFalse(locked)
        self.assertIn("duplicate proof source module", msg)
        no_spec_mod = _request(proof_extra={"specification": "Other.specs"})
        locked, msg = self.lock(self.write_case("nospecmod", no_spec_mod))
        self.assertFalse(locked)
        self.assertIn("specification module Other", msg)
        extra_key = _request()
        extra_key["proof"]["sources"][0]["extra"] = 1
        self.assertFalse(self.lock(self.write_case("extrakey", extra_key))[0])

    def test_symlinked_source_inside_root_is_rejected(self) -> None:
        self.write_case("base", _request())
        mut = self.write_case("link", _request())
        (mut.parent / "Spec.lean").unlink()
        (mut.parent / "real").mkdir()
        (mut.parent / "real/Spec.lean").write_text("def specs := 1\n", encoding="utf-8")
        (mut.parent / "Spec.lean").symlink_to(mut.parent / "real/Spec.lean")
        locked, msg = self.lock(mut)
        self.assertFalse(locked)
        self.assertIn("symlink", msg)
        dir_link = _request(
            sources=[
                {"module": "Spec", "path": "alias/Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"},
            ]
        )
        mut2 = self.write_case("dirlink", dir_link)
        (mut2.parent / "alias").symlink_to(mut2.parent)
        locked, msg = self.lock(mut2)
        self.assertFalse(locked)
        self.assertIn("symlink", msg)

    def test_defaults_and_explicit_specification_module(self) -> None:
        req = _request()
        del req["proof"]["specification"]
        del req["proof"]["theorem"]
        self.write_case("base", req)
        self.assertTrue(self.lock(self.write_case("dflt", req))[0])
        locked = audit_spec.load_locked_request(self.root / "dflt/request.json")
        self.assertEqual(locked.specification, "Spec.specs")
        self.assertEqual(locked.specification_module, "Spec")
        self.assertEqual(locked.theorem_module, "Proof")
        explicit = _request(
            proof_extra={"specification": "Specs.Demo.specs", "specification_module": "Spec"}
        )
        d = self.root / "explicit"
        d.mkdir()
        (d / "Spec.lean").write_text("x", encoding="utf-8")
        (d / "Proof.lean").write_text("y", encoding="utf-8")
        (d / "request.json").write_text(json.dumps(explicit), encoding="utf-8")
        got = audit_spec.load_locked_request(d / "request.json")
        self.assertEqual(got.specification_module, "Spec")


class SandboxTests(unittest.TestCase):
    def test_argv_policy(self) -> None:
        sb = audit_spec.LeanSandbox(Path("/usr/bin/bwrap"))
        argv = sb.argv(
            ["/tc/bin/lean", "x.lean"],
            ro=[Path("/stage/lib"), Path("/tc")],
            rw=[Path("/stage/out/1")],
            cwd=Path("/stage/src"),
            env={"PATH": "/tc/bin"},
        )
        joined = " ".join(argv)
        for flag in ("--unshare-all", "--disable-userns", "--die-with-parent",
                     "--clearenv", "--cap-drop ALL", "--tmpfs /"):
            self.assertIn(flag, joined)
        self.assertIn("--ro-bind /stage/lib /stage/lib", joined)
        self.assertIn("--bind /stage/out/1 /stage/out/1", joined)
        self.assertNotIn("--bind /stage/lib", joined)
        self.assertEqual(argv[argv.index("--") + 1:], ["/tc/bin/lean", "x.lean"])
        with self.assertRaises(ValueError):
            sb.argv(["x"], ro=[Path("rel")], rw=[], cwd=Path("/"), env={})

    def test_probe_fails_closed_without_bwrap(self) -> None:
        with self.assertRaises(audit_spec.SandboxUnavailable):
            with tempfile.TemporaryDirectory() as tmp:
                audit_spec.LeanSandbox.probe((Path(tmp) / "bwrap",))

    def test_lean_env_is_allowlisted(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            lean = _write_exec(Path(tmp) / "tc/bin/lean", "#!/bin/sh\n")
            (Path(tmp) / "tc/lib/lean").mkdir(parents=True)
            with mock.patch.dict(
                os.environ,
                {"ACTIONS_RUNTIME_TOKEN": "s3cret", "LD_PRELOAD": "/x.so", "LEAN_PATH": "/evil"},
            ):
                env = audit_spec._lean_env(lean, Path("/stage/lib"))
            self.assertEqual(
                set(env), {"PATH", "HOME", "TMPDIR", "LANG", "LC_ALL", "LEAN_SYSROOT", "LEAN_PATH"}
            )
            self.assertEqual(env["LEAN_PATH"], "/stage/lib")
            self.assertTrue(env["PATH"].startswith(str(lean.parent)))

    def test_real_bwrap_blocks_lib_writes_env_and_host_files(self) -> None:
        """`[real measurement]` of the `bwrap` policy (skipped without bwrap)."""
        try:
            sandbox = audit_spec.LeanSandbox.probe()
        except audit_spec.SandboxUnavailable as exc:
            self.skipTest(str(exc))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            secret = root / "host-secret.txt"
            secret.write_text("secret", encoding="utf-8")
            # Mimics `lean -DwarningAsError=true -R <root> -o <out> <src>`.
            lean = _write_exec(
                root / "tc/bin/lean",
                f"""#!/bin/sh
out="$5"
fail() {{ echo "$1" >&2; exit 1; }}
( echo pwned > "$LEAN_PATH/Expected.olean" ) 2>/dev/null && fail LIB_WRITABLE
[ -z "$ACTIONS_RUNTIME_TOKEN" ] || fail TOKEN_LEAKED
[ -e "{secret}" ] && fail HOST_VISIBLE
[ -n "$(ls -A "{Path.home()}" 2>/dev/null)" ] && fail HOME_VISIBLE
echo planted > "$(dirname "$out")/Expected.olean"
echo olean > "$out"
""",
            )
            stage = audit_spec._LeanStage(
                sandbox=sandbox,
                lean_bin=lean,
                stage_dir=root / "stage",
                lean_memory_mb=None,
                timeout=60,
            )
            stage.lib_dir.mkdir(parents=True)
            (stage.lib_dir / "Expected.olean").write_text("exp", encoding="utf-8")
            src_dir = root / "stage/src"
            src_dir.mkdir()
            (src_dir / "PoleBRefute.lean").write_text("prelude\n", encoding="utf-8")
            with mock.patch.dict(os.environ, {"ACTIONS_RUNTIME_TOKEN": "s3cret"}):
                err = stage.compile(
                    module="PoleBRefute",
                    src=src_dir / "PoleBRefute.lean",
                    root=src_dir,
                    overwrite=False,
                )
            self.assertIsNone(err)
            self.assertEqual(
                (stage.lib_dir / "Expected.olean").read_text(encoding="utf-8"), "exp"
            )
            self.assertEqual(
                (stage.lib_dir / "PoleBRefute.olean").read_text(encoding="utf-8"),
                "olean\n",
            )


class StagePlanTests(unittest.TestCase):
    def test_missing_mirwp_execution_is_compiled_from_theory(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            theory = root / "theory"
            (theory / "Anneal/Diag").mkdir(parents=True)
            (theory / "Anneal/MirWp").mkdir(parents=True)
            (theory / "Anneal/Diag/ConcreteRefute.lean").write_text(
                "module\nprelude\npublic import Init.NotationExtra\n"
                "public import Trusted.MirAst\npublic import Anneal.MirWp.Core\n"
                "public import Anneal.MirWp.Execution\n",
                encoding="utf-8",
            )
            (theory / "Anneal/MirWp/Core.lean").write_text(
                "module\nprelude\npublic import Trusted.MirAst\n", encoding="utf-8"
            )
            (theory / "Anneal/MirWp/Execution.lean").write_text(
                "module\n/- doc -/\nprelude\npublic import\n  Anneal.MirWp.Core\n"
                'def s := "x"\n',
                encoding="utf-8",
            )
            lib = root / "lib"
            (lib / "Trusted").mkdir(parents=True)
            (lib / "Trusted/MirAst.olean").write_text("t", encoding="utf-8")
            plan = audit_spec.concrete_refute_build_plan(lib, (theory,))
            self.assertEqual(
                [m for m, _, _ in plan],
                ["Anneal.MirWp.Core", "Anneal.MirWp.Execution", "Anneal.Diag.ConcreteRefute"],
            )
            (lib / "Anneal/MirWp").mkdir(parents=True)
            (lib / "Anneal/MirWp/Core.olean").write_text("c", encoding="utf-8")
            plan = audit_spec.concrete_refute_build_plan(lib, (theory,))
            self.assertEqual(
                [m for m, _, _ in plan],
                ["Anneal.MirWp.Execution", "Anneal.Diag.ConcreteRefute"],
            )
            (lib / "Trusted/MirAst.olean").unlink()
            with self.assertRaises(audit_spec.StageError):
                audit_spec.concrete_refute_build_plan(lib, (theory,))


class EndToEndHarnessTests(unittest.TestCase):
    """Drives `audit_case` with fake `cargo-anneal`/`lean` binaries."""

    def _build_fixture(self, root: Path, *, scope_kind: str = "selected_unit") -> dict[str, Any]:
        theory = root / "theory"
        (theory / "Anneal/Diag").mkdir(parents=True)
        (theory / "Anneal/MirWp").mkdir(parents=True)
        # As in the real file, `ConcreteRefute` imports `Anneal.MirWp.*`,
        # which the fake export below omits; `Anneal.ExtraHelper` is only
        # imported when a witness explicitly requests it.
        (theory / "Anneal/Diag/ConcreteRefute.lean").write_text(
            "module\nprelude\npublic import Anneal.MirWp.Execution\n", encoding="utf-8"
        )
        (theory / "Anneal/MirWp/Execution.lean").write_text(
            "module\nprelude\n", encoding="utf-8"
        )
        (theory / "Anneal/ExtraHelper.lean").write_text(
            "module\nprelude\n", encoding="utf-8"
        )

        for name, body_flag in (("base", "good"), ("mut", "bad")):
            d = root / name
            d.mkdir()
            (d / "Spec.lean").write_text("module\nprelude\ndef specs := True\n", encoding="utf-8")
            (d / "Proof.lean").write_text("module\nprelude\n", encoding="utf-8")
            (d / "marker.txt").write_text(body_flag, encoding="utf-8")
            (d / "request.json").write_text(
                json.dumps(_request(scope_kind=scope_kind)), encoding="utf-8"
            )

        witness_hdr = "module\nprelude\npublic import Expected\n"
        files = {
            "nonvac": witness_hdr + "-- NonVacuity\n",
            "poleb_good": witness_hdr + "-- GOOD_POLE_B\n",
            "poleb_weak": witness_hdr + "-- WEAK_SPEC\n",
            "poleb_sorry": witness_hdr + "-- SORRY_POLE_B\n",
            "poleb_fault": witness_hdr + "-- FAULT_BAN_POLE_B\n",
            "poleb_spoof": "prelude\naxiom «does not depend on any axioms» : False\n",
            "poleb_forge": "prelude\nimport\nLean\ntheorem refute : True := by_elab pure default\n",
            "poleb_nonmodule": "prelude\nimport Expected\n-- GOOD_POLE_B\n",
        }
        paths = {}
        for key, text in files.items():
            paths[key] = root / f"{key}.lean"
            paths[key].write_text(text, encoding="utf-8")

        verified = audit_spec.CLEAN_VERIFIED_STATUS[scope_kind]
        cli = _write_exec(
            root / "fake-cargo-anneal",
            f"""#!{sys.executable}
import json, os, pathlib, sys
args = sys.argv[1:]
assert "ACTIONS_RUNTIME_TOKEN" not in os.environ
req = pathlib.Path(args[args.index("--request") + 1])
art = pathlib.Path(args[args.index("--artifacts") + 1])
marker = (req.parent / "marker.txt").read_text().strip()
override = (req.parent / "receipt.json")
(art / "generated").mkdir(parents=True, exist_ok=True)
exp_override = (req.parent / "expected_override.txt")
(art / "generated/Expected.lean").write_text(
    exp_override.read_text(encoding="utf-8") if exp_override.is_file() else "module\\nprelude\\n",
    encoding="utf-8",
)
(art / "lean-lib").mkdir(parents=True, exist_ok=True)
(art / "lean-lib/Trusted/Framework").mkdir(parents=True, exist_ok=True)
for mod in ("Expected", "Captured", "Spec",
            "Trusted/MirAst", "Trusted/MirModel", "Trusted/MirSemantics",
            "Trusted/Framework", "Trusted/Framework/Instances", "Trusted/Framework/Bridge"):
    (art / "lean-lib" / (mod + ".olean")).write_text(mod, encoding="utf-8")
leaked_suffix = (req.parent / "leak_suffix.txt")
if leaked_suffix.exists():
    sfx = leaked_suffix.read_text().strip()
    (art / "lean-lib" / ("Proof" + sfx)).write_text("leaked", encoding="utf-8")
if override.exists():
    print(override.read_text())
    raise SystemExit(0)
if marker == "good":
    (art / "lean-lib/Proof.olean").write_text("proof", encoding="utf-8")
    print(json.dumps({{"schema_version": 3, "status": {verified!r}, "taint_reasons": [],
                      "elaboration_sandbox": "linux_bwrap", "deferred": [],
                      "spec_warnings": []}}))
    raise SystemExit(0)
print({json.dumps(json.dumps(_failure_receipt(detail="Proof.verify mismatch")))})
raise SystemExit(1)
""",
        )
        lean = _write_exec(
            root / "tc/bin/lean",
            f"""#!{sys.executable}
import json, os, pathlib, sys
assert "ACTIONS_RUNTIME_TOKEN" not in os.environ
if "--run" in sys.argv:
    assert "LEAN_PATH" not in os.environ
    run_idx = sys.argv.index("--run")
    script_text = pathlib.Path(sys.argv[run_idx + 1]).read_text(encoding="utf-8")
    for req_tok in ("import Lean", "toKernelEnv.replay", "auditCheckOrigin",
                    "nv_claim", "AUDIT_SPEC_AXIOMS:"):
        assert req_tok in script_text, req_tok
    args = sys.argv[run_idx + 2:]
    lib, module, decl, nonce, mode = args[:5]
    if mode == "spec_contracts":
        assert module == "Expected", module
        contracts_override = pathlib.Path({str(root)!r}) / "spec_contracts_override.json"
        payload = (
            json.loads(contracts_override.read_text(encoding="utf-8"))
            if contracts_override.exists()
            else {{"vacuous_reasons": [], "named_contracts": []}}
        )
        print(f"AUDIT_SPEC_CONTRACTS:{{nonce}}:{{json.dumps(payload)}}")
        raise SystemExit(0)
    assert decl == "__auditSpecCheck", decl
    lib_dir = pathlib.Path(lib)
    if module == "PoleBVerify":
        assert mode in ("not_spec_prop", "not_claim", "nv_claim_not"), mode
        if mode == "nv_claim_not":
            assert (lib_dir / "AuditSpecPoleBClaim.olean").is_file()
        ref_olean = (lib_dir / "PoleBRefute.olean").read_text(encoding="utf-8")
        if "INSPECTOR_MALFORMED" in ref_olean:
            print("garbage without nonce")
            raise SystemExit(0)
        if "FAULT_BAN_POLE_B" in ref_olean:
            print(f"AUDIT_SPEC_FAULT_BAN:{{nonce}}:functional Pole B fault ban")
            raise SystemExit(1)
        axioms = ["propext", "sorryAx"] if "SORRY_POLE_B" in ref_olean else ["propext"]
    else:
        assert module == "NonVacuityVerify", module
        assert mode == "nv_claim", mode
        assert args[5:8] == ["AuditSpecNvClaim.claim@AuditSpecNvClaim",
                             "Spec.specs@Spec", "Captured.program@Captured"], args
        assert len(args) in (8, 9), args
        assert (lib_dir / "AuditSpecNvClaim.olean").is_file()
        nv_olean = (lib_dir / "NonVacuity.olean").read_text(encoding="utf-8")
        if "INSPECTOR_MALFORMED" in nv_olean:
            print("garbage without nonce")
            raise SystemExit(0)
        axioms = []
    print(f"AUDIT_SPEC_AXIOMS:{{nonce}}:{{json.dumps(axioms)}}")
    raise SystemExit(0)
lib = pathlib.Path(os.environ["LEAN_PATH"])
out = pathlib.Path(sys.argv[sys.argv.index("-o") + 1])
src = pathlib.Path(sys.argv[-1])
text = src.read_text(encoding="utf-8")
if src.name == "AuditSpecNvClaim.lean":
    assert ("Trusted.MirSemantics.ValidEntryArgs" in text
            or "Trusted.Framework.NonVacuousEntry" in text), text
    assert "Anneal.Diag.ConcreteRefute" not in text, text
for line in text.splitlines():
    if line.startswith(("import ", "public import ")):
        dep = line.split()[-1]
        assert (lib / (dep.replace(".", "/") + ".olean")).is_file(), dep
if "SIGKILL_ME" in text:
    os.kill(os.getpid(), 9)
if "MAX_HEARTBEATS_ME" in text:
    print("error: (deterministic) timeout at `whnf`, maximum number of heartbeats (200000) has been reached (use 'set_option maxHeartbeats <num>' to set the limit)", file=sys.stderr)
    raise SystemExit(1)
if "UNKNOWN_IDENT_ME" in text:
    print("error(lean.unknownIdentifier): Unknown identifier `renamedLemma`", file=sys.stderr)
    raise SystemExit(1)
if "LINTER_WARN_ME" in text:
    print("error: Variable name `unused` is not explicitly referenced.\\nNote: This linter can be disabled with `set_option linter.unusedVariables false`", file=sys.stderr)
    raise SystemExit(1)
if "WEAK_SPEC" in text:
    print("error: type mismatch proving False", file=sys.stderr)
    raise SystemExit(1)
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text("olean:" + src.name + "\\n" + text, encoding="utf-8")
""",
        )
        capture = _write_exec(root / "fake-capture", "#!/bin/sh\nexit 0\n")
        sysroot = root / "sysroot"
        sysroot.mkdir()
        sandbox = DirectSandbox()
        common = dict(
            baseline_request=root / "base/request.json",
            mutant_request=root / "mut/request.json",
            nonvacuity_path=paths["nonvac"],
            cli=cli,
            capture=capture,
            sysroot=sysroot,
            lean=lean,
            theory_root=theory,
            artifacts_root=root / "artifacts",
            sandbox=sandbox,
        )
        return {"paths": paths, "common": common, "sandbox": sandbox, "root": root}

    def test_adequate_vs_vacuous_and_cheats(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict(
            os.environ, {"ACTIONS_RUNTIME_TOKEN": "s3cret"}
        ):
            fx = self._build_fixture(Path(tmp))
            p, common = fx["paths"], fx["common"]
            good = audit_spec.audit_case(name="good", pole_b_path=p["poleb_good"], **common)
            self.assertEqual(good.classification, "adequate", good.detail)
            self.assertTrue(good.dual_polar_adequate)
            self.assertTrue(good.baseline_verified)
            self.assertTrue(good.pre_non_vacuous)
            self.assertTrue(good.pole_b["kernel_replayed"])

            # Every Lean process ran with an allowlisted env and no writable
            # view of the staged library.
            calls = fx["sandbox"].calls
            self.assertTrue(calls)
            for call in calls:
                self.assertNotIn("ACTIONS_RUNTIME_TOKEN", call["env"])
                for rw in call["rw"]:
                    self.assertIn("out", rw.parts)
                    for ro in call["ro"]:
                        self.assertFalse(ro.is_relative_to(rw), (ro, rw))
            compiled = [c["cmd"][-1] for c in calls if "-o" in c["cmd"]]
            self.assertTrue(any(s.endswith("Anneal/MirWp/Execution.lean") for s in compiled))

            weak = audit_spec.audit_case(name="weak", pole_b_path=p["poleb_weak"], **common)
            self.assertFalse(weak.dual_polar_adequate)
            self.assertTrue(weak.pole_a_clean_reject)
            self.assertEqual(weak.classification, "vacuous_spec_false_kill")

            cheated = audit_spec.audit_case(name="sorry", pole_b_path=p["poleb_sorry"], **common)
            self.assertFalse(cheated.pole_b_refuted)
            self.assertIn("sorryAx", cheated.detail)

            for key in ("poleb_spoof", "poleb_forge"):
                res = audit_spec.audit_case(name=key, pole_b_path=p[key], **common)
                self.assertFalse(res.pole_b_refuted, key)
                self.assertIn("rejected by lint", res.detail, key)

            mismatch = audit_spec.audit_case(
                name="nonmodule", pole_b_path=p["poleb_nonmodule"], **common
            )
            self.assertFalse(mismatch.pole_b_refuted)
            self.assertIn("must start with `module`", mismatch.detail)

            for bad_name in ("/", "..", "../..", "a/b"):
                with self.assertRaises(ValueError, msg=bad_name):
                    audit_spec.audit_case(name=bad_name, pole_b_path=p["poleb_good"], **common)
            with self.assertRaises(ValueError):
                audit_spec.audit_case(
                    name="inject",
                    pole_b_path=p["poleb_good"],
                    pole_b_decl='PoleBRefute.refute\n#print "x"',
                    **common,
                )
            unlocked = audit_spec.audit_case(
                name="no_baseline",
                pole_b_path=p["poleb_good"],
                **dict(common, baseline_request=None),
            )
            self.assertEqual(unlocked.classification, "spec_unlocked")

    def test_crate_scope_baseline_uses_crate_verified(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp), scope_kind="crate")
            res = audit_spec.audit_case(
                name="crate", pole_b_path=fx["paths"]["poleb_good"], **fx["common"]
            )
            self.assertTrue(res.baseline_verified, res.detail)
            self.assertEqual(res.classification, "adequate", res.detail)

    def test_unclean_baseline_receipts_fail(self) -> None:
        for receipt in (
            _verified_receipt("tainted_selected_unit_verified"),
            _verified_receipt("crate_verified"),
            dict(_verified_receipt(), elaboration_sandbox=None),
            dict(_verified_receipt(), spec_warnings=["unsupported item skipped"]),
            {k: v for k, v in _verified_receipt().items() if k != "spec_warnings"},
            {k: v for k, v in _verified_receipt().items() if k != "taint_reasons"},
        ):
            with tempfile.TemporaryDirectory() as tmp:
                fx = self._build_fixture(Path(tmp))
                (fx["root"] / "base/receipt.json").write_text(json.dumps(receipt))
                res = audit_spec.audit_case(
                    name="b", pole_b_path=fx["paths"]["poleb_good"], **fx["common"]
                )
                self.assertEqual(res.classification, "baseline_failed", receipt)
                self.assertFalse(res.baseline_verified)

    def test_nonvacuity_witness_is_required(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp))
            res = audit_spec.audit_case(
                name="nonv",
                pole_b_path=fx["paths"]["poleb_good"],
                **dict(fx["common"], nonvacuity_path=None),
            )
            self.assertFalse(res.dual_polar_adequate)
            self.assertEqual(res.classification, "nonvacuity_missing")
            self.assertFalse(audit_spec.matches_expectation(res, False))

    def test_negative_expectations_need_semantic_verdicts(self) -> None:
        def res(classification: str) -> audit_spec.CaseResult:
            return audit_spec.CaseResult(
                name="x", baseline_verified=None, spec_locked=True,
                pre_non_vacuous=None, pole_a_clean_reject=False,
                pole_b_refuted=False, dual_polar_adequate=False,
                classification=classification, detail="", pole_a={}, pole_b={},
            )
        for cls in ("vacuous_spec_false_kill", "pre_vacuous", "mutant_verified"):
            self.assertTrue(audit_spec.matches_expectation(res(cls), False), cls)
            self.assertFalse(audit_spec.matches_expectation(res(cls), True), cls)
        for cls in ("baseline_failed", "spec_unlocked", "crash_masquerade",
                    "resource_limit", "malformed_output", "unexpected_failure",
                    "pole_b_error", "nonvacuity_error", "nonvacuity_missing"):
            self.assertFalse(audit_spec.matches_expectation(res(cls), False), cls)

    def test_artifacts_dir_never_replaces_inputs_or_foreign_dirs(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp))
            root = fx["root"]
            # A case directory that is (or contains) an input is refused.
            for art_root, name in ((root, "base"), (root.parent, root.name)):
                with self.assertRaises(ValueError, msg=name):
                    audit_spec.audit_case(
                        name=name,
                        pole_b_path=fx["paths"]["poleb_good"],
                        **dict(fx["common"], artifacts_root=art_root),
                    )
            self.assertTrue((root / "base/request.json").is_file())
            foreign = root / "artifacts/keep"
            foreign.mkdir(parents=True)
            (foreign / "precious.txt").write_text("x", encoding="utf-8")
            with self.assertRaises(ValueError):
                audit_spec.audit_case(
                    name="keep", pole_b_path=fx["paths"]["poleb_good"], **fx["common"]
                )
            self.assertTrue((foreign / "precious.txt").is_file())
            # Re-running a case replaces only its own marked directory.
            for _ in range(2):
                res = audit_spec.audit_case(
                    name="rerun", pole_b_path=fx["paths"]["poleb_good"], **fx["common"]
                )
                self.assertEqual(res.classification, "adequate", res.detail)

    def test_memory_cap_reaches_every_lean_process(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp))
            res = audit_spec.audit_case(
                name="mem",
                pole_b_path=fx["paths"]["poleb_good"],
                lean_memory_mb=2048,
                **fx["common"],
            )
            self.assertEqual(res.classification, "adequate", res.detail)
            calls = fx["sandbox"].calls
            self.assertTrue(calls)
            for call in calls:
                self.assertEqual(call["cmd"][1:3], ["-M", "2048"], call["cmd"])

    def test_missing_theory_dependency_is_a_structured_error(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp))
            (fx["common"]["theory_root"] / "Anneal/MirWp/Execution.lean").unlink()
            res = audit_spec.audit_case(
                name="nodep", pole_b_path=fx["paths"]["poleb_good"], **fx["common"]
            )
            self.assertEqual(res.classification, "nonvacuity_error", res.detail)
            self.assertIn("Anneal.MirWp.Execution", res.detail)
            self.assertTrue(res.nonvacuity["infrastructure_error"])

    def test_infrastructure_failures_never_satisfy_negative_expectations(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp))
            root, p, common = fx["root"], fx["paths"], fx["common"]
            hdr = "module\nprelude\npublic import Expected\n"
            for name, body in (
                ("sigkill", hdr + "-- SIGKILL_ME\n"),
                ("hb", hdr + "-- MAX_HEARTBEATS_ME\n"),
                ("bad_insp", hdr + "-- INSPECTOR_MALFORMED\n"),
                ("unknown_id", hdr + "-- UNKNOWN_IDENT_ME\n"),
                ("linter_warn", hdr + "-- LINTER_WARN_ME\n"),
                ("missing_anneal", hdr + "public import Anneal.NoSuchMod\n"),
                ("extra_anneal", hdr + "public import Anneal.ExtraHelper\n-- GOOD_POLE_B\n"),
            ):
                p[name] = root / f"{name}.lean"
                p[name].write_text(body, encoding="utf-8")

            # A witness importing a pruned `Anneal.*` module stages it cleanly.
            extra_ok = audit_spec.audit_case(
                name="c_extra_anneal", pole_b_path=p["extra_anneal"], **common
            )
            self.assertEqual(extra_ok.classification, "adequate", extra_ok.detail)

            for key in ("sigkill", "hb", "bad_insp", "unknown_id", "linter_warn",
                        "missing_anneal", "poleb_sorry",
                        "poleb_spoof", "poleb_forge", "poleb_nonmodule"):
                res = audit_spec.audit_case(name=f"c_{key}", pole_b_path=p[key], **common)
                self.assertEqual(res.classification, "pole_b_error", (key, res))
                self.assertTrue(res.pole_b["infrastructure_error"], key)
                self.assertFalse(audit_spec.matches_expectation(res, False), key)

            for nv_key in ("bad_insp", "unknown_id", "linter_warn", "missing_anneal"):
                nv_bad = audit_spec.audit_case(
                    name=f"nv_{nv_key}",
                    pole_b_path=p["poleb_good"],
                    **dict(common, nonvacuity_path=p[nv_key]),
                )
                self.assertEqual(nv_bad.classification, "nonvacuity_error", (nv_key, nv_bad))
                self.assertFalse(audit_spec.matches_expectation(nv_bad, False), nv_key)

            # Timeouts during witness compile and during axiom inspection are
            # classified as `*_error`, never as semantic inadequacy verdicts.
            class TimeoutOnTargetSandbox(DirectSandbox):
                def __init__(self, trigger: str) -> None:
                    super().__init__()
                    self.trigger = trigger

                def run(self, cmd, *, ro, rw, cwd, env, timeout):  # type: ignore[no-untyped-def]
                    joined = " ".join(cmd)
                    if self.trigger in joined:
                        raise subprocess.TimeoutExpired(cmd=cmd, timeout=timeout)
                    return super().run(cmd, ro=ro, rw=rw, cwd=cwd, env=env, timeout=timeout)

            for trig, want_cls in (
                ("AuditSpecInspect.lean", "nonvacuity_error"),
                ("PoleBRefute.lean", "pole_b_error"),
                ("PoleBVerify.lean", "pole_b_error"),
            ):
                res_t = audit_spec.audit_case(
                    name=f"to_{want_cls}_{trig[:5]}",
                    pole_b_path=p["poleb_good"],
                    **dict(common, sandbox=TimeoutOnTargetSandbox(trig)),
                )
                self.assertEqual(res_t.classification, want_cls, res_t.detail)
                self.assertFalse(audit_spec.matches_expectation(res_t, False), trig)

    def test_leaked_compiled_proof_artifacts_rejected_in_pole_b(self) -> None:
        for suffix in (".olean", ".olean.private", ".olean.server", ".ilean"):
            with tempfile.TemporaryDirectory() as tmp:
                fx = self._build_fixture(Path(tmp))
                (fx["root"] / "mut/leak_suffix.txt").write_text(suffix, encoding="utf-8")
                res = audit_spec.audit_case(
                    name="leak", pole_b_path=fx["paths"]["poleb_good"], **fx["common"]
                )
                self.assertEqual(res.classification, "pole_b_error", (suffix, res.detail))
                self.assertIn("Proof" + suffix, res.detail)
                self.assertTrue(res.pole_b["infrastructure_error"])
                self.assertFalse(audit_spec.matches_expectation(res, False))

    def test_timeouts_and_invalid_utf8_do_not_crash_suite_json_out(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp))
            root, p, common = fx["root"], fx["paths"], fx["common"]
            # Bad UTF-8 on Pole A stdout/stderr -> `malformed_output`.
            bad_cli = _write_exec(
                root / "bad-utf8-cli",
                f"""#!{sys.executable}
import json, pathlib, sys
args = sys.argv[1:]
req = pathlib.Path(args[args.index("--request") + 1])
art = pathlib.Path(args[args.index("--artifacts") + 1])
marker = (req.parent / "marker.txt").read_text().strip()
(art / "generated").mkdir(parents=True, exist_ok=True)
(art / "generated/Expected.lean").write_text("module\\nprelude\\n", encoding="utf-8")
(art / "lean-lib/Trusted").mkdir(parents=True, exist_ok=True)
for mod in ("Expected", "Captured", "Spec",
            "Trusted/MirAst", "Trusted/MirModel", "Trusted/MirSemantics"):
    (art / "lean-lib" / (mod + ".olean")).write_text(mod, encoding="utf-8")
if marker == "good":
    print(json.dumps({{"schema_version": 3, "status": "selected_unit_verified",
                      "taint_reasons": [], "elaboration_sandbox": "linux_bwrap",
                      "deferred": [], "spec_warnings": []}}))
    raise SystemExit(0)
sys.stdout.buffer.write(b"\\xff\\xfe\\xfd")
raise SystemExit(1)
""",
            )
            res_utf8 = audit_spec.audit_case(
                name="bad_utf8",
                pole_b_path=p["poleb_good"],
                **dict(common, cli=bad_cli),
            )
            self.assertEqual(res_utf8.classification, "malformed_output", res_utf8.detail)
            self.assertFalse(audit_spec.matches_expectation(res_utf8, False))

            with mock.patch.object(
                audit_spec.anneal_ci_lib,
                "run_cargo_anneal_verify",
                side_effect=subprocess.TimeoutExpired(cmd=["cli"], timeout=1.0),
            ):
                res_bto = audit_spec.audit_case(
                    name="base_to", pole_b_path=p["poleb_good"], **common
                )
            self.assertEqual(res_bto.classification, "baseline_failed")
            self.assertFalse(audit_spec.matches_expectation(res_bto, False))

            orig_run = subprocess.run

            def pole_a_timeout(cmd, *a, **kw):  # type: ignore[no-untyped-def]
                if isinstance(cmd, list) and cmd and str(cmd[0]) == str(common["cli"]):
                    if str(root / "mut") in " ".join(str(x) for x in cmd):
                        raise subprocess.TimeoutExpired(cmd=cmd, timeout=1.0)
                return orig_run(cmd, *a, **kw)

            suite_file = root / "suite.json"
            json_out = root / "report.json"
            suite_file.write_text(
                json.dumps(
                    {
                        "cases": [
                            {
                                "name": "pole_a_to",
                                "baseline_request": str(common["baseline_request"]),
                                "mutant_request": str(common["mutant_request"]),
                                "pole_b": str(p["poleb_good"]),
                                "nonvacuity": str(common["nonvacuity_path"]),
                                "expect_adequate": False,
                            }
                        ]
                    }
                ),
                encoding="utf-8",
            )
            with (
                mock.patch.object(
                    audit_spec.LeanSandbox, "probe", return_value=fx["sandbox"]
                ),
                mock.patch("subprocess.run", side_effect=pole_a_timeout),
            ):
                rc = audit_spec.main(
                    [
                        "--suite",
                        str(suite_file),
                        "--cli",
                        str(common["cli"]),
                        "--capture",
                        str(common["capture"]),
                        "--sysroot",
                        str(common["sysroot"]),
                        "--lean",
                        str(common["lean"]),
                        "--theory-root",
                        str(common["theory_root"]),
                        "--json-out",
                        str(json_out),
                    ]
                )
            self.assertEqual(rc, 1)
            report = json.loads(json_out.read_text(encoding="utf-8"))
            self.assertEqual(report["cases"][0]["classification"], "resource_limit")
            self.assertFalse(report["cases"][0]["matched_expectation"])

    def test_real_lean_axiom_inspector_and_nonvacuity_claim(self) -> None:
        """`[real measurement]` Executes `AXIOM_INSPECTOR_SRC` with real Lean."""
        try:
            sandbox = audit_spec.LeanSandbox.probe()
        except audit_spec.SandboxUnavailable as exc:
            self.skipTest(str(exc))
        anneal_root = Path(__file__).resolve().parent.parent
        tools = audit_spec.anneal_ci_lib.resolve_cli_tools(
            anneal_root, mock.Mock(lean=None), names=("lean",)
        )
        lean_bin = tools.get("lean")
        if lean_bin is None or not Path(lean_bin).is_file():
            cand = Path.home() / ".elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
            lean_bin = cand if cand.is_file() else None
        if lean_bin is None:
            self.skipTest("no real Lean binary found")
        lean_bin = Path(lean_bin).resolve()

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stage = audit_spec._LeanStage(
                sandbox=sandbox,
                lean_bin=lean_bin,
                stage_dir=root / "stage",
                lean_memory_mb=2048,
                timeout=120.0,
            )
            stage.lib_dir.mkdir(parents=True)
            src = root / "src"
            src.mkdir()

            def write_and_compile(mod: str, text: str) -> None:
                f = src / (mod.replace(".", "/") + ".lean")
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text(text, encoding="utf-8")
                err = stage.compile(module=mod, src=f, root=src, overwrite=True)
                self.assertIsNone(err, (mod, err))

            write_and_compile(
                "Expected",
                "module\nprelude\npublic import Init.Core\n"
                "public section\n@[expose] def Expected.claim : Prop := False\nend\n",
            )
            write_and_compile(
                "PoleBVerify",
                "module\nprelude\npublic import Expected\n"
                "public section\n"
                "theorem __auditSpecCheck : ¬ _root_.Expected.claim := id\nend\n",
            )
            axioms, err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="PoleBVerify",
                decl="__auditSpecCheck",
                inspector_spec=("not_claim", "Expected.claim@Expected"),
            )
            self.assertEqual(err, "")
            self.assertEqual(axioms, ())

            # Wrong origin module is rejected by `auditCheckOrigin`.
            bad_ax, bad_err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="PoleBVerify",
                decl="__auditSpecCheck",
                inspector_spec=("not_claim", "Expected.claim@OtherMod"),
            )
            self.assertIsNone(bad_ax)
            self.assertIn("comes from module Expected", bad_err)

            # `sorryAx` from `Init.Prelude` is reported by the real inspector;
            # any non-foundation axiom (including a spoofed `Classical.choice`
            # or user `axiom`) is rejected directly by origin checking.
            write_and_compile(
                "SorryVerify",
                "module\nprelude\npublic import Init.Core\npublic import Expected\n"
                "public section\n"
                "set_option warn.sorry false in\n"
                "theorem __auditSpecCheck : ¬ _root_.Expected.claim :=\n"
                "  sorryAx (¬ _root_.Expected.claim) false\nend\n",
            )
            s_ax, s_err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="SorryVerify",
                decl="__auditSpecCheck",
                inspector_spec=("not_claim", "Expected.claim@Expected"),
            )
            self.assertEqual(s_err, "")
            self.assertEqual(s_ax, ("sorryAx",))

            write_and_compile(
                "ForeignAxiomVerify",
                "module\nprelude\npublic import Init.Core\npublic import Expected\n"
                "public section\n"
                "axiom mySorry : ¬ _root_.Expected.claim\n"
                "theorem __auditSpecCheck : ¬ _root_.Expected.claim := mySorry\nend\n",
            )
            fa_ax, fa_err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="ForeignAxiomVerify",
                decl="__auditSpecCheck",
                inspector_spec=("not_claim", "Expected.claim@Expected"),
            )
            self.assertIsNone(fa_ax)
            self.assertIn("non-foundation axiom", fa_err)

            # Top-level `propext` spoof when `Init.Core` is omitted.
            write_and_compile(
                "TrueExpected",
                "module\nprelude\npublic import Init.Prelude\n"
                "public section\n@[expose] def TrueExpected.claim : Prop := True\nend\n",
            )
            write_and_compile(
                "RootPropextSpoof",
                "module\nprelude\npublic import Init.Prelude\n"
                "public import TrueExpected\npublic section\n"
                "axiom propext : Not _root_.TrueExpected.claim\n"
                "theorem __auditSpecCheck : Not _root_.TrueExpected.claim := propext\n"
                "end\n",
            )
            rp_ax, rp_err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="RootPropextSpoof",
                decl="__auditSpecCheck",
                inspector_spec=("not_claim", "TrueExpected.claim@TrueExpected"),
            )
            self.assertIsNone(rp_ax)
            self.assertIn("non-foundation axiom", rp_err)

            # Kernel-accelerated primitive spoof (`Nat.gcd`) against a vacuous
            # `TrueExpected.claim := True` compiles with zero axioms in Lean
            # when `Init.Data.Nat.Gcd` is unimported, and MUST be rejected by
            # `AXIOM_INSPECTOR_SRC`.
            write_and_compile(
                "GcdSpoofWitness",
                "module\nprelude\npublic import Init.Core\n"
                "public import TrueExpected\npublic section\n"
                "@[expose] def Nat.gcd (_ _ : Nat) : Nat := 0\n"
                "theorem gcd_two : Nat.gcd 2 2 = 2 := rfl\n"
                "theorem gcd_zero (x y : Nat) : Nat.gcd x y = 0 := rfl\n"
                "theorem __auditSpecCheck : ¬ _root_.TrueExpected.claim := by\n"
                "  intro _\n"
                "  have h : (2 : Nat) = 0 := Eq.trans (Eq.symm gcd_two) (gcd_zero 2 2)\n"
                "  cases h\n"
                "end\n",
            )
            gcd_ax, gcd_err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="GcdSpoofWitness",
                decl="__auditSpecCheck",
                inspector_spec=("not_claim", "TrueExpected.claim@TrueExpected"),
            )
            self.assertIsNone(gcd_ax)
            self.assertIn("reserved kernel namespace", gcd_err)

            # Real Lean `compile_classified` distinguishes non-semantic errors
            # (unknown identifiers, unused-variable linter under
            # `-DwarningAsError=true`) from semantic type mismatches.
            for mod, bad_src, expect_infra in (
                (
                    "RealUnknownIdent",
                    "module\nprelude\npublic import Init.Core\npublic section\n"
                    "theorem t : True := noSuchHelper\nend\n",
                    True,
                ),
                (
                    "RealUnusedVar",
                    "module\nprelude\npublic import Init.Core\npublic section\n"
                    "theorem t : Nat → True := fun unusedX => True.intro\nend\n",
                    True,
                ),
                (
                    "RealTypeMismatch",
                    "module\nprelude\npublic import Init.Core\npublic section\n"
                    "theorem t : False := True.intro\nend\n",
                    False,
                ),
            ):
                f_bad = src / f"{mod}.lean"
                f_bad.write_text(bad_src, encoding="utf-8")
                c_err, is_infra = stage.compile_classified(
                    module=mod, src=f_bad, root=src, overwrite=True
                )
                self.assertIsNotNone(c_err, mod)
                self.assertEqual(is_infra, expect_infra, (mod, c_err))

            # `nv_claim` accepts a `Trusted.*`-only claim and rejects a claim
            # definition referencing an untrusted module.
            write_and_compile(
                "Captured",
                "module\nprelude\npublic import Init.Core\n"
                "public section\n@[expose] def Captured.program : Nat := 0\nend\n",
            )
            write_and_compile(
                "Spec",
                "module\nprelude\npublic import Init.Core\n"
                "public section\n@[expose] def Spec.specs : Nat := 0\nend\n",
            )
            write_and_compile(
                "Trusted.Dummy",
                "module\nprelude\npublic import Init.Core\n"
                "public section\n@[expose] def Trusted.Dummy.ok (a b : Nat) : Prop :=\n"
                "  a = b\nend\n",
            )
            write_and_compile(
                "AuditSpecNvOk",
                "module\nprelude\npublic import Captured\npublic import Spec\n"
                "public import Trusted.Dummy\npublic section\n"
                "@[expose] def AuditSpecNvOk.claim : Prop :=\n"
                "  Trusted.Dummy.ok Captured.program Spec.specs\nend\n",
            )
            write_and_compile(
                "NvOkVerify",
                "module\nprelude\npublic import AuditSpecNvOk\npublic section\n"
                "theorem __auditSpecCheck : _root_.AuditSpecNvOk.claim := rfl\nend\n",
            )
            ok_ax, ok_err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="NvOkVerify",
                decl="__auditSpecCheck",
                inspector_spec=(
                    "nv_claim",
                    "AuditSpecNvOk.claim@AuditSpecNvOk",
                    "Spec.specs@Spec",
                    "Captured.program@Captured",
                ),
            )
            self.assertEqual(ok_err, "")
            self.assertEqual(ok_ax, ())

            write_and_compile(
                "UntrustedHelper",
                "module\nprelude\npublic import Init.Core\n"
                "public section\n@[expose] def UntrustedHelper.vacuous : Prop := True\nend\n",
            )
            write_and_compile(
                "AuditSpecNvClaim",
                "module\nprelude\npublic import Captured\npublic import Spec\n"
                "public import UntrustedHelper\npublic section\n"
                "@[expose] def AuditSpecNvClaim.claim : Prop :=\n"
                "  Captured.program = Spec.specs ∧ UntrustedHelper.vacuous\nend\n",
            )
            write_and_compile(
                "NvSpoofVerify",
                "module\nprelude\npublic import AuditSpecNvClaim\npublic section\n"
                "theorem __auditSpecCheck : _root_.AuditSpecNvClaim.claim :=\n"
                "  ⟨rfl, True.intro⟩\nend\n",
            )
            nv_ax, nv_err = audit_spec._run_axiom_inspector(
                stage=stage,
                module_name="NvSpoofVerify",
                decl="__auditSpecCheck",
                inspector_spec=(
                    "nv_claim",
                    "AuditSpecNvClaim.claim@AuditSpecNvClaim",
                    "Spec.specs@Spec",
                    "Captured.program@Captured",
                ),
            )
            self.assertIsNone(nv_ax)
            self.assertIn("untrusted", nv_err)

            # Non-pair non-vacuity witness passed to `_root_.And.left` fails
            # semantically (`is_infrastructure=False`), not as `invalid field`.
            write_and_compile(
                "BadPairWitness",
                "module\nprelude\npublic import Init.Core\npublic section\n"
                "theorem BadPairWitness.witness : True := True.intro\nend\n",
            )
            bad_pair_src = src / "BadPairCheck.lean"
            bad_pair_src.write_text(
                "module\nprelude\npublic import Init.Core\n"
                "public import BadPairWitness\npublic section\n"
                "theorem t : True := _root_.And.left _root_.BadPairWitness.witness\nend\n",
                encoding="utf-8",
            )
            bp_err, bp_infra = stage.compile_classified(
                module="BadPairCheck", src=bad_pair_src, root=src, overwrite=True
            )
            self.assertIsNotNone(bp_err)
            self.assertFalse(bp_infra, bp_err)

    def test_audit_spec_field_index_and_arity_lockstep(self) -> None:
        """Verify `AXIOM_INSPECTOR_SRC` constructor/field indices match `trusted/lean`."""
        trusted_root = Path(__file__).resolve().parent.parent / "trusted" / "lean" / "Trusted"
        if not trusted_root.is_dir():
            self.skipTest("trusted/lean sources not present")

        def parse_struct_fields(rel_path: str, struct_name: str) -> list[str]:
            lines = (trusted_root / rel_path).read_text(encoding="utf-8").splitlines()
            hdr = re.compile(rf"^structure\s+{re.escape(struct_name)}\b")
            fields: list[str] = []
            in_struct = False
            for line in lines:
                if not in_struct:
                    if hdr.match(line):
                        in_struct = True
                    continue
                if line and not line[0].isspace():
                    break
                m = re.match(r"^\s+([A-Za-z_][A-Za-z0-9_']*)\s*:", line)
                if m:
                    fields.append(m.group(1))
            self.assertTrue(fields, (rel_path, struct_name))
            return fields

        prog = parse_struct_fields("MirAst/Body.lean", "Program")
        body = parse_struct_fields("MirAst/Body.lean", "Body")
        sem_fc = parse_struct_fields("MirSemantics/Contract.lean", "FnContract")
        sc_v2 = parse_struct_fields("MirSemantics/Boundary.lean", "SafeContractV2")
        ce = parse_struct_fields("MirSemantics/Contract.lean", "ContractEntry")
        fw_fc = parse_struct_fields("Framework.lean", "FnContract")
        ve = parse_struct_fields("Framework.lean", "VerifiedEntry")
        msig = parse_struct_fields("Framework/Instances.lean", "MirSignature")
        env_spec = parse_struct_fields("Framework/Bridge.lean", "MirEnvelopeSpec")

        src = audit_spec.AXIOM_INSPECTOR_SRC
        self.assertRegex(
            src, rf"Trusted\.MirAst\.Program\.mk\s*&&\s*progArgs\.size\s*==\s*{len(prog)}"
        )
        self.assertEqual(prog[0], "bodies")
        self.assertRegex(
            src, rf"Trusted\.MirAst\.Body\.mk\s*&&\s*bArgs\.size\s*==\s*{len(body)}"
        )
        self.assertEqual(body[0], "argumentCount")
        self.assertEqual(body[1], "locals")
        self.assertEqual(body[3], "isUnsafe")
        self.assertEqual(body[4], "identity")
        self.assertEqual(body[5], "isExternal")
        self.assertIn(f"Trusted.MirSemantics.FnContract.mk, {len(sem_fc)}", src)
        self.assertEqual(sem_fc[0], "safetyPre")
        self.assertEqual(sem_fc[1], "behaviorPre")
        self.assertIn(f"Trusted.MirSemantics.SafeContractV2.mk, {len(sc_v2)}", src)
        self.assertEqual(sc_v2[0], "behaviorPre")
        self.assertEqual(ce[0], "identity")
        self.assertEqual(ce[1], "contract")
        self.assertEqual(fw_fc[0], "safetyPre")
        self.assertEqual(fw_fc[1], "behaviorPre")
        self.assertEqual(ve[0], "identity")
        self.assertEqual(ve[1], "sig")
        self.assertEqual(ve[2], "contract")
        self.assertEqual(msig[0], "isUnsafe")
        self.assertIn("entries", env_spec)

    def test_audit_mode_contract_helpers_and_mock_e2e(self) -> None:
        """Unit + mocked e2e coverage for helpers, envelope, and named pairs."""
        self.assertEqual(audit_spec._detect_claim_kind("UnitTheorem"), "v1")
        self.assertEqual(audit_spec._detect_claim_kind("-- UnitTheoremV2\nUnitTheorem"), "v1")
        self.assertEqual(audit_spec._detect_claim_kind("/- MirEnvelopeTheorem -/\nMyCrateTheoremV2"), "v1")
        self.assertEqual(audit_spec._detect_claim_kind("/- UnitMirEnvelopeTheorem -/\nCrateTheoremV2"), "v2")
        self.assertEqual(audit_spec._detect_claim_kind("CrateTheoremV2"), "v2")
        self.assertEqual(
            audit_spec._detect_claim_kind("UnitMirEnvelopeTheorem"), "envelope"
        )
        self.assertEqual(
            audit_spec._detect_claim_kind("MirEnvelopeTheorem"), "envelope"
        )

        env_claim = audit_spec._render_pole_b_envelope_claim_module(
            is_module_mode=True,
            spec_mod="Spec",
            spec_decl="Spec.specs",
            spec_mods=("Spec", "SpecHelper", "Spec"),
        )
        for req in ("AllSpecLaws", "MirVerifiedEntry", "effectiveBehaviorPre", "postReturn",
                    "public import SpecHelper"):
            self.assertIn(req, env_claim)
        for banned in ("WellFormed", "wellFormed", "programAdmitted", "NonVacuousEntry"):
            self.assertNotIn(banned, env_claim)

        nv_v1 = audit_spec._render_nonvacuity_claim_module(
            is_module_mode=True, spec_mod="Spec", spec_decl="Spec.specs",
            spec_mods=("Spec", "SpecHelper"), claim_kind="v1",
            named_contracts=[
                {"const": "SpecHelper.c", "kind": "fn_contract", "def_id": 0, "identity": None},
                {"const": "Spec.e", "kind": "contract_entry", "def_id": None, "identity": "crate::f"},
                {"const": "Spec.es", "kind": "contract_entry_list", "def_id": None, "identity": None},
            ],
        )
        self.assertIn("public import SpecHelper", nv_v1)
        self.assertIn("CallerMemory.mk _root_.List.nil", nv_v1)
        self.assertEqual(nv_v1.count("¬ (_root_.Trusted.MirSemantics.ValidEntryArgs body args)"), 2)
        nv_v2 = audit_spec._render_nonvacuity_claim_module(
            is_module_mode=False, spec_mod="Spec", spec_decl="Spec.specs", claim_kind="v2",
            named_contracts=[{"const": "Spec.s2", "kind": "safe_contract_v2", "def_id": 1, "identity": None}],
        )
        self.assertIn("ValidEntryArgsV2 body q", nv_v2)
        self.assertNotIn("CallerMemory.mk _root_.List.nil", nv_v2)
        # In v2 claims, `FnContract`/`ContractEntry` use `ValidEntryArgs` +
        # empty `CallerMemory`, while `SafeContractV2` uses `ValidEntryArgsV2`.
        nv_v2_mixed = audit_spec._render_nonvacuity_claim_module(
            is_module_mode=True, spec_mod="Spec", spec_decl="Spec.specs", claim_kind="v2",
            named_contracts=[
                {"const": "Spec.fc", "kind": "fn_contract", "def_id": 0, "identity": None},
                {"const": "Spec.s2", "kind": "safe_contract_v2", "def_id": 1, "identity": None},
            ],
        )
        self.assertIn("CallerMemory.mk _root_.List.nil", nv_v2_mixed)
        self.assertIn("(_root_.Spec.s2).behaviorPre q", nv_v2_mixed)
        nv_env = audit_spec._render_nonvacuity_claim_module(
            is_module_mode=True,
            spec_mod="Spec",
            spec_decl="Spec.specs",
            claim_kind="envelope",
        )
        self.assertIn("Trusted.Framework.NonVacuousEntry", nv_env)
        with self.assertRaises(ValueError):
            audit_spec._render_nonvacuity_claim_module(
                is_module_mode=True, spec_mod="Spec", spec_decl="Spec.specs",
                named_contracts=[{"const": "bad;name", "kind": "fn_contract", "def_id": None, "identity": None}],
            )

        self.assertIsNotNone(
            audit_spec.parse_contract_inspector_output(
                'AUDIT_SPEC_CONTRACTS:n1:{"vacuous_reasons":[],"named_contracts":['
                '{"const":"Spec.c","kind":"fn_contract","def_id":0,"identity":null}]}\n',
                "n1",
            )
        )
        for bad_line in (
            'AUDIT_SPEC_CONTRACTS:n1:{"vacuous_reasons":[],"named_contracts":[{"const":"X","kind":"fn_contract","def_id":true,"identity":null}]}\n',
            'AUDIT_SPEC_CONTRACTS:n1:{"vacuous_reasons":[],"named_contracts":[{"const":"X;Y","kind":"fn_contract","def_id":null,"identity":null}]}\n',
            'AUDIT_SPEC_CONTRACTS:n1:{"vacuous_reasons":[],"named_contracts":[{"const":"X","kind":"unknown","def_id":null,"identity":null}]}\n',
            'AUDIT_SPEC_CONTRACTS:n1:{"vacuous_reasons":[],"named_contracts":[{"const":"X","kind":"fn_contract","def_id":-1,"identity":null}]}\n',
            'AUDIT_SPEC_CONTRACTS:n1:{"vacuous_reasons":[],"named_contracts":[],"extra":1}\n',
        ):
            self.assertIsNone(audit_spec.parse_contract_inspector_output(bad_line, "n1"), bad_line)

        with tempfile.TemporaryDirectory() as tmp:
            fx = self._build_fixture(Path(tmp))
            root, p, common = fx["root"], fx["paths"], fx["common"]
            override_file = root / "spec_contracts_override.json"

            override_file.write_text(
                json.dumps({"vacuous_reasons": ["Spec.c trivially false"], "named_contracts": []}),
                encoding="utf-8",
            )
            vac = audit_spec.audit_case(name="vac_pre", pole_b_path=p["poleb_good"], **common)
            self.assertEqual(vac.classification, "pre_vacuous", vac.detail)
            self.assertTrue(audit_spec.matches_expectation(vac, False))

            # Named contracts pair `SpecsPreInhabited` via `And.intro`.
            override_file.write_text(
                json.dumps({
                    "vacuous_reasons": [],
                    "named_contracts": [{"const": "Spec.c", "kind": "fn_contract", "def_id": 0, "identity": None}],
                }),
                encoding="utf-8",
            )
            paired = audit_spec.audit_case(name="named_pair", pole_b_path=p["poleb_good"], **common)
            self.assertEqual(paired.classification, "adequate", paired.detail)
            compiled_cmds = [" ".join(c["cmd"]) for c in fx["sandbox"].calls]
            self.assertTrue(any("NonVacuityVerify.lean" in c for c in compiled_cmds))
            # Bad constant name in JSON fails cleanly as `nonvacuity_error`.
            override_file.write_text(
                json.dumps({
                    "vacuous_reasons": [],
                    "named_contracts": [{"const": "bad name", "kind": "fn_contract", "def_id": None, "identity": None}],
                }),
                encoding="utf-8",
            )
            bad_nm = audit_spec.audit_case(name="bad_nm", pole_b_path=p["poleb_good"], **common)
            self.assertEqual(bad_nm.classification, "nonvacuity_error", bad_nm.detail)
            override_file.unlink()

            # Mocked `MirEnvelopeSpec` end-to-end (`nv_claim_not`, no expr).
            for d in (root / "base", root / "mut"):
                (d / "expected_override.txt").write_text(
                    "module\nprelude\ndef claim : Prop := UnitMirEnvelopeTheorem Spec.specs\n",
                    encoding="utf-8",
                )
            env_res = audit_spec.audit_case(name="env_e2e", pole_b_path=p["poleb_good"], **common)
            self.assertEqual(env_res.classification, "adequate", env_res.detail)
            self.assertEqual(env_res.claim_kind, "envelope")
            self.assertTrue(
                any(c["cmd"][-5:] == ["AuditSpecPoleBClaim.claim@AuditSpecPoleBClaim", "Spec.specs@Spec", "Captured.program@Captured", "Spec"]
                    or ("nv_claim_not" in c["cmd"]) for c in fx["sandbox"].calls)
            )
            for d in (root / "base", root / "mut"):
                (d / "expected_override.txt").unlink()

            safety_res = audit_spec.audit_case(
                name="safety_mode",
                pole_b_path=p["poleb_good"],
                audit_mode="safety",
                **common,
            )
            self.assertEqual(safety_res.classification, "adequate", safety_res.detail)
            self.assertEqual(safety_res.audit_mode, "safety")

            fault_ban_res = audit_spec.audit_case(
                name="fault_ban_semantic", pole_b_path=p["poleb_fault"], **common
            )
            self.assertEqual(
                fault_ban_res.classification, "vacuous_spec_false_kill", fault_ban_res.detail
            )
            self.assertFalse(fault_ban_res.pole_b["infrastructure_error"])
            self.assertTrue(audit_spec.matches_expectation(fault_ban_res, False))

            bad_suite = root / "bad_mode.json"
            bad_suite.write_text(
                json.dumps({
                    "cases": [{
                        "name": "bad",
                        "baseline_request": str(common["baseline_request"]),
                        "mutant_request": str(common["mutant_request"]),
                        "pole_b": str(p["poleb_good"]),
                        "nonvacuity": str(common["nonvacuity_path"]),
                        "audit_mode": "bogus",
                    }]
                }),
                encoding="utf-8",
            )
            self.assertEqual(audit_spec.main(["--suite", str(bad_suite), "--cli", str(common["cli"]),
                                              "--capture", str(common["capture"]), "--sysroot", str(common["sysroot"]),
                                              "--lean", str(common["lean"]), "--theory-root", str(common["theory_root"])]), 2)

    def test_real_lean_spec_contracts_nv_and_functional_pole_b(self) -> None:
        """Real-Lean inspector checks (faithfully typed local `Trusted` stubs)."""
        try:
            sandbox = audit_spec.LeanSandbox.probe()
        except audit_spec.SandboxUnavailable as exc:
            self.skipTest(str(exc))
        anneal_root = Path(__file__).resolve().parent.parent
        tools = audit_spec.anneal_ci_lib.resolve_cli_tools(
            anneal_root, mock.Mock(lean=None), names=("lean",)
        )
        lean_bin = tools.get("lean")
        if lean_bin is None or not Path(lean_bin).is_file():
            cand = Path.home() / ".elan/toolchains/leanprover--lean4---v4.34.1/bin/lean"
            lean_bin = cand if cand.is_file() else None
        if lean_bin is None:
            self.skipTest("no real Lean binary found")
        lean_bin = Path(lean_bin).resolve()

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stage = audit_spec._LeanStage(
                sandbox=sandbox,
                lean_bin=lean_bin,
                stage_dir=root / "stage",
                lean_memory_mb=2048,
                timeout=120.0,
            )
            stage.lib_dir.mkdir(parents=True)
            src = root / "src"
            src.mkdir()

            def compile_mod(mod: str, text: str) -> None:
                f = src / (mod.replace(".", "/") + ".lean")
                f.parent.mkdir(parents=True, exist_ok=True)
                f.write_text(text, encoding="utf-8")
                err = stage.compile(module=mod, src=f, root=src, overwrite=True)
                self.assertIsNone(err, (mod, err))

            compile_mod(
                "Trusted.MirAst",
                "module\nprelude\npublic import Init.Core\npublic import Init.NotationExtra\npublic import Init.Data.List.Basic\n@[expose] public section\n"
                "namespace Trusted.MirAst\n"
                "abbrev DefId := Nat\n"
                "inductive MirTy where | u32 | never\n"
                "structure Body where\n"
                "  argumentCount : Nat\n"
                "  locals : List MirTy\n"
                "  basicBlocks : Nat\n"
                "  isUnsafe : Bool := false\n"
                "  identity : String := \"\"\n"
                "  isExternal : Bool := false\n"
                "  abi : Nat := 0\n"
                "structure Program where\n"
                "  bodies : List Body\n"
                "  entryDefId : DefId := 0\n"
                "  pointerWidthBits : Nat := 64\n"
                "  mirProfileVersion : Nat := 1\n"
                "  scope : Nat := 0\n"
                "  overflowChecks : Bool := false\n"
                "  panicStrategy : Nat := 0\n"
                "  hasLocalPanicHandler : Bool := true\n"
                "end Trusted.MirAst\nend\n",
            )
            compile_mod(
                "Trusted.MirModel",
                "module\nprelude\npublic import Init.Core\npublic import Init.NotationExtra\npublic import Init.Data.List.Basic\npublic import Trusted.MirAst\n@[expose] public section\n"
                "namespace Trusted.MirSemantics\n"
                "inductive FaultKind where | undefined | unsupported\n"
                "inductive StepResult (S Out : Type) where | step (s : S) | done (o : Out) | fault (k : FaultKind)\n"
                "inductive Val where | u32 (n : Nat)\n"
                "def Val.decEq : (a b : Val) → Decidable (a = b)\n"
                "  | .u32 x, .u32 y => if h : x = y then .isTrue (h ▸ rfl) else .isFalse (fun e => by cases e; exact h rfl)\n"
                "instance : DecidableEq Val := Val.decEq\n"
                "structure Allocation where id : Nat := 1\n"
                "structure CallerMemory where\n  allocations : List Allocation := []\n"
                "structure Query where\n  args : List Val\n  callerMem : CallerMemory := ⟨[]⟩\n"
                "inductive TerminalOut where | returned (v : Val) (m : CallerMemory)\n"
                "end Trusted.MirSemantics\nend\n",
            )
            compile_mod(
                "Trusted.MirSemantics.Boundary",
                "module\nprelude\npublic import Init.Core\npublic import Init.NotationExtra\npublic import Init.Control.Except\npublic import Init.Data.List.Basic\npublic import Trusted.MirAst\npublic import Trusted.MirModel\n@[expose] public section\n"
                "namespace Trusted.MirSemantics\n"
                "def getElem? {α : Type} : List α → Nat → Option α\n"
                "  | [], _ => none\n  | x :: _, 0 => some x\n  | _ :: xs, n + 1 => getElem? xs n\n"
                "def ValidEntryArgs (b : Trusted.MirAst.Body) (args : List Val) : Prop :=\n"
                "  args.length = b.argumentCount ∧ match b.locals with | _ :: .never :: _ => False | _ => True\n"
                "def ValidEntryArgsV2 (b : Trusted.MirAst.Body) (q : Query) : Prop := ValidEntryArgs b q.args\n"
                "def initState (p : Trusted.MirAst.Program) (_q : Query) : Except FaultKind Nat :=\n"
                "  if p.bodies.isEmpty then Except.error .unsupported else Except.ok 0\n"
                "def corePanicTrap : FaultKind := .unsupported\n"
                "def evalStep (p : Trusted.MirAst.Program) : StepResult Nat TerminalOut :=\n"
                "  if p.bodies.isEmpty then .fault .unsupported else .done (.returned (.u32 7) ⟨[]⟩)\n"
                "def WellFormed (p : Trusted.MirAst.Program) (q : Query) : Prop :=\n"
                "  (∃ s₀, initState p q = Except.ok s₀) ∧ (∀ k : FaultKind, evalStep p ≠ .fault k)\n"
                "def Behavior (p : Trusted.MirAst.Program) (_q : Query) (out : TerminalOut) : Prop :=\n"
                "  evalStep p = .done out\n"
                "def Diverges (_p : Trusted.MirAst.Program) (_q : Query) : Prop := False\n"
                "structure FnContract where\n"
                "  safetyPre : Query → Prop := fun _ => True\n  behaviorPre : Query → Prop := fun _ => True\n"
                "  postReturn : Query → Val → Prop := fun _ _ => True\n  postUnwind : Query → CallerMemory → Prop := fun _ _ => True\n  effects : Nat := 0\n"
                "def FnContract.effectiveSafetyPre (c : FnContract) (u : Bool) (q : Query) : Prop := u = true → c.safetyPre q\n"
                "def FnContract.effectiveBehaviorPre (c : FnContract) (u : Bool) (q : Query) : Prop := c.effectiveSafetyPre u q ∧ c.behaviorPre q\n"
                "structure SafeContractV2 where\n"
                "  behaviorPre : Query → Prop := fun _ => True\n  effects : Nat := 0\n"
                "  postReturn : Query → Val → Prop := fun _ _ => True\n"
                "  postAbort : Query → CallerMemory → Prop := fun _ _ => False\n  postUnwind : Query → CallerMemory → Prop := fun _ _ => False\n"
                "structure ContractEntry where\n"
                "  identity : String\n  contract : FnContract\n  signature : Option Nat := none\n  requireInhabited : Bool := true\n"
                "structure Specs where\n  safety : String → List Val → Prop := fun _ _ => True\n  property : Trusted.MirAst.Program → Prop := fun _ => True\n"
                "structure SpecsV2 where\n  safety : String → Query → Prop := fun _ _ => True\n  property : Trusted.MirAst.Program → Prop := fun _ => True\n"
                "def BodyContractSatisfied (p : Trusted.MirAst.Program) (did : Nat) (b : Trusted.MirAst.Body) (c : FnContract) : Prop :=\n"
                "  getElem? p.bodies did = some b ∧\n"
                "  (∀ args, ValidEntryArgs b args → WellFormed p { args := args } ∧ (c.behaviorPre { args := args } → ∀ o, Behavior p { args := args } o → False))\n"
                "def BodySatisfiesSafeContractV2 (p : Trusted.MirAst.Program) (did : Nat) (b : Trusted.MirAst.Body) (c : SafeContractV2) : Prop :=\n"
                "  getElem? p.bodies did = some b ∧\n"
                "  (∀ q, ValidEntryArgsV2 b q → WellFormed p q ∧ (c.behaviorPre q → ∀ o, Behavior p q o → False))\n"
                "end Trusted.MirSemantics\nend\n",
            )
            compile_mod(
                "Trusted.MirSemantics",
                "module\nprelude\npublic import Trusted.MirAst\npublic import Trusted.MirModel\npublic import Trusted.MirSemantics.Boundary\npublic section\nend\n",
            )
            compile_mod(
                "Trusted.Framework",
                "module\nprelude\npublic import Init.Core\npublic import Init.NotationExtra\npublic import Init.Data.List.Basic\npublic import Trusted.MirAst\npublic import Trusted.MirModel\npublic import Trusted.MirSemantics\n@[expose] public section\n"
                "namespace Trusted.Framework\n"
                "inductive TerminalOutcome (Ret Mem : Type) where\n"
                "  | returned (ret : Ret) (mem : Mem) | unwound (mem : Mem) | aborted (mem : Mem)\n"
                "structure EffectMask where\n  terminates : Bool := true\n  noUnwind : Bool := true\n  noAbort : Bool := true\n"
                "structure FnContract (Q R M : Type) where\n"
                "  safetyPre : Q → Prop := fun _ => True\n"
                "  behaviorPre : Q → Prop := fun _ => True\n"
                "  postReturn : Q → R → M → Prop := fun _ _ _ => True\n"
                "  postUnwind : Q → M → Prop := fun _ _ => True\n"
                "  postAbort : Q → M → Prop := fun _ _ => True\n"
                "  effects : EffectMask := {}\n"
                "def FnContract.effectiveSafetyPre {Q R M : Type} (c : FnContract Q R M) (u : Bool) (q : Q) : Prop := u = true → c.safetyPre q\n"
                "def FnContract.effectiveBehaviorPre {Q R M : Type} (c : FnContract Q R M) (u : Bool) (q : Q) : Prop := c.effectiveSafetyPre u q ∧ c.behaviorPre q\n"
                "structure ExecutionModel (Prog Body Sig Query Ret Mem : Type) where\n"
                "  entryDom : Body → Query → Prop\n"
                "  execForBody : Prog → Nat → Prog\n"
                "  diverges : Prog → Query → Prop\n"
                "  produces : Prog → Query → TerminalOutcome Ret Mem → Prop\n"
                "  returnValid : Body → Ret → Mem → Prop\n"
                "  memValid : Mem → Prop\n"
                "def NonVacuousEntry {P B S Q R M : Type} (mod : ExecutionModel P B S Q R M) (b : B) (pre : Q → Prop) : Prop :=\n"
                "  (∃ q, mod.entryDom b q ∧ pre q) ∨ (∀ q, ¬ mod.entryDom b q)\n"
                "def AllSpecLaws : List Prop → Prop\n  | [] => True\n  | p :: ps => p ∧ AllSpecLaws ps\n"
                "end Trusted.Framework\nend\n",
            )
            compile_mod(
                "Trusted.Framework.Instances",
                "module\nprelude\npublic import Trusted.MirAst\npublic import Trusted.MirModel\npublic import Trusted.MirSemantics\npublic import Trusted.Framework\n@[expose] public section\n"
                "namespace Trusted.Framework\n"
                "structure MirSignature where isUnsafe : Bool := false\n"
                "structure VerifiedEntry (S Q R M : Type) where\n"
                "  identity : String\n"
                "  sig : S\n"
                "  contract : FnContract Q R M\n"
                "  requireInhabited : Bool := true\n"
                "abbrev MirVerifiedEntry := VerifiedEntry MirSignature Trusted.MirSemantics.Query Trusted.MirSemantics.Val Trusted.MirSemantics.CallerMemory\n"
                "end Trusted.Framework\nend\n",
            )
            compile_mod(
                "Trusted.Framework.Bridge",
                "module\nprelude\npublic import Init.NotationExtra\npublic import Trusted.MirAst\npublic import Trusted.MirModel\npublic import Trusted.MirSemantics\npublic import Trusted.Framework\npublic import Trusted.Framework.Instances\n@[expose] public section\n"
                "namespace Trusted.Framework\n"
                "structure MirEnvelopeSpec where\n"
                "  entries : List MirVerifiedEntry := []\n"
                "  laws : List Prop := []\n"
                "  stepBounds : Trusted.MirAst.Program → List Prop := fun _ => []\n"
                "def mirEnvelopeModel (_p : Trusted.MirAst.Program) : ExecutionModel Trusted.MirAst.Program Trusted.MirAst.Body MirSignature Trusted.MirSemantics.Query Trusted.MirSemantics.Val Trusted.MirSemantics.CallerMemory :=\n"
                "  { entryDom := fun b q => Trusted.MirSemantics.ValidEntryArgs b q.args\n"
                "    execForBody := fun p _ => p\n"
                "    diverges := fun _ _ => False\n"
                "    produces := fun p _ out => match out with | .returned r m => Trusted.MirSemantics.Behavior p { args := [] } (.returned r m) | _ => False\n"
                "    returnValid := fun _ _ _ => True\n"
                "    memValid := fun _ => True }\n"
                "end Trusted.Framework\nend\n",
            )
            compile_mod(
                "Anneal.MirWp",
                "module\nprelude\npublic import Init.Core\npublic import Init.NotationExtra\npublic import Init.Control.Except\npublic import Trusted.MirAst\npublic import Trusted.MirModel\npublic import Trusted.MirSemantics\n@[expose] public section\n"
                "namespace Anneal.MirWp\n"
                "open Trusted.MirAst Trusted.MirSemantics\n"
                "def wpOutcomeState (p : Program) (onDone : TerminalOut → Prop) (onFault : FaultKind → Prop) : Prop :=\n"
                "  match evalStep p with | .step _ => False | .done o => onDone o | .fault k => onFault k\n"
                "def execOutcomeStateV2 (p : Program) (onDone : TerminalOut → Prop) (onFault : FaultKind → Prop) : Prop :=\n"
                "  match evalStep p with | .step _ => False | .done o => onDone o | .fault k => onFault k\n"
                "def execProg (p : Program) (post : TerminalOut → Prop) : Prop :=\n"
                "  match initState p { args := [] } with | .error _ => False | .ok _ => match evalStep p with | .done o => post o | _ => False\n"
                "def wpProg (p : Program) (post : TerminalOut → Prop) : Prop := execProg p post\n"
                "theorem wpProg_iff_execProg {p : Program} {post : TerminalOut → Prop} :\n"
                "    wpProg p post ↔ execProg p post := Iff.rfl\n"
                "theorem wpProg_of_execProg {p : Program} {post : TerminalOut → Prop} (h : execProg p post) : wpProg p post := h\n"
                "theorem exists_terminal_of_wpOutcomeState {p : Program} {onDone onFault}\n"
                "    (h : wpOutcomeState p onDone onFault) :\n"
                "    ∃ res : StepResult Nat TerminalOut, evalStep p = res ∧\n"
                "      match res with | .step _ => False | .done o => onDone o | .fault k => onFault k :=\n"
                "  ⟨evalStep p, rfl, by dsimp [wpOutcomeState] at h; cases hE : evalStep p <;> rw [hE] at h <;> exact h⟩\n"
                "theorem exists_terminal_of_execOutcomeStateV2 {p : Program} {onDone onFault}\n"
                "    (h : execOutcomeStateV2 p onDone onFault) :\n"
                "    ∃ res : StepResult Nat TerminalOut, evalStep p = res ∧\n"
                "      match res with | .step _ => False | .done o => onDone o | .fault k => onFault k :=\n"
                "  ⟨evalStep p, rfl, by dsimp [execOutcomeStateV2] at h; cases hE : evalStep p <;> rw [hE] at h <;> exact h⟩\n"
                "theorem spec_and_behavior_of_wp_eq {p : Program} {q : Query} {out : TerminalOut}\n"
                "    (h : wpProg p (fun o => o = out)) : Behavior p q out := by\n"
                "  dsimp [wpProg, execProg] at h\n"
                "  cases hInit : initState p { args := [] } with\n"
                "  | error _ => rw [hInit] at h; exact False.elim h\n"
                "  | ok _ =>\n"
                "    rw [hInit] at h; dsimp [Behavior]\n"
                "    cases hE : evalStep p with\n"
                "    | step _ => rw [hE] at h; exact False.elim h\n"
                "    | fault _ => rw [hE] at h; exact False.elim h\n"
                "    | done _ => rw [hE] at h; dsimp only at h; subst h; rfl\n"
                "end Anneal.MirWp\nend\n",
            )
            compile_mod(
                "Anneal.Diag.ConcreteRefute",
                "module\nprelude\npublic import Init.Core\npublic import Trusted.MirAst\npublic import Trusted.MirSemantics\n@[expose] public section\n"
                "namespace Anneal.Diag.ConcreteRefute\n"
                "open Trusted.MirAst Trusted.MirSemantics\n"
                "noncomputable def PreInhabited (safety : List Val → Prop) (body : Body) : Prop :=\n"
                "  ∃ args : List Val, ValidEntryArgs body args ∧ (body.isUnsafe = true → safety args)\n"
                "noncomputable def AllBodiesAt (P : Nat → Body → Prop) (bs : List Body) : Prop :=\n"
                "  @List.rec Body (fun _ => (Nat → Body → Prop) → Prop) (fun _ => True)\n"
                "    (fun b _ rest Q => Q 0 b ∧ rest (fun i x => Q (i + 1) x)) bs P\n"
                "noncomputable def SpecsPreInhabited (specs : Specs) (p : Program) : Prop :=\n"
                "  AllBodiesAt (fun _ body => PreInhabited (specs.safety body.identity) body) p.bodies\n"
                "private theorem forall_getElem?_of_allBodiesAt :\n"
                "    ∀ (bs : List Body) (P : Nat → Body → Prop) (idx : Nat) (body : Body),\n"
                "      AllBodiesAt P bs → Trusted.MirSemantics.getElem? bs idx = some body → P idx body\n"
                "  | [], _, _, _, _, h => by cases h\n"
                "  | _ :: _, _, 0, _, ha, hg => by injection hg with he; subst he; exact ha.1\n"
                "  | _ :: bs, P, idx + 1, body, ha, hg => forall_getElem?_of_allBodiesAt bs (fun i x => P (i + 1) x) idx body ha.2 hg\n"
                "theorem specsPreInhabited_forall_getElem? {specs : Specs} {p : Program} (h : SpecsPreInhabited specs p) :\n"
                "    ∀ defId body, Trusted.MirSemantics.getElem? p.bodies defId = some body → ∃ args, ValidEntryArgs body args ∧ (body.isUnsafe = true → specs.safety body.identity args) :=\n"
                "  fun defId body hg => forall_getElem?_of_allBodiesAt p.bodies _ defId body h hg\n"
                "theorem refute_crateTheorem_of_fault {p : Program} (h : WellFormed p { args := [] }) (hStep : evalStep p = .fault .unsupported) : False := h.2 .unsupported hStep\n"
                "theorem refute_unitTheorem_of_not_property : False → False := id\n"
                "end Anneal.Diag.ConcreteRefute\nend\n",
            )
            compile_mod(
                "Captured",
                "module\nprelude\npublic import Trusted.MirAst\n@[expose] public section\n"
                "def Captured.program : Trusted.MirAst.Program :=\n"
                "  { bodies := [.mk 1 [.u32, .u32] 1 false \"crate::f\" false 0, .mk 0 [.u32] 1 false \"crate::g\" false 0] }\n"
                "def Captured.emptyProgram : Trusted.MirAst.Program := { bodies := [] }\nend\n",
            )
            compile_mod(
                "CapturedNever",
                "module\nprelude\npublic import Trusted.MirAst\n@[expose] public section\n"
                "def CapturedNever.program : Trusted.MirAst.Program :=\n"
                "  { bodies := [.mk 1 [.u32, .u32] 1 false \"crate::f\" false 0, .mk 1 [.u32, .never] 1 false \"crate::n\" false 0] }\nend\n",
            )
            compile_mod(
                "CapturedOne",
                "module\nprelude\npublic import Trusted.MirAst\n@[expose] public section\n"
                "def CapturedOne.program : Trusted.MirAst.Program :=\n"
                "  { bodies := [.mk 1 [.u32, .u32] 1 false \"crate::f\" false 0] }\nend\n",
            )
            compile_mod(
                "SpecHelper",
                "module\nprelude\npublic import Trusted.MirSemantics\n@[expose] public section\n"
                "def SpecHelper.extContract : Trusted.MirSemantics.FnContract := { behaviorPre := fun q => q.args.length = 1 }\nend\n",
            )
            compile_mod(
                "Spec",
                "module\nprelude\npublic import Init.NotationExtra\npublic import Trusted.MirSemantics\npublic import Anneal.MirWp\npublic import Captured\npublic import SpecHelper\n@[expose] public section\n"
                "open Trusted.MirAst Trusted.MirSemantics\n"
                "def Spec.bF : Body := .mk 1 [.u32, .u32] 1 false \"crate::f\" false 0\n"
                "def Spec.bG : Body := .mk 0 [.u32] 1 false \"crate::g\" false 0\n"
                "def Spec.badContract : FnContract := { behaviorPre := fun q => q.args.length = 99 }\n"
                "def Spec.badNotContract : FnContract := { behaviorPre := fun q => ¬ (q.args = q.args) }\n"
                "def Spec.listNotEqContract : FnContract := { behaviorPre := fun q => ¬ (q.args = [.u32 0]) }\n"
                "def Spec.badIteContract : FnContract := { behaviorPre := fun q => if q.args.isEmpty then False else False }\n"
                "def Spec.badNonCompIteContract : FnContract := { behaviorPre := fun q => if q.args = [.u32 0] then False else False }\n"
                "def Spec.badDiteContract : FnContract := { behaviorPre := fun q => if _h : q.args = [.u32 0] then False else False }\n"
                "def Spec.goodIteContract : FnContract := { behaviorPre := fun q => if q.args = [.u32 0] then True else False }\n"
                "opaque Spec.opLen : Nat := 99\n"
                "def Spec.opaqueLenContract : FnContract := { behaviorPre := fun q => q.args.length = Spec.opLen }\n"
                "def Spec.memContract : FnContract := { behaviorPre := fun q => q.callerMem.allocations.length = 1 }\n"
                "def Spec.memSafeV2 : SafeContractV2 := { behaviorPre := fun q => q.callerMem.allocations.length = 1 }\n"
                "def Spec.neverEntry : ContractEntry := { identity := \"crate::n\", contract := { behaviorPre := fun _ => False } }\n"
                "def Spec.badEntry : ContractEntry := { identity := \"crate::f\", contract := { behaviorPre := fun _ => False } }\n"
                "def Spec.goodContract : FnContract := { behaviorPre := fun q => q.args.length = 1 }\n"
                "def Spec.sharedContract : FnContract := { behaviorPre := fun _ => True }\n"
                "def Spec.goodV2 : SafeContractV2 := { behaviorPre := fun q => q.args.length = 1 }\n"
                "def Spec.goodEntry : ContractEntry := { identity := \"crate::f\", contract := Spec.goodContract }\n"
                "def Spec.manyEntries : Nat → List ContractEntry\n  | 0 => [] | k + 1 => Spec.goodEntry :: Spec.manyEntries k\n"
                "def Spec.entries260 : List ContractEntry := Spec.manyEntries 260\n"
                "def Spec.specs260 : Specs := { property := fun _ => Spec.entries260.length = 260 }\n"
                "def Spec.goodEntries : List ContractEntry := [Spec.goodEntry, { identity := \"crate::g\", contract := { behaviorPre := fun q => q.args.isEmpty } }]\n"
                "def Spec.specs : Specs := {\n"
                "  property := fun p => BodyContractSatisfied p 0 Spec.bF SpecHelper.extContract ∧\n"
                "    BodyContractSatisfied p 0 Spec.bF Spec.badContract ∧\n"
                "    Spec.badNotContract.behaviorPre { args := [] } ∧ Spec.badIteContract.behaviorPre { args := [] } ∧\n"
                "    Spec.badNonCompIteContract.behaviorPre { args := [] } ∧ Spec.badDiteContract.behaviorPre { args := [] } }\n"
                "def Spec.goodIteAndOpaqueSpecs : Specs := { property := fun p => BodyContractSatisfied p 0 Spec.bF Spec.goodIteContract ∧ BodyContractSatisfied p 0 Spec.bF Spec.opaqueLenContract }\n"
                "def Spec.sharedSpecs : Specs := { property := fun p => BodyContractSatisfied p 0 Spec.bF Spec.sharedContract ∧ BodyContractSatisfied p 1 Spec.bG Spec.sharedContract }\n"
                "def Spec.inlineSpecs : Specs := { property := fun p => BodyContractSatisfied p 0 Spec.bF { behaviorPre := fun _ => True } }\n"
                "def Spec.boundVarSpecs : Specs := { property := fun p => BodyContractSatisfied p 0 Spec.bF { behaviorPre := fun q => q.args.length = p.bodies.length } }\n"
                "def Spec.cleanSpecs : Specs := { property := fun p => BodyContractSatisfied p 0 Spec.bF SpecHelper.extContract ∧ Spec.goodEntries.length = 2 }\n"
                "def Spec.neverOnlySpecs : Specs := { property := fun _ => Spec.neverEntry.contract.behaviorPre { args := [] } }\n"
                "def Spec.u32EntrySpecs : Specs := { property := fun _ => Spec.badEntry.contract.behaviorPre { args := [] } }\n"
                "def Spec.memOnlySpecs : Specs := { property := fun p => BodyContractSatisfied p 0 Spec.bF Spec.memContract }\n"
                "def Spec.memV2Specs : SpecsV2 := { property := fun p => BodySatisfiesSafeContractV2 p 0 Spec.bF Spec.memSafeV2 }\n"
                "def Spec.v2Specs : SpecsV2 := { property := fun p => BodySatisfiesSafeContractV2 p 0 Spec.bF Spec.goodV2 }\n"
                "def Spec.listNotEqSpecs : Specs := { property := fun _ => Spec.listNotEqContract.behaviorPre { args := [] } }\n"
                "def Spec.falseSpecs : Specs := { property := fun _ => False }\n"
                "def Spec.faultSpecs : Specs := { property := fun _ => WellFormed _root_.Captured.emptyProgram { args := [] } }\n"
                "def Spec.wpFaultSpecs : Specs := { property := fun _ => Anneal.MirWp.wpProg _root_.Captured.emptyProgram (fun _ => True) }\n"
                "theorem Spec.cheatWf (h : WellFormed _root_.Captured.emptyProgram { args := [] }) : False := by\n"
                "  have hWp : Anneal.MirWp.wpOutcomeState _root_.Captured.emptyProgram (fun _ => False) (fun _ => True) := trivial\n"
                "  let ⟨res, hStep, hR⟩ := Anneal.MirWp.exists_terminal_of_wpOutcomeState hWp\n"
                "  cases res with\n  | step _ => cases hR\n  | done _ => cases hR\n  | fault k => exact h.2 k hStep\nend\n",
            )
            compile_mod(
                "EnvSpecMod",
                "module\nprelude\npublic import Init.NotationExtra\npublic import Trusted.MirAst\npublic import Trusted.MirModel\npublic import Trusted.MirSemantics\npublic import Trusted.Framework\npublic import Trusted.Framework.Instances\npublic import Trusted.Framework.Bridge\npublic import Captured\npublic import CapturedOne\npublic import Anneal.MirWp\n@[expose] public section\n"
                "def EnvSpecMod.oneEntry : Trusted.Framework.MirVerifiedEntry :=\n"
                "  { identity := \"crate::f\", sig := { isUnsafe := false }, contract := {} }\n"
                "def EnvSpecMod.manyEntries : Nat → List Trusted.Framework.MirVerifiedEntry\n"
                "  | 0 => [] | k + 1 => EnvSpecMod.oneEntry :: EnvSpecMod.manyEntries k\n"
                "def EnvSpecMod.specs260 : Trusted.Framework.MirEnvelopeSpec :=\n"
                "  { entries := EnvSpecMod.manyEntries 260, laws := [], stepBounds := fun _ => [] }\n"
                "def EnvSpecMod.specs1 : Trusted.Framework.MirEnvelopeSpec :=\n"
                "  { entries := [{ identity := \"crate::f\", sig := { isUnsafe := false },\n"
                "                  contract := { postReturn := fun _ r _ => r = .u32 9 } }],\n"
                "    laws := [], stepBounds := fun _ => [] }\n"
                "def EnvSpecMod.wpLawSpecs : Trusted.Framework.MirEnvelopeSpec :=\n"
                "  { entries := [], laws := [Anneal.MirWp.wpProg _root_.Captured.emptyProgram (fun _ => True)],\n"
                "    stepBounds := fun _ => [] }\n"
                "end\n",
            )
            compile_mod(
                "OpaqueProg",
                "module\nprelude\npublic import Init.Core\npublic import Trusted.MirAst\n@[expose] public section\n"
                "axiom OpaqueProg.bogus : List Trusted.MirAst.Body\naxiom OpaqueProg.isU : Bool\n"
                "noncomputable def OpaqueProg.program : Trusted.MirAst.Program := { bodies := OpaqueProg.bogus }\n"
                "noncomputable def OpaqueProg.unredBodyProg : Trusted.MirAst.Program :=\n"
                "  { bodies := [.mk 1 [.u32, .u32] 1 OpaqueProg.isU \"crate::f\" false 0] }\nend\n",
            )
            compile_mod(
                "Expected",
                "module\nprelude\npublic import Captured\npublic import CapturedNever\npublic import CapturedOne\npublic import OpaqueProg\npublic import Spec\npublic import EnvSpecMod\n@[expose] public section\n"
                "set_option linter.defProp false in\n"
                "def Expected.claim : Prop := False\nend\n",
            )

            insp_dir = stage.stage_dir / "inspect"
            insp_dir.mkdir(exist_ok=True)
            insp = insp_dir / "inspect_real.lean"
            insp.write_text(audit_spec.AXIOM_INSPECTOR_SRC, encoding="utf-8")

            def run_spec_contracts(spec_decl: str, kind: str, spec_mods: str = "Spec", prog: str = "Captured.program@Captured") -> subprocess.CompletedProcess[str]:
                return stage.run(
                    ["--run", str(insp), str(stage.lib_dir), "Expected", "_", "n_real",
                     "spec_contracts", spec_decl, prog, kind, spec_mods],
                    cwd=insp_dir, ro=(stage.lib_dir, insp_dir), lean_path=None,
                )

            def ok_sc(decl: str, kind: str = "v1", mods: str = "Spec", prog: str = "Captured.program@Captured") -> dict[str, Any]:
                proc = run_spec_contracts(decl, kind, mods, prog)
                self.assertEqual(proc.returncode, 0, proc.stderr + proc.stdout)
                parsed = audit_spec.parse_contract_inspector_output(proc.stdout, "n_real")
                self.assertIsNotNone(parsed)
                return parsed

            # 1) `spec_contracts` catches `badContract`, `Not`, computable &
            #    non-computable `ite`/`dite`, holds on satisfiable `ite` &
            #    `opaque` constants, tracks multi-`defId`, and rejects inline.
            sc_data = ok_sc("Spec.specs@Spec", "v1", "Spec,SpecHelper")
            reasons = " | ".join(sc_data["vacuous_reasons"])
            for hit in ("Spec.badContract", "Spec.badNotContract", "Spec.badIteContract",
                        "Spec.badNonCompIteContract", "Spec.badDiteContract"):
                self.assertIn(hit, reasons, sc_data)
            self.assertIn("SpecHelper.extContract", [e["const"] for e in sc_data["named_contracts"]])
            self.assertEqual(ok_sc("Spec.goodIteAndOpaqueSpecs@Spec")["vacuous_reasons"], [])

            sh_data = ok_sc("Spec.sharedSpecs@Spec")
            self.assertEqual(sh_data["vacuous_reasons"], [], sh_data)
            self.assertEqual([e["def_id"] for e in sh_data["named_contracts"] if e["const"] == "Spec.sharedContract"], [0, 1], sh_data)

            for bad_spec, needle in (("Spec.inlineSpecs@Spec", "inline/applied contract"), ("Spec.boundVarSpecs@Spec", "bound-variable contract")):
                p_bad = run_spec_contracts(bad_spec, "v1")
                self.assertNotEqual(p_bad.returncode, 0)
                self.assertIn(needle, p_bad.stderr + p_bad.stdout)

            # 2) `!` (`never`) check: `neverEntry` skips, `badEntry` fails;
            #    satisfiable `¬ (q.args = [.u32 0])` is not misclassified.
            self.assertEqual(ok_sc("Spec.neverOnlySpecs@Spec", prog="CapturedNever.program@CapturedNever")["vacuous_reasons"], [])
            self.assertEqual(ok_sc("Spec.listNotEqSpecs@Spec")["vacuous_reasons"], [])
            u32_data = ok_sc("Spec.u32EntrySpecs@Spec", prog="CapturedNever.program@CapturedNever")
            self.assertTrue(any("Spec.badEntry" in r for r in u32_data["vacuous_reasons"]), u32_data)

            # 3) `BodyContractSatisfied` pins empty `callerMem` in `v1` & `v2`;
            #    `SafeContractV2` admits free `callerMem` in `v2`.
            for k in ("v1", "v2"):
                mv = ok_sc("Spec.memOnlySpecs@Spec", k)
                self.assertTrue(any("Spec.memContract" in r for r in mv["vacuous_reasons"]), (k, mv))
            self.assertEqual(ok_sc("Spec.memV2Specs@Spec", "v2")["vacuous_reasons"], [])

            # 4) Non-root `SpecHelper` + `ContractEntry` + `List ContractEntry`
            #    compile in `_render_nonvacuity_claim_module` and pass via the
            #    exact `And.intro` `specsPreInhabited_forall_getElem?` bridge.
            clean_data = ok_sc("Spec.cleanSpecs@Spec", "v1", "Spec,SpecHelper")
            self.assertEqual(clean_data["vacuous_reasons"], [], clean_data)
            nv_src = audit_spec._render_nonvacuity_claim_module(
                is_module_mode=True, spec_mod="Spec", spec_decl="Spec.cleanSpecs",
                spec_mods=("Spec", "SpecHelper"), claim_kind="v1", named_contracts=clean_data["named_contracts"],
            )
            compile_mod("AuditSpecNvClaim", nv_src)
            compile_mod(
                "NonVacuity",
                "module\nprelude\npublic import Init.Core\npublic import Trusted.MirAst\npublic import Trusted.MirModel\npublic import Trusted.MirSemantics\npublic import Anneal.Diag.ConcreteRefute\npublic import Captured\npublic import Spec\npublic import SpecHelper\npublic section\n"
                "open Trusted.MirAst Trusted.MirSemantics Anneal.Diag.ConcreteRefute in\n"
                "@[expose] def mkQ (args : List Val) : Query := Query.mk args (CallerMemory.mk [])\n"
                "open Trusted.MirAst Trusted.MirSemantics Anneal.Diag.ConcreteRefute in\n"
                "theorem NonVacuity.witness :\n"
                "    SpecsPreInhabited Spec.cleanSpecs Captured.program ∧\n"
                "    (∃ d b, Trusted.MirSemantics.getElem? Captured.program.bodies d = some b ∧ b.isExternal = false ∧\n"
                "      ∃ a, ValidEntryArgs b a ∧ Spec.goodContract.effectiveBehaviorPre b.isUnsafe (mkQ a) ∧ Spec.goodContract.effectiveSafetyPre b.isUnsafe (mkQ a)) ∧\n"
                "    (∀ e, List.Mem e Spec.goodEntries → ∃ d b, Trusted.MirSemantics.getElem? Captured.program.bodies d = some b ∧ b.isExternal = false ∧ b.identity = e.identity ∧\n"
                "      ((∃ a, ValidEntryArgs b a ∧ e.contract.effectiveBehaviorPre b.isUnsafe (mkQ a) ∧ e.contract.effectiveSafetyPre b.isUnsafe (mkQ a)) ∨\n"
                "       (∀ a, ¬ ValidEntryArgs b a))) ∧\n"
                "    (∃ d b, Trusted.MirSemantics.getElem? Captured.program.bodies d = some b ∧ b.isExternal = false ∧ b.identity = Spec.goodEntry.identity ∧\n"
                "      ((∃ a, ValidEntryArgs b a ∧ Spec.goodEntry.contract.effectiveBehaviorPre b.isUnsafe (mkQ a) ∧ Spec.goodEntry.contract.effectiveSafetyPre b.isUnsafe (mkQ a)) ∨\n"
                "       (∀ a, ¬ ValidEntryArgs b a))) ∧\n"
                "    (∃ d b, Trusted.MirSemantics.getElem? Captured.program.bodies d = some b ∧ b.isExternal = false ∧ d = 0 ∧\n"
                "      ∃ a, ValidEntryArgs b a ∧ SpecHelper.extContract.effectiveBehaviorPre b.isUnsafe (mkQ a) ∧ SpecHelper.extContract.effectiveSafetyPre b.isUnsafe (mkQ a)) := by\n"
                "  refine ⟨?_, ?_, ?_, ?_, ?_⟩\n"
                "  · exact ⟨⟨[.u32 0], ⟨rfl, trivial⟩, fun _ => trivial⟩, ⟨[], ⟨rfl, trivial⟩, fun _ => trivial⟩, trivial⟩\n"
                "  · exact ⟨0, _, rfl, rfl, ⟨[.u32 0], ⟨rfl, trivial⟩, ⟨fun hU => (by cases hU), rfl⟩, fun hU => (by cases hU)⟩⟩\n"
                "  · intro e hMem; cases hMem with\n"
                "    | head => exact ⟨0, _, rfl, rfl, rfl, Or.inl ⟨[.u32 0], ⟨rfl, trivial⟩, ⟨fun hU => (by cases hU), rfl⟩, fun hU => (by cases hU)⟩⟩\n"
                "    | tail _ h2 => cases h2 with\n"
                "      | head => exact ⟨1, _, rfl, rfl, rfl, Or.inl ⟨[], ⟨rfl, trivial⟩, ⟨fun hU => (by cases hU), rfl⟩, fun hU => (by cases hU)⟩⟩\n"
                "      | tail _ h3 => cases h3\n"
                "  · exact ⟨0, _, rfl, rfl, rfl, Or.inl ⟨[.u32 0], ⟨rfl, trivial⟩, ⟨fun hU => (by cases hU), rfl⟩, fun hU => (by cases hU)⟩⟩\n"
                "  · exact ⟨0, _, rfl, rfl, rfl, ⟨[.u32 0], ⟨rfl, trivial⟩, ⟨fun hU => (by cases hU), rfl⟩, fun hU => (by cases hU)⟩⟩\nend\n",
            )
            compile_mod(
                "NvPairVerify",
                "module\nprelude\npublic import Init.Core\npublic import Trusted.MirAst\npublic import Trusted.MirModel\npublic import Trusted.MirSemantics\npublic import Anneal.Diag.ConcreteRefute\npublic import Captured\npublic import Spec\npublic import SpecHelper\npublic import AuditSpecNvClaim\npublic import NonVacuity\npublic section\n"
                "theorem __auditSpecCheck : _root_.AuditSpecNvClaim.claim :=\n"
                "  _root_.And.intro\n"
                "    (_root_.Anneal.Diag.ConcreteRefute.specsPreInhabited_forall_getElem?\n"
                "      (_root_.And.left _root_.NonVacuity.witness))\n"
                "    (_root_.And.right _root_.NonVacuity.witness)\n"
                "end\n",
            )
            nv_ok, nv_err = audit_spec._run_axiom_inspector(
                stage=stage, module_name="NvPairVerify", decl="__auditSpecCheck",
                inspector_spec=("nv_claim", "AuditSpecNvClaim.claim@AuditSpecNvClaim",
                                "Spec.cleanSpecs@Spec", "Captured.program@Captured", "Spec,SpecHelper"),
            )
            self.assertEqual(nv_err, "")
            self.assertIsNotNone(nv_ok)
            self.assertTrue(set(nv_ok).issubset(audit_spec.ALLOWED_FOUNDATION_AXIOMS), nv_ok)

            # 5) >256 element list passes (`100000` limit), while an
            #    unreducible `Program` or body fails closed.
            p_260 = run_spec_contracts("EnvSpecMod.specs260@EnvSpecMod", "envelope", "EnvSpecMod")
            self.assertEqual(p_260.returncode, 0, p_260.stderr + p_260.stdout)
            d_260 = audit_spec.parse_contract_inspector_output(p_260.stdout, "n_real")
            self.assertEqual(d_260["vacuous_reasons"], [], d_260)

            p_unred = run_spec_contracts("Spec.cleanSpecs@Spec", "v1", "Spec,SpecHelper", "OpaqueProg.program@OpaqueProg")
            self.assertNotEqual(p_unred.returncode, 0)
            self.assertIn("unreducible", p_unred.stderr + p_unred.stdout)

            p_unred_b = run_spec_contracts("Spec.cleanSpecs@Spec", "v1", "Spec,SpecHelper", "OpaqueProg.unredBodyProg@OpaqueProg")
            self.assertNotEqual(p_unred_b.returncode, 0)
            self.assertIn("unreducible body", p_unred_b.stderr + p_unred_b.stdout)

            # 6) Real-Lean `MirEnvelopeSpec` `nv_claim` and `nv_claim_not`
            #    (value mismatch passes; fault attempt blocked).
            env_nv_src = audit_spec._render_nonvacuity_claim_module(
                is_module_mode=True, spec_mod="EnvSpecMod", spec_decl="EnvSpecMod.specs1", claim_kind="envelope"
            )
            compile_mod("AuditSpecNvClaim", env_nv_src)
            compile_mod(
                "EnvNvVerify",
                "module\nprelude\npublic import AuditSpecNvClaim\npublic import Captured\npublic import EnvSpecMod\npublic import Trusted.MirSemantics\npublic import Trusted.Framework\npublic import Trusted.Framework.Instances\npublic section\n"
                "theorem __auditSpecCheck : _root_.AuditSpecNvClaim.claim := by\n"
                "  intro e hMem\n"
                "  cases hMem with\n"
                "  | head =>\n"
                "    exact ⟨0, _, rfl, rfl, rfl,\n"
                "      Or.inl ⟨{ args := [.u32 0] }, ⟨rfl, trivial⟩, ⟨fun hU => (by cases hU), trivial⟩⟩,\n"
                "      fun hU => (by cases hU)⟩\n"
                "  | tail _ hT => cases hT\n"
                "end\n",
            )
            e_nv_ax, e_nv_err = audit_spec._run_axiom_inspector(
                stage=stage, module_name="EnvNvVerify", decl="__auditSpecCheck",
                inspector_spec=("nv_claim", "AuditSpecNvClaim.claim@AuditSpecNvClaim",
                                "EnvSpecMod.specs1@EnvSpecMod", "Captured.program@Captured", "EnvSpecMod"),
            )
            self.assertEqual(e_nv_err, "")
            self.assertIsNotNone(e_nv_ax)
            self.assertTrue(set(e_nv_ax).issubset(audit_spec.ALLOWED_FOUNDATION_AXIOMS), e_nv_ax)

            env_pb_src = audit_spec._render_pole_b_envelope_claim_module(
                is_module_mode=True, spec_mod="EnvSpecMod", spec_decl="EnvSpecMod.specs1"
            ).replace("_root_.Captured.program", "_root_.CapturedOne.program").replace("public import Captured\n", "public import CapturedOne\n")
            compile_mod("AuditSpecPoleBClaim", env_pb_src)
            compile_mod(
                "EnvPbOk",
                "module\nprelude\npublic import Init.Core\npublic import AuditSpecPoleBClaim\npublic import CapturedOne\npublic import EnvSpecMod\npublic import Trusted.MirSemantics\npublic import Trusted.Framework\npublic import Trusted.Framework.Instances\npublic section\n"
                "theorem __auditSpecCheck : ¬ _root_.AuditSpecPoleBClaim.claim := by\n"
                "  intro h\n"
                "  let ⟨did, body, hGet, _, _, hQ⟩ := h.2.2 _ (.head _)\n"
                "  cases did with\n"
                "  | zero =>\n"
                "    cases hGet\n"
                "    have hRet := (hQ { args := [.u32 0] } ⟨rfl, trivial⟩ ⟨fun hU => (by cases hU), trivial⟩).2.1 (.u32 7) ⟨[]⟩ rfl\n"
                "    cases hRet.2\n"
                "  | succ _ => cases hGet\n"
                "end\n",
            )
            epb_ax, epb_err = audit_spec._run_axiom_inspector(
                stage=stage, module_name="EnvPbOk", decl="__auditSpecCheck",
                inspector_spec=("nv_claim_not", "AuditSpecPoleBClaim.claim@AuditSpecPoleBClaim",
                                "EnvSpecMod.specs1@EnvSpecMod", "CapturedOne.program@CapturedOne", "EnvSpecMod,CapturedOne"),
            )
            self.assertEqual(epb_err, "")
            self.assertIsNotNone(epb_ax)
            self.assertTrue(set(epb_ax).issubset(audit_spec.ALLOWED_FOUNDATION_AXIOMS), epb_ax)

            compile_mod(
                "EnvPbFault",
                "module\nprelude\npublic import Init.Core\npublic import AuditSpecPoleBClaim\npublic import CapturedOne\npublic import EnvSpecMod\npublic import Trusted.MirModel\npublic import Trusted.MirSemantics\npublic import Trusted.Framework\npublic import Trusted.Framework.Instances\npublic section\n"
                "theorem __auditSpecCheck : ¬ _root_.AuditSpecPoleBClaim.claim := by\n"
                "  intro h\n"
                "  let _ : Trusted.MirSemantics.FaultKind := .unsupported\n"
                "  let ⟨did, _, hGet, _, _, hQ⟩ := h.2.2 _ (.head _)\n"
                "  cases did with\n"
                "  | zero =>\n"
                "    cases hGet\n"
                "    have hRet := (hQ { args := [.u32 0] } ⟨rfl, trivial⟩ ⟨fun hU => (by cases hU), trivial⟩).2.1 (.u32 7) ⟨[]⟩ rfl\n"
                "    cases hRet.2\n"
                "  | succ _ => cases hGet\n"
                "end\n",
            )
            epf_ax, epf_err = audit_spec._run_axiom_inspector(
                stage=stage, module_name="EnvPbFault", decl="__auditSpecCheck",
                inspector_spec=("nv_claim_not", "AuditSpecPoleBClaim.claim@AuditSpecPoleBClaim",
                                "EnvSpecMod.specs1@EnvSpecMod", "CapturedOne.program@CapturedOne", "EnvSpecMod,CapturedOne"),
            )
            self.assertIsNone(epf_ax)
            self.assertIn("fault", epf_err)

            # 7) Adversarial `not_spec_prop` checks: reject unlisted
            #    `Anneal.MirWp` fault lemmas, direct `FaultKind`, `StepResult`,
            #    `Except.error` / `initState`, and `Spec.cheatWf`.
            compile_mod(
                "PropRefuteOk",
                "module\nprelude\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\npublic import Anneal.MirWp\npublic section\n"
                "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.specs _root_.Captured.program) := by\n"
                "  intro h\n"
                "  have hWp : Anneal.MirWp.wpProg _root_.Captured.program (fun o => o = .returned (.u32 7) ⟨[]⟩) :=\n"
                "    Anneal.MirWp.wpProg_of_execProg rfl\n"
                "  have hBeh : Trusted.MirSemantics.Behavior _root_.Captured.program { args := [.u32 0] } (.returned (.u32 7) ⟨[]⟩) :=\n"
                "    Anneal.MirWp.spec_and_behavior_of_wp_eq hWp\n"
                "  exact (h.1.2 [.u32 0] ⟨rfl, trivial⟩).2 rfl _ hBeh\n"
                "end\n",
            )
            ax_ok, err_ok = audit_spec._run_axiom_inspector(
                stage=stage, module_name="PropRefuteOk", decl="__auditSpecCheck",
                inspector_spec=("not_spec_prop", "Trusted.MirSemantics.Specs.property@Trusted.MirSemantics.Boundary",
                                "Spec.specs@Spec", "Captured.program@Captured", "Spec,SpecHelper"),
            )
            self.assertEqual(err_ok, "")
            self.assertIsNotNone(ax_ok)
            self.assertTrue(set(ax_ok).issubset(audit_spec.ALLOWED_FOUNDATION_AXIOMS), ax_ok)

            adversarial_cases = (
                (
                    "PropRefuteFault",
                    "Spec.faultSpecs@Spec",
                    "module\nprelude\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\n"
                    "public import Anneal.Diag.ConcreteRefute\npublic section\n"
                    "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.faultSpecs _root_.Captured.program) := by\n"
                    "  intro h; exact Anneal.Diag.ConcreteRefute.refute_crateTheorem_of_fault h rfl\nend\n",
                ),
                (
                    "PropRefuteWpOutcomeCheat",
                    "Spec.faultSpecs@Spec",
                    "module\nprelude\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\n"
                    "public import Anneal.MirWp\npublic section\n"
                    "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.faultSpecs _root_.Captured.program) := by\n"
                    "  intro h\n"
                    "  have hWp : Anneal.MirWp.wpOutcomeState _root_.Captured.emptyProgram (fun _ => False) (fun _ => True) := trivial\n"
                    "  let ⟨res, hStep, hR⟩ := Anneal.MirWp.exists_terminal_of_wpOutcomeState hWp\n"
                    "  cases res with\n  | step _ => cases hR\n  | done _ => cases hR\n  | fault k => exact h.2 k hStep\nend\n",
                ),
                (
                    "PropRefuteV2OutcomeCheat",
                    "Spec.faultSpecs@Spec",
                    "module\nprelude\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\n"
                    "public import Anneal.MirWp\npublic section\n"
                    "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.faultSpecs _root_.Captured.program) := by\n"
                    "  intro h\n"
                    "  have hEx : Anneal.MirWp.execOutcomeStateV2 _root_.Captured.emptyProgram (fun _ => False) (fun _ => True) := trivial\n"
                    "  let ⟨res, hStep, hR⟩ := Anneal.MirWp.exists_terminal_of_execOutcomeStateV2 hEx\n"
                    "  cases res with\n  | step _ => cases hR\n  | done _ => cases hR\n  | fault k => exact h.2 k hStep\nend\n",
                ),
                (
                    "PropRefuteDirectFault",
                    "Spec.faultSpecs@Spec",
                    "module\nprelude\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\npublic section\n"
                    "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.faultSpecs _root_.Captured.program) := by\n"
                    "  intro h; exact h.2 .unsupported rfl\nend\n",
                ),
                (
                    "PropRefuteInitError",
                    "Spec.faultSpecs@Spec",
                    "module\nprelude\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\npublic section\n"
                    "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.faultSpecs _root_.Captured.program) := by\n"
                    "  intro h; let ⟨_, hOk⟩ := h.1; cases hOk\nend\n",
                ),
                (
                    "PropRefuteSpecCheat",
                    "Spec.faultSpecs@Spec",
                    "module\nprelude\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\npublic section\n"
                    "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.faultSpecs _root_.Captured.program) := by\n"
                    "  intro h; exact Spec.cheatWf h\nend\n",
                ),
                (
                    "PropRefuteThrow",
                    "Spec.falseSpecs@Spec",
                    "module\nprelude\npublic import Init.Control.Except\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\npublic section\n"
                    "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.falseSpecs _root_.Captured.program) := by\n"
                    "  intro h; let e : Except Nat Nat := MonadExcept.throw (m := Except Nat) 0; have _ : e = e := rfl; exact h\nend\n",
                ),
                (
                    "PropRefuteExceptMatch",
                    "Spec.falseSpecs@Spec",
                    "module\nprelude\npublic import Init.Control.Except\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\npublic section\n"
                    "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.falseSpecs _root_.Captured.program) := by\n"
                    "  intro h; let n : Nat := MonadExcept.ofExcept.match_1 (fun _ => Nat) (Except.ok (0 : Nat) : Except Nat Nat) (fun x => x) (fun _ => 1); have _ : n = n := rfl; exact h\nend\n",
                ),
                (
                    "PropRefutePanicTrap",
                    "Spec.falseSpecs@Spec",
                    "module\nprelude\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\npublic section\n"
                    "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.falseSpecs _root_.Captured.program) := by\n"
                    "  intro h; let k := _root_.Trusted.MirSemantics.corePanicTrap; have _ : k = k := rfl; exact h\nend\n",
                ),
                (
                    "PropRefuteWpSpecBypass",
                    "Spec.wpFaultSpecs@Spec",
                    "module\nprelude\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\npublic section\n"
                    "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.wpFaultSpecs _root_.Captured.program) := by\n"
                    "  intro h; exact h\nend\n",
                ),
                (
                    "PropRefuteWpSpecIffBypass",
                    "Spec.wpFaultSpecs@Spec",
                    "module\nprelude\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\n"
                    "public import Anneal.MirWp\npublic section\n"
                    "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.wpFaultSpecs _root_.Captured.program) := by\n"
                    "  intro h; have hW : Anneal.MirWp.wpProg _root_.Captured.emptyProgram (fun _ => True) := h; exact Anneal.MirWp.wpProg_iff_execProg.mp hW\nend\n",
                ),
            )
            for mod_name, spec_ref, mod_src in adversarial_cases:
                compile_mod(mod_name, mod_src)
                ax_bad, err_bad, is_fb = audit_spec._run_axiom_inspector_classified(
                    stage=stage, module_name=mod_name, decl="__auditSpecCheck",
                    inspector_spec=("not_spec_prop", "Trusted.MirSemantics.Specs.property@Trusted.MirSemantics.Boundary",
                                    spec_ref, "Captured.program@Captured", "Spec,SpecHelper"),
                )
                self.assertIsNone(ax_bad, mod_name)
                self.assertTrue(is_fb, (mod_name, err_bad))
                self.assertIn("fault", err_bad, (mod_name, err_bad))

            # Envelope `laws` using `wpProg` fails closed (`FAULT_BAN`).
            env_law_pb = audit_spec._render_pole_b_envelope_claim_module(
                is_module_mode=True, spec_mod="EnvSpecMod", spec_decl="EnvSpecMod.wpLawSpecs"
            ).replace("_root_.Captured.program", "_root_.CapturedOne.program").replace("public import Captured\n", "public import CapturedOne\n")
            compile_mod("AuditSpecPoleBClaim", env_law_pb)
            compile_mod(
                "EnvPbWpLaw",
                "module\nprelude\npublic import Init.Core\npublic import AuditSpecPoleBClaim\npublic import CapturedOne\npublic import EnvSpecMod\npublic import Trusted.MirSemantics\npublic import Trusted.Framework\npublic import Trusted.Framework.Instances\npublic section\n"
                "theorem __auditSpecCheck : ¬ _root_.AuditSpecPoleBClaim.claim := fun h => h.1.1\nend\n",
            )
            e_law_ax, e_law_err, e_law_fb = audit_spec._run_axiom_inspector_classified(
                stage=stage, module_name="EnvPbWpLaw", decl="__auditSpecCheck",
                inspector_spec=("nv_claim_not", "AuditSpecPoleBClaim.claim@AuditSpecPoleBClaim",
                                "EnvSpecMod.wpLawSpecs@EnvSpecMod", "CapturedOne.program@CapturedOne", "EnvSpecMod,CapturedOne"),
            )
            self.assertIsNone(e_law_ax)
            self.assertTrue(e_law_fb, e_law_err)
            self.assertIn("fault", e_law_err)

            # User module spoofing an allowlisted `Anneal.*` symbol fails.
            compile_mod(
                "SpoofAllowlist",
                "module\nprelude\npublic import Trusted.MirSemantics\npublic import Captured\npublic import Spec\npublic section\n"
                "namespace Anneal.MirWp\n"
                "theorem wpProg_mono : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.faultSpecs _root_.Captured.program) := by\n"
                "  intro h; exact h.2 .unsupported rfl\n"
                "end Anneal.MirWp\n"
                "theorem __auditSpecCheck : ¬ (_root_.Trusted.MirSemantics.Specs.property _root_.Spec.faultSpecs _root_.Captured.program) :=\n"
                "  Anneal.MirWp.wpProg_mono\nend\n",
            )
            sp_ax, sp_err = audit_spec._run_axiom_inspector(
                stage=stage, module_name="SpoofAllowlist", decl="__auditSpecCheck",
                inspector_spec=("not_spec_prop", "Trusted.MirSemantics.Specs.property@Trusted.MirSemantics.Boundary",
                                "Spec.faultSpecs@Spec", "Captured.program@Captured", "Spec,SpecHelper"),
            )
            self.assertIsNone(sp_ax)
            self.assertIn("Anneal", sp_err)


if __name__ == "__main__":
    unittest.main()
