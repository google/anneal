#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit and anti-drift regression tests for `ci/check_pass2_canaries.py`."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import check_pass2_canaries as cpc


ANNEAL_ROOT = _CI_DIR.parent


def _pinned_lean_version() -> str:
    raw = (ANNEAL_ROOT / "trusted/lean/lean-toolchain").read_text("utf-8").strip()
    return raw.split(":v", 1)[1] if ":v" in raw else raw.rsplit(":", 1)[-1]


def _verify_lean_version(cand: Path, expected_ver: str) -> bool:
    try:
        proc = subprocess.run(
            [str(cand), "--version"],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
    except (OSError, subprocess.TimeoutExpired):
        return False
    pat = rf"\bversion\s+{re.escape(expected_ver)}(?:[^0-9A-Za-z._-]|$)"
    return proc.returncode == 0 and bool(re.search(pat, proc.stdout))


def _find_pinned_lean_and_sandbox() -> tuple[Path, cpc._LeanSandbox] | None:
    """Return `(lean_bin, sandbox)` when pinned Lean and bwrap work locally."""
    expected_ver = _pinned_lean_version()
    candidates: list[Path] = []
    if env_lean := os.environ.get("ANNEAL_LEAN", "").strip():
        candidates.append(Path(env_lean).expanduser())
    candidates.append(Path("/opt/anneal-nix/lean-toolchain/bin/lean"))
    xdg = os.environ.get("XDG_CACHE_HOME", "").strip()
    cache_root = (
        Path(xdg).expanduser() if xdg else Path.home() / ".cache"
    ) / "anneal/toolchain"
    if cache_root.is_dir():
        for entry in sorted(cache_root.iterdir(), reverse=True):
            candidates.append(entry / "lean/bin/lean")
    candidates.append(
        Path.home() / f".elan/toolchains/leanprover--lean4---v{expected_ver}/bin/lean"
    )
    if found := shutil.which("lean"):
        candidates.append(Path(found))

    lean_bin: Path | None = None
    for cand in candidates:
        if cand.is_file() and _verify_lean_version(cand.resolve(), expected_ver):
            lean_bin = cand.resolve()
            break
    if lean_bin is None:
        return None
    try:
        sb = cpc._LeanSandbox.probe()
    except RuntimeError:
        return None
    return lean_bin, sb


def _copy_minimal_repo_for_static(
    dst: Path, *, include_ci_wiring: bool = True, src_root: Path = ANNEAL_ROOT
) -> None:
    """Create a synthetic minimal repo clone passing `check_static_invariants`."""
    for rel_dir in (
        "ci/fixtures/canaries",
        "trusted/lean",
        "trusted/correspondence",
        "theory",
        "correspondence",
        "vendor/lean-miri",
    ):
        (dst / rel_dir).mkdir(parents=True, exist_ok=True)
    for fname in cpc.CANARY_MODULE_FILES:
        shutil.copyfile(
            src_root / "ci/fixtures/canaries" / fname,
            dst / "ci/fixtures/canaries" / fname,
        )
    if include_ci_wiring:
        shutil.copyfile(src_root / "ci/checks.toml", dst / "ci/checks.toml")
        shutil.copyfile(
            src_root / "ci/run_anneal_check.sh",
            dst / "ci/run_anneal_check.sh",
        )


class Pass2CanariesStaticTests(unittest.TestCase):
    def test_live_repo_passes_static_invariants(self) -> None:
        self.assertEqual(len(cpc.CANARY_SPECS), 15)
        self.assertEqual(len(cpc.WITNESS_THEOREMS), 6)
        errors = cpc.check_static_invariants(ANNEAL_ROOT)
        self.assertEqual(errors, [], f"unexpected static invariant errors: {errors}")

    def test_rejects_proof_escape_tokens_and_skip_kernel_tc(self) -> None:
        bad_cases = (
            ("sorry", "forbidden identifier 'sorry'"),
            ("sorryAx", "forbidden identifier 'sorryAx'"),
            ("admit", "forbidden identifier 'admit'"),
            ("axiom badAx : False", "forbidden identifier 'axiom'"),
            ("opaque badOp : Nat", "forbidden identifier 'opaque'"),
            ("unsafe def badUnsafe : Nat := 0", "forbidden identifier 'unsafe'"),
            ("partial def badPartial : Nat := badPartial", "forbidden identifier 'partial'"),
            ("native_decide", "forbidden identifier 'native_decide'"),
            ("set_option debug.skipKernelTC true", "forbidden token 'debug.skipKernelTC'"),
            ("set_option «debug».«skipKernelTC» true", "guillemet identifiers are forbidden"),
            ("Lean.ofReduceBool", "forbidden token 'Lean.ofReduceBool'"),
            ("run_cmd pure ()", "forbidden identifier 'run_cmd'"),
            ("#eval 1", "hash command `#...` is forbidden"),
            ("elab \"bad\" : term => pure ()", "forbidden identifier 'elab'"),
            ("macro \"bad\" : term => `(0)", "forbidden identifier 'macro'"),
            ("syntax \"bad\" : term", "forbidden identifier 'syntax'"),
            ("initialize pure ()", "forbidden identifier 'initialize'"),
            ("builtin_initialize pure ()", "forbidden identifier 'builtin_initialize'"),
            ("include_str \"x\"", "forbidden identifier 'include_str'"),
            ("@[implemented_by foo] def x : Nat := 0", "attribute annotations `@[...]` are forbidden"),
            ("import Lean", "disallowed import 'Lean'"),
            ("import all Init.Prelude", "disallowed import `all Init.Prelude`"),
            ("public import Init.Prelude", "import modifier 'public' is forbidden"),
            ("prelude import EvilMod", "disallowed import 'EvilMod'"),
            ("import TrustedEvil", "disallowed import 'TrustedEvil'"),
            ("import TrustedBoundary", "disallowed import 'TrustedBoundary'"),
            ("import Pass2CanaryFixturesEvil", "disallowed import 'Pass2CanaryFixturesEvil'"),
            ("prelude #eval 1", "hash command `#...` is forbidden"),
            ("def q : Char := '\"'\nsorry", "forbidden identifier 'sorry'"),
            ("def q : Char := '\\\"'\naxiom bad : False", "forbidden identifier 'axiom'"),
            ("def s : String := r#\"ok\"#\nsorry", "forbidden identifier 'sorry'"),
            ("def s : String := r\"\\\"\nsorry\n-- \"", "forbidden identifier 'sorry'"),
            ("def s : String := \"unterminated", "unterminated Lean string literal"),
            ("def s : String := r\"unterminated", "unterminated Lean raw string literal"),
            ("def s : String := r#\"unterminated", "unterminated Lean raw string literal"),
            ("def «unterminated : Nat := 0", "unterminated Lean guillemet identifier"),
            ("/- unterminated comment", "unterminated Lean block comment"),
            ("def s : String := s!\"{sorry}\"", "interpolated strings"),
            ("def s : String := s! \"{sorry}\"", "interpolated strings"),
            ("def s : String := s! /- c -/ \"{sorry}\"", "interpolated strings"),
            ("def s : String := s!r\"{sorry}\"", "interpolated strings"),
            ("def s : String := s!r#\"{sorry}\"#", "interpolated strings"),
            ("def s : String := println!\"{sorry}\"", "interpolated strings"),
            ("def s : String := println! r#\"{sorry}\"#", "interpolated strings"),
        )
        for snippet, expected_substr in bad_cases:
            with self.subTest(snippet=snippet):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _copy_minimal_repo_for_static(root)
                    proofs = root / "ci/fixtures/canaries/Pass2CanaryProofs.lean"
                    proofs.write_text(
                        proofs.read_text(encoding="utf-8") + f"\n{snippet}\n",
                        encoding="utf-8",
                    )
                    errs = cpc.check_static_invariants(root)
                    self.assertTrue(
                        any(expected_substr in e for e in errs),
                        f"expected {expected_substr!r} in {errs}",
                    )

    def test_import_prefix_dot_boundaries(self) -> None:
        self.assertTrue(cpc._is_allowed_canary_import("Init.Prelude"))
        self.assertTrue(cpc._is_allowed_canary_import("Trusted"))
        self.assertTrue(cpc._is_allowed_canary_import("Trusted.Correspondence"))
        self.assertTrue(cpc._is_allowed_canary_import("Anneal.MirWp"))
        self.assertTrue(cpc._is_allowed_canary_import("Pass2CanaryFixtures"))
        self.assertTrue(cpc._is_allowed_canary_import("Pass2CanaryClaims"))
        for bad in (
            "InitEvil",
            "TrustedEvil",
            "TrustedBoundary",
            "AnnealEvil",
            "Pass2CanaryFixturesEvil",
            "Pass2CanaryFixtures.Evil",
            "Pass2CanaryClaimsEvil",
            "Lean.Environment",
            "Init.System.IO",
            "Init.Meta",
            "Init.Meta.Foo",
            "Std.Internal.UV",
            "Std.Internal.UV.Loop",
        ):
            self.assertFalse(cpc._is_allowed_canary_import(bad), bad)

    def test_rejects_missing_prelude(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo_for_static(root)
            proofs = root / "ci/fixtures/canaries/Pass2CanaryProofs.lean"
            proofs.write_text(
                proofs.read_text(encoding="utf-8").replace("prelude\n", "", 1),
                encoding="utf-8",
            )
            errs = cpc.check_static_invariants(root)
            self.assertTrue(
                any("missing explicit `prelude`" in e for e in errs), errs
            )

    def test_closure_mode_succeeds_without_ci_checks_toml(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo_for_static(root, include_ci_wiring=False)
            self.assertFalse((root / "ci/checks.toml").exists())
            full_errs = cpc.check_static_invariants(root, check_wiring=True)
            self.assertTrue(
                any("missing ci/checks.toml" in e for e in full_errs), full_errs
            )
            closure_errs = cpc.check_static_invariants(root, check_wiring=False)
            self.assertEqual(closure_errs, [], closure_errs)

            fake_lean = root / "fake-lean"
            fake_lean.write_text("#!/bin/sh\n", encoding="utf-8")
            with mock.patch.object(
                cpc, "run_lean_verification", return_value="PASS: mocked"
            ) as mocked:
                rc = cpc.main(["--repo-root", str(root), "--lean", str(fake_lean)])
            self.assertEqual(rc, 0)
            mocked.assert_called_once()

            with mock.patch.object(
                cpc, "run_lean_verification", return_value="PASS: mocked"
            ) as mocked:
                rc_strict = cpc.main(
                    [
                        "--repo-root",
                        str(root),
                        "--check-static",
                        "--lean",
                        str(fake_lean),
                    ]
                )
            self.assertEqual(rc_strict, 1)
            mocked.assert_not_called()

    def test_rejects_missing_claim_or_witness_theorem(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo_for_static(root)
            claims = root / "ci/fixtures/canaries/Pass2CanaryClaims.lean"
            claims.write_text(
                claims.read_text(encoding="utf-8").replace(
                    "def CanaryD6UseAfterMoveUbClaim : Prop",
                    "def DroppedClaim : Prop",
                ),
                encoding="utf-8",
            )
            errs = cpc.check_static_invariants(root)
            self.assertTrue(
                any("CanaryD6UseAfterMoveUbClaim" in e for e in errs),
                errs,
            )

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo_for_static(root)
            proofs = root / "ci/fixtures/canaries/Pass2CanaryProofs.lean"
            proofs.write_text(
                proofs.read_text(encoding="utf-8").replace(
                    "theorem witness_biFaultEquiv_ub_D6",
                    "theorem renamed_witness",
                ),
                encoding="utf-8",
            )
            errs = cpc.check_static_invariants(root)
            self.assertTrue(
                any("witness_biFaultEquiv_ub_D6" in e for e in errs),
                errs,
            )

    def test_rejects_back_imports_from_trusted_or_correspondence(self) -> None:
        for tree_rel in ("trusted/correspondence", "correspondence", "theory"):
            for payload, expect in (
                ("prelude\nimport Pass2CanaryFixtures\n", "forbidden back-import"),
                ("prelude import Pass2CanaryFixtures\n", "forbidden back-import"),
                (
                    "prelude\ndef q : Char := '\"'\nimport Pass2CanaryFixtures\n",
                    "forbidden back-import",
                ),
                (
                    "prelude\ndef s : String := s!\"{import Pass2CanaryFixtures}\"\n",
                    "forbidden back-import",
                ),
                (
                    'prelude\ndef x : String := r"\\"\nimport Pass2CanaryFixtures\n-- "\n',
                    "forbidden back-import",
                ),
                (
                    'prelude\ndef «"» : Nat := 0\nimport Pass2CanaryFixtures\n-- "\n',
                    "forbidden back-import",
                ),
                (
                    'prelude\ndef s : String := s!r#"{import Pass2CanaryFixtures}"#\n',
                    "forbidden back-import",
                ),
                (
                    'prelude\ndef s : String := println! "{import Pass2CanaryFixtures}"\n',
                    "forbidden back-import",
                ),
                (
                    'prelude\ndef leak : String := "ci/fixtures/canaries/Pass2CanaryFixtures.lean"\n',
                    "forbidden reference to ci/fixtures/canaries",
                ),
                ("prelude\ndef s : String := \"unterminated", "unterminated"),
                ("prelude\ndef s : String := r\"unterminated", "unterminated"),
                ("prelude\ndef «unterminated : Nat := 0", "unterminated"),
            ):
                with self.subTest(tree_rel=tree_rel, payload=payload):
                    with tempfile.TemporaryDirectory() as tmp:
                        root = Path(tmp)
                        _copy_minimal_repo_for_static(root)
                        rogue = root / tree_rel / "Rogue.lean"
                        rogue.write_text(payload, encoding="utf-8")
                        errs = cpc.check_static_invariants(root)
                        self.assertTrue(
                            any(expect in e for e in errs),
                            f"expected {expect!r} in {errs}",
                        )

    def test_rejects_legacy_canary_defs_in_trusted_correspondence(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo_for_static(root)
            tc = root / "trusted/correspondence/Leak.lean"
            tc.write_text(
                "prelude\ndef CanaryD6UseAfterMoveUbClaim : Prop := True\n",
                encoding="utf-8",
            )
            errs = cpc.check_static_invariants(root)
            self.assertTrue(
                any("legacy Pass 2 canary reference" in e for e in errs),
                errs,
            )

    def test_rejects_dropped_ci_wiring(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo_for_static(root)
            checks = root / "ci/checks.toml"
            checks.write_text(
                checks.read_text(encoding="utf-8").replace(
                    '"ci/fixtures/canaries/**"', '"ci/other/**"'
                ),
                encoding="utf-8",
            )
            errs = cpc.check_static_invariants(root)
            self.assertTrue(
                any("ci/fixtures/canaries/**" in e for e in errs),
                errs,
            )

        # anneal-ci-tests dropping "ci/**" with only check_pass2_canaries.py
        # (without ci/fixtures/canaries/**) must fail.
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo_for_static(root)
            checks = root / "ci/checks.toml"
            checks.write_text(
                checks.read_text(encoding="utf-8").replace(
                    '"ci/**"', '"ci/check_pass2_canaries.py"'
                ),
                encoding="utf-8",
            )
            errs = cpc.check_static_invariants(root)
            self.assertTrue(
                any("anneal-ci-tests missing ci/ coverage" in e for e in errs),
                errs,
            )

        # Commented-out invocations in ci/run_anneal_check.sh must fail.
        for target_sub, repl, expect in (
            (
                "./ci/check_pass2_canaries.py",
                "# ./ci/check_pass2_canaries.py",
                "ci-tests) must invoke",
            ),
            (
                "run_pass2_canaries_check",
                "# run_pass2_canaries_check",
                "audit) must invoke",
            ),
        ):
            with self.subTest(commented=target_sub):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _copy_minimal_repo_for_static(root)
                    run_sh = root / "ci/run_anneal_check.sh"
                    run_sh.write_text(
                        run_sh.read_text(encoding="utf-8").replace(
                            target_sub, repl
                        ),
                        encoding="utf-8",
                    )
                    errs = cpc.check_static_invariants(root)
                    self.assertTrue(
                        any(expect in e for e in errs),
                        errs,
                    )

        # Gutting run_pass2_canaries_check(), dropping --check-static / --lean,
        # passing --allow-unsandboxed, or excluding canary files must fail.
        sh_mutations = (
            (
                '  /usr/bin/python3 -I -B ./ci/check_pass2_canaries.py --repo-root . "$@"',
                "  :",
                "run_pass2_canaries_check()",
            ),
            (
                '  /usr/bin/python3 -I -B ./ci/check_pass2_canaries.py --repo-root . "$@"',
                '  /usr/bin/python3 -I -B ./ci/check_pass2_canaries.py --repo-root . "$@" --allow-unsandboxed',
                "without --allow-unsandboxed",
            ),
            (
                "--repo-root . --check-static",
                "--repo-root .",
                "--check-static",
            ),
            (
                '      run_pass2_canaries_check \\\n        --lean "$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean"',
                '      run_pass2_canaries_check \\\n        "$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean"',
                "with --lean",
            ),
        )
        for old_s, new_s, expect in sh_mutations:
            with self.subTest(sh_mutation=new_s):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _copy_minimal_repo_for_static(root)
                    run_sh = root / "ci/run_anneal_check.sh"
                    orig_sh = run_sh.read_text(encoding="utf-8")
                    self.assertIn(old_s, orig_sh)
                    run_sh.write_text(orig_sh.replace(old_s, new_s, 1), encoding="utf-8")
                    errs = cpc.check_static_invariants(root)
                    self.assertTrue(any(expect in e for e in errs), errs)

        # Dropping --lean or commenting out run_pass2_canaries_check in ONLY
        # the sharded `pass2-canaries` branch must also fail closed.
        lean_call = (
            '      run_pass2_canaries_check \\\n'
            '        --lean "$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean"'
        )
        for label, new_call, expect in (
            (
                "drop-lean-pass2-canaries-shard",
                '      run_pass2_canaries_check \\\n'
                '        "$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean"',
                "with --lean",
            ),
            (
                "comment-pass2-canaries-shard",
                '      # run_pass2_canaries_check \\\n'
                '      #   --lean "$ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean"',
                "branch 'pass2-canaries'",
            ),
        ):
            with self.subTest(sharded_mutation=label):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _copy_minimal_repo_for_static(root)
                    run_sh = root / "ci/run_anneal_check.sh"
                    orig_sh = run_sh.read_text(encoding="utf-8")
                    self.assertGreaterEqual(orig_sh.count(lean_call), 2)
                    head, tail = orig_sh.rsplit(lean_call, 1)
                    run_sh.write_text(head + new_call + tail, encoding="utf-8")
                    errs = cpc.check_static_invariants(root)
                    self.assertTrue(any(expect in e for e in errs), errs)

        # Dropping 'pass2-canaries' from anneal-audit.matrix.shard or dropping
        # env.AUDIT_SHARD = "${matrix.shard}" must fail closed.
        for old_t, new_t, expect in (
            (
                '"pass2-canaries"',
                '"other-shard"',
                "matrix.shard must include 'pass2-canaries'",
            ),
            (
                'AUDIT_SHARD = "${matrix.shard}"',
                'AUDIT_SHARD = "pass1-1/4"',
                'env.AUDIT_SHARD = "${matrix.shard}"',
            ),
        ):
            with self.subTest(matrix_mutation=old_t):
                with tempfile.TemporaryDirectory() as tmp:
                    root = Path(tmp)
                    _copy_minimal_repo_for_static(root)
                    checks = root / "ci/checks.toml"
                    orig_toml = checks.read_text(encoding="utf-8")
                    self.assertIn(old_t, orig_toml)
                    checks.write_text(
                        orig_toml.replace(old_t, new_t, 1), encoding="utf-8"
                    )
                    errs = cpc.check_static_invariants(root)
                    self.assertTrue(any(expect in e for e in errs), errs)

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo_for_static(root)
            checks = root / "ci/checks.toml"
            orig_toml = checks.read_text(encoding="utf-8")
            checks.write_text(
                orig_toml.replace(
                    '  ] },',
                    '  ], exclude_placeholder = [] },',
                ).replace(
                    'exclude = [\n    "target/**",',
                    'exclude = [\n    "ci/fixtures/canaries/**", "target/**",',
                ),
                encoding="utf-8",
            )
            errs = cpc.check_static_invariants(root)
            self.assertTrue(
                any("exclude masks" in e for e in errs),
                errs,
            )

    def test_rejects_module_name_collision_and_symlink(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo_for_static(root)
            (root / "theory/Pass2CanaryFixtures.lean").write_text(
                "prelude\n", encoding="utf-8"
            )
            errs = cpc.check_static_invariants(root)
            self.assertTrue(
                any("module name collides" in e for e in errs),
                errs,
            )

        if hasattr(os, "symlink"):
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo_for_static(root)
                extra = root / "ci/fixtures/canaries/Link.lean"
                extra.symlink_to("Pass2CanaryFixtures.lean")
                errs = cpc.check_static_invariants(root)
                self.assertTrue(
                    any("symlink" in e for e in errs),
                    errs,
                )

            # Dangling symlink at a scanned root fails closed.
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo_for_static(root)
                shutil.rmtree(root / "theory")
                (root / "theory").symlink_to(root / "does_not_exist")
                errs = cpc.check_static_invariants(root)
                self.assertTrue(
                    any(
                        "theory: expected a regular non-symlink directory" in e
                        for e in errs
                    ),
                    errs,
                )

            # Dangling symlink at a deleted legacy canary path fails closed.
            with tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                _copy_minimal_repo_for_static(root)
                legacy_dir = root / "trusted/correspondence/Trusted/Correspondence"
                legacy_dir.mkdir(parents=True, exist_ok=True)
                (legacy_dir / "CanaryFixtures.lean").symlink_to(
                    root / "does_not_exist"
                )
                errs = cpc.check_static_invariants(root)
                self.assertTrue(
                    any(
                        "CanaryFixtures.lean must remain removed" in e
                        for e in errs
                    ),
                    errs,
                )

    def test_kernel_probe_template_contains_all_specs_and_witnesses(self) -> None:
        src = cpc._build_kernel_probe_lean_source()
        self.assertIn("Lean.Kernel.Environment.replay", src)
        for claim, thm, reqs in cpc.CANARY_SPECS:
            self.assertIn(claim, src)
            self.assertIn(thm, src)
            for req in reqs:
                self.assertIn(req, src)
        for witness_fqn, w_reqs in cpc.WITNESS_SPECS:
            self.assertIn(witness_fqn, src)
            self.assertTrue(w_reqs)
            for req in w_reqs:
                self.assertIn(req, src)

    def test_all_spec_and_witness_fqns_resolve_in_repo_sources(self) -> None:
        roots = (
            ANNEAL_ROOT / "trusted/lean",
            ANNEAL_ROOT / "trusted/correspondence",
            ANNEAL_ROOT / "theory",
            ANNEAL_ROOT / "correspondence",
            ANNEAL_ROOT / "ci/fixtures/canaries",
        )
        all_fqns: set[str] = set()
        for root in roots:
            for fp in sorted(root.rglob("*.lean")):
                src = cpc.strip_lean_comments_and_strings(
                    fp.read_text(encoding="utf-8")
                )
                # Scope entries: ("ns", name), ("sec", name), or ("mut", "").
                scopes: list[tuple[str, str]] = []
                current_ind: str | None = None
                for line in src.splitlines():
                    s = line.strip()
                    if not s:
                        continue
                    m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)\b", s)
                    if m_ns:
                        scopes.append(("ns", m_ns.group(1)))
                        current_ind = None
                        continue
                    m_sec = re.match(r"^section(?:\s+([A-Za-z0-9_.]+))?\b", s)
                    if m_sec:
                        scopes.append(("sec", m_sec.group(1) or ""))
                        current_ind = None
                        continue
                    if re.match(r"^mutual\b", s):
                        scopes.append(("mut", ""))
                        current_ind = None
                        continue
                    m_end = re.match(r"^end(?:\s+([A-Za-z0-9_.]+))?\b", s)
                    if m_end and scopes:
                        end_name = m_end.group(1) or ""
                        if not end_name or scopes[-1][1] == end_name:
                            scopes.pop()
                        current_ind = None
                        continue
                    prefix = ".".join(v for kind, v in scopes if kind == "ns")
                    m_decl = re.match(
                        r"^(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*"
                        r"(def|theorem|abbrev|inductive|structure|class|opaque|axiom)\s+"
                        r"([A-Za-z_][A-Za-z0-9_.']*)\b",
                        s,
                    )
                    if m_decl:
                        kind, name = m_decl.group(1), m_decl.group(2)
                        fqn = f"{prefix}.{name}" if prefix else name
                        all_fqns.add(fqn)
                        current_ind = fqn if kind == "inductive" else None
                        continue
                    if current_ind and s.startswith("|"):
                        for part in s.split("|")[1:]:
                            m_ctor = re.match(r"^\s*([A-Za-z_][A-Za-z0-9_']*)\b", part)
                            if m_ctor:
                                all_fqns.add(f"{current_ind}.{m_ctor.group(1)}")

        missing: list[str] = []
        for claim, proof, reqs in cpc.CANARY_SPECS:
            for fqn in (claim, proof, *reqs):
                if fqn not in all_fqns:
                    missing.append(f"canary {claim}: {fqn}")
        for witness_fqn, w_reqs in cpc.WITNESS_SPECS:
            for fqn in (witness_fqn, *w_reqs):
                if fqn not in all_fqns:
                    missing.append(f"witness {witness_fqn}: {fqn}")
        self.assertEqual(missing, [], f"unresolved spec/witness FQNs: {missing}")
        self.assertNotIn("Anneal.Pass2Canaries.mkIntToIntCastProg", all_fqns)

    def test_minimal_static_fixture_stays_writable_from_readonly_source_tree(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            ro_src = Path(tmp) / "ro_src"
            _copy_minimal_repo_for_static(ro_src)
            ro_files: list[Path] = []
            ro_dirs: list[Path] = []
            for p in ro_src.rglob("*"):
                if p.is_file():
                    p.chmod(0o444)
                    ro_files.append(p)
                elif p.is_dir():
                    ro_dirs.append(p)
            for d in sorted(ro_dirs, key=lambda p: len(p.parts), reverse=True):
                d.chmod(0o555)
            try:
                dst = Path(tmp) / "writable_dst"
                _copy_minimal_repo_for_static(dst, src_root=ro_src)
                self.assertEqual(cpc.check_static_invariants(dst), [])
                proofs = dst / "ci/fixtures/canaries/Pass2CanaryProofs.lean"
                checks = dst / "ci/checks.toml"
                run_check = dst / "ci/run_anneal_check.sh"
                for staged in (proofs, checks, run_check):
                    self.assertTrue(
                        staged.stat().st_mode & 0o200,
                        f"expected writable staged file mode for {staged}",
                    )
                proofs.write_text(
                    proofs.read_text(encoding="utf-8") + "\n-- mutated\n",
                    encoding="utf-8",
                )
                checks.write_text(
                    checks.read_text(encoding="utf-8") + "\n",
                    encoding="utf-8",
                )
                run_check.write_text(
                    run_check.read_text(encoding="utf-8") + "\n",
                    encoding="utf-8",
                )
            finally:
                for d in ro_dirs:
                    d.chmod(0o755)
                for f in ro_files:
                    f.chmod(0o644)

    def test_rejects_ir_sig_in_canaries_dir(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            _copy_minimal_repo_for_static(root)
            (root / "ci/fixtures/canaries/Pass2CanaryProofs.ir.sig").write_bytes(b"x")
            errs = cpc.check_static_invariants(root)
            self.assertTrue(
                any("compiled artifact forbidden" in e for e in errs), errs
            )

    def test_miri_cache_staging_rejects_symlinks_and_propagates_misses(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cache = root / "cache"
            out_lib = root / "out"
            pin = root / "UPSTREAM_PIN.json"
            cache.mkdir()
            out_lib.mkdir()

            def _write(rel: str, data: bytes) -> str:
                p = cache / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_bytes(data)
                return hashlib.sha256(data).hexdigest()

            sha_base = _write("Miri/Base.olean", b"base")
            sha_child = _write("Miri/Child.olean", b"child")
            sha_leaf = _write("Miri/Sub/Leaf.olean", b"leaf")
            pin.write_text(
                json.dumps(
                    {
                        "execution_machine_closure": [
                            {"module": "Miri.Base", "olean_sha256": sha_base},
                            {"module": "Miri.Child", "olean_sha256": sha_child},
                            {"module": "Miri.Sub.Leaf", "olean_sha256": sha_leaf},
                        ]
                    }
                ),
                encoding="utf-8",
            )
            imports = {
                "Miri.Base": [],
                "Miri.Child": ["Miri.Base"],
                "Miri.Sub.Leaf": [],
            }

            # Symlinked cache root fails closed before is_dir().
            if hasattr(os, "symlink"):
                link_cache = root / "cache-link"
                link_cache.symlink_to(cache)
                with self.assertRaises(RuntimeError):
                    cpc._stage_verified_miri_cache(
                        pin, out_lib, link_cache, imports_map=imports
                    )

            # Corrupt upstream Miri.Base -> Miri.Child invalidated transitively;
            # independent Miri.Sub.Leaf remains staged.
            (cache / "Miri/Base.olean").write_bytes(b"corrupted")
            staged = cpc._stage_verified_miri_cache(
                pin, out_lib, cache, imports_map=imports
            )
            self.assertEqual(staged, {"Miri.Sub.Leaf"})
            self.assertFalse((out_lib / "Miri/Child.olean").exists())
            self.assertTrue((out_lib / "Miri/Sub/Leaf.olean").is_file())

            # Symlinked intermediate directory Miri/Sub rejected.
            if hasattr(os, "symlink"):
                out_lib2 = root / "out2"
                out_lib2.mkdir()
                real_sub = root / "real_sub"
                real_sub.mkdir()
                shutil.copyfile(cache / "Miri/Sub/Leaf.olean", real_sub / "Leaf.olean")
                shutil.rmtree(cache / "Miri/Sub")
                (cache / "Miri/Sub").symlink_to(real_sub)
                staged2 = cpc._stage_verified_miri_cache(
                    pin, out_lib2, cache, imports_map=imports
                )
                self.assertEqual(staged2, set())
                self.assertFalse((out_lib2 / "Miri/Sub/Leaf.olean").exists())

            # Cache inside repo_root fails closed.
            fake_repo = root / "repo"
            inner_cache = fake_repo / "miri-cache"
            inner_cache.mkdir(parents=True)
            with self.assertRaises(RuntimeError) as ctx:
                cpc._stage_verified_miri_cache(
                    pin, out_lib, inner_cache, imports_map=imports, repo_root=fake_repo
                )
            self.assertIn("inside repo root", str(ctx.exception))

            # Copy-then-hash TOCTOU protection: SHA-256 hashes only private
            # staged copies, never external cache paths directly.
            cache3 = root / "cache3"
            out_lib3 = root / "out3"
            cache3.mkdir()
            out_lib3.mkdir()
            p3 = cache3 / "Miri/Solo.olean"
            p3.parent.mkdir(parents=True)
            p3.write_bytes(b"solo-bytes")
            sha_solo = hashlib.sha256(b"solo-bytes").hexdigest()
            pin3 = root / "pin3.json"
            pin3.write_text(
                json.dumps(
                    {
                        "execution_machine_closure": [
                            {"module": "Miri.Solo", "olean_sha256": sha_solo}
                        ]
                    }
                ),
                encoding="utf-8",
            )
            hashed_paths: list[Path] = []
            orig_sha = cpc._sha256_file

            def _recording_sha(path: Path) -> str:
                hashed_paths.append(path.resolve())
                return orig_sha(path)

            with mock.patch.object(cpc, "_sha256_file", side_effect=_recording_sha):
                staged3 = cpc._stage_verified_miri_cache(
                    pin3,
                    out_lib3,
                    cache3,
                    imports_map={"Miri.Solo": []},
                    repo_root=fake_repo,
                )
            self.assertEqual(staged3, {"Miri.Solo"})
            self.assertEqual(len(hashed_paths), 1)
            self.assertFalse(hashed_paths[0].is_relative_to(cache3.resolve()))
            self.assertTrue((out_lib3 / "Miri/Solo.olean").is_file())

    def test_sandbox_probe_requires_disable_userns_and_never_falls_back(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            fake_bwrap = Path(tmp) / "bwrap"
            fake_bwrap.write_text("#!/bin/sh\n", encoding="utf-8")
            seen_argv: list[list[str]] = []

            def _fake_run(argv, **kwargs):
                seen_argv.append(list(argv))
                if "--disable-userns" in argv:
                    return subprocess.CompletedProcess(
                        argv, 1, "", "disable-userns unsupported"
                    )
                return subprocess.CompletedProcess(argv, 0, "", "")

            with mock.patch.object(cpc.subprocess, "run", side_effect=_fake_run):
                with self.assertRaises(RuntimeError) as ctx:
                    cpc._LeanSandbox.probe(candidates=(fake_bwrap,))
            self.assertIn("--disable-userns", str(ctx.exception))
            self.assertEqual(len(seen_argv), 1)
            self.assertIn("--disable-userns", seen_argv[0])

        with mock.patch.dict(os.environ, {"ANNEAL_CI_STRICT": "1"}):
            with self.assertRaises(RuntimeError) as ctx:
                cpc.verify_canary_closure_with_lean(
                    lean_bin=Path("/nonexistent/lean"),
                    canary_sources={},
                    dep_sources={},
                    allow_unsandboxed=True,
                )
            self.assertIn("ANNEAL_CI_STRICT=1", str(ctx.exception))

    def test_compile_promotion_rejects_symlink_ancestors_and_missing_olean(
        self,
    ) -> None:
        def _make_fake(mode: str):
            def _fake_run(cmd, **kwargs):
                stage_olean = Path(cmd[cmd.index("-o") + 1])
                stage_dir = Path(kwargs["rw"][0])
                if mode == "ok":
                    stage_olean.write_bytes(b"olean")
                elif mode == "symlink_ancestor":
                    evil = stage_dir.parent / "evil-dir"
                    evil.mkdir(exist_ok=True)
                    (evil / stage_olean.name).write_bytes(b"evil")
                    shutil.rmtree(stage_olean.parent)
                    stage_olean.parent.symlink_to(evil)
                elif mode == "fifo":
                    os.mkfifo(stage_olean)
                # mode == "missing": write nothing.
                return subprocess.CompletedProcess(cmd, 0, "", "")

            return _fake_run

        cases = [("ok", None), ("missing", "produced no .olean")]
        if hasattr(os, "symlink"):
            cases.append(("symlink_ancestor", "artifact ancestor"))
        if hasattr(os, "mkfifo"):
            cases.append(("fifo", "cannot promote non-regular artifact"))
        for mode, expect in cases:
            with self.subTest(mode=mode):
                with tempfile.TemporaryDirectory() as tmp:
                    tmp_path = Path(tmp).resolve()
                    out_lib = tmp_path / "out"
                    out_lib.mkdir()
                    with mock.patch.object(
                        cpc, "_run_lean_command", side_effect=_make_fake(mode)
                    ):
                        call = lambda: cpc._compile_lean_module(  # noqa: E731
                            Path("/fake/lean"),
                            Path("/fake"),
                            tmp_path,
                            out_lib,
                            [out_lib],
                            "Miri.Sub.Leaf",
                            tmp_path / "Leaf.lean",
                            2048,
                            True,
                            None,
                            tmp_path,
                        )
                        if expect is None:
                            call()
                            promoted = out_lib / "Miri/Sub/Leaf.olean"
                            self.assertTrue(promoted.is_file())
                            self.assertFalse(promoted.is_symlink())
                        else:
                            with self.assertRaises(RuntimeError) as ctx:
                                call()
                            self.assertIn(expect, str(ctx.exception))
                            self.assertFalse(
                                (out_lib / "Miri/Sub/Leaf.olean").exists()
                            )

    def test_strict_ci_fails_when_lean_or_bwrap_unavailable(self) -> None:
        inst = Pass2CanariesLeanTests("test_live_canaries_pass_lean_parser_preflight")
        with mock.patch.object(Pass2CanariesLeanTests, "_PROBE", None):
            with mock.patch.dict(os.environ, {"ANNEAL_CI_STRICT": "1"}):
                with self.assertRaises(AssertionError):
                    inst._require_lean_and_sandbox()
            with mock.patch.dict(os.environ, {"ANNEAL_CI_STRICT": "0"}):
                with self.assertRaises(unittest.SkipTest):
                    inst._require_lean_and_sandbox()

    def test_lean_subprocess_env_is_allowlisted_and_bwrap_clears_env(self) -> None:
        secret = "ghs_secret_canary_test_token_value"
        with mock.patch.dict(
            os.environ,
            {
                "GITHUB_TOKEN": secret,
                "ACTIONS_RUNTIME_TOKEN": secret,
                "LEAN_PATH": "/evil/path",
            },
        ):
            env = cpc._lean_subprocess_env(
                Path("/opt/lean"), [Path("/tmp/trusted-lib")]
            )
        self.assertNotIn("GITHUB_TOKEN", env)
        self.assertNotIn("ACTIONS_RUNTIME_TOKEN", env)
        self.assertEqual(env["LEAN_SYSROOT"], "/opt/lean")
        self.assertEqual(env["LEAN_PATH"], "/tmp/trusted-lib")

        sb = cpc._LeanSandbox(Path("/usr/bin/bwrap"), disable_userns=True)
        argv = sb.argv(
            ["/opt/lean/bin/lean"],
            ro=[Path("/opt/lean")],
            rw=[Path("/tmp/out")],
            cwd=Path("/"),
            env=env,
        )
        self.assertIn("--clearenv", argv)
        self.assertIn("--unshare-all", argv)
        self.assertIn("--disable-userns", argv)
        self.assertIn("--cap-drop", argv)
        self.assertNotIn(secret, " ".join(argv))


class Pass2CanariesLeanTests(unittest.TestCase):
    """Real Lean 4.35 sandboxed parser-preflight and kernel-replay tests."""

    _PROBE: tuple[Path, cpc._LeanSandbox] | None = None

    @classmethod
    def setUpClass(cls) -> None:
        cls._PROBE = _find_pinned_lean_and_sandbox()

    def _require_lean_and_sandbox(self) -> tuple[Path, cpc._LeanSandbox]:
        if self._PROBE is None:
            msg = (
                f"pinned Lean v{_pinned_lean_version()} and/or bwrap unavailable"
            )
            if os.environ.get("ANNEAL_CI_STRICT") == "1":
                self.fail(msg)
            self.skipTest(msg)
        assert self._PROBE is not None
        return self._PROBE

    def _run_synthetic(
        self,
        *,
        fixtures_src: str,
        claims_src: str,
        proofs_src: str,
        dep_src: str | None = None,
        extra_deps: dict[str, str] | None = None,
        canary_specs: tuple[tuple[str, str, tuple[str, ...]], ...] = (
            ("S.c1", "S.p1", ("S.req",)),
        ),
        witness_specs: tuple[tuple[str, tuple[str, ...]], ...] = (
            ("S.w1", ("S.req",)),
        ),
        allowed_prefixes: tuple[str, ...] = (
            "Init.Prelude",
            "Dep",
        ),
        allowed_exact: tuple[str, ...] = (
            "Pass2CanaryFixtures",
            "Pass2CanaryClaims",
        ),
    ) -> str:
        lean_bin, _sb = self._require_lean_and_sandbox()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cdir = root / "c"
            ddir = root / "d"
            cdir.mkdir()
            ddir.mkdir()
            (cdir / "Pass2CanaryFixtures.lean").write_text(
                fixtures_src, encoding="utf-8"
            )
            (cdir / "Pass2CanaryClaims.lean").write_text(
                claims_src, encoding="utf-8"
            )
            (cdir / "Pass2CanaryProofs.lean").write_text(
                proofs_src, encoding="utf-8"
            )
            dep_sources: dict[str, tuple[str, Path, Path]] = {}
            if dep_src is not None:
                dep_file = ddir / "Dep.lean"
                dep_file.write_text(dep_src, encoding="utf-8")
                dep_sources["Dep"] = ("trusted", ddir, dep_file)
            for mod_name, mod_src in (extra_deps or {}).items():
                mod_file = ddir / f"{mod_name.replace('.', '/')}.lean"
                mod_file.parent.mkdir(parents=True, exist_ok=True)
                mod_file.write_text(mod_src, encoding="utf-8")
                dep_sources[mod_name] = ("trusted", ddir, mod_file)
            canary_sources = {
                "Pass2CanaryFixtures": (cdir, cdir / "Pass2CanaryFixtures.lean"),
                "Pass2CanaryClaims": (cdir, cdir / "Pass2CanaryClaims.lean"),
                "Pass2CanaryProofs": (cdir, cdir / "Pass2CanaryProofs.lean"),
            }
            return cpc.verify_canary_closure_with_lean(
                lean_bin=lean_bin,
                canary_sources=canary_sources,
                dep_sources=dep_sources,
                canary_specs=canary_specs,
                witness_specs=witness_specs,
                allowed_import_prefixes=allowed_prefixes,
                allowed_exact_imports=allowed_exact,
            )

    def test_live_canaries_pass_lean_parser_preflight(self) -> None:
        lean_bin, sb = self._require_lean_and_sandbox()
        sysroot = lean_bin.resolve().parent.parent
        canary_sources = {
            Path(f).stem: (ANNEAL_ROOT / "ci/fixtures/canaries" / f).resolve()
            for f in cpc.CANARY_MODULE_FILES
        }
        with tempfile.TemporaryDirectory() as tmp:
            cpc._run_parser_preflight(
                lean_bin=lean_bin.resolve(),
                lean_sysroot=sysroot,
                canary_sources=canary_sources,
                allowed_import_prefixes=cpc.ALLOWED_IMPORT_PREFIXES,
                allowed_exact_imports=cpc.ALLOWED_EXACT_IMPORTS,
                forbidden_import_prefixes=cpc.FORBIDDEN_IMPORT_PREFIXES,
                sandbox=sb,
                host_tmp_root=Path(tmp).resolve(),
            )

    def test_parser_preflight_rejects_escape_constructs(self) -> None:
        lean_bin, sb = self._require_lean_and_sandbox()
        sysroot = lean_bin.resolve().parent.parent
        bad_bodies = (
            ("prelude\nimport Lean\n", "disallowed import `Lean`"),
            (
                "prelude\nimport all Init.Prelude\n",
                "cannot use `import all` without `module`",
            ),
            (
                "module\nprelude\nimport all Init.Prelude\n",
                "`module` header is forbidden in canaries",
            ),
            (
                "prelude\nset_option «debug».«skipKernelTC» true\n",
                "disallowed top-level command `Lean.Parser.Command.set_option`",
            ),
            (
                "prelude\nrun_cmd pure ()\n",
                "disallowed top-level command `Lean.runCmd`",
            ),
            (
                "prelude\n#eval 1\n",
                "disallowed top-level command `Lean.Parser.Command.eval`",
            ),
            (
                "prelude\nimport Init.Prelude\nelab \"x\" : term => pure ()\n",
                "disallowed top-level command `Lean.Parser.Command.elab`",
            ),
            (
                "prelude\nmacro \"x\" : term => `(0)\n",
                "disallowed top-level command `Lean.Parser.Command.macro`",
            ),
            (
                "prelude\ninitialize pure ()\n",
                "disallowed top-level command `Lean.Parser.Command.initialize`",
            ),
            (
                "prelude\nimport Init.Prelude\n@[implemented_by x] def f : Nat := 0\n",
                "`@[...]` attributes are forbidden",
            ),
            (
                "prelude\nimport Init.Prelude\nunsafe def u : Nat := 0\n",
                "`unsafe` declaration modifier is forbidden",
            ),
            (
                "prelude\nimport Init.Prelude\npartial def p : Nat := p\n",
                "`partial` declaration modifier is forbidden",
            ),
            (
                "prelude\nimport Init.Prelude\nmeta def m : Nat := 0\n",
                "declaration modifier",
            ),
            (
                "prelude\nimport Init.Prelude\nnonrec def n : Nat := 0\n",
                "declaration modifier",
            ),
            (
                "prelude\nimport Init.Prelude\nprotected def p : Nat := 0\n",
                "declaration modifier",
            ),
            (
                "prelude\nimport Init.Prelude\ntheorem s : False := sorry\n",
                "disallowed AST node kind `Lean.Parser.Term.sorry`",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "def x : Nat := set_option debug.skipKernelTC true in Nat.zero\n",
                "disallowed AST node kind `Lean.Parser.Term.set_option`",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "theorem x : True := by set_option trace.Meta.debug true in exact True.intro\n",
                "disallowed AST node kind `Lean.Parser.Tactic.set_option`",
            ),
            (
                "prelude\nimport Init.Prelude\ndef x : Nat := unsafe Nat.zero\n",
                "disallowed AST node kind `Lean.Parser.Term.unsafe`",
            ),
            (
                "prelude\nimport Init.Prelude\ndef x : Nat := open Nat in zero\n",
                "disallowed AST node kind `Lean.Parser.Term.open`",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "theorem x (h : True := by exact True.intro) : True := h\n",
                "disallowed AST node kind `Lean.Parser.Term.binderTactic`",
            ),
            (
                "prelude\nimport Init.Prelude\ntheorem x : True := by bv_decide\n",
                "disallowed AST node kind `Lean.Parser.Tactic.bvDecide`",
            ),
            (
                "prelude\nimport Init.Prelude\ntheorem x : True := by decide!\n",
                "parseCommand error or recovery",
            ),
            (
                "prelude\nimport Init.Prelude\ndef x : Nat := foo! Nat.zero\n",
                "forbidden identifier `foo!` in AST",
            ),
            (
                "prelude\nimport Init.Prelude\ntheorem x : True := by decide +native\n",
                "disallowed AST node kind `Lean.Parser.Tactic.configItem`",
            ),
            (
                "prelude\nimport Init.Prelude\ntheorem x : True := by grind\n",
                "disallowed AST node kind `Lean.Parser.Tactic.grind`",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "theorem x : True := by dbg_trace \"hi\"; exact True.intro\n",
                "disallowed AST node kind `Lean.Parser.Tactic.dbgTrace`",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "theorem x : True := by sleep 1\n",
                "disallowed AST node kind `Lean.Parser.Tactic.sleep`",
            ),
            (
                "prelude\nimport Init.Prelude\ndef x : BaseIO Unit := sorry\n",
                "forbidden identifier `BaseIO` in AST",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "def x : Nat := dbgTraceVal Nat.zero\n",
                "forbidden identifier `dbgTraceVal` in AST",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "def x : Nat := includeStr\n",
                "forbidden identifier `includeStr` in AST",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "def x : String := include_str \"foo\"\n",
                "disallowed AST node kind `Lean.includeStr`",
            ),
            (
                "prelude\nimport Init.PreludeEvil\n",
                "disallowed import `Init.PreludeEvil`",
            ),
            (
                "prelude\nimport Init.Meta\n",
                "disallowed import `Init.Meta`",
            ),
            (
                "prelude\nimport Std.Internal.UV\n",
                "disallowed import `Std.Internal.UV`",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "def x : Nat := Init.System.IO\n",
                "forbidden identifier `Init.System.IO` in AST",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "def x : Nat := Init.Util.lean_dbg_trace\n",
                "forbidden identifier `Init.Util.lean_dbg_trace` in AST",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "def x : Nat := Init.Data.Array.outOfBounds\n",
                "forbidden identifier `Init.Data.Array.outOfBounds` in AST",
            ),
            (
                "prelude\nimport Init.Prelude\n#exit\ntheorem bad : False := sorry\n",
                "disallowed top-level command `Lean.Parser.Command.exit`",
            ),
            (
                "prelude\nimport Init.Prelude\ndef broken : Nat := (\n",
                "parseCommand error or recovery",
            ),
            (
                "prelude\nimport Init.Prelude\nend Nonexistent\n",
                "unexpected `end` with no active scope",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "namespace _root_.Trusted.Sub\n"
                "def spoof : Nat := Nat.zero\n"
                "end _root_.Trusted.Sub\n",
                "`_root_` is forbidden in namespace headers",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "def Foo._root_.Trusted.x : Nat := Nat.zero\n",
                "reserved `_root_`/`_private` component in declaration name",
            ),
            (
                "prelude\nimport Init.Prelude\nopen Init\n"
                "def x : Nat := Meta.foo\n",
                "forbidden identifier `Meta.foo` (resolves to `Init.Meta.foo`)",
            ),
            (
                "prelude\nimport Init.Prelude\ndef _root_.Trusted.leak : Nat := Nat.zero\n",
                "cannot declare in forbidden namespace `Trusted`",
            ),
            (
                "prelude\nimport Init.Prelude\n"
                "def Nat.gcd (_ _ : Nat) : Nat := Nat.zero\n",
                "cannot declare in forbidden namespace `Nat`",
            ),
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_root = Path(tmp).resolve()
            for idx, (src_text, expected_substr) in enumerate(bad_bodies):
                with self.subTest(idx=idx, expected=expected_substr):
                    bad_file = tmp_root / f"Bad{idx}.lean"
                    bad_file.write_text(src_text, encoding="utf-8")
                    with self.assertRaises(RuntimeError) as ctx:
                        cpc._run_parser_preflight(
                            lean_bin=lean_bin.resolve(),
                            lean_sysroot=sysroot,
                            canary_sources={f"Bad{idx}": bad_file},
                            allowed_import_prefixes=("Init.Prelude",),
                            allowed_exact_imports=(),
                            forbidden_import_prefixes=cpc.FORBIDDEN_IMPORT_PREFIXES,
                            sandbox=sb,
                            host_tmp_root=tmp_root,
                        )
                    self.assertIn(expected_substr, str(ctx.exception))

    def test_positive_and_negative_semantic_probe_controls(self) -> None:
        base_fix = (
            "prelude\nimport Init.Prelude\n"
            "namespace S\ndef req : Nat := Nat.zero\nend S\n"
        )
        base_clm = (
            "prelude\nimport Pass2CanaryFixtures\n"
            "namespace S\ndef c1 : Prop := Eq req Nat.zero\nend S\n"
        )
        base_prf = (
            "prelude\nimport Pass2CanaryClaims\n"
            "namespace S\n"
            "theorem p1 : c1 := Eq.refl Nat.zero\n"
            "theorem w1 : Eq req Nat.zero := Eq.refl Nat.zero\n"
            "end S\n"
        )

        # Positive control passes end-to-end inside bwrap + Kernel replay.
        ok = self._run_synthetic(
            fixtures_src=base_fix, claims_src=base_clm, proofs_src=base_prf
        )
        self.assertIn("PASS: replayed and verified 1 Pass 2 canary", ok)

        # Negative 1: weakened claim omitting required constant.
        with self.assertRaises(RuntimeError) as ctx:
            self._run_synthetic(
                fixtures_src=base_fix,
                claims_src=(
                    "prelude\nimport Pass2CanaryFixtures\n"
                    "namespace S\ndef c1 : Prop := Eq Nat.zero Nat.zero\nend S\n"
                ),
                proofs_src=base_prf,
            )
        self.assertIn("body must reference S.req", str(ctx.exception))

        # Negative 2: wrong proof type.
        with self.assertRaises(RuntimeError) as ctx:
            self._run_synthetic(
                fixtures_src=base_fix,
                claims_src=base_clm,
                proofs_src=(
                    "prelude\nimport Pass2CanaryClaims\n"
                    "namespace S\n"
                    "theorem p1 : True := True.intro\n"
                    "theorem w1 : True := True.intro\n"
                    "end S\n"
                ),
            )
        self.assertIn("must prove S.c1 directly", str(ctx.exception))

        # Negative 3: wrong claim module (defined in Fixtures, not Claims).
        with self.assertRaises(RuntimeError) as ctx:
            self._run_synthetic(
                fixtures_src=(
                    "prelude\nimport Init.Prelude\n"
                    "namespace S\ndef req : Nat := Nat.zero\n"
                    "def c1 : Prop := Eq req Nat.zero\nend S\n"
                ),
                claims_src="prelude\nimport Pass2CanaryFixtures\n",
                proofs_src=base_prf,
            )
        self.assertIn("expected S.c1 in Pass2CanaryClaims", str(ctx.exception))

        # Negative 4: wrong proof module (theorem in Claims, not Proofs).
        with self.assertRaises(RuntimeError) as ctx:
            self._run_synthetic(
                fixtures_src=base_fix,
                claims_src=(
                    "prelude\nimport Pass2CanaryFixtures\n"
                    "namespace S\ndef c1 : Prop := Eq req Nat.zero\n"
                    "theorem p1 : c1 := Eq.refl Nat.zero\nend S\n"
                ),
                proofs_src=(
                    "prelude\nimport Pass2CanaryClaims\n"
                    "namespace S\ntheorem w1 : True := True.intro\nend S\n"
                ),
            )
        self.assertIn("expected S.p1 in Pass2CanaryProofs", str(ctx.exception))

        # Negative 5a: universe-polymorphic claim rejected at Stage 0 preflight.
        with self.assertRaises(RuntimeError) as ctx:
            self._run_synthetic(
                fixtures_src=base_fix,
                claims_src=(
                    "prelude\nimport Pass2CanaryFixtures\n"
                    "namespace S\n"
                    "def c1.{u} : Prop := ∀ (_ : PUnit.{u + 1}), Eq req Nat.zero\n"
                    "end S\n"
                ),
                proofs_src=(
                    "prelude\nimport Pass2CanaryClaims\n"
                    "namespace S\n"
                    "theorem p1 : c1.{0} := fun _ => Eq.refl Nat.zero\n"
                    "theorem w1 : Eq req Nat.zero := Eq.refl Nat.zero\n"
                    "end S\n"
                ),
            )
        self.assertIn("disallowed AST node kind", str(ctx.exception))

        # Negative 5b: universe-polymorphic claim rejected at Stage 3 probe.
        lean_bin, sb = self._require_lean_and_sandbox()
        lean_resolved = lean_bin.resolve()
        sysroot = lean_resolved.parent.parent
        with tempfile.TemporaryDirectory() as tmp:
            tp = Path(tmp).resolve()
            sdir = tp / "s"
            ldir = tp / "l"
            sdir.mkdir()
            ldir.mkdir()
            f5 = sdir / "Pass2CanaryFixtures.lean"
            c5 = sdir / "Pass2CanaryClaims.lean"
            p5 = sdir / "Pass2CanaryProofs.lean"
            f5.write_text(base_fix, encoding="utf-8")
            c5.write_text(
                "prelude\nimport Pass2CanaryFixtures\n"
                "namespace S\n"
                "def c1.{u} : Prop := ∀ (_ : PUnit.{u + 1}), Eq req Nat.zero\n"
                "end S\n",
                encoding="utf-8",
            )
            p5.write_text(
                "prelude\nimport Pass2CanaryClaims\n"
                "namespace S\n"
                "theorem p1 : c1.{0} := fun _ => Eq.refl Nat.zero\n"
                "theorem w1 : Eq req Nat.zero := Eq.refl Nat.zero\n"
                "end S\n",
                encoding="utf-8",
            )
            for mod, sp in (
                ("Pass2CanaryFixtures", f5),
                ("Pass2CanaryClaims", c5),
                ("Pass2CanaryProofs", p5),
            ):
                cpc._compile_lean_module(
                    lean_resolved,
                    sysroot,
                    sdir,
                    ldir,
                    [ldir],
                    mod,
                    sp,
                    2048,
                    True,
                    sb,
                    tp,
                )
            with self.assertRaises(RuntimeError) as ctx:
                cpc._run_kernel_probe(
                    lean_bin=lean_resolved,
                    lean_sysroot=sysroot,
                    search_paths=[ldir],
                    canary_specs=(("S.c1", "S.p1", ("S.req",)),),
                    witness_specs=(("S.w1", ("S.req",)),),
                    claim_module="Pass2CanaryClaims",
                    proof_module="Pass2CanaryProofs",
                    canary_modules=(
                        "Pass2CanaryFixtures",
                        "Pass2CanaryClaims",
                        "Pass2CanaryProofs",
                    ),
                    base_imports=("Init.Prelude",),
                    allowed_import_prefixes=("Init.Prelude",),
                    allowed_exact_imports=(
                        "Pass2CanaryFixtures",
                        "Pass2CanaryClaims",
                    ),
                    forbidden_import_prefixes=cpc.FORBIDDEN_IMPORT_PREFIXES,
                    sandbox=sb,
                    host_tmp_root=tp,
                )
            self.assertIn("must have no universe parameters", str(ctx.exception))

        # Negative 6: missing witness theorem.
        with self.assertRaises(RuntimeError) as ctx:
            self._run_synthetic(
                fixtures_src=base_fix,
                claims_src=base_clm,
                proofs_src=(
                    "prelude\nimport Pass2CanaryClaims\n"
                    "namespace S\ntheorem p1 : c1 := Eq.refl Nat.zero\nend S\n"
                ),
            )
        self.assertIn("missing refinement witness theorem S.w1", str(ctx.exception))

        # Negative 7: unapproved axiom in upstream dependency cone.
        with self.assertRaises(RuntimeError) as ctx:
            self._run_synthetic(
                dep_src=(
                    "prelude\nimport Init.Prelude\n"
                    "namespace Dep\naxiom evil : False\nend Dep\n"
                ),
                fixtures_src=base_fix,
                claims_src=base_clm,
                proofs_src=(
                    "prelude\nimport Dep\nimport Pass2CanaryClaims\n"
                    "namespace S\n"
                    "theorem p1 : c1 := False.elim Dep.evil\n"
                    "theorem w1 : Eq req Nat.zero := Eq.refl Nat.zero\n"
                    "end S\n"
                ),
            )
        self.assertIn("forbidden axiom Dep.evil", str(ctx.exception))

        # Negative 8: partial/opaque constant in upstream dependency cone.
        with self.assertRaises(RuntimeError) as ctx:
            self._run_synthetic(
                dep_src=(
                    "prelude\nimport Init.Prelude\n"
                    "namespace Dep\npartial def loop (_ : Nat) : Nat := loop Nat.zero\nend Dep\n"
                ),
                fixtures_src=(
                    "prelude\nimport Init.Prelude\nimport Dep\n"
                    "namespace S\ndef req : Nat := Dep.loop Nat.zero\nend S\n"
                ),
                claims_src=(
                    "prelude\nimport Pass2CanaryFixtures\n"
                    "namespace S\ndef c1 : Prop := Eq req req\nend S\n"
                ),
                proofs_src=(
                    "prelude\nimport Pass2CanaryClaims\n"
                    "namespace S\n"
                    "theorem p1 : c1 := Eq.refl req\n"
                    "theorem w1 : Eq req req := Eq.refl req\n"
                    "end S\n"
                ),
            )
        self.assertIn("opaque/partial non-sysroot constant forbidden", str(ctx.exception))

        # Negative 9: hollowed-out witness theorem omitting required constants.
        with self.assertRaises(RuntimeError) as ctx:
            self._run_synthetic(
                fixtures_src=base_fix,
                claims_src=base_clm,
                proofs_src=(
                    "prelude\nimport Pass2CanaryClaims\n"
                    "namespace S\n"
                    "theorem p1 : c1 := Eq.refl Nat.zero\n"
                    "theorem w1 : True := True.intro\n"
                    "end S\n"
                ),
            )
        self.assertIn("witness S.w1 type must reference S.req", str(ctx.exception))

        # Negative 10: prefix-adjacent module without dot boundary rejected.
        with self.assertRaises(RuntimeError) as ctx:
            self._run_synthetic(
                extra_deps={
                    "DepEvil": "prelude\nimport Init.Prelude\nnamespace DE\ndef x : Nat := Nat.zero\nend DE\n"
                },
                fixtures_src=(
                    "prelude\nimport Init.Prelude\nimport DepEvil\n"
                    "namespace S\ndef req : Nat := DE.x\nend S\n"
                ),
                claims_src=base_clm,
                proofs_src=base_prf,
            )
        self.assertIn("disallowed import `DepEvil`", str(ctx.exception))

        # Negative 11: private declaration in forbidden namespace (Trusted /
        # Miri) rejected in Stage-2 compile-environment preflight before
        # elaboration even runs.
        for ns in ("Trusted", "Miri"):
            with self.subTest(forbidden_ns=ns):
                with self.assertRaises(RuntimeError) as ctx:
                    self._run_synthetic(
                        fixtures_src=(
                            f"{base_fix}\n"
                            f"namespace {ns}\n"
                            "private def hidden : Nat := Nat.zero\n"
                            f"end {ns}\n"
                        ),
                        claims_src=base_clm,
                        proofs_src=base_prf,
                    )
                self.assertIn(
                    f"cannot enter forbidden declaration namespace `{ns}`",
                    str(ctx.exception),
                )

        # Negative 12: dependency-registered macro/syntax is caught by Stage-2
        # compile-environment preflight (Init-only parsing would see Term.app).
        with self.assertRaises(RuntimeError) as ctx:
            self._run_synthetic(
                dep_src=(
                    "prelude\nimport Init\n"
                    "namespace Dep\n"
                    'macro "sneaky_macro" : term => `(Nat.zero)\n'
                    "end Dep\n"
                ),
                fixtures_src=(
                    "prelude\nimport Init.Prelude\nimport Dep\n"
                    "namespace S\ndef req : Nat := sneaky_macro\nend S\n"
                ),
                claims_src=base_clm,
                proofs_src=base_prf,
            )
        self.assertIn("disallowed AST node kind", str(ctx.exception))

        # Negative 13: opening or entering a dependency namespace that holds a
        # scoped syntax/notation extension is rejected by
        # collectScopedExtensionNamespaces in compile-environment preflight.
        scoped_dep = (
            "prelude\nimport Init\n"
            "namespace Dep.ScopedBad\n"
            'scoped notation "bad_tok" => Nat.zero\n'
            "end Dep.ScopedBad\n"
        )
        for bad_stmt in ("open Dep.ScopedBad", "namespace Dep.ScopedBad\nend Dep.ScopedBad"):
            with self.subTest(scoped_stmt=bad_stmt):
                with self.assertRaises(RuntimeError) as ctx:
                    self._run_synthetic(
                        dep_src=scoped_dep,
                        fixtures_src=(
                            "prelude\nimport Init.Prelude\nimport Dep\n"
                            f"{bad_stmt}\n"
                            "namespace S\ndef req : Nat := Nat.zero\nend S\n"
                        ),
                        claims_src=base_clm,
                        proofs_src=base_prf,
                    )
                self.assertIn("with scoped syntax or extensions", str(ctx.exception))

    def test_kernel_replay_rejects_forged_olean(self) -> None:
        lean_bin, sb = self._require_lean_and_sandbox()
        lean_resolved = lean_bin.resolve()
        sysroot = lean_resolved.parent.parent
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp).resolve()
            src_dir = tmp_path / "src"
            c_lib = tmp_path / "canaries-lib"
            empty_lib = tmp_path / "empty-lib"
            for d in (src_dir, c_lib, empty_lib):
                d.mkdir()
            fix = src_dir / "Pass2CanaryFixtures.lean"
            clm = src_dir / "Pass2CanaryClaims.lean"
            fix.write_text(
                "prelude\nimport Init.Prelude\n"
                "namespace S\ndef req : Nat := Nat.zero\nend S\n",
                encoding="utf-8",
            )
            clm.write_text(
                "prelude\nimport Pass2CanaryFixtures\n"
                "namespace S\ndef c1 : Prop := Eq req Nat.zero\nend S\n",
                encoding="utf-8",
            )
            for mod, sp in (("Pass2CanaryFixtures", fix), ("Pass2CanaryClaims", clm)):
                cpc._compile_lean_module(
                    lean_resolved,
                    sysroot,
                    src_dir,
                    c_lib,
                    [c_lib],
                    mod,
                    sp,
                    2048,
                    True,
                    sb,
                    tmp_path,
                )
            forge_script = tmp_path / "forge.lean"
            forge_olean = c_lib / "Pass2CanaryProofs.olean"
            forge_script.write_text(
                "import Lean.Environment\n"
                "open Lean\n"
                "def main (args : List String) : IO Unit := do\n"
                "  let [sp, outPath] := args | throw <| IO.userError \"args\"\n"
                "  searchPathRef.set [System.FilePath.mk sp]\n"
                "  let forgedP1 : ConstantInfo := .thmInfo {\n"
                "    name := `S.p1\n"
                "    levelParams := []\n"
                "    type := mkConst `S.c1\n"
                "    value := mkConst `True.intro\n"
                "  }\n"
                "  let w1 : ConstantInfo := .thmInfo {\n"
                "    name := `S.w1\n"
                "    levelParams := []\n"
                "    type := mkConst `S.c1\n"
                "    value := mkConst `True.intro\n"
                "  }\n"
                "  saveModuleData (System.FilePath.mk outPath) `Pass2CanaryProofs {\n"
                "    isModule := false\n"
                "    imports := #[{ module := `Init.Prelude }, { module := `Pass2CanaryClaims }]\n"
                "    constNames := #[`S.p1, `S.w1]\n"
                "    constants := #[forgedP1, w1]\n"
                "    extraConstNames := #[]\n"
                "    entries := #[]\n"
                "  }\n",
                encoding="utf-8",
            )
            res = cpc._run_lean_command(
                [
                    str(lean_resolved),
                    "--run",
                    str(forge_script),
                    str(sysroot / "lib/lean"),
                    str(forge_olean),
                ],
                sandbox=None,
                lean_sysroot=sysroot,
                lean_paths=[sysroot / "lib/lean"],
                ro=(),
                rw=(),
                host_tmp_root=tmp_path,
                timeout=60.0,
            )
            self.assertEqual(res.returncode, 0, f"{res.stdout}\n{res.stderr}")
            with self.assertRaises(RuntimeError) as ctx:
                cpc._run_kernel_probe(
                    lean_bin=lean_resolved,
                    lean_sysroot=sysroot,
                    search_paths=[empty_lib, c_lib],
                    canary_specs=(("S.c1", "S.p1", ("S.req",)),),
                    witness_specs=(("S.w1", ("S.c1",)),),
                    claim_module="Pass2CanaryClaims",
                    proof_module="Pass2CanaryProofs",
                    canary_modules=(
                        "Pass2CanaryFixtures",
                        "Pass2CanaryClaims",
                        "Pass2CanaryProofs",
                    ),
                    base_imports=("Init.Prelude",),
                    allowed_import_prefixes=("Init.Prelude",),
                    allowed_exact_imports=(
                        "Pass2CanaryFixtures",
                        "Pass2CanaryClaims",
                    ),
                    forbidden_import_prefixes=cpc.FORBIDDEN_IMPORT_PREFIXES,
                    sandbox=sb,
                    host_tmp_root=tmp_path,
                )
            self.assertIn("declaration type mismatch", str(ctx.exception))

            # Stage-3 also rejects forged `_private.<mod>.<idx>.Trusted.*`,
            # `_root_.Trusted.*`, malformed `_root_` constants, `Nat.gcd`,
            # `isModule := true`, and colliding `extraConstNames` entries.
            forged_cases = (
                (
                    "mkPrivateNameCore `Pass2CanaryProofs `Trusted.hidden",
                    "false",
                    "#[]",
                    "declares in forbidden namespace",
                ),
                (
                    'Name.mkStr (Name.mkStr (Name.mkStr (Name.mkSimple "_root_") '
                    '"Trusted") "Sub") "spoof"',
                    "false",
                    "#[]",
                    "declares in forbidden namespace",
                ),
                (
                    'Name.mkStr (Name.mkStr (Name.mkSimple "Foo") "_root_") "bar"',
                    "false",
                    "#[]",
                    "malformed `_root_`/`_private` name",
                ),
                (
                    'Name.mkStr (Name.mkSimple "Nat") "gcd"',
                    "false",
                    "#[]",
                    "declares in forbidden namespace: Nat.gcd",
                ),
                (
                    "`S.okExtra",
                    "true",
                    "#[]",
                    "cannot set isModule",
                ),
                (
                    "`S.okExtra",
                    "false",
                    "#[`S.c1]",
                    "unexpected extraConstName S.c1",
                ),
            )
            for idx, (name_expr, is_mod, extra_expr, expect_msg) in enumerate(
                forged_cases
            ):
                with self.subTest(
                    forged=name_expr, is_module=is_mod, extra=extra_expr
                ):
                    self._assert_forged_name_rejected(
                        idx=idx,
                        name_expr=name_expr,
                        is_module=is_mod,
                        extra_expr=extra_expr,
                        expect_msg=expect_msg,
                        tmp_path=tmp_path,
                        lean_resolved=lean_resolved,
                        sysroot=sysroot,
                        forge_olean=forge_olean,
                        empty_lib=empty_lib,
                        c_lib=c_lib,
                        sb=sb,
                    )

    def _assert_forged_name_rejected(
        self,
        *,
        idx: int,
        name_expr: str,
        is_module: str,
        extra_expr: str,
        expect_msg: str,
        tmp_path: Path,
        lean_resolved: Path,
        sysroot: Path,
        forge_olean: Path,
        empty_lib: Path,
        c_lib: Path,
        sb,
    ) -> None:
        (c_lib / "Pass2CanaryProofs.olean.server").unlink(missing_ok=True)
        (c_lib / "Pass2CanaryProofs.olean.private").unlink(missing_ok=True)
        if is_module == "true":
            mod_src = tmp_path / f"forge_mod_{idx}.lean"
            mod_src.write_text(
                "module\nprelude\npublic import Init.Prelude\n"
                "namespace S\npublic def okExtra : Nat := Nat.zero\nend S\n",
                encoding="utf-8",
            )
            cpc._compile_lean_module(
                lean_resolved,
                sysroot,
                tmp_path,
                c_lib,
                [c_lib],
                "Pass2CanaryProofs",
                mod_src,
                2048,
                False,
                sb,
                tmp_path,
            )
        else:
            forge_priv_script = tmp_path / f"forge_name_{idx}.lean"
            forge_priv_script.write_text(
                "import Lean.Environment\n"
                "open Lean\n"
                "def main (args : List String) : IO Unit := do\n"
                "  let [sp, outPath] := args | throw <| IO.userError \"args\"\n"
                "  searchPathRef.set [System.FilePath.mk sp]\n"
                "  let leak : ConstantInfo := .defnInfo {\n"
                f"    name := {name_expr}\n"
                "    levelParams := []\n"
                "    type := mkConst `Nat\n"
                "    value := mkConst `Nat.zero\n"
                "    hints := .abbrev\n"
                "    safety := .safe\n"
                "  }\n"
                "  saveModuleData (System.FilePath.mk outPath) `Pass2CanaryProofs {\n"
                "    isModule := false\n"
                "    imports := #[{ module := `Init.Prelude }, { module := `Pass2CanaryClaims }]\n"
                "    constNames := #[leak.name]\n"
                "    constants := #[leak]\n"
                f"    extraConstNames := {extra_expr}\n"
                "    entries := #[]\n"
                "  }\n",
                encoding="utf-8",
            )
            res2 = cpc._run_lean_command(
                [
                    str(lean_resolved),
                    "--run",
                    str(forge_priv_script),
                    str(sysroot / "lib/lean"),
                    str(forge_olean),
                ],
                sandbox=None,
                lean_sysroot=sysroot,
                lean_paths=[sysroot / "lib/lean"],
                ro=(),
                rw=(),
                host_tmp_root=tmp_path,
                timeout=60.0,
            )
            self.assertEqual(res2.returncode, 0, f"{res2.stdout}\n{res2.stderr}")
        with self.assertRaises(RuntimeError) as ctx2:
            cpc._run_kernel_probe(
                lean_bin=lean_resolved,
                lean_sysroot=sysroot,
                search_paths=[empty_lib, c_lib],
                canary_specs=(("S.c1", "S.p1", ("S.req",)),),
                witness_specs=(("S.w1", ("S.c1",)),),
                claim_module="Pass2CanaryClaims",
                proof_module="Pass2CanaryProofs",
                canary_modules=(
                    "Pass2CanaryFixtures",
                    "Pass2CanaryClaims",
                    "Pass2CanaryProofs",
                ),
                base_imports=("Init.Prelude",),
                allowed_import_prefixes=("Init.Prelude",),
                allowed_exact_imports=(
                    "Pass2CanaryFixtures",
                    "Pass2CanaryClaims",
                ),
                forbidden_import_prefixes=cpc.FORBIDDEN_IMPORT_PREFIXES,
                sandbox=sb,
                host_tmp_root=tmp_path,
            )
        self.assertIn(expect_msg, str(ctx2.exception))

    def test_verify_canary_closure_resolves_relative_dep_and_repo_paths(self) -> None:
        lean_bin, _sb = self._require_lean_and_sandbox()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cdir = root / "c"
            ddir = root / "d"
            cdir.mkdir()
            ddir.mkdir()
            (ddir / "Dep.lean").write_text(
                "prelude\nimport Init.Prelude\nnamespace Dep\ndef v : Nat := Nat.zero\nend Dep\n",
                encoding="utf-8",
            )
            (cdir / "Pass2CanaryFixtures.lean").write_text(
                "prelude\nimport Init.Prelude\nimport Dep\n"
                "namespace S\ndef req : Nat := Dep.v\nend S\n",
                encoding="utf-8",
            )
            (cdir / "Pass2CanaryClaims.lean").write_text(
                "prelude\nimport Pass2CanaryFixtures\n"
                "namespace S\ndef c1 : Prop := Eq req Nat.zero\nend S\n",
                encoding="utf-8",
            )
            (cdir / "Pass2CanaryProofs.lean").write_text(
                "prelude\nimport Pass2CanaryClaims\n"
                "namespace S\n"
                "theorem p1 : c1 := Eq.refl Nat.zero\n"
                "theorem w1 : Eq req Nat.zero := Eq.refl Nat.zero\n"
                "end S\n",
                encoding="utf-8",
            )
            old_cwd = os.getcwd()
            try:
                os.chdir(root)
                out = cpc.verify_canary_closure_with_lean(
                    lean_bin=lean_bin,
                    canary_sources={
                        "Pass2CanaryFixtures": (Path("c"), Path("c/Pass2CanaryFixtures.lean")),
                        "Pass2CanaryClaims": (Path("c"), Path("c/Pass2CanaryClaims.lean")),
                        "Pass2CanaryProofs": (Path("c"), Path("c/Pass2CanaryProofs.lean")),
                    },
                    dep_sources={"Dep": ("trusted", Path("d"), Path("d/Dep.lean"))},
                    canary_specs=(("S.c1", "S.p1", ("S.req",)),),
                    witness_specs=(("S.w1", ("S.req",)),),
                    allowed_import_prefixes=("Init.Prelude", "Dep"),
                    allowed_exact_imports=("Pass2CanaryFixtures", "Pass2CanaryClaims"),
                    repo_root=Path("."),
                )
            finally:
                os.chdir(old_cwd)
            self.assertIn("PASS: replayed and verified 1 Pass 2 canary", out)


if __name__ == "__main__":
    unittest.main()
