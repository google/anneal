# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Discoverable CI tests for ci/check_contract_lockstep.py and assume_stub."""

from __future__ import annotations

import contextlib
import io
import json
import os
import pathlib
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

CI_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = CI_DIR.parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import check_contract_lockstep as ccl  # noqa: E402


def _make_tree_writable(root: pathlib.Path) -> None:
    """Ensure copied fixture files and directories are owner-writable."""
    for dirpath, _dirnames, filenames in os.walk(root, topdown=True, followlinks=False):
        dp = pathlib.Path(dirpath)
        dp.chmod(stat.S_IMODE(dp.stat().st_mode) | stat.S_IRWXU)
        for name in filenames:
            fp = dp / name
            if not fp.is_symlink():
                fp.chmod(stat.S_IMODE(fp.stat().st_mode) | stat.S_IRUSR | stat.S_IWUSR)


def _stage_minimal_repo(root: pathlib.Path) -> None:
    shutil.copytree(
        REPO_ROOT / "ci" / "contracts",
        root / "ci" / "contracts",
        copy_function=shutil.copyfile,
    )
    shutil.copytree(
        REPO_ROOT / "tests" / "contracts",
        root / "tests" / "contracts",
        copy_function=shutil.copyfile,
    )
    shutil.copytree(
        REPO_ROOT / "tests" / "contracts" / "assume_stub" / "vectors",
        root / "tools" / "anneal-spec" / "tests" / "fixtures" / "assume_stub",
        copy_function=shutil.copyfile,
    )
    _make_tree_writable(root)
    vec_names = sorted(
        p.name
        for b in ("valid", "invalid")
        for p in (REPO_ROOT / "tests" / "contracts" / "assume_stub" / "vectors" / b).glob("*.json")
    )
    for rel, content in [
        (
            "tests/rustc-capture/tests/typed_capture.rs",
            "#[test] fn assume_stub_cli_and_attr_isolate_asm_target_feature_and_foreign_mod() {}\n"
            "#[test] fn assume_stub_scan_skips_synthetic_opaque_lifetime_def_ids_without_hir_id() {}\n"
            "#[test] fn assume_stub_late_bound_regions_in_vec_and_option_box_do_not_ice() {}\n"
            "#[test] fn assume_stub_cli_resolves_fn_despite_same_path_type_or_mod_siblings() {}\n"
            "#[test] fn assume_stub_emits_schema_v5_external_stub_body() {}\n",
        ),
        (
            "tests/cargo-anneal/tests/inspect.rs",
            '#[path = "inspect/assume_stub_contract.rs"]\n'
            "mod assume_stub_contract;\n",
        ),
        (
            "tests/cargo-anneal/tests/inspect/assume_stub_contract.rs",
            "#[test]\nfn check_inspect_assumed_stub() {\n"
            '    let _p = "tests/contracts/assume_stub/vectors";\n'
            "}\n",
        ),
        (
            "tools/anneal-spec/obligations/tests/assume_stub_contract.rs",
            "const VECS: &[&str] = &[\n"
            '    "tests/fixtures/assume_stub",\n'
            + "".join(f'    "{n}",\n' for n in vec_names)
            + "];\n#[test]\nfn check_obligations_assumed_stub() { let _ = VECS; }\n",
        ),
        (
            "tools/anneal-spec/anneal/tests/facade.rs",
            '#[test]\nfn check_facade_assume_stub() { let _ = "assume_stub"; }\n',
        ),
        (
            "tools/anneal-spec/macros/tests/inert.rs",
            '#[test]\nfn check_macros_assume_stub() { let _ = "assume_stub"; }\n',
        ),
        (
            "tools/anneal-spec/lower/tests/lower.rs",
            '#[test]\nfn check_lower_assume_stub() { let _ = "assume_stub"; }\n',
        ),
        (
            "tools/anneal-statement/tests/integration.rs",
            '#[test]\nfn check_statement_assume_stub() { let _ = "assume_stub"; }\n',
        ),
        (
            "ci/test_check_contract_lockstep.py",
            'def test_assume_stub_smoke():\n    assert "assume_stub"\n',
        ),
    ] + (
        [
            (
                "ci/verify_anneal_spec_zerocopy_tests/claim_bound_units.py",
                'def test_claim_bound_assume_stub():\n    assert "assume_stub"\n',
            ),
        ]
        if "ci/verify_anneal_spec_zerocopy_tests/claim_bound_units.py"
        in (root / "ci" / "contracts" / "assume_stub.toml").read_text(encoding="utf-8")
        else []
    ):
        p = root / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(content, encoding="utf-8")
    ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml", write_lean=True)


class TestContractLockstep(unittest.TestCase):
    def test_live_repo_assume_stub_contract_passes(self) -> None:
        errs = ccl.check_contract(REPO_ROOT, REPO_ROOT / "ci" / "contracts" / "assume_stub.toml")
        self.assertEqual(errs, [])

    def test_cli_main_succeeds_on_live_repo(self) -> None:
        self.assertEqual(ccl.main(["--repo-root", str(REPO_ROOT)]), 0)

    def test_lean_fixture_elaborates_when_lean_available(self) -> None:
        toolchain_raw = (REPO_ROOT / "trusted" / "lean" / "lean-toolchain").read_text(encoding="utf-8").strip()
        expected_ver = toolchain_raw.split(":v", 1)[1] if ":v" in toolchain_raw else toolchain_raw.rsplit(":", 1)[-1]
        ver_re = re.compile(rf"\bversion\s+{re.escape(expected_ver)}(?:[^0-9A-Za-z._-]|$)")

        def _scrubbed_lean_env() -> dict[str, str]:
            return {
                k: v
                for k, v in os.environ.items()
                if k not in ("LEAN_SYSROOT", "LEAN_PATH") and not k.startswith("ANNEAL_")
            }

        def _matches_pinned(cand: pathlib.Path) -> bool:
            if not cand.is_file():
                return False
            try:
                vp = subprocess.run(
                    [str(cand), "--version"],
                    capture_output=True,
                    text=True,
                    timeout=15,
                    env=_scrubbed_lean_env(),
                )
            except (OSError, subprocess.TimeoutExpired):
                return False
            return vp.returncode == 0 and bool(ver_re.search(vp.stdout))

        lean_bin: str | None = None
        env_lean = os.environ.get("ANNEAL_LEAN", "").strip()
        if env_lean:
            cand = pathlib.Path(env_lean).expanduser()
            if not cand.is_file():
                self.fail(f"ANNEAL_LEAN points to missing file: {env_lean}")
            resolved = cand.resolve()
            if not _matches_pinned(resolved):
                self.fail(f"ANNEAL_LEAN binary is not pinned Lean v{expected_ver}: {resolved}")
            lean_bin = str(resolved)
        if not lean_bin:
            candidates = [
                pathlib.Path("/opt/anneal-nix/lean-toolchain/bin/lean"),
                pathlib.Path.home()
                / f".elan/toolchains/leanprover--lean4---v{expected_ver}/bin/lean",
            ]
            which_lean = shutil.which("lean")
            if which_lean:
                candidates.append(pathlib.Path(which_lean))
            for cand in candidates:
                resolved = cand.resolve() if cand.exists() else cand
                if _matches_pinned(resolved):
                    lean_bin = str(resolved)
                    break
        if not lean_bin:
            if os.environ.get("ANNEAL_CI_STRICT") == "1":
                self.fail(f"pinned lean v{expected_ver} binary not available under ANNEAL_CI_STRICT=1")
            self.skipTest(f"pinned lean v{expected_ver} binary not available")
        fixture = REPO_ROOT / "tests" / "contracts_test" / "AssumeStubVectors.lean"
        expected_lean = ccl.render_assume_stub_lean_fixture(
            REPO_ROOT / "tests" / "contracts" / "assume_stub" / "vectors"
        )
        self.assertEqual(
            fixture.read_text(encoding="utf-8"),
            expected_lean,
            "AssumeStubVectors.lean drifted from JSON vectors before elaboration",
        )
        p = subprocess.run(
            [lean_bin, str(fixture)],
            capture_output=True,
            text=True,
            timeout=60,
            env=_scrubbed_lean_env(),
        )
        self.assertEqual(p.returncode, 0, f"{p.stdout}\n{p.stderr}")
        self.assertEqual(p.stdout.strip(), "", f"unexpected Lean stdout/warnings: {p.stdout}")
        self.assertEqual(p.stderr.strip(), "", f"unexpected Lean stderr/warnings: {p.stderr}")

    def test_strict_json_types_and_production_envelope_rules(self) -> None:
        # Unknown vector kind fails closed.
        ok, reasons = ccl.evaluate_assume_stub_vector({"kind": "unknown"})
        self.assertFalse(ok)
        self.assertTrue(any("unknown_vector_kind" in r for r in reasons), reasons)

        # Omitted, null, and float 3.0 schema_version fail closed.
        for bad_ver in (None, 3.0, "3", True):
            vec_bad: dict = {
                "kind": "receipt",
                "scope": {},
                "configuration": {},
                "selected": [],
                "census": [],
                "assumptions": [],
            }
            if bad_ver is not None:
                vec_bad["schema_version"] = bad_ver
            ok_v, r_v = ccl.evaluate_assume_stub_vector(vec_bad)
            self.assertFalse(ok_v)
            self.assertIn("invalid_receipt_schema_version", r_v)

        # JSON null for assumed_stubs is treated as absent (matching opt_array).
        ok_null, reasons_null = ccl.evaluate_assume_stub_vector({
            "kind": "receipt",
            "schema_version": 3,
            "scope": {"assumed_stubs": None},
            "configuration": {"assumed_stubs": None},
            "selected": [{"def_id": 1, "path": "demo::caller", "body_index": 0}],
            "census": [{
                "def_id": 1,
                "path": "demo::caller",
                "kind": "Fn",
                "has_body": True,
                "selected": True,
                "required": True,
            }],
            "assumptions": [],
        })
        self.assertTrue(ok_null, reasons_null)

        # Rust str::trim() does NOT treat U+001F (unit separator) as whitespace.
        self.assertEqual(ccl._rust_trim("\x1f"), "\x1f")
        self.assertEqual(ccl._rust_trim(" \t\r\n\u3000"), "")

        # Census-vs-cfg disagreement fails closed
        ok2, reasons2 = ccl.evaluate_assume_stub_vector({
            "kind": "receipt",
            "schema_version": 3,
            "scope": {},
            "configuration": {"assumed_stubs": ["demo::a"]},
            "selected": [],
            "census": [],
            "assumptions": ["items stubbed via --assume-stub or #[anneal::assume_stub] (demo::a) are stubbed"],
        })
        self.assertFalse(ok2)
        self.assertIn("cfg_disagrees_with_census_stubs", reasons2)

        # Non-stub census item missing required schema fields fails closed
        ok3, reasons3 = ccl.evaluate_assume_stub_vector({
            "kind": "receipt",
            "schema_version": 3,
            "scope": {},
            "configuration": {},
            "selected": [],
            "census": [{"def_id": 1, "path": "demo::caller", "selected": True}],
            "assumptions": [],
        })
        self.assertFalse(ok3)
        self.assertIn("malformed_census_item", reasons3)

        # Blank assumed_stubs entry emits dedicated blank_assumed_stub_entry
        ok4, reasons4 = ccl.evaluate_assume_stub_vector({
            "kind": "receipt",
            "schema_version": 3,
            "scope": {"assumed_stubs": ["  "]},
            "configuration": {"assumed_stubs": ["  "]},
            "selected": [],
            "census": [{
                "def_id": 2,
                "path": "  ",
                "kind": "Fn",
                "has_body": True,
                "selected": False,
                "required": True,
                "assumed_stub_reason": "blank",
            }],
            "assumptions": ["items stubbed via --assume-stub or #[anneal::assume_stub] (  ) are stubbed"],
        })
        self.assertFalse(ok4)
        self.assertEqual(reasons4, ["blank_assumed_stub_entry"])

        # Unsorted or duplicate assumed_stubs fail with dedicated code.
        ok5, reasons5 = ccl.evaluate_assume_stub_vector({
            "kind": "receipt",
            "schema_version": 3,
            "scope": {"assumed_stubs": ["demo::b", "demo::a"]},
            "configuration": {"assumed_stubs": ["demo::a", "demo::b"]},
            "selected": [],
            "census": [
                {
                    "def_id": 2,
                    "path": "demo::a",
                    "kind": "Fn",
                    "has_body": True,
                    "selected": False,
                    "required": True,
                    "assumed_stub_reason": "a",
                },
                {
                    "def_id": 3,
                    "path": "demo::b",
                    "kind": "Fn",
                    "has_body": True,
                    "selected": False,
                    "required": True,
                    "assumed_stub_reason": "b",
                },
            ],
            "assumptions": [
                "items stubbed via --assume-stub or #[anneal::assume_stub] (demo::a, demo::b) are stubbed"
            ],
        })
        self.assertFalse(ok5)
        self.assertEqual(reasons5, ["unsorted_or_duplicate_assumed_stubs"])

        # Selected-list stub check fires independently of census[*].selected.
        ok6, reasons6 = ccl.evaluate_assume_stub_vector({
            "kind": "receipt",
            "schema_version": 3,
            "scope": {"assumed_stubs": ["demo::leaf"]},
            "configuration": {"assumed_stubs": ["demo::leaf"]},
            "selected": [{"def_id": 2, "path": "demo::leaf", "body_index": 0}],
            "census": [{
                "def_id": 2,
                "path": "demo::leaf",
                "kind": "Fn",
                "has_body": True,
                "selected": False,
                "required": True,
                "assumed_stub_reason": "leaf",
            }],
            "assumptions": [
                "items stubbed via --assume-stub or #[anneal::assume_stub] (demo::leaf) are stubbed"
            ],
        })
        self.assertFalse(ok6)
        self.assertEqual(reasons6, ["stub_cannot_be_selected"])

    def test_unregistered_camelcase_kebab_sh_and_correspondence_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_minimal_repo(root)
            rogues = [
                ("trusted/audit/src/rogue_stub.rs", "fn rogue_assume_stub() {}\n"),
                ("theory/Anneal/RogueStub.lean", "def rogueAssumeStub : Bool := true\n"),
                ("correspondence/Anneal/Rogue.lean", "def usesAssumedStub : Bool := true\n"),
                ("tools/rogue-tool/src/lib.rs", "const X: &str = \"assumed-stubs\";\n"),
                ("crates/rogue-crate/src/lib.rs", "fn check_assumed_stub() {}\n"),
                ("ci/rogue_wrapper.sh", "#!/bin/sh\ncargo-anneal --assume-stub=foo\n"),
            ]
            for rel, body in rogues:
                p = root / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(body, encoding="utf-8")
            build_out = root / "tools" / "x" / "target" / "gen.rs"
            build_out.parent.mkdir(parents=True, exist_ok=True)
            build_out.write_text("// generated assume_stub artifact\n")
            errs = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            for rel, _ in rogues:
                self.assertTrue(any(rel in e for e in errs), f"missing hit for {rel}: {errs}")
            self.assertFalse(any("tools/x/target/gen.rs" in e for e in errs), errs)

    def test_drifted_lean_fixture_symlink_and_path_traversal_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_minimal_repo(root)
            (root / "tests" / "contracts_test" / "AssumeStubVectors.lean").write_text("-- drifted\n")
            errs = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(any("drifted from JSON vectors" in e for e in errs), errs)

            # Drifted vector mirror fails closed
            mirror_file = (
                root
                / "tools"
                / "anneal-spec"
                / "tests"
                / "fixtures"
                / "assume_stub"
                / "valid"
                / "receipt_clean_baseline.json"
            )
            mirror_file.write_text("{}\n", encoding="utf-8")
            m_errs = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(any("vector_mirror" in e for e in m_errs), m_errs)

            # Symlinked repo_root (e.g. /var -> /private/var) works cleanly.
            with tempfile.TemporaryDirectory() as td_link:
                sym_root = pathlib.Path(td_link) / "repo_alias"
                sym_root.symlink_to(root)
                sym_errs = ccl.check_contract(
                    sym_root, sym_root / "ci" / "contracts" / "assume_stub.toml"
                )
                self.assertTrue(any("vector_mirror" in e for e in sym_errs), sym_errs)

            # Policy file outside trusted ci/contracts/ fails closed.
            untrusted_pol = root / "tests" / "contracts" / "assume_stub" / "contract.toml"
            untrusted_pol.write_text('[contract]\nname = "assume_stub"\nidentifiers = ["x"]\n')
            p_errs = ccl.check_contract(root, untrusted_pol)
            self.assertTrue(any("must live under ci/contracts/" in e for e in p_errs), p_errs)

            # Path traversal rejected
            p, err = ccl._resolve_safe_lean_fixture_path(root, "tests/../trusted/Bad.lean")
            self.assertIsNone(p)
            self.assertIsNotNone(err)

            # Pre-resolve symlink rejected
            real_target = root / "tests" / "real.lean"
            real_target.write_text("-- real\n")
            sym_path = root / "tests" / "sym.lean"
            sym_path.symlink_to(real_target)
            p2, err2 = ccl._resolve_safe_lean_fixture_path(root, "tests/sym.lean")
            self.assertIsNone(p2)
            self.assertIn("symlink", err2 or "")

    def test_wrong_expected_failure_and_unknown_contract_fail_closed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_minimal_repo(root)
            inv = (
                root
                / "tests"
                / "contracts"
                / "assume_stub"
                / "vectors"
                / "invalid"
                / "receipt_stub_scope_not_subset_of_cfg.json"
            )
            doc = json.loads(inv.read_text(encoding="utf-8"))
            doc["expected_failure"] = "stub_cannot_be_selected"
            inv.write_text(json.dumps(doc), encoding="utf-8")
            errs = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(any("expected ['stub_cannot_be_selected']" in e for e in errs), errs)

            unk = root / "ci" / "contracts" / "unknown_demo.toml"
            unk.write_text('[contract]\nname = "unknown_demo"\nidentifiers = ["x"]\n')
            u_errs = ccl.check_contract(root, unk)
            self.assertTrue(any("unregistered contract name" in e for e in u_errs), u_errs)

    def test_disabled_or_commented_capture_property_test_fails_closed(self) -> None:
        target_sym = "assume_stub_emits_schema_v5_external_stub_body"
        for label, bad_decl in [
            ("line_comment", f"// #[test] fn {target_sym}() {{}}\n"),
            ("block_comment", f"/* #[test] fn {target_sym}() {{}} */\n"),
            ("ignored_after", f"#[test]\n#[ignore]\nfn {target_sym}() {{}}\n"),
            ("ignored_before", f"#[ignore = \"skip\"]\n#[test]\nfn {target_sym}() {{}}\n"),
            ("cfg_disabled", f"#[cfg(any())]\n#[test]\nfn {target_sym}() {{}}\n"),
            ("cfg_after", f"#[test]\n#[cfg(feature = \"never\")]\nfn {target_sym}() {{}}\n"),
            ("should_panic", f"#[test]\n#[should_panic]\nfn {target_sym}() {{}}\n"),
            ("should_panic_nv", f"#[test]\n#[should_panic = \"boom\"]\nfn {target_sym}() {{}}\n"),
            ("cfg_mod", f"#[cfg(any())]\nmod gated {{\n#[test]\nfn {target_sym}() {{}}\n}}\n"),
            ("cfg_fn", f"#[cfg(any())]\nfn dead() {{\n#[test]\nfn {target_sym}() {{}}\n}}\n"),
            ("cfg_impl", f"#[cfg(any())]\nimpl S {{\nfn f() {{\n#[test]\nfn {target_sym}() {{}}\n}}\n}}\n"),
            ("macro_rules", f"macro_rules! m {{ () => {{ #[test] fn {target_sym}() {{}} }} }}\n"),
            ("macro_rules_paren", f"macro_rules! m ( () => {{ #[test] fn {target_sym}() {{}} }} );\n"),
            ("macro_rules_bracket", f"macro_rules! m [ () => {{ #[test] fn {target_sym}() {{}} }} ];\n"),
            ("crate_cfg_any", f"#![cfg(any())]\n#[test] fn {target_sym}() {{}}\n"),
        ]:
            with self.subTest(case=label), tempfile.TemporaryDirectory() as td:
                root = pathlib.Path(td)
                _stage_minimal_repo(root)
                tc = root / "tests" / "rustc-capture" / "tests" / "typed_capture.rs"
                orig = tc.read_text(encoding="utf-8")
                tc.write_text(
                    orig.replace(f"#[test] fn {target_sym}() {{}}\n", bad_decl),
                    encoding="utf-8",
                )
                errs = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
                self.assertTrue(
                    any(target_sym in e and "missing or disabled" in e for e in errs),
                    f"{label}: expected failure, got {errs}",
                )

        # Platform-allowed crate cfg (`linux` + `x86_64`) remains active.
        linux_x64_ok = (
            '#![cfg(all(target_os = "linux", target_arch = "x86_64"))]\n'
            f"#[test] fn {target_sym}() {{}}\n"
        )
        self.assertTrue(ccl._has_active_rust_test(linux_x64_ok, target_sym))
        self.assertFalse(ccl._has_active_rust_test(f"#![cfg(windows)]\n#[test] fn {target_sym}() {{}}\n", target_sym))

        # Escaped quote char/byte literals must not break subsequent test scans.
        escaped_ok = (
            "fn helper(c: char, b: u8) -> bool { matches!(c, '\\'' | '\"') && b == b'\\'' }\n"
            f"#[test] fn {target_sym}() {{}}\n"
        )
        self.assertTrue(ccl._has_active_rust_test(escaped_ok, target_sym))
        escaped_commented = (
            "fn helper(c: char) -> bool { matches!(c, '\\'' | '\"') }\n"
            f"// #[test] fn {target_sym}() {{}}\n"
        )
        self.assertFalse(ccl._has_active_rust_test(escaped_commented, target_sym))

        # Empty (0-byte) capture_property_positions.test_entry must fail closed.
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_minimal_repo(root)
            (root / "tests" / "rustc-capture" / "tests" / "typed_capture.rs").write_text("", encoding="utf-8")
            errs = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(any(target_sym in e and "missing or disabled" in e for e in errs), errs)

        # Omitted test_entry with non-empty required_test_symbols fails closed.
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_minimal_repo(root)
            toml_p = root / "ci" / "contracts" / "assume_stub.toml"
            toml_txt = toml_p.read_text(encoding="utf-8")
            toml_p.write_text(
                toml_txt.replace('test_entry = "tests/rustc-capture/tests/typed_capture.rs"', 'test_entry = ""'),
                encoding="utf-8",
            )
            errs = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(any("without test_entry" in e for e in errs), errs)

    def test_consumer_comment_bypass_and_all_policy_guards_fail_closed(self) -> None:
        # 1. Commented-out consumer tests, doc-only vector refs, and missing
        # stems fail closed.
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_minimal_repo(root)
            errs_clean = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertEqual(errs_clean, [], errs_clean)
            inspect_t = root / "tests" / "cargo-anneal" / "tests" / "inspect" / "assume_stub_contract.rs"
            inspect_t.write_text(
                "//! tests/contracts/assume_stub/vectors assumed_stub\n"
                "#[test]\nfn redirected() { let _ = \"other/dir\"; }\n",
                encoding="utf-8",
            )
            oblig_t = root / "tools" / "anneal-spec" / "obligations" / "tests" / "assume_stub_contract.rs"
            orig_oblig = oblig_t.read_text(encoding="utf-8")
            oblig_t.write_text(
                "\n".join(f"// {ln}" for ln in orig_oblig.splitlines()) + "\n",
                encoding="utf-8",
            )
            errs = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(
                any("assume_stub_contract.rs` does not reference any contract identifier" in e for e in errs),
                errs,
            )
            self.assertTrue(
                any("must load `tests/contracts/assume_stub/vectors`" in e for e in errs),
                errs,
            )
            self.assertTrue(any("lacks an active `#[test]`" in e for e in errs), errs)
            self.assertTrue(any("missing static embed for vector" in e for e in errs), errs)

            # Missing consumer test_entry fails closed.
            (root / "tools" / "anneal-spec" / "macros" / "tests" / "inert.rs").unlink()
            errs_miss = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(any("test_entry does not exist" in e for e in errs_miss), errs_miss)

        # 2. Blank exemption reason, contract.name mismatch, and missing
        # registered policy in main() all fail closed.
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_minimal_repo(root)
            pol = root / "ci" / "contracts" / "assume_stub.toml"
            pol_txt = pol.read_text(encoding="utf-8")
            pol.write_text(
                pol_txt.replace(
                    'reason = "Audits Lean Trusted.Framework.AssumedStub declarations rather than JSON receipt envelopes"',
                    'reason = "   "',
                ),
                encoding="utf-8",
            )
            errs_ex = ccl.check_contract(root, pol)
            self.assertTrue(any("missing non-empty reason" in e for e in errs_ex), errs_ex)

            pol.write_text(pol_txt.replace('name = "assume_stub"', 'name = "other"'), encoding="utf-8")
            errs_nm = ccl.check_contract(root, pol)
            self.assertTrue(any("does not match policy filename" in e for e in errs_nm), errs_nm)

            pol.write_text(pol_txt, encoding="utf-8")
            buf = io.StringIO()
            with mock.patch.dict(
                ccl.CONTRACT_REGISTRY,
                {"missing_demo": ccl.CONTRACT_REGISTRY["assume_stub"]},
            ), contextlib.redirect_stderr(buf):
                rc = ccl.main(["--repo-root", str(root)])
            self.assertEqual(rc, 1)
            self.assertIn("registered contract policy missing", buf.getvalue())

            pol.unlink()
            buf2 = io.StringIO()
            with contextlib.redirect_stderr(buf2):
                self.assertEqual(ccl.main(["--repo-root", str(root)]), 1)
            self.assertIn("no contract policies found", buf2.getvalue())

        # 3. Failing valid vector, passing invalid vector, missing schema
        # field, and empty vector buckets all fail closed.
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_minimal_repo(root)
            vpath = root / "tests" / "contracts" / "assume_stub" / "vectors" / "valid" / "receipt_clean_baseline.json"
            vdoc = json.loads(vpath.read_text(encoding="utf-8"))
            vdoc["schema_version"] = 99
            del vdoc["assumptions"]
            vpath.write_text(json.dumps(vdoc), encoding="utf-8")

            ivpath = (
                root / "tests" / "contracts" / "assume_stub" / "vectors" / "invalid"
                / "receipt_stub_empty_array.json"
            )
            ivdoc = json.loads(ivpath.read_text(encoding="utf-8"))
            del ivdoc["scope"]["assumed_stubs"]
            ivpath.write_text(json.dumps(ivdoc), encoding="utf-8")

            errs_v = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(any("missing schema field `assumptions`" in e for e in errs_v), errs_v)
            self.assertTrue(any("valid vector receipt_clean_baseline.json failed invariants" in e for e in errs_v), errs_v)
            self.assertTrue(any("unexpectedly passed invariants" in e for e in errs_v), errs_v)

            for bucket in ("valid", "invalid"):
                for jf in (root / "tests" / "contracts" / "assume_stub" / "vectors" / bucket).glob("*.json"):
                    jf.unlink()
            errs_empty = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(any("no valid vectors" in e for e in errs_empty), errs_empty)
            self.assertTrue(any("no invalid vectors" in e for e in errs_empty), errs_empty)

        # 4. Trusted dirs (ci/, .github/, correspondence/) rejected for outputs.
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            for forbidden in ("ci/Bad.lean", ".github/Bad.lean", "correspondence/Bad.lean"):
                p_bad, err_bad = ccl._resolve_safe_lean_fixture_path(root, forbidden)
                self.assertIsNone(p_bad)
                self.assertIsNotNone(err_bad)

        # 5. Non-root Rust test_entry must be actively compiled by its Cargo
        # test_root (removing or #[cfg(any())]-gating `mod` fails closed).
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_minimal_repo(root)
            inspect_root = root / "tests" / "cargo-anneal" / "tests" / "inspect.rs"
            inspect_root.write_text("// module detached\n", encoding="utf-8")
            errs_det = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(
                any("does not actively compile" in e for e in errs_det), errs_det
            )

            inspect_root.write_text(
                '#[cfg(any())]\n#[path = "inspect/assume_stub_contract.rs"]\n'
                "mod assume_stub_contract;\n",
                encoding="utf-8",
            )
            errs_gated = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(
                any("does not actively compile" in e for e in errs_gated), errs_gated
            )

            inspect_root.write_text(
                '#[path = "inspect/assume_stub_contract.rs"]\nmod assume_stub_contract;\n',
                encoding="utf-8",
            )
            pol = root / "ci" / "contracts" / "assume_stub.toml"
            pol.write_text(
                pol.read_text(encoding="utf-8").replace(
                    'test_root = "tests/cargo-anneal/tests/inspect.rs"\n', ""
                ),
                encoding="utf-8",
            )
            errs_noroot = ccl.check_contract(root, pol)
            self.assertTrue(any("must declare `test_root`" in e for e in errs_noroot), errs_noroot)

        # 6. Python test_entry docstring-only or @unittest.skip tests fail
        # closed.
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            _stage_minimal_repo(root)
            py_t = root / "ci" / "test_check_contract_lockstep.py"
            py_t.write_text(
                '"""\ndef test_fake():\n    assume_stub\n"""\n',
                encoding="utf-8",
            )
            errs_doc = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(any("lacks an active `def test_*`" in e for e in errs_doc), errs_doc)
            self.assertTrue(
                any("does not reference any contract identifier in executable code" in e for e in errs_doc),
                errs_doc,
            )

            py_t.write_text(
                'import unittest\n@unittest.skip("off")\ndef test_skipped():\n    assert "assume_stub"\n',
                encoding="utf-8",
            )
            errs_skip = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(any("lacks an active `def test_*`" in e for e in errs_skip), errs_skip)

            # Preceding header comments + executable def must preserve
            # 1-based line numbers so AST docstring masking stays aligned.
            header_doc_src = (
                "# Copyright 2026 The Fuchsia Authors\n"
                "# License header line 2\n"
                "# assume_stub in comment\n"
                "\n"
                "def test_fake():\n"
                '    """assume_stub only in docstring"""\n'
                "    assert True\n"
            )
            stripped_py = ccl._strip_comments_preserve_strings(header_doc_src, ".py")
            self.assertEqual(len(stripped_py.splitlines()), len(header_doc_src.splitlines()))
            py_t.write_text(header_doc_src, encoding="utf-8")
            errs_hdr = ccl.check_contract(root, root / "ci" / "contracts" / "assume_stub.toml")
            self.assertTrue(
                any("does not reference any contract identifier in executable code" in e for e in errs_hdr),
                errs_hdr,
            )


if __name__ == "__main__":
    unittest.main()
