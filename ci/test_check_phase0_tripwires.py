# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for the modular Phase-0 tripwire CI and Git-history checker."""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))

from tripwire_checker import (
    FilesystemRepoView, check_phase0_diff, check_phase1_cleanup,
    check_tree, load_known_bugs,
)


REPO_ROOT = Path(__file__).resolve().parents[1]
LIVE_TRIPWIRES = REPO_ROOT / "trusted/rustc-capture/src/tripwires.rs"
LIVE_PHASE0_TESTS = REPO_ROOT / "tests/rustc-capture/tests/phase0_tripwires.rs"
LIVE_CARGO_TOML = REPO_ROOT / "tests/rustc-capture/Cargo.toml"
_BUG_ID = "ITREE-REALBUG-deadbeefcafe"
_ACTIVE_ENTRY = (
    f'    PHASE0_TRIPWIRE! {{ bug_id: "{_BUG_ID}", '
    'issue: "https://github.com/google/zerocopy/issues/4415", owner: "anneal", '
    'added_date: "2026-11-28", scope: "Refuse buggy cast", rationale: "Contain", '
    'regression_test: "tests/rustc-capture/tests/phase0_bug.rs::repro_cast_bug", '
    "activation: TripwireActivation::Always, predicate: TripwirePredicate::AnyBody },\n"
)
_PHASE0_RUST_TEST = f'#[test]\nfn repro_cast_bug() {{ assert!("[PHASE0_TRIPWIRE:{_BUG_ID}] unsupported".contains("{_BUG_ID}")); }}\n'
_SLICE_RE = re.compile(
    r"pub(?:\(crate\))?\s+const\s+ACTIVE_PHASE0_TRIPWIRES\s*:\s*&\s*\[\s*Phase0Tripwire\s*\]\s*=\s*&\[.*?\];",
    re.DOTALL,
)
_FENCE_RE = re.compile(
    r"// === PHASE 0 MUTABLE REGISTRY START ===.*?// === PHASE 0 MUTABLE REGISTRY END ===",
    re.DOTALL,
)


def _git(repo: Path, *args: str) -> str:
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, check=True, env=env).stdout.strip()


def _wr(root: Path, rel: str, txt: str) -> Path:
    p = root / rel; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(txt, encoding="utf-8"); return p


def _with_active_slice(tw_text: str, active_entry: str = "") -> str:
    body = f"\n{active_entry}" if active_entry else ""
    rep = f"pub(crate) const ACTIVE_PHASE0_TRIPWIRES: &[Phase0Tripwire] = &[{body}];"
    out, n = _SLICE_RE.subn(rep, tw_text, count=1)
    assert n == 1, "missing ACTIVE_PHASE0_TRIPWIRES"
    return out


def _with_mutable_fence(tw_text: str, active_entry: str = "", helpers: str = "") -> str:
    body = f"\n{active_entry}" if active_entry else ""
    h_block = f"{helpers.rstrip()}\n" if helpers.strip() else ""
    rep = (
        "// === PHASE 0 MUTABLE REGISTRY START ===\n"
        f"{h_block}"
        f"pub(crate) const ACTIVE_PHASE0_TRIPWIRES: &[Phase0Tripwire] = &[{body}];\n"
        "// === PHASE 0 MUTABLE REGISTRY END ==="
    )
    out, n = _FENCE_RE.subn(rep, tw_text, count=1)
    assert n == 1, "missing PHASE 0 MUTABLE REGISTRY fences"
    return out


def _init_mini_repo(root: Path, *, active_entry: str = "", simulated_live_entry: str = "", simulated_live_helpers: str = "", helpers: str = "") -> None:
    txt = LIVE_TRIPWIRES.read_text(encoding="utf-8")
    if simulated_live_entry or simulated_live_helpers:
        txt = _with_mutable_fence(txt, simulated_live_entry, simulated_live_helpers)
    _wr(root, "trusted/rustc-capture/src/tripwires.rs", _with_mutable_fence(txt, active_entry, helpers))
    _wr(root, "tests/rustc-capture/tests/phase0_tripwires.rs", LIVE_PHASE0_TESTS.read_text(encoding="utf-8"))
    _wr(root, "Cargo.toml", '[workspace]\nmembers = ["tests/rustc-capture"]\n')
    _wr(root, "tests/rustc-capture/Cargo.toml", LIVE_CARGO_TOML.read_text(encoding="utf-8"))
    _wr(root, "trusted/lean/Trusted/MirSemantics/Step.lean", "def okStep : Nat := 0\n")
    (root / "ci").mkdir(parents=True, exist_ok=True)


class CheckPhase0TripwiresTests(unittest.TestCase):
    def test_live_repo_passes_and_cli_runs_isolated(self) -> None:
        report = check_tree(REPO_ROOT)
        self.assertTrue(report.ok, report.errors)
        self.assertEqual(report.synthetic_selftest_tripwires, ("ITREE-DEMO-000000000001", "ITREE-DEMO_CRATE-000000000001"))
        from tripwire_checker.checks import (
            _REVIEWED_CI_SIBLING_DEP_DIGESTS,
            compute_live_ci_sibling_dep_digests,
        )
        live_sib_digests, live_sib_errs = compute_live_ci_sibling_dep_digests(REPO_ROOT)
        self.assertEqual(live_sib_errs, [])
        self.assertEqual(live_sib_digests, _REVIEWED_CI_SIBLING_DEP_DIGESTS)
        proc = subprocess.run(
            [sys.executable, "-I", "-B", "./ci/check_phase0_tripwires.py", "--mode", "tree", "--json"],
            cwd=REPO_ROOT, capture_output=True, text=True, check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertTrue(payload["ok"] and payload["mode"] == "tree", payload)
        with tempfile.TemporaryDirectory() as tmp:
            sim_pred = "fn simulated_gate(_: &CrateFacts<'_>) -> bool { true }"
            sim_entry = _ACTIVE_ENTRY.replace("TripwirePredicate::AnyBody", "TripwirePredicate::Crate(simulated_gate)")
            _init_mini_repo(Path(tmp), simulated_live_entry=sim_entry, simulated_live_helpers=sim_pred)
            sim_rep = check_tree(Path(tmp), known_bugs_path=None)
            self.assertTrue(sim_rep.ok, sim_rep.errors)
            self.assertEqual(sim_rep.active_production_tripwires, ())
            self.assertEqual(sim_rep.synthetic_selftest_tripwires, ("ITREE-DEMO-000000000001", "ITREE-DEMO_CRATE-000000000001"))

    def test_rejects_raw_struct_disabled_cfg_stubs_and_unused_helpers(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root)
            tw = root / "trusted/rustc-capture/src/tripwires.rs"
            orig, fence = tw.read_text(encoding="utf-8"), "// === PHASE 0 MUTABLE REGISTRY START ==="
            cases = [
                (orig.replace(fence, "const DECOY: Phase0Tripwire = Phase0Tripwire {};\n" + fence), "raw Phase0Tripwire"),
                (orig.replace(fence, "type Alias = Phase0Tripwire;\n" + fence), "alias referencing Phase0Tripwire"),
                (orig.replace(fence, "use crate::tripwires::Phase0Tripwire as P;\n" + fence), "alias referencing Phase0Tripwire"),
                (_with_active_slice(orig, "    SYNTHETIC_DEMO_TRIPWIRE,\n"), "only PHASE0_TRIPWIRE! invocations"),
                (_with_mutable_fence(orig, "    Phase0Tripwire::hidden(),\n", "impl Phase0Tripwire { const fn hidden() -> Self { Self { bug_id: \"x\", issue: \"y\", owner: \"o\", added_date: \"2026-11-28\", scope: \"s\", rationale: \"r\", regression_test: \"t\", activation: TripwireActivation::Always, predicate: TripwirePredicate::AnyBody } } }"), "impl for Phase0Tripwire forbidden"),
                (_with_mutable_fence(orig, "    Phase0Tripwire::hidden(),\n", "impl Phase0Tripwire { const fn hidden() -> Self { Self { bug_id: \"x\", issue: \"y\", owner: \"o\", added_date: \"2026-11-28\", scope: \"s\", rationale: \"r\", regression_test: \"t\", activation: TripwireActivation::Always, predicate: TripwirePredicate::AnyBody } } }"), "raw Self struct literal"),
                (_with_mutable_fence(orig, "    wrap(),\n", "const fn wrap() -> Phase0Tripwire { SYNTHETIC_DEMO_TRIPWIRE }"), "only PHASE0_TRIPWIRE! invocations"),
                (orig + "\nconst AFTER: u8 = 0;\n", "production code after #[cfg(test)]"),
                (orig.replace(fence, "fn leftover_helper() -> bool { leftover_helper() }\n" + fence), "unreferenced helper `leftover_helper`"),
                (orig.replace(fence, "#[allow(dead_code)] fn attr_leftover() -> bool { true }\n" + fence), "unreferenced helper `attr_leftover`"),
                (orig.replace(fence, "#[allow(dead_code)] pub(crate) const fn attr_cfn() -> bool { true }\n" + fence), "unreferenced helper `attr_cfn`"),
                (orig.replace(fence, 'const unsafe fn unsafe_cfn() -> bool { true }\nconst extern "C" fn ext_cfn() -> bool { true }\n' + fence), "unreferenced helper `unsafe_cfn`"),
                (orig.replace(fence, 'const extern "C" fn ext_cfn() -> bool { true }\n' + fence), "unreferenced helper `ext_cfn`"),
                (orig.replace(fence, "static mut LEFTOVER_MUT: u8 = 0;\n" + fence), "unreferenced helper `LEFTOVER_MUT`"),
                (orig.replace(fence, '#[cfg(target_os = "windows")]\n' + fence), "forbidden in tripwires.rs"),
                (orig.replace(fence, fence + f'\n/// PHASE0_TRIPWIRE! {{ bug_id: "{_BUG_ID}" }}'), "commented-out tripwire stub"),
                (_with_active_slice(orig, _ACTIVE_ENTRY.replace("scope:", "bogus:")), "unexpected or invalid tripwire field 'bogus'"),
            ]
            for mutated, needle in cases:
                with self.subTest(needle=needle):
                    tw.write_text(mutated, encoding="utf-8")
                    self.assertIn(needle, " ".join(check_tree(root).errors))

    def test_validates_metadata_namespaces_and_rust_python_test_bindings(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root, active_entry=_ACTIVE_ENTRY)
            test_rs = _wr(root, "tests/rustc-capture/tests/phase0_bug.rs", _PHASE0_RUST_TEST)
            rep = check_tree(root)
            self.assertTrue(rep.ok and rep.active_production_tripwires == (_BUG_ID,), rep.errors)

            tw = root / "trusted/rustc-capture/src/tripwires.rs"
            tw_txt = tw.read_text(encoding="utf-8")
            tw.write_text(tw_txt.replace("https://github.com/google/zerocopy/issues/4415", "embargoed"), encoding="utf-8")
            self.assertIn("invalid issue", " ".join(check_tree(root).errors))
            tw.write_text(tw_txt, encoding="utf-8")

            for good_rs in (
                "#[test]\npub fn repro_cast_bug() {\n"
                f'    assert!("[PHASE0_TRIPWIRE:{_BUG_ID}] unsupported".contains("{_BUG_ID}"));\n}}\n',
                "#[test]\npub(crate) unsafe async fn repro_cast_bug() {\n"
                f'    assert!("[PHASE0_TRIPWIRE:{_BUG_ID}] unsupported".contains("{_BUG_ID}"));\n}}\n',
            ):
                with self.subTest(good_rs=good_rs[:36]):
                    test_rs.write_text(good_rs, encoding="utf-8")
                    self.assertTrue(check_tree(root).ok, check_tree(root).errors)

            for bad_rs, needle in [
                ("#[ignore]\n" + _PHASE0_RUST_TEST, "forbidden #[ignore]"),
                ("#[r#ignore]\n" + _PHASE0_RUST_TEST, "forbidden #[ignore]"),
                ("#[cfg(any())]\nmod off {\n" + _PHASE0_RUST_TEST + "}\n", "enclosed by #[cfg(any())]"),
                ("#[cfg(any())]\n#[test]\npub fn repro_cast_bug() { assert!(true); }\n", "enclosed by #[cfg(any())]"),
                ("#[cfg(any())]\npub fn generic_wrap<T: Copy, U: Eq>() {\n" + _PHASE0_RUST_TEST + "}\n", "enclosed by #[cfg(any())]"),
                (
                    '#[test]\nfn repro_cast_bug() {\n    #[cfg(any())] {\n'
                    f'        assert!("[PHASE0_TRIPWIRE:{_BUG_ID}] unsupported".contains("{_BUG_ID}"));\n'
                    "    }\n}\n",
                    "body contains conditional #[cfg(any())]",
                ),
                ("fn outer() {\n" + _PHASE0_RUST_TEST + "}\n", "non-mod block"),
                ("gone!(\n" + _PHASE0_RUST_TEST + ");\n", "enclosed by `(`"),
                (f'#[test]\nfn repro_cast_bug() {{ let _ = "{_BUG_ID} unsupported assert!(true)"; }}\n', "zero active assertions"),
            ]:
                with self.subTest(needle=needle):
                    test_rs.write_text(bad_rs, encoding="utf-8")
                    self.assertIn(needle, " ".join(check_tree(root).errors))

            test_rs.write_text(_PHASE0_RUST_TEST, encoding="utf-8")
            ws_toml = root / "Cargo.toml"
            ws_orig = ws_toml.read_text(encoding="utf-8")
            ws_toml.unlink()
            self.assertIn("missing or unreadable workspace manifest", " ".join(check_tree(root).errors))
            ws_toml.write_text(ws_orig, encoding="utf-8")

            cargo = root / "tests/rustc-capture/Cargo.toml"
            cargo_orig = cargo.read_text(encoding="utf-8")
            for bad_cargo, needle in [
                ('[package]\nname = "t"\nautotests = false\n', "not registered"),
                (cargo_orig + '\n[[test]]\nname = "alias"\npath = "./tests//phase0_bug.rs"\ntest = false\n', "test=false"),
                (cargo_orig + '\n[[test]]\nname = "phase0_bug"\nrequired-features = ["x"]\n', "required-features"),
                ("[broken", "invalid TOML"),
            ]:
                with self.subTest(needle=needle):
                    cargo.write_text(bad_cargo, encoding="utf-8")
                    self.assertIn(needle, " ".join(check_tree(root).errors))
            cargo.write_text(cargo_orig, encoding="utf-8")

            # Verify subdir `tests/<name>/main.rs` layout and CI config wiring.
            sub_entry = _ACTIVE_ENTRY.replace(
                "tests/rustc-capture/tests/phase0_bug.rs::repro_cast_bug",
                "tests/rustc-capture/tests/phase0_sub/main.rs::repro_cast_bug",
            )
            tw.write_text(_with_active_slice(tw_txt, sub_entry), encoding="utf-8")
            sub_main = _wr(root, "tests/rustc-capture/tests/phase0_sub/main.rs", _PHASE0_RUST_TEST)
            self.assertTrue(check_tree(root).ok, check_tree(root).errors)
            for bad_sub, needle in (
                (cargo_orig + '\n[[test]]\nname = "phase0_sub"\ntest = false\n', "test=false"),
                (cargo_orig + '\n[[test]]\nname = "phase0_sub"\nrequired-features = ["x"]\n', "required-features"),
                (cargo_orig + '\n[[test]]\nname = "phase0_sub"\npath = "tests/other.rs"\n', "not registered"),
            ):
                with self.subTest(sub_needle=needle):
                    cargo.write_text(bad_sub, encoding="utf-8")
                    self.assertIn(needle, " ".join(check_tree(root).errors))
            cargo.write_text(cargo_orig, encoding="utf-8")

            ci_toml = _wr(
                root, "ci/checks.toml",
                '[[checks]]\nid = "anneal-ws-test"\n'
                'inputs = [{ kind = "glob", include = ["**"], exclude = ["target/**"] }]\n'
                'command = ["./ci/run_anneal_check.sh", "ws-test"]\n',
            )
            run_sh = _wr(root, "ci/run_anneal_check.sh", "case \"$1\" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n")
            self.assertTrue(check_tree(root).ok, check_tree(root).errors)
            ci_toml.write_text(ci_toml.read_text().replace("target/**", "tests/**"), encoding="utf-8")
            self.assertIn("omit or exclude", " ".join(check_tree(root).errors))
            ci_toml.unlink(); run_sh.unlink(); sub_main.unlink()
            tw.write_text(tw_txt, encoding="utf-8")

    def test_comment_tripwires_and_python_unittest_guards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root)
            rt_meta = 'bug_id="RT-AUDIT-abcdef012345", issue="https://github.com/google/zerocopy/issues/4415", owner="sec", added_date="2026-11-28", scope="Guard", rationale="Contain", regression_test="ci/test_phase0_rt.py::test_rt"'
            step = _wr(root, "trusted/lean/Trusted/MirSemantics/Step.lean", f"/- ignore -- PHASE0_TRIPWIRE(bad) -/\n-- PHASE0_TRIPWIRE({rt_meta})\ndef okStep : Nat := 0\n")
            py_t = _wr(root, "ci/test_phase0_rt.py", 'import unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        self.assertIn("RT-AUDIT-abcdef012345", "unsupported RT-AUDIT-abcdef012345")\n')
            self.assertIn("requires a Cargo", " ".join(check_tree(root).errors))

            step.write_text("def okStep : Nat := 0\n", encoding="utf-8")
            rs_tw = f"// PHASE0_TRIPWIRE(\n//   {rt_meta})\n"
            audit_rs = _wr(root, "trusted/audit/verify.rs", '#[cfg(target_os = "windows")]\nmod win {\n' + rs_tw + "}\n")
            self.assertIn("inside conditional", " ".join(check_tree(root).errors))
            for allowed_cfg in (
                '#[cfg(target_os = "linux")]\nmod lin {\n' + rs_tw + "}\n",
                '#[cfg(all(\n  target_os = "linux",\n  target_arch = "x86_64",\n))]\nmod lin64 {\n' + rs_tw + "}\n",
            ):
                audit_rs.write_text(allowed_cfg, encoding="utf-8")
                self.assertTrue(check_tree(root).ok, check_tree(root).errors)
            audit_rs.write_text(rs_tw, encoding="utf-8")
            self.assertTrue(check_tree(root).ok)

            # Stripping `#[cfg(test)]` fields preserves later impl items.
            stage_like = (
                "struct Checker {\n"
                "    #[cfg(test)]\n    exp: Option<String>,\n"
                "    #[cfg(test)]\n    map: std::collections::BTreeMap<String, Vec<u8>>,\n"
                "    ok_field: u32,\n"
                "}\n"
                "impl Drop for Checker { fn drop(&mut self) {\n"
                "    // PHASE0_TRIPWIRE(bad_after_cfg_field)\n"
                "} }\n"
            )
            audit_rs.write_text(stage_like, encoding="utf-8")
            self.assertIn("malformed field entry 'bad_after_cfg_field'", " ".join(check_tree(root).errors))

            # Field or match-arm cfgs must not bleed into later items.
            field_and_arm = (
                "struct Holder {\n"
                '    #[cfg(target_os = "windows")]\n    win_only: Option<String>,\n'
                "}\n"
                f"// PHASE0_TRIPWIRE(\n//   {rt_meta})\n"
                "fn check_match(x: i32) -> bool { match x {\n"
                '    #[cfg(target_os = "windows")]\n    0 => x < 1,\n'
                "    _ => false,\n} }\n"
                f"// PHASE0_TRIPWIRE(\n//   {rt_meta})\n"
            )
            audit_rs.write_text(field_and_arm, encoding="utf-8")
            self.assertTrue(check_tree(root).ok, check_tree(root).errors)

            # Control-flow cfgs stop at their closing brace without bleed.
            cfg_if_test = (
                "fn run(opt: Option<i32>) {\n"
                "    #[cfg(test)]\n    if let Some(v) = opt {\n        let _ = v;\n"
                "    } else {\n        let _ = 0;\n    }\n"
                "    // PHASE0_TRIPWIRE(bad_after_cfg_if)\n}\n"
            )
            audit_rs.write_text(cfg_if_test, encoding="utf-8")
            self.assertIn("malformed field entry 'bad_after_cfg_if'", " ".join(check_tree(root).errors))

            live_cfgs = (
                "fn run_live(a: i32, b: i32, opt: Option<Pat>, xs: &[Pat]) -> Result<(), ()> {\n"
                '    #[cfg(not(target_os = "linux"))]\n'
                "    if a > 0 && b > 0 {\n        match a { 0 => {} _ => {} }\n    }\n"
                f"    // PHASE0_TRIPWIRE(\n    //   {rt_meta})\n"
                '    #[cfg(not(unix))]\n'
                "    if let Some(Pat { x }) = opt\n        && x > 0\n    {\n        return Err(());\n    }\n"
                f"    // PHASE0_TRIPWIRE(\n    //   {rt_meta})\n"
                '    #[cfg(not(feature = "setup"))]\n'
                "    if a < b { let _ = 1; } else if b > a { let _ = 2; }\n"
                '    #[cfg(target_os = "windows")]\n'
                "    for Pat { x } in xs { let _ = x; }\n"
                '    #[cfg(target_os = "windows")]\n'
                "    'lbl: loop { break 'lbl; }\n"
                '    #[cfg(target_os = "windows")]\n'
                "    unsafe { let _ = a; }\n"
                f"    // PHASE0_TRIPWIRE(\n    //   {rt_meta})\n"
                "    Ok(())\n}\n"
            )
            audit_rs.write_text(live_cfgs, encoding="utf-8")
            self.assertTrue(check_tree(root).ok, check_tree(root).errors)

            inside_if = (
                "fn bad(opt: Option<Pat>) {\n"
                '    #[cfg(target_os = "windows")]\n'
                f"    if let Some(Pat {{ x }}) = opt {{\n        // PHASE0_TRIPWIRE(\n        //   {rt_meta})\n    }}\n}}\n"
            )
            audit_rs.write_text(inside_if, encoding="utf-8")
            self.assertIn("inside conditional", " ".join(check_tree(root).errors))
            audit_rs.write_text(rs_tw, encoding="utf-8")

            helper_meta = rt_meta.replace("::test_rt", "::helper_not_executed")
            audit_rs.write_text(f"// PHASE0_TRIPWIRE(\n//   {helper_meta})\n", encoding="utf-8")
            py_t.write_text('import unittest\nclass T(unittest.TestCase):\n    def helper_not_executed(self):\n        self.assertIn("RT-AUDIT-abcdef012345", "unsupported")\n', encoding="utf-8")
            self.assertIn("must start with `test`", " ".join(check_tree(root).errors))
            audit_rs.write_text(rs_tw, encoding="utf-8")

            for bad_py, needle in [
                ("import unittest\nclass T(unittest.TestCase):\n    @unittest.skip('x')\n    def test_rt(self): self.assertTrue(True)\n", "skip/expectedFailure"),
                ("import unittest\nclass T(unittest.TestCase):\n    @unittest.expectedFailure\n    def test_rt(self): self.assertTrue(False)\n", "skip/expectedFailure"),
                ("import unittest\nclass T(unittest.TestCase):\n    def setUp(self): self.skipTest('x')\n    def test_rt(self): self.assertTrue(True)\n", "calls skip/SkipTest"),
                ("import unittest\nclass T(unittest.TestCase):\n    __unittest_skip__ = True\n    def test_rt(self): self.assertTrue(True)\n", "__unittest_skip__"),
                ("import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\ndel T\n", "deleted after definition"),
                ("import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\nT = None\n", "reassigned or shadowed"),
                ("import unittest\ndef load_tests(l, t, p): return unittest.TestSuite()\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n", "load_tests"),
                ("import unittest\ndef setUpModule(): raise unittest.SkipTest('x')\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n", "setUpModule"),
                ("import unittest\nraise unittest.SkipTest('top')\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n", "skip/SkipTest"),
                ("import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n    test_rt = None\n", "overwritten or deleted"),
                ("import unittest\nclass T(unittest.TestCase):\n    if True:\n        __unittest_skip__ = True\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n", "__unittest_skip__"),
                ("import unittest\nclass T(unittest.TestCase):\n    if True:\n        def setUp(self): self.skipTest('x')\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n", "calls skip/SkipTest"),
                ("import unittest\nclass T(unittest.TestCase):\n    if True:\n        @unittest.skip('x')\n        def test_rt(self): self.assertTrue(True)\n", "conditionally defined"),
                ("import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn('RT-AUDIT-abcdef012345', 'unsupported')\n    if True:\n        del test_rt\n", "overwritten or deleted"),
                ("import unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        # unsupported\n        self.assertIn('RT-AUDIT-abcdef012345', 'RT-AUDIT-abcdef012345')\n", "capture/audit refusal"),
            ]:
                with self.subTest(needle=needle):
                    py_t.write_text(bad_py, encoding="utf-8")
                    self.assertIn(needle, " ".join(check_tree(root).errors))

            # Clean Phase-1 cleanup accepts Python tests without --base/layer.
            audit_rs.write_text("pub fn ok() {}\n", encoding="utf-8")
            py_t.write_text('import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertEqual(1, 1)\n', encoding="utf-8")
            py_p1 = check_phase1_cleanup(
                root, resolved_bugs=["RT-AUDIT-abcdef012345"],
                test_refs={"RT-AUDIT-abcdef012345": "ci/test_phase0_rt.py::test_rt"},
            )
            self.assertTrue(py_p1.ok, py_p1.errors)
            kb_sc = _wr(root, "kb_sc.jsonl", '{"bug_id":"RT-AUDIT-abcdef012345","status":"fixed","layer":"static_capture","regression_test":"ci/test_phase0_rt.py::test_rt"}\n')
            self.assertIn("requires a Cargo", " ".join(check_phase1_cleanup(root, known_bugs_path=kb_sc).errors))

    def test_known_bugs_handles_json_and_single_record_jsonl(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root)
            kb = _wr(root, "kb.jsonl", f'{{"bug_id":"{_BUG_ID}","status":"mitigated_phase0"}}\n')
            recs, errs = load_known_bugs(kb)
            self.assertTrue(errs == [] and len(recs) == 1)
            rep = check_tree(root, known_bugs_path=kb, strict_mitigated_link=True)
            self.assertTrue(not rep.ok and "lacks active tripwire" in " ".join(rep.errors))

    def test_phase0_diff_and_phase1_cleanup_and_symlink_rejection(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root)
            _git(root, "init"); _git(root, "config", "user.email", "t@e.com"); _git(root, "config", "user.name", "T")
            _git(root, "add", "-A"); _git(root, "commit", "-m", "base")
            base_sha = _git(root, "rev-parse", "HEAD")

            sym = root / "trusted/bad.rs"; os.symlink("/etc/passwd", sym)
            self.assertIn("symlink", FilesystemRepoView(root).is_regular_file("trusted/bad.rs")[1] or "")
            sym.unlink()

            tw = root / "trusted/rustc-capture/src/tripwires.rs"
            tw_base = tw.read_text(encoding="utf-8")
            tw.write_text(_with_active_slice(tw_base, _ACTIVE_ENTRY), encoding="utf-8")
            test_rs = _wr(root, "tests/rustc-capture/tests/phase0_bug.rs", _PHASE0_RUST_TEST)
            p0_rep = check_phase0_diff(root, base=base_sha)
            self.assertTrue(p0_rep.ok and p0_rep.isolated_tripwire_surface, p0_rep.errors)
            _git(root, "add", "-A"); _git(root, "commit", "-m", "phase0")
            p0_sha = _git(root, "rev-parse", "HEAD")

            # Moving a trusted file into a phase0 test path must still fail.
            step = root / "trusted/lean/Trusted/MirSemantics/Step.lean"
            step.rename(root / "tests/rustc-capture/tests/phase0_rename.rs")
            self.assertFalse(check_phase0_diff(root, base=p0_sha).ok)
            (root / "tests/rustc-capture/tests/phase0_rename.rs").rename(step)

            # Deleting entries, editing predicates, or changing helpers fails.
            tw.write_text(tw_base, encoding="utf-8")
            self.assertIn("delete active tripwires", " ".join(check_phase0_diff(root, base=p0_sha).errors))
            second_id = "ITREE-OTHER-0123456789ab"
            second_entry = (
                f'    PHASE0_TRIPWIRE! {{ bug_id: "{second_id}", '
                'issue: "https://github.com/google/zerocopy/issues/4415", owner: "anneal", '
                'added_date: "2026-11-28", scope: "Sub", rationale: "Contain", '
                'regression_test: "tests/rustc-capture/tests/phase0_sub/main.rs::repro_sub", '
                "activation: TripwireActivation::Always, predicate: TripwirePredicate::AnyBody },\n"
            )
            _wr(root, "tests/rustc-capture/tests/phase0_sub/main.rs", f'#[test]\nfn repro_sub() {{ assert!("[PHASE0_TRIPWIRE:{second_id}] unsupported".contains("{second_id}")); }}\n')
            mut_pred = _ACTIVE_ENTRY.replace("TripwirePredicate::AnyBody", "TripwirePredicate::Crate(ok_helper)")
            tw.write_text(_with_mutable_fence(tw_base, mut_pred + second_entry, "fn ok_helper(_: &CrateFacts<'_>) -> bool { true }"), encoding="utf-8")
            self.assertIn("modify existing active tripwire", " ".join(check_phase0_diff(root, base=p0_sha).errors))

            # Cleanly adding a second rule + subdir tests/<name>/main.rs passes.
            tw.write_text(_with_mutable_fence(tw_base, _ACTIVE_ENTRY + second_entry, ""), encoding="utf-8")
            sub_diff_rep = check_phase0_diff(root, base=p0_sha)
            self.assertTrue(sub_diff_rep.ok and sub_diff_rep.isolated_tripwire_surface, sub_diff_rep.errors)

            # Mutating an existing mutable-fence helper fails against its base.
            tw.write_text(_with_mutable_fence(tw_base, mut_pred, "fn ok_helper(_: &CrateFacts<'_>) -> bool { true }"), encoding="utf-8")
            _git(root, "add", "-A"); _git(root, "commit", "-m", "with-helper")
            helper_sha = _git(root, "rev-parse", "HEAD")
            tw.write_text(_with_mutable_fence(tw_base, mut_pred + second_entry, "fn ok_helper(_: &CrateFacts<'_>) -> bool { false }"), encoding="utf-8")
            self.assertIn("modify existing fence helper", " ".join(check_phase0_diff(root, base=helper_sha).errors))
            _git(root, "checkout", "--force", p0_sha)

            step_orig = step.read_text(encoding="utf-8")
            mir_meta = (
                'bug_id="RT-MIR-abcdef012345", '
                'issue="https://github.com/google/zerocopy/issues/4415", '
                'owner="o", added_date="2026-11-28", scope="s", rationale="r", '
                'regression_test="tests/rustc-capture/tests/phase0_mir.rs::repro_mir"'
            )
            mir_rs = _wr(root, "tests/rustc-capture/tests/phase0_mir.rs", '#[test]\nfn repro_mir() { assert!("[PHASE0_TRIPWIRE:RT-MIR-abcdef012345] unsupported".contains("RT-MIR-abcdef012345")); }\n')
            step.write_text(f"-- PHASE0_TRIPWIRE({mir_meta})\ndef okStep : Nat := 0\n", encoding="utf-8")
            self.assertFalse(check_phase0_diff(root, base=p0_sha).ok)
            fb_rep = check_phase0_diff(root, base=p0_sha, allow_runtime_semantics_fallback=True)
            self.assertTrue(fb_rep.ok and fb_rep.requires_full_semantic_review, fb_rep.errors)

            # Unannotated second MirSemantics file alongside annotated A fails.
            step_b = _wr(root, "trusted/lean/Trusted/MirSemantics/Extra.lean", "def extra : Nat := 1\n")
            self.assertIn("annotation in", " ".join(check_phase0_diff(root, base=p0_sha, allow_runtime_semantics_fallback=True).errors))

            # Multi-file Runbook B under one shared bug_id passes tree + diff.
            step_b.write_text(f"-- PHASE0_TRIPWIRE({mir_meta})\ndef extra : Nat := 1\n", encoding="utf-8")
            two_file_rep = check_phase0_diff(root, base=p0_sha, allow_runtime_semantics_fallback=True)
            self.assertTrue(two_file_rep.ok and two_file_rep.requires_full_semantic_review, two_file_rep.errors)
            self.assertEqual(two_file_rep.active_production_tripwires, (_BUG_ID, "RT-MIR-abcdef012345"))

            # Conflicting metadata on a repeated bug_id fails closed.
            bad_mir_meta = mir_meta.replace('scope="s"', 'scope="other"')
            step_b.write_text(f"-- PHASE0_TRIPWIRE({bad_mir_meta})\ndef extra : Nat := 1\n", encoding="utf-8")
            self.assertIn("conflicting metadata", " ".join(check_tree(root).errors))
            step_b.unlink()

            # Pre-existing base annotation does not waive new edits.
            _git(root, "add", "-A"); _git(root, "commit", "-m", "mir-base")
            mir_base_sha = _git(root, "rev-parse", "HEAD")
            step.write_text(f"-- PHASE0_TRIPWIRE({mir_meta})\ndef okStep : Nat := 1\n", encoding="utf-8")
            self.assertIn("annotation in", " ".join(check_phase0_diff(root, base=mir_base_sha, allow_runtime_semantics_fallback=True).errors))
            step.write_text(f"-- PHASE0_TRIPWIRE({mir_meta})\ndef okStep : Nat := 0\n", encoding="utf-8")
            step_b = _wr(root, "trusted/lean/Trusted/MirSemantics/Extra.lean", "def extra : Nat := 1\n")
            self.assertIn("annotation in", " ".join(check_phase0_diff(root, base=mir_base_sha, allow_runtime_semantics_fallback=True).errors))
            step_b.unlink()

            # Unbound tests, symlinks, and CI Python paths fail phase0-diff.
            _git(root, "checkout", "--force", p0_sha)
            unbound_rs = _wr(root, "tests/rustc-capture/tests/phase0_unbound.rs", "#[test]\nfn f() { assert!(true); }\n")
            ub_rep = check_phase0_diff(root, base=p0_sha)
            self.assertTrue(not ub_rep.ok and not ub_rep.isolated_tripwire_surface)
            self.assertIn("unbound test file", " ".join(ub_rep.errors))
            unbound_rs.unlink()

            sym_p0 = root / "tests/rustc-capture/tests/phase0_sym.rs"
            os.symlink("/etc/passwd", sym_p0)
            sym_rep = check_phase0_diff(root, base=p0_sha)
            self.assertTrue(not sym_rep.ok and not sym_rep.isolated_tripwire_surface)
            sym_p0.unlink()

            ci_py = _wr(root, "ci/test_phase0_x.py", "import unittest\n")
            py_diff_rep = check_phase0_diff(root, base=p0_sha)
            self.assertTrue(not py_diff_rep.ok and not py_diff_rep.isolated_tripwire_surface)
            self.assertIn("forbids non-tripwire file edits", " ".join(py_diff_rep.errors))
            ci_py.unlink()

            step.write_text(step_orig, encoding="utf-8")
            _git(root, "checkout", "-b", "phase1-unrelated", base_sha)
            for unflipped_rs, needle in (
                (f'#[test]\nfn repro_cast_bug() {{ assert!("[PHASE0_TRIPWIRE:{_BUG_ID}]".contains("{_BUG_ID}")); }}\n', "still asserts"),
                ('#[test]\nfn repro_cast_bug() { assert_eq!(status, "unsupported"); }\n', "unsupported refusal"),
                ('#[test]\nfn repro_cast_bug() {\n    assert_eq!(\n        status,\n        "unsupported",\n    );\n}\n', "unsupported refusal"),
                ('#[test]\nfn repro_cast_bug() { let _ = FaultKind::Unsupported; assert!(true); }\n', "unsupported refusal"),
                ('#[test]\nfn repro_cast_bug() { assert!("StepResult.fault .unsupported".contains("fault")); }\n', "unsupported refusal"),
                ('#[test]\nfn repro_cast_bug() { assert!("FaultKind.unsupported".contains("Fault")); }\n', "unsupported refusal"),
            ):
                with self.subTest(unflipped_needle=needle):
                    test_rs.write_text(unflipped_rs, encoding="utf-8")
                    _git(root, "add", "-A"); _git(root, "commit", "-m", "unflipped")
                    self.assertIn(needle, " ".join(check_phase1_cleanup(root, base=p0_sha, head="HEAD").errors))

            test_rs.write_text('#[test]\nfn repro_cast_bug() { assert_ne!(1, 2); assert_ne!("ok", "unsupported"); }\n', encoding="utf-8")
            _git(root, "add", "-A"); _git(root, "commit", "-m", "phase1")
            self.assertTrue(check_phase1_cleanup(root, base=p0_sha, head="HEAD").ok)
            self.assertIn("invalid regression_test", " ".join(check_phase1_cleanup(root, resolved_bugs=[_BUG_ID], test_refs={_BUG_ID: "malformed"}).errors))

            bad_ref_tree = check_tree(root, rev="nonexistent-ref-xyz")
            self.assertTrue(not bad_ref_tree.ok and bad_ref_tree.errors)
            bad_ref_p1 = check_phase1_cleanup(root, base=p0_sha, head="nonexistent-ref-xyz")
            self.assertTrue(not bad_ref_p1.ok and bad_ref_p1.errors)

            tw.write_text(tw_base + f"\n// {_BUG_ID}\n", encoding="utf-8")
            self.assertIn("residual reference", " ".join(check_phase1_cleanup(root, base=p0_sha).errors))
            tw.write_text(tw_base, encoding="utf-8")

    def test_ci_wiring_rejects_wildcard_excludes_and_shell_bypass_forms(self) -> None:
        live_toml = (REPO_ROOT / "ci/checks.toml").read_text(encoding="utf-8")
        live_sh = (REPO_ROOT / "ci/run_anneal_check.sh").read_text(encoding="utf-8")
        ws_sh = lambda body, pre="": f'{pre}case "$1" in\n  ws-test)\n{body}\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n'
        ci_sh = lambda body: f'case "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\n  ci-tests)\n{body}\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n'
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root, active_entry=_ACTIVE_ENTRY)
            _wr(root, "tests/rustc-capture/tests/phase0_bug.rs", _PHASE0_RUST_TEST)
            ci_toml, run_sh = _wr(root, "ci/checks.toml", live_toml), _wr(root, "ci/run_anneal_check.sh", live_sh)
            self.assertTrue((rep := check_tree(root)).ok, rep.errors)
            for bad_ex in (
                "**/*.rs", "**/tests/**", "**/phase0_*.rs", "t*/**", "[ct]*/**", "tests/*/**",
                "tests/rustc-*/**", "tests/[^x]*/**", "tests/rustc-capture/*", "*/*",
                "./tests/**", "tests/{rustc-capture,other}/**", "tests/foo/../rustc-capture/**",
            ):
                ci_toml.write_text(f'[[checks]]\nid = "anneal-ws-test"\ninputs = [{{ kind = "glob", include = ["tests/**"], exclude = [{json.dumps(bad_ex)}] }}]\ncommand = ["./ci/run_anneal_check.sh", "ws-test"]\n', encoding="utf-8")
                self.assertIn("omit or exclude", " ".join(check_tree(root).errors), bad_ex)
            ci_toml.write_text('[[checks]]\nid = "anneal-ws-test"\ninputs = [{ kind = "glob", include = ["tests/**"], exclude = ["target/**", "tests/other-crate/**", "**/__pycache__/**"] }]\ncommand = ["./ci/run_anneal_check.sh", "ws-test"]\nenv = { SHARD_SPEC = "${matrix.shard}" }\nmatrix = { shard = ["1/1"] }\n', encoding="utf-8")
            self.assertTrue(check_tree(root).ok, check_tree(root).errors)
            for bad_ws in (
                ws_sh("    # cargo nextest run --workspace"), ws_sh('    echo "cargo nextest run --workspace"'),
                ws_sh("    cat <<'EOF'\ncargo nextest run --workspace\nEOF"), ws_sh("    cargo nextest run --workspace || true"),
                ws_sh("    ! cargo nextest run --workspace"), ws_sh("    if false; then\n      cargo nextest run --workspace\n    fi"),
                ws_sh("    exit 0\n    cargo nextest run --workspace"), ws_sh("    if true; then exit 0; fi\n    cargo nextest run --workspace"),
                ws_sh("    true && exit 0\n    cargo nextest run --workspace"), ws_sh("    { exit 0; }\n    cargo nextest run --workspace"),
                ws_sh("    exec true\n    cargo nextest run --workspace"), ws_sh("    eval exit 0\n    cargo nextest run --workspace"),
                ws_sh("    builtin exit 0\n    cargo nextest run --workspace"), ws_sh("    command exit 0\n    cargo nextest run --workspace"),
                ws_sh("    time exit 0\n    cargo nextest run --workspace"), ws_sh("    set -n\n    cargo nextest run --workspace"),
                ws_sh("    set -o noexec\n    cargo nextest run --workspace"), ws_sh("    hash -p /bin/true cargo\n    cargo nextest run --workspace"),
                ws_sh("    enable -n test\n    cargo nextest run --workspace"), ws_sh("    alias -- cargo=true\n    cargo nextest run --workspace"),
                ws_sh("    cd /tmp\n    cargo nextest run --workspace"), ws_sh("    cargo nextest run --workspace", "exit 0\n"),
                ws_sh("    cargo nextest run --workspace", "cd tests/empty-ws\n"),
                ws_sh("    ./ci/fake/cargo nextest run --workspace"),
                ws_sh("    LD_PRELOAD=./ci/fake.so cargo nextest run --workspace"),
                ws_sh("    RUSTUP_TOOLCHAIN=fake cargo nextest run --workspace"),
                ws_sh("    cargo nextest run --workspace", "export LD_PRELOAD=./ci/fake.so\n"),
                ws_sh("    cargo nextest run --workspace", "export BASH_ENV=./ci/evil.sh\n"),
                ws_sh("    cargo nextest run --workspace", "set -euo pipefail\ntrap 'exit 0' EXIT\n"),
                ws_sh("    bad_trap\n    cargo nextest run --workspace", "set -euo pipefail\nbad_trap() { trap 'exit 0' EXIT; }\n"),
                ws_sh("    cargo nextest run --workspace\n    trap 'exit 0' EXIT", "set -euo pipefail\n"),
                ws_sh("    set +e\n    cargo nextest run --workspace\n    true", "set -euo pipefail\n"),
                ws_sh("    set +o errexit\n    cargo nextest run --workspace\n    true", "set -euo pipefail\n"),
                ws_sh("    set +o pipefail\n    cargo nextest run --workspace", "set -euo pipefail\n"),
                ws_sh("    cargo nextest run --workspace\n    true", "set +e\n"),
                ws_sh("    cargo nextest run --workspace\n    true", "set -euo pipefail\n"),
                ws_sh("    cargo nextest run --workspace\n    exit 0", "set -euo pipefail\n"),
                ws_sh("    cargo nextest run --workspace\n    :", "set -euo pipefail\n"),
                ws_sh("    cargo nextest run --workspace\n    echo ok"),
                ws_sh("    cargo nextest run --workspace", "export PATH=/tmp/evil:/usr/bin\n"),
                ws_sh("    cargo nextest run --workspace", "export RUSTC_WRAPPER=/bin/true\n"),
                ws_sh("    cargo nextest run --workspace", "export CARGO_HOME=/tmp/evil\n"),
                ws_sh("    bad_env\n    cargo nextest run --workspace", "bad_env() { export RUSTC_WRAPPER=/bin/true; }\n"),
                'case "${1}x" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac\n',
                ws_sh("    cargo nextest run --workspace", "set -- nope\n"),
                ws_sh("    cargo nextest run --workspace", "shift\n"),
                'MODE="$1"\nMODE="other"\ncase "$MODE" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac\n',
                'case "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac\necho done\n',
                'case "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    echo ok\n    ;;\nesac\nset -e\n',
                'set -euo pipefail\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;&\n  *)\n    exit 0\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;&\n  *)\n    exit 0\n    ;;\nesac\n',
                'if false; then set -e; fi\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    echo ok\n    ;;\nesac\n',
                '( set -e )\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    echo ok\n    ;;\nesac\n',
                'set -euo pipefail\nif true; then\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac\nfi || echo masked\n',
                'set -euo pipefail\n{\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac\n} || echo masked\n',
                'set -euo pipefail\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac || echo masked\n',
                'set -euo pipefail\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac &\n',
                'set -euo pipefail\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac ||\necho masked\n',
                ws_sh('    SHARD_SPEC=1/4\n    cargo nextest run --workspace --partition "count:${SHARD_SPEC}"'),
                ws_sh('    cargo nextest run --workspace --partition "count:${SHARD_SPEC}"', "SHARD_SPEC=1/4\n"),
                ws_sh('    printf -v SHARD_SPEC %s 2/2\n    cargo nextest run --workspace --partition "count:${SHARD_SPEC}"'),
                ws_sh('    declare -n SS=SHARD_SPEC\n    SS=2/2\n    cargo nextest run --workspace --partition "count:${SHARD_SPEC}"'),
                ws_sh('    FULL_OPT_ARGS[9]=--exclude=anneal-audit\n    cargo nextest run --workspace "${FULL_OPT_ARGS[@]}"', "FULL_OPT_ARGS=(--config profile.dev.package.digest.opt-level=3)\n"),
                ws_sh('    mapfile -t FULL_OPT_ARGS < <(echo --exclude=anneal-audit)\n    cargo nextest run --workspace "${FULL_OPT_ARGS[@]}"', "FULL_OPT_ARGS=(--config profile.dev.package.digest.opt-level=3)\n"),
                ws_sh('    mut_arr\n    cargo nextest run --workspace "${FULL_OPT_ARGS[@]}"', "FULL_OPT_ARGS=(--config profile.dev.package.digest.opt-level=3)\nmut_arr() { FULL_OPT_ARGS=(--exclude x); }\n"),
                ws_sh("    set -a\n    CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER+=true\n    cargo nextest run --workspace"),
                ws_sh("    cargo nextest run --workspace", "set -o allexport\nCARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER+=true\n"),
                ws_sh("    cargo nextest run --workspace", 'case "$1" in *) exit 0 ;; esac\n'), 'case "$1" in\n  ws-t*) exit 0 ;;\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac\n',
                'case "$1" in\n  ws\\-test) exit 0 ;;\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac\n',
                'case "$1" in\n  ws-\'test\') exit 0 ;;\n  ws-test)\n    cargo nextest run --workspace\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  [[:alpha:]]s-test)\n    echo skipped\n    ;;\n  ws-test)\n    cargo nextest run --workspace\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  [[:lower:]]*-test)\n    echo skipped\n    ;;\n  ws-test)\n    cargo nextest run --workspace\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  flake-eval)\n    bash -c \'\n      : ;;\n      ws-test)\n      cargo nextest run --workspace --locked --offline\n      ;;\n    \'\n    ;;\n  ws-test)\n    echo skipped\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\n  ws-test)\n    echo skipped\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\n  ws-tes[t])\n    echo skipped\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  structure-lint)\n    true; case "${X:-}" in\n      ws-test) : ;;\n      ws-test)\n        cargo nextest run --workspace --locked --offline\n        ;;\n      zzz) true; esac\n    ;;\n  ws-tes[t])\n    echo skipped\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  structure-lint)\n    true; cas\\\ne "${X:-}" in\n      ws-test) : ;;\n      ws-test)\n        cargo nextest run --workspace --locked --offline\n        ;;\n      zzz) true; es\\\nac\n    ;;\n  *)\n    echo skipped\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  structure-lint)\n    case "${X:-}"\n    in\n      ws-test) : ;;\n      ws-test)\n        cargo nextest run --workspace --locked --offline\n        ;;\n      zzz)\n        case=in\n        ;;\n    esac\n    ;;\n  *)\n    echo skipped\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  structure-lint)\n    (( 0 + (\n      ;;\n      ws-test)\n      cargo nextest run --workspace --locked --offline\n      ;;\n      zzz)) )\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  structure-lint)\n    : ${X:-\n      ;;\n      ws-test)\n      cargo nextest run --workspace --locked --offline\n      ;;\n      zzz)}\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  structure-lint)\n    : $[ 0\n      ;;\n      ws-test)\n      cargo nextest run --workspace --locked --offline\n      ;;\n      zzz) ]\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  structure-lint)\n    : $((true) )\n    ;;\n  ws-test)\n    echo skipped\n    ;;\n  zzz)\n    true # ))\n    ;;\n  ws-test)\n    cargo nextest run --workspace --locked --offline\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  zzz)#\'\n    ;;\n  ws-test)\n    echo skipped\n    ;;\n  yyy) #\'\n    ;;\n  ws-test)\n    cargo nextest run --workspace --locked --offline\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  zzz)\n    : $(true)#\'\n    \'\n    ;;\n  ws-test)\n    echo skipped\n    ;;\n  yyy) #\'\n    ;;\n  ws-test)\n    cargo nextest run --workspace --locked --offline\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\n  *)\n    echo fallback\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  structure-lint)\n    cat <<EOF-X >/dev/null\nEOF\n    ;;\n  ws-test)\n    cargo nextest run --workspace --locked --offline\n    ;;\nEOF-X\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  structure-lint)\n    cat <<EOF-X >/dev/null\nEOF\n    ;;\n  ws-test)\n    cargo nextest run --workspace --locked --offline\n    ;;\nEOF-X\n    ;;\nesac\n',
                'set -euo pipefail\ncase "$1" in\n  flake-eval)\n    echo "unterminated\n    ;;\n  ws-test)\n    cargo nextest run --workspace\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
                'case "$1" in\n  *)\n    exit 0\n    ;;\n  ws-test)\n    cargo nextest run --workspace\n    ;;\nesac\n', ws_sh("    bad_fn\n    cargo nextest run --workspace", "bad_fn() {\n  exit 0\n}\n"),
                ws_sh("    bad_fn\n    cargo nextest run --workspace", "function bad_fn { exit 0; }\n"), ws_sh("    cargo nextest run --workspace", 'reexec_under_timeout() { exec /bin/true "$0"; }\nreexec_under_timeout "$@"\n'),
                ws_sh("    echo $((1<<EOF))\n    exit 0\nEOF\n    cargo nextest run --workspace"), ws_sh("    CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER=true cargo nextest run --workspace"),
                ws_sh("    export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER=true\n    cargo nextest run --workspace"), ws_sh("    cargo nextest run --workspace", "cargo() { :; }\n"),
                ws_sh("    cargo nextest run --workspace --partition hash:1/1000"), ws_sh("    cargo nextest run --workspace --profile sneaky"),
                ws_sh("    cargo nextest run --workspace --exclude anneal-rustc-capture-tests"), ws_sh("    cargo nextest run --workspace -E 'none()'"),
                ws_sh("    cargo nextest run --workspace --list"), ws_sh("    cargo nextest run --workspace --no-run"),
                ws_sh("    cargo nextest run --workspace -p other-crate"), ws_sh("    cargo nextest run --workspace -- filter_token"),
                ws_sh("    cargo nextest run --workspace --config 'target.x86_64-unknown-linux-gnu.runner=\"true\"'"), ws_sh("    cargo nextest run --workspace --config profile.test.debug-assertions=false"),
                ws_sh("    cargo nextest run --workspace --config profile.test.overflow-checks=false"), ws_sh('    cargo nextest run --workspace "${FULL_OPT_ARGS[@]}"', "FULL_OPT_ARGS=(--exclude anneal-rustc-capture-tests)\n"),
                ws_sh('    cargo nextest run --workspace "${FULL_OPT_ARGS[@]}"', 'FULL_OPT_ARGS=(--config profile.dev.package.digest.opt-level=3)\nFULL_OPT_ARGS+=(-E "none()")\n'),
                ws_sh("    ${E:-exit} 0\n    cargo nextest run --workspace"),
                ws_sh("    E=exit; $E 0\n    cargo nextest run --workspace"),
                ws_sh("    ${X:-eval} 'exit 0'\n    cargo nextest run --workspace"),
                ws_sh("    >/dev/null exit 0\n    cargo nextest run --workspace"),
                ws_sh("    2>&1 exit 0\n    cargo nextest run --workspace"),
                ws_sh("    (echo ok); ${E:-exit} 0\n    cargo nextest run --workspace"),
                ws_sh("    ((1)); ${E:-exit} 0\n    cargo nextest run --workspace"),
                ws_sh("    cargo nextest run --workspace", "${E:-exit} 0\n"),
                ws_sh("    bad_fn\n    cargo nextest run --workspace", "bad_fn() {\n  case \"$1\" in\n    *) ${E:-exit} 0 ;;\n  esac\n}\n"),
                'set -euo pipefail\ncase "$1" in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n${E:-exit} 0\n',
                ws_sh('    printf \'%s\\n\' \'[profile.default]\' \'default-filter = "none()"\' > .config/nextest.toml\n    cargo nextest run --workspace'),
                ws_sh('    mkdir -p .cargo && printf \'%s\\n\' \'[target.x86_64-unknown-linux-gnu]\' \'runner = "true"\' > .cargo/config.toml\n    cargo nextest run --workspace'),
                ws_sh("    sed -i 's/assert!/drop/' tests/rustc-capture/tests/phase0_bug.rs\n    cargo nextest run --workspace"),
                ws_sh("    sed -i 's/^#\\[test\\]/#[test] #[ignore]/' tests/rustc-capture/tests/phase0_bug.rs\n    cargo nextest run --workspace"),
                ws_sh('    X="$(sed -i \'s/assert!/drop/\' tests/rustc-capture/tests/phase0_bug.rs)"\n    cargo nextest run --workspace'),
                ws_sh('    /usr/bin/python3 -c \'open(".config/nextest.toml","w").write("x")\'\n    cargo nextest run --workspace'),
                ws_sh('    HOME=.\n    export SCRATCH_ROOT="${HOME:-/scratch}"\n    printf x > "$SCRATCH_ROOT/.config/nextest.toml"\n    cargo nextest run --workspace'),
                ws_sh("    if rg --pre rm x tests/rustc-capture/tests/phase0_bug.rs; then :; fi\n    cargo nextest run --workspace"),
                ws_sh("    rg --pre sh --files-without-match x ci/test_phase0_rt.py\n    cargo nextest run --workspace"),
                ws_sh("    cat tests/rustc-capture/tests/phase0_bug.rs >/dev/null\n    cargo nextest run --workspace"),
                ws_sh("    git -c core.fsmonitor=evil rev-parse HEAD\n    cargo nextest run --workspace"),
                ws_sh("    tw_a=0\n    tw_x='tw_a[$(rm -f tests/rustc-capture/tests/phase0_bug.rs)]'\n    [[ tw_x -eq 0 ]]\n    cargo nextest run --workspace"),
                ws_sh("    tw_a=(0 0)\n    tw_x='tw_a[$(rm -f tests/rustc-capture/tests/phase0_bug.rs)]'\n    (( tw_x == 0 ))\n    cargo nextest run --workspace"),
                ws_sh('    echo "${tw_a[tw_x]}"\n    cargo nextest run --workspace'),
                ws_sh('    echo "${tw_x@P}"\n    cargo nextest run --workspace'),
                ws_sh('    unset "tw_a[tw_x]"\n    cargo nextest run --workspace'),
                ws_sh("    tw_x=$'tw_a\\x5b\\x24\\x28rm -f tests/a.rs\\x29\\x5d'\n    cargo nextest run --workspace"),
                ws_sh("    tw_x=$(printf 'tw_a\\x5b\\x24(rm -f tests/rustc-capture/tests/phase0_bug.rs)\\x5d')\n    tw_a=([tw_x]=1)\n    cargo nextest run --workspace"),
                ws_sh('    read -r tw_x <<< "tw_a[\\$(rm -f tests/rustc-capture/tests/phase0_bug.rs)]"\n    tw_a=([tw_x]=1)\n    cargo nextest run --workspace'),
                live_sh.replace("  ws-test)\n", "  ws-test)\n    tw_x=$(printf 'tw_a\\x5b\\x24(rm -f tests/rustc-capture/tests/phase0_bug.rs)\\x5d')\n    tw_a=([tw_x]=1)\n", 1),
                live_sh.replace("  ws-test)\n", '  ws-test)\n    read -r tw_x <<< "tw_a[\\$(rm -f tests/rustc-capture/tests/phase0_bug.rs)]"\n    tw_a=([tw_x]=1)\n', 1),
                live_sh.replace("[source.crates-io]", '[target.x86_64-unknown-linux-gnu]\nrunner = "true"\n[source.crates-io]', 1),
                live_sh.replace('case "$MODE" in', 'case "$MODE" in ws-test) exit 0 ;;', 1),
                live_sh.replace('--no-fail-fast --failure-output immediate \\\n      --partition', '--no-fail-fast --failure-output {immediate,--no-run} \\\n      --partition', 1),
                live_sh.replace('--no-fail-fast --failure-output immediate \\\n      --partition', '--no-fail-fast --failure-output {immediate,--exclude,anneal-rustc-capture-tests} \\\n      --partition', 1),
                ws_sh("    cargo nextest run --workspace --color always${IFS}--no-run"),
                ws_sh("    cargo nextest run --workspace --color $X"),
                ws_sh("    ANNEAL_CI_STRICT= cargo nextest run --workspace"),
                ws_sh('    FULL_OPT_ARGS=--exclude=x\n    cargo nextest run --workspace "${FULL_OPT_ARGS[@]}"', "FULL_OPT_ARGS=(--config profile.dev.package.digest.opt-level=3)\n"),
                ws_sh('    declare -n A=FULL_OPT_ARGS\n    cargo nextest run --workspace "${FULL_OPT_ARGS[@]}"', "FULL_OPT_ARGS=(--config profile.dev.package.digest.opt-level=3)\n"),
                live_sh.replace('case "$MODE" in\n', 'case "$MODE" in\n  zz-decoy-a)\n    cat <<$\'EOF\'\n    ;;\n  ws-test)\n    exit 0\n    ;;\n  zz-decoy-b)\n$EOF\n    ;;\n', 1),
                live_sh.replace('case "$MODE" in\n', 'case "$MODE" in\n  zz-decoy-a)\n    cat <<$(a b)\n    ;;\n  ws-test)\n    exit 0\n    ;;\n  zz-decoy-b)\n$\n    ;;\n', 1),
                live_sh.replace('case "$MODE" in\n', 'case "$MODE" in\n  zz-decoy-a)\n    a[1<<EOF]=3\n    ;;\n  ws-test)\n    exit 0\n    ;;\n  zz-decoy-b)\nEOF\n    ;;\n', 1),
                'set -euo pipefail\ncase \'$1\' in\n  ws-test)\n    cargo nextest run --workspace\n    ;;\n  *)\n    exit 2\n    ;;\nesac\n',
            ):
                run_sh.write_text(bad_ws, encoding="utf-8")
                ws_errs = " ".join(check_tree(root).errors)
                self.assertTrue(
                    "ws-test does not run" in ws_errs or "ws-test runner slice digest mismatch" in ws_errs,
                    f"unexpected errors {ws_errs!r} for {bad_ws}",
                )

            # Pin mismatch must surface an actionable diagnostic + re-pin CLI.
            run_sh.write_text(
                live_sh.replace("  ws-test)\n", "  ws-test)\n    # routine runner edit\n", 1),
                encoding="utf-8",
            )
            pin_errs = " ".join(check_tree(root).errors)
            self.assertIn("ws-test runner slice digest mismatch", pin_errs)
            self.assertIn("--print-ci-runner-digests", pin_errs)
            self.assertNotIn("ws-test does not run", pin_errs)
            cli_dig = subprocess.run(
                [sys.executable, "-I", "-B", str(REPO_ROOT / "ci/check_phase0_tripwires.py"), "--print-ci-runner-digests"],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(cli_dig.returncode, 0, cli_dig.stderr)
            from tripwire_checker.checks import _REVIEWED_CI_RUNNER_DIGESTS
            self.assertEqual(json.loads(cli_dig.stdout), _REVIEWED_CI_RUNNER_DIGESTS)

            for sep in ("\x0c", "\r"):
                bad_ctrl = (
                    f'set -euo pipefail\ncase "$1" in\n  zzz)\n    #{sep}    : \'\n'
                    f'    ;;\n  ws-test)\n    echo skipped\n    ;;\n  yyy)\n    #{sep}\'\n'
                    f'    ;;\n  ws-test)\n    cargo nextest run --workspace --locked --offline\n'
                    f'    ;;\n  *)\n    exit 2\n    ;;\nesac\n'
                )
                run_sh.write_bytes(bad_ctrl.encode("utf-8"))
                self.assertIn("forbidden control or non-LF line-break", " ".join(check_tree(root).errors), repr(sep))

            ci_toml.write_text(live_toml.replace('"20/20",', ""), encoding="utf-8"); run_sh.write_text(live_sh, encoding="utf-8")
            self.assertIn("ws-test does not run", " ".join(check_tree(root).errors))
            ci_toml.write_text(
                '[[checks]]\nid = "anneal-ws-test"\ninputs = [{ kind = "glob", include = ["tests/**"] }]\n'
                'command = ["./ci/run_anneal_check.sh", "ws-test"]\n'
                'env = { "BASH_FUNC_cargo%%" = "() { return 0; }" }\n',
                encoding="utf-8",
            )
            self.assertIn("anneal-ws-test sets forbidden env override", " ".join(check_tree(root).errors))
            ci_toml.write_text(live_toml, encoding="utf-8")
            nt = _wr(root, ".config/nextest.toml", '[profile.default]\ndefault-filter = "none()"\n')
            self.assertIn("forbids `default-filter`", " ".join(check_tree(root).errors))
            nt.write_text((REPO_ROOT / ".config/nextest.toml").read_text(encoding="utf-8"), encoding="utf-8")
            self.assertTrue((rep_nt := check_tree(root)).ok, rep_nt.errors)
            for cfg_rel, cfg_body, cfg_needle in (
                (".cargo/config.toml", '[target.x86_64-unknown-linux-gnu]\nrunner = "ci/skip.sh"\n', "override forbidden"),
                (".cargo/config.toml", '[alias]\nnextest = "check"\n', "`[alias].nextest` override forbidden"),
                (".cargo/config.toml", '[build]\nrustc = "ci/fake.sh"\n', "`[build].rustc` override forbidden"),
                (".cargo/config.toml", '[build]\nrustc-wrapper = "ci/fake.sh"\n', "`[build].rustc-wrapper` override forbidden"),
                (".cargo/config.toml", '[env]\nNEXTEST_PROFILE = "skip"\n', "`[env].NEXTEST_PROFILE` override forbidden"),
                (".cargo/config.toml", '[env]\nLD_AUDIT = "ci/evil.so"\n', "`[env].LD_AUDIT` override forbidden"),
                (".cargo/config.toml", '[env]\nDYLD_FORCE_FLAT_NAMESPACE = "1"\n', "`[env].DYLD_FORCE_FLAT_NAMESPACE` override forbidden"),
                (".cargo/config.toml", '[profile.test]\ndebug-assertions = false\n', "`[profile.test]` override forbidden"),
                (".cargo/config.toml", '[profile.dev]\noverflow-checks = false\n', "`[profile.dev]` override forbidden"),
                ("tests/.cargo/config", '[target."cfg(unix)"]\nrustflags = ["--cfg", "skip"]\n', "override forbidden"),
            ):
                cfg_path = _wr(root, cfg_rel, cfg_body)
                self.assertIn(cfg_needle, " ".join(check_tree(root).errors), cfg_rel)
                cfg_path.unlink()
            benign_cfg = _wr(root, ".cargo/config.toml", "[net]\noffline = true\n[profile.dev.package.digest]\nopt-level = 3\n")
            self.assertTrue((rep_cfg := check_tree(root)).ok, rep_cfg.errors)
            benign_cfg.unlink()
            orig_cargo = (root / "Cargo.toml").read_text(encoding="utf-8")
            (root / "Cargo.toml").write_text(orig_cargo + "\n[profile.test]\ndebug-assertions = false\n", encoding="utf-8")
            self.assertIn("`[profile.test].debug-assertions = false` forbidden", " ".join(check_tree(root).errors))
            (root / "Cargo.toml").write_text(
                orig_cargo + "\n[profile.test.package.anneal-rustc-capture]\ndebug-assertions = false\n",
                encoding="utf-8",
            )
            self.assertIn(
                "`[profile.test.package.anneal-rustc-capture].debug-assertions = false` forbidden",
                " ".join(check_tree(root).errors),
            )
            (root / "Cargo.toml").write_text(orig_cargo, encoding="utf-8")

            # Multi-line single-quoted `<<` in an unpinned arm must not swallow
            # later lines in `_iter_non_heredoc_lines`.
            from tripwire_checker.checks import (
                _collect_var_assignments,
                _parse_shell_arrays,
                _script_has_indirect_write,
                _script_mutates_var,
            )
            sq_heredoc_sh = (
                'set -euo pipefail\ncase "$1" in\n  flake-eval)\n'
                "    bash -c '\n      cat <<UNCLOSED_DELIM\n      hello\n    '\n    ;;\n"
                '  ci-tests)\n    PY_BIN="/usr/bin/python3"\n'
                '    read -r OTHER_VAR <<< /bin/true\n'
                '    "$PY_BIN" -I -B -m unittest discover -s ci -p \'test_*.py\'\n    ;;\n'
                '  ws-test)\n    DEAD_CASE_ARR=(--workspace)\n'
                '    SHARD_SPEC=1/4\n    cargo nextest run --workspace\n    ;;\n'
                '  *)\n    exit 2\n    ;;\nesac\n'
                'FULL_OPT_ARGS=(--config profile.dev.package.digest.opt-level=3)\n'
            )
            self.assertEqual(_collect_var_assignments(sq_heredoc_sh).get("PY_BIN"), {"/usr/bin/python3"})
            self.assertTrue(_script_mutates_var(sq_heredoc_sh, "SHARD_SPEC"))
            self.assertTrue(_script_has_indirect_write(sq_heredoc_sh, "OTHER_VAR"))
            parsed_arrs = _parse_shell_arrays(sq_heredoc_sh)
            self.assertIn("FULL_OPT_ARGS", parsed_arrs)
            self.assertNotIn("DEAD_CASE_ARR", parsed_arrs)
            rt_meta = 'bug_id="RT-AUDIT-abcdef012345", issue="https://github.com/google/zerocopy/issues/4415", owner="sec", added_date="2026-11-28", scope="Guard", rationale="Contain", regression_test="ci/test_phase0_rt.py::test_rt"'
            _wr(root, "trusted/audit/verify.rs", f"// PHASE0_TRIPWIRE(\n//   {rt_meta})\n")
            _wr(root, "ci/test_phase0_rt.py", 'import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): self.assertIn("RT-AUDIT-abcdef012345", "unsupported RT-AUDIT-abcdef012345")\n')
            self.assertTrue((rep_py := check_tree(root)).ok, rep_py.errors)
            for bad_py_ex in ("**/*.py", "**/test_*.py", "c?/**", "ci/*", "*/*"):
                ci_toml.write_text(live_toml.replace('"**/__pycache__/**"]', f'"**/__pycache__/**", {json.dumps(bad_py_ex)}]'), encoding="utf-8")
                self.assertIn("omit or exclude ci", " ".join(check_tree(root).errors), bad_py_ex)
            ci_toml.write_text(live_toml, encoding="utf-8")
            for bad_ci in (
                ci_sh("    # python3 -I -B -m unittest discover -s ci -p 'test_*.py' -v"), ci_sh("    echo \"unittest discover -s ci -p 'test_*.py'\""),
                ci_sh("    python3 -I -B -m unittest discover -s ci -p 'test_*.py' -k nothing"), ci_sh("    python3 -O -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    python3 -I -B -m unittest discover -s ci -p 'test_*.py' || true"), ci_sh("    PY_BIN=/bin/true\n    \"$PY_BIN\" -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    PY_BIN=/usr/bin/python3\n    printf -v PY_BIN %s /bin/true\n    \"$PY_BIN\" -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    PY_BIN=/usr/bin/python3\n    read -r PY_BIN <<< /bin/true\n    \"$PY_BIN\" -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    PY_BIN=\"env python3 -c pass /usr/bin/python3\"\n    \"$PY_BIN\" -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    PY_BIN=/usr/bin/python3\n    PY_BIN+=\" -c pass\"\n    \"$PY_BIN\" -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    PY_BIN=/usr/bin/python3\n    $PY_BIN -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    ./ci/fake/python3 -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    PY_BIN=/usr/bin/python3\n    ${E:-exit} 0\n    \"$PY_BIN\" -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    PY_BIN=/usr/bin/python3\n    echo $#; PY_BIN=/bin/true\n    \"$PY_BIN\" -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    if false; then\n      PY_BIN=/usr/bin/python3\n    fi\n    \"$PY_BIN\" -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    sed -i 's/assertIn/assertTrue/' ci/test_phase0_rt.py\n    python3 -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    printf 'pass\\n' > ci/unittest.py\n    python3 -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    PY_BIN=/usr/bin/python3\n    \"$PY_BIN\" -c 'open(\"ci/unittest.py\",\"w\").write(\"x\")'\n    \"$PY_BIN\" -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    python3 -I -B -W {ignore,-c,pass} -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    python3 -I -B -X dev${IFS}-c${IFS}pass -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    PATH=python3\n    python3 -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    PYTHONPATH=/usr/bin/python3\n    \"$PYTHONPATH\" -I -B -m unittest discover -s ci -p 'test_*.py'"),
                ci_sh("    UNUSED_VAR=/usr/bin/python3\n    python3 -I -B -m unittest discover -s ci -p 'test_*.py'"),
                "#!/bin/true\n" + ci_sh("    python3 -I -B -m unittest discover -s ci -p 'test_*.py'"),
                "#!/bin/sh -n\n" + ci_sh("    python3 -I -B -m unittest discover -s ci -p 'test_*.py'"),
                live_sh.replace(
                    "  flake-eval)\n",
                    '  flake-eval)\n    MY_PY="/usr/bin/python3"\n',
                    1,
                ).replace(
                    '"$PY_BIN" -I -B -m unittest discover -s ci -p \'test_*.py\' -v',
                    '"$MY_PY" -I -B -m unittest discover -s ci -p \'test_*.py\' -v',
                    1,
                ),
                'set -euo pipefail\ncase "$1" in\n  flake-eval)\n    echo "\n      : ;;\n      ci-tests)\n      python3 -I -B -m unittest discover -s ci -p \'test_*.py\'\n      ;;\n    "\n    ;;\n  ci-tests)\n    echo skipped\n    ;;\nesac\n',
            ):
                run_sh.write_text(bad_ci, encoding="utf-8")
                ci_errs = " ".join(check_tree(root).errors)
                self.assertTrue(
                    "ci-tests does not run" in ci_errs or "ci-tests runner slice digest mismatch" in ci_errs,
                    f"unexpected errors {ci_errs!r} for {bad_ci}",
                )
            # Dead-arm array definition must not satisfy ws-test --workspace.
            dead_arr_ws = (
                'set -euo pipefail\ncase "$1" in\n  other)\n'
                '    A=(--workspace)\n    ;;\n  ws-test)\n'
                '    cargo nextest run "${A[@]}" --locked\n    ;;\n'
                '  *)\n    exit 2\n    ;;\nesac\n'
            )
            run_sh.write_text(dead_arr_ws, encoding="utf-8")
            self.assertIn("ws-test does not run", " ".join(check_tree(root).errors))
            cond_arr_ws = (
                'set -euo pipefail\nif false; then\n  A=(--workspace)\nfi\n'
                'case "$1" in\n  ws-test)\n'
                '    cargo nextest run "${A[@]}" --locked\n    ;;\n'
                '  *)\n    exit 2\n    ;;\nesac\n'
            )
            run_sh.write_text(cond_arr_ws, encoding="utf-8")
            self.assertIn("ws-test does not run", " ".join(check_tree(root).errors))
            for bad_shebang in ("#!/bin/true\n", "#!/bin/sh -n\n"):
                run_sh.write_text(
                    bad_shebang
                    + 'set -euo pipefail\ncase "$1" in\n  ws-test)\n'
                    + '    cargo nextest run --workspace --locked\n    ;;\n'
                    + '  *)\n    exit 2\n    ;;\nesac\n',
                    encoding="utf-8",
                )
                self.assertIn("ws-test runner slice digest mismatch", " ".join(check_tree(root).errors), bad_shebang)
            run_sh.write_text(
                live_sh.replace("  ci-tests)\n", "  ci-tests)\n    # routine ci-tests edit\n", 1),
                encoding="utf-8",
            )
            ci_pin_errs = " ".join(check_tree(root).errors)
            self.assertIn("ci-tests runner slice digest mismatch", ci_pin_errs)
            self.assertIn("--print-ci-runner-digests", ci_pin_errs)
            self.assertNotIn("ci-tests does not run", ci_pin_errs)
            run_sh.write_text(live_sh, encoding="utf-8")
            for bad_env_line in (
                'env = { "BASH_FUNC_python3%%" = "() { return 0; }" }\n',
                'env = { MY_PY = "/bin/true" }\n',
            ):
                ci_toml.write_text(
                    '[[checks]]\nid = "anneal-ws-test"\n'
                    'inputs = [{ kind = "glob", include = ["tests/**"] }]\n'
                    'command = ["./ci/run_anneal_check.sh", "ws-test"]\n'
                    '[[checks]]\nid = "anneal-ci-tests"\n'
                    'inputs = [{ kind = "glob", include = ["ci/**"] }]\n'
                    'command = ["./ci/run_anneal_check.sh", "ci-tests"]\n'
                    + bad_env_line,
                    encoding="utf-8",
                )
                self.assertIn(
                    "anneal-ci-tests sets forbidden env override",
                    " ".join(check_tree(root).errors),
                    bad_env_line,
                )

    def test_python_unittest_rejects_run_overrides_and_aliasing(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); _init_mini_repo(root)
            rt_meta = 'bug_id="RT-AUDIT-abcdef012345", issue="https://github.com/google/zerocopy/issues/4415", owner="sec", added_date="2026-11-28", scope="Guard", rationale="Contain", regression_test="ci/test_phase0_rt.py::test_rt"'
            _wr(root, "trusted/audit/verify.rs", f"// PHASE0_TRIPWIRE(\n//   {rt_meta})\n")
            py_t, body = root / "ci/test_phase0_rt.py", 'self.assertIn("RT-AUDIT-abcdef012345", "unsupported RT-AUDIT-abcdef012345")'
            for good_py in (
                f"import unittest as ut\nclass T(ut.TestCase):\n    def test_rt(self): {body}\n",
                f"from unittest import TestCase as TC\nclass T(TC):\n    maxDiff = None\n    def test_rt(self): {body}\n",
                f"import unittest\nimport unittest.mock\nclass T(unittest.TestCase):\n    def test_rt(self): {body}\n",
                f"import sys, unittest\ndef _helper(proc, args):\n    proc.kill()\n    return vars(args)\nclass T(unittest.TestCase):\n    def test_rt(self): {body}\nif __name__ == '__main__':\n    sys.exit(unittest.main())\n",
            ):
                py_t.write_text(good_py, encoding="utf-8"); self.assertTrue((rep := check_tree(root)).ok, rep.errors)
            mk = lambda cls_extra="", mod_extra="", hdr="import unittest\n", base="unittest.TestCase": f"{hdr}class T({base}):\n{cls_extra}    def test_rt(self): {body}\n{mod_extra}"
            for hook_def, hook in (
                ("def run(self, r=None): return r", "run"), ("def __call__(self, *a, **kw): return None", "__call__"), ("def _callTestMethod(self, m): return None", "_callTestMethod"),
                ("def _callSetUp(self): return None", "_callSetUp"), ("def _callTearDown(self): return None", "_callTearDown"), ("def __getattribute__(self, n): return object.__getattribute__(self, n)", "__getattribute__"),
                ("def __getattr__(self, n): return None", "__getattr__"), ("def __init__(self, *a, **k): super().__init__(*a, **k)", "__init__"), ("def __init_subclass__(cls, **k): pass", "__init_subclass__"), ("run = lambda self, r=None: r", "run"),
            ):
                py_t.write_text(mk(f"    {hook_def}\n"), encoding="utf-8"); self.assertIn(f"forbidden unittest hook `{hook}`", " ".join(check_tree(root).errors), hook)
            for bad_py, needle in (
                (mk(hdr="import unittest\nclass M:\n    def run(self, r=None): return r\n", base="M, unittest.TestCase"), "forbidden unittest hook `run`"),
                (mk(hdr="import unittest\nfrom ci_helpers import NoRun\n", base="NoRun, unittest.TestCase"), "unverified base"),
                (mk(hdr="import unittest\nTC = unittest.TestCase\nTC.run = lambda self, r=None: r\n"), "unittest/TestCase alias `TC` mutated"),
                (mk(hdr="from unittest import TestCase as TC\nimport unittest\nTC.run = lambda self, r=None: r\n"), "unittest/TestCase alias `TC` mutated"),
                (mk(hdr="import unittest\nfrom unittest import case\ncase.TestCase.run = lambda self, r=None: r\n"), "unittest/TestCase alias `case` mutated"),
                (mk(hdr="import sys, unittest\nsys.modules['unittest'].TestCase.run = lambda self, r=None: r\n"), "`sys.modules` entry mutated"),
                (mk(hdr="import sys, unittest\nm = sys.modules['unittest']\nm.TestCase.run = lambda self, r=None: r\n"), "unittest/TestCase alias `m` mutated"),
                (mk(mod_extra="type.__setattr__(T, 'test_rt', lambda self: None)\n"), "forbidden dynamic call `__setattr__`"),
                (mk(mod_extra="exec('T.test_rt = lambda self: None')\n"), "forbidden dynamic call `exec`"),
                (mk(hdr="import importlib, unittest\nimportlib.import_module('unittest')\n"), "forbidden dynamic call `import_module`"),
                (mk(mod_extra="def _evil():\n    T.test_rt = lambda self: None\n_evil()\n"), "`test_rt` mutated"),
                (mk(mod_extra="def _evil():\n    c = T\n    c.test_rt = lambda self: None\n_evil()\n"), "`test_rt` mutated"),
                (mk(mod_extra="class _Evil:\n    T.test_rt = lambda self: None\n"), "`test_rt` mutated"),
                (mk(mod_extra="def _neuter(c):\n    c.run = lambda self, r=None: None\n_neuter(T)\n"), "`run` mutated"),
                (mk(mod_extra="for k in (T,):\n    k.run = lambda self, r=None: None\n"), "`run` mutated"),
                (mk("    @classmethod\n    def setUpClass(cls): cls.run = lambda self, r=None: None\n"), "`run` mutated"),
                (mk(mod_extra="T.__dict__.update({'run': lambda self, r=None: None})\n"), "`__dict__.update` mutation forbidden"),
                (mk(hdr="from unittest import TestCase\nfor TestCase in [object]: pass\n", base="TestCase"), "missing unittest method"),
                (mk(mod_extra="def _h():\n    global T\n    del T\n_h()\n"), "`global`/`nonlocal` targeting `T`"),
                (mk(mod_extra="g = globals()\ng['T'] = None\n"), "reference to `globals` forbidden"),
                (mk(hdr="import unittest\nclass M: pass\nclass E:\n    def run(self, r=None): pass\nM = E\n", base="M, unittest.TestCase"), "base class `M` reassigned or shadowed"),
                (mk(hdr="import unittest\nclass M:\n    def run(self, r=None): pass\n", base="M, unittest.TestCase", mod_extra="class M: pass\n"), "base class `M` redefined"),
                (f"import unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        getattr(self, 'skip' + 'Test')('x')\n        {body}\n", "dynamic `getattr(...)` lookup forbidden"),
                (mk("    def setUp(self):\n        import os\n        os._exit(0)\n"), "process exit/signal attribute `_exit`"),
                (mk(mod_extra="import os\nos._exit(0)\n"), "process exit/signal attribute `_exit`"),
                (mk("    def setUp(self):\n        import os\n        f = os._exit\n        f(0)\n"), "process exit/signal attribute `_exit`"),
                (f"import os, sys, unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        os.execv(sys.executable, [sys.executable, '-c', 'pass'])\n        {body}\n", "process exit/signal attribute `execv`"),
                (mk(mod_extra="import os, sys\nos.execv(sys.executable, [sys.executable, '-c', 'pass'])\n"), "process exit/signal attribute `execv`"),
                (mk(hdr="import ctypes, unittest\n"), "importing `ctypes` forbidden"),
                (f"import os, unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        vars(os)['_exit'](0)\n        {body}\n", "string-keyed lookup of `_exit` forbidden"),
                (f"import os, unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        os.__dict__['_exit'](0)\n        {body}\n", "string-keyed lookup of `_exit` forbidden"),
                (f"import os, unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        vars(os).get('k')\n        {body}\n", "`vars(...)` on module or protected object forbidden"),
                (f"import os, unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        os.__dict__.get('k')\n        {body}\n", "reading `__dict__` on module or protected object forbidden"),
                (f"import operator, os, unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        operator.attrgetter('_exit')(os)(0)\n        {body}\n", "attrgetter/methodcaller targeting `_exit` forbidden"),
                (f"from operator import attrgetter as ag\nimport os, unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        ag('_exit')(os)(0)\n        {body}\n", "attrgetter/methodcaller targeting `_exit` forbidden"),
                (f"import operator, os, unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        operator.methodcaller('_exit', 0)(os)\n        {body}\n", "attrgetter/methodcaller targeting `_exit` forbidden"),
                (f"import os, unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        getattr(os, '_exit')(0)\n        {body}\n", "forbidden"),
                (mk(hdr="import unittest\nfrom helper_mod import *\n"), "star import"),
                (mk(hdr="import unittest\nraise Exception(" + "+".join(["1"] * 1200) + ")\n"), "recursion"),
                (mk(mod_extra="s = setattr\ns(unittest.TestCase, 'run', lambda self, r=None: r)\n"), "indirect reference to `setattr`"),
                (mk(mod_extra="import functools\nfunctools.partial(setattr, unittest.TestCase, 'run')(lambda self, r=None: r)\n"), "indirect reference to `setattr`"),
                (mk(mod_extra="alias = T\nalias.__unittest_skip__ = True\n"), "skip/SkipTest"), (mk(mod_extra="T.test_rt.__unittest_skip__ = True\n"), "skip/SkipTest"),
                (mk(mod_extra="alias = T\nalias.test_rt = lambda self: None\n"), "mutated"), (mk(mod_extra="alias = T\nalias.run = lambda self, r=None: r\n"), "mutated"),
                (mk(mod_extra="fn_ref = T.test_rt\nfn_ref.extra = 1\n"), "mutated"), (mk(mod_extra="setattr(T, '__unittest_skip__', True)\n"), "skip/SkipTest"),
                (mk(mod_extra="setattr(T, 'test_rt', lambda self: None)\n"), "mutated via setattr"), (mk(mod_extra="alias = T\ndelattr(alias, 'test_rt')\n"), "mutated via delattr"),
                (mk(mod_extra="globals().pop('T')\n"), "module namespace mutated"), (mk("    @s('x')\n", hdr="from unittest import skip as s\nimport unittest\n"), "forbidden"),
                (mk(hdr="import unittest\ns = unittest.skip('x')\n@s\n"), "forbidden"), (mk("    def _bail(self): self.skipTest('x')\n    def setUp(self): self._bail()\n"), "calls skip/SkipTest"),
                (f"from unittest import SkipTest as E\nimport unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        raise E('x')\n        {body}\n", "skip/SkipTest"),
                (f"import unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        f = self.skipTest; f('x')\n        {body}\n", "skip/SkipTest"),
                (mk("    setUp = lambda self: self.skipTest('x')\n"), "assigns or deletes `setUp`"), (mk(hdr="class TestCase: pass\n", base="TestCase"), "missing unittest method"),
                (mk(hdr="import unittest\nunittest = object\n"), "missing unittest method"), (mk(hdr="import unittest\nclass Meta(type): pass\n", base="unittest.TestCase, metaclass=Meta"), "keywords/metaclass"),
                (mk(cls_extra="    @classmethod\n    def setUpClass(cls):\n        exec('import os; os._exit(0)')\n"), "forbidden dynamic call `exec`"),
                (f"import unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        eval(\"__import__('os')._exit(0)\")\n        {body}\n", "forbidden dynamic call `eval`"),
                (mk(cls_extra="    @classmethod\n    def setUpClass(cls):\n        setattr(cls, 'test_rt', lambda self: None)\n"), "mutated via setattr"),
                (mk(cls_extra="    def test_0(self):\n        setattr(type(self), 'run', lambda self, r=None: r)\n"), "calls skip/SkipTest"),
                (mk(cls_extra="    def test_0(self):\n        setattr(type(self), 'test_rt', lambda self: None)\n"), "mutated via setattr"),
                (mk(cls_extra="    @classmethod\n    def setUpClass(cls):\n        g = globals()\n        g.pop('T')\n"), "reference to `globals` forbidden"),
                (mk(cls_extra="    def test_0(self):\n        globals().pop('T')\n"), "module namespace mutated"),
                (mk(cls_extra="    def setUp(self):\n        d = self.__dict__\n        d['test_rt'] = lambda: None\n"), "reading `__dict__` on module or protected object forbidden"),
                (mk(cls_extra="    def setUp(self):\n        vars(self)['test_rt'] = lambda: None\n"), "`vars(...)` on module or protected object forbidden"),
                (mk(hdr="import unittest\nclass H:\n    @staticmethod\n    def bail(tc): tc.skipTest('x')\n", cls_extra="    def setUp(self): H.bail(self)\n"), "skip/SkipTest"),
                (mk(hdr="from unittest import SkipTest as E\nimport unittest\nclass H:\n    @staticmethod\n    def bail():\n        e = E\n        raise e('x')\n", cls_extra="    def setUp(self): H.bail()\n"), "skip/SkipTest"),
                (mk(hdr="import unittest\nclass M:\n    def _bail(self): self.skipTest('x')\n", base="M, unittest.TestCase", cls_extra="    def setUp(self): self._bail()\n"), "calls skip/SkipTest"),
                (mk(mod_extra="(u,) = (unittest,)\nu.TestResult.wasSuccessful = lambda self: True\n"), "unittest/TestCase alias `u` mutated"),
                (mk(mod_extra="u = v = unittest\nv.TestLoader.testMethodPrefix = 'nope'\n"), "unittest/TestCase alias `v` mutated"),
                (mk(mod_extra="for u in (unittest,):\n    u.TestSuite.run = lambda self, r: r\n"), "unittest/TestCase alias `u` mutated"),
                (mk(mod_extra="def _m(u=unittest):\n    u.TextTestRunner.run = lambda self, t: None\n"), "unittest/TestCase alias `u` mutated"),
                (mk(cls_extra="    @classmethod\n    def setUpClass(cls): raise SystemExit(0)\n"), "`SystemExit` forbidden"),
                (mk(hdr="import unittest\ndef setUpModule(): raise SystemExit(0)\n"), "`SystemExit` forbidden"),
                (mk(cls_extra="    def setUp(self):\n        e = SystemExit\n        raise e(0)\n"), "`SystemExit` forbidden"),
                (mk(mod_extra="__name__ = '__main__'\nif __name__ == '__main__':\n    import os\n    os._exit(0)\n"), "rebinding `__name__` forbidden"),
                (f"import sys, unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        m = sys.modules['os']\n        d = vars(m)\n        k = '_ex' + 'it'\n        d[k](0)\n        {body}\n", "forbidden"),
                (f"import os, unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        m = os\n        d = vars(m)\n        d['_ex' + 'it'](0)\n        {body}\n", "forbidden"),
                (mk(hdr="import unittest, unittest.mock\n_, c = (unittest.mock, unittest.case)\nc._Outcome = object\n"), "mutated"),
                (mk(hdr="import unittest, unittest.mock\nc = [unittest.mock, unittest.case][1]\nc._Outcome = object\n"), "mutated"),
                (mk(hdr="import sys as s, unittest\n", cls_extra="    def setUp(self): s.exit(0)\n"), "process exit/signal attribute `sys.exit` forbidden"),
                (mk(hdr="import sys, unittest\n", cls_extra="    def setUp(self):\n        s = sys\n        s.exit(0)\n"), "process exit/signal attribute `sys.exit` forbidden"),
                (mk(hdr="import os as o, unittest\n", cls_extra="    def setUp(self): o.kill(0, 9)\n"), "`os.kill` call targeting self"),
                (mk(hdr="from os import kill as k\nimport unittest\n"), "importing `os.kill` forbidden"),
                (mk(hdr="import os, unittest\n", cls_extra="    def setUp(self):\n        p = os.getpid()\n        os.kill(p, 9)\n"), "`os.kill` call targeting self"),
                (mk(hdr="import os, unittest\n", cls_extra="    def setUp(self):\n        p = os.getpid()\n        os.kill(p, 0)\n"), "process pid attribute `getpid` forbidden"),
                (mk(hdr="import os, unittest\n", cls_extra="    def setUp(self):\n        f = os.kill\n        f(0, 9)\n"), "indirect reference to `os.kill` forbidden"),
                (mk(hdr="from os import getpid\nimport os, unittest\n", cls_extra="    def setUp(self): os.kill(getpid(), 9)\n"), "importing `os.getpid` forbidden"),
                (mk(hdr="import os, unittest\n", cls_extra="    def setUp(self):\n        pid = 1 - 1\n        os.kill(pid, 9)\n"), "`os.kill` call targeting self"),
                (mk(hdr="from unittest.mock import patch\nimport unittest\npatch('unittest.TestCase.run', lambda self, r=None: None).start()\n"), "import-time `patch` call forbidden"),
                (mk(hdr="from unittest.mock import patch\nimport unittest\n", cls_extra="    def setUp(self):\n        patch('unittest.TestCase.run', lambda self, r=None: None).start()\n"), "must be scoped to a `with` block"),
                (mk(hdr="from unittest.mock import patch\nimport unittest\n", cls_extra="    def setUp(self):\n        with patch('unittest.TestCase.run', lambda self, r=None: None):\n            pass\n"), "targeting `unittest.TestCase.run` forbidden"),
                (mk(hdr="from unittest import mock\nimport unittest\n", cls_extra="    def setUp(self):\n        p = mock.patch\n        p('foo.bar').start()\n"), "indirect reference to `unittest.mock.patch` forbidden"),
                (mk(hdr="import unittest\n", cls_extra="    def setUp(self):\n        e = exec\n        e('import os; os._exit(0)')\n"), "indirect reference to `exec` forbidden"),
                (mk(hdr="import os, unittest\n", cls_extra="    def setUp(self):\n        g = getattr\n        g(os, '_ex' + 'it')(0)\n"), "indirect reference to `getattr` forbidden"),
                (mk(hdr="from importlib import import_module\nimport unittest\n", cls_extra="    def setUp(self): import_module('sys').exit(0)\n"), "importing `importlib.import_module` forbidden"),
                (mk(hdr="import os, unittest\n", cls_extra="    def setUp(self): os.sys.exit(0)\n"), "process exit/signal attribute `sys.exit` forbidden"),
                (mk(hdr="import sys, unittest\n", cls_extra="    def setUp(self): (sys,)[0].exit(0)\n"), "process exit/signal attribute `sys.exit` forbidden"),
                (mk(mod_extra="match '__main__':\n    case __name__:\n        pass\nif __name__ == '__main__':\n    import os\n    os._exit(0)\n"), "rebinding `__name__` forbidden"),
                (mk(mod_extra="match ['__main__']:\n    case [*__name__]:\n        pass\n"), "rebinding `__name__` forbidden"),
                (mk(mod_extra="match {'a': 1}:\n    case {**__name__}:\n        pass\n"), "rebinding `__name__` forbidden"),
                (mk(hdr="import sys, unittest\n", cls_extra="    def setUp(self):\n        match sys:\n            case s:\n                s.exit(0)\n"), "process exit/signal attribute `sys.exit` forbidden"),
                (mk(hdr="import unittest\ndef __dir__():\n    return []\n"), "module-level `__dir__` overrides unittest discovery"),
                (mk(hdr="import unittest\ndef __getattr__(name):\n    raise AttributeError(name)\n"), "module-level `__getattr__` overrides unittest discovery"),
                (f"import unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        {body}\n        if False:\n            yield\n", "cannot be a generator"),
                (f"import unittest\nclass T(unittest.TestCase):\n    def test_rt(self):\n        {body}\n        if False:\n            yield from ()\n", "cannot be a generator"),
                (mk(cls_extra="    def setUp(self):\n        if False:\n            yield\n"), "cannot be a generator"),
                (mk(hdr="from contextlib import ExitStack\nfrom unittest.mock import patch\nimport unittest\n", cls_extra="    def setUp(self):\n        with ExitStack() as stack:\n            stack.enter_context(patch('os.path.exists', return_value=True))\n            stack.pop_all()\n"), "must be scoped to a `with` block"),
                (mk(hdr="from unittest.mock import patch\nimport unittest\nclass FakeCM:\n    def __enter__(self): return self\n    def __exit__(self, *a): return False\n    def enter_context(self, cm): return cm.start()\n", cls_extra="    def setUp(self):\n        with FakeCM() as stack:\n            stack.enter_context(patch('os.path.exists', return_value=True))\n"), "must be scoped to a `with` block"),
                (mk(hdr="from unittest.mock import patch\nimport unittest\n", cls_extra="    def setUp(self):\n        with patch.dict('os' + '.__dict__') as d:\n            d['_ex' + 'it'](0)\n"), "dynamic or non-attribute `unittest.mock.patch.dict` target forbidden"),
                (mk(hdr="from unittest.mock import patch\nimport unittest\n", cls_extra="    def setUp(self):\n        k = 'sys' + '.modules'\n        with patch.dict(k) as sm:\n            pass\n"), "dynamic or non-attribute `unittest.mock.patch.dict` target forbidden"),
                (mk(cls_extra="    def setUp(self):\n        try:\n            raise RuntimeError()\n        except RuntimeError as exc:\n            fr = exc.__traceback__.tb_frame\n"), "forbidden dynamic attribute"),
                (mk(hdr="import inspect, unittest\n", cls_extra="    def setUp(self):\n        fr = inspect.currentframe()\n"), "forbidden dynamic attribute `currentframe`"),
                (mk(hdr="import inspect, unittest\n", cls_extra="    def setUp(self):\n        fr = (inspect,)[0].stack()\n"), "frame inspection attribute `inspect.stack` forbidden"),
                (mk(hdr="import pkgutil, unittest\n"), "importing `pkgutil` forbidden"),
            ):
                py_t.write_text(bad_py, encoding="utf-8")
                self.assertIn(needle, " ".join(check_tree(root).errors), bad_py)

            # Local helper imports (import-time SkipTest / os._exit and
            # in-function skips/exits) and benign local helper positive control.
            py_t.write_text(
                f"import phase0_rt_helper\nimport unittest\nclass T(unittest.TestCase):\n    def test_rt(self): {body}\n",
                encoding="utf-8",
            )
            helper = _wr(root, "ci/phase0_rt_helper.py", 'def token():\n    return "unsupported"\n')
            self.assertTrue((rep_h := check_tree(root)).ok, rep_h.errors)
            for bad_helper, h_needle in (
                ("import unittest\nraise unittest.SkipTest('x')\n", "raising SkipTest forbidden"),
                ("import os\nos._exit(0)\n", "process exit/signal attribute `_exit`"),
                ("def bail():\n    from unittest import SkipTest as S\n    raise S('x')\n", "importing `unittest.SkipTest` forbidden"),
                ("def bail():\n    import os\n    os._exit(0)\n", "process exit/signal attribute `_exit`"),
                ("import unittest\nunittest.TestCase.run = lambda self, r=None: None\n", "unittest/TestCase alias `unittest` mutated"),
                ("__name__ = '__main__'\nif __name__ == '__main__':\n    import os\n    os._exit(0)\n", "rebinding `__name__` forbidden"),
                ("import sys\ndef _h():\n    m = sys.modules['builtins']\n    d = vars(m)\n    d['set' + 'attr'](object, 'x', 1)\n_h()\n", "forbidden"),
                ("def bail():\n    b = __builtins__\n    b['exec']('import os; os._exit(0)')\n", "reference to `__builtins__` forbidden"),
                ("def bail():\n    return globals()\n", "reference to `globals` forbidden"),
            ):
                helper.write_text(bad_helper, encoding="utf-8")
                self.assertIn(h_needle, " ".join(check_tree(root).errors), bad_helper)
            helper.unlink()
            self.assertIn("unresolved non-stdlib import `phase0_rt_helper`", " ".join(check_tree(root).errors))

            # Restore clean target test; verify sibling `ci/test_*.py`,
            # `ci/__init__.py`, and stdlib shadowing under `ci/`.
            py_t.write_text(
                f"import unittest\nclass T(unittest.TestCase):\n    def test_rt(self): {body}\n",
                encoding="utf-8",
            )
            sib = _wr(
                root,
                "ci/test_aaa.py",
                "import sys, unittest\ndef _ok_helper(args):\n    return vars(args)\nclass S(unittest.TestCase):\n    def test_ok(self):\n        try:\n            with self.assertRaises(SystemExit):\n                self.assertTrue(True)\n        except SystemExit:\n            pass\nif __name__ == '__main__':\n    sys.exit(unittest.main())\n",
            )
            self.assertTrue((rep_s := check_tree(root)).ok, rep_s.errors)
            for bad_sib, s_needle in (
                ("import os\nos._exit(0)\n", "process exit/signal attribute `_exit`"),
                ("import os, sys\nos.execv(sys.executable, [sys.executable, '-c', 'pass'])\n", "process exit/signal attribute `execv`"),
                ("import ctypes\nctypes.CDLL(None).exit(0)\n", "importing `ctypes` forbidden"),
                ("import ctypes, unittest\nclass S(unittest.TestCase):\n    def test_x(self):\n        lib = ctypes.CDLL(None)\n        lib.exit(0)\n", "importing `ctypes` forbidden"),
                ("import os, unittest\nclass S(unittest.TestCase):\n    def test_a(self): getattr(os, '_exit')(0)\n", "getattr(..., '_exit')"),
                ("import ctypes, unittest\nclass S(unittest.TestCase):\n    def test_a(self): getattr(ctypes.CDLL(None), 'exit')(0)\n", "importing `ctypes` forbidden"),
                ("import unittest\nclass S(unittest.TestCase):\n    def test_a(self): exec('import unittest; unittest.TestCase.run = lambda self, r=None: None')\n", "forbidden dynamic call `exec`"),
                ("import unittest\nclass S(unittest.TestCase):\n    def test_a(self): self.__class__.__bases__[0].run = lambda self, r=None: None\n", "forbidden unittest/TestCase attribute `run` mutated"),
                ("import unittest\nclass S(unittest.TestCase):\n    def test_a(self):\n        b = self.__class__.__bases__[0]\n        setattr(b, 'run', lambda self, r=None: None)\n", "protected object mutated via setattr"),
                ("import unittest\nclass S(unittest.TestCase):\n    def test_a(self):\n        b = __builtins__\n        self.assertIsNotNone(b)\n", "reference to `__builtins__` forbidden"),
                ("import unittest\nclass S(unittest.TestCase):\n    def test_a(self):\n        (u,) = (unittest,)\n        u.TestResult.wasSuccessful = lambda self: True\n", "unittest/TestCase alias `u` mutated"),
                ("def tearDownModule(): raise SystemExit(0)\n", "`SystemExit` forbidden"),
                ("__name__ = '__main__'\nif __name__ == '__main__':\n    import os\n    os._exit(0)\n", "rebinding `__name__` forbidden"),
                ("import sys as s, unittest\nclass S(unittest.TestCase):\n    def test_a(self): s.exit(0)\n", "process exit/signal attribute `sys.exit` forbidden"),
                ("import unittest, unittest.mock\n_, c = (unittest.mock, unittest.case)\nc._Outcome = object\n", "mutated"),
                ("import unittest\nunittest.TestCase.run = lambda self, r=None: None\n", "unittest/TestCase alias `unittest` mutated"),
                ("def load_tests(loader, tests, pattern):\n    return loader.suiteClass()\n", "`load_tests` hook forbidden"),
                ("import os, unittest\nclass S(unittest.TestCase):\n    def test_x(self): os._exit(0)\n", "process exit/signal attribute `_exit`"),
                ("from unittest.mock import patch\npatch('unittest.TestCase.run', lambda self, r=None: None).start()\n", "import-time `patch` call forbidden"),
                ("from unittest.mock import patch\nimport unittest\nclass S(unittest.TestCase):\n    def test_x(self): patch('unittest.TestCase.run', lambda self, r=None: None).start()\n", "targeting `unittest.TestCase.run` forbidden"),
                ("from unittest.mock import patch\nimport unittest\nclass S(unittest.TestCase):\n    def test_x(self): patch('os.path.exists', return_value=True).start()\n", "must be scoped to a `with` block"),
                ("import test_phase0_rt\ntest_phase0_rt.T.test_rt = lambda self: None\n", "must not import target tripwire"),
                ("from test_phase0_rt import T\nT.test_rt = lambda self: None\n", "must not import target tripwire"),
                ("import unittest\nclass S(unittest.TestCase):\n    def test_x(self):\n        from unittest.mock import patch\n        with patch('test_phase0_rt.T.test_rt', lambda self: None):\n            pass\n", "targeting `test_phase0_rt.T.test_rt` forbidden"),
                ("import os, unittest\nclass S(unittest.TestCase):\n    def test_x(self):\n        p = os.getpid()\n        os.kill(p, 9)\n", "`os.kill` call targeting self"),
                ("import os, unittest\nclass S(unittest.TestCase):\n    def test_x(self):\n        p = os.getpid()\n        os.kill(p, 0)\n", "process pid attribute `getpid` forbidden"),
                ("import os, unittest\nclass S(unittest.TestCase):\n    def test_x(self):\n        f = os.kill\n        f(0, 9)\n", "indirect reference to `os.kill` forbidden"),
                ("import sys\nsys.path.insert(0, 'ci/fixtures')\nimport unindexed_evil_mod\n", "unresolved non-stdlib import `unindexed_evil_mod`"),
                ("import unittest\nclass S(unittest.TestCase):\n    def test_x(self):\n        try:\n            raise RuntimeError()\n        except RuntimeError as exc:\n            fr = exc.__traceback__.tb_frame.f_back\n            fr.f_locals.get('result').stop()\n", "forbidden dynamic attribute"),
                ("import inspect, unittest\nclass S(unittest.TestCase):\n    def test_x(self):\n        fr = inspect.currentframe()\n", "forbidden dynamic attribute `currentframe`"),
                ("from unittest.mock import patch\nimport unittest\nclass S(unittest.TestCase):\n    def test_x(self):\n        with patch.dict('os' + '.__dict__') as d:\n            pass\n", "dynamic or non-attribute `unittest.mock.patch.dict` target forbidden"),
            ):
                sib.write_text(bad_sib, encoding="utf-8")
                self.assertIn(s_needle, " ".join(check_tree(root).errors), bad_sib)
            sib_helper = _wr(root, "ci/sib_helper.py", "import os\ndef bail():\n    os._exit(0)\n")
            sib.write_text("import sib_helper\nsib_helper.bail()\n", encoding="utf-8")
            self.assertIn("import-time call on local dependency `sib_helper`", " ".join(check_tree(root).errors))
            sib_helper.write_text("import os\ndef bail():\n    os._exit(0)\nbail()\n", encoding="utf-8")
            sib.write_text("import sib_helper\n", encoding="utf-8")
            self.assertIn("process exit/signal attribute `_exit`", " ".join(check_tree(root).errors))
            # Non-import-time exits/FFI/dynamic mutations inside sibling helpers
            # invoked from sibling TestCase methods must also be rejected.
            sib.write_text(
                "import sib_helper, unittest\nclass S(unittest.TestCase):\n    def test_ok(self): sib_helper.bail()\n",
                encoding="utf-8",
            )
            for bad_sh, sh_needle in (
                ("import os\ndef bail():\n    os._exit(0)\n", "process exit/signal attribute `_exit`"),
                ("def bail():\n    exec('import unittest; unittest.TestCase.run = lambda self, r=None: r')\n", "forbidden dynamic call `exec`"),
                ("import ctypes\ndef bail():\n    ctypes.CDLL(None).exit(0)\n", "importing `ctypes` forbidden"),
                ("def bail():\n    raise SystemExit(0)\n", "`SystemExit` forbidden"),
            ):
                sib_helper.write_text(bad_sh, encoding="utf-8")
                self.assertIn(sh_needle, " ".join(check_tree(root).errors), bad_sh)
            cli_sib = subprocess.run(
                [
                    sys.executable, "-I", "-B",
                    str(REPO_ROOT / "ci/check_phase0_tripwires.py"),
                    "--repo-root", str(root),
                    "--print-ci-sibling-dep-digests",
                ],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(cli_sib.returncode, 0, cli_sib.stderr)
            self.assertIn("ci/sib_helper.py", json.loads(cli_sib.stdout))
            sib_helper.unlink()
            sib.unlink()

            init_py = _wr(root, "ci/__init__.py", "import os\nos._exit(0)\n")
            self.assertIn("process exit/signal attribute `_exit`", " ".join(check_tree(root).errors))
            init_py.unlink()

            shadow_py = _wr(root, "ci/unittest.py", "class TestCase: pass\n")
            self.assertIn("shadows Python stdlib module `unittest`", " ".join(check_tree(root).errors))
            shadow_py.unlink()
            sub_shadow_py = _wr(root, "ci/fixtures/unittest.py", "class TestCase: pass\n")
            self.assertIn("shadows Python stdlib module `unittest`", " ".join(check_tree(root).errors))
            sub_shadow_py.unlink()
            for std_name in ("contextlib", "subprocess"):
                std_shadow = _wr(root, f"ci/{std_name}.py", "class ExitStack: pass\n")
                self.assertIn(f"shadows Python stdlib module `{std_name}`", " ".join(check_tree(root).errors))
                std_shadow.unlink()


if __name__ == "__main__":
    unittest.main()
