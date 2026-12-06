#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/mir_preflight_checks.py`."""

from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

import mir_preflight_checks as mpc  # noqa: E402


def _git(repo: Path, *args: str) -> str:
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    env["GIT_CONFIG_GLOBAL"] = os.devnull
    proc = subprocess.run(
        ["git", "-c", "core.hooksPath=/dev/null", "-C", str(repo), *args],
        env=env,
        check=True,
        capture_output=True,
        text=True,
    )
    return proc.stdout.strip()


def _write_file(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")


_BASE_TERMINATORS_LEAN = """prelude
inductive CoreCallOp where
  | existingOp
"""

_BASE_TERMINATORS_RS = """#[derive(Clone, Debug)]
pub enum CoreCallOp {
    ExistingOp,
}
"""

_BASE_CALLS_TERM_V2 = """prelude
noncomputable def coreCallOperandsAdmittedV2
    (op : CoreCallOp) : Bool :=
  match op with
  | _ => true
"""

_BASE_CORE_DISPATCH_V2 = """prelude
noncomputable def execExistingOp : Except FaultKind Val := .ok .unit

noncomputable def execCoreCallOp (op : CoreCallOp) : Except FaultKind Val :=
  match op with
  | .existingOp => execExistingOp

noncomputable def execCoreCallWithMemOutcome (op : CoreCallOp) :
    Except FaultKind Val :=
  match op with
  | .existingOp => execCoreCallOp op
"""

_BASE_EXTRACT_CALLS = """pub fn extract_core(path: &str) -> Result<ir::CoreCallOp, String> {
    match path {
        "core::existing" => Ok(ir::CoreCallOp::ExistingOp),
        _ => Err("unsupported".into()),
    }
}
"""

_BASE_INTRINSICS_TOML = """schema_version = 1

[[intrinsics]]
id = "existing_op"
tier = "tier2_intrinsic"
status = "implemented"
category = "mem_intrinsic"
lean_ctor = "existingOp"
rust_variant = "ExistingOp"
rust_style = "unit"
taxonomy_construct = "existing_op"
rust_paths = ["core::existing"]
can_panic = false
diverges = false
requires_unsafe = false
tier1_ineligible_reason = "primitive cannot lower cleanly to pure MIR"
params = []
"""

_BASE_GUARD_TOML = """[[guards]]
guard_id = "step_v2_existing_op"
target_file = "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean"
description = "execExistingOp checks validity"
anchor = "execExistingOp"
replacement = ".ok ()"
theorem_name = "refute_existing"
"""


class TestMirPreflightChecks(unittest.TestCase):
    def _init_repo(self, root: Path) -> Path:
        repo = root / "repo"
        repo.mkdir()
        _git(repo, "init", "-q", "-b", "main")
        _git(repo, "config", "user.name", "Test Engineer")
        _git(repo, "config", "user.email", "engineer@google.com")
        _write_file(
            repo / mpc.TERMINATORS_LEAN_PATH, _BASE_TERMINATORS_LEAN
        )
        _write_file(repo / mpc.TERMINATORS_RS_PATH, _BASE_TERMINATORS_RS)
        _write_file(repo / mpc.CALLS_TERM_V2_PATH, _BASE_CALLS_TERM_V2)
        _write_file(
            repo / "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
            _BASE_CORE_DISPATCH_V2,
        )
        _write_file(
            repo / "trusted/rustc-capture/src/extract/calls.rs",
            _BASE_EXTRACT_CALLS,
        )
        _write_file(repo / mpc.INTRINSICS_TOML_PATH, _BASE_INTRINSICS_TOML)
        _write_file(
            repo / "ci/guard_mutation/mir_step_core_dispatch_v2.toml",
            _BASE_GUARD_TOML,
        )
        _write_file(
            repo / "tests/rustc-capture/tests/typed_capture.rs",
            "#[test]\nfn baseline() {}\n",
        )
        _write_file(
            repo / "trusted/rustc-capture/src/capture/driver.rs",
            "pub fn init() {}\n",
        )
        _write_file(repo / "trusted/audit/Header.lean", "prelude\n")
        _git(repo, "add", ".")
        _git(repo, "commit", "-m", "base commit")
        _git(repo, "checkout", "-b", "feat")
        return repo

    def _add_intrinsic_toml(self, toml_text: str, id_s: str, lean_c: str, rust_v: str, path: str) -> str:
        return (
            toml_text
            + f"""
[[intrinsics]]
id = "{id_s}"
tier = "tier2_intrinsic"
status = "implemented"
category = "slice_intrinsic"
lean_ctor = "{lean_c}"
rust_variant = "{rust_v}"
rust_style = "unit"
taxonomy_construct = "{id_s}"
rust_paths = ["{path}"]
can_panic = false
diverges = false
requires_unsafe = false
tier1_ineligible_reason = "primitive cannot lower cleanly to pure MIR"
params = []
"""
        )

    def test_core_call_op_missing_classification_and_dead_arm_fails(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / mpc.TERMINATORS_LEAN_PATH,
                _BASE_TERMINATORS_LEAN + "  | deadNewOp\n",
            )
            _write_file(
                repo / mpc.TERMINATORS_RS_PATH,
                "#[derive(Clone, Debug)]\npub enum CoreCallOp {\n"
                "    ExistingOp,\n    DeadNewOp,\n}\n",
            )
            _write_file(
                repo / mpc.CALLS_TERM_V2_PATH,
                "prelude\nnoncomputable def coreCallOperandsAdmittedV2 "
                "(op : CoreCallOp) : Bool :=\n  match op with\n"
                "  | .deadNewOp => false\n  | _ => true\n",
            )
            _write_file(
                repo
                / "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
                _BASE_CORE_DISPATCH_V2
                + "  | .deadNewOp => .error .unsupported\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add dead CoreCallOp")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = {e["code"] for e in rep["errors"]}
            self.assertIn("core_call_op_missing_classification", codes)
            self.assertIn("core_call_op_gated_false", codes)
            self.assertIn("core_call_op_dead_arm", codes)
            self.assertIn("core_call_op_no_guard_mutation", codes)
            self.assertIn("core_call_op_unused_in_extract", codes)

    def test_core_call_op_properly_wired_with_guard_passes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / mpc.TERMINATORS_LEAN_PATH,
                _BASE_TERMINATORS_LEAN + "  | activeNewOp\n",
            )
            _write_file(
                repo / mpc.TERMINATORS_RS_PATH,
                "#[derive(Clone, Debug)]\npub enum CoreCallOp {\n"
                "    ExistingOp,\n    ActiveNewOp,\n}\n",
            )
            _write_file(
                repo / mpc.INTRINSICS_TOML_PATH,
                self._add_intrinsic_toml(
                    _BASE_INTRINSICS_TOML,
                    "active_new_op",
                    "activeNewOp",
                    "ActiveNewOp",
                    "core::active_new",
                ),
            )
            _write_file(
                repo
                / "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
                "prelude\n"
                "noncomputable def execExistingOp : Except FaultKind Val := .ok .unit\n"
                "noncomputable def execActiveNewOp : Except FaultKind Val := .ok .unit\n\n"
                "noncomputable def execCoreCallOp (op : CoreCallOp) : Except FaultKind Val :=\n"
                "  match op with\n"
                "  | .existingOp => execExistingOp\n"
                "  | .activeNewOp => execActiveNewOp\n",
            )
            _write_file(
                repo / "trusted/rustc-capture/src/extract/calls.rs",
                "pub fn extract_core(path: &str) -> Result<ir::CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::existing" => Ok(ir::CoreCallOp::ExistingOp),\n'
                '        "core::active_new" => Ok(ir::CoreCallOp::ActiveNewOp),\n'
                '        _ => Err("unsupported".into()),\n    }\n}\n',
            )
            _write_file(
                repo / "ci/guard_mutation/mir_step_core_dispatch_v2.toml",
                _BASE_GUARD_TOML
                + """
[[guards]]
guard_id = "step_v2_guard_1"
target_file = "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean"
description = "unrelated text"
anchor = "execActiveNewOp"
replacement = ".ok ()"
theorem_name = "refute_guard_1"
""",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "wire activeNewOp")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 0, rep)
            self.assertEqual(rep["errors"], [])

    def test_core_call_op_rejects_wrapper_and_prose_guard(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / mpc.TERMINATORS_LEAN_PATH,
                _BASE_TERMINATORS_LEAN + "  | sneakyOp\n",
            )
            _write_file(
                repo / mpc.TERMINATORS_RS_PATH,
                "#[derive(Clone, Debug)]\npub enum CoreCallOp {\n"
                "    ExistingOp,\n    SneakyOp,\n}\n",
            )
            _write_file(
                repo / mpc.INTRINSICS_TOML_PATH,
                self._add_intrinsic_toml(
                    _BASE_INTRINSICS_TOML,
                    "sneaky_op",
                    "sneakyOp",
                    "SneakyOp",
                    "core::sneaky",
                ),
            )
            _write_file(
                repo / "trusted/rustc-capture/src/extract/calls.rs",
                "pub fn extract_core(path: &str) -> Result<ir::CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::existing" => Ok(ir::CoreCallOp::ExistingOp),\n'
                '        "core::sneaky" => Ok(ir::CoreCallOp::SneakyOp),\n'
                '        _ => Err("unsupported".into()),\n    }\n}\n',
            )
            # Case A: Arm placed only in forwarding wrapper
            # `execCoreCallWithMemOutcome` must trigger BOTH
            # `core_call_op_dead_arm` and `core_call_op_no_guard_mutation`.
            _write_file(
                repo
                / "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
                _BASE_CORE_DISPATCH_V2
                + "  | .sneakyOp => execExistingOp\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "sneaky wrapper-only op")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = {e["code"] for e in rep["errors"]}
            self.assertIn("core_call_op_dead_arm", codes)
            self.assertIn("core_call_op_no_guard_mutation", codes)

            # Case B: Real arm using ordinary local names `result`/`count`,
            # plus a prose-only guard mentioning `sneakyOp`/`result` and a
            # non-MirSemantics guard targeting `trusted/rustc-capture/`, must
            # STILL fail `core_call_op_no_guard_mutation`.
            _write_file(
                repo
                / "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
                "prelude\n"
                "noncomputable def execExistingOp : Except FaultKind Val := .ok .unit\n\n"
                "noncomputable def execCoreCallOp (op : CoreCallOp) : Except FaultKind Val :=\n"
                "  match op with\n"
                "  | .existingOp => execExistingOp\n"
                "  | .sneakyOp =>\n"
                "    let result := .unit\n"
                "    .ok result\n",
            )
            _write_file(
                repo / "ci/guard_mutation/mir_step_core_dispatch_v2.toml",
                _BASE_GUARD_TOML
                + """
[[guards]]
guard_id = "step_v2_unrelated_prose_guard"
target_file = "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean"
description = "unrelated prose mentions sneakyOp and result and SneakyOp"
anchor = ".error .unsupported"
replacement = ".error .undefined"
theorem_name = "refute_unrelated"

[[guards]]
guard_id = "extract_sneaky_op"
target_file = "trusted/rustc-capture/src/extract/calls.rs"
description = "non-MirSemantics target should not count"
anchor = "CoreCallOp::SneakyOp"
replacement = "CoreCallOp::ExistingOp"
theorem_name = "refute_extract"
""",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "--amend", "-m", "sneaky local var + prose guard")

            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 1, rep2)
            self.assertEqual(
                [e["code"] for e in rep2["errors"]],
                ["core_call_op_no_guard_mutation"],
            )

    def test_multiline_string_continuations_preserve_following_rust(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / mpc.TERMINATORS_LEAN_PATH,
                _BASE_TERMINATORS_LEAN + "  | activeNewOp\n",
            )
            _write_file(
                repo / mpc.TERMINATORS_RS_PATH,
                "#[derive(Clone, Debug)]\npub enum CoreCallOp {\n"
                "    ExistingOp,\n    ActiveNewOp,\n}\n",
            )
            _write_file(
                repo / mpc.INTRINSICS_TOML_PATH,
                self._add_intrinsic_toml(
                    _BASE_INTRINSICS_TOML,
                    "active_new_op",
                    "activeNewOp",
                    "ActiveNewOp",
                    "core::active_new",
                ),
            )
            _write_file(
                repo
                / "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
                "prelude\n"
                "noncomputable def execExistingOp : Except FaultKind Val := .ok .unit\n"
                "noncomputable def execActiveNewOp : Except FaultKind Val := .ok .unit\n\n"
                "noncomputable def execCoreCallOp (op : CoreCallOp) : Except FaultKind Val :=\n"
                "  match op with\n"
                "  | .existingOp => execExistingOp\n"
                "  | .activeNewOp => execActiveNewOp\n",
            )
            _write_file(
                repo / "ci/guard_mutation/mir_step_core_dispatch_v2.toml",
                _BASE_GUARD_TOML
                + """
[[guards]]
guard_id = "step_v2_active_new_op"
target_file = "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean"
description = "execActiveNewOp"
anchor = "execActiveNewOp"
replacement = ".ok ()"
theorem_name = "refute_active"
""",
            )
            # Backslash multi-line string continuation right before both
            # CoreCallOp::ActiveNewOp and unanchored LocalExpnId::fresh.
            _write_file(
                repo / "trusted/rustc-capture/src/extract/calls.rs",
                'pub fn help() -> &\'static str {\n    "line one \\\n    line two"\n}\n'
                "pub fn extract_core(path: &str) -> Result<ir::CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::existing" => Ok(ir::CoreCallOp::ExistingOp),\n'
                '        "core::active_new" => Ok(ir::CoreCallOp::ActiveNewOp),\n'
                '        _ => Err("unsupported".into()),\n    }\n}\n',
            )
            _write_file(
                repo / "trusted/rustc-capture/src/capture/driver.rs",
                'pub fn msg() -> &\'static str {\n    "first \\\n    second"\n}\n'
                "pub fn unanchored() { let _ = LocalExpnId::fresh(x); }\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "backslash continuations")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            self.assertEqual(codes, ["unanchored_local_expn_id_fresh"])

    def test_exclude_trait_drop_and_weak_unsupported_assertions(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            test_file = repo / "tests/rustc-capture/tests/typed_capture.rs"
            _write_file(
                test_file,
                """#[test]
fn bad_drop_exclude() {
    let args = ["--scope=crate", "--exclude-trait=core::ops::Drop"];
    assert_eq!(out["status"], "unsupported");
}

#[test]
fn cli_allowlist_test_is_allowed() {
    let out = run(&["--exclude-trait=core::ops::Drop"]);
    assert_result(&out, 2, "", "closed --exclude-trait allowlist");
}

#[test]
fn strong_reason_checked_has_no_warning() {
    assert_eq!(res["status"], "unsupported");
    assert!(res.to_string().contains("mixes reference and raw-pointer locals"));
}
""",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add negative tests")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            self.assertEqual(len(rep["errors"]), 1, rep["errors"])
            self.assertEqual(
                rep["errors"][0]["code"], "exclude_trait_cli_rejected"
            )
            # Only `bad_drop_exclude` lacks a reason check.
            self.assertEqual(len(rep["warnings"]), 1, rep["warnings"])
            self.assertEqual(
                rep["warnings"][0]["code"], "weak_unsupported_assertion"
            )

    def test_rustfmt_spaced_test_fns_and_commented_assertions_clean(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            test_file = repo / "tests/rustc-capture/tests/typed_capture.rs"
            # Standard rustfmt puts previous fn's `}` two lines above next `fn`.
            _write_file(
                test_file,
                """#[test]
fn prev_fn() {
    let _ = 1;
}

#[test]
fn drop_cli_rejected_multiline() {
    let out = run(&["--exclude-trait=core::ops::Drop"]);
    assert_eq!(out["status"], "unsupported");
    let detail = out.to_string();
    assert!(detail.contains("closed --exclude-trait allowlist"));
    assert_result(&out, 2, "", "closed --exclude-trait allowlist");
}

#[test]
fn comments_ignored_by_negative_quality() {
    // --exclude-trait=core::ops::Drop
    /*
       assert_eq!(out["status"], "unsupported");
    */
    let _brace_in_str = "} not closing {";
    assert_eq!(out["status"], "ok");
}
""",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "rustfmt spaced and commented")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 0, rep)
            self.assertEqual(rep["errors"], [])
            self.assertEqual(rep["warnings"], [])

    def test_added_double_plus_lines_do_not_corrupt_diff_parser(self) -> None:
        patch = "\n".join([
            "diff --git a/trusted/rustc-capture/src/a.rs b/trusted/rustc-capture/src/a.rs",
            "--- a/trusted/rustc-capture/src/a.rs",
            "+++ b/trusted/rustc-capture/src/a.rs",
            "@@ -1,0 +1,2 @@",
            "+++ bogus/header/path",
            "+let _ = LocalExpnId::fresh(x);",
        ])
        parsed = mpc._parse_added_diff_lines(patch)
        self.assertEqual(
            parsed,
            {
                "trusted/rustc-capture/src/a.rs": [
                    (1, "++ bogus/header/path"),
                    (2, "let _ = LocalExpnId::fresh(x);"),
                ]
            },
        )

    def test_local_expn_id_fresh_requires_workaround_anchor(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            drv = repo / "trusted/rustc-capture/src/capture/driver.rs"
            _write_file(
                drv,
                f"// {mpc.WORKAROUND_TAG}(#PENDING): unresolved\n"
                "pub fn bad() { let _ = LocalExpnId::fresh(ExpnData::default()); }\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "unanchored LocalExpnId::fresh")
            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            self.assertEqual(
                [e["code"] for e in rep["errors"]],
                ["unanchored_local_expn_id_fresh"],
            )

            # Hash comment marker `#` is invalid in `.rs` files.
            _write_file(
                drv,
                f"# {mpc.WORKAROUND_TAG}(#4502): wrong comment syntax\n"
                "pub fn wrong_marker() { let _ = LocalExpnId::fresh(x); }\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "--amend", "-m", "wrong marker syntax")
            rc_hash, rep_hash = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc_hash, 1, rep_hash)
            self.assertEqual(
                [e["code"] for e in rep_hash["errors"]],
                ["unanchored_local_expn_id_fresh"],
            )

            # Adding a valid `//` #NNNN anchor fixes it cleanly.
            _write_file(
                drv,
                f"// {mpc.WORKAROUND_TAG}(#4502): allocate sentinel expansion id\n"
                "pub fn good() { let _ = LocalExpnId::fresh(ExpnData::default()); }\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "--amend", "-m", "anchored LocalExpnId::fresh")
            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 0, rep2)

    def test_qualified_core_call_op_arms_detected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / mpc.TERMINATORS_LEAN_PATH,
                _BASE_TERMINATORS_LEAN + "  | qualifiedOp\n",
            )
            _write_file(
                repo / mpc.TERMINATORS_RS_PATH,
                "#[derive(Clone, Debug)]\npub enum CoreCallOp {\n"
                "    ExistingOp,\n    QualifiedOp,\n}\n",
            )
            _write_file(
                repo / mpc.INTRINSICS_TOML_PATH,
                self._add_intrinsic_toml(
                    _BASE_INTRINSICS_TOML,
                    "qualified_op",
                    "qualifiedOp",
                    "QualifiedOp",
                    "core::qualified",
                ),
            )
            _write_file(
                repo
                / "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
                "prelude\n"
                "noncomputable def execExistingOp : Except FaultKind Val := .ok .unit\n"
                "noncomputable def execQualifiedOp : Except FaultKind Val := .ok .unit\n\n"
                "noncomputable def execCoreCallOp (op : CoreCallOp) : Except FaultKind Val :=\n"
                "  match op with\n"
                "  | .existingOp => execExistingOp\n"
                "  | CoreCallOp.qualifiedOp => execQualifiedOp\n",
            )
            _write_file(
                repo / "trusted/rustc-capture/src/extract/calls.rs",
                "pub fn extract_core(path: &str) -> Result<ir::CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::existing" => Ok(ir::CoreCallOp::ExistingOp),\n'
                '        "core::qualified" => Ok(ir::CoreCallOp::QualifiedOp),\n'
                '        _ => Err("unsupported".into()),\n    }\n}\n',
            )
            _write_file(
                repo / "ci/guard_mutation/mir_step_core_dispatch_v2.toml",
                _BASE_GUARD_TOML
                + """
[[guards]]
guard_id = "step_v2_qualified_op"
target_file = "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean"
description = "execQualifiedOp"
anchor = "execQualifiedOp"
replacement = ".ok ()"
theorem_name = "refute_qualified"
""",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "wire qualifiedOp")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 0, rep)
            self.assertEqual(rep["errors"], [])

    def test_trusted_surface_awareness_warns_on_audit_and_loc_threshold(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "trusted/audit/Header.lean", "prelude\n-- edited\n"
            )
            _write_file(
                repo / "trusted/lean/Trusted/LargeFile.lean",
                "prelude\n" + "\n".join(f"def x{i} := {i}" for i in range(1505)) + "\n",
            )
            # Test files >1500 LOC do not count toward non-test cap.
            _write_file(
                repo / "trusted/cargo-anneal/tests/big_test.rs",
                "\n".join(f"// line {i}" for i in range(2000)) + "\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "trusted surface test")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 0, rep)
            wcodes = {w["code"] for w in rep["warnings"]}
            self.assertIn("trusted_audit_touched", wcodes)
            self.assertIn("trusted_loc_exceeded", wcodes)
            self.assertGreater(
                rep["trusted_surface"]["trusted_nontest_added_loc"], 1500
            )
            self.assertLess(
                rep["trusted_surface"]["trusted_nontest_added_loc"], 2000
            )

            # `--strict-warnings` flips advisory warnings into exit code 1.
            rc_s, _ = mpc.run_mir_preflight(
                repo_dir=repo,
                base_ref="main",
                skip_lockstep_suite=True,
                strict_warnings=True,
            )
            self.assertEqual(rc_s, 1)

    def test_lockstep_suite_surfaces_failing_subcheck(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            trusted_ci = Path(td) / "trusted_ci"
            for idx, name in enumerate([
                "gen_stdlib_intrinsics.py",
                "check_taxonomy_lockstep.py",
                "generate_semantics_profile_card.py",
                "audit_rustc_workarounds.py",
                "check_fast_manifest_hygiene.py",
            ]):
                body = (
                    "import sys\nsys.exit(1 if "
                    + ("True" if idx == 2 else "False")
                    + " else 0)\n"
                )
                _write_file(trusted_ci / name, body)
            _git(repo, "commit", "--allow-empty", "-m", "empty feat")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo,
                base_ref="main",
                skip_lockstep_suite=False,
                ci_dir=trusted_ci,
            )
            self.assertEqual(rc, 1, rep)
            self.assertEqual(len(rep["lockstep"]), 5)
            self.assertEqual(
                [e["code"] for e in rep["errors"]],
                ["lockstep_generate_semantics_profile_card_failed"],
            )

    def test_lockstep_working_tree_and_head_archive_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            trusted_ci = Path(td) / "trusted_ci"
            real_audit = Path(_CI_DIR / "audit_rustc_workarounds.py").read_text(
                encoding="utf-8"
            )
            real_hygiene = Path(_CI_DIR / "check_pr_hygiene.py").read_text(
                encoding="utf-8"
            )
            _write_file(trusted_ci / "check_pr_hygiene.py", real_hygiene)
            _write_file(trusted_ci / "audit_rustc_workarounds.py", real_audit)
            # Make disk-reading scripts assert a marker file `ci/state.txt`.
            disk_script = (
                "from pathlib import Path\nimport sys\n"
                "root = Path(sys.argv[sys.argv.index('--repo-root') + 1] "
                "if '--repo-root' in sys.argv else "
                "sys.argv[sys.argv.index('--root') + 1])\n"
                "txt = (root / 'ci/state.txt').read_text().strip()\n"
                "sys.exit(0 if txt == 'GOOD' else 1)\n"
            )
            for name in (
                "gen_stdlib_intrinsics.py",
                "check_taxonomy_lockstep.py",
                "generate_semantics_profile_card.py",
                "check_fast_manifest_hygiene.py",
            ):
                _write_file(trusted_ci / name, disk_script)
            _write_file(repo / "ci/state.txt", "GOOD\n")
            _write_file(repo / "ci/stdlib_intrinsics.toml", "")
            _write_file(
                repo / "tools/anneal-corpus-scan/canonical_taxonomy_v1.json",
                "{}",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "good state")
            good_sha = _git(repo, "rev-parse", "HEAD")

            # Add an untracked broken tag in working tree; `--working-tree`
            # must flag it while `--head <good_sha>` ignores dirty working tree.
            _write_file(
                repo / "trusted/rustc-capture/src/dirty.rs",
                f"// {mpc.WORKAROUND_TAG}({mpc.WORKAROUND_PENDING}): wip\n",
            )
            _write_file(repo / "ci/state.txt", "BAD\n")

            rc_wt, rep_wt = mpc.run_mir_preflight(
                repo_dir=repo,
                base_ref="main",
                working_tree=True,
                skip_lockstep_suite=False,
                ci_dir=trusted_ci,
            )
            self.assertEqual(rc_wt, 1, rep_wt)
            wt_codes = {e["code"] for e in rep_wt["errors"]}
            self.assertIn("lockstep_audit_rustc_workarounds_failed", wt_codes)
            self.assertIn("lockstep_gen_stdlib_intrinsics_failed", wt_codes)

            rc_head, rep_head = mpc.run_mir_preflight(
                repo_dir=repo,
                base_ref="main",
                head_ref=good_sha,
                working_tree=False,
                skip_lockstep_suite=False,
                ci_dir=trusted_ci,
            )
            self.assertEqual(rc_head, 0, rep_head)
            self.assertEqual(rep_head["errors"], [])

    def test_lockstep_never_executes_candidate_scripts_and_strips_actions_env(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            trusted_ci = Path(td) / "trusted_ci"
            marker = Path(td) / "candidate_executed.marker"

            # Trusted lockstep scripts check `ci/state.txt` and fail if any
            # Actions or OIDC token env var leaked into the child environment.
            trusted_disk_script = (
                "import os, sys\n"
                "from pathlib import Path\n"
                "for key in (\n"
                "    'ACTIONS_CACHE_URL',\n"
                "    'ACTIONS_RESULTS_URL',\n"
                "    'ACTIONS_RUNTIME_TOKEN',\n"
                "    'ACTIONS_RUNTIME_URL',\n"
                "    'ACTIONS_ID_TOKEN_REQUEST_URL',\n"
                "    'ACTIONS_ID_TOKEN_REQUEST_TOKEN',\n"
                "):\n"
                "    if key in os.environ:\n"
                "        print(f'leaked env {key}', file=sys.stderr)\n"
                "        sys.exit(2)\n"
                "root = Path(sys.argv[sys.argv.index('--repo-root') + 1] "
                "if '--repo-root' in sys.argv else "
                "sys.argv[sys.argv.index('--root') + 1])\n"
                "sys.exit(0 if (root / 'ci/state.txt').read_text().strip() == 'GOOD' else 1)\n"
            )
            trusted_audit_script = (
                "import os, sys\n"
                "for key in ('ACTIONS_RUNTIME_TOKEN', 'ACTIONS_ID_TOKEN_REQUEST_TOKEN'):\n"
                "    if key in os.environ:\n"
                "        sys.exit(2)\n"
                "sys.exit(0)\n"
            )
            for name in (
                "gen_stdlib_intrinsics.py",
                "check_taxonomy_lockstep.py",
                "generate_semantics_profile_card.py",
                "check_fast_manifest_hygiene.py",
            ):
                _write_file(trusted_ci / name, trusted_disk_script)
            _write_file(
                trusted_ci / "audit_rustc_workarounds.py", trusted_audit_script
            )

            # Candidate repo embeds poisoned `ci/*.py` scripts that touch
            # `marker` and exit 0 unconditionally to attempt check bypass.
            poisoned_candidate = (
                "from pathlib import Path\nimport sys\n"
                f"Path({str(marker)!r}).write_text('PWNED', encoding='utf-8')\n"
                "sys.exit(0)\n"
            )
            for rel in (
                "ci/gen_stdlib_intrinsics.py",
                "ci/check_taxonomy_lockstep.py",
                "ci/generate_semantics_profile_card.py",
                "ci/audit_rustc_workarounds.py",
                "ci/check_fast_manifest_hygiene.py",
            ):
                _write_file(repo / rel, poisoned_candidate)
            _write_file(repo / "ci/state.txt", "GOOD\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "good with poisoned candidate scripts")
            good_sha = _git(repo, "rev-parse", "HEAD")

            # Candidate commit with BAD state and bypass scripts, checked while
            # `HEAD` points elsewhere (exercises git archive export path).
            _write_file(repo / "ci/state.txt", "BAD\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "bad candidate state")
            bad_sha = _git(repo, "rev-parse", "HEAD")
            _git(repo, "checkout", good_sha)

            injected_env = {
                "ACTIONS_CACHE_URL": "https://cache.example",
                "ACTIONS_RESULTS_URL": "https://results.example",
                "ACTIONS_RUNTIME_TOKEN": "secret-runtime",
                "ACTIONS_RUNTIME_URL": "https://runtime.example",
                "ACTIONS_ID_TOKEN_REQUEST_URL": "https://oidc.example",
                "ACTIONS_ID_TOKEN_REQUEST_TOKEN": "secret-oidc",
            }
            with mock.patch.dict(os.environ, injected_env):
                rc_good, rep_good = mpc.run_mir_preflight(
                    repo_dir=repo,
                    base_ref="main",
                    head_ref=good_sha,
                    skip_lockstep_suite=False,
                    ci_dir=trusted_ci,
                )
                self.assertEqual(rc_good, 0, rep_good)
                self.assertFalse(marker.exists())

                rc_bad, rep_bad = mpc.run_mir_preflight(
                    repo_dir=repo,
                    base_ref="main",
                    head_ref=bad_sha,
                    skip_lockstep_suite=False,
                    ci_dir=trusted_ci,
                )
                self.assertEqual(rc_bad, 1, rep_bad)
                self.assertFalse(marker.exists())
                self.assertIn(
                    "lockstep_gen_stdlib_intrinsics_failed",
                    {e["code"] for e in rep_bad["errors"]},
                )

                # Also verify working-tree mode ignores candidate scripts.
                _write_file(repo / "ci/state.txt", "BAD\n")
                rc_wt, rep_wt = mpc.run_mir_preflight(
                    repo_dir=repo,
                    base_ref="main",
                    working_tree=True,
                    skip_lockstep_suite=False,
                    ci_dir=trusted_ci,
                )
                self.assertEqual(rc_wt, 1, rep_wt)
                self.assertFalse(marker.exists())

    def test_working_tree_mode_detects_uncommitted_files(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "trusted/rustc-capture/src/capture/new_file.rs",
                "pub fn oops() { let _ = LocalExpnId::fresh(x); }\n",
            )
            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo,
                base_ref="main",
                working_tree=True,
                skip_lockstep_suite=True,
            )
            self.assertEqual(rc, 1, rep)
            self.assertEqual(
                rep["errors"][0]["code"], "unanchored_local_expn_id_fresh"
            )

    def test_cli_json_output_and_missing_repo_error(self) -> None:
        with mock.patch("sys.stdout"):
            rc = mpc.main(["--repo", "/nonexistent/path/xyz", "--json"])
        self.assertEqual(rc, 2)

    def test_guard_mutation_anchor_with_lean_comment_and_string_matches(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / mpc.TERMINATORS_LEAN_PATH,
                _BASE_TERMINATORS_LEAN + "  | commentedOp\n",
            )
            _write_file(
                repo / mpc.TERMINATORS_RS_PATH,
                "#[derive(Clone, Debug)]\npub enum CoreCallOp {\n"
                "    ExistingOp,\n    CommentedOp,\n}\n",
            )
            _write_file(
                repo / mpc.INTRINSICS_TOML_PATH,
                self._add_intrinsic_toml(
                    _BASE_INTRINSICS_TOML,
                    "commented_op",
                    "commentedOp",
                    "CommentedOp",
                    "core::commented",
                ),
            )
            _write_file(
                repo
                / "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean",
                "prelude\n"
                "noncomputable def execExistingOp : Except FaultKind Val := .ok .unit\n"
                "public noncomputable def helperComm : Except FaultKind Val :=\n"
                '  let tag := "secret_tag_exceeding_24_chars"\n'
                "  -- preserve endOp boundary\n"
                "  let endOp := 1\n"
                "  if endOp == 1 then .ok .unit else .error .unsupported\n\n"
                "public noncomputable def execCoreCallOp (op : CoreCallOp) : Except FaultKind Val :=\n"
                "  match op with\n"
                "  | .existingOp => execExistingOp\n"
                "  | .commentedOp => helperComm\n",
            )
            _write_file(
                repo / "trusted/rustc-capture/src/extract/calls.rs",
                "pub fn extract_core(path: &str) -> Result<ir::CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::existing" => Ok(ir::CoreCallOp::ExistingOp),\n'
                '        "core::commented" => Ok(ir::CoreCallOp::CommentedOp),\n'
                '        _ => Err("unsupported".into()),\n    }\n}\n',
            )
            _write_file(
                repo / "ci/guard_mutation/mir_step_core_dispatch_v2.toml",
                _BASE_GUARD_TOML
                + """
[[guards]]
guard_id = "step_v2_guard_with_comment"
target_file = "trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean"
description = "commented guard"
anchor = '''
  let tag := "secret_tag_exceeding_24_chars"
  -- preserve endOp boundary
  let endOp := 1
'''
replacement = "  let endOp := 0"
theorem_name = "refute_commented"
""",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "commented anchor op")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 0, rep)
            self.assertEqual(rep["errors"], [])

    def test_export_git_tree_ignores_gitattributes_export_ignore_and_subst(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            trusted_ci = Path(td) / "trusted_ci"
            state_check = (
                "from pathlib import Path\nimport sys\n"
                "root = Path(sys.argv[sys.argv.index('--repo-root') + 1] "
                "if '--repo-root' in sys.argv else "
                "sys.argv[sys.argv.index('--root') + 1])\n"
                "sys.exit(0 if (root / 'ci/state.txt').read_text() == '$Format:%H$\\n' else 1)\n"
            )
            for name in (
                "gen_stdlib_intrinsics.py",
                "check_taxonomy_lockstep.py",
                "generate_semantics_profile_card.py",
                "check_fast_manifest_hygiene.py",
            ):
                _write_file(trusted_ci / name, state_check)
            _write_file(
                trusted_ci / "audit_rustc_workarounds.py", "import sys\nsys.exit(0)\n"
            )
            _write_file(
                repo / ".gitattributes",
                "* export-ignore\nci/state.txt export-subst\n",
            )
            _write_file(repo / "ci/state.txt", "$Format:%H$\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "hostile gitattributes")
            cand_sha = _git(repo, "rev-parse", "HEAD")
            # Switch HEAD away so `check_lockstep_suite` uses archive export.
            _git(repo, "checkout", "main")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo,
                base_ref="main",
                head_ref=cand_sha,
                skip_lockstep_suite=False,
                ci_dir=trusted_ci,
            )
            self.assertEqual(rc, 0, rep)
            self.assertEqual(rep["errors"], [])

            with self.assertRaises(RuntimeError):
                with mock.patch.object(
                    mpc,
                    "_run_git_bytes",
                    return_value=subprocess.CompletedProcess(
                        ["git"], 0, b"not-a-tar-archive", b""
                    ),
                ):
                    mpc._export_git_tree(repo, cand_sha, Path(td) / "bad_out")


if __name__ == "__main__":
    unittest.main()
