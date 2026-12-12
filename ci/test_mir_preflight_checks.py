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

import contextlib
import io
import json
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
                "audit_rustc_workarounds.py",
                "check_fast_manifest_hygiene.py",
            ]):
                body = (
                    "import sys\nsys.exit(1 if "
                    + ("True" if idx == 1 else "False")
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
            self.assertEqual(len(rep["lockstep"]), 4)
            self.assertEqual(
                [e["code"] for e in rep["errors"]],
                ["lockstep_check_taxonomy_lockstep_failed"],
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

    def test_provenance_read_guards_catches_unguarded_and_allows_checked(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            bytes_path = repo / "trusted/lean/Trusted/MirSemantics/Bytes.lean"
            _write_file(
                bytes_path,
                "prelude\n"
                "noncomputable def decodeValV2 (endian : TargetEndian) :\n"
                "    MirTy -> List AllocByte -> Except FaultKind (Option Val)\n"
                "  | .unit, _ => .ok (some .unit)\n"
                "  | .box pt, bytes =>\n"
                "    match initBytes? bytes, readPtrProv? bytes with\n"
                "    | some pRaw, some prov =>\n"
                "      .ok (some (.boxPtr ⟨prov, UInt64.ofNat (decodeUInt endian pRaw), .isize⟩ none))\n"
                "    | _, _ => .ok none\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add base Bytes.lean")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # Positive: unguarded ptrRead helper + unguarded decodeValV2 arm.
            _write_file(
                bytes_path,
                "prelude\n"
                "noncomputable def decodeValV2 (endian : TargetEndian) :\n"
                "    MirTy -> List AllocByte -> Except FaultKind (Option Val)\n"
                "  | .unit, _ => .ok (some .unit)\n"
                "  | .box pt, bytes =>\n"
                "    match initBytes? bytes, readPtrProv? bytes with\n"
                "    | some pRaw, some prov =>\n"
                "      .ok (some (.boxPtr ⟨prov, UInt64.ofNat (decodeUInt endian pRaw), .isize⟩ none))\n"
                "    | _, _ => .ok none\n"
                "  | .int w s, bytes =>\n"
                "    match initBytes? bytes with\n"
                "    | none => .ok none\n"
                "    | some raw =>\n"
                "      .ok (some (.scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt endian raw)⟩))\n\n"
                "noncomputable def ptrReadScalarV2 (mem : MemoryState) (p : MemPlace) :\n"
                "    Except FaultKind (Option Val) :=\n"
                "  match readBytes mem p 4 2 with\n"
                "  | .error k => .error k\n"
                "  | .ok bytes =>\n"
                "    match initBytes? bytes with\n"
                "    | none => .ok none\n"
                "    | some raw =>\n"
                "      .ok (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (decodeUInt .little raw)⟩))\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add unguarded provenance reads")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            # Provenance audit is advisory (`warning`, non-blocking by default;
            # exits 1 under `--strict-warnings`).
            self.assertEqual(rc, 0, rep)
            self.assertEqual(rep["errors"], [])
            prov_warns = [
                w for w in rep["warnings"] if w["code"] == "unguarded_provenance_scalar_read"
            ]
            self.assertEqual(len(prov_warns), 2, rep["warnings"])
            rc_strict, _ = mpc.run_mir_preflight(
                repo_dir=repo,
                base_ref=base_sha,
                skip_lockstep_suite=True,
                strict_warnings=True,
            )
            self.assertEqual(rc_strict, 1)

            # Negative: guarding with `anyByteHasProv`, using explicit allow
            # comment, and ordinary `loadIndirectV2` callers all pass.
            _write_file(
                bytes_path,
                "prelude\n"
                "noncomputable def decodeValV2 (endian : TargetEndian) :\n"
                "    MirTy -> List AllocByte -> Except FaultKind (Option Val)\n"
                "  | .unit, _ => .ok (some .unit)\n"
                "  | .box pt, bytes =>\n"
                "    match initBytes? bytes, readPtrProv? bytes with\n"
                "    | some pRaw, some prov =>\n"
                "      .ok (some (.boxPtr ⟨prov, UInt64.ofNat (decodeUInt endian pRaw), .isize⟩ none))\n"
                "    | _, _ => .ok none\n"
                "  | .int w s, bytes =>\n"
                "    if anyByteHasProv bytes then .error .unsupported\n"
                "    else match initBytes? bytes with\n"
                "    | none => .ok none\n"
                "    | some raw =>\n"
                "      .ok (some (.scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt endian raw)⟩))\n\n"
                "-- preflight-allow: provenance-checked-by-caller\n"
                "noncomputable def ptrReadScalarV2 (mem : MemoryState) (p : MemPlace) :\n"
                "    Except FaultKind (Option Val) :=\n"
                "  match readBytes mem p 4 2 with\n"
                "  | .error k => .error k\n"
                "  | .ok bytes =>\n"
                "    match initBytes? bytes with\n"
                "    | none => .ok none\n"
                "    | some raw =>\n"
                "      .ok (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (decodeUInt .little raw)⟩))\n\n"
                "noncomputable def loadTypedScalarV2 (mem : MemoryState) (p : MemPlace) :\n"
                "    Except FaultKind (Option Val) :=\n"
                "  match loadIndirectV2 mem (.int .i32 false) p with\n"
                "  | .ok (some (.scalar sv)) => .ok (some (.scalar sv))\n"
                "  | other => other\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "--amend", "-m", "guard provenance reads")

            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 0, rep2)
            self.assertEqual(rep2["errors"], [])
            self.assertEqual(
                [
                    w
                    for w in rep2["warnings"]
                    if w["code"] == "unguarded_provenance_scalar_read"
                ],
                [],
            )

    def test_commit_msg_path_drift_and_misleading_zero_tcb_claim(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(repo / "ci/helper.py", "print('ok')\n")
            _git(repo, "add", ".")
            _git(
                repo,
                "commit",
                "-m",
                "Zero-TCB PR: add helper\n\n"
                "- trusted/audit/Header.lean: updated boundary checks\n"
                "- ci/other_script.py: added new flag\n",
            )

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = {e["code"] for e in rep["errors"]}
            self.assertIn("commit_msg_stale_trusted_path", codes)
            self.assertIn("commit_msg_stale_file_path", codes)
            self.assertIn("misleading_zero_tcb_claim", codes)

            # Negative: contextual negation/preservation prose + accurate
            # diff paths + no misleading zero-TCB claim passes.
            _git(
                repo,
                "commit",
                "--amend",
                "-m",
                "Add CI helper script\n\n"
                "Adds ci/helper.py without touching trusted/audit/Header.lean.\n"
                "- ci/helper.py: print helper output\n"
                "- ci/other_script.py: Passed on local run\n",
            )
            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 0, rep2)
            self.assertEqual(rep2["errors"], [])

            # Negative: genuine zero-TCB commit touching only `theory/`.
            _git(repo, "checkout", "-b", "theory-only", "main")
            _write_file(repo / "theory/NewLemma.lean", "theorem t : True := trivial\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "Add zero-TCB theory lemma")
            rc3, rep3 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc3, 0, rep3)
            self.assertEqual(rep3["errors"], [])

    def test_shell_for_loop_and_dockerfile_mixed_and_semicolon_traps(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            bad_sh = repo / "ci/scripts/bad_loop.sh"
            bad_dk = repo / "ci/docker/bad.Dockerfile"
            _write_file(
                bad_sh,
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "for f in a b; do\n"
                '  check_a "$f" && check_b "$f"\n'
                "done\n",
            )
            _write_file(
                bad_dk,
                "FROM ubuntu:24.04\n"
                'SHELL ["/bin/bash", "-euo", "pipefail", "-c"]\n'
                "RUN apt-get update && \\\n"
                "    curl -fsSL https://example.invalid/tool -o /usr/local/bin/tool; \\\n"
                "    chmod +x /usr/local/bin/tool\n"
                "RUN for x in 1 2; do \\\n"
                '      test_a "$x" && test_b "$x"; \\\n'
                "    done\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add shell and dockerfile traps")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            self.assertEqual(codes.count("shell_for_loop_and_errexit_trap"), 2, rep["errors"])
            self.assertEqual(
                codes.count("dockerfile_mixed_and_semicolon_errexit_trap"),
                1,
                rep["errors"],
            )

            # Negative: fixed shell loops (separate statements, `if ...; then`,
            # `|| exit 1`, `[ -z "$m" ] && continue`) and fixed Dockerfile
            # (`&&` chain + `for ...; do cmd; done && ...`) pass cleanly.
            _write_file(
                bad_sh,
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "for f in a b; do\n"
                '  [ -z "$f" ] && continue\n'
                '  check_a "$f"\n'
                '  check_b "$f"\n'
                '  if cond_a "$f" && cond_b "$f"; then\n'
                '    echo "$f"\n'
                "  fi\n"
                '  step_one "$f" && step_two "$f" || exit 1\n'
                "done\n",
            )
            _write_file(
                bad_dk,
                "FROM ubuntu:24.04\n"
                'SHELL ["/bin/bash", "-euo", "pipefail", "-c"]\n'
                "RUN apt-get update && \\\n"
                "    curl -fsSL https://example.invalid/tool -o /usr/local/bin/tool && \\\n"
                "    chmod +x /usr/local/bin/tool && \\\n"
                "    for output in packages devShells; do \\\n"
                '      nix eval "$output" >/dev/null; \\\n'
                "    done && \\\n"
                '    echo "a && b; c"\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "--amend", "-m", "fix shell and dockerfile errexit")

            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 0, rep2)
            self.assertEqual(rep2["errors"], [])

    def test_python_subprocess_untrusted_env_sanitization(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            bad_py = repo / "ci/run_archive_fixture.py"
            _write_file(
                bad_py,
                "import os\nimport subprocess\nimport sys\n\n"
                "def run_untrusted(archive_dir, fixture_script):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "check.py")], check=True)\n'
                '    subprocess.Popen(["bash", str(fixture_script)], env=os.environ.copy())\n'
                '    subprocess.check_output("echo hi", shell=True)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add unsanitized subprocess calls")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            self.assertEqual(len(env_errs), 3, rep["errors"])

            # Negative: sanitized `env=strip_actions_env(...)`, allow comment,
            # and trusted `git` subprocess without `env=` all pass cleanly.
            _write_file(
                bad_py,
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def run_safe(archive_dir, fixture_script):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "check.py")], env=env, check=True)\n'
                '    subprocess.Popen(["bash", str(fixture_script)], env=env)\n'
                "    # preflight-allow: subprocess-env\n"
                '    subprocess.check_output("echo hi", shell=True)\n'
                '    subprocess.run(["git", "status"], check=True)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "--amend", "-m", "sanitize subprocess env")

            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 0, rep2)
            self.assertEqual(rep2["errors"], [])

    def test_capture_entrypoint_size_of_and_copy_for_deref_guards(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            entry_rs = repo / "trusted/rustc-capture/src/capture/new_entry.rs"
            calls_rs = repo / "trusted/rustc-capture/src/extract/calls.rs"
            rval_rs = repo / "trusted/rustc-capture/src/extract/rvalues.rs"
            _write_file(
                entry_rs,
                "pub fn extract_crate_unchecked(items: Vec<i32>) -> Vec<i32> {\n"
                "    items.into_iter().collect()\n"
                "}\n"
                "pub fn lower_partial_guard(tcx: TyCtxt) -> Result<(), Error> {\n"
                "    if tcx.dcx().has_errors().is_some() { return Err(err()); }\n"
                "    Ok(())\n"
                "}\n",
            )
            _write_file(
                calls_rs,
                _BASE_EXTRACT_CALLS
                + "fn lower_intrinsic(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => {\n'
                "            if !ty_ir.is_sized() { return Err(\"unsized\".into()); }\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                '        _ => Err("unsupported".into()),\n'
                "    }\n"
                "}\n",
            )
            _write_file(
                rval_rs,
                "fn lower_rv(rv: &mir::Rvalue) -> Result<ir::Rvalue, String> {\n"
                "    match rv {\n"
                "        mir::Rvalue::Use(op, _) | mir::Rvalue::CopyForDeref(op) => {\n"
                "            Ok(ir::Rvalue::Use { operand: op.clone(), with_retag: false })\n"
                "        }\n"
                "        Operand::CopyForDeref(p) => {\n"
                "            Ok(ir::Rvalue::Use { operand: copy_place(p), with_retag: false })\n"
                "        }\n"
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add unguarded rustc-capture paths")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            self.assertEqual(codes.count("capture_entrypoint_missing_guards"), 2, rep["errors"])
            self.assertEqual(codes.count("size_of_lowering_missing_guards"), 1, rep["errors"])
            self.assertEqual(codes.count("copy_for_deref_collapsed_to_use"), 2, rep["errors"])

            # Negative: guarded entrypoints, full `size_of` guards, and
            # semantic `CopyForDeref` handling all pass cleanly.
            _write_file(
                entry_rs,
                "fn internal_guarded(tcx: TyCtxt) -> Result<(), Error> {\n"
                "    if tcx.dcx().has_errors().is_some() { return Err(err()); }\n"
                "    verify_sysroot_only_crates(tcx)?;\n"
                "    Ok(())\n"
                "}\n"
                "pub fn extract_crate_checked(tcx: TyCtxt) -> Result<(), Error> {\n"
                "    internal_guarded(tcx)\n"
                "}\n"
                "pub fn lower_crate_checked(tcx: TyCtxt) -> Result<(), Error> {\n"
                "    if tcx.dcx().has_errors().is_some() { return Err(err()); }\n"
                "    verify_sysroot_only_crates(tcx)?;\n"
                "    Ok(())\n"
                "}\n"
                "pub(crate) fn extract_internal_helper() {}\n",
            )
            _write_file(
                calls_rs,
                _BASE_EXTRACT_CALLS
                + "fn lower_intrinsic(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                return Err("unsupported".into());\n'
                "            }\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                '        "core::mem::size_of_val" => Ok(ir::CoreCallOp::MemSizeOfVal { pointee: ty_ir.clone() }),\n'
                '        _ => Err("unsupported".into()),\n'
                "    }\n"
                "}\n",
            )
            _write_file(
                rval_rs,
                "fn lower_rv(rv: &mir::Rvalue) -> Result<ir::Rvalue, String> {\n"
                "    match rv {\n"
                "        mir::Rvalue::CopyForDeref(p) => {\n"
                "            Ok(ir::Rvalue::CopyForDeref(place(p)?))\n"
                "        }\n"
                "        mir::Rvalue::Use(op, _) => {\n"
                "            Ok(ir::Rvalue::Use { operand: op.clone(), with_retag: false })\n"
                "        }\n"
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "--amend", "-m", "fix rustc-capture guards")

            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 0, rep2)
            self.assertEqual(rep2["errors"], [])

    def test_v2_catchers_adversarial_edge_cases(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            # (1) Comment mentioning `anyByteHasProv` must not bypass guard.
            _write_file(
                repo / "trusted/lean/Trusted/MirSemantics/ExtraRead.lean",
                "prelude\n"
                "noncomputable def ptrReadSneaky (mem : MemoryState) (p : MemPlace) :\n"
                "    Except FaultKind (Option Val) :=\n"
                "  -- anyByteHasProv is mentioned only in a comment\n"
                "  match readBytes mem p 4 2 with\n"
                "  | .error k => .error k\n"
                "  | .ok bytes =>\n"
                "    match initBytes? bytes with\n"
                "    | none => .ok none\n"
                "    | some raw => .ok (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (decodeUInt .little raw)⟩))\n",
            )
            # (2) Nested Python function emits exactly 1 error (no duplicate).
            _write_file(
                repo / "ci/nested_runner.py",
                "import subprocess\nimport sys\n\n"
                "def outer(archive_dir):\n"
                "    def inner():\n"
                '        subprocess.run([sys.executable, str(archive_dir / "run.py")])\n'
                "    inner()\n",
            )
            # (3) Multiline `&& \` with `|| exit 1` in `for` loop is allowed.
            _write_file(
                repo / "ci/scripts/multiline_guard.sh",
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "for x in a b; do\n"
                '  step_one "$x" && \\\n'
                '    step_two "$x" || exit 1\n'
                "done\n",
            )
            # (4) Trailing comma-free match arm collapsing CopyForDeref -> Use.
            _write_file(
                repo / "trusted/rustc-capture/src/extract/rvalues_edge.rs",
                "fn lower_last(rv: &mir::Rvalue) -> ir::Rvalue {\n"
                "    match rv {\n"
                "        mir::Rvalue::CopyForDeref(p) => ir::Rvalue::Use(copy_place(p))\n"
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            # (5) Quoted `"zero-TCB"` refactor claim in commit msg must fail.
            _git(
                repo,
                "commit",
                "-m",
                'Perform a "zero-TCB" refactor of helpers',
            )

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            warn_codes = [w["code"] for w in rep["warnings"]]
            self.assertEqual(warn_codes.count("unguarded_provenance_scalar_read"), 1, rep["warnings"])
            self.assertEqual(codes.count("subprocess_untrusted_unsanitized_env"), 1, rep["errors"])
            self.assertEqual(codes.count("copy_for_deref_collapsed_to_use"), 1, rep["errors"])
            self.assertEqual(codes.count("misleading_zero_tcb_claim"), 1, rep["errors"])
            self.assertEqual(codes.count("shell_for_loop_and_errexit_trap"), 0, rep["errors"])

    def test_provenance_arm_isolation_and_commit_msg_period_and_git_fail_closed(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            bytes_path = repo / "trusted/lean/Trusted/MirSemantics/Bytes.lean"
            _write_file(bytes_path, "prelude\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "empty bytes")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # (1) Guarded first arm + allow comment in short arm must not
            # exempt subsequent unguarded arms; (2) single-equation `def ... :=`
            # with `match initBytes?` at `decl_indent + 2` must still fail.
            _write_file(
                bytes_path,
                "prelude\n"
                "noncomputable def decodeValV2 (endian : TargetEndian) :\n"
                "    MirTy -> List AllocByte -> Except FaultKind (Option Val)\n"
                "  | .bool, bytes =>\n"
                "    if anyByteHasProv bytes then .error .unsupported\n"
                "    else match initBytes? bytes with\n"
                "    | none => .ok none\n"
                "    | some [b] => .ok (some (.bool (b != 0)))\n"
                "    | some _ => .error .unsupported\n"
                "  -- preflight-allow: provenance-checked-by-caller\n"
                "  | .unit, _ => .ok (some .unit)\n"
                "  | .int w s, bytes =>\n"
                "    match initBytes? bytes with\n"
                "    | none => .ok none\n"
                "    | some raw =>\n"
                "      .ok (some (.scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt endian raw)⟩))\n\n"
                "noncomputable def ptrReadSingleEq (bytes : List AllocByte) :\n"
                "    Except FaultKind (Option Val) :=\n"
                "  match initBytes? bytes with\n"
                "  | none => .ok none\n"
                "  | some raw =>\n"
                "    .ok (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (decodeUInt .little raw)⟩))\n",
            )
            _git(repo, "add", ".")
            # Sentence-final period after `trusted/audit/Header.lean.` matches.
            _git(
                repo,
                "commit",
                "-m",
                "Updated trusted/audit/Header.lean.\n",
            )

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            warn_codes = [w["code"] for w in rep["warnings"]]
            self.assertEqual(
                warn_codes.count("unguarded_provenance_scalar_read"),
                2,
                rep["warnings"],
            )
            self.assertEqual(
                codes.count("commit_msg_stale_trusted_path"), 1, rep["errors"]
            )

            # Fail-closed `git log` error raises `RuntimeError`.
            with self.assertRaises(RuntimeError):
                with mock.patch.object(
                    mpc,
                    "_run_git",
                    return_value=subprocess.CompletedProcess(
                        ["git"], 128, "", "fatal: bad rev"
                    ),
                ):
                    mpc.check_commit_msg_path_drift(
                        repo, base_sha, "HEAD", set(), working_tree=False
                    )

    def test_shell_heredocs_dockerfile_stages_and_python_env_variants(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            # (1) Shell heredoc with Python `for`/`if`/`don't`, `$'...'`,
            # `echo checking for "$x"`, and multiline `|| exit 1` + real trap.
            _write_file(
                repo / "ci/scripts/heredoc_trap.sh",
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "python3 - <<'PYEOF'\n"
                "for item in [1, 2]:\n"
                "    if item == 1:\n"
                "        print(\"don't break shell parser\")\n"
                "PYEOF\n"
                "msg=$'it\\'s fine'\n"
                'grep -q "fine" <<< "$msg"\n'
                'echo checking for "$msg"\n'
                "for ok_item in a b; do\n"
                '  step_one "$ok_item" && \\\n'
                '    step_two "$ok_item" \\\n'
                "    || exit 1\n"
                "done\n"
                "for bad_item in a b; do\n"
                '  fail_a "$bad_item" && fail_b "$bad_item"\n'
                "done\n",
            )
            # (2) Dockerfile comment inside RUN continuation, `elif` stack,
            # `|| exit 1` guard, and multi-stage `FROM` + `-o pipefail` reset.
            _write_file(
                repo / "ci/docker/edge.Dockerfile",
                "FROM ubuntu:24.04 AS stage1\n"
                'SHELL ["/bin/bash", "-euo", "pipefail", "-c"]\n'
                "RUN apt-get update && \\\n"
                "    # comment line without trailing backslash\n"
                "    curl -fsSL https://example.invalid/a -o /tmp/a; \\\n"
                "    chmod +x /tmp/a\n"
                "RUN cmd1 && if true; then echo a; elif false; then echo b; fi; cmd2\n"
                "RUN step1 && step2 || exit 1; echo after_guarded\n"
                "FROM ubuntu:24.04 AS stage2\n"
                'SHELL ["/bin/bash", "-o", "pipefail", "-c"]\n'
                "RUN cmd_a && cmd_b; cmd_c\n",
            )
            # (3) Multiline/annotated/module/closure `cmd` and dict-unpack /
            # bitor / `dict(os.environ, ...)` / fake-comment `env`.
            _write_file(
                repo / "ci/py_env_edges.py",
                "import os\nimport subprocess\nimport sys\n\n"
                "mod_cmd: list[str] = [\n"
                "    sys.executable,\n"
                '    "archive/check.py",\n'
                "]\n"
                'mod_env = {**os.environ, "EXTRA": "1"}\n'
                "subprocess.run(mod_cmd, env=mod_env)\n\n"
                "def outer(archive_dir):\n"
                "    # strip_actions_env in comment must not sanitize\n"
                "    outer_cmd = [\n"
                "        sys.executable,\n"
                '        str(archive_dir / "run.py"),\n'
                "    ]\n"
                "    outer_env = os.environ.copy()\n"
                '    outer_env.pop("RUSTFLAGS", None)\n'
                "    def inner():\n"
                "        subprocess.run(outer_cmd, env=outer_env)\n"
                '        subprocess.run(outer_cmd, env=os.environ | {"K": "V"})\n'
                '        subprocess.run(outer_cmd, env=dict(os.environ, K="V"))\n'
                "    inner()\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "exercise shell dockerfile python edges")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            self.assertEqual(
                codes.count("shell_for_loop_and_errexit_trap"), 1, rep["errors"]
            )
            self.assertEqual(
                codes.count("dockerfile_mixed_and_semicolon_errexit_trap"),
                2,
                rep["errors"],
            )
            self.assertEqual(
                codes.count("subprocess_untrusted_unsanitized_env"),
                4,
                rep["errors"],
            )

    def test_capture_delegated_regression_array_param_and_multiline_patterns(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            entry_rs = repo / "trusted/rustc-capture/src/capture/existing.rs"
            _write_file(
                entry_rs,
                "fn guarded_helper(tcx: TyCtxt) -> Result<(), Error> {\n"
                "    if tcx.dcx().has_errors().is_some() { return Err(err()); }\n"
                "    verify_sysroot_only_crates(tcx)?;\n"
                "    Ok(())\n"
                "}\n"
                "pub fn extract_delegated(tcx: TyCtxt) -> Result<(), Error> {\n"
                "    guarded_helper(tcx)\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add guarded delegated entrypoint")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # (1) Strip delegated guard from existing `pub fn`;
            # (2) `[u8; 32]` array param in guarded `pub fn` must pass;
            # (3) `if path == "core::mem::size_of"` must not bleed into next fn;
            # (4) `rustfmt`-wrapped multiline `Use(...) | CopyForDeref(p) =>`;
            # (5) `#[cfg(test)] mod tests` must not false-positive.
            _write_file(
                entry_rs,
                "fn guarded_helper(tcx: TyCtxt) -> Result<(), Error> {\n"
                "    if tcx.dcx().has_errors().is_some() { return Err(err()); }\n"
                "    verify_sysroot_only_crates(tcx)?;\n"
                "    Ok(())\n"
                "}\n"
                "pub fn extract_delegated(_tcx: TyCtxt) -> Result<(), Error> {\n"
                "    Ok(())\n"
                "}\n"
                "pub fn extract_with_digest(\n"
                "    _digest: [u8; 32],\n"
                "    tcx: TyCtxt,\n"
                ") -> Result<(), Error> {\n"
                "    guarded_helper(tcx)\n"
                "}\n"
                "fn lower_if_size_of(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                '    if path == "core::mem::size_of" {\n'
                "        return Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() });\n"
                "    }\n"
                '    Err("nope".into())\n'
                "}\n"
                "fn unrelated_later_fn(ty_ir: &Ty) -> bool {\n"
                "    ty_ir.is_sized() && ty_ir.is_supported_v2_local()\n"
                "}\n"
                "fn lower_multiline_pat(rv: &mir::Rvalue) -> ir::Rvalue {\n"
                "    match rv {\n"
                "        mir::Rvalue::Use(\n"
                "            op,\n"
                "            _,\n"
                "        )\n"
                "        | mir::Rvalue::CopyForDeref(op) => {\n"
                "            ir::Rvalue::CopyForDeref(op.clone())\n"
                "        }\n"
                "    }\n"
                "}\n"
                "#[cfg(test)]\n"
                "mod tests {\n"
                "    pub fn extract_test_only() {}\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "exercise rust capture edge regressions")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            self.assertEqual(
                codes.count("capture_entrypoint_missing_guards"), 1, rep["errors"]
            )
            self.assertEqual(
                codes.count("size_of_lowering_missing_guards"), 1, rep["errors"]
            )
            self.assertEqual(
                codes.count("copy_for_deref_collapsed_to_use"), 1, rep["errors"]
            )

    def test_arm_allow_scoping_struct_patterns_and_arith_shift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            # (1) Unguarded arm 0 + allow comment directly above arm 1:
            # arm 0 must fail and arm 1 must pass.
            bytes_path = repo / "trusted/lean/Trusted/MirSemantics/ArmAllow.lean"
            _write_file(
                bytes_path,
                "prelude\n"
                "noncomputable def decodeValArmAllow (endian : TargetEndian) :\n"
                "    MirTy -> List AllocByte -> Except FaultKind (Option Val)\n"
                "  | .int w s, bytes =>\n"
                "    match initBytes? bytes with\n"
                "    | none => .ok none\n"
                "    | some raw =>\n"
                "      .ok (some (.scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt endian raw)⟩))\n"
                "  -- preflight-allow: provenance-checked-by-caller\n"
                "  | .nonZero w s, bytes =>\n"
                "    match initBytes? bytes with\n"
                "    | none => .ok none\n"
                "    | some raw =>\n"
                "      .ok (some (.scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt endian raw)⟩))\n",
            )
            # (2) Rust struct-pattern match arms `{ .. } =>` for `SizeOf`
            # (guarded, passes) and `CopyForDeref { place: op }` (fails).
            _write_file(
                repo / "trusted/rustc-capture/src/extract/struct_pats.rs",
                "fn lower_null_op(op: &NullOp, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    match op {\n"
                "        NullOp::SizeOf { .. } =>\n"
                "        {\n"
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                return Err("bad".into());\n'
                "            }\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                "    }\n"
                "}\n"
                "fn lower_struct_deref(rv: &mir::Rvalue) -> Result<ir::Rvalue, String> {\n"
                "    match rv {\n"
                "        mir::Rvalue::Use(op, _)\n"
                "        | mir::Rvalue::CopyForDeref { place: op } =>\n"
                "        Ok(ir::Rvalue::Use { operand: op.clone(), with_retag: false }),\n"
                "    }\n"
                "}\n",
            )
            # (3) Bash `$((1 << 2))` must not trigger fake heredoc parsing.
            _write_file(
                repo / "ci/scripts/arith_shift.sh",
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "val=$((1 << 2))\n"
                "for x in a b; do\n"
                '  step_a "$x" && step_b "$x"\n'
                "done\n",
            )
            # (4) Dockerfile `#` comment before `|| exit 1` in `for` loop.
            _write_file(
                repo / "ci/docker/comment_guard.Dockerfile",
                "FROM ubuntu:24.04\n"
                'SHELL ["/bin/bash", "-euo", "pipefail", "-c"]\n'
                "RUN for x in a b; do \\\n"
                '      step_a "$x" && \\\n'
                '      step_b "$x" \\\n'
                "      # explicit failure guard on next line\n"
                "      || exit 1; \\\n"
                "    done\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "exercise arm allow and arith shift edge cases")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            prov_warns = [
                w
                for w in rep["warnings"]
                if w["code"] == "unguarded_provenance_scalar_read"
            ]
            self.assertEqual(len(prov_warns), 1, rep["warnings"])
            self.assertEqual(prov_warns[0]["line"], 4, prov_warns)
            codes = [e["code"] for e in rep["errors"]]
            self.assertEqual(
                codes.count("size_of_lowering_missing_guards"), 0, rep["errors"]
            )
            self.assertEqual(
                codes.count("copy_for_deref_collapsed_to_use"), 1, rep["errors"]
            )
            self.assertEqual(
                codes.count("shell_for_loop_and_errexit_trap"), 1, rep["errors"]
            )
            self.assertEqual(
                codes.count("dockerfile_mixed_and_semicolon_errexit_trap"),
                0,
                rep["errors"],
            )

    def test_commit_msg_contextual_citations_and_bullet_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(repo / "ci/gen_models.py", "print('ok')\n")
            _git(repo, "add", ".")
            # Contextual `trusted/` citations, component-level `zero-TCB`
            # wording, and `Verification:` script receipts must emit 0 errors.
            _git(
                repo,
                "commit",
                "-m",
                "Add zero-TCB Anneal.Stdlib models and Hints.lean lowering\n\n"
                "Verify toolchain hashes (against `trusted/lean/foundation-lock.json`)\n"
                "and track pre-existing debt for the follow-up CI wiring PR:\n"
                "`trusted/audit/TrustedBoundary.lean`. Implement zero-TCB\n"
                "`Hints.lean` lowering in `ci/gen_models.py`.\n\n"
                "Verification:\n"
                "- `ci/prebuild_bundled_oleans.py`: Prebuilt 141 entries cleanly.\n",
            )
            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 0, rep)
            self.assertEqual(rep["errors"], [])

            # Multi-bullet paragraph must not bleed negation across bullets,
            # `verified` after a path must not negate, and whole-PR
            # `0 TCB files` claims must error.
            _git(
                repo,
                "commit",
                "--amend",
                "-m",
                "This PR is zero-TCB (0 TCB files)\n\n"
                "- without touching ci/other.py\n"
                "- Updated trusted/audit/Header.lean and verified cleanly\n"
                "- trusted/audit/Second.lean: updated and verified\n",
            )
            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 1, rep2)
            codes = [e["code"] for e in rep2["errors"]]
            self.assertEqual(
                codes.count("commit_msg_stale_trusted_path"), 2, rep2["errors"]
            )
            self.assertEqual(
                codes.count("misleading_zero_tcb_claim"), 1, rep2["errors"]
            )

    def test_lean_col0_arm_splitting_allow_fence_and_guard_deletion(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            bytes_path = repo / "trusted/lean/Trusted/MirSemantics/Col0.lean"
            # Column-0 multi-equation `def` with 2-space-indented nested match
            # arms: unguarded arm must warn, guarded arm must stay clean, and
            # allow-comment on a preceding one-line `def` must NOT exempt the
            # following `def`.
            _write_file(
                bytes_path,
                "prelude\n"
                "-- preflight-allow: provenance-checked-by-caller\n"
                "noncomputable def helperOk : Nat := 1\n"
                "noncomputable def ptrReadNext (bytes : List AllocByte) :\n"
                "    Except FaultKind (Option Val) :=\n"
                "  match initBytes? bytes with\n"
                "  | none => .ok none\n"
                "  | some raw => .ok (some (.scalar ⟨.i32, false, BitVec.ofNat 128 (decodeUInt .little raw)⟩))\n\n"
                "noncomputable def decodeValCol0 (endian : TargetEndian) :\n"
                "    MirTy -> List AllocByte -> Except FaultKind (Option Val)\n"
                "| .int w s, bytes =>\n"
                "  match initBytes? bytes with\n"
                "  | none => .ok none\n"
                "  | some raw =>\n"
                "    .ok (some (.scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt endian raw)⟩))\n"
                "| .bool, bytes =>\n"
                "  if anyByteHasProv bytes then .error .unsupported\n"
                "  else match initBytes? bytes with\n"
                "  | none => .ok none\n"
                "  | some raw =>\n"
                "    .ok (some (.scalar ⟨.i8, false, BitVec.ofNat 128 (decodeUInt endian raw)⟩))\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add col0 lean defs")
            base_sha = _git(repo, "rev-parse", "HEAD")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 0, rep)
            self.assertEqual(rep["errors"], [])
            prov_warns = [
                w
                for w in rep["warnings"]
                if w["code"] == "unguarded_provenance_scalar_read"
            ]
            # Expect 2 warnings: `ptrReadNext` (allow fence!) and `.int` arm
            # of `decodeValCol0`, while `.bool` arm stays clean.
            self.assertEqual(len(prov_warns), 2, rep["warnings"])
            self.assertTrue(
                any("ptrReadNext" in w["message"] for w in prov_warns),
                prov_warns,
            )
            self.assertTrue(
                any("decodeValCol0" in w["message"] for w in prov_warns),
                prov_warns,
            )

            # Pure-line deletion of `if anyByteHasProv bytes ...` on `.bool`
            # arm (zero `+` lines!) must also trigger the advisory warning.
            _write_file(
                bytes_path,
                bytes_path.read_text().replace(
                    "  if anyByteHasProv bytes then .error .unsupported\n", ""
                ),
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "delete provenance guard line")
            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 0, rep2)
            prov_warns2 = [
                w
                for w in rep2["warnings"]
                if w["code"] == "unguarded_provenance_scalar_read"
            ]
            self.assertEqual(len(prov_warns2), 1, rep2["warnings"])

    def test_shell_and_dockerfile_case_esac_handling(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            # `case` patterns named `if|for)` and `done)` inside a `for` loop
            # must not corrupt stack state, and `;;` must terminate `&&`
            # lookahead so `|| exit 1` in a later arm cannot excuse an earlier
            # unguarded `&&`.
            _write_file(
                repo / "ci/scripts/case_in_for.sh",
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "for x in a b; do\n"
                '  case "$x" in\n'
                "    if|for)\n"
                '      arm_a "$x" && arm_b "$x"\n'
                "      ;;\n"
                "    done)\n"
                '      other_a "$x" && other_b "$x" || exit 1\n'
                "      ;;\n"
                "  esac\n"
                '  after_a "$x" && after_b "$x"\n'
                "done\n",
            )
            # Dockerfile `RUN` with `case ... esac` (`if|for)` and `done)`)
            # inside a `for` loop must NOT false-positive on `;` inside arms
            # and MUST still catch a mixed `&& ...;` after `done`.
            _write_file(
                repo / "ci/docker/case_run.Dockerfile",
                "FROM ubuntu:24.04\n"
                'SHELL ["/bin/bash", "-euo", "pipefail", "-c"]\n'
                "RUN for x in a b; do \\\n"
                '      case "$x" in \\\n'
                "        if|for) echo 1; echo 2 ;; \\\n"
                "        done) echo 3 ;; \\\n"
                "      esac; \\\n"
                "    done && echo ok\n"
                "RUN for x in a b; do \\\n"
                '      case "$x" in \\\n'
                "        if|for) step1 && step2; step3 ;; \\\n"
                "        done) echo 4 ;; \\\n"
                "      esac; \\\n"
                "    done && cmd_a; cmd_b\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test case esac in shell and dockerfile")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            # Expect 2 traps in case_in_for.sh (`arm_a && arm_b` and
            # `after_a && after_b`) plus 1 in case_run.Dockerfile.
            self.assertEqual(
                codes.count("shell_for_loop_and_errexit_trap"), 3, rep["errors"]
            )
            # 2 mixed `&& ...;` traps in second RUN (`step1 && step2; step3`
            # and `done && cmd_a; cmd_b`), 0 in first RUN.
            self.assertEqual(
                codes.count("dockerfile_mixed_and_semicolon_errexit_trap"),
                2,
                rep["errors"],
            )

    def test_python_subprocess_branch_join_and_call_variants(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "ci/branch_env.py",
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def bad_if(archive_dir, cond):\n"
                "    env = os.environ.copy()\n"
                "    if cond:\n"
                "        env = strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "a.py")], env=env)\n\n'
                "def bad_try(archive_dir):\n"
                "    env = os.environ.copy()\n"
                "    try:\n"
                "        env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    except Exception:\n"
                "        pass\n"
                '    subprocess.call([sys.executable, str(archive_dir / "b.py")], env=env)\n\n'
                "def bad_check_call(archive_dir):\n"
                '    subprocess.check_call([sys.executable, str(archive_dir / "c.py")])\n\n'
                "def good_both_branches(archive_dir, cond):\n"
                "    if cond:\n"
                "        env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    else:\n"
                "        env = strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.check_call([sys.executable, str(archive_dir / "d.py")], env=env)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test conditional env sanitization")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            # Must flag `bad_if`, `bad_try` (`call`), and `bad_check_call`,
            # while allowing `good_both_branches`.
            self.assertEqual(len(env_errs), 3, rep["errors"])

    def test_capture_helper_regression_pure_deletions_and_cfg_test(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            entry_rs = repo / "trusted/rustc-capture/src/capture/delegated.rs"
            _write_file(
                entry_rs,
                "fn guarded_helper(tcx: TyCtxt) -> Result<(), Error> {\n"
                "    if tcx.dcx().has_errors().is_some() { return Err(err()); }\n"
                "    verify_sysroot_only_crates(tcx)?;\n"
                "    Ok(())\n"
                "}\n"
                "pub fn extract_via_helper(tcx: TyCtxt) -> Result<(), Error> {\n"
                "    guarded_helper(tcx)\n"
                "}\n"
                "fn lower_sz(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => {\n'
                "            if !ty_ir.is_sized() { return Err(\"u\".into()); }\n"
                "            if !ty_ir.is_supported_v2_local() { return Err(\"v\".into()); }\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                '        _ => Err("unsupported".into()),\n'
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add guarded helper and size_of")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # Pure-line deletions ONLY (zero `+` lines!): delete
            # `verify_sysroot_only_crates` from `guarded_helper` (without
            # touching `pub fn extract_via_helper`) AND delete `is_sized` from
            # `lower_sz`.
            _write_file(
                entry_rs,
                entry_rs.read_text()
                .replace("    verify_sysroot_only_crates(tcx)?;\n", "")
                .replace(
                    "            if !ty_ir.is_sized() { return Err(\"u\".into()); }\n",
                    "",
                ),
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "pure-delete guards in helper and size_of")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            self.assertEqual(
                codes.count("capture_entrypoint_missing_guards"),
                1,
                rep["errors"],
            )
            self.assertEqual(
                codes.count("size_of_lowering_missing_guards"),
                1,
                rep["errors"],
            )

            # `#[cfg(test)]` multiline fn with `[u8; 32]` array param
            # before `{` must be ignored as test code (0 errors).
            _git(repo, "checkout", "-b", "cfg-test-array", base_sha)
            _write_file(
                entry_rs,
                entry_rs.read_text()
                + "\n#[cfg(test)]\n"
                "pub fn extract_test_with_array(\n"
                "    _buf: [u8; 32],\n"
                ") {\n"
                "    let _ = _buf;\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add cfg(test) fn with array param")
            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 0, rep2)
            self.assertEqual(rep2["errors"], [])

    def test_cross_checker_allow_deletions_cfg_test_collisions_and_cmdsub(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            # (1) Real `Bytes.lean` `decodeValV2` layout: arm 0 at indent 2,
            # subsequent arms at indent 4; editing `.array` must stay clean
            # while unguarded `.nonZero` still warns even when another arm
            # checks `anyByteHasProv`.
            bytes_path = repo / "trusted/lean/Trusted/MirSemantics/BytesShift.lean"
            _write_file(
                bytes_path,
                "mutual\n"
                "  noncomputable def decodeValV2 (endian : TargetEndian) :\n"
                "      MirTy -> List AllocByte -> Except FaultKind (Option Val)\n"
                "  | .rawPtr _ .str, _ => .error .unsupported\n"
                "    | .bool, bytes =>\n"
                "      if anyByteHasProv bytes then .error .unsupported\n"
                "      else match initBytes? bytes with\n"
                "      | none => .ok none\n"
                "      | some [b] => .ok (some (.bool (b != 0)))\n"
                "      | some _ => .error .unsupported\n"
                "    | .array elem len, bytes => .ok none\n"
                "    -- preflight-allow: provenance-checked-by-caller\n"
                "    | .nonZero w s, bytes =>\n"
                "      match initBytes? bytes with\n"
                "      | none => .ok none\n"
                "      | some raw => .ok (some (.scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt endian raw)⟩))\n"
                "end\n",
            )
            # (2) Base files for allow-comment pure deletions, untouched-call
            # env regressions, and `#[cfg(test)]` name collisions.
            entry_rs = repo / "trusted/rustc-capture/src/capture/capture_edges.rs"
            _write_file(
                entry_rs,
                "#[cfg(test)]\n"
                "mod tests {\n"
                "    pub fn extract_collision() {}\n"
                "    fn shared_helper(tcx: TyCtxt) -> Result<(), Error> {\n"
                "        if tcx.dcx().has_errors().is_some() { return Err(err()); }\n"
                "        verify_sysroot_only_crates(tcx)?;\n"
                "        Ok(())\n"
                "    }\n"
                "}\n"
                "// preflight-allow: entrypoint-guarded-by-caller\n"
                "pub fn extract_allowed_only() {}\n"
                "fn lower_ops(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                return Err("u".into());\n'
                "            }\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                '        _ => Err("unsupported".into()),\n'
                "    }\n"
                "}\n",
            )
            py_path = repo / "ci/env_edges.py"
            _write_file(
                py_path,
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "OUTER_ENV = os.environ.copy()\n\n"
                "def run_existing(archive_dir):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "a.py")], env=env)\n\n'
                "def run_allowed(archive_dir):\n"
                "    # preflight-allow: subprocess-env\n"
                '    subprocess.run([sys.executable, str(archive_dir / "b.py")])\n',
            )
            sh_path = repo / "ci/scripts/cmdsub_edges.sh"
            _write_file(
                sh_path,
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "# preflight-allow: shell-errexit\n"
                "for x in a b; do\n"
                '  pre_a "$x" && pre_b "$x"\n'
                "done\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base fixtures for cross-checker edge cases")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # Edit only `.array` arm: must emit 0 provenance warnings.
            _write_file(
                bytes_path,
                bytes_path.read_text().replace(
                    "    | .array elem len, bytes => .ok none\n",
                    "    | .array elem len, bytes => .error .unsupported\n",
                ),
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "edit safe array arm only")
            rc_safe, rep_safe = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc_safe, 0, rep_safe)
            self.assertEqual(
                [
                    w
                    for w in rep_safe["warnings"]
                    if w["code"] == "unguarded_provenance_scalar_read"
                ],
                [],
                rep_safe["warnings"],
            )

            # Exercise allow deletions, cfg(test) collisions, and cmdsub.
            _write_file(
                bytes_path,
                bytes_path.read_text().replace(
                    "    -- preflight-allow: provenance-checked-by-caller\n", ""
                ),
            )
            _write_file(
                entry_rs,
                "#[cfg(test)]\n"
                "mod tests {\n"
                "    pub fn extract_collision() {}\n"
                "    fn shared_helper(tcx: TyCtxt) -> Result<(), Error> {\n"
                "        if tcx.dcx().has_errors().is_some() { return Err(err()); }\n"
                "        verify_sysroot_only_crates(tcx)?;\n"
                "        Ok(())\n"
                "    }\n"
                "}\n"
                "pub fn extract_allowed_only() {}\n"
                "pub fn extract_collision() {}\n"
                "fn shared_helper(_tcx: TyCtxt) -> Result<(), Error> { Ok(()) }\n"
                "pub fn extract_uses_unguarded(tcx: TyCtxt) -> Result<(), Error> {\n"
                "    shared_helper(tcx)\n"
                "}\n"
                "fn lower_ops(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                return Err("u".into());\n'
                "            }\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                '        "core::intrinsics::size_of" => {\n'
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                '        _ => Err("unsupported".into()),\n'
                "    }\n"
                "}\n"
                "fn lower_multiline_if(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    if ty_ir.is_sized() && ty_ir.is_supported_v2_local()\n"
                '        && path == "core::mem::size_of"\n'
                "    {\n"
                "        return Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() });\n"
                "    }\n"
                '    Err("no".into())\n'
                "}\n"
                "fn lower_struct_or(rv: &mir::Rvalue) -> ir::Rvalue {\n"
                "    match rv {\n"
                "        mir::Rvalue::Use {\n"
                "            operand: op,\n"
                "        }\n"
                "        | mir::Rvalue::CopyForDeref(op) => ir::Rvalue::CopyForDeref(op.clone()),\n"
                "    }\n"
                "}\n",
            )
            _write_file(
                py_path,
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "OUTER_ENV = os.environ.copy()\n\n"
                "def run_existing(archive_dir):\n"
                "    env = os.environ.copy()\n"
                '    subprocess.run([sys.executable, str(archive_dir / "a.py")], env=env)\n\n'
                "def run_allowed(archive_dir):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "b.py")])\n\n'
                "def run_self_reassign(archive_dir):\n"
                "    env = os.environ.copy()\n"
                '    env = {**env, "K": "V"}\n'
                '    subprocess.run([sys.executable, str(archive_dir / "c.py")], env=env)\n\n'
                "def run_missing_oidc(archive_dir):\n"
                "    env = strip_actions_env(os.environ)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "d.py")], env=env)\n\n'
                "def run_param_shadow(archive_dir, OUTER_ENV):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "e.py")], env=OUTER_ENV)\n',
            )
            _write_file(
                sh_path,
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "for x in a b; do\n"
                '  pre_a "$x" && pre_b "$x"\n'
                '  msg="$(echo "foo && bar")"\n'
                '  y="$(sed "s/\'//g" "$x")"\n'
                '  real_a "$y" && real_b "$msg"\n'
                "done\n",
            )
            _write_file(
                repo / "ci/docker/mount_run.Dockerfile",
                "FROM ubuntu:24.04\n"
                'SHELL ["/bin/bash", "-euo", "pipefail", "-c"]\n'
                "RUN --mount=type=cache,target=/tmp for x in a b; do \\\n"
                '      m_a "$x" && m_b "$x"; \\\n'
                "    done\n",
            )
            _git(repo, "add", ".")
            _git(
                repo,
                "commit",
                "--amend",
                "-m",
                "Refactor helper from foo.py. Updated trusted/audit/Header.lean to match.\n",
            )

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            warn_codes = [w["code"] for w in rep["warnings"]]
            # Deleting `-- preflight-allow:` above `.nonZero` warns on it.
            self.assertEqual(
                warn_codes.count("unguarded_provenance_scalar_read"),
                1,
                rep["warnings"],
            )
            # Cross-sentence `from` must not mask stale `Updated trusted/...`.
            self.assertEqual(
                codes.count("commit_msg_stale_trusted_path"), 1, rep["errors"]
            )
            # 3 entrypoint errors: lost allow + 2 `#[cfg(test)]` collisions.
            self.assertEqual(
                codes.count("capture_entrypoint_missing_guards"), 3, rep["errors"]
            )
            # 1 `size_of` error (`intrinsics::size_of`, NOT multiline `if`).
            self.assertEqual(
                codes.count("size_of_lowering_missing_guards"), 1, rep["errors"]
            )
            # 1 `CopyForDeref` error (struct `Use { ... } | CopyForDeref`).
            self.assertEqual(
                codes.count("copy_for_deref_collapsed_to_use"), 1, rep["errors"]
            )
            # 4 env errors: regressed `env`, deleted allow, self-reassign,
            # missing `include_oidc=True` (NOT `run_param_shadow`).
            self.assertEqual(
                codes.count("subprocess_untrusted_unsanitized_env"),
                4,
                rep["errors"],
            )
            # 3 shell traps: deleted allow (`pre_a && pre_b`), post-`sed`
            # (`real_a && real_b`), BuildKit `RUN --mount=...` (`m_a && m_b`),
            # and 0 FP on `msg="$(echo "foo && bar")"`.
            self.assertEqual(
                codes.count("shell_for_loop_and_errexit_trap"), 3, rep["errors"]
            )

    def test_mem_size_of_arm_scoping_and_optional_none_env_narrowing(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            calls_rs = repo / "trusted/rustc-capture/src/extract/size_of_arms.rs"
            # (1) Properly guarded non-`core::mem::size_of` arm followed by
            # `_ => ...` must pass (0 errors), while an unguarded last arm with
            # a `let` statement before `MemSizeOf` must fail (1 error).
            _write_file(
                calls_rs,
                "fn lower_guarded_intrinsic(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::intrinsics::size_of" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                return Err("u".into());\n'
                "            }\n"
                "            let cloned = ty_ir.clone();\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: cloned })\n"
                "        }\n"
                '        _ => Err("unsupported".into()),\n'
                "    }\n"
                "}\n"
                "fn lower_unguarded_last_arm(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                return Err("u".into());\n'
                "            }\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                '        "core::intrinsics::size_of" => {\n'
                "            let cloned = ty_ir.clone();\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: cloned })\n"
                "        }\n"
                "    }\n"
                "}\n",
            )
            # (2) Optional `env=None` narrowed by `if env is None:` passes;
            # unguarded `env=None` and unrelated `if cond:` still fail.
            _write_file(
                repo / "ci/opt_env.py",
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def run_optional_safe(archive_dir, env=None):\n"
                "    if env is None:\n"
                "        env = strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok.py")], env=env)\n\n'
                "def run_none_direct(archive_dir, env=None):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "bad1.py")], env=env)\n\n'
                "def run_none_unrelated(archive_dir, cond, env=None):\n"
                "    if cond:\n"
                "        env = strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "bad2.py")], env=env)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "exercise mem_size_of arms and env=None")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            self.assertEqual(
                codes.count("size_of_lowering_missing_guards"), 1, rep["errors"]
            )
            self.assertEqual(
                codes.count("subprocess_untrusted_unsanitized_env"),
                2,
                rep["errors"],
            )

    def test_rust_multiline_if_let_and_braceless_mem_size_of_scoping(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            calls_rs = repo / "trusted/rustc-capture/src/extract/size_of_scope.rs"
            _write_file(
                calls_rs,
                "fn lower_braceless_unguarded(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                return Err("u".into());\n'
                "            }\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                '        "core::intrinsics::size_of" =>\n'
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n"
                '        _ => Err("unsupported".into()),\n'
                "    }\n"
                "}\n"
                "fn lower_braceless_guarded(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::intrinsics::size_of" if ty_ir.is_sized() && ty_ir.is_supported_v2_local() =>\n'
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n"
                '        _ => Err("unsupported".into()),\n'
                "    }\n"
                "}\n"
                "fn lower_three_line_if_unguarded(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    if some_cond()\n"
                "        && other_cond()\n"
                '        && path == "core::mem::size_of"\n'
                "    {\n"
                "        return Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() });\n"
                "    }\n"
                "    if ty_ir.is_sized() && ty_ir.is_supported_v2_local() {\n"
                '        return Err("unrelated".into());\n'
                "    }\n"
                '    Err("no".into())\n'
                "}\n"
                "fn lower_three_line_if_guarded(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    if some_cond()\n"
                "        && other_cond()\n"
                '        && path == "core::mem::size_of"\n'
                "    {\n"
                "        if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '            return Err("bad".into());\n'
                "        }\n"
                "        return Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() });\n"
                "    }\n"
                '    Err("no".into())\n'
                "}\n"
                "fn lower_let_unguarded(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                '    let is_sz = path == "core::mem::size_of";\n'
                "    if is_sz {\n"
                "        return Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() });\n"
                "    }\n"
                "    if ty_ir.is_sized() && ty_ir.is_supported_v2_local() {\n"
                '        return Err("unrelated".into());\n'
                "    }\n"
                '    Err("no".into())\n'
                "}\n"
                "fn lower_let_guarded(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                '    let is_sz = path == "core::mem::size_of";\n'
                "    if is_sz {\n"
                "        if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '            return Err("bad".into());\n'
                "        }\n"
                "        return Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() });\n"
                "    }\n"
                '    Err("no".into())\n'
                "}\n"
                "fn lower_guarded_inner_let_and_nested_match(\n"
                "    path: &str,\n"
                "    kind: Kind,\n"
                "    ty_ir: &Ty,\n"
                ") -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::mem::size_of" | "core::mem::zeroed" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                return Err("bad".into());\n'
                "            }\n"
                '            let is_size_of = path == "core::mem::size_of";\n'
                "            if is_size_of {\n"
                "                Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "            } else {\n"
                "                Ok(ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() })\n"
                "            }\n"
                "        }\n"
                '        "core::intrinsics::size_of" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                return Err("bad".into());\n'
                "            }\n"
                "            match kind {\n"
                "                Kind::SizeOf => Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n"
                "                Kind::Zeroed => Ok(ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() }),\n"
                "            }\n"
                "        }\n"
                '        _ => Err("no".into()),\n'
                "    }\n"
                "}\n"
                "fn lower_nested_if_sibling_unguarded(\n"
                "    enabled: bool,\n"
                "    path: &str,\n"
                "    ty_ir: &Ty,\n"
                ") -> Result<CoreCallOp, String> {\n"
                "    if enabled {\n"
                "        match path {\n"
                '            "core::mem::size_of" => {\n'
                "                if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                    return Err("bad".into());\n'
                "                }\n"
                "                Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "            }\n"
                '            "core::intrinsics::size_of" =>\n'
                "                Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n"
                '            _ => Err("no".into()),\n'
                "        }\n"
                "    } else {\n"
                '        Err("off".into())\n'
                "    }\n"
                "}\n"
                "fn lower_nested_match_sibling_unguarded(\n"
                "    mode: Mode,\n"
                "    path: &str,\n"
                "    ty_ir: &Ty,\n"
                ") -> Result<CoreCallOp, String> {\n"
                "    match mode {\n"
                "        Mode::V2 => {\n"
                "            match path {\n"
                '                "core::mem::size_of" => {\n'
                "                    if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                        return Err("bad".into());\n'
                "                    }\n"
                "                    Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "                }\n"
                '                "core::intrinsics::size_of" =>\n'
                "                    Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n"
                '                _ => Err("no".into()),\n'
                "            }\n"
                "        }\n"
                '        _ => Err("other".into()),\n'
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(
                repo,
                "commit",
                "-m",
                "test braceless match arm, 3-line if, and let size_of scoping",
            )

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            sz_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "size_of_lowering_missing_guards"
            ]
            err_lines = {e["line"] for e in sz_errs}
            # Expect findings on: braceless MemSizeOf (line 10), 3-line if
            # (line 24), `if is_sz` MemSizeOf (line 48), and the two unguarded
            # nested-match sibling arms (lines 108, 130); 0 findings on all
            # guarded controls including nested `match` inside a guarded arm.
            self.assertEqual(err_lines, {10, 24, 48, 108, 130}, sz_errs)

    def test_shell_standalone_arith_param_length_and_cmdsub_case(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "ci/scripts/arith_case_paramlen.sh",
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "(( mask = 1 << i ))\n"
                "for (( i = 0; i < (1 << n); i++ )); do\n"
                '  arith_a "$i" && arith_b "$i"\n'
                "done\n"
                "for x in a b; do\n"
                '  msg="$(case "$x" in a) echo "foo && bar" ;; b) echo "done" ;; esac)"\n'
                "  clean=${x//&&/_}\n"
                '  after_case_a "$x" && after_case_b "$msg"\n'
                "done\n"
                "if (( ${#arr[@]} == 0 )); then\n"
                "  for x in a b; do\n"
                '    len_arith_a "$x" && len_arith_b "$x"\n'
                "  done\n"
                "fi\n"
                "if [ ${#arr[@]} -eq 0 ]; then\n"
                "  for x in a b; do\n"
                '    len_br_a "$x" && len_br_b "$x"\n'
                "  done\n"
                "fi\n"
                "if [[ ${#x} -gt 0 ]]; then\n"
                "  for y in a b; do\n"
                '    len_dbl_a "$y" && len_dbl_b "$y"\n'
                "  done\n"
                "fi\n"
                "n=${#x}; for z in a b; do len_inline_a && len_inline_b; done\n",
            )
            _write_file(
                repo / "ci/docker/param_len.Dockerfile",
                "FROM ubuntu:24.04\n"
                'SHELL ["/bin/bash", "-euo", "pipefail", "-c"]\n'
                "RUN if [[ ${#x} -gt 0 ]]; then echo ok; fi && cmd1; cmd2\n",
            )
            _git(repo, "add", ".")
            _git(
                repo,
                "commit",
                "-m",
                "test standalone arith, cmdsub case, and param length expansion",
            )

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            for_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "shell_for_loop_and_errexit_trap"
            ]
            # Expect 6 traps (lines 5, 10, 14, 19, 24, 27) and 0 FP on lines
            # 8 (`case` in `$(...)`) and 9 (`clean=${x//&&/_}`).
            self.assertEqual(
                sorted(e["line"] for e in for_errs),
                [5, 10, 14, 19, 24, 27],
                for_errs,
            )
            df_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "dockerfile_mixed_and_semicolon_errexit_trap"
            ]
            self.assertEqual(len(df_errs), 1, df_errs)

    def test_dockerfile_buildkit_heredoc_run_errexit_traps(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "ci/docker/heredoc.Dockerfile",
                "FROM ubuntu:24.04\n"
                'SHELL ["/bin/bash", "-euo", "pipefail", "-c"]\n'
                "RUN <<EOF\n"
                "for x in a b; do\n"
                '  step_a "$x" && step_b "$x"\n'
                "done\n"
                "EOF\n"
                "RUN --mount=type=cache,target=/tmp <<-EOT\n"
                "\tcmd1 && cmd2; cmd3\n"
                "\tEOT\n"
                "RUN <<EOF\n"
                "cmd_a && cmd_b\n"
                "cmd_c; cmd_d\n"
                "EOF\n"
                "RUN <<EOF\n"
                "#!/usr/bin/env python3\n"
                "for x in [1, 2]:\n"
                '    print("a && b")\n'
                "EOF\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test buildkit heredoc RUN blocks")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            for_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "shell_for_loop_and_errexit_trap"
            ]
            df_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "dockerfile_mixed_and_semicolon_errexit_trap"
            ]
            self.assertEqual([e["line"] for e in for_errs], [5], for_errs)
            self.assertEqual([e["line"] for e in df_errs], [9], df_errs)

    def test_python_subprocess_ifexp_and_boolop_env_sanitization(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "ci/ifexp_boolop_env.py",
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def bad_ifexp_var(archive_dir, cond):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True) if cond else os.environ.copy()\n"
                '    subprocess.run([sys.executable, str(archive_dir / "p4.py")], env=env)\n\n'
                "def bad_ifexp_inline_none(archive_dir, cond):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "p7.py")], env=(strip_actions_env(os.environ, include_oidc=True) if cond else None))\n\n'
                "def bad_or_fallback(archive_dir, custom_env):\n"
                "    env = custom_env or os.environ.copy()\n"
                '    subprocess.run([sys.executable, str(archive_dir / "p9.py")], env=env)\n\n'
                "def bad_or_unsanitized_first(archive_dir):\n"
                "    env = os.environ.copy() or strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "p10.py")], env=env)\n\n'
                "def bad_branch_none_or_environ(archive_dir, cond):\n"
                "    if cond:\n"
                "        env = None\n"
                "    else:\n"
                "        env = os.environ.copy()\n"
                "    eff = env or strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "p11.py")], env=eff)\n\n'
                "def good_ifexp_none_narrowed(archive_dir, env=None):\n"
                "    eff = env if env is not None else strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok1.py")], env=eff)\n\n'
                "def good_or_none_narrowed(archive_dir, env=None):\n"
                "    eff = env or strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok2.py")], env=eff)\n\n'
                "def good_both_sanitized_ifexp(archive_dir, cond):\n"
                "    eff = strip_actions_env(os.environ, include_oidc=True) if cond else strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok3.py")], env=eff)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test ifexp and boolop env sanitization")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            # Must flag all 5 bad functions and allow all 3 safe functions.
            self.assertEqual(len(env_errs), 5, env_errs)

    def test_preflight_allow_comment_lookback_fences(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "ci/allow_fence.py",
                "import subprocess\nimport sys\n\n"
                "def same_fn(archive_dir):\n"
                "    # preflight-allow: subprocess-env\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok1.py")])\n'
                '    subprocess.run([sys.executable, str(archive_dir / "bad1.py")])\n'
                '    subprocess.run([sys.executable, str(archive_dir / "ok2.py")])  # preflight-allow: subprocess-env\n'
                '    subprocess.run([sys.executable, str(archive_dir / "bad2.py")])\n\n'
                "def prev_fn(archive_dir):\n"
                "    # preflight-allow: subprocess-env\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok3.py")])\n'
                "def next_fn(archive_dir):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "bad3.py")])\n',
            )
            _write_file(
                repo / "trusted/rustc-capture/src/extract/allow_fence.rs",
                "// preflight-allow: entrypoint-guarded-by-caller\n"
                "pub fn extract_ok() {}\n"
                "pub fn extract_bad() {}\n"
                "// preflight-allow: entrypoint-guarded-by-caller\n"
                "#[inline]\n"
                "pub fn extract_attr_ok() {}\n"
                "fn lower_arms(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                "        // preflight-allow: size-of-guarded\n"
                '        "core::mem::size_of" => Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n'
                '        "std::mem::size_of" => Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n'
                '        _ => Err("no".into()),\n'
                "    }\n"
                "}\n"
                "fn lower_deref_arms(rv: &mir::Rvalue) -> ir::Rvalue {\n"
                "    match rv {\n"
                "        // preflight-allow: copy-for-deref-semantics\n"
                "        mir::Rvalue::CopyForDeref(p) => ir::Rvalue::Use(copy_place(p)),\n"
                "        mir::Rvalue::CopyForDeref(q) => ir::Rvalue::Use(copy_place(q)),\n"
                "    }\n"
                "}\n",
            )
            _write_file(
                repo / "ci/scripts/allow_fence.sh",
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "# preflight-allow: shell-errexit\n"
                "for a in 1 2; do ok1 && ok2; done\n"
                "for b in 1 2; do\n"
                "  bad1 && bad2\n"
                "done\n",
            )
            _write_file(
                repo / "ci/docker/allow_fence.Dockerfile",
                "FROM ubuntu:24.04\n"
                'SHELL ["/bin/bash", "-euo", "pipefail", "-c"]\n'
                "# preflight-allow: shell-errexit\n"
                "RUN ok1 && ok2; ok3\n"
                "RUN bad1 && bad2; bad3\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test allow comment lookback fences")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            self.assertEqual(
                codes.count("subprocess_untrusted_unsanitized_env"),
                3,
                rep["errors"],
            )
            self.assertEqual(
                codes.count("capture_entrypoint_missing_guards"),
                1,
                rep["errors"],
            )
            self.assertEqual(
                codes.count("size_of_lowering_missing_guards"),
                1,
                rep["errors"],
            )
            self.assertEqual(
                codes.count("copy_for_deref_collapsed_to_use"),
                1,
                rep["errors"],
            )
            self.assertEqual(
                codes.count("shell_for_loop_and_errexit_trap"),
                1,
                rep["errors"],
            )
            self.assertEqual(
                codes.count("dockerfile_mixed_and_semicolon_errexit_trap"),
                1,
                rep["errors"],
            )

            # Verify base-image `base_pub_allowed` also fences lookback:
            # deleting the allow comment on `extract_ok` must flag only
            # `extract_ok` (not the untouched adjacent `extract_bad`).
            base_sha = _git(repo, "rev-parse", "HEAD")
            rust_path = repo / "trusted/rustc-capture/src/extract/allow_fence.rs"
            _write_file(
                rust_path,
                rust_path.read_text().replace(
                    "// preflight-allow: entrypoint-guarded-by-caller\n"
                    "pub fn extract_ok() {}\n",
                    "pub fn extract_ok() {}\n",
                    1,
                ),
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "delete allow comment on extract_ok only")
            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 1, rep2)
            entry_errs = [
                e
                for e in rep2["errors"]
                if e["code"] == "capture_entrypoint_missing_guards"
            ]
            self.assertEqual(len(entry_errs), 1, entry_errs)
            self.assertIn("extract_ok", entry_errs[0]["message"], entry_errs)

    def test_python_env_try_finally_defaults_dict_unpack_and_none_merges(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "ci/env_flow_hardening.py",
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def safe_extra_env_merge(archive_dir, extra_env=None):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    if extra_env:\n"
                "        env = {**env, **extra_env}\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok1.py")], env=env)\n\n'
                "def safe_augassign_extra_env(archive_dir, cond, extra_env=None):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    if cond and extra_env:\n"
                "        env |= extra_env\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok1b.py")], env=env)\n\n'
                "def safe_truthy_guard(archive_dir, env=None):\n"
                "    if not env:\n"
                "        env = strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok2.py")], env=env)\n\n'
                "def safe_closure_narrow(archive_dir, env=None):\n"
                "    def inner():\n"
                "        if env is None:\n"
                "            local_env = strip_actions_env(os.environ, include_oidc=True)\n"
                "        else:\n"
                "            local_env = env\n"
                '        subprocess.run([sys.executable, str(archive_dir / "ok3.py")], env=local_env)\n'
                "    inner()\n\n"
                "def bad_try_return_finally(archive_dir):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    try:\n"
                "        env = os.environ.copy()\n"
                "        return 0\n"
                "    finally:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "b1.py")], env=env)\n\n'
                "def bad_try_except_taint(archive_dir):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    try:\n"
                "        env = os.environ.copy()\n"
                "        raise RuntimeError('boom')\n"
                "    except RuntimeError:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "b2.py")], env=env)\n\n'
                "def bad_default_environ(archive_dir, env=os.environ):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "b3.py")], env=env)\n\n'
                "def bad_dict_kw_unpack(archive_dir):\n"
                '    env = dict(**os.environ, EXTRA="1")\n'
                '    subprocess.run([sys.executable, str(archive_dir / "b4.py")], env=env)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test python env flow and defaults")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            # 4 bad functions flagged; all 4 safe functions stay clean.
            self.assertEqual(len(env_errs), 4, env_errs)

    def test_shell_cmdsub_heredoc_param_quotes_loop_bounds_and_inline_allow_edit(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            existing_sh = repo / "ci/scripts/existing_loop.sh"
            _write_file(
                existing_sh,
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "for x in a b; do\n"
                '  legacy_a "$x" && legacy_b "$x"\n'
                "done\n"
                "for y in a b; do\n"
                '  guarded_a "$y" && \\\n'
                '    guarded_b "$y" \\\n'
                '    --flag1 \\\n'
                '    --flag2 \\\n'
                "    || exit 1\n"
                "done\n",
            )
            existing_py = repo / "ci/inline_allow_edit.py"
            _write_file(
                existing_py,
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def run_two(archive_dir):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "a.py")])  # preflight-allow: subprocess-env\n'
                '    subprocess.run([sys.executable, str(archive_dir / "legacy.py")])\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add pre-existing shell and python")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # (1) Add unrelated line right after `done` of untouched loop 1
            # (must NOT flag loop 1!) and delete `|| exit 1` >2 lines after
            # `&&` in loop 2 (MUST flag loop 2!).
            _write_file(
                existing_sh,
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "for x in a b; do\n"
                '  legacy_a "$x" && legacy_b "$x"\n'
                "done\n"
                "echo after_legacy\n"
                "for y in a b; do\n"
                '  guarded_a "$y" && \\\n'
                '    guarded_b "$y" \\\n'
                '    --flag1 \\\n'
                '    --flag2\n'
                "done\n",
            )
            # (2) Fix line 1 by adding sanitized env and removing obsolete
            # inline allow comment: untouched legacy call on line 2 must NOT
            # be marked touched!
            _write_file(
                existing_py,
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def run_two(archive_dir):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "a.py")], env=strip_actions_env(os.environ, include_oidc=True))\n'
                '    subprocess.run([sys.executable, str(archive_dir / "legacy.py")])\n',
            )
            # (3) Heredoc with apostrophe inside `"$(...)"` + nested quotes in
            # `"${VAR:-"foo && bar"}"` inside a `for` loop.
            _write_file(
                repo / "ci/scripts/cmdsub_heredoc_param.sh",
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                'msg="$(cat <<\'EOF\'\n'
                "it's ok\n"
                "EOF\n"
                ')"\n'
                "for x in a b; do\n"
                '  val="${VAR:-"foo && bar"}"\n'
                '  real_a "$x" && real_b "$val"\n'
                "done\n",
            )
            # (4) Dockerfile: `RUN cat <<'EOF'` with `FROM`/`RUN` inside body
            # must NOT corrupt stage `errexit` or spawn bogus RUN; and
            # `[ -z "$x" ] && continue;` inside `for` must NOT false-positive.
            _write_file(
                repo / "ci/docker/heredoc_data_and_continue.Dockerfile",
                "FROM ubuntu:24.04\n"
                'SHELL ["/bin/bash", "-euo", "pipefail", "-c"]\n'
                "RUN cat <<'EOF' > /tmp/sample\n"
                "FROM scratch\n"
                "RUN bogus_a && bogus_b; bogus_c\n"
                "EOF\n"
                "RUN for x in a b; do [ -z \"$x\" ] && continue; echo \"$x\"; done\n"
                "RUN real_a && real_b; real_c\n",
            )
            _git(repo, "add", ".")
            _git(
                repo,
                "commit",
                "-m",
                "test cmdsub heredoc, param quotes, loop bounds, and dockerfile",
            )

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            for_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "shell_for_loop_and_errexit_trap"
            ]
            # Expect 2 traps: existing_loop.sh line 8 (NOT line 4!) and
            # cmdsub_heredoc_param.sh line 9 (NOT line 8!).
            self.assertEqual(
                {(e["path"], e["line"]) for e in for_errs},
                {
                    ("ci/scripts/existing_loop.sh", 8),
                    ("ci/scripts/cmdsub_heredoc_param.sh", 9),
                },
                for_errs,
            )
            df_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "dockerfile_mixed_and_semicolon_errexit_trap"
            ]
            # Only line 8 (`RUN real_a && real_b; real_c`), NOT line 5 or 7.
            self.assertEqual([e["line"] for e in df_errs], [8], df_errs)
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            self.assertEqual(env_errs, [], env_errs)

    def test_rust_iterator_collect_const_generic_and_commit_clause_upgrades(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            bytes_path = repo / "trusted/lean/Trusted/MirSemantics/Indent4.lean"
            _write_file(
                bytes_path,
                "prelude\n"
                "noncomputable def decodeValFour (endian : TargetEndian) :\n"
                "    MirTy -> List AllocByte -> Except FaultKind (Option Val)\n"
                "    | .bool, bytes =>\n"
                "      if anyByteHasProv bytes then .error .unsupported\n"
                "      else .ok none\n"
                "    | .int w s, bytes =>\n"
                "      match initBytes? bytes with\n"
                "      | none => .ok none\n"
                "      | some raw =>\n"
                "        .ok (some (.scalar ⟨w, s, BitVec.ofNat 128 (decodeUInt endian raw)⟩))\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add 4-space indented lean def")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # (1) Edit only signature line of multi-arm Lean def: 0 warnings.
            _write_file(
                bytes_path,
                bytes_path.read_text().replace(
                    "noncomputable def decodeValFour (endian : TargetEndian) :",
                    "noncomputable def decodeValFour (endian : TargetEndian) : -- doc",
                ),
            )
            # (2) `Iterator::collect(...)` and `other_mod::collect(...)` must
            # NOT exempt unguarded `pub fn extract_*`; `[u8; { 4 + 4 }]` const
            # generic block in fn signature must parse full body.
            _write_file(
                repo / "trusted/rustc-capture/src/capture/iter_collect.rs",
                "pub fn extract_iter_only(xs: Vec<u8>) -> Vec<u8> {\n"
                "    Iterator::collect(xs.into_iter())\n"
                "}\n"
                "pub fn extract_other_mod() {\n"
                "    other_mod::collect()\n"
                "}\n"
                "pub fn extract_const_block(_buf: [u8; { 4 + 4 }], tcx: TyCtxt) -> Result<(), Error> {\n"
                "    if tcx.dcx().has_errors().is_some() { return Err(err()); }\n"
                "    verify_sysroot_only_crates(tcx)?;\n"
                "    Ok(())\n"
                "}\n",
            )
            _git(repo, "add", ".")
            # (3) Commit msg: Rust `::` path before stale trusted path must
            # stay an error; `.rs` before negation must keep negation; earlier
            # contextual mention must be upgraded by later explicit claim.
            _git(
                repo,
                "commit",
                "-m",
                "Note trusted/audit/Upgrade.lean for context.\n\n"
                "Updated core::mem::size_of in trusted/audit/Upgrade.lean.\n"
                "Does not touch foo.rs or trusted/audit/Untouched.lean.\n",
            )

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            entry_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "capture_entrypoint_missing_guards"
            ]
            # Must flag `extract_iter_only` and `extract_other_mod`, NOT
            # `extract_const_block`.
            self.assertEqual(len(entry_errs), 2, entry_errs)
            drift_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "commit_msg_stale_trusted_path"
            ]
            self.assertEqual(
                [e["path"] for e in drift_errs],
                ["trusted/audit/Upgrade.lean"],
                drift_errs,
            )
            drift_warns = [
                w
                for w in rep["warnings"]
                if w["code"] == "commit_msg_contextual_trusted_path"
            ]
            self.assertEqual(drift_warns, [], drift_warns)
            prov_warns = [
                w
                for w in rep["warnings"]
                if w["code"] == "unguarded_provenance_scalar_read"
            ]
            self.assertEqual(prov_warns, [], prov_warns)

    def test_replacement_hunk_standalone_allow_removal_does_not_leak(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            py_path = repo / "ci/standalone_allow_fence.py"
            _write_file(
                py_path,
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def run_pair(archive_dir):\n"
                "    # preflight-allow: subprocess-env\n"
                '    subprocess.run([sys.executable, str(archive_dir / "a.py")])\n'
                '    subprocess.run([sys.executable, str(archive_dir / "legacy.py")])\n',
            )
            lean_path = (
                repo / "trusted/lean/Trusted/MirSemantics/StandaloneAllow.lean"
            )
            _write_file(
                lean_path,
                "-- preflight-allow: provenance-checked-by-caller\n"
                "def decodeValFixed (endian : Endian) (bytes : List Byte) : Except Err Val :=\n"
                "  match initBytes? bytes with\n"
                "  | some raw => .ok (.scalar ⟨8, false, BitVec.ofNat 128 (decodeUInt endian raw)⟩)\n"
                "  | none => .error .unsupported\n"
                "def decodeValLegacy (endian : Endian) : MirTy → List Byte → Except Err Val\n"
                "  | .u8, bytes =>\n"
                "    match initBytes? bytes with\n"
                "    | some raw => .ok (.scalar ⟨8, false, BitVec.ofNat 128 (decodeUInt endian raw)⟩)\n"
                "    | none => .error .unsupported\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add waived items above untouched legacy")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # Fix the preceding waived items by removing their standalone allow
            # comments and replacing their calls/decls in replacement hunks;
            # the untouched legacy items below must NOT be marked touched.
            _write_file(
                py_path,
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def run_pair(archive_dir):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "a.py")], env=strip_actions_env(os.environ, include_oidc=True))\n'
                '    subprocess.run([sys.executable, str(archive_dir / "legacy.py")])\n',
            )
            _write_file(
                lean_path,
                "def decodeValFixed (endian : Endian) (bytes : List Byte) : Except Err Val :=\n"
                "  if anyByteHasProv bytes then .error .unsupported else\n"
                "  match initBytes? bytes with\n"
                "  | some raw => .ok (.scalar ⟨8, false, BitVec.ofNat 128 (decodeUInt endian raw)⟩)\n"
                "  | none => .error .unsupported\n"
                "def decodeValLegacy (endian : Endian) : MirTy → List Byte → Except Err Val\n"
                "  | .u8, bytes =>\n"
                "    match initBytes? bytes with\n"
                "    | some raw => .ok (.scalar ⟨8, false, BitVec.ofNat 128 (decodeUInt endian raw)⟩)\n"
                "    | none => .error .unsupported\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "fix waived items and drop obsolete allows")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 0, rep)
            self.assertEqual(rep["errors"], [])
            self.assertEqual(
                [
                    w
                    for w in rep["warnings"]
                    if w["code"] == "unguarded_provenance_scalar_read"
                ],
                [],
                rep["warnings"],
            )

    def test_python_subprocess_fail_closed_env_allowlist(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "ci/env_allowlist.py",
                "import copy\nimport os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def make_env():\n"
                "    return dict(os.environ)\n\n"
                "def bad_dictcomp(archive_dir):\n"
                "    env = {k: v for k, v in os.environ.items()}\n"
                '    subprocess.run([sys.executable, str(archive_dir / "b1.py")], env=env)\n\n'
                "def bad_dict_items(archive_dir):\n"
                "    env = dict(os.environ.items())\n"
                '    subprocess.run([sys.executable, str(archive_dir / "b2.py")], env=env)\n\n'
                "def bad_copy_copy(archive_dir):\n"
                "    env = copy.copy(os.environ)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "b3.py")], env=env)\n\n'
                "def bad_unknown_helper(archive_dir):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "b4.py")], env=make_env())\n\n'
                "def bad_unknown_var(archive_dir):\n"
                "    env = make_env()\n"
                '    subprocess.run([sys.executable, str(archive_dir / "b5.py")], env=env)\n\n'
                "def good_clean_dict_literal(archive_dir):\n"
                '    env = {"PATH": "/usr/bin:/bin"}\n'
                '    subprocess.run([sys.executable, str(archive_dir / "ok1.py")], env=env)\n\n'
                "def good_clean_dict_ctor(archive_dir):\n"
                '    env = dict(PATH="/usr/bin:/bin")\n'
                '    subprocess.run([sys.executable, str(archive_dir / "ok2.py")], env=env)\n\n'
                "def good_copy_of_sanitized(archive_dir):\n"
                "    base = strip_actions_env(os.environ, include_oidc=True)\n"
                "    env = copy.copy(base)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok3.py")], env=env)\n\n'
                "def good_caller_param(archive_dir, env):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok4.py")], env=env)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test fail-closed subprocess env allowlist")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            # Must flag all 5 unsanitized/unknown env patterns and allow all 4
            # explicitly sanitized/parameter controls.
            self.assertEqual(len(env_errs), 5, env_errs)

    def test_rust_mem_size_of_bare_else_and_else_if_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "trusted/rustc-capture/src/extract/size_of_else.rs",
                "fn lower_top_level_else_unguarded(\n"
                "    cond: bool,\n"
                "    ty_ir: &Ty,\n"
                ") -> Result<CoreCallOp, String> {\n"
                "    if cond {\n"
                "        if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '            return Err("u".into());\n'
                "        }\n"
                "        Ok(ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() })\n"
                "    } else {\n"
                "        Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "    }\n"
                "}\n"
                "fn lower_match_else_unguarded(\n"
                "    path: &str,\n"
                "    cond: bool,\n"
                "    ty_ir: &Ty,\n"
                ") -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::mem::size_of" | "core::mem::zeroed" => {\n'
                "            if cond {\n"
                "                if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                    return Err("u".into());\n'
                "                }\n"
                "                Ok(ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() })\n"
                "            } else {\n"
                "                Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "            }\n"
                "        }\n"
                '        _ => Err("u".into()),\n'
                "    }\n"
                "}\n"
                "fn lower_match_else_if_unguarded(\n"
                "    path: &str,\n"
                "    a: bool,\n"
                "    b: bool,\n"
                "    ty_ir: &Ty,\n"
                ") -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::intrinsics::size_of" => {\n'
                "            if a {\n"
                "                if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                    return Err("u".into());\n'
                "                }\n"
                "                Ok(ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() })\n"
                "            } else if b {\n"
                "                Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "            } else {\n"
                '                Err("u".into())\n'
                "            }\n"
                "        }\n"
                '        _ => Err("u".into()),\n'
                "    }\n"
                "}\n"
                "fn lower_match_else_guarded_dominating(\n"
                "    path: &str,\n"
                "    is_zeroed: bool,\n"
                "    ty_ir: &Ty,\n"
                ") -> Result<CoreCallOp, String> {\n"
                "    match path {\n"
                '        "core::mem::size_of" | "core::mem::zeroed" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '                return Err("u".into());\n'
                "            }\n"
                "            Ok(if is_zeroed {\n"
                "                ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() }\n"
                "            } else {\n"
                "                ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }\n"
                "            })\n"
                "        }\n"
                '        _ => Err("u".into()),\n'
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test bare else and else-if MemSizeOf isolation")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            sz_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "size_of_lowering_missing_guards"
            ]
            # Must flag all 3 unguarded else / else-if paths and allow the
            # dominating-guarded `Ok(if is_zeroed { ... } else { MemSizeOf })`.
            self.assertEqual(len(sz_errs), 3, sz_errs)

    def test_pure_delete_allow_comment_directly_after_cfg_test_block(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            rs_path = repo / "trusted/rustc-capture/src/capture/after_cfg_mod.rs"
            _write_file(
                rs_path,
                "#[cfg(test)]\n"
                "mod tests {\n"
                "    fn helper_test() {\n"
                "        let _x = 1;\n"
                "    }\n"
                "}\n"
                "// preflight-allow: entrypoint-guarded-by-caller\n"
                "pub fn extract_allowed_only() {}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add cfg(test) followed by allow comment")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # (1) Pure-deleting a line strictly inside `#[cfg(test)]` must not
            # trigger production errors.
            _write_file(
                rs_path,
                "#[cfg(test)]\n"
                "mod tests {\n"
                "    fn helper_test() {\n"
                "    }\n"
                "}\n"
                "// preflight-allow: entrypoint-guarded-by-caller\n"
                "pub fn extract_allowed_only() {}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "pure delete inside cfg(test) only")
            rc_in, rep_in = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc_in, 0, rep_in)
            self.assertEqual(rep_in["errors"], [])

            # (2) Pure-deleting the allow comment directly below `#[cfg(test)]`
            # with zero other changes must still be caught!
            base2_sha = _git(repo, "rev-parse", "HEAD")
            _write_file(
                rs_path,
                "#[cfg(test)]\n"
                "mod tests {\n"
                "    fn helper_test() {\n"
                "    }\n"
                "}\n"
                "pub fn extract_allowed_only() {}\n",
            )
            _git(repo, "add", ".")
            _git(
                repo,
                "commit",
                "-m",
                "pure delete allow comment directly after cfg(test)",
            )
            rc_out, rep_out = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base2_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc_out, 1, rep_out)
            entry_errs = [
                e
                for e in rep_out["errors"]
                if e["code"] == "capture_entrypoint_missing_guards"
            ]
            self.assertEqual(len(entry_errs), 1, rep_out["errors"])
            self.assertIn(
                "extract_allowed_only", entry_errs[0]["message"], entry_errs
            )

    def test_python_env_update_rebindings_try_finally_loops_and_transitive_touch(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            trans_py = repo / "ci/transitive_env.py"
            _write_file(
                trans_py,
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "BASE = strip_actions_env(os.environ, include_oidc=True)\n"
                'ENV = {**BASE, "EXTRA": "1"}\n\n'
                "def run_untouched(archive_dir):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "t.py")], env=ENV)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add safe transitive env baseline")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # Regress only module-level `BASE` without touching `ENV` or
            # `run_untouched`.
            _write_file(
                trans_py,
                "import os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "BASE = os.environ.copy()\n"
                'ENV = {**BASE, "EXTRA": "1"}\n\n'
                "def run_untouched(archive_dir):\n"
                '    subprocess.run([sys.executable, str(archive_dir / "t.py")], env=ENV)\n',
            )
            _write_file(
                repo / "ci/env_mutations_and_cfg.py",
                "import contextlib\nimport os\nimport subprocess\nimport sys\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def bad_update(archive_dir):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    env.update(os.environ)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "u1.py")], env=env)\n\n'
                "def bad_tuple_unpack(archive_dir):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    env, _ = os.environ.copy(), 1\n"
                '    subprocess.run([sys.executable, str(archive_dir / "u2.py")], env=env)\n\n'
                "def bad_walrus(archive_dir):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    if (env := os.environ.copy()):\n"
                '        subprocess.run([sys.executable, str(archive_dir / "u3.py")], env=env)\n\n'
                "def bad_for_target(archive_dir):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    for env in [os.environ.copy()]:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "u4.py")], env=env)\n\n'
                "def bad_with_as(archive_dir):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    with contextlib.nullcontext(os.environ.copy()) as env:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "u5.py")], env=env)\n\n'
                "def bad_mid_try_except(archive_dir, may_raise):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    try:\n"
                "        env = os.environ.copy()\n"
                "        may_raise()\n"
                "        env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    except RuntimeError:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "u6.py")], env=env)\n\n'
                "def bad_loop_backedge(archive_dir):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    for _ in range(2):\n"
                '        subprocess.run([sys.executable, str(archive_dir / "u7.py")], env=env)\n'
                "        env = os.environ.copy()\n\n"
                "def bad_for_else(archive_dir, items):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    for _ in items:\n"
                "        env = os.environ.copy()\n"
                "    else:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "u8.py")], env=env)\n\n'
                "def bad_boolop_and(archive_dir, cond):\n"
                "    env = cond and strip_actions_env(os.environ, include_oidc=True)\n"
                '    subprocess.run([sys.executable, str(archive_dir / "u9.py")], env=env)\n\n'
                "def good_try_finally_assign(archive_dir, cleanup):\n"
                "    try:\n"
                "        env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    finally:\n"
                "        cleanup()\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok1.py")], env=env)\n\n'
                "def good_safe_update(archive_dir):\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                '    env.update({"FOO": "1"})\n'
                '    subprocess.run([sys.executable, str(archive_dir / "ok2.py")], env=env)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test env update, rebindings, try/finally, loops")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            # 1 transitive regression + 9 bad functions = 10; 2 good stay clean.
            self.assertEqual(len(env_errs), 10, env_errs)

    def test_shell_brackets_nested_subshell_and_dockerfile_multiline_mount_and_allow(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            df_allow = repo / "ci/docker/heredoc_allow_del.Dockerfile"
            _write_file(
                df_allow,
                "FROM ubuntu:24.04\n"
                "# preflight-allow: shell-errexit\n"
                "RUN bash -eu <<'EOF'\n"
                "for x in a b; do\n"
                '  step_a "$x" && step_b "$x"\n'
                "done\n"
                "EOF\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add waived dockerfile heredoc loop")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # (1) Delete RUN-level allow comment above heredoc RUN loop.
            _write_file(
                df_allow,
                "FROM ubuntu:24.04\n"
                "RUN bash -eu <<'EOF'\n"
                "for x in a b; do\n"
                '  step_a "$x" && step_b "$x"\n'
                "done\n"
                "EOF\n",
            )
            # (2) Shell script with globs `[a-z[:digit:]]`, `arr[i[0]]`, and
            # nested subshell `((echo a) && echo b)` before a real `for` trap.
            _write_file(
                repo / "ci/scripts/glob_and_nested_subshell.sh",
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "echo [a-z[:digit:]] arr[i[0]]\n"
                "((echo a) && echo b)\n"
                "for x in a b; do\n"
                '  bad_a "$x" && bad_b "$x"\n'
                "done\n",
            )
            # (3) Multi-line BuildKit `RUN --mount=... \ --mount=... \ for ...`
            # and non-errexit stage with commented/quoted `set -e`.
            _write_file(
                repo / "ci/docker/multiline_mount_and_comment.Dockerfile",
                "FROM ubuntu:24.04\n"
                "RUN # set -e\n"
                'RUN echo "set -e" && echo ok; echo done\n'
                'SHELL ["/bin/bash", "-euo", "pipefail", "-c"]\n'
                "RUN --mount=type=cache,target=/root/.cache \\\n"
                "    --mount=type=bind,source=a,target=/b \\\n"
                '    for x in a b; do mount_a "$x" && mount_b "$x"; done\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test shell brackets, subshells, dockerfile mounts")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = [e["code"] for e in rep["errors"]]
            # Expect 3 `shell_for_loop_and_errexit_trap` (heredoc allow delete,
            # glob+subshell script, multi-line RUN --mount) and 0 false
            # `dockerfile_mixed_and_semicolon_errexit_trap`.
            self.assertEqual(
                codes.count("shell_for_loop_and_errexit_trap"), 3, rep["errors"]
            )
            self.assertEqual(
                codes.count("dockerfile_mixed_and_semicolon_errexit_trap"),
                0,
                rep["errors"],
            )

    def test_rust_size_of_top_level_guards_multiline_if_let_and_inline_else(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "trusted/rustc-capture/src/extract/size_of_extra.rs",
                "fn lower_fn_top_level_guarded(\n"
                "    cond: bool,\n"
                "    ty_ir: &Ty,\n"
                ") -> Result<CoreCallOp, String> {\n"
                "    if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '        return Err("u".into());\n'
                "    }\n"
                "    if cond {\n"
                "        Ok(ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() })\n"
                "    } else {\n"
                "        Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "    }\n"
                "}\n"
                "fn lower_multiline_if_let_guarded(\n"
                "    op: &NullOp,\n"
                "    cond: bool,\n"
                "    ty_ir: &Ty,\n"
                ") -> Result<CoreCallOp, String> {\n"
                "    if let NullOp::SizeOf { .. } = op\n"
                "        && cond\n"
                "    {\n"
                "        if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                '            return Err("u".into());\n'
                "        }\n"
                "        return Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() });\n"
                "    }\n"
                '    Err("no".into())\n'
                "}\n"
                "fn lower_single_line_if_trailing_else(\n"
                "    cond: bool,\n"
                "    ty_ir: &Ty,\n"
                ") -> Result<CoreCallOp, String> {\n"
                '    if cond { if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() { return Err("u".into()); } Ok(ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() }) } else {\n'
                "        Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "    }\n"
                "}\n"
                "fn lower_same_line_if_else(\n"
                "    cond: bool,\n"
                "    ty_ir: &Ty,\n"
                ") -> Result<CoreCallOp, String> {\n"
                '    if cond { if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() { return Err("u".into()); } Ok(ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() }) } else { Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }) }\n'
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test top-level guards, if-let, inline else")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            sz_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "size_of_lowering_missing_guards"
            ]
            # Must allow top-level-guarded and multiline `if let`, and flag both
            # inline `} else {` unguarded `MemSizeOf` paths.
            self.assertEqual(len(sz_errs), 2, sz_errs)

    def test_provenance_real_adt_decode_and_ptr_read_unaligned_guard_deletion(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            bytes_lean = repo / "trusted/lean/Trusted/MirSemantics/AdtBytes.lean"
            dispatch_lean = (
                repo / "trusted/lean/Trusted/MirSemantics/Step/CoreDisp.lean"
            )
            _write_file(
                bytes_lean,
                "noncomputable def adtDecodeVariantV2 (endian : TargetEndian)\n"
                "    (l : AdtEnumLayout) (bytes : List AllocByte) : Except FaultKind (Option Nat) :=\n"
                "  match l.encoding with\n"
                "  | .single => .ok (some l.tagValidStart)\n"
                "  | enc =>\n"
                "    match initBytes? bytes with\n"
                "    | none => .ok none\n"
                "    | some raw =>\n"
                "      if anyByteHasProv bytes then\n"
                "        match readPtrProv? bytes, enc with\n"
                "        | some (some _), _ => .ok (some 0)\n"
                "        | _, _ => .error .unsupported\n"
                "      else\n"
                "        let tag := decodeUInt endian raw\n"
                "        .ok (findDiscrVariant? (BitVec.ofNat 128 tag) l.discriminants)\n",
            )
            _write_file(
                dispatch_lean,
                "noncomputable def execCoreCallOp (m : MemoryState) (op : CoreCallOp) : Except FaultKind Val :=\n"
                "  match op with\n"
                "  | .otherOp => .error .unsupported\n"
                "  | .ptrReadUnaligned reqMut ty =>\n"
                "    match readBytes m place lay.size 0 with\n"
                "    | .error k => .error k\n"
                "    | .ok bytes =>\n"
                "      if anyByteHasProv bytes then\n"
                "        .error .unsupported\n"
                "      else\n"
                "        match decodeValV2 profileV2TargetEndian ty bytes with\n"
                "        | .ok (some v) => .ok v\n"
                "        | .ok none => .error .undefined\n"
                "        | .error k => .error k\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add real adtDecodeVariantV2 and ptrReadUnaligned")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # Delete `anyByteHasProv` from both real read paths and cite a stale
            # `anneal/trusted/...` path in commit message.
            _write_file(
                bytes_lean,
                "noncomputable def adtDecodeVariantV2 (endian : TargetEndian)\n"
                "    (l : AdtEnumLayout) (bytes : List AllocByte) : Except FaultKind (Option Nat) :=\n"
                "  match l.encoding with\n"
                "  | .single => .ok (some l.tagValidStart)\n"
                "  | enc =>\n"
                "    match initBytes? bytes with\n"
                "    | none => .ok none\n"
                "    | some raw =>\n"
                "      let tag := decodeUInt endian raw\n"
                "      .ok (findDiscrVariant? (BitVec.ofNat 128 tag) l.discriminants)\n",
            )
            _write_file(
                dispatch_lean,
                "noncomputable def execCoreCallOp (m : MemoryState) (op : CoreCallOp) : Except FaultKind Val :=\n"
                "  match op with\n"
                "  | .otherOp => .error .unsupported\n"
                "  | .ptrReadUnaligned reqMut ty =>\n"
                "    match readBytes m place lay.size 0 with\n"
                "    | .error k => .error k\n"
                "    | .ok bytes =>\n"
                "      match decodeValV2 profileV2TargetEndian ty bytes with\n"
                "      | .ok (some v) => .ok v\n"
                "      | .ok none => .error .undefined\n"
                "      | .error k => .error k\n",
            )
            _git(repo, "add", ".")
            _git(
                repo,
                "commit",
                "-m",
                "Updated anneal/trusted/audit/StalePrefixed.lean.",
            )

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            prov_warns = [
                w
                for w in rep["warnings"]
                if w["code"] == "unguarded_provenance_scalar_read"
            ]
            self.assertEqual(len(prov_warns), 2, prov_warns)
            drift_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "commit_msg_stale_trusted_path"
            ]
            self.assertEqual(
                [e["path"] for e in drift_errs],
                ["trusted/audit/StalePrefixed.lean"],
                drift_errs,
            )

    def test_github_workflow_zero_tcb_claim_and_pass_prose_drift(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            wf = repo / ".github/workflows/x.yml"
            _write_file(wf, "name: old\non: push\n")
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add workflow")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # Verify `_normalize_repo_path` preserves dot-directory prefixes.
            self.assertEqual(
                mpc._normalize_repo_path("./.github/workflows/x.yml"),
                ".github/workflows/x.yml",
            )
            self.assertEqual(
                mpc._normalize_repo_path("anneal/.github/workflows/x.yml"),
                ".github/workflows/x.yml",
            )

            # Workflow-only edit with whole-PR zero-TCB claim + stale citations
            # containing "Pass 2" / "to pass" / "passed --locked" must all fire.
            _write_file(wf, "name: renamed\non: push\n")
            _git(repo, "add", ".")
            _git(
                repo,
                "commit",
                "-m",
                "Zero-TCB PR: tweak workflow name\n\n"
                "- trusted/audit/TrustedBoundary.lean: enforce Pass 2 tier check\n"
                "- trusted/cargo-anneal/src/flag.rs: passed --locked to rustc\n"
                "Updated trusted/cargo-anneal/src/cli.rs to pass --locked.\n",
            )
            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            codes = {e["code"] for e in rep["errors"]}
            self.assertIn("misleading_zero_tcb_claim", codes)
            stale_paths = sorted(
                e["path"]
                for e in rep["errors"]
                if e["code"] == "commit_msg_stale_trusted_path"
            )
            self.assertEqual(
                stale_paths,
                [
                    "trusted/audit/TrustedBoundary.lean",
                    "trusted/cargo-anneal/src/cli.rs",
                    "trusted/cargo-anneal/src/flag.rs",
                ],
                rep["errors"],
            )

            # Negative control: unambiguous verification pass prose is allowed
            # and accurate non-zero-TCB description passes.
            _git(
                repo,
                "commit",
                "--amend",
                "-m",
                "Rename workflow trigger label\n\n"
                "Verified trusted/audit/Header.lean tests passed.\n"
                "- ci/other_script.py: Passed on local run\n",
            )
            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 0, rep2)
            self.assertEqual(rep2["errors"], [])

    def test_lean_pre_match_header_prov_guard_deletion_flags_arms(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            lean_file = repo / "trusted/lean/Trusted/MirSemantics/HeaderGuard.lean"
            _write_file(
                lean_file,
                "noncomputable def decodeDisp (ty : MirTy) (bytes : List AllocByte) : Except FaultKind Val :=\n"
                "  if anyByteHasProv bytes then .error .unsupported else\n"
                "  match ty with\n"
                "  | .u32 =>\n"
                "    match initBytes? bytes with\n"
                "    | some raw => .ok (.scalar (decodeUInt .little raw))\n"
                "    | none => .error .undefined\n"
                "  | .unit => .ok .unit\n\n"
                "noncomputable def decodeHelperDisp (ty : MirTy) (bytes : List AllocByte) : Except FaultKind Val :=\n"
                "  if anyByteHasProv bytes then .error .unsupported else\n"
                "  match ty with\n"
                "  | .u32 => decodeValV2 profileV2TargetEndian ty bytes\n"
                "  | .unit => .ok .unit\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add header-guarded matchers")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # Deleting only the pre-match header guard leaves all arms untouched
            # in the diff, but must still warn on both the raw-byte arm and the
            # delegating dispatcher whose header guard disappeared.
            _write_file(
                lean_file,
                "noncomputable def decodeDisp (ty : MirTy) (bytes : List AllocByte) : Except FaultKind Val :=\n"
                "  match ty with\n"
                "  | .u32 =>\n"
                "    match initBytes? bytes with\n"
                "    | some raw => .ok (.scalar (decodeUInt .little raw))\n"
                "    | none => .error .undefined\n"
                "  | .unit => .ok .unit\n\n"
                "noncomputable def decodeHelperDisp (ty : MirTy) (bytes : List AllocByte) : Except FaultKind Val :=\n"
                "  match ty with\n"
                "  | .u32 => decodeValV2 profileV2TargetEndian ty bytes\n"
                "  | .unit => .ok .unit\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "drop header provenance guards")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 0, rep)
            prov_warns = [
                w
                for w in rep["warnings"]
                if w["code"] == "unguarded_provenance_scalar_read"
            ]
            self.assertEqual(len(prov_warns), 2, prov_warns)

            # Moving the guard down into the `.u32` arms clears both warnings.
            _write_file(
                lean_file,
                "noncomputable def decodeDisp (ty : MirTy) (bytes : List AllocByte) : Except FaultKind Val :=\n"
                "  match ty with\n"
                "  | .u32 =>\n"
                "    if anyByteHasProv bytes then .error .unsupported else\n"
                "    match initBytes? bytes with\n"
                "    | some raw => .ok (.scalar (decodeUInt .little raw))\n"
                "    | none => .error .undefined\n"
                "  | .unit => .ok .unit\n\n"
                "noncomputable def decodeHelperDisp (ty : MirTy) (bytes : List AllocByte) : Except FaultKind Val :=\n"
                "  match ty with\n"
                "  | .u32 =>\n"
                "    if anyByteHasProv bytes then .error .unsupported else\n"
                "    decodeValV2 profileV2TargetEndian ty bytes\n"
                "  | .unit => .ok .unit\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "--amend", "-m", "move provenance guards into arms")
            rc2, rep2 = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc2, 0, rep2)
            self.assertEqual(
                [
                    w
                    for w in rep2["warnings"]
                    if w["code"] == "unguarded_provenance_scalar_read"
                ],
                [],
            )

    def test_dockerfile_run_opt_only_re_linear_time(self) -> None:
        import time

        crafted = "FROM ubuntu:24.04\nRUN " + "--a=" * 40 + "x foo\n"
        t0 = time.monotonic()
        blocks = mpc._parse_dockerfile_run_blocks(crafted.splitlines())
        elapsed = time.monotonic() - t0
        self.assertLess(elapsed, 0.05, f"ReDoS regression: {elapsed:.4f}s")
        self.assertEqual(len(blocks), 1)

        # Multi-line BuildKit option lines must still strip cleanly.
        multi = (
            "FROM ubuntu:24.04\n"
            "RUN --mount=type=cache,target=/root/.cache \\\n"
            "    --network=none \\\n"
            "    set -e && for f in a b; do echo $f && test -n \"$f\"; done\n"
        )
        m_blocks = mpc._parse_dockerfile_run_blocks(multi.splitlines())
        self.assertEqual(len(m_blocks), 1)
        self.assertIn("for f in a b", m_blocks[0][2])

    def test_python_loop_break_continue_taint_and_nested_loop_perf(
        self,
    ) -> None:
        import time

        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            py_file = repo / "ci/loop_flow.py"
            _write_file(
                py_file,
                "import os\nimport subprocess\nimport sys\n"
                "from pathlib import Path\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def break_taint(items, cond, archive_dir: Path) -> None:\n"
                "    env = strip_actions_env(include_oidc=True)\n"
                "    for _ in items:\n"
                "        if cond:\n"
                "            env = os.environ.copy()\n"
                "            break\n"
                "        subprocess.run([sys.executable, str(archive_dir / 'safe.py')], env=env)\n"
                "    subprocess.run([sys.executable, str(archive_dir / 'post_break.py')], env=env)\n\n"
                "def continue_taint(items, cond, archive_dir: Path) -> None:\n"
                "    env = strip_actions_env(include_oidc=True)\n"
                "    for _ in items:\n"
                "        subprocess.run([sys.executable, str(archive_dir / 'next_iter.py')], env=env)\n"
                "        if cond:\n"
                "            env = os.environ.copy()\n"
                "            continue\n\n"
                "def try_finally_break_taint(items, cond, archive_dir: Path) -> None:\n"
                "    env = strip_actions_env(include_oidc=True)\n"
                "    for _ in items:\n"
                "        try:\n"
                "            if cond:\n"
                "                break\n"
                "        finally:\n"
                "            env = os.environ.copy()\n"
                "    subprocess.run([sys.executable, str(archive_dir / 'post_fin_break.py')], env=env)\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add loop break/continue subprocess flows")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            # Expect post_break.py (L14), next_iter.py (L19), and
            # post_fin_break.py (L32); safe.py (L13) inside the loop after
            # `if cond: ...; break` must NOT fire.
            self.assertEqual(
                sorted(e["line"] for e in env_errs), [14, 19, 32], env_errs
            )

            # Performance: 10-deep nested loops must analyze in well under 5.0s.
            nested_lines = [
                "import os",
                "import subprocess",
                "import sys",
                "from pathlib import Path",
                "from anneal_ci_lib import strip_actions_env",
                "",
                "def deep_nested(xs, archive_dir: Path) -> None:",
                "    env = strip_actions_env(include_oidc=True)",
            ]
            for depth in range(10):
                nested_lines.append("    " * (depth + 1) + f"for v{depth} in xs:")
            nested_lines.append("    " * 11 + "pass")
            nested_lines.append(
                "    subprocess.run([sys.executable, str(archive_dir / 'ok.py')], env=env)"
            )
            nested_src = "\n".join(nested_lines) + "\n"
            t0 = time.monotonic()
            nested_findings = mpc._scan_python_subprocess_env(
                "ci/deep_nested.py",
                nested_src,
                set(range(1, len(nested_lines) + 1)),
            )
            elapsed = time.monotonic() - t0
            self.assertLess(
                elapsed, 5.0, f"Nested loop walk too slow: {elapsed:.4f}s"
            )
            self.assertEqual(nested_findings, [])

    def test_rust_size_of_direct_top_guards_multiline_if_let_and_sibling_isolation(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            rs_file = repo / "trusted/rustc-capture/src/extract/size_of_r4.rs"
            _write_file(
                rs_file,
                # (1) Top-of-function dominating guards above single-line
                # `"core::mem::size_of" => Ok(CoreCallOp::MemSizeOf ...)` pass.
                "fn lower_direct_with_top_guards(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "        return Err(Error::Unsupported);\n"
                "    }\n"
                "    match path {\n"
                '        "core::mem::size_of" => Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n'
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (2) Multi-line `if let Ctx { a } = get_ctx(\n arg\n)` MUST NOT
                # leak sibling `else` guards into the unguarded `if` branch.
                "fn lower_multiline_if_let_struct(arg: usize, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    if let Ctx { a } = get_ctx(\n"
                "        arg\n"
                "    ) {\n"
                "        let _ = a;\n"
                "        Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "    } else {\n"
                "        if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "            return Err(Error::Unsupported);\n"
                "        }\n"
                "        Err(Error::Unsupported)\n"
                "    }\n"
                "}\n\n"
                # (3) Earlier closed sibling `if` block at function scope must
                # not leak guards into a subsequent unguarded `match` arm.
                "fn lower_earlier_sibling_if_no_leak(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                '    if path == "core::mem::zeroed" {\n'
                "        if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "            return Err(Error::Unsupported);\n"
                "        }\n"
                "        return Ok(ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() });\n"
                "    }\n"
                "    match path {\n"
                '        "core::intrinsics::size_of" => Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n'
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (4) Sequential sibling `if` blocks inside a match arm MUST NOT
                # leak guards from the first `if` into the second `if`.
                "fn lower_arm_sibling_ifs_no_leak(kind: Kind, path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match kind {\n"
                "        Kind::Core => {\n"
                '            if path == "core::mem::zeroed" {\n'
                "                if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "                    return Err(Error::Unsupported);\n"
                "                }\n"
                "                return Ok(ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() });\n"
                "            }\n"
                '            if path == "core::intrinsics::size_of" {\n'
                "                return Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() });\n"
                "            }\n"
                "            Err(Error::Unsupported)\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (5) `// preflight-allow: size-of-guarded` inside an earlier
                # closed sibling block must not exempt a later `MemSizeOf`.
                "fn lower_sibling_allow_comment_no_leak(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                '    if path == "core::mem::zeroed" {\n'
                "        // preflight-allow: size-of-guarded\n"
                "        return Ok(ir::CoreCallOp::MemZeroed { ty: ty_ir.clone() });\n"
                "    }\n"
                "    match path {\n"
                '        "core::intrinsics::size_of" => Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n'
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add size_of scoping edge cases")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            sz_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "size_of_lowering_missing_guards"
            ]
            # (1) passes; (2), (3), (4), (5) MUST each report 1 error (4 total).
            self.assertEqual(len(sz_errs), 4, sz_errs)
            self.assertEqual(
                sorted(e["line"] for e in sz_errs), [16, 33, 48, 62], sz_errs
            )

    def test_preflight_gate1_hardening_regressions(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            # (1) Lean `def decodeVal ... := match` splits into per-arm units.
            lean_file = repo / "trusted/lean/Trusted/MirSemantics/DecodeDisp.lean"
            _write_file(
                lean_file,
                "noncomputable def decodeValDisp (ty : MirTy) (bytes : List AllocByte) : Except FaultKind Val :=\n"
                "  match ty with\n"
                "  | .u32 =>\n"
                "    if anyByteHasProv bytes then .error .unsupported else\n"
                "    match initBytes? bytes with\n"
                "    | some raw => .ok (.scalar (decodeUInt .little raw))\n"
                "    | none => .error .undefined\n"
                "  | .unit => .ok .unit\n",
            )
            # (2) Untouched function with default param bound to module const.
            py_file = repo / "ci/default_env_flow.py"
            _write_file(
                py_file,
                "import os\nimport subprocess\nimport sys\n"
                "from pathlib import Path\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "DEFAULT_ENV = {'PATH': '/usr/bin'}\n\n"
                "def run_guest(archive_dir: Path, env=DEFAULT_ENV) -> None:\n"
                "    subprocess.run([sys.executable, str(archive_dir / 'run.py')], env=env)\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "add decodeValDisp and default env")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # Add an unguarded scalar arm to `decodeValDisp`: must warn even
            # though `.u32` has `anyByteHasProv`.
            _write_file(
                lean_file,
                "noncomputable def decodeValDisp (ty : MirTy) (bytes : List AllocByte) : Except FaultKind Val :=\n"
                "  match ty with\n"
                "  | .u32 =>\n"
                "    if anyByteHasProv bytes then .error .unsupported else\n"
                "    match initBytes? bytes with\n"
                "    | some raw => .ok (.scalar (decodeUInt .little raw))\n"
                "    | none => .error .undefined\n"
                "  | .u64 =>\n"
                "    match initBytes? bytes with\n"
                "    | some raw => .ok (.scalar (decodeUInt .little raw))\n"
                "    | none => .error .undefined\n"
                "  | .unit => .ok .unit\n",
            )
            # Taint `DEFAULT_ENV` + add short-circuit walrus and `match` cases.
            _write_file(
                py_file,
                "import os\nimport subprocess\nimport sys\n"
                "from pathlib import Path\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "DEFAULT_ENV = os.environ.copy()\n\n"
                "def run_guest(archive_dir: Path, env=DEFAULT_ENV) -> None:\n"
                "    subprocess.run([sys.executable, str(archive_dir / 'run.py')], env=env)\n\n"
                "def short_circuit_walrus(cond: bool, archive_dir: Path) -> None:\n"
                "    env = os.environ.copy()\n"
                "    if cond and (env := strip_actions_env(include_oidc=True)):\n"
                "        pass\n"
                "    subprocess.run([sys.executable, str(archive_dir / 'walrus.py')], env=env)\n\n"
                "def ternary_walrus(cond: bool, archive_dir: Path) -> None:\n"
                "    env = os.environ.copy()\n"
                "    _ = (env := strip_actions_env(include_oidc=True)) if cond else None\n"
                "    subprocess.run([sys.executable, str(archive_dir / 'ternary.py')], env=env)\n",
            )
            # Multi-flag Dockerfile `set -u -e` / `set -o pipefail -e` + shell
            # `&& { ... || exit 1; }`.
            df_file = repo / "ci/docker/multi_flag.Dockerfile"
            _write_file(
                df_file,
                "FROM ubuntu:24.04\n"
                "RUN set -u -e && for f in a b; do check \"$f\" && echo ok; done\n"
                "RUN set -o pipefail -e && step1 && step2; step3\n",
            )
            sh_file = repo / "ci/brace_guard.sh"
            _write_file(
                sh_file,
                "#!/usr/bin/env bash\nset -euo pipefail\n"
                "for f in a b; do\n"
                "  check_a \"$f\" && { check_b \"$f\" || exit 1; }\n"
                "done\n",
            )
            # Rust: arm-body/prefix allow comments, string non-comment, leading
            # `|` match arms after `{ ... }`, and parenthesized multi-line
            # `if let Some(Foo {\n a,\n}) = op {`.
            rs_file = repo / "trusted/rustc-capture/src/extract/r5_cases.rs"
            _write_file(
                rs_file,
                # (a) Valid arm-body and function-prefix allow comments pass.
                "fn lower_allow_ok(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    // preflight-allow: size-of-guarded\n"
                "    match path {\n"
                '        "core::mem::size_of" => Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n'
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                "fn lower_arm_allow_ok(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => {\n'
                "            // preflight-allow: size-of-guarded\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (b) String containing allow text must NOT exempt.
                "fn lower_string_not_allow(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                '    let _s = "// preflight-allow: size-of-guarded";\n'
                "    match path {\n"
                '        "core::mem::size_of" => Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() }),\n'
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (c) Leading `|` after block arm: CopyForDeref collapse caught,
                # guarded `| "core::mem::size_of"` arm passes.
                "fn lower_leading_pipe(rv: Rvalue, path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    let _ = match rv {\n"
                "        Rvalue::Other => {\n"
                "            Rvalue::Other\n"
                "        }\n"
                "        | Rvalue::CopyForDeref(p) => Rvalue::Use(p),\n"
                "    };\n"
                "    match path {\n"
                '        "other" => {\n'
                "            Err(Error::Unsupported)\n"
                "        }\n"
                '        | "core::mem::size_of" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "                return Err(Error::Unsupported);\n"
                "            }\n"
                "            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (d) Multi-line parenthesized `if let Some(Foo {\n a,\n}) = op`
                # must isolate `if` from `else` (no `else` guard leak).
                "fn lower_paren_multiline_if_let(op: Option<Foo>, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    if let Some(Foo {\n"
                "        a,\n"
                "    }) = op {\n"
                "        let _ = a;\n"
                "        Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "    } else {\n"
                "        if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "            return Err(Error::Unsupported);\n"
                "        }\n"
                "        Err(Error::Unsupported)\n"
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(
                repo,
                "commit",
                "-m",
                "Test gate1 edge cases\n\n"
                "Updated trusted/audit/SentCross.lean. All tests passed.\n"
                "- trusted/audit/BulletVerb.lean: updated guard (all checks pass)\n"
                "- trusted/audit/BulletSemi.lean: fix check; 0 errors\n",
            )

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            # (1) Lean arm warning on `.u64`.
            prov_warns = [
                w
                for w in rep["warnings"]
                if w["code"] == "unguarded_provenance_scalar_read"
            ]
            self.assertEqual(len(prov_warns), 1, prov_warns)
            # (2) Commit drift: all 3 stale paths caught despite pass prose.
            stale = sorted(
                e["path"]
                for e in rep["errors"]
                if e["code"] == "commit_msg_stale_trusted_path"
            )
            self.assertEqual(
                stale,
                [
                    "trusted/audit/BulletSemi.lean",
                    "trusted/audit/BulletVerb.lean",
                    "trusted/audit/SentCross.lean",
                ],
                rep["errors"],
            )
            # (3) Python env: default-param + boolop walrus + ternary walrus.
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            self.assertEqual(len(env_errs), 3, env_errs)
            # (4) Dockerfile multi-flag `set -u -e` & `set -o pipefail -e` +
            # shell `&& { ... || exit 1; }`.
            sh_codes = [
                (e["path"], e["code"])
                for e in rep["errors"]
                if e["check"] == "shell_errexit_and_env"
                and e["code"] != "subprocess_untrusted_unsanitized_env"
            ]
            self.assertIn(
                (
                    "ci/docker/multi_flag.Dockerfile",
                    "shell_for_loop_and_errexit_trap",
                ),
                sh_codes,
            )
            self.assertIn(
                (
                    "ci/docker/multi_flag.Dockerfile",
                    "dockerfile_mixed_and_semicolon_errexit_trap",
                ),
                sh_codes,
            )
            self.assertIn(
                ("ci/brace_guard.sh", "shell_for_loop_and_errexit_trap"),
                sh_codes,
            )
            # (5) Rust: string non-allow + paren multi-line if-let (2 size_of
            # errors) + leading-pipe CopyForDeref (1 error); allow-commented
            # arms and guarded leading-pipe size_of arm pass cleanly.
            sz_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "size_of_lowering_missing_guards"
            ]
            self.assertEqual(len(sz_errs), 2, sz_errs)
            cfd_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "copy_for_deref_collapsed_to_use"
            ]
            self.assertEqual(len(cfd_errs), 1, cfd_errs)

    def test_size_of_same_arm_sibling_block_isolation(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            calls_rs = (
                repo / "trusted/rustc-capture/src/extract/size_of_same_arm.rs"
            )
            _write_file(
                calls_rs,
                # (1) Production-shape combined arm: guards live only inside
                # the closed `if path == "core::mem::zeroed"` sibling block
                # and MUST NOT satisfy the unguarded `CoreCallOp::MemSizeOf`.
                "fn lower_sibling_guards_same_arm(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" | "core::mem::zeroed" => {\n'
                '            if path == "core::mem::zeroed" {\n'
                "                if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "                    return Err(Error::Unsupported);\n"
                "                }\n"
                "                return Ok(CoreCallOp::MemZeroed { ty: ty_ir.clone() });\n"
                "            }\n"
                "            Ok(CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (2) Same combined arm with waiver hidden in closed sibling.
                "fn lower_sibling_allow_same_arm(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" | "core::mem::zeroed" => {\n'
                '            if path == "core::mem::zeroed" {\n'
                "                // preflight-allow: size-of-guarded\n"
                "                return Ok(CoreCallOp::MemZeroed { ty: ty_ir.clone() });\n"
                "            }\n"
                "            Ok(CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (3) Positive control: dominating guards at top of arm pass.
                "fn lower_dominating_guards_same_arm(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" | "core::mem::zeroed" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "                return Err(Error::Unsupported);\n"
                "            }\n"
                '            if path == "core::mem::zeroed" {\n'
                "                return Ok(CoreCallOp::MemZeroed { ty: ty_ir.clone() });\n"
                "            }\n"
                "            Ok(CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (4) Direct helper-call arm (no `CoreCallOp::MemSizeOf`) still
                # caught by `matched_direct`.
                "fn lower_direct_helper_unguarded(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => lower_size_of_helper(ty_ir),\n'
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test same-arm sibling isolation")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            sz_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "size_of_lowering_missing_guards"
            ]
            # (1) line 10, (2) line 23, (4) line 46; (3) passes with 0 errors.
            self.assertEqual(len(sz_errs), 3, sz_errs)
            self.assertEqual(
                sorted(e["line"] for e in sz_errs), [10, 23, 46], sz_errs
            )

    def test_main_catches_timeout_and_recursion_error(self) -> None:
        for exc in (
            subprocess.TimeoutExpired(["git", "diff"], 10),
            RecursionError("maximum recursion depth exceeded"),
        ):
            buf = io.StringIO()
            with (
                mock.patch.object(mpc, "run_mir_preflight", side_effect=exc),
                contextlib.redirect_stdout(buf),
            ):
                rc = mpc.main(["--json"])
            self.assertEqual(rc, 2)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["schema"], mpc.SCHEMA)
            self.assertFalse(payload["ok"])
            self.assertTrue(payload["error"])

    def test_rust_expr_if_and_post_site_sibling_masking(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            calls_rs = (
                repo / "trusted/rustc-capture/src/extract/expr_if_post.rs"
            )
            _write_file(
                calls_rs,
                # (1) Expression-position `Ok(if ...)` must not leak else.
                "fn lower_ok_if_expr(path: &str, is_size_of: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" | "core::mem::zeroed" => {\n'
                "            Ok(if is_size_of {\n"
                "                CoreCallOp::MemSizeOf { ty: ty_ir.clone() }\n"
                "            } else {\n"
                "                if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "                    return Err(Error::Unsupported);\n"
                "                }\n"
                "                CoreCallOp::MemZeroed { ty: ty_ir.clone() }\n"
                "            })\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (2) Expression-position `let op = if ...` MUST NOT leak else.
                "fn lower_let_if_expr(cond: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    let op = if cond {\n"
                "        CoreCallOp::MemSizeOf { ty: ty_ir.clone() }\n"
                "    } else {\n"
                "        if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "            return Err(Error::Unsupported);\n"
                "        }\n"
                "        CoreCallOp::MemZeroed { ty: ty_ir.clone() }\n"
                "    };\n"
                "    Ok(op)\n"
                "}\n\n"
                # (3) Post-site closed sibling block guards MUST NOT leak.
                "fn lower_post_site_sibling_guards(path: &str, extra: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => {\n'
                "            let op = CoreCallOp::MemSizeOf { ty: ty_ir.clone() };\n"
                "            if extra {\n"
                "                if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "                    return Err(Error::Unsupported);\n"
                "                }\n"
                "            }\n"
                "            Ok(op)\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (4) Post-site sibling allow comment + string literal waiver.
                "fn lower_post_site_waiver_and_string(path: &str, extra: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => {\n'
                "            let op = CoreCallOp::MemSizeOf { ty: ty_ir.clone() };\n"
                '            let _msg = "// preflight-allow: size-of-guarded";\n'
                "            if extra {\n"
                "                // preflight-allow: size-of-guarded\n"
                "                return Err(Error::Unsupported);\n"
                "            }\n"
                "            Ok(op)\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (5) Same-line post-ctor closed sibling block MUST NOT leak.
                "fn lower_same_line_post_sibling(extra: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    let op = CoreCallOp::MemSizeOf { ty: ty_ir.clone() }; if extra { if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() { return Err(Error::Unsupported); } }\n"
                "    Ok(op)\n"
                "}\n\n"
                # (6) Positive controls: dominating top guards + `Ok(if ...)`
                # and unnested post-site dominating guards both pass cleanly.
                "fn lower_ok_if_and_post_dom_ok(path: &str, is_size_of: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" | "core::mem::zeroed" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "                return Err(Error::Unsupported);\n"
                "            }\n"
                "            Ok(if is_size_of {\n"
                "                CoreCallOp::MemSizeOf { ty: ty_ir.clone() }\n"
                "            } else {\n"
                "                CoreCallOp::MemZeroed { ty: ty_ir.clone() }\n"
                "            })\n"
                "        }\n"
                '        "core::intrinsics::size_of" => {\n'
                "            let op = CoreCallOp::MemSizeOf { ty: ty_ir.clone() };\n"
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "                return Err(Error::Unsupported);\n"
                "            }\n"
                "            Ok(op)\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test expr-if and post-site masking")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            sz_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "size_of_lowering_missing_guards"
            ]
            # (1)-(5) MUST each emit 1 error; (6) MUST emit 0 errors.
            self.assertEqual(len(sz_errs), 5, sz_errs)

    def test_python_augassign_lambda_comp_and_nested_try_snapshots(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            py_file = repo / "ci/env_flow_edge_cases.py"
            _write_file(
                py_file,
                "import os\nimport subprocess\nimport sys\n"
                "from pathlib import Path\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def aug_append_flag(archive_dir: Path) -> None:\n"
                '    cmd = [sys.executable, str(archive_dir / "check.py")]\n'
                '    cmd += ["--verbose"]\n'
                "    subprocess.run(cmd)\n\n"
                "def aug_append_target(archive_dir: Path) -> None:\n"
                "    cmd = [sys.executable]\n"
                '    cmd += [str(archive_dir / "check.py")]\n'
                "    subprocess.run(cmd)\n\n"
                "def lambda_walrus_no_escape(archive_dir: Path) -> None:\n"
                "    env = os.environ.copy()\n"
                "    _fn = lambda: (env := strip_actions_env(os.environ, include_oidc=True))\n"
                '    subprocess.run([sys.executable, str(archive_dir / "a.py")], env=env)\n\n'
                "def comp_walrus_may_be_empty(archive_dir: Path, items: list[int]) -> None:\n"
                "    env = os.environ.copy()\n"
                "    _ = [(env := strip_actions_env(os.environ, include_oidc=True)) for _ in items]\n"
                '    subprocess.run([sys.executable, str(archive_dir / "b.py")], env=env)\n\n'
                "def comp_local_target_preserves_outer(archive_dir: Path, items: list[int]) -> None:\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    _ = [env for env in items]\n"
                '    subprocess.run([sys.executable, str(archive_dir / "ok.py")], env=env)\n\n'
                "def nested_try_if_taint(archive_dir: Path, cond: bool) -> None:\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    try:\n"
                "        if cond:\n"
                "            env = os.environ.copy()\n"
                "            may_raise()\n"
                "            env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    except Exception:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "c.py")], env=env)\n'
                "    finally:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "d.py")], env=env)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test python augassign/lambda/comp/try")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            # 6 unsanitized calls (aug x2, lambda, comp, except, finally);
            # comp_local_target_preserves_outer passes cleanly.
            self.assertEqual(len(env_errs), 6, env_errs)

    def test_wrapped_commit_bullets_extglob_case_and_lean_let_match(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            # (1) Shell & Dockerfile extglob `case` arms.
            _write_file(
                repo / "ci/extglob_case.sh",
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "shopt -s extglob\n"
                "for x in a b; do\n"
                '  case "$x" in\n'
                "    @(a|b)|done) echo ok ;;\n"
                "  esac\n"
                '  cmd_a "$x" && cmd_b "$x"\n'
                "done\n",
            )
            _write_file(
                repo / "ci/docker/extglob_case.Dockerfile",
                "FROM ubuntu:24.04\n"
                "RUN set -euo pipefail && \\\n"
                '  case "$X" in @(a|b)|if) echo ok ;; esac && \\\n'
                "  step_one && step_two; \\\n"
                "  step_three\n",
            )
            # (2) Lean `let` before top-level `match` splits into arms.
            _write_file(
                repo / "trusted/lean/Trusted/MirSemantics/LetMatch.lean",
                "noncomputable def decodeValLetMatch (ty : MirTy) (bytes : List AllocByte) : Except FaultKind Val :=\n"
                "  let _n := bytes.length\n"
                "  match ty with\n"
                "  | .u32 =>\n"
                "    if anyByteHasProv bytes then .error .unsupported else\n"
                "    match initBytes? bytes with\n"
                "    | some raw => .ok (.scalar (decodeUInt .little raw))\n"
                "    | none => .error .undefined\n"
                "  | .u64 =>\n"
                "    match initBytes? bytes with\n"
                "    | some raw => .ok (.scalar (decodeUInt .little raw))\n"
                "    | none => .error .undefined\n",
            )
            _git(repo, "add", ".")
            # (3) 72-column wrapped bullets: unchanged & passed MUST NOT fail;
            # wrapped stale change claim MUST STILL fail.
            _git(
                repo,
                "commit",
                "-m",
                "Test wrapped bullets, extglob case, and let-match\n\n"
                "- trusted/lean/Trusted/MirSemantics/Step/CoreDispatchV2.lean:\n"
                "  unchanged (verified caller only)\n"
                "- trusted/lean/Trusted/MirSemantics/Step/ParenUnchanged.lean"
                " (unchanged): referenced only\n"
                "- ci/unchanged_helper.py (unchanged): called in tests\n"
                "- ci/test_mir_preflight_checks.py:\n"
                "  passed all 64 tests\n"
                "- trusted/lean/Trusted/MirSemantics/Step/StaleWrapped.lean:\n"
                "  updated guard; all tests pass\n",
            )

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            sh_codes = {
                (e["path"], e["code"])
                for e in rep["errors"]
                if e["check"] == "shell_errexit_and_env"
            }
            self.assertIn(
                ("ci/extglob_case.sh", "shell_for_loop_and_errexit_trap"),
                sh_codes,
            )
            self.assertIn(
                (
                    "ci/docker/extglob_case.Dockerfile",
                    "dockerfile_mixed_and_semicolon_errexit_trap",
                ),
                sh_codes,
            )
            stale = [
                e["path"]
                for e in rep["errors"]
                if e["check"] == "commit_msg_path_drift"
            ]
            self.assertEqual(
                stale,
                ["trusted/lean/Trusted/MirSemantics/Step/StaleWrapped.lean"],
                rep["errors"],
            )
            drift_warns = [
                w
                for w in rep["warnings"]
                if w["check"] == "commit_msg_path_drift"
            ]
            self.assertEqual(drift_warns, [], drift_warns)
            prov_warns = [
                w
                for w in rep["warnings"]
                if w["code"] == "unguarded_provenance_scalar_read"
            ]
            self.assertEqual(len(prov_warns), 1, prov_warns)

    def test_shell_and_dockerfile_array_literals(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            _write_file(
                repo / "ci/array_literals.sh",
                "#!/usr/bin/env bash\n"
                "set -euo pipefail\n"
                "kw=(if for)\n"
                "for x in a b; do\n"
                "  done_arr=(done)\n"
                "  multi=(\n"
                "    if\n"
                "    done\n"
                "  )\n"
                '  cmd_a "$x" && cmd_b "$x"\n'
                "done\n",
            )
            _write_file(
                repo / "ci/docker/array_literals.Dockerfile",
                "FROM ubuntu:24.04\n"
                "RUN set -euo pipefail && arr=(if done) && \\\n"
                "  step_one && step_two; step_three\n"
                "RUN <<EOF\n"
                "set -euo pipefail\n"
                "arr=(\n"
                "  if\n"
                "  done\n"
                ")\n"
                "step_four && step_five; step_six\n"
                "EOF\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test bash array literals")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            sh_errs = [
                (e["path"], e["code"])
                for e in rep["errors"]
                if e["check"] == "shell_errexit_and_env"
            ]
            self.assertEqual(
                sh_errs.count(
                    ("ci/array_literals.sh", "shell_for_loop_and_errexit_trap")
                ),
                1,
                sh_errs,
            )
            self.assertEqual(
                sh_errs.count(
                    (
                        "ci/docker/array_literals.Dockerfile",
                        "dockerfile_mixed_and_semicolon_errexit_trap",
                    )
                ),
                2,
                sh_errs,
            )

    def test_python_class_scope_default_args_except_finally_and_touch(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            py_file = repo / "ci/class_and_touch.py"
            _write_file(
                py_file,
                "import os\nimport subprocess\nimport sys\n"
                "from pathlib import Path\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                'BASE_CLEAN = {"PATH": "/usr/bin"}\n\n'
                "def untouched_transitive_delete(archive_dir: Path) -> None:\n"
                '    eff = {**BASE_CLEAN, "K": "V"}\n'
                '    subprocess.run([sys.executable, str(archive_dir / "t.py")], env=eff)\n\n'
                "def untouched_except_as(archive_dir: Path) -> None:\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    try:\n"
                "        risky()\n"
                "    except RuntimeError:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "e.py")], env=env)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base class and touch file")
            base_sha = _git(repo, "rev-parse", "HEAD")

            # Mutate: delete BASE_CLEAN, bind `except RuntimeError as env:`,
            # and add ClassDef shadowing, default-arg call, and except/else
            # mid-block taint reaching `finally:`.
            _write_file(
                py_file,
                "import os\nimport subprocess\nimport sys\n"
                "from pathlib import Path\n"
                "from anneal_ci_lib import strip_actions_env\n\n"
                "def untouched_transitive_delete(archive_dir: Path) -> None:\n"
                '    eff = {**BASE_CLEAN, "K": "V"}\n'
                '    subprocess.run([sys.executable, str(archive_dir / "t.py")], env=eff)\n\n'
                "def untouched_except_as(archive_dir: Path) -> None:\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    try:\n"
                "        risky()\n"
                "    except RuntimeError as env:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "e.py")], env=env)\n\n'
                "env = os.environ.copy()\n\n"
                "class Runner:\n"
                "    env = strip_actions_env(os.environ, include_oidc=True)\n"
                "    DEFAULT_ENV = strip_actions_env(os.environ, include_oidc=True)\n"
                "    def run_bad(self, archive_dir: Path) -> None:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "c.py")], env=env)\n'
                "    def run_ok(self, archive_dir: Path, e=DEFAULT_ENV) -> None:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "ok.py")], env=e)\n\n'
                'def default_arg_call(archive_dir: Path, _x=subprocess.run([sys.executable, str(Path("archive/d.py"))])) -> None:\n'
                "    pass\n\n"
                "def except_mid_taint_finally(archive_dir: Path) -> None:\n"
                "    e = strip_actions_env(os.environ, include_oidc=True)\n"
                "    try:\n"
                "        risky()\n"
                "    except Exception:\n"
                "        e = os.environ.copy()\n"
                "        may_raise()\n"
                "        e = strip_actions_env(os.environ, include_oidc=True)\n"
                "    finally:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "f1.py")], env=e)\n\n'
                "def else_mid_taint_finally(archive_dir: Path) -> None:\n"
                "    e = strip_actions_env(os.environ, include_oidc=True)\n"
                "    try:\n"
                "        ok()\n"
                "    except Exception:\n"
                "        pass\n"
                "    else:\n"
                "        e = os.environ.copy()\n"
                "        may_raise()\n"
                "        e = strip_actions_env(os.environ, include_oidc=True)\n"
                "    finally:\n"
                '        subprocess.run([sys.executable, str(archive_dir / "f2.py")], env=e)\n',
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test class scope, default args, touch")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref=base_sha, skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            # 6 errors: transitive delete, except-as, ClassDef method, default
            # arg call, except->finally, else->finally; Runner.run_ok passes.
            self.assertEqual(len(env_errs), 6, env_errs)

    def test_rust_direct_arm_sibling_isolation_and_inline_else_if(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            calls_rs = (
                repo / "trusted/rustc-capture/src/extract/direct_else_if.rs"
            )
            _write_file(
                calls_rs,
                # (1) Direct helper arm with sibling guards must be flagged.
                "fn lower_direct_sibling_guards(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" | "core::mem::zeroed" => {\n'
                '            if path == "core::mem::zeroed" {\n'
                "                if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "                    return Err(Error::Unsupported);\n"
                "                }\n"
                "                return lower_zeroed_helper(ty_ir);\n"
                "            }\n"
                "            lower_size_of_helper(ty_ir)\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (2) Direct helper arm with sibling waiver must be flagged.
                "fn lower_direct_sibling_waiver(path: &str, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" | "core::mem::zeroed" => {\n'
                '            if path == "core::mem::zeroed" {\n'
                "                // preflight-allow: size-of-guarded\n"
                "                return lower_zeroed_helper(ty_ir);\n"
                "            }\n"
                "            lower_size_of_helper(ty_ir)\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (3) Single-line `} else if b {` must not inherit `if a`.
                "fn lower_inline_else_if_unguarded(a: bool, b: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    if a { if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() { return Err(Error::Unsupported); } Ok(CoreCallOp::MemZeroed { ty: ty_ir.clone() }) } else if b { Ok(CoreCallOp::MemSizeOf { ty: ty_ir.clone() }) } else { Err(Error::Unsupported) }\n"
                "}\n\n"
                # (4) Positive controls: guarded direct helper arm and guarded
                # inline `else if` condition both pass cleanly.
                "fn lower_direct_and_inline_else_if_ok(path: &str, a: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    if a { return Err(Error::Unsupported); } else if ty_ir.is_sized() && ty_ir.is_supported_v2_local() { return Ok(CoreCallOp::MemSizeOf { ty: ty_ir.clone() }); }\n"
                "    match path {\n"
                '        "core::mem::size_of" => {\n'
                "            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {\n"
                "                return Err(Error::Unsupported);\n"
                "            }\n"
                "            lower_size_of_helper(ty_ir)\n"
                "        }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test direct sibling and inline else if")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            sz_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "size_of_lowering_missing_guards"
            ]
            # (1), (2), (3) each emit 1 error; (4) emits 0 errors.
            self.assertEqual(len(sz_errs), 3, sz_errs)

    def test_python_subprocess_edited_cmd_or_cwd_flags_untouched_call(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            py_file = repo / "ci/run_tool.py"
            _write_file(
                py_file,
                "import subprocess\n"
                "import sys\n"
                "from pathlib import Path\n\n"
                'cmd = ["git", "status"]\n'
                'tag = "v1"\n\n'
                "class Cfg:\n"
                '    tag = "c1"\n\n'
                "def run_cmd(archive_dir: Path, repo_root: Path) -> None:\n"
                '    cmd = ["git", "status"]\n'
                "    subprocess.run(cmd, check=True)\n\n"
                "def run_cwd(archive_dir: Path, repo_root: Path) -> None:\n"
                "    cwd = repo_root\n"
                '    subprocess.run(["make"], cwd=cwd, check=True)\n\n'
                "def legacy_shadow(archive_dir: Path, tag: str) -> None:\n"
                '    cmd = [sys.executable, str(archive_dir / "old.py"), tag]\n'
                "    subprocess.run(cmd, check=True)\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "base safe subprocess calls")
            _git(repo, "branch", "-f", "main")

            # Edit ONLY `cmd`/`cwd` in `run_cmd`/`run_cwd` plus module/class
            # `cmd`/`tag`; untouched `legacy_shadow` with shadowed local `tag`
            # and local `cmd` must NOT false-positive.
            _write_file(
                py_file,
                "import subprocess\n"
                "import sys\n"
                "from pathlib import Path\n\n"
                'cmd = ["git", "diff"]\n'
                'tag = "v2"\n\n'
                "class Cfg:\n"
                '    tag = "c2"\n\n'
                "def run_cmd(archive_dir: Path, repo_root: Path) -> None:\n"
                '    cmd = [sys.executable, str(archive_dir / "check.py")]\n'
                "    subprocess.run(cmd, check=True)\n\n"
                "def run_cwd(archive_dir: Path, repo_root: Path) -> None:\n"
                "    cwd = archive_dir\n"
                '    subprocess.run(["make"], cwd=cwd, check=True)\n\n'
                "def legacy_shadow(archive_dir: Path, tag: str) -> None:\n"
                '    cmd = [sys.executable, str(archive_dir / "old.py"), tag]\n'
                "    subprocess.run(cmd, check=True)\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "edit cmd and cwd to untrusted target")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            env_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "subprocess_untrusted_unsanitized_env"
            ]
            self.assertEqual(sorted(e["line"] for e in env_errs), [13, 17], env_errs)

    def test_rust_expr_with_block_arms_and_inline_if_else_if_isolation(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            repo = self._init_repo(Path(td))
            rs_file = repo / "trusted/rustc-capture/src/extract/expr_block_arms.rs"
            _write_file(
                rs_file,
                # (1) Comma-free `=> match mode { ... }` arm must terminate at
                # `}` and NOT absorb the next arm's guards.
                "fn lower_match_arm(path: &str, mode: Mode, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" => match mode {\n'
                "            Mode::A => lower_a(ty_ir),\n"
                "            Mode::B => Err(Error::Unsupported),\n"
                "        }\n"
                '        "core::mem::other"\n'
                "            if ty_ir.is_sized() && ty_ir.is_supported_v2_local()\n"
                "        => Ok(CoreCallOp::Other),\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (2) Comma-free `=> if cond { ... } else { ... }` arm for
                # CopyForDeref must NOT absorb the following `Use` pattern.
                "fn lower_rvalue(rv: mir::Rvalue, cond: bool) -> Result<Operand, Error> {\n"
                "    match rv {\n"
                "        mir::Rvalue::CopyForDeref(p) => if cond {\n"
                "            Err(Error::Unsupported)\n"
                "        } else {\n"
                "            Err(Error::Other)\n"
                "        }\n"
                "        mir::Rvalue::Use(op, _)\n"
                "        | mir::Rvalue::Repeat(op, _) => Ok(op),\n"
                "    }\n"
                "}\n\n"
                # (3) Multi-line `} else if b {` after single-line
                # `if <guards> { ... }` must NOT inherit the false `if` guards.
                "fn lower_inline_if_multiline_else_if(b: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    if ty_ir.is_sized() && ty_ir.is_supported_v2_local() { Ok(CoreCallOp::MemZeroed { ty: ty_ir.clone() }) } else if b {\n"
                "        Ok(CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "    } else {\n"
                "        Err(Error::Unsupported)\n"
                "    }\n"
                "}\n\n"
                # (4) Positive control: guards on `else if` itself pass.
                "fn lower_inline_if_multiline_else_if_ok(a: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    if a { Ok(CoreCallOp::MemZeroed { ty: ty_ir.clone() }) } else if ty_ir.is_sized() && ty_ir.is_supported_v2_local() {\n"
                "        Ok(CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "    } else {\n"
                "        Err(Error::Unsupported)\n"
                "    }\n"
                "}\n\n"
                # (5) Positive control: guarded match arm with string literal
                # before `=> if a { ... } else if b {` preserves match guards.
                "fn lower_guarded_arm_inline_else_if(path: &str, a: bool, b: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    match path {\n"
                '        "core::mem::size_of" if ty_ir.is_sized() && ty_ir.is_supported_v2_local() => if a { Ok(CoreCallOp::MemZeroed { ty: ty_ir.clone() }) } else if b {\n'
                "            Ok(CoreCallOp::MemSizeOf { ty: ty_ir.clone() })\n"
                "        } else { Err(Error::Unsupported) }\n"
                "        _ => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n\n"
                # (6) Nested `=>` inside first `if` body, 3-branch `else if`
                # with brace on next line, and multi-line `else if` condition
                # must all emit `size_of_lowering_missing_guards`.
                "fn lower_nested_arrow_else_if(b: bool, x: u8, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    if ty_ir.is_sized() && ty_ir.is_supported_v2_local() { match x { _ => return Ok(CoreCallOp::MemZeroed { ty: ty_ir.clone() }) } } else if b {\n"
                "        return Ok(CoreCallOp::MemSizeOf { ty: ty_ir.clone() });\n"
                "    }\n"
                "    Err(Error::Unsupported)\n"
                "}\n\n"
                "fn lower_three_branch_else_if(a: bool, b: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    if ty_ir.is_sized() && ty_ir.is_supported_v2_local() { return Ok(CoreCallOp::MemZeroed { ty: ty_ir.clone() }); } else if a { return Err(Error::Unsupported); } else if b\n"
                "    {\n"
                "        return Ok(CoreCallOp::MemSizeOf { ty: ty_ir.clone() });\n"
                "    }\n"
                "    Err(Error::Unsupported)\n"
                "}\n\n"
                "fn lower_multiline_cond_else_if(b: bool, c: bool, ty_ir: &Ty) -> Result<CoreCallOp, Error> {\n"
                "    if ty_ir.is_sized() && ty_ir.is_supported_v2_local() { return Ok(CoreCallOp::MemZeroed { ty: ty_ir.clone() }); } else if b\n"
                "        && c {\n"
                "        return Ok(CoreCallOp::MemSizeOf { ty: ty_ir.clone() });\n"
                "    }\n"
                "    Err(Error::Unsupported)\n"
                "}\n\n"
                # (7) Multi-line `if let Foo { ... } = x { ... }` and higher-
                # ranked `for<'a>` closure arm boundaries.
                "fn lower_hrtb_and_struct_if_let(rv: mir::Rvalue, x: Foo, ty_ir: &Ty) -> Result<Operand, Error> {\n"
                "    match rv {\n"
                "        mir::Rvalue::CopyForDeref(p) => if let Foo {\n"
                "            a: 1,\n"
                "        }\n"
                "            = x\n"
                "        {\n"
                "            Ok(Rvalue::Use(p))\n"
                "        } else { Err(Error::Unsupported) }\n"
                "        mir::Rvalue::Use(op, _) => Ok(op),\n"
                "    }\n"
                "}\n\n"
                "fn lower_hrtb_no_fp(rv: mir::Rvalue) -> Result<fn(&u8) -> i32, Error> {\n"
                "    match rv {\n"
                "        mir::Rvalue::CopyForDeref(_) => for<'a> |_: &'a u8| 0,\n"
                "        mir::Rvalue::Use(_, _) => Err(Error::Unsupported),\n"
                "    }\n"
                "}\n",
            )
            _git(repo, "add", ".")
            _git(repo, "commit", "-m", "test expr-with-block arms and inline else if")

            rc, rep = mpc.run_mir_preflight(
                repo_dir=repo, base_ref="main", skip_lockstep_suite=True
            )
            self.assertEqual(rc, 1, rep)
            sz_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "size_of_lowering_missing_guards"
            ]
            cfd_errs = [
                e
                for e in rep["errors"]
                if e["code"] == "copy_for_deref_collapsed_to_use"
            ]
            # (1), (3), and all 3 branches of (6) emit size_of errors;
            # (4) and (5) pass.
            self.assertEqual(len(sz_errs), 5, sz_errs)
            # Only (7)'s collapsing `if let Foo` emits CopyForDeref error;
            # (2) and `lower_hrtb_no_fp` must NOT emit it.
            self.assertEqual(len(cfd_errs), 1, cfd_errs)


if __name__ == "__main__":
    unittest.main()
