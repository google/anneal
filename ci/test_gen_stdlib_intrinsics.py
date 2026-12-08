#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/gen_stdlib_intrinsics.py` and `ci/stdlib_intrinsics.toml`."""

from __future__ import annotations

import contextlib
import dataclasses
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

CI_DIR = Path(__file__).resolve().parent
REPO_ROOT = CI_DIR.parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import check_guard_mutation as cgm  # noqa: E402
import gen_stdlib_intrinsics as gen  # noqa: E402


class TestGenStdlibIntrinsics(unittest.TestCase):
    def test_live_repo_check_passes(self) -> None:
        reg_path = REPO_ROOT / "ci/stdlib_intrinsics.toml"
        specs, errors = gen.check_against_repo(REPO_ROOT, reg_path)
        self.assertEqual(errors, [])
        specs_loaded, excluded, load_errors = gen.load_registry(reg_path)
        self.assertEqual(load_errors, [])
        self.assertEqual(len(specs_loaded), len(specs))

        impl = [s for s in specs if s.status == "implemented"]
        plan = [s for s in specs if s.status == "planned"]
        self.assertGreater(len(specs), 0)
        self.assertGreater(len(impl), 0)

        lean_live = set(
            gen.lean_inductive_ctors(
                [REPO_ROOT / "trusted/lean/Trusted/MirAst/Terminators.lean"],
                "CoreCallOp",
            )
            or []
        )
        ir_src = (
            REPO_ROOT / "trusted/rustc-capture/src/ir/terminators.rs"
        ).read_text(encoding="utf-8")
        rust_live = set(gen.rust_enum_variants(ir_src, "CoreCallOp") or [])
        self.assertGreater(len(lean_live), 0)
        self.assertEqual(len(lean_live), len(rust_live))

        impl_lean = {s.lean_ctor for s in impl}
        excl_lean = {e.lean_ctor for e in excluded}
        plan_lean = {s.lean_ctor for s in plan}
        self.assertTrue(impl_lean.isdisjoint(excl_lean))
        self.assertEqual(impl_lean | excl_lean, lean_live)
        self.assertTrue(plan_lean.isdisjoint(lean_live))

        impl_rust = {s.rust_variant for s in impl}
        excl_rust = {e.rust_variant for e in excluded}
        plan_rust = {s.rust_variant for s in plan}
        self.assertTrue(impl_rust.isdisjoint(excl_rust))
        self.assertEqual(impl_rust | excl_rust, rust_live)
        self.assertTrue(plan_rust.isdisjoint(rust_live))

    def test_cli_check_json_and_dry_run_determinism(self) -> None:
        buf_check = io.StringIO()
        with contextlib.redirect_stdout(buf_check):
            rc = gen.main(["--check", "--json"])
        self.assertEqual(rc, 0)
        summary = json.loads(buf_check.getvalue())
        self.assertEqual(summary["status"], "ok")
        self.assertEqual(
            summary["total"], summary["implemented"] + summary["planned"]
        )

        buf_a = io.StringIO()
        with contextlib.redirect_stdout(buf_a):
            rc_a = gen.main(["--dry-run", "--status", "planned", "--json"])
        self.assertEqual(rc_a, 0)
        payload = json.loads(buf_a.getvalue())
        self.assertEqual(payload["count"], summary["planned"])
        self.assertEqual(len(payload["guard_mutation_stubs"]), summary["planned"])

        # Independent subprocesses under distinct pinned PYTHONHASHSEEDs must
        # emit byte-identical dry-run output. Strip ambient PYTHON* env vars
        # and pass `-s -P -B` (not `-I`, which implies `-E` and ignores
        # PYTHONHASHSEED).
        script = str(CI_DIR / "gen_stdlib_intrinsics.py")
        base_env = {
            k: v for k, v in os.environ.items() if not k.startswith("PYTHON")
        }
        outs = []
        seed_hashes = []
        for seed in ("1", "2"):
            env = dict(base_env)
            env["PYTHONHASHSEED"] = seed
            probe = subprocess.run(
                [
                    sys.executable,
                    "-s",
                    "-P",
                    "-B",
                    "-c",
                    "print(hash('anneal-seed-probe'))",
                ],
                env=env,
                capture_output=True,
                text=True,
                check=True,
            )
            seed_hashes.append(probe.stdout.strip())
            proc = subprocess.run(
                [
                    sys.executable,
                    "-s",
                    "-P",
                    "-B",
                    script,
                    "--dry-run",
                    "--json",
                ],
                env=env,
                capture_output=True,
                text=True,
                check=True,
            )
            outs.append(proc.stdout)
        self.assertNotEqual(seed_hashes[0], seed_hashes[1])
        self.assertEqual(outs[0], outs[1])

    def test_dry_run_single_op_snippets(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = gen.main(["--dry-run", "--op", "ptr_offset", "--json"])
        self.assertEqual(rc, 0)
        data = json.loads(buf.getvalue())
        self.assertEqual(data["ids"], ["ptr_offset"])
        self.assertEqual(
            data["lean_terminators"],
            ["  | ptrOffset (mutability : Mutability) (pointee : MirTy)"],
        )
        self.assertEqual(
            data["rust_ir_variants"],
            ["    PtrOffset { mutability: Mutability, pointee: Ty },"],
        )
        self.assertEqual(
            data["rust_ast_nodes_arms"],
            ["CoreCallOp::PtrOffset { pointee, .. } => 1 + pointee.ast_nodes(),"],
        )
        self.assertIn(
            "Trusted.MirAst.CoreCallOp.ptrOffset",
            data["rust_lean_emitter_arms"][0],
        )
        self.assertEqual(
            data["taxonomy_entries"],
            {
                "ir:CoreCallOp::PtrOffset": "term_call_core_scalar_cmp_mem_option",
                "lean:CoreCallOp::ptrOffset": "term_call_core_scalar_cmp_mem_option",
            },
        )

    def test_rejects_unknown_op_filter(self) -> None:
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            rc = gen.main(["--dry-run", "--op", "nonexistent_op"])
        self.assertEqual(rc, 1)
        self.assertIn("nonexistent_op", err.getvalue())

    def test_schema_rejects_mismatched_casing_and_duplicates(self) -> None:
        bad_toml = """
schema_version = 1

[[intrinsics]]
id = "bad_case"
tier = "tier2_intrinsic"
status = "planned"
category = "raw_ptr"
lean_ctor = "wrongName"
rust_variant = "BadCase"
rust_style = "unit"
taxonomy_construct = "term_call_core_scalar_cmp_mem_option"
rust_paths = ["core::ptr::bad_case"]
can_panic = false
diverges = false
requires_unsafe = true
tier1_ineligible_reason = "Needs raw pointer provenance semantics."
params = []

[[intrinsics]]
id = "bad_case"
tier = "tier2_intrinsic"
status = "planned"
category = "raw_ptr"
lean_ctor = "badCase"
rust_variant = "BadCase"
rust_style = "unit"
taxonomy_construct = "term_call_core_scalar_cmp_mem_option"
rust_paths = ["core::ptr::bad_case"]
can_panic = false
diverges = false
requires_unsafe = true
tier1_ineligible_reason = "Needs raw pointer provenance semantics."
params = []
"""
        with tempfile.TemporaryDirectory() as td:
            reg = Path(td) / "bad.toml"
            reg.write_text(bad_toml, encoding="utf-8")
            _, errors = gen.load_and_validate_registry(reg)
        self.assertTrue(
            any("must match lowerCamelCase" in e for e in errors), errors
        )
        self.assertTrue(any("duplicate id" in e for e in errors), errors)
        self.assertTrue(any("duplicate rust_variant" in e for e in errors), errors)

    def test_check_rejects_stale_planned_and_missing_implemented(self) -> None:
        stale_planned = """
schema_version = 1

[[intrinsics]]
id = "slice_len"
tier = "tier2_intrinsic"
status = "planned"
category = "slice_intrinsic"
lean_ctor = "sliceLen"
rust_variant = "SliceLen"
rust_style = "unit"
taxonomy_construct = "term_call_core_slice_ops"
rust_paths = ["core::slice::<impl [T]>::len"]
can_panic = false
diverges = false
requires_unsafe = false
tier1_ineligible_reason = "Reads wide-pointer slice metadata directly."
params = []
"""
        missing_impl = """
schema_version = 1

[[intrinsics]]
id = "ptr_ghost"
tier = "tier2_intrinsic"
status = "implemented"
category = "raw_ptr"
lean_ctor = "ptrGhost"
rust_variant = "PtrGhost"
rust_style = "unit"
taxonomy_construct = "term_call_core_scalar_cmp_mem_option"
rust_paths = ["core::ptr::ghost"]
can_panic = false
diverges = false
requires_unsafe = true
tier1_ineligible_reason = "Hypothetical unimplemented raw pointer op."
params = []
"""
        with tempfile.TemporaryDirectory() as td:
            stale_p = Path(td) / "stale.toml"
            stale_p.write_text(stale_planned, encoding="utf-8")
            _, stale_errs = gen.check_against_repo(REPO_ROOT, stale_p)
            self.assertTrue(
                any("already exists as Lean ctor" in e for e in stale_errs),
                stale_errs,
            )

            miss_p = Path(td) / "miss.toml"
            miss_p.write_text(missing_impl, encoding="utf-8")
            _, miss_errs = gen.check_against_repo(REPO_ROOT, miss_p)
            self.assertTrue(
                any("missing Lean ctor" in e for e in miss_errs),
                miss_errs,
            )
            self.assertTrue(
                any("missing Rust variant" in e for e in miss_errs),
                miss_errs,
            )

    def test_schema_rejects_multiple_int_ty_params(self) -> None:
        multi_int_ty = """
schema_version = 1

[[intrinsics]]
id = "dual_int"
tier = "tier2_intrinsic"
status = "planned"
category = "bit_intrinsic"
lean_ctor = "dualInt"
rust_variant = "DualInt"
rust_style = "tuple"
taxonomy_construct = "term_call_core_scalar_cmp_mem_option"
rust_paths = ["core::num::dual_int"]
can_panic = false
diverges = false
requires_unsafe = false
tier1_ineligible_reason = "Hypothetical dual-int intrinsic."
params = [
  { name = "lhs_ty", kind = "int_ty" },
  { name = "rhs_ty", kind = "int_ty" },
]
"""
        with tempfile.TemporaryDirectory() as td:
            reg = Path(td) / "multi.toml"
            reg.write_text(multi_int_ty, encoding="utf-8")
            _, errors = gen.load_and_validate_registry(reg)
        self.assertTrue(
            any("at most one `int_ty` parameter" in e for e in errors), errors
        )

    def _make_synthetic_repo(
        self,
        root: Path,
        *,
        term_lean: str,
        ir_rs: str,
        lean_rs: str,
    ) -> None:
        (root / "trusted/lean/Trusted/MirAst").mkdir(parents=True)
        (root / "trusted/rustc-capture/src/ir").mkdir(parents=True)
        (root / "tools/anneal-corpus-scan").mkdir(parents=True)
        (root / "trusted/lean/Trusted/MirAst/Terminators.lean").write_text(
            term_lean, encoding="utf-8"
        )
        (root / "trusted/rustc-capture/src/ir/terminators.rs").write_text(
            ir_rs, encoding="utf-8"
        )
        (root / "trusted/rustc-capture/src/lean.rs").write_text(
            lean_rs, encoding="utf-8"
        )
        (root / "tools/anneal-corpus-scan/canonical_taxonomy_v1.json").write_text(
            json.dumps({
                "constructs": [
                    {"id": "term_call_core_slice_ops"},
                    {"id": "term_call_alloc_vec_box"},
                ],
                "variant_to_construct_map": {
                    "ir:CoreCallOp::BoxDeref": "term_call_alloc_vec_box",
                    "lean:CoreCallOp::boxDeref": "term_call_alloc_vec_box",
                    "ir:CoreCallOp::PtrAdd": "term_call_core_slice_ops",
                    "lean:CoreCallOp::ptrAdd": "term_call_core_slice_ops",
                },
            }),
            encoding="utf-8",
        )

    def test_check_rejects_extra_lean_param_ir_drift_and_mispaired_emitter(
        self,
    ) -> None:
        reg_toml = """
schema_version = 1

[[intrinsics]]
id = "box_deref"
tier = "tier2_intrinsic"
status = "implemented"
category = "alloc_intrinsic"
lean_ctor = "boxDeref"
rust_variant = "BoxDeref"
rust_style = "unit"
taxonomy_construct = "term_call_alloc_vec_box"
rust_paths = ["alloc::boxed::<impl Deref for Box<T>>::deref"]
can_panic = false
diverges = false
requires_unsafe = false
tier1_ineligible_reason = "Projects Unique<T> heap allocation to shared ref."
params = []

[[intrinsics]]
id = "ptr_add"
tier = "tier2_intrinsic"
status = "implemented"
category = "raw_ptr"
lean_ctor = "ptrAdd"
rust_variant = "PtrAdd"
rust_style = "struct"
taxonomy_construct = "term_call_core_slice_ops"
rust_paths = ["core::ptr::const_ptr::<impl *const T>::add"]
can_panic = false
diverges = false
requires_unsafe = true
tier1_ineligible_reason = "Calls intrinsics::offset with provenance UB rules."
params = [
  { name = "mutability", kind = "mutability" },
  { name = "pointee", kind = "ty" },
]
"""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "repo"
            reg = Path(td) / "reg.toml"
            reg.write_text(reg_toml, encoding="utf-8")
            self._make_synthetic_repo(
                root,
                # Extra parameter on `boxDeref`, plus comment decoy, plus
                # prefix-colliding `boxDerefMut`.
                term_lean=(
                    "-- | boxDeref\n"
                    "inductive CoreCallOp where\n"
                    "  | boxDeref (extra : Nat)\n"
                    "  | boxDerefMut\n"
                    "  | ptrAdd (mutability : Mutability) (pointee : MirTy)\n"
                ),
                # `PtrAdd` uses wrong field name (`elem` vs `pointee`).
                ir_rs=(
                    "pub enum CoreCallOp {\n"
                    "    BoxDeref,\n"
                    "    BoxDerefMut,\n"
                    "    PtrAdd { mutability: Mutability, elem: Ty },\n"
                    "}\n"
                    "impl Terminator {\n"
                    "    fn ast_nodes(&self) -> usize {\n"
                    "        match op {\n"
                    "            CoreCallOp::BoxDeref | CoreCallOp::BoxDerefMut => 1,\n"
                    "            CoreCallOp::PtrAdd { pointee, .. } => 1 + pointee.ast_nodes(),\n"
                    "        }\n"
                    "    }\n"
                    "}\n"
                ),
                # `BoxDeref` emits prefix-colliding `boxDerefMut` instead of
                # `boxDeref`; `PtrAdd` mispaired with `boxDeref`.
                lean_rs=(
                    "fn core_call_op(op: &CoreCallOp) -> String {\n"
                    "    match op {\n"
                    '        CoreCallOp::BoxDeref => "Trusted.MirAst.CoreCallOp.boxDerefMut".into(),\n'
                    '        CoreCallOp::PtrAdd { .. } => "Trusted.MirAst.CoreCallOp.boxDeref".into(),\n'
                    "    }\n"
                    "}\n"
                ),
            )
            _, errors = gen.check_against_repo(root, reg)
        self.assertTrue(
            any("Lean ctor signature drift" in e for e in errors), errors
        )
        self.assertTrue(
            any("Rust variant drift in ir/terminators.rs" in e for e in errors),
            errors,
        )
        self.assertTrue(
            any("`CoreCallOp::BoxDeref`" in e and "boxDerefMut" in e for e in errors),
            errors,
        )
        self.assertTrue(
            any("`CoreCallOp::PtrAdd`" in e and "boxDeref" in e for e in errors),
            errors,
        )

    def test_cli_and_check_reject_symlinks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            base = Path(td)
            real_reg = REPO_ROOT / "ci/stdlib_intrinsics.toml"
            sym_reg = base / "sym_reg.toml"
            sym_reg.symlink_to(real_reg)
            err = io.StringIO()
            with contextlib.redirect_stderr(err):
                rc = gen.main(["--check", "--registry", str(sym_reg)])
            self.assertEqual(rc, 1)
            self.assertIn("regular file", err.getvalue())

            sym_repo = base / "sym_repo"
            sym_repo.symlink_to(REPO_ROOT)
            err2 = io.StringIO()
            with contextlib.redirect_stderr(err2):
                rc2 = gen.main(["--check", "--repo-root", str(sym_repo)])
            self.assertEqual(rc2, 1)
            self.assertIn("regular directory", err2.getvalue())

            # Symlinked ancestor directory under repo_root is rejected.
            fake_repo = base / "fake_repo"
            fake_repo.mkdir()
            (fake_repo / "trusted").symlink_to(REPO_ROOT / "trusted")
            (fake_repo / "tools").symlink_to(REPO_ROOT / "tools")
            _, sym_errs = gen.check_against_repo(fake_repo, real_reg)
            self.assertTrue(
                any("symlinked required repo file" in e for e in sym_errs),
                sym_errs,
            )

    def test_schema_rejects_int_ty_binder_and_tuple_ity_collisions(self) -> None:
        bad_width = """
schema_version = 1

[[intrinsics]]
id = "collide_width"
tier = "tier2_intrinsic"
status = "planned"
category = "bit_intrinsic"
lean_ctor = "collideWidth"
rust_variant = "CollideWidth"
rust_style = "struct"
taxonomy_construct = "term_call_core_scalar_cmp_mem_option"
rust_paths = ["core::num::collide_width"]
can_panic = false
diverges = false
requires_unsafe = false
tier1_ineligible_reason = "Tests int_ty width Lean binder collision."
params = [
  { name = "int_ty", kind = "int_ty" },
  { name = "width", kind = "nat" },
]
"""
        bad_signed = bad_width.replace("width", "signed").replace("Width", "Signed")
        bad_tuple_ity = """
schema_version = 1

[[intrinsics]]
id = "collide_ity"
tier = "tier2_intrinsic"
status = "planned"
category = "bit_intrinsic"
lean_ctor = "collideIty"
rust_variant = "CollideIty"
rust_style = "tuple"
taxonomy_construct = "term_call_core_scalar_cmp_mem_option"
rust_paths = ["core::num::collide_ity"]
can_panic = false
diverges = false
requires_unsafe = false
tier1_ineligible_reason = "Tests tuple int_ty ity Rust binding collision."
params = [
  { name = "int_ty", kind = "int_ty" },
  { name = "ity", kind = "ty" },
]
"""
        with tempfile.TemporaryDirectory() as td:
            for name, content, expected_msg in [
                ("w.toml", bad_width, "Lean binder `width`"),
                ("s.toml", bad_signed, "Lean binder `signed`"),
                ("i.toml", bad_tuple_ity, "Rust binding `ity`"),
            ]:
                p = Path(td) / name
                p.write_text(content, encoding="utf-8")
                _, errs = gen.load_and_validate_registry(p)
                self.assertTrue(
                    any(expected_msg in e for e in errs), (name, errs)
                )

    def test_check_rejects_dropped_or_swapped_lean_rs_args_and_handles_char_raw_lits(
        self,
    ) -> None:
        reg_toml = """
schema_version = 1

[[intrinsics]]
id = "ptr_add"
tier = "tier2_intrinsic"
status = "implemented"
category = "raw_ptr"
lean_ctor = "ptrAdd"
rust_variant = "PtrAdd"
rust_style = "struct"
taxonomy_construct = "term_call_core_slice_ops"
rust_paths = ["core::ptr::const_ptr::<impl *const T>::add"]
can_panic = false
diverges = false
requires_unsafe = true
tier1_ineligible_reason = "Calls intrinsics::offset with provenance UB rules."
params = [
  { name = "mutability", kind = "mutability" },
  { name = "pointee", kind = "ty" },
]
"""
        term_lean = (
            "inductive CoreCallOp where\n"
            "  | ptrAdd (mutability : Mutability) (pointee : MirTy)\n"
        )
        ir_rs = (
            "pub enum CoreCallOp {\n"
            "    PtrAdd { mutability: Mutability, pointee: Ty },\n"
            "}\n"
            "impl Terminator {\n"
            "    fn ast_nodes(&self) -> usize {\n"
            "        match op {\n"
            "            CoreCallOp::PtrAdd { pointee, .. } => 1 + pointee.ast_nodes(),\n"
            "        }\n"
            "    }\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as td:
            reg = Path(td) / "reg.toml"
            reg.write_text(reg_toml, encoding="utf-8")

            # 1) Valid lean.rs with char literals (`'"'`, `'{'`, `'}'`) and raw
            # strings (`r#"/* } // "#`) before the match must PASS.
            ok_root = Path(td) / "ok_repo"
            self._make_synthetic_repo(
                ok_root,
                term_lean=term_lean,
                ir_rs=ir_rs,
                lean_rs=(
                    "fn core_call_op(tys: &TyDefs, op: &CoreCallOp, indent: usize) -> String {\n"
                    '    let _ = (\'"\', \'{\', \'}\', r#"/* } // "#); // comment with }\n'
                    "    match op {\n"
                    "        CoreCallOp::PtrAdd {\n"
                    "            mutability,\n"
                    "            pointee,\n"
                    "        } => {\n"
                    '            format!(\n'
                    '                "(Trusted.MirAst.CoreCallOp.ptrAdd Trusted.MirAst.Mutability.{} {})",\n'
                    "                mutability.lean_name(),\n"
                    "                ty_at(tys, pointee, indent),\n"
                    "            )\n"
                    "        }\n"
                    "    }\n"
                    "}\n"
                ),
            )
            _, ok_errs = gen.check_against_repo(ok_root, reg)
            self.assertEqual(ok_errs, [])

            # 2) Swapped arguments in lean.rs must FAIL.
            swap_root = Path(td) / "swap_repo"
            self._make_synthetic_repo(
                swap_root,
                term_lean=term_lean,
                ir_rs=ir_rs,
                lean_rs=(
                    "fn core_call_op(tys: &TyDefs, op: &CoreCallOp, indent: usize) -> String {\n"
                    "    match op {\n"
                    "        CoreCallOp::PtrAdd { mutability, pointee } => format!(\n"
                    '            "(Trusted.MirAst.CoreCallOp.ptrAdd Trusted.MirAst.Mutability.{} {})",\n'
                    "            ty_at(tys, pointee, indent),\n"
                    "            mutability.lean_name()\n"
                    "        ),\n"
                    "    }\n"
                    "}\n"
                ),
            )
            _, swap_errs = gen.check_against_repo(swap_root, reg)
            self.assertTrue(
                any("lean.rs emitter mismatch" in e for e in swap_errs),
                swap_errs,
            )

            # 3) Dropped argument in lean.rs must FAIL.
            drop_root = Path(td) / "drop_repo"
            self._make_synthetic_repo(
                drop_root,
                term_lean=term_lean,
                ir_rs=ir_rs,
                lean_rs=(
                    "fn core_call_op(tys: &TyDefs, op: &CoreCallOp, indent: usize) -> String {\n"
                    "    match op {\n"
                    "        CoreCallOp::PtrAdd { mutability, .. } => format!(\n"
                    '            "(Trusted.MirAst.CoreCallOp.ptrAdd Trusted.MirAst.Mutability.{})",\n'
                    "            mutability.lean_name()\n"
                    "        ),\n"
                    "    }\n"
                    "}\n"
                ),
            )
            _, drop_errs = gen.check_against_repo(drop_root, reg)
            self.assertTrue(
                any("lean.rs emitter mismatch" in e for e in drop_errs),
                drop_errs,
            )

    def test_schema_rejects_bool_schema_version(self) -> None:
        bool_sv = """
schema_version = true

[[intrinsics]]
id = "slice_len"
tier = "tier2_intrinsic"
status = "planned"
category = "slice_intrinsic"
lean_ctor = "sliceLen"
rust_variant = "SliceLen"
rust_style = "unit"
taxonomy_construct = "term_call_core_slice_ops"
rust_paths = ["core::slice::<impl [T]>::len"]
can_panic = false
diverges = false
requires_unsafe = false
tier1_ineligible_reason = "Reads wide-pointer slice metadata directly."
params = []
"""
        with tempfile.TemporaryDirectory() as td:
            reg = Path(td) / "bool_sv.toml"
            reg.write_text(bool_sv, encoding="utf-8")
            _, errs = gen.load_and_validate_registry(reg)
        self.assertTrue(
            any("schema_version must be integer 1" in e for e in errs), errs
        )

    def test_rust_multiline_string_continuations_and_nested_attrs(
        self,
    ) -> None:
        reg_toml = """
schema_version = 1

[[intrinsics]]
id = "ptr_add"
tier = "tier2_intrinsic"
status = "implemented"
category = "raw_ptr"
lean_ctor = "ptrAdd"
rust_variant = "PtrAdd"
rust_style = "struct"
taxonomy_construct = "term_call_core_slice_ops"
rust_paths = ["core::ptr::const_ptr::<impl *const T>::add"]
can_panic = false
diverges = false
requires_unsafe = true
tier1_ineligible_reason = "Calls intrinsics::offset with provenance UB rules."
params = [
  { name = "mutability", kind = "mutability" },
  { name = "pointee", kind = "ty" },
]
"""
        term_lean = (
            "inductive CoreCallOp where\n"
            "  | ptrAdd (mutability : Mutability) (pointee : MirTy)\n"
        )
        # Attribute with inner brackets and comma inside string literal.
        ir_rs = (
            "pub enum CoreCallOp {\n"
            '    #[doc = "core::slice::<impl [T]>::get_unchecked, [nested]"]\n'
            '    #[cfg_attr(all(), doc = "[T]")]\n'
            "    PtrAdd { mutability: Mutability, pointee: Ty },\n"
            "}\n"
            "impl Terminator {\n"
            "    fn ast_nodes(&self) -> usize {\n"
            "        match op {\n"
            "            CoreCallOp::PtrAdd { pointee, .. } => 1 + pointee.ast_nodes(),\n"
            "        }\n"
            "    }\n"
            "}\n"
        )
        # Backslash-newline continuation before `fn core_call_op` (with a
        # commented decoy function) and inside a non-matching arm.
        lean_rs = (
            'fn helper() -> &\'static str { "line1\\\n'
            '    line2" }\n'
            "// fn core_call_op(op: &CoreCallOp) -> String { match op {} }\n"
            "fn core_call_op(tys: &TyDefs, op: &CoreCallOp, indent: usize) -> String {\n"
            "    match op {\n"
            '        CoreCallOp::Other => format!("a\\\n'
            '            b"),\n'
            "        CoreCallOp::PtrAdd { mutability, pointee } => format!(\n"
            '            "(Trusted.MirAst.CoreCallOp.ptrAdd Trusted.MirAst.Mutability.{} {})",\n'
            "            mutability.lean_name(),\n"
            "            ty_at(tys, pointee, indent)\n"
            "        ),\n"
            "    }\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "repo"
            reg = Path(td) / "reg.toml"
            reg.write_text(reg_toml, encoding="utf-8")
            self._make_synthetic_repo(
                root, term_lean=term_lean, ir_rs=ir_rs, lean_rs=lean_rs
            )
            _, errs = gen.check_against_repo(root, reg)
        self.assertEqual(errs, [])

    def test_guard_stub_parses_via_check_guard_mutation_loader(self) -> None:
        specs, errs = gen.load_and_validate_registry(
            REPO_ROOT / "ci/stdlib_intrinsics.toml"
        )
        self.assertEqual(errs, [])
        by_id = {s.id: s for s in specs}
        planned_ptr = dataclasses.replace(by_id["ptr_offset"], status="planned")
        planned_alloc = dataclasses.replace(by_id["vec_new"], status="planned")
        with tempfile.TemporaryDirectory() as td:
            core_p = Path(td) / "core_stub.toml"
            core_p.write_text(
                gen.render_guard_stub(planned_ptr) + "\n",
                encoding="utf-8",
            )
            core_guards = cgm._load_shard_file(core_p, cgm.MirSemanticsGuard)
            self.assertEqual(len(core_guards), 1)
            self.assertEqual(
                core_guards[0].target_file,
                "trusted/lean/Trusted/MirSemantics/CoreContracts.lean",
            )

            alloc_p = Path(td) / "alloc_stub.toml"
            alloc_p.write_text(
                gen.render_guard_stub(planned_alloc) + "\n",
                encoding="utf-8",
            )
            alloc_guards = cgm._load_shard_file(alloc_p, cgm.MirSemanticsGuard)
            self.assertEqual(len(alloc_guards), 1)
            self.assertEqual(
                alloc_guards[0].target_file,
                "trusted/lean/Trusted/MirSemantics/AllocContracts.lean",
            )

        dry_text = gen.format_dry_run_text(
            gen.generate_boilerplate([planned_ptr])
        )
        self.assertIn(
            "## ci/guard_mutation/*.toml (planned stubs; see per-stub Target shard)",
            dry_text,
        )
        self.assertNotIn(
            "## ci/guard_mutation/mir_core_contracts.toml", dry_text
        )

    def test_check_rejects_unclassified_op_stale_exclusion_and_ast_nodes_drift(
        self,
    ) -> None:
        reg_toml = """
schema_version = 1

[[intrinsics]]
id = "ptr_add"
tier = "tier2_intrinsic"
status = "implemented"
category = "raw_ptr"
lean_ctor = "ptrAdd"
rust_variant = "PtrAdd"
rust_style = "struct"
taxonomy_construct = "term_call_core_slice_ops"
rust_paths = ["core::ptr::const_ptr::<impl *const T>::add"]
can_panic = false
diverges = false
requires_unsafe = true
tier1_ineligible_reason = "Calls intrinsics::offset with provenance UB rules."
params = [
  { name = "mutability", kind = "mutability" },
  { name = "pointee", kind = "ty" },
]

[[excluded]]
lean_ctor = "ghostExcluded"
rust_variant = "GhostExcluded"
reason = "tier1_candidate"
note = "Stale exclusion that does not exist in Terminators.lean or ir/terminators.rs."
"""
        term_lean = (
            "inductive CoreCallOp where\n"
            "  | ptrAdd (mutability : Mutability) (pointee : MirTy)\n"
            "  | sneakyNewOp\n"
        )
        ir_rs = (
            "pub enum CoreCallOp {\n"
            "    PtrAdd { mutability: Mutability, pointee: Ty },\n"
            "    SneakyNewOp,\n"
            "}\n"
            "impl Terminator {\n"
            "    fn ast_nodes(&self) -> usize {\n"
            "        match op {\n"
            "            CoreCallOp::PtrAdd { .. } | CoreCallOp::SneakyNewOp => 1,\n"
            "        }\n"
            "    }\n"
            "}\n"
        )
        lean_rs = (
            "fn core_call_op(tys: &TyDefs, op: &CoreCallOp, indent: usize) -> String {\n"
            "    match op {\n"
            "        CoreCallOp::PtrAdd { mutability, pointee } => format!(\n"
            '            "(Trusted.MirAst.CoreCallOp.ptrAdd Trusted.MirAst.Mutability.{} {})",\n'
            "            mutability.lean_name(),\n"
            "            ty_at(tys, pointee, indent)\n"
            "        ),\n"
            "    }\n"
            "}\n"
        )
        with tempfile.TemporaryDirectory() as td:
            root = Path(td) / "repo"
            reg = Path(td) / "reg.toml"
            reg.write_text(reg_toml, encoding="utf-8")
            self._make_synthetic_repo(
                root, term_lean=term_lean, ir_rs=ir_rs, lean_rs=lean_rs
            )
            _, errs = gen.check_against_repo(root, reg)
        self.assertTrue(
            any("Terminator::ast_nodes mismatch" in e for e in errs), errs
        )
        self.assertTrue(
            any("unclassified Lean CoreCallOp" in e and "sneakyNewOp" in e for e in errs),
            errs,
        )
        self.assertTrue(
            any("unclassified Rust CoreCallOp" in e and "SneakyNewOp" in e for e in errs),
            errs,
        )
        self.assertTrue(
            any("stale excluded Lean ctor `ghostExcluded`" in e for e in errs),
            errs,
        )
        self.assertTrue(
            any("stale excluded Rust variant `GhostExcluded`" in e for e in errs),
            errs,
        )


if __name__ == "__main__":
    unittest.main()
