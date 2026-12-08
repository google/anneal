# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/scaffold_mir_op.py`."""

from __future__ import annotations

import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import tomllib
from unittest import mock
import unittest

CI_DIR = Path(__file__).resolve().parent
REPO_ROOT = CI_DIR.parent
if str(CI_DIR) not in sys.path:
    sys.path.insert(0, str(CI_DIR))

import check_guard_mutation as guard_mut  # noqa: E402
import check_taxonomy_lockstep as tax_lock  # noqa: E402
import check_v2_coverage_manifest as v2_cov  # noqa: E402
import gen_stdlib_intrinsics as stdlib_gen  # noqa: E402
import scaffold_mir_op as scaffolder  # noqa: E402


def _run_main(argv: list[str]) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        try:
            rc = scaffolder.main(argv)
        except SystemExit as exc:
            rc = exc.code if isinstance(exc.code, int) else 2
    return rc, out.getvalue(), err.getvalue()


def _make_tree_writable(root: Path) -> None:
    """Ensure copied temporary repository trees are user-writable."""
    for dirpath, dirnames, filenames in os.walk(root):
        dpath = Path(dirpath)
        dpath.chmod(dpath.stat().st_mode | stat.S_IRWXU)
        for name in filenames:
            fpath = dpath / name
            if not fpath.is_symlink():
                fpath.chmod(fpath.stat().st_mode | stat.S_IRUSR | stat.S_IWUSR)


def _make_tree_readonly(root: Path) -> None:
    """Set a temporary repository tree read-only (0444 files, 0555 dirs)."""
    for dirpath, _, filenames in os.walk(root, topdown=False):
        dpath = Path(dirpath)
        for name in filenames:
            fpath = dpath / name
            if not fpath.is_symlink():
                fpath.chmod(0o444)
        dpath.chmod(0o555)


def _stage_minimal_repo(dst: Path) -> None:
    """Stage a hermetic, `.git`-less subset of REPO_ROOT with writable modes."""
    (dst / "ci/guard_mutation").mkdir(parents=True)
    (dst / "tools/anneal-corpus-scan").mkdir(parents=True)
    shutil.copy2(REPO_ROOT / "ci/stdlib_intrinsics.toml", dst / "ci/stdlib_intrinsics.toml")
    shutil.copy2(
        REPO_ROOT / "tools/anneal-corpus-scan/canonical_taxonomy_v1.json",
        dst / "tools/anneal-corpus-scan/canonical_taxonomy_v1.json",
    )
    shutil.copytree(REPO_ROOT / "tests/corpora/v2_coverage", dst / "tests/corpora/v2_coverage")
    shutil.copytree(
        REPO_ROOT / "correspondence/Anneal/MirCorrespondence",
        dst / "correspondence/Anneal/MirCorrespondence",
    )
    shutil.copytree(
        REPO_ROOT / "tests/corpora/miri_ub/fixtures",
        dst / "tests/corpora/miri_ub/fixtures",
    )
    for shard in (REPO_ROOT / "ci/guard_mutation").glob("*.toml"):
        shutil.copy2(shard, dst / "ci/guard_mutation" / shard.name)
    _make_tree_writable(dst)


def _snapshot_tree(root: Path) -> dict[str, bytes]:
    snap: dict[str, bytes] = {}
    for p in sorted(root.rglob("*")):
        rel = p.relative_to(root).as_posix()
        snap[rel] = b"<dir>" if p.is_dir() else p.read_bytes()
    return snap


def _validate_taxonomy_construct_against_live(
    tc: unittest.TestCase, patch: dict[str, object]
) -> None:
    """Validate emitted taxonomy construct against live taxonomy schema."""
    live_tax = json.loads(
        (REPO_ROOT / "tools/anneal-corpus-scan/canonical_taxonomy_v1.json").read_text(encoding="utf-8")
    )
    vocabs = live_tax["vocabularies"]
    categories = set(live_tax["categories"].keys())
    existing_ids = {c["id"] for c in live_tax["constructs"]}
    vmap = patch["variant_to_construct_map_additions"]
    assert isinstance(vmap, dict)
    if patch["mode"] == "append_to_existing_construct":
        tc.assertIsNone(patch["construct_entry"])
        tc.assertIn(patch["construct_id"], existing_ids)
        tc.assertEqual(sorted(vmap.keys()), patch["source_variants_additions"])
        for target in vmap.values():
            tc.assertEqual(target, patch["construct_id"])
        return
    entry = patch["construct_entry"]
    assert isinstance(entry, dict)
    tc.assertIn(entry["primary_category"], categories)
    tc.assertIsInstance(entry["secondary_categories"], list)
    for sec in entry["secondary_categories"]:
        tc.assertIn(sec, categories)
    for field in ("status", "oracle_coverage", "correspondence_tier", "unsafe_class", "mir_family"):
        tc.assertIn(entry[field], vocabs[field])
    tc.assertEqual(entry["status"], "CAPTURED_ONLY_NO_SEMANTICS")
    tc.assertFalse(entry["admissible_for_coverage"])
    tc.assertTrue(entry["capture_lean_mismatch"])
    tc.assertEqual(entry["oracle_coverage"], "ANNEAL_MODEL_ONLY")
    tc.assertEqual(entry["correspondence_tier"], "NOT_APPLICABLE")
    tc.assertEqual(entry["admissible_for_coverage"], entry["status"] == "SUPPORTED_END_TO_END")
    tc.assertEqual(sorted(vmap.keys()), entry["source_variants"])
    for target in vmap.values():
        tc.assertEqual(target, entry["id"])
    checked, bad_refs = tax_lock._check_refs(REPO_ROOT, [entry])
    tc.assertGreaterEqual(checked, 2)
    tc.assertEqual(bad_refs, [])


def _validate_v2_fragment_with_live_loader(
    tc: unittest.TestCase, fragment_path: Path, cluster: str, op_id: str
) -> None:
    """Copy emitted fragment into a temp repo and validate with v2_cov."""
    with tempfile.TemporaryDirectory(prefix="anneal-v2cov-check-") as tmp:
        root = Path(tmp) / "repo"
        dst = root / v2_cov.REL_V2_DIR / cluster / f"{op_id}.json"
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(fragment_path, dst)
        _make_tree_writable(root)
        frags, errs = v2_cov.load_v2_coverage_fragments(root)
        tc.assertEqual(errs, [])
        tc.assertIn(op_id, frags)
        tc.assertEqual(frags[op_id]["cluster"], cluster)
        tc.assertEqual(frags[op_id]["status"], "UNBRIDGED_V2")


class ScaffoldCoreCallTests(unittest.TestCase):
    def test_core_call_dry_run_and_zero_file_write(self) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-dryrun-") as tmp:
            ro_repo = Path(tmp) / "ro_repo"
            _stage_minimal_repo(ro_repo)
            before_snap = _snapshot_tree(ro_repo)
            _make_tree_readonly(ro_repo)
            try:
                argv = [
                    "core-call", "--id", "ptr_byte_add_demo", "--lean-ctor", "ptrByteAddDemo",
                    "--rust-variant", "PtrByteAddDemo", "--category", "raw_ptr",
                    "--rust-path", "core::ptr::const_ptr::<impl *const T>::byte_add_demo",
                    "--rust-style", "struct", "--param", "mutability:mutability",
                    "--param", "pointee:ty", "--requires-unsafe",
                    "--repo-root", str(ro_repo), "--dry-run",
                ]
                rc1, out1, err1 = _run_main(argv)
                rc2, out2, err2 = _run_main(argv)
                self.assertEqual(rc1, 0, msg=err1)
                self.assertEqual(rc2, 0, msg=err2)
                self.assertEqual(out1, out2)
                for needle in (
                    "[[intrinsics]]", 'id = "ptr_byte_add_demo"',
                    "ir:CoreCallOp::PtrByteAddDemo", "lean:CoreCallOp::ptrByteAddDemo",
                    "CoreDispatchV2", "[[guards]]",
                    "gen_stdlib_intrinsics.py --check", "check_taxonomy_lockstep.py",
                    "check_v2_coverage_manifest.py", "generate_semantics_profile_card.py --check",
                    "mir_preflight_checks.py --base origin/main --head HEAD",
                    "check_guard_mutation.py --diff-base origin/main",
                ):
                    self.assertIn(needle, out1)
                self.assertEqual(before_snap, _snapshot_tree(ro_repo))
            finally:
                _make_tree_writable(ro_repo)

    def test_core_call_output_dir_validates_against_live_parsers(self) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-cc-out-") as tmp:
            out_dir = Path(tmp) / "preview"
            rc, stdout, stderr = _run_main([
                "core-call", "--id", "bit_reverse_bits_demo", "--lean-ctor", "bitReverseBitsDemo",
                "--rust-variant", "BitReverseBitsDemo", "--category", "bit_intrinsic",
                "--rust-path", "core::num::<impl u32>::reverse_bits",
                "--rust-style", "tuple", "--param", "int_ty:int_ty",
                "--output-dir", str(out_dir), "--json",
            ])
            self.assertEqual(rc, 0, msg=stderr)
            summary = json.loads(stdout)
            self.assertEqual(summary["mode"], "output-dir")
            self.assertIn("stdlib_intrinsics_snippet.toml", summary["written_files"])

            snippet_toml = (out_dir / "stdlib_intrinsics_snippet.toml").read_text(encoding="utf-8")
            self.assertEqual(tomllib.loads(snippet_toml)["intrinsics"][0]["id"], "bit_reverse_bits_demo")
            live_reg = (REPO_ROOT / "ci/stdlib_intrinsics.toml").read_text(encoding="utf-8")
            merged_reg = Path(tmp) / "merged_stdlib_intrinsics.toml"
            merged_reg.write_text(live_reg + "\n" + snippet_toml, encoding="utf-8")
            specs, _, reg_errs = stdlib_gen.load_registry(merged_reg)
            self.assertEqual(reg_errs, [])
            self.assertTrue(any(s.id == "bit_reverse_bits_demo" for s in specs))

            tax_patch = json.loads((out_dir / "taxonomy_entry.json").read_text(encoding="utf-8"))
            _validate_taxonomy_construct_against_live(self, tax_patch)
            self.assertEqual(tax_patch["mode"], "append_to_existing_construct")
            deltas = tax_patch["lockstep_count_deltas"]
            self.assertEqual(deltas["total_constructs"], 0)
            self.assertEqual(deltas["status_counts"], {})
            self.assertEqual(deltas["oracle_coverage_counts"], {})
            self.assertEqual(deltas["correspondence_tier_counts"], {})

            frag_path = out_dir / "v2_coverage/CoreDispatchV2/bit_reverse_bits_demo.json"
            self.assertTrue(frag_path.is_file())
            _validate_v2_fragment_with_live_loader(self, frag_path, "CoreDispatchV2", "bit_reverse_bits_demo")

            guard_path = out_dir / "guard_mutation_snippet.toml"
            self.assertEqual(len(tomllib.loads(guard_path.read_text(encoding="utf-8"))["guards"]), 1)
            guards = guard_mut._load_shard_file(guard_path, guard_mut.MirSemanticsGuard)
            self.assertEqual(guards[0].guard_id, "core_bit_reverse_bits_demo_dispatch")
            self.assertEqual(guards[0].target_module, "Trusted/MirSemantics/CoreContracts")

            lean_skel = (out_dir / "lean_skeleton.lean").read_text(encoding="utf-8")
            rust_skel = (out_dir / "rust_skeleton.rs").read_text(encoding="utf-8")
            self.assertIn("| bitReverseBitsDemo (width : IntWidth) (signed : Bool)", lean_skel)
            self.assertIn("execCoreContractOpOutcome", lean_skel)
            self.assertIn("| .bitReverseBitsDemo width signed, _ =>", lean_skel)
            self.assertIn(".fault .unsupported", lean_skel)
            self.assertIn("theorem refute_core_bit_reverse_bits_demo_dispatch", lean_skel)
            self.assertIn("BitReverseBitsDemo(IntTy),", rust_skel)
            self.assertIn("CoreCallOp::BitReverseBitsDemo(_)", rust_skel)
            self.assertIn("Trusted.MirAst.CoreCallOp.bitReverseBitsDemo", rust_skel)
            self.assertIn("ir::CoreCallOp::BitReverseBitsDemo", rust_skel)
            self.assertIn("fn captures_bit_reverse_bits_demo_and_rejects_out_of_profile", rust_skel)
            self.assertIn("fn differential_miri_bit_reverse_bits_demo", rust_skel)
            self.assertIn(
                "check_guard_mutation.py --diff-base origin/main",
                (out_dir / "CHECKLIST.md").read_text(encoding="utf-8"),
            )

    def test_all_core_call_categories_emit_valid_shards_and_taxonomy_refs(self) -> None:
        expected_lean = {
            "raw_ptr": ("execCoreCallOp", ", _ =>", ".error .unsupported"),
            "slice_intrinsic": ("execCoreCallOp", ", _ =>", ".error .unsupported"),
            "mem_intrinsic": ("execCoreContractOpOutcome", ", _ =>", ".fault .unsupported"),
            "bit_intrinsic": ("execCoreContractOpOutcome", ", _ =>", ".fault .unsupported"),
            "hint_intrinsic": ("execCoreContractOpOutcome", ", _ =>", ".fault .unsupported"),
            "alloc_intrinsic": ("execAllocCoreCallOutcome", ", _ =>", "some (.fault .unsupported)"),
            "panic_intrinsic": ("evalTerminatorV2", "args dst none unwind =>", ".fault .unsupported"),
        }
        with tempfile.TemporaryDirectory(prefix="anneal-all-cats-") as tmp:
            for idx, category in enumerate(sorted(stdlib_gen.VALID_CATEGORIES)):
                with self.subTest(category=category):
                    out_dir = Path(tmp) / f"cat_{idx}"
                    op_id = f"demo_cat_{category}"
                    pascal = "".join(p.capitalize() for p in op_id.split("_"))
                    camel = pascal[0].lower() + pascal[1:]
                    prefix = "alloc" if category == "alloc_intrinsic" else "core"
                    rc, _, stderr = _run_main([
                        "core-call", "--id", op_id, "--lean-ctor", camel, "--rust-variant", pascal,
                        "--category", category, "--rust-path", f"{prefix}::demo::{op_id}",
                        "--output-dir", str(out_dir),
                    ])
                    self.assertEqual(rc, 0, msg=stderr)
                    _validate_taxonomy_construct_against_live(
                        self, json.loads((out_dir / "taxonomy_entry.json").read_text(encoding="utf-8"))
                    )
                    guards = guard_mut._load_shard_file(
                        out_dir / "guard_mutation_snippet.toml", guard_mut.MirSemanticsGuard
                    )
                    self.assertEqual(len(guards), 1)
                    self.assertIn(op_id, guards[0].guard_id)
                    lean_skel = (out_dir / "lean_skeleton.lean").read_text(encoding="utf-8")
                    rust_skel = (out_dir / "rust_skeleton.rs").read_text(encoding="utf-8")
                    fn_name, pat_frag, ret_expr = expected_lean[category]
                    self.assertIn(fn_name, lean_skel)
                    self.assertIn(pat_frag, lean_skel)
                    self.assertIn(ret_expr, lean_skel)
                    manifest = json.loads((out_dir / "manifest.json").read_text(encoding="utf-8"))
                    rust_extract = manifest["target_paths"]["rust_extract"]
                    self.assertTrue((REPO_ROOT / rust_extract).is_file(), msg=rust_extract)
                    if category == "panic_intrinsic":
                        self.assertIn("terminator", rust_skel)
                        self.assertEqual(rust_extract, "trusted/rustc-capture/src/extract/calls.rs")
                    else:
                        self.assertIn("core_call_op", rust_skel)
                        self.assertEqual(
                            rust_extract, "trusted/rustc-capture/src/extract/calls/core_ops.rs"
                        )

    def test_isolated_python_cli_invocation(self) -> None:
        res = subprocess.run(
            [
                sys.executable, "-I", "-B", str(CI_DIR / "scaffold_mir_op.py"),
                "core-call", "--id", "cli_smoke_demo", "--lean-ctor", "cliSmokeDemo",
                "--rust-variant", "CliSmokeDemo", "--category", "hint_intrinsic",
                "--rust-path", "core::hint::cli_smoke_demo", "--dry-run", "--json",
            ],
            capture_output=True, text=True, check=False,
        )
        self.assertEqual(res.returncode, 0, msg=res.stderr)
        data = json.loads(res.stdout)
        self.assertEqual(data["schema"], scaffolder.SCHEMA_ID)
        self.assertEqual(data["id"], "cli_smoke_demo")


class ScaffoldMirTyTests(unittest.TestCase):
    def test_mir_ty_subcommand_and_kind_flag_equivalence(self) -> None:
        base_flags = [
            "--id", "pin_wrapper_demo", "--lean-ctor", "pinWrapperDemo",
            "--rust-variant", "PinWrapperDemo", "--category", "memory_refs_slices",
            "--rust-path", "core::pin::Pin", "--param", "ptr:ty",
            "--cluster", "PlacesV2", "--issue", "123", "--dry-run", "--json",
        ]
        rc1, out1, err1 = _run_main(["mir-ty", *base_flags])
        rc2, out2, err2 = _run_main(["--kind", "mir-ty", *base_flags])
        rc3, out3, err3 = _run_main(["--kind=mir-ty", *base_flags])
        self.assertEqual((rc1, rc2, rc3), (0, 0, 0), msg=(err1, err2, err3))
        self.assertEqual(out1, out2)
        self.assertEqual(out1, out3)
        bundle = json.loads(out1)
        self.assertEqual(bundle["kind"], "mir-ty")
        self.assertIsNone(bundle["artifacts"]["stdlib_intrinsics_toml"])
        vmap = bundle["artifacts"]["taxonomy_patch"]["variant_to_construct_map_additions"]
        self.assertIn("ir:Ty::PinWrapperDemo", vmap)
        self.assertIn("lean:MirTy::pinWrapperDemo", vmap)

    def test_mir_ty_output_dir_validates_against_live_parsers(self) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-mirty-out-") as tmp:
            out_dir = Path(tmp) / "mirty_preview"
            rc, stdout, stderr = _run_main([
                "--kind", "mir-ty", "--id", "fixed_simd_demo", "--lean-ctor", "fixedSimdDemo",
                "--rust-variant", "FixedSimdDemo", "--category", "enums_unions_layout",
                "--rust-style", "struct", "--param", "elem:ty", "--param", "lanes:nat",
                "--unsized", "--output-dir", str(out_dir),
            ])
            self.assertEqual(rc, 0, msg=stderr)
            self.assertIn("Wrote 7 scaffold preview files", stdout)
            self.assertFalse((out_dir / "stdlib_intrinsics_snippet.toml").exists())

            tax_patch = json.loads((out_dir / "taxonomy_entry.json").read_text(encoding="utf-8"))
            _validate_taxonomy_construct_against_live(self, tax_patch)
            self.assertEqual(tax_patch["mode"], "new_construct")
            deltas = tax_patch["lockstep_count_deltas"]
            self.assertEqual(deltas["total_constructs"], 1)
            self.assertEqual(deltas["enum_counts"], {"ir:Ty": 1, "lean:MirTy": 1})
            self.assertEqual(deltas["status_counts"], {"CAPTURED_ONLY_NO_SEMANTICS": 1})
            self.assertEqual(deltas["oracle_coverage_counts"], {"ANNEAL_MODEL_ONLY": 1})
            self.assertEqual(deltas["correspondence_tier_counts"], {"NOT_APPLICABLE": 1})

            frag_path = out_dir / "v2_coverage/RvaluesV2/fixed_simd_demo.json"
            self.assertTrue(frag_path.is_file())
            _validate_v2_fragment_with_live_loader(self, frag_path, "RvaluesV2", "fixed_simd_demo")

            guards = guard_mut._load_shard_file(
                out_dir / "guard_mutation_snippet.toml", guard_mut.MirSemanticsGuard
            )
            self.assertEqual(guards[0].guard_id, "layout_fixed_simd_demo_layout")
            self.assertEqual(guards[0].target_module, "Trusted/MirSemantics/Layout")
            self.assertEqual(guards[0].sanity_module, "LayoutSanity")
            self.assertFalse(guards[0].needs_wf_helper)

            lean_skel = (out_dir / "lean_skeleton.lean").read_text(encoding="utf-8")
            rust_skel = (out_dir / "rust_skeleton.rs").read_text(encoding="utf-8")
            self.assertIn("| fixedSimdDemo (elem : MirTy) (lanes : Nat)", lean_skel)
            self.assertIn("MirTy.beq elem1 elem2 && Nat.beq lanes1 lanes2", lean_skel)
            self.assertIn("| .fixedSimdDemo elem lanes => true", lean_skel)
            self.assertIn("FixedSimdDemo {", rust_skel)
            self.assertIn("Ty::is_retag_noop", rust_skel)
            self.assertNotIn("Ty::retag_is_noop", rust_skel)
            self.assertIn("serialize_boxed_ty", rust_skel)
            self.assertIn("Trusted.MirAst.MirTy.fixedSimdDemo", rust_skel)

    def test_mir_ty_keyword_trailing_underscore_ctor_allowed(self) -> None:
        rc, stdout, stderr = _run_main([
            "mir-ty", "--id", "match_ty_demo", "--lean-ctor", "match_",
            "--rust-variant", "Match", "--dry-run", "--json",
        ])
        self.assertEqual(rc, 0, msg=stderr)
        self.assertEqual(json.loads(stdout)["lean_ctor"], "match_")

    def test_mir_ty_int_ty_plus_short_param_has_no_binder_collision(self) -> None:
        rc, stdout, stderr = _run_main([
            "mir-ty", "--id", "tagged_int_demo", "--lean-ctor", "taggedIntDemo",
            "--rust-variant", "TaggedIntDemo", "--param", "int_ty:int_ty",
            "--param", "w:nat", "--dry-run", "--json",
        ])
        self.assertEqual(rc, 0, msg=stderr)
        lean_skel = json.loads(stdout)["artifacts"]["lean_skeleton"]
        self.assertIn("| .taggedIntDemo width1 signed1 w1, .taggedIntDemo width2 signed2 w2 =>", lean_skel)
        self.assertIn("| .taggedIntDemo width signed w =>", lean_skel)


class ScaffoldApplyModeTests(unittest.TestCase):
    def test_apply_updates_only_safe_non_tcb_files_in_temp_repo(self) -> None:
        with tempfile.TemporaryDirectory(prefix="anneal-apply-") as tmp:
            root = Path(tmp) / "repo"
            _stage_minimal_repo(root)

            rc, stdout, stderr = _run_main([
                "core-call", "--id", "hint_spin_loop_demo", "--lean-ctor", "hintSpinLoopDemo",
                "--rust-variant", "HintSpinLoopDemo", "--category", "hint_intrinsic",
                "--rust-path", "core::hint::spin_loop_demo", "--repo-root", str(root),
                "--apply", "--json",
            ])
            self.assertEqual(rc, 0, msg=stderr)
            self.assertEqual(
                json.loads(stdout)["applied_files"],
                ["ci/stdlib_intrinsics.toml", "tests/corpora/v2_coverage/CoreDispatchV2/hint_spin_loop_demo.json"],
            )
            self.assertFalse((root / "trusted").exists())

            specs, _, reg_errs = stdlib_gen.load_registry(root / "ci/stdlib_intrinsics.toml")
            self.assertEqual(reg_errs, [])
            self.assertTrue(any(s.id == "hint_spin_loop_demo" for s in specs))
            # Verify new `[[intrinsics]]` lands before the Explicit Exclusion
            # Ledger banner and `[[excluded]]`.
            merged_txt = (root / "ci/stdlib_intrinsics.toml").read_text(encoding="utf-8")
            self.assertLess(
                merged_txt.index('id = "hint_spin_loop_demo"'),
                merged_txt.index("# Explicit Exclusion Ledger"),
            )
            self.assertLess(
                merged_txt.index('id = "hint_spin_loop_demo"'),
                merged_txt.index("\n[[excluded]]"),
            )
            frags, cov_errs = v2_cov.load_v2_coverage_fragments(root)
            self.assertEqual(cov_errs, [])
            self.assertIn("hint_spin_loop_demo", frags)

            # Applying with --status implemented must fail closed.
            rc_bad, _, err_bad = _run_main([
                "core-call", "--id", "hint_second_demo", "--lean-ctor", "hintSecondDemo",
                "--rust-variant", "HintSecondDemo", "--category", "hint_intrinsic",
                "--rust-path", "core::hint::second_demo", "--status", "implemented",
                "--repo-root", str(root), "--apply",
            ])
            self.assertEqual(rc_bad, 2)
            self.assertIn("--status planned", err_bad)

            # Applying with core-call --new-taxonomy-construct must fail closed
            # without mutating ci/stdlib_intrinsics.toml.
            reg_snap = (root / "ci/stdlib_intrinsics.toml").read_text(encoding="utf-8")
            rc_new_tax, _, err_new_tax = _run_main([
                "core-call", "--id", "hint_new_tax_demo", "--lean-ctor", "hintNewTaxDemo",
                "--rust-variant", "HintNewTaxDemo", "--category", "hint_intrinsic",
                "--rust-path", "core::hint::new_tax_demo",
                "--taxonomy-construct", "brand_new_construct_demo",
                "--new-taxonomy-construct", "--repo-root", str(root), "--apply",
            ])
            self.assertEqual(rc_new_tax, 2)
            self.assertIn("canonical_taxonomy_v1.json", err_new_tax)
            self.assertEqual((root / "ci/stdlib_intrinsics.toml").read_text(encoding="utf-8"), reg_snap)

            # Rollback / preflight: non-directory cluster path must leave
            # ci/stdlib_intrinsics.toml untouched.
            shutil.rmtree(root / "tests/corpora/v2_coverage/AssignV2")
            (root / "tests/corpora/v2_coverage/AssignV2").write_text("not a dir", encoding="utf-8")
            rc_nondir, _, err_nondir = _run_main([
                "core-call", "--id", "hint_rollback_demo", "--lean-ctor", "hintRollbackDemo",
                "--rust-variant", "HintRollbackDemo", "--category", "hint_intrinsic",
                "--rust-path", "core::hint::rollback_demo", "--cluster", "AssignV2",
                "--repo-root", str(root), "--apply",
            ])
            self.assertEqual(rc_nondir, 2)
            self.assertIn("expected directory", err_nondir)
            self.assertEqual((root / "ci/stdlib_intrinsics.toml").read_text(encoding="utf-8"), reg_snap)
            (root / "tests/corpora/v2_coverage/AssignV2").unlink()
            shutil.copytree(REPO_ROOT / "tests/corpora/v2_coverage/AssignV2", root / "tests/corpora/v2_coverage/AssignV2")

            # Exception during post-write v2_coverage validation rolls back
            # both the new fragment and ci/stdlib_intrinsics.toml.
            with mock.patch.object(
                scaffolder, "load_v2_coverage_fragments", side_effect=OSError("disk error")
            ):
                rc_exc, _, err_exc = _run_main([
                    "core-call", "--id", "hint_exc_rollback", "--lean-ctor", "hintExcRollback",
                    "--rust-variant", "HintExcRollback", "--category", "hint_intrinsic",
                    "--rust-path", "core::hint::exc_rollback", "--repo-root", str(root),
                    "--apply",
                ])
            self.assertEqual(rc_exc, 2)
            self.assertIn("disk error", err_exc)
            self.assertEqual((root / "ci/stdlib_intrinsics.toml").read_text(encoding="utf-8"), reg_snap)
            self.assertFalse(
                (root / "tests/corpora/v2_coverage/CoreDispatchV2/hint_exc_rollback.json").exists()
            )

            # Apply for mir-ty updates only v2_coverage (not stdlib_intrinsics).
            reg_before = (root / "ci/stdlib_intrinsics.toml").read_text(encoding="utf-8")
            rc_ty, out_ty, err_ty = _run_main([
                "--kind", "mir-ty", "--id", "apply_ty_demo", "--lean-ctor", "applyTyDemo",
                "--rust-variant", "ApplyTyDemo", "--repo-root", str(root), "--apply", "--json",
            ])
            self.assertEqual(rc_ty, 0, msg=err_ty)
            self.assertEqual(
                json.loads(out_ty)["applied_files"],
                ["tests/corpora/v2_coverage/RvaluesV2/apply_ty_demo.json"],
            )
            self.assertEqual((root / "ci/stdlib_intrinsics.toml").read_text(encoding="utf-8"), reg_before)
            frags, cov_errs = v2_cov.load_v2_coverage_fragments(root)
            self.assertEqual(cov_errs, [])
            self.assertIn("apply_ty_demo", frags)


class ScaffoldNegativeControlTests(unittest.TestCase):
    def test_rejects_duplicate_core_call_id_variant_and_rust_path(self) -> None:
        cases = [
            (["core-call", "--id", "slice_len", "--lean-ctor", "freshUniqueOp",
              "--rust-variant", "FreshUniqueOp", "--category", "slice_intrinsic",
              "--rust-path", "core::slice::fresh_unique_op"], "duplicate id"),
            (["core-call", "--id", "fresh_vec_resize_id", "--lean-ctor", "vecResize",
              "--rust-variant", "VecResize", "--category", "alloc_intrinsic",
              "--rust-path", "alloc::vec::fresh_unique_resize"], "duplicate lean_ctor"),
            (["core-call", "--id", "fresh_slice_len_alias", "--lean-ctor", "freshSliceLenAlias",
              "--rust-variant", "FreshSliceLenAlias", "--category", "slice_intrinsic",
              "--rust-path", "core::slice::<impl [T]>::len"], "duplicate rust_path"),
        ]
        for argv, needle in cases:
            with self.subTest(needle=needle):
                rc, _, err = _run_main(argv)
                self.assertEqual(rc, 2)
                self.assertIn(needle, err)

    def test_rejects_duplicate_mir_ty_in_taxonomy(self) -> None:
        rc, _, err = _run_main([
            "mir-ty", "--id", "dup_nonzero_ty", "--lean-ctor", "nonZero", "--rust-variant", "NonZero",
        ])
        self.assertEqual(rc, 2)
        self.assertIn("duplicate taxonomy variant", err)

    def test_rejects_duplicate_v2_coverage_op_id(self) -> None:
        rc, _, err = _run_main([
            "mir-ty", "--id", "endian_byte_conversions_v2",
            "--lean-ctor", "freshEndianTy", "--rust-variant", "FreshEndianTy",
        ])
        self.assertEqual(rc, 2)
        self.assertIn("duplicate V2Coverage op", err)

    def test_rejects_invalid_identifiers_newlines_injection_and_bad_casing(self) -> None:
        bad_cases = [
            (["core-call", "--id", "good_id\n", "--lean-ctor", "goodId", "--rust-variant", "GoodId",
              "--category", "hint_intrinsic", "--rust-path", "core::hint::good_id"], "control"),
            (["core-call", "--id", "good_id_two", "--lean-ctor", "goodId\ninj", "--rust-variant", "GoodId",
              "--category", "hint_intrinsic", "--rust-path", "core::hint::good_id_two"], "control"),
            (["core-call", "--id", "good_id_three", "--lean-ctor", "GoodId", "--rust-variant", "GoodId",
              "--category", "hint_intrinsic", "--rust-path", "core::hint::good_id_three"], "invalid lean_ctor"),
            (["core-call", "--id", "good_id_four", "--lean-ctor", "goodId", "--rust-variant", "good_id",
              "--category", "hint_intrinsic", "--rust-path", "core::hint::good_id_four"], "invalid rust_variant"),
            (["core-call", "--id", "good_id_five", "--lean-ctor", "otherName", "--rust-variant", "GoodId",
              "--category", "hint_intrinsic", "--rust-path", "core::hint::good_id_five"], "must match lowerCamelCase"),
            (["mir-ty", "--id", "match", "--lean-ctor", "freshTy", "--rust-variant", "FreshTy"], "reserved"),
            (["mir-ty", "--id", "fresh_match_ty", "--lean-ctor", "match", "--rust-variant", "Match"], "reserved Lean keyword"),
            (["core-call", "--id", "good_id_six", "--lean-ctor", "goodIdSix", "--rust-variant", "GoodIdSix",
              "--category", "hint_intrinsic", "--rust-path", 'core::hint::bad"; rm -rf /'], "invalid rust_path"),
            (["core-call", "--id", "good_id_seven", "--lean-ctor", "goodIdSeven", "--rust-variant", "GoodIdSeven",
              "--category", "hint_intrinsic", "--rust-path", "std::hint::black_box"], "invalid rust_path"),
            (["core-call", "--id", "good_id_eight", "--lean-ctor", "goodIdEight", "--rust-variant", "GoodIdEight",
              "--category", "hint_intrinsic", "--rust-path", "core::hint::good_id_eight",
              "--rust-style", "unit", "--param", "elem:ty"], "cannot have parameters"),
            (["core-call", "--id", "good_id_nine", "--lean-ctor", "goodIdNine", "--rust-variant", "GoodIdNine",
              "--category", "hint_intrinsic", "--rust-path", "core::hint::good_id_nine",
              "--rust-style", "struct"], "requires at least one --param"),
            (["core-call", "--id", "bad_tuple_multi", "--lean-ctor", "badTupleMulti", "--rust-variant", "BadTupleMulti",
              "--category", "hint_intrinsic", "--rust-path", "core::hint::bad_tuple_multi",
              "--rust-style", "tuple", "--param", "a:nat", "--param", "b:bool"], "single `int_ty` param"),
            (["mir-ty", "--id", "bad_tuple_ty", "--lean-ctor", "badTupleTy", "--rust-variant", "BadTupleTy",
              "--rust-style", "tuple", "--param", "elem:ty"], "single `int_ty` param"),
            (["mir-ty", "--id", "rust2024_kw_gen", "--lean-ctor", "rust2024KwGen", "--rust-variant", "Rust2024KwGen",
              "--param", "gen:nat"], "reserved Lean/Rust keyword"),
            (["mir-ty", "--id", "lean_kw_repeat", "--lean-ctor", "repeat", "--rust-variant", "Repeat"],
              "reserved Lean keyword"),
            (["mir-ty", "--id", "typo_construct_ty", "--lean-ctor", "typoConstructTy",
              "--rust-variant", "TypoConstructTy", "--taxonomy-construct", "nonexistent_construct_id"],
              "unknown taxonomy_construct"),
            (["mir-ty", "--id", "nonzero", "--lean-ctor", "freshNonzeroAlias",
              "--rust-variant", "FreshNonzeroAlias"], "already exists in taxonomy"),
            (["mir-ty", "--id", "kw_param_demo", "--lean-ctor", "kwParamDemo",
              "--rust-variant", "KwParamDemo", "--rust-style", "struct",
              "--param", "match_:nat"], "reserved Lean keyword binder"),
            (["core-call", "--id", "bidi_rlo_demo", "--lean-ctor", "bidiRloDemo",
              "--rust-variant", "BidiRloDemo", "--category", "hint_intrinsic",
              "--rust-path", "core::hint::bidi_rlo_demo",
              "--tier1-ineligible-reason", "safe text \u202e evil override"], "forbidden control, bidi/format"),
            (["core-call", "--id", "bidi_lri_demo", "--lean-ctor", "bidiLriDemo",
              "--rust-variant", "BidiLriDemo", "--category", "hint_intrinsic",
              "--rust-path", "core::hint::bidi_lri_demo",
              "--notes", "note with \u2066 isolate"], "forbidden control, bidi/format"),
            (["core-call", "--id", "zwsp_demo", "--lean-ctor", "zwspDemo",
              "--rust-variant", "ZwspDemo", "--category", "hint_intrinsic",
              "--rust-path", "core::hint::zwsp_demo",
              "--tier1-ineligible-reason", "zero\u200bwidth reason text"], "forbidden control, bidi/format"),
            (["core-call", "--id", "c1_ctrl_demo", "--lean-ctor", "c1CtrlDemo",
              "--rust-variant", "C1CtrlDemo", "--category", "hint_intrinsic",
              "--rust-path", "core::hint::c1_ctrl_demo",
              "--tier1-ineligible-reason", "c1 control \u0085 reason text"], "forbidden control, bidi/format"),
            (["core-call", "--kind", "mir-ty", "--id", "foo", "--lean-ctor", "foo",
              "--rust-variant", "Foo"], "conflicting subcommand"),
        ]
        for argv, needle in bad_cases:
            with self.subTest(needle=needle):
                rc, _, err = _run_main(argv)
                self.assertEqual(rc, 2)
                self.assertIn(needle, err)

    def test_notes_value_resembling_kind_flag_is_not_misparsed(self) -> None:
        self.assertEqual(scaffolder._toml_str("caf\u00e9"), '"caf\\u00E9"')
        self.assertEqual(scaffolder._toml_str("a\U0001f600b"), '"a\\U0001F600b"')
        self.assertEqual(
            scaffolder._normalize_argv(["core-call", "--notes", "--kind=mir-ty"]),
            ["core-call", "--notes", "--kind=mir-ty"],
        )
        rc, stdout, stderr = _run_main([
            "core-call", "--id", "notes_flag_demo", "--lean-ctor", "notesFlagDemo",
            "--rust-variant", "NotesFlagDemo", "--category", "hint_intrinsic",
            "--rust-path", "core::hint::notes_flag_demo",
            "--notes=--kind=mir-ty", "--dry-run", "--json",
        ])
        self.assertEqual(rc, 0, msg=stderr)
        data = json.loads(stdout)
        self.assertEqual(data["kind"], "core-call")
        self.assertEqual(data["artifacts"]["v2_coverage_fragment"]["notes"], "--kind=mir-ty")

    def test_rejects_path_traversal_symlinks_and_protected_output_dirs(self) -> None:
        base_argv = [
            "core-call", "--id", "safe_op_path_test", "--lean-ctor", "safeOpPathTest",
            "--rust-variant", "SafeOpPathTest", "--category", "hint_intrinsic",
            "--rust-path", "core::hint::safe_op_path_test",
        ]
        with tempfile.TemporaryDirectory(prefix="anneal-path-neg-") as tmp:
            tmp_path = Path(tmp)
            real_target = tmp_path / "real_target"
            real_target.mkdir()
            sym_dir = tmp_path / "sym_out"
            sym_dir.symlink_to(real_target)
            bad_dirs = [
                ("../escape_dir", "path traversal"),
                (f"{tmp}/sub/../escape", "path traversal"),
                (str(sym_dir), "symlink"),
                (str(sym_dir / "nested"), "symlink"),
                (str(REPO_ROOT), "repository root"),
                (str(REPO_ROOT / "trusted/lean/out"), "protected repository path"),
                (str(REPO_ROOT / ".git/out"), "protected repository path"),
                (str(REPO_ROOT / ".github/out"), "protected repository path"),
                ("bad\ndir", "control characters"),
            ]
            for out_dir, needle in bad_dirs:
                with self.subTest(out_dir=out_dir):
                    rc, _, err = _run_main([*base_argv, "--output-dir", out_dir])
                    self.assertEqual(rc, 2)
                    self.assertIn(needle, err)
            self.assertEqual(list(real_target.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
