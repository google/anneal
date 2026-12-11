# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/check_cartridges_lock.py`."""

from __future__ import annotations

import contextlib
import copy
import io
import json
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_cartridges_lock as ccl


def _base_lock() -> dict:
    return {
        "schema_version": 1,
        "reference_lean_id": "v4.34.1",
        "polarized_bridge_rustc_commit": "0" * 40,
        "cartridges": [
            {
                "id": "Trusted.Core",
                "namespace_prefix": "Trusted.Framework",
                "stability": "vetted",
                "parents": [],
                "stage_l_required": False,
            },
            {
                "id": "C-MIR",
                "namespace_prefix": "Trusted.MirSemantics",
                "stability": "vetted",
                "parents": ["Trusted.Core"],
                "stage_l_required": True,
                "required_semantic_epoch": 1,
            },
            {
                "id": "C-MIR-Alloc",
                "namespace_prefix": "Trusted.MirSemantics.Alloc",
                "stability": "candidate:mir_alloc",
                "parents": ["C-MIR"],
                "incompatible_with": ["C-MIR-AllocAlt"],
                "stage_l_required": True,
                "required_semantic_epoch": 1,
            },
            {
                "id": "C-MIR-AllocAlt",
                "namespace_prefix": "Trusted.MirSemantics.AllocAlt",
                "stability": "candidate:mir_alloc_alt",
                "parents": ["C-MIR"],
                "incompatible_with": ["C-MIR-Alloc"],
                "stage_l_required": True,
                "required_semantic_epoch": 1,
            },
            {
                "id": "C-Cpp",
                "namespace_prefix": "Trusted.CppSemantics",
                "stability": "candidate:cpp",
                "parents": ["Trusted.Core"],
                "stage_l_required": False,
            },
        ],
    }


class CheckCartridgesLockTests(unittest.TestCase):
    def test_valid_lock_and_candidate_derivation(self):
        lock = _base_lock()
        self.assertEqual(ccl.validate_cartridges_lock(lock), [])

        carts, feats = ccl.derive_observed_candidates(
            lock, ["Trusted.MirSemantics.evalStmt"]
        )
        self.assertEqual(carts, ["C-MIR", "Trusted.Core"])
        self.assertEqual(feats, [])

        carts, feats = ccl.derive_observed_candidates(
            lock, ["Trusted.MirSemantics.Alloc.allocBytes"]
        )
        self.assertEqual(carts, ["C-MIR", "C-MIR-Alloc", "Trusted.Core"])
        self.assertEqual(feats, ["mir_alloc"])

    def test_incompatible_cartridges_rejected_at_derivation(self):
        lock = _base_lock()
        with self.assertRaisesRegex(ValueError, "incompatible cartridges"):
            ccl.derive_observed_candidates(
                lock,
                [
                    "Trusted.MirSemantics.Alloc.a",
                    "Trusted.MirSemantics.AllocAlt.b",
                ],
            )

    def test_vetted_cannot_depend_on_candidate_and_core_must_be_vetted(self):
        lock = _base_lock()
        lock["cartridges"][1]["parents"].append("C-Cpp")
        errs = ccl.validate_cartridges_lock(lock)
        self.assertTrue(
            any("vetted cartridge `C-MIR` may not depend on candidate" in e for e in errs),
            errs,
        )

        lock2 = copy.deepcopy(_base_lock())
        lock2["cartridges"][0]["stability"] = "candidate:core_exp"
        errs2 = ccl.validate_cartridges_lock(lock2)
        self.assertTrue(any("Trusted.Core" in e for e in errs2), errs2)

        # A candidate cartridge under a different ID still cannot claim
        # `Trusted.Core` or root `Trusted` as its `namespace_prefix`.
        lock3 = copy.deepcopy(_base_lock())
        lock3["cartridges"].append({
            "id": "C-SneakyCore",
            "namespace_prefix": "Trusted.Core",
            "stability": "candidate:sneaky",
            "parents": [],
            "stage_l_required": False,
        })
        errs3 = ccl.validate_cartridges_lock(lock3)
        self.assertTrue(any("C-SneakyCore" in e for e in errs3), errs3)

    def test_cycles_cross_domain_refinements_and_asymmetry_rejected(self):
        lock = _base_lock()
        lock["cartridges"][2]["parents"].append("C-Cpp")
        errs = ccl.validate_cartridges_lock(lock)
        self.assertTrue(any("cross-domain parent" in e for e in errs), errs)

        lock2 = _base_lock()
        lock2["cartridges"][2]["incompatible_with"] = []
        errs2 = ccl.validate_cartridges_lock(lock2)
        self.assertTrue(any("asymmetric" in e for e in errs2), errs2)

        lock3 = _base_lock()
        lock3["cartridges"][2]["parents"] = ["C-MIR-AllocAlt"]
        lock3["cartridges"][3]["parents"] = ["C-MIR-Alloc"]
        errs3 = ccl.validate_cartridges_lock(lock3)
        self.assertTrue(any("cycle detected" in e for e in errs3), errs3)

    def test_root_trusted_prefix_and_three_level_hierarchy_enforced(self):
        # Even when `Trusted.Core` owns root prefix `Trusted`, nested
        # refinements must still declare their immediate enclosing domain
        # (`C-MIR`) and cannot take cross-domain parents (`C-Cpp`).
        lock = _base_lock()
        lock["cartridges"][0]["namespace_prefix"] = "Trusted"
        self.assertEqual(ccl.validate_cartridges_lock(lock), [])

        lock_cross = copy.deepcopy(lock)
        lock_cross["cartridges"][2]["parents"].append("C-Cpp")
        errs_cross = ccl.validate_cartridges_lock(lock_cross)
        self.assertTrue(any("cross-domain parent" in e for e in errs_cross), errs_cross)

        lock_skip = copy.deepcopy(lock)
        lock_skip["cartridges"][2]["parents"] = ["Trusted.Core"]
        errs_skip = ccl.validate_cartridges_lock(lock_skip)
        self.assertTrue(
            any("enclosing domain `C-MIR`" in e for e in errs_skip), errs_skip
        )

        # 3-level hierarchy: `C-MIR` -> `C-MIR-Alloc` -> `C-MIR-Alloc-Sub`.
        lock_3 = copy.deepcopy(lock)
        lock_3["cartridges"].append({
            "id": "C-MIR-Alloc-Sub",
            "namespace_prefix": "Trusted.MirSemantics.Alloc.Sub",
            "stability": "candidate:mir_alloc_sub",
            "parents": ["C-MIR"],
            "stage_l_required": True,
            "required_semantic_epoch": 1,
        })
        errs_3 = ccl.validate_cartridges_lock(lock_3)
        self.assertTrue(
            any("enclosing domain `C-MIR-Alloc`" in e for e in errs_3), errs_3
        )
        lock_3["cartridges"][-1]["parents"] = ["C-MIR-Alloc"]
        self.assertEqual(ccl.validate_cartridges_lock(lock_3), [])

    def test_bool_schema_duplicate_keys_incompatible_ancestors_and_symlinks(self):
        lock_bool = _base_lock()
        lock_bool["schema_version"] = True
        errs_bool = ccl.validate_cartridges_lock(lock_bool)
        self.assertTrue(any("schema_version" in e for e in errs_bool), errs_bool)

        # Float `1.0` must be rejected (schema requires integer 1).
        lock_float = _base_lock()
        lock_float["schema_version"] = 1.0
        errs_float = ccl.validate_cartridges_lock(lock_float)
        self.assertTrue(any("schema_version" in e for e in errs_float), errs_float)

        # Vetted cartridge nested inside a candidate namespace must be rejected.
        lock_nest = _base_lock()
        lock_nest["cartridges"].append({
            "id": "C-Cpp-Vetted",
            "namespace_prefix": "Trusted.CppSemantics.Sub",
            "stability": "vetted",
            "parents": ["Trusted.Core"],
            "stage_l_required": False,
        })
        errs_nest = ccl.validate_cartridges_lock(lock_nest)
        self.assertTrue(
            any("may not nest inside candidate cartridge" in e for e in errs_nest),
            errs_nest,
        )

        # Mutually incompatible ancestors in a single cartridge's closure fail.
        lock_inc = _base_lock()
        lock_inc["cartridges"].append({
            "id": "C-MIR-Both",
            "namespace_prefix": "Trusted.MirSemantics.Both",
            "stability": "candidate:mir_both",
            "parents": ["C-MIR-Alloc", "C-MIR-AllocAlt"],
            "stage_l_required": True,
            "required_semantic_epoch": 1,
        })
        errs_inc = ccl.validate_cartridges_lock(lock_inc)
        self.assertTrue(
            any("mutually incompatible ancestors" in e for e in errs_inc),
            errs_inc,
        )

        with tempfile.TemporaryDirectory(prefix="anneal-cart-lock-") as tmp:
            root = Path(tmp)
            # Dangling symlink must fail closed rather than returning OK.
            dangling = root / "dangling.json"
            dangling.symlink_to(root / "does-not-exist.json")
            errs_sym = ccl.check_file(dangling, repo_root=root)
            self.assertTrue(any("symlinks are forbidden" in e for e in errs_sym), errs_sym)

            # Symlinked parent directory must also fail closed.
            real_sub = root / "real_sub"
            real_sub.mkdir()
            (real_sub / "cartridges.lock.json").write_text(
                json.dumps(_base_lock()), encoding="utf-8"
            )
            link_sub = root / "link_sub"
            link_sub.symlink_to(real_sub)
            errs_psym = ccl.check_file(
                link_sub / "cartridges.lock.json", repo_root=root
            )
            self.assertTrue(
                any("symlinks are forbidden" in e for e in errs_psym), errs_psym
            )

            # `--require-exists` rejects missing lock file.
            missing = root / "missing.json"
            self.assertEqual(
                ccl.check_file(missing, require_exists=False, repo_root=root), []
            )
            errs_req = ccl.check_file(missing, require_exists=True, repo_root=root)
            self.assertTrue(any("missing" in e for e in errs_req), errs_req)

            # Duplicate JSON keys are rejected.
            dup = root / "dup.json"
            dup.write_text('{"schema_version": 1, "schema_version": 2}\n', encoding="utf-8")
            errs_dup = ccl.check_file(dup, repo_root=root)
            self.assertTrue(any("duplicate JSON key" in e for e in errs_dup), errs_dup)

    def test_symlinked_host_ancestor_and_relative_lock_containment(self):
        with tempfile.TemporaryDirectory(prefix="anneal-cart-host-") as tmp:
            base = Path(tmp)
            real_host = base / "private_var"
            real_repo = real_host / "repo"
            (real_repo / "trusted/locks").mkdir(parents=True)
            lock_file = real_repo / "trusted/locks/cartridges.lock.json"
            lock_file.write_text(json.dumps(_base_lock()), encoding="utf-8")

            # Simulate macOS `/var -> private/var` or a symlinked `TMPDIR`.
            sym_host = base / "var_alias"
            sym_host.symlink_to(real_host)
            sym_repo = sym_host / "repo"
            sym_lock = sym_repo / "trusted/locks/cartridges.lock.json"
            sym_missing = sym_repo / "trusted/locks/missing.json"

            # External / unbounded `repo_root=None` beneath a symlinked host
            # ancestor must succeed on regular/missing files and reject a leaf
            # symlink.
            self.assertEqual(ccl.check_file(sym_lock), [])
            self.assertEqual(ccl.check_file(sym_missing, require_exists=False), [])
            errs_req = ccl.check_file(sym_missing, require_exists=True)
            self.assertTrue(any("missing" in e for e in errs_req), errs_req)

            leaf_link = real_repo / "trusted/locks/leaf_link.json"
            leaf_link.symlink_to(lock_file)
            errs_leaf = ccl.check_file(sym_repo / "trusted/locks/leaf_link.json")
            self.assertTrue(
                any("symlinks are forbidden" in e for e in errs_leaf), errs_leaf
            )

            # Passing either the symlinked or resolved repo root allows regular
            # files beneath the host symlink while still rejecting repo-internal
            # symlinks and missing paths that escape `repo_root`.
            self.assertEqual(ccl.check_file(sym_lock, repo_root=sym_repo), [])
            self.assertEqual(ccl.check_file(sym_lock, repo_root=real_repo), [])
            self.assertEqual(
                ccl.check_file(sym_missing, require_exists=False, repo_root=real_repo),
                [],
            )
            errs_in_sym = ccl.check_file(
                sym_repo / "trusted/locks/leaf_link.json", repo_root=real_repo
            )
            self.assertTrue(
                any("symlinks are forbidden" in e for e in errs_in_sym), errs_in_sym
            )
            errs_esc = ccl.check_file(
                sym_repo / "../outside.json", repo_root=real_repo
            )
            self.assertTrue(
                any("escapes repository root" in e for e in errs_esc), errs_esc
            )

            # External symlink directory jumping into a repo subdir must fail
            # closed when checked against `repo_root`.
            jump_dir = base / "jump_locks"
            jump_dir.symlink_to(real_repo / "trusted/locks")
            errs_jump = ccl.check_file(
                jump_dir / "cartridges.lock.json", repo_root=real_repo
            )
            self.assertTrue(
                any("symlinks are forbidden" in e for e in errs_jump), errs_jump
            )

            # Relative `--lock` paths inside the repo infer `repo_root` (even
            # when CWD is accessed via a symlinked host ancestor) and enforce
            # repo-internal symlink / containment rules.
            outside_dir = base / "outside"
            outside_dir.mkdir()
            outside_lock = outside_dir / "ext.json"
            outside_lock.write_text(json.dumps(_base_lock()), encoding="utf-8")
            escape_dir = real_repo / "trusted/escape_dir"
            escape_dir.symlink_to(outside_dir)

            prev_cwd = os.getcwd()
            try:
                os.chdir(sym_repo)
                rel_ok = Path("trusted/locks/cartridges.lock.json")
                self.assertEqual(ccl._infer_repo_root(rel_ok, real_repo), real_repo)
                self.assertEqual(ccl.check_file(rel_ok, repo_root=real_repo), [])

                rel_esc = Path("trusted/escape_dir/ext.json")
                self.assertEqual(ccl._infer_repo_root(rel_esc, real_repo), real_repo)
                errs_rel_esc = ccl.check_file(rel_esc, repo_root=real_repo)
                self.assertTrue(
                    any("symlinks are forbidden" in e for e in errs_rel_esc),
                    errs_rel_esc,
                )

                # External `--lock` path outside the repo (even via symlinked
                # host ancestor) infers `None` and validates cleanly.
                sym_outside = base / "var_outside"
                sym_outside.symlink_to(outside_dir)
                ext_via_sym = sym_outside / "ext.json"
                self.assertIsNone(ccl._infer_repo_root(ext_via_sym, real_repo))
                self.assertEqual(ccl.check_file(ext_via_sym, repo_root=None), [])
            finally:
                os.chdir(prev_cwd)

            # CLI `main()` succeeds on an external lock under a symlinked
            # ancestor and succeeds on a relative lock path inside the repo.
            sym_outside_lock = (base / "var_outside") / "ext.json"
            self.assertEqual(ccl.main(["--lock", str(sym_outside_lock)]), 0)
            repo_root = Path(__file__).resolve().parent.parent
            prev_cwd = os.getcwd()
            try:
                os.chdir(repo_root)
                self.assertEqual(
                    ccl._infer_repo_root(
                        Path("trusted/locks/cartridges.lock.json"), repo_root
                    ),
                    repo_root,
                )
                self.assertEqual(
                    ccl.main(["--lock", "trusted/locks/cartridges.lock.json"]), 0
                )
            finally:
                os.chdir(prev_cwd)

    def test_json_schema_aligns_with_validator(self):
        schema_path = Path(__file__).resolve().parent / "schemas/cartridges.lock.schema.json"
        schema = json.loads(schema_path.read_text(encoding="utf-8"))
        self.assertEqual(set(schema["properties"].keys()), set(ccl.ALLOWED_TOP_KEYS))
        item_schema = schema["properties"]["cartridges"]["items"]
        self.assertEqual(set(item_schema["properties"].keys()), set(ccl.ALLOWED_CARTRIDGE_KEYS))
        self.assertIn("pattern", schema["properties"]["reference_lean_id"])
        self.assertIn("if", item_schema)
        self.assertIn("then", item_schema)


REPO_ROOT = Path(__file__).resolve().parent.parent
_TREE_PARTS = (
    "trusted/lean",
    "trusted/correspondence",
    "trusted/locks",
    ".github/CODEOWNERS",
)
_HEADER_RE = re.compile(r"(?m)^[ \t]*-- anneal-trust-tier:.*$")


def _copy_tree(dst: Path) -> None:
    """Copy the files Leg A and Leg B read into `dst`."""
    for part in _TREE_PARTS:
        src = REPO_ROOT / part
        if src.is_dir():
            shutil.copytree(src, dst / part, ignore=shutil.ignore_patterns(".lake"))
        else:
            (dst / part).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, dst / part)


def _set_header(path: Path, new_line: str) -> None:
    text = path.read_text(encoding="utf-8")
    path.write_text(_HEADER_RE.sub(lambda _: new_line, text, count=1), encoding="utf-8")


def _tree_errors(root: Path) -> list[str]:
    return ccl.check_tree(root, root / ccl.LOCK_REL)


class TierAndOwnershipParityTests(unittest.TestCase):
    def test_valid_candidate_features_match_lean_auditor(self):
        types = (REPO_ROOT / "trusted/audit/TrustedBoundary/Types.lean").read_text(
            encoding="utf-8"
        )
        m = re.search(r"def validCandidateFeatures : List Name :=\s*\[([^\]]*)\]", types)
        self.assertIsNotNone(m)
        lean = {x.strip().lstrip("`") for x in m.group(1).split(",")}
        self.assertEqual(lean, set(ccl.VALID_CANDIDATE_FEATURES))

    def test_extract_trust_tiers_follows_lean_parser(self):
        d = "-- anneal-trust-tier:"
        self.assertEqual(ccl.extract_trust_tiers(f"{d} vetted\nimport X\n"), ["vetted"])
        # Indented directives with tabs and CR still count, as in Lean.
        self.assertEqual(
            ccl.extract_trust_tiers(f"/- doc -/\n  \t{d}\tvetted\r\n"), ["vetted"]
        )
        self.assertEqual(ccl.extract_trust_tiers("import X\n"), [])
        self.assertEqual(
            ccl.extract_trust_tiers(f"{d} vetted\n{d} candidate:mir_ast\n"),
            ["vetted", "candidate:mir_ast"],
        )
        # A directive mid-line is not a directive.
        self.assertEqual(ccl.extract_trust_tiers(f"x {d} vetted\n"), [])
        # Whitespace that only some parsers trim makes the line ambiguous.
        self.assertIsNone(ccl.extract_trust_tiers(f"\x0c{d} vetted\n"))

    def test_live_repo_has_zero_parity_mismatches(self):
        lock = REPO_ROOT / ccl.LOCK_REL
        self.assertEqual(ccl.check_tree(REPO_ROOT, lock), [])
        data = json.loads(lock.read_text(encoding="utf-8"))
        self.assertEqual(len(data["cartridges"]), 9)
        modules = [
            rel
            for root in ccl.TRUSTED_LEAN_ROOTS
            for rel in ccl._walk_lean_files(REPO_ROOT, root)[0]
        ]
        # `Trusted.lean`, 33 modules under `trusted/lean/Trusted/`, and 6
        # under `trusted/correspondence/`, as of this lock's introduction.
        self.assertGreaterEqual(len(modules), 40)

    def test_leg_a_rejects_lock_and_header_spoofing(self):
        mir_ast = "trusted/lean/Trusted/MirAst/Types.lean"
        cases = {
            "lock entry retiered": (
                lambda r: _retier(r, "Trusted.MirAst", "candidate:mir_semantics"),
                "tier_mismatch",
            ),
            "undefined candidate feature": (
                lambda r: _retier(r, "Trusted.Framework", "candidate:cpp_semantics"),
                "not accepted by the Lean auditor",
            ),
            "new vetted module": (
                lambda r: (r / "trusted/lean/Trusted/Evil.lean").write_text(
                    "-- anneal-trust-tier: vetted\n", encoding="utf-8"
                ),
                "unmapped_trusted_namespace",
            ),
            "string-prefix namespace": (
                lambda r: (r / "trusted/lean/Trusted/MirAstEvil.lean").write_text(
                    "-- anneal-trust-tier: candidate:mir_ast\n", encoding="utf-8"
                ),
                "unmapped_trusted_namespace",
            ),
            "candidate header flipped to vetted": (
                lambda r: _set_header(r / mir_ast, "-- anneal-trust-tier: vetted"),
                "tier_mismatch",
            ),
            "indented tab/CR vetted header": (
                lambda r: _set_header(r / mir_ast, "  \t-- anneal-trust-tier:\tvetted\r"),
                "tier_mismatch",
            ),
            "feature laundering": (
                lambda r: _set_header(
                    r / mir_ast, "-- anneal-trust-tier: candidate:mir_semantics"
                ),
                "tier_mismatch",
            ),
            "header removed": (
                lambda r: _set_header(r / mir_ast, "-- no tier"),
                "found 0",
            ),
            "header duplicated": (
                lambda r: (r / mir_ast).write_text(
                    "-- anneal-trust-tier: vetted\n"
                    + (r / mir_ast).read_text(encoding="utf-8"),
                    encoding="utf-8",
                ),
                "found 2",
            ),
            "second root module": (
                lambda r: shutil.copy2(
                    r / "trusted/lean/Trusted.lean", r / "trusted/correspondence/Trusted.lean"
                ),
                "also defined by",
            ),
            "non-Trusted module in trusted root": (
                lambda r: (r / "trusted/lean/Other.lean").write_text(
                    "-- anneal-trust-tier: vetted\n", encoding="utf-8"
                ),
                "outside the `Trusted` namespace",
            ),
            "symlinked module directory": (
                lambda r: _symlink_dir(
                    r / "trusted/lean/Trusted/MirAst", r / "trusted/lean/Trusted/Hidden"
                ),
                "symlinked directories are forbidden",
            ),
            "missing correspondence root": (
                lambda r: shutil.rmtree(r / "trusted/correspondence"),
                "required directory is missing",
            ),
            "root module removed": (
                lambda r: (r / "trusted/lean/Trusted.lean").unlink(),
                "root module `Trusted` is missing",
            ),
            "Lean root replaced by symlink to empty directory": (
                lambda r: _replace_with_empty_symlink(r, "trusted/lean"),
                "symlinks are forbidden",
            ),
            ".github replaced by symlink": (
                lambda r: _replace_with_copied_symlink(r, ".github"),
                "symlinks are forbidden",
            ),
        }
        for name, (mutate, needle) in cases.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as td:
                root = Path(td)
                _copy_tree(root)
                self.assertEqual(_tree_errors(root), [])
                mutate(root)
                errs = _tree_errors(root)
                self.assertTrue(any(needle in e for e in errs), errs)
                with contextlib.redirect_stderr(io.StringIO()):
                    rc = ccl.main(["--repo-root", str(root)])
                self.assertEqual(rc, 1)

    def test_leg_b_requires_code_owner_for_vetted_files(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _copy_tree(root)
            co = root / ccl.CODEOWNERS_REL
            co.write_text("/ci/** @joshlf\n", encoding="utf-8")
            errs = _tree_errors(root)
            self.assertTrue(
                any("trusted/lean/Trusted.lean: declares `vetted`" in e for e in errs), errs
            )
            co.write_text("/trusted/lean/Trusted.lean @joshlf\n", encoding="utf-8")
            self.assertEqual(_tree_errors(root), [])

            # A future `Trusted.Vetted` cartridge cannot be used by unowned
            # files: Leg A passes, Leg B rejects.
            _add_cartridge(root, "Trusted.Vetted", "vetted")
            vetted = root / "trusted/lean/Trusted/Vetted/X.lean"
            vetted.parent.mkdir()
            vetted.write_text("-- anneal-trust-tier: vetted\n", encoding="utf-8")
            errs = _tree_errors(root)
            self.assertEqual(
                errs,
                [
                    "trusted/lean/Trusted/Vetted/X.lean: declares `vetted` but no "
                    ".github/CODEOWNERS rule owns it (vetted Lean files require "
                    "code-owner review)"
                ],
            )
            co.write_text(
                "/trusted/lean/Trusted.lean @joshlf\n/trusted/lean/Trusted/Vetted/ @joshlf\n",
                encoding="utf-8",
            )
            self.assertEqual(_tree_errors(root), [])

            # Rules this check cannot model fail closed.
            for bad in (
                "/trusted/** \n",
                "/trusted/[lL]ean/** @joshlf\n",
                "!/x @joshlf\n",
                "/trusted/l**/Vetted.lean @joshlf\n",
                "trusted// @joshlf\n",
                "//trusted/lean/Trusted.lean @joshlf\n",
                "/trusted// @joshlf\n",
                "/trusted/./lean/ @joshlf\n",
                "/trusted/../trusted/ @joshlf\n",
                "** @joshlf\n",
                "/trusted/lean/**/ @joshlf\n",
            ):
                co.write_text(bad, encoding="utf-8")
                self.assertNotEqual(_tree_errors(root), [], bad)
            co.unlink()
            errs = _tree_errors(root)
            self.assertTrue(any("missing" in e for e in errs), errs)

    def test_codeowners_matcher_is_conservative(self):
        rules, errs = ccl.parse_codeowners(
            "# comment\n"
            "/trusted/** @a @b # trailing\n"
            "/docs/ @a\n"
            "*.golden @a\n"
            ".cargo/ @a\n"
            "/correspondence/Anneal/Mir/ProfileV2*.lean @a\n"
            "**/spec.json @a\n"
            "/x/**/y.lean @a\n"
        )
        self.assertEqual(errs, [])
        owned = lambda p: ccl.codeowners_owned(rules, p)
        for path in (
            "trusted/lean/Trusted.lean",
            "docs/a/b.md",
            "x/y/z.golden",
            "a/.cargo/config",
            "correspondence/Anneal/Mir/ProfileV2Foo.lean",
            "spec.json",
            "a/b/spec.json",
            "x/y.lean",
            "x/p/q/y.lean",
        ):
            self.assertTrue(owned(path), path)
        for path in (
            "trustedx/a.lean",
            "docs",
            "x/docs/a.md",
            "correspondence/Anneal/Mir/sub/ProfileV2Foo.lean",
            "a/xspec.json",
            "xy.lean",
            "z/x/y.lean",
        ):
            self.assertFalse(owned(path), path)

    def test_codeowners_rejects_invalid_owners_and_line_syntax(self):
        rules, errs = ccl.parse_codeowners(
            "/a/ @user @org/team-name user.name+x@example.com\r\n"
            "  # indented comment\n"
            "/b/\t@u-1\t# trailing comment\n"
        )
        self.assertEqual(errs, [])
        self.assertEqual(len(rules), 2)
        for bad in (
            "/trusted/lean/Trusted.lean nobody\n",
            "/trusted/lean/Trusted.lean @\n",
            "/trusted/lean/Trusted.lean @joshlf#comment\n",
            "/trusted/lean/Trusted.lean user#x@example.com\n",
            "/trusted/lean/Trusted.lean @-joshlf\n",
            "/trusted/lean/Trusted.lean @joshlf- \n",
            "/trusted/lean/Trusted.lean @org/\n",
            "/trusted/lean/Trusted.lean @a/b/c\n",
            "/trusted/lean/Trusted.lean user@\n",
            "/trusted/lean/Trusted.lean @joshlf\n/trusted/lean/Trusted.lean bogus\n",
            # A bare CR is not a line break: GitHub reads one comment line.
            "# comment\r/trusted/lean/Trusted.lean @joshlf\n",
            # Only spaces and tabs separate fields.
            "/trusted/lean/Trusted.lean\x0c@joshlf\n",
            "/trusted/lean/Trusted.lean\x0b@joshlf\n",
            "/trusted/lean/Trusted.lean\u00a0@joshlf\n",
            "/trusted/lean/Trusted.lean @joshlf\u2028/x @y\n",
            "\ufeff/trusted/lean/Trusted.lean @joshlf\n",
            "  /trusted/lean/Trusted.lean @joshlf\n",
        ):
            with self.subTest(bad=bad):
                _, errs = ccl.parse_codeowners(bad)
                self.assertNotEqual(errs, [])
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _copy_tree(root)
            co = root / ccl.CODEOWNERS_REL
            co.write_text(co.read_text(encoding="utf-8") + "/trusted/lean/Trusted.lean nobody\n",
                          encoding="utf-8")
            errs = _tree_errors(root)
            self.assertTrue(any("invalid owner `nobody`" in e for e in errs), errs)
            # The file is read without newline translation, so a bare CR on
            # disk keeps GitHub's single comment line (leaving the vetted root
            # unowned) instead of exposing an ownership rule.
            co.write_bytes(b"# comment\r/trusted/** @joshlf\n")
            errs = _tree_errors(root)
            self.assertNotEqual(errs, [])
            self.assertTrue(any("CODEOWNERS" in e for e in errs), errs)


class DependencyParityTests(unittest.TestCase):
    def test_parse_lean_imports_reads_only_the_header(self):
        ok = (
            "/- doc /- nested -/ -/\n"
            "-- anneal-trust-tier: vetted\n"
            "module\nprelude\n"
            "public import Init.NotationExtra\n"
            "import A.B -- trailing\n"
            "public meta import all C\n"
            "private import D import E\n"
            "@[expose] public section\n"
            "import NotHeader\n"
        )
        self.assertEqual(
            ccl.parse_lean_imports(ok),
            (["Init.NotationExtra", "A.B", "C", "D", "E"], None),
        )
        self.assertEqual(ccl.parse_lean_imports("public section\nimport X\n"), ([], None))
        self.assertEqual(ccl.parse_lean_imports(""), ([], None))
        for bad in (
            "/- unterminated\nimport X\n",
            "import\x0cTrusted.MirAst\n",
            "import Trusted.MirAst\x0c\n",
            "\ufeffimport Trusted.MirAst\n",
            "import «Trusted».MirAst\n",
            "import\n",
            "import Trusted..MirAst\n",
        ):
            with self.subTest(bad=bad):
                imports, err = ccl.parse_lean_imports(bad)
                self.assertIsNone(imports)
                self.assertIsNotNone(err)

    def test_parse_lean_imports_matches_lean_comment_lexing(self):
        # Lean's `whitespace` consumes `/-` together with the character after
        # it, so `/-/-/` is one closed comment; a two-character opener would
        # read it as a nested comment and swallow the imports that follow.
        lean_accepted = (
            "-- anneal-trust-tier: vetted\n/-/-/\nmodule\nprelude\n"
            "public import Init.Prelude\n-- -/\n-- -/\npublic def x : Nat := 1\n"
        )
        self.assertEqual(ccl.parse_lean_imports(lean_accepted), (["Init.Prelude"], None))
        for text, expected in (
            ("/-/-/\nimport Trusted.A\n", ["Trusted.A"]),
            ("/-/-/import Trusted.A\n-/\n", ["Trusted.A"]),
            ("/-/- -/\nimport Trusted.A\n", ["Trusted.A"]),
            ("import Trusted.A/-/-/import Trusted.B\n", ["Trusted.A", "Trusted.B"]),
            # A real nested comment still hides what it encloses.
            ("/- /- -/ import Trusted.Hidden -/\nimport Trusted.A\n", ["Trusted.A"]),
            ("/-x/- -/ import Trusted.Hidden -/\nimport Trusted.A\n", ["Trusted.A"]),
            # `/--/` opens a doc comment that the next `-/` closes.
            ("/--/\n-/\n", []),
            # CRLF is normalized as by `Lean.Parser.mkInputContext`.
            ("module\r\n-- c\r\nimport Trusted.A\r\nimport Trusted.B\r\n", ["Trusted.A", "Trusted.B"]),
            # A module doc after the imports ends the header normally.
            ("import Trusted.A\n/-! doc\nimport Trusted.B\n-/\npublic section\n", ["Trusted.A"]),
            ("import Trusted.A\n/-- doc -/\npublic def x := 1\n", ["Trusted.A"]),
        ):
            with self.subTest(text=text):
                self.assertEqual(ccl.parse_lean_imports(text), (expected, None))
        for bad in (
            # A doc comment ends the header; Lean rejects a header command
            # after it, and so does this check.
            "/--/ -/\nimport Trusted.A\n",
            "/-! doc -/\nmodule\nimport Trusted.A\n",
            "import Trusted.A\n/-- doc -/\nimport Trusted.B\n",
            "import Trusted.A\n/-! a -/ /-- b -/\npublic meta import Trusted.B\n",
            "/--/\nimport Trusted.A\n",
            "/-",
            "/-/",
            "/-/-",
            # Lean rejects tabs and isolated carriage returns between tokens.
            "import\tTrusted.A\n",
            "import Trusted.A\t\nimport Trusted.B\n",
            "module\rimport Trusted.A\n",
        ):
            with self.subTest(bad=bad):
                imports, err = ccl.parse_lean_imports(bad)
                self.assertIsNone(imports)
                self.assertIsNotNone(err)

    def test_lean_sources_are_read_without_newline_translation(self):
        # A lone `\r` does not end a `--` comment in Lean, so the import after
        # it is commented out; Python's text mode would split the line.
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "M.lean"
            path.write_bytes(b"module\n-- c\rimport Trusted.A\nimport Trusted.B\n")
            text = ccl._read_utf8_exact(path)
        self.assertIn("\r", text)
        self.assertEqual(ccl.parse_lean_imports(text), (["Trusted.B"], None))

    def test_live_lock_parents_follow_imports(self):
        data = json.loads((REPO_ROOT / ccl.LOCK_REL).read_text(encoding="utf-8"))
        required, errs = ccl.derive_required_parents(REPO_ROOT, data)
        self.assertEqual(errs, [])
        for cart in data["cartridges"]:
            self.assertEqual(sorted(cart["parents"]), sorted(required[cart["id"]]), cart["id"])
        # Ancestor closure now reaches the cartridges each module imports
        # (declaration names here are illustrative members of each prefix).
        for decl, expected in (
            ("Trusted.MirSemantics.Step.eval", ["mir_ast", "mir_semantics"]),
            ("Trusted.Framework.Envelope", ["mir_ast", "mir_semantics", "refinement"]),
            ("Trusted.Correspondence.Codec.x", ["mir_ast", "mir_semantics"]),
            ("Trusted.Framework.Bridge.x", ["mir_ast", "mir_semantics", "refinement"]),
        ):
            _, features = ccl.derive_observed_candidates(data, [decl])
            self.assertEqual(features, expected, decl)
        # `Trusted.MirSemantics` declares `Trusted.CrateTheorem` in
        # `namespace Trusted`; its name alone cannot place it, so derivation
        # refuses it instead of reporting it as vetted.
        self.assertEqual(ccl.derive_observed_candidates(data, ["Trusted"]), (["Trusted"], []))
        with self.assertRaisesRegex(ValueError, "no cartridge more specific than the root"):
            ccl.derive_observed_candidates(data, ["Trusted.CrateTheorem"])

    def test_leg_c_rejects_parent_drift(self):
        mir_sem = "trusted/lean/Trusted/MirSemantics/Ops.lean"
        cases = {
            "lock omits a real import edge": (
                lambda r: _edit_parents(
                    r, "Trusted.MirSemantics", lambda p: [x for x in p if x != "Trusted.MirAst"]
                ),
                "cartridge `Trusted.MirSemantics`: missing_parent `Trusted.MirAst`",
            ),
            "lock omits a lifted edge": (
                lambda r: _edit_parents(
                    r, "Trusted.Framework", lambda p: [x for x in p if x != "Trusted.MirModel"]
                ),
                "cartridge `Trusted.Framework`: missing_parent `Trusted.MirModel`",
            ),
            "lock adds an edge no import needs": (
                lambda r: _edit_parents(r, "Trusted.Correspondence", lambda p: p + ["Trusted.Framework"]),
                "unjustified_parent `Trusted.Framework`",
            ),
            "source adds an import": (
                lambda r: _add_import(r / mir_sem, "Trusted.Framework"),
                "cartridge `Trusted.MirSemantics`: missing_parent `Trusted.Framework`",
            ),
            "import of an unknown module": (
                lambda r: _add_import(r / mir_sem, "Trusted.Nowhere"),
                "imports `Trusted.Nowhere`, which is not a module",
            ),
            "unreadable import header": (
                lambda r: _add_import(r / mir_sem, "Trusted.Framework\x0c"),
                "cannot read Lean imports",
            ),
        }
        for name, (mutate, needle) in cases.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as td:
                root = Path(td)
                _copy_tree(root)
                self.assertEqual(_tree_errors(root), [])
                mutate(root)
                errs = _tree_errors(root)
                self.assertTrue(any(needle in e for e in errs), errs)
                with contextlib.redirect_stderr(io.StringIO()):
                    rc = ccl.main(["--repo-root", str(root)])
                self.assertEqual(rc, 1)

    def test_vetted_module_importing_candidate_is_rejected(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _copy_tree(root)
            # The vetted root module imports a candidate module: the lock must
            # list the edge, and listing it violates the root's rules.
            _add_import(root / ccl.ROOT_MODULE_PATH, "Trusted.MirAst")
            errs = _tree_errors(root)
            self.assertIn(
                "cartridge `Trusted`: missing_parent `Trusted.MirAst` "
                "(`Trusted` imports `Trusted.MirAst`)",
                errs,
            )
            _edit_parents(root, "Trusted", lambda p: p + ["Trusted.MirAst"])
            errs = _tree_errors(root)
            self.assertTrue(any("must not declare parents" in e for e in errs), errs)
            self.assertTrue(
                any("may not depend on candidate parent `Trusted.MirAst`" in e for e in errs),
                errs,
            )

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _copy_tree(root)
            # A non-root vetted cartridge whose module imports a candidate one.
            _add_cartridge(root, "Trusted.Vetted", "vetted")
            vetted = root / "trusted/lean/Trusted/Vetted.lean"
            vetted.write_text(
                "-- anneal-trust-tier: vetted\nmodule\nprelude\npublic import Trusted.MirAst\n",
                encoding="utf-8",
            )
            co = root / ccl.CODEOWNERS_REL
            co.write_text(
                co.read_text(encoding="utf-8") + "/trusted/lean/Trusted/Vetted.lean @joshlf\n",
                encoding="utf-8",
            )
            errs = _tree_errors(root)
            self.assertEqual(
                errs,
                [
                    "cartridge `Trusted.Vetted`: missing_parent `Trusted.MirAst` "
                    "(`Trusted.Vetted` imports `Trusted.MirAst`)"
                ],
            )
            _edit_parents(root, "Trusted.Vetted", lambda p: p + ["Trusted.MirAst"])
            errs = _tree_errors(root)
            self.assertIn(
                "vetted cartridge `Trusted.Vetted` may not depend on candidate parent "
                "`Trusted.MirAst`",
                errs,
            )
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(ccl.main(["--repo-root", str(root)]), 1)

    def test_print_required_parents_matches_lock(self):
        with tempfile.TemporaryDirectory() as td:
            # `--repo-root` without a lock fails rather than passing vacuously.
            with contextlib.redirect_stderr(io.StringIO()) as err:
                self.assertEqual(ccl.main(["--repo-root", td]), 1)
            self.assertIn("required lock file is missing", err.getvalue())
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = ccl.main(["--print-required-parents"])
        self.assertEqual(rc, 0)
        data = json.loads((REPO_ROOT / ccl.LOCK_REL).read_text(encoding="utf-8"))
        self.assertEqual(
            json.loads(out.getvalue()),
            {c["id"]: sorted(c["parents"]) for c in data["cartridges"]},
        )


def _edit_parents(root: Path, cid: str, edit) -> None:
    data = _lock_data(root)
    for cart in data["cartridges"]:
        if cart["id"] == cid:
            cart["parents"] = edit(cart["parents"])
    _write_lock(root, data)


def _add_import(path: Path, module: str) -> None:
    """Insert `import <module>` right after the first `import` line."""
    lines = path.read_text(encoding="utf-8").split("\n")
    idx = next(i for i, line in enumerate(lines) if "import " in line)
    lines.insert(idx + 1, f"public import {module}")
    path.write_text("\n".join(lines), encoding="utf-8")


def _symlink_dir(target: Path, link: Path) -> None:
    link.symlink_to(target, target_is_directory=True)


def _replace_with_empty_symlink(root: Path, rel: str) -> None:
    shutil.rmtree(root / rel)
    empty = root / "empty_dir"
    empty.mkdir()
    (root / rel).symlink_to(empty, target_is_directory=True)


def _replace_with_copied_symlink(root: Path, rel: str) -> None:
    moved = root / "moved_dir"
    (root / rel).rename(moved)
    (root / rel).symlink_to(moved, target_is_directory=True)


def _lock_data(root: Path) -> dict:
    return json.loads((root / ccl.LOCK_REL).read_text(encoding="utf-8"))


def _write_lock(root: Path, data: dict) -> None:
    (root / ccl.LOCK_REL).write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


def _retier(root: Path, cid: str, stability: str) -> None:
    data = _lock_data(root)
    for cart in data["cartridges"]:
        if cart["id"] == cid:
            cart["stability"] = stability
    _write_lock(root, data)


def _add_cartridge(root: Path, cid: str, stability: str) -> None:
    data = _lock_data(root)
    cart = copy.deepcopy(data["cartridges"][0])
    cart.update(id=cid, namespace_prefix=cid, stability=stability, parents=["Trusted"])
    data["cartridges"].append(cart)
    _write_lock(root, data)


if __name__ == "__main__":
    unittest.main()
