# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit and CLI tests for the static `ProofHealth` linter."""

from __future__ import annotations

import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

_CI_DIR = Path(__file__).resolve().parent
if str(_CI_DIR) not in sys.path:
    sys.path.insert(0, str(_CI_DIR))

from anneal_lsp.cli import main as cli_main  # noqa: E402
from anneal_lsp.client import mask_lean_comments  # noqa: E402
from anneal_lsp.proof_health import (  # noqa: E402
    SCHEMA, format_health_report, scan_lean_text, scan_path,
)


class ProofHealthRulesTests(unittest.TestCase):
    def test_blocking_dsimp_forbidden_sym_and_negative_exclusion(self) -> None:
        src = (
            "theorem t : True := by\n"
            "  dsimp [wpMirExecSym, foo.eq_def]\n"
            "  simp only [\n"
            "    Sequence.length,\n"
            "    -bar.eq_def,\n"
            "    -wpMirExecSym\n"
            "  ]\n"
            "  rw [baz.eq_def]\n"
            "  trivial\n"
        )
        fs = scan_lean_text(src, "T.lean")
        self.assertEqual(
            [(f.line, f.severity, f.rule, f.subrule, f.symbol) for f in fs],
            [(2, "error", "dsimp_forbidden_sym", "eq_def", "foo.eq_def"),
             (2, "error", "dsimp_forbidden_sym", "wpMirExecSym", "wpMirExecSym"),
             (4, "error", "dsimp_forbidden_sym", "Sequence.length", "Sequence.length")],
        )

    def test_blocking_dsimp_mir_body_and_raw_bitwise(self) -> None:
        src = (
            "theorem t : True := by\n"
            "  dsimp only [\n"
            "    Mir.foo.bar.body,\n"
            "    Captured.body_12,\n"
            "    Spec.bitwiseNatRec\n"
            "  ]\n"
            "  unfold bitwiseAndBits Anneal.NatBitwise.bitwiseOrBits at h\n"
            "  simp [Captured.body_12]\n"
            "  trivial\n"
        )
        fs = scan_lean_text(src, "M.lean")
        self.assertEqual(
            [(f.line, f.rule, f.subrule, f.symbol) for f in fs],
            [(3, "dsimp_mir_body_unfold", "mir_body", "Mir.foo.bar.body"),
             (4, "dsimp_mir_body_unfold", "captured_body", "Captured.body_12"),
             (5, "raw_bitwise_unfold", "bitwiseNatRec", "Spec.bitwiseNatRec"),
             (7, "raw_bitwise_unfold", "bitwiseAndBits", "bitwiseAndBits"),
             (7, "raw_bitwise_unfold", "bitwiseOrBits", "Anneal.NatBitwise.bitwiseOrBits")],
        )

    def test_blocking_low_profiler_threshold(self) -> None:
        src = (
            "set_option trace.profiler.threshold 0\n"
            "set_option trace.profiler.threshold 49\n"
            "set_option trace.profiler.threshold 50\n"
            "set_option trace.profiler.threshold 250\n"
        )
        fs = scan_lean_text(src, "P.lean")
        self.assertEqual(
            [(f.line, f.rule, f.subrule, f.symbol) for f in fs],
            [(1, "low_profiler_threshold", "", "trace.profiler.threshold"),
             (2, "low_profiler_threshold", "", "trace.profiler.threshold")],
        )

    def test_blocking_redundant_beq_decidable_eq(self) -> None:
        src = (
            "structure Good where\n"
            "  x : Nat\n"
            "deriving DecidableEq\n\n"
            "structure BadMulti where\n"
            "  x : Nat\n"
            "deriving Repr, BEq,\n"
            "  DecidableEq\n\n"
            "inductive BadInline | a | b deriving DecidableEq, BEq\n\n"
            "deriving instance BEq, DecidableEq for Good\n"
        )
        fs = scan_lean_text(src, "D.lean")
        self.assertEqual(
            [(f.line, f.rule, f.subrule, f.symbol) for f in fs],
            [(7, "redundant_beq_decidable_eq", "", "BadMulti"),
             (10, "redundant_beq_decidable_eq", "", "BadInline"),
             (12, "redundant_beq_decidable_eq", "", "Good")],
        )

    def test_blocking_duplicate_private_lemma_respects_namespaces(self) -> None:
        src = (
            "namespace A\n"
            "private theorem helper : True := trivial\n"
            "section S\n"
            "private lemma helper : True := trivial\n"
            "end S\n"
            "end A\n"
            "namespace B\n"
            "private theorem helper : True := trivial\n"
            "end B\n"
            "private theorem top_dup : True := trivial\n"
            "@[simp] private theorem top_dup : True := trivial\n"
            "private theorem «weird name» : True := trivial\n"
            "private lemma «weird name» : True := trivial\n"
        )
        fs = scan_lean_text(src, "Dup.lean")
        self.assertEqual(
            [(f.line, f.rule, f.subrule, f.symbol) for f in fs],
            [(4, "duplicate_private_lemma", "", "A.helper"),
             (11, "duplicate_private_lemma", "", "top_dup"),
             (13, "duplicate_private_lemma", "", "«weird name»")],
        )

    def test_comments_and_strings_are_ignored(self) -> None:
        src = (
            "-- dsimp [wpMirExecSym, Captured.body_0]\n"
            "/- nested /- unfold bitwiseNatRec\n"
            "   set_option trace.profiler.threshold 1\n"
            "   deriving BEq, DecidableEq\n"
            "   set_option maxRecDepth 4096\n"
            "   try rw [h] -/ -/\n"
            'def doc := "dsimp [foo.eq_def] apply execOutcomeStateV2_step"\n'
            'def raw := r#"unfold bitwiseAndBits\nprivate theorem x := by trivial"#\n'
            "private theorem x : True := trivial\n"
        )
        self.assertEqual(scan_lean_text(src, "C.lean", include_advisories=True), [])

    def test_advisory_rules_gated_by_flag(self) -> None:
        src = (
            "set_option maxRecDepth 4096\n"
            "theorem t : True := by\n"
            "  simp [st.frames.head.locals]\n"
            "  try rw [h1]\n"
            "  repeat rw [h2]\n"
            "  apply execOutcomeStateV2_step (by\n"
            "    dsimp only [evalStepV2]\n"
            "    rfl)\n"
            "  apply execOutcomeStateV2_step (by rfl)\n"
            "  apply execOutcomeStateV2_step (by rfl)\n"
            "  apply execOutcomeStateV2_step (by rfl)\n"
            "  trivial\n"
        )
        self.assertEqual(scan_lean_text(src, "A.lean", include_advisories=False), [])
        fs = scan_lean_text(src, "A.lean", include_advisories=True)
        got = [(f.line, f.severity, f.rule, f.subrule, f.symbol) for f in fs]
        self.assertEqual(
            got,
            [
                (1, "advisory", "max_rec_depth_bump", "", "maxRecDepth"),
                (
                    3, "advisory", "simp_deep_projection_chain",
                    "projection_chain", "st.frames.head.locals",
                ),
                (4, "advisory", "try_rw_hyp_before_target", "try_rw", "try rw"),
                (5, "advisory", "try_rw_hyp_before_target", "repeat_rw", "repeat rw"),
                (6, "advisory", "raw_eval_step_v2_chain", "", "execOutcomeStateV2_step"),
                (7, "advisory", "dsimp_in_v2_step", "", "dsimp only"),
            ],
        )

    def test_deterministic_sorting_and_schema_fields(self) -> None:
        src = "theorem t : True := by dsimp [wpMirExecSym, z.eq_def, a.eq_def]\n"
        with tempfile.TemporaryDirectory() as tmp:
            fp = Path(tmp) / "Sort.lean"
            fp.write_text(src, encoding="utf-8")
            rep = scan_path(fp, include_advisories=True, strict=True)
        self.assertEqual(rep["schema"], SCHEMA)
        self.assertEqual(rep["files_scanned"], 1)
        self.assertFalse(rep["ok"])
        self.assertEqual(rep["error_count"], 3)
        self.assertEqual(rep["advisory_count"], 0)
        keys = [(f["line"], f["rule"], f["subrule"], f["symbol"]) for f in rep["findings"]]
        self.assertEqual(keys, sorted(keys))
        required = {"file", "line", "severity", "rule", "subrule", "symbol", "message", "hint"}
        for item in rep["findings"]:
            self.assertEqual(set(item.keys()), required)
            self.assertIsInstance(item["subrule"], str)
        self.assertIn("ProofHealth (anneal-proof-health/v1)", format_health_report(rep))


class ProofHealthCliTests(unittest.TestCase):
    def test_cli_strict_advisories_and_common_flags_no_daemon(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            clean_f = root / "Clean.lean"
            clean_f.write_text("set_option maxRecDepth 1024\ndef x := 1\n", encoding="utf-8")
            bad_f = root / "Bad.lean"
            bad_f.write_text(
                "set_option trace.profiler.threshold 10\ndef y := 2\n",
                encoding="utf-8",
            )
            # Ensure health never launches WorkspacePool or Unix daemon.
            with mock.patch("anneal_lsp.cli.WorkspacePool") as wp_mock, \
                 mock.patch("anneal_lsp.cli._ensure_daemon") as d_mock:
                buf = io.StringIO()
                with mock.patch("sys.stdout", new=buf):
                    rc = cli_main([
                        "--direct", "--no-sandbox", "health", str(clean_f),
                        "--advisories", "--strict", "--json",
                    ])
                self.assertEqual(rc, 0)
                data = json.loads(buf.getvalue())
                self.assertEqual(data["schema"], SCHEMA)
                self.assertEqual(data["error_count"], 0)
                self.assertEqual(data["advisory_count"], 1)
                self.assertTrue(data["ok"])

                buf_bad = io.StringIO()
                with mock.patch("sys.stdout", new=buf_bad):
                    rc_non_strict = cli_main(["health", str(bad_f), "--json"])
                self.assertEqual(rc_non_strict, 0)

                buf_strict = io.StringIO()
                with mock.patch("sys.stdout", new=buf_strict):
                    rc_strict = cli_main(["health", str(bad_f), "--strict", "--json"])
                self.assertEqual(rc_strict, 1)
                bad_data = json.loads(buf_strict.getvalue())
                self.assertEqual(bad_data["error_count"], 1)
                self.assertFalse(bad_data["ok"])

                buf_dir = io.StringIO()
                with mock.patch("sys.stdout", new=buf_dir):
                    rc_dir = cli_main(["health", str(root), "--advisories", "--json"])
                self.assertEqual(rc_dir, 0)
                dir_data = json.loads(buf_dir.getvalue())
                self.assertEqual(dir_data["files_scanned"], 2)
                self.assertEqual(dir_data["error_count"], 1)
                self.assertEqual(dir_data["advisory_count"], 1)

                wp_mock.assert_not_called()
                d_mock.assert_not_called()

    def test_cli_rejects_symlink_and_non_lean_file(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            real = root / "Real.lean"
            real.write_text("def x := 1\n", encoding="utf-8")
            link = root / "Link.lean"
            link.symlink_to(real)
            txt = root / "notes.txt"
            txt.write_text("hello\n", encoding="utf-8")
            with mock.patch("sys.stderr", new=io.StringIO()):
                self.assertEqual(cli_main(["health", str(link)]), 1)
                self.assertEqual(cli_main(["health", str(txt)]), 1)

    def test_entrypoint_shim_runs_without_lean_installed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            f = root / "Demo.lean"
            f.write_text("theorem demo : 1 = 1 := rfl\n", encoding="utf-8")
            proc = subprocess.run(
                [
                    sys.executable, "-I", "-B", str(_CI_DIR / "anneal-lsp"),
                    "--direct", "--no-sandbox", "health", str(f),
                    "--strict", "--json",
                ],
                cwd=str(root),
                env={"PATH": "/usr/bin:/bin", "HOME": str(root / "nohome")},
                text=True,
                capture_output=True,
                timeout=15,
            )
            self.assertEqual(proc.returncode, 0, proc.stderr)
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["schema"], SCHEMA)
            self.assertTrue(payload["ok"])


class ProofHealthEdgeCaseTests(unittest.TestCase):
    """Evasion and false-positive cases found during adversarial review."""

    def _keys(self, src: str, **kw: bool) -> list[tuple[int, str, str, str]]:
        return [(f.line, f.rule, f.subrule, f.symbol) for f in scan_lean_text(src, "E.lean", **kw)]

    def test_simp_family_variants_and_qualified_names_are_caught(self) -> None:
        src = (
            "theorem t : True := by\n"
            "  simpa only [wpMirExecSym] using h\n"
            "  simp? [foo.eq_def]\n"
            "  simp (config := { decide := true }) only [Sequence.length]\n"
            "  simp +decide [Anneal.MirWp.wpMirExecSym]\n"
            "  dsimp! [Anneal.Captured.body_3]\n"
            "  simp_all [x.eq_def]\n"
        )
        self.assertEqual(
            self._keys(src),
            [
                (2, "dsimp_forbidden_sym", "wpMirExecSym", "wpMirExecSym"),
                (3, "dsimp_forbidden_sym", "eq_def", "foo.eq_def"),
                (4, "dsimp_forbidden_sym", "Sequence.length", "Sequence.length"),
                (5, "dsimp_forbidden_sym", "wpMirExecSym", "Anneal.MirWp.wpMirExecSym"),
                (6, "dsimp_mir_body_unfold", "captured_body", "Anneal.Captured.body_3"),
                (7, "dsimp_forbidden_sym", "eq_def", "x.eq_def"),
            ],
        )

    def test_lemmas_sharing_a_forbidden_prefix_are_not_flagged(self) -> None:
        src = (
            "theorem t : True := by\n"
            "  simp only [wpMirExecSym_step, wpMirExecSym.step_lemma, wpMirExecSym',\n"
            "    MySequence.length, Sequence.length_append, foo.eq_def_aux]\n"
            "  dsimp only [Captured.body_3_spec, Mir.foo.body_len]\n"
            "  simp at h\n"
        )
        self.assertEqual(self._keys(src, include_advisories=True), [])

    def test_adjacent_deriving_commands_do_not_merge(self) -> None:
        src = (
            "structure A where\n  x : Nat\n  deriving BEq\n"
            "instance : DecidableEq Nat := inferInstance\n"
            "deriving instance BEq for B\n"
            "deriving instance DecidableEq for C\n"
            "attribute [instance] someDecidableEq\n"
        )
        self.assertEqual(self._keys(src), [])

    def test_split_deriving_commands_for_one_type_are_flagged_once(self) -> None:
        src = (
            "structure S where\n  x : Nat\n  deriving Repr, BEq\n\n"
            "deriving instance DecidableEq for T, S\n"
            "deriving instance Hashable,\n  BEq\n  for T\n"
            "deriving instance BEq for S\n"
        )
        self.assertEqual(
            self._keys(src),
            [
                (5, "redundant_beq_decidable_eq", "", "S"),
                (6, "redundant_beq_decidable_eq", "", "T"),
            ],
        )

    def test_duplicate_private_lemma_uses_fully_qualified_name(self) -> None:
        src = (
            "private theorem Foo.bar : True := trivial\n"
            "namespace Foo\n"
            "private theorem bar : True := trivial\n"
            "private theorem baz : True := trivial\n"
            "end Foo\n"
            "private theorem baz : True := trivial\n"
        )
        self.assertEqual(self._keys(src), [(3, "duplicate_private_lemma", "", "Foo.bar")])

    def test_identical_findings_collapse_and_reports_are_reproducible(self) -> None:
        src = "theorem t : True := by dsimp [wpMirExecSym, wpMirExecSym]\n"
        self.assertEqual(len(scan_lean_text(src, "E.lean")), 1)
        with tempfile.TemporaryDirectory() as tmp:
            sub = Path(tmp) / "b" / "Nested"
            sub.mkdir(parents=True)
            (sub / "Two.lean").write_text(src, encoding="utf-8")
            (Path(tmp) / "a.lean").write_text(src, encoding="utf-8")
            first = scan_path(tmp, include_advisories=True)
            second = scan_path(tmp, include_advisories=True)
            single = scan_path(sub / "Two.lean")
        self.assertEqual(set(first["timing"]), {"elapsed_ms", "mean_ms_per_file", "max_ms"})
        first.pop("timing"); second.pop("timing")
        self.assertEqual(json.dumps(first, sort_keys=True), json.dumps(second, sort_keys=True))
        self.assertEqual([f["file"] for f in first["findings"]], ["a.lean", "b/Nested/Two.lean"])
        self.assertEqual([f["file"] for f in single["findings"]], ["Two.lean"])

    def test_comment_masking_preserves_length_at_end_of_file(self) -> None:
        # Line and column lookups index the masked text, so masking must never
        # change its length, including inside a comment left open at the end.
        for src in ("/- a -", "/-/", "x /--", "/-! doc\n-", 'a "s\\', "r#\"raw", "s!\"{x"):
            masked = mask_lean_comments(src)
            self.assertEqual(len(masked), len(src), src)
            self.assertEqual(masked.count("\n"), src.count("\n"), src)

    def test_sections_share_namespace_and_instances_resolve_qualified(self) -> None:
        # Sections do not open a namespace, so a private name repeated across
        # a section boundary is a real redeclaration; a `deriving instance`
        # inside `namespace A` (or naming `A.S`) targets the same type `A.S`.
        src = (
            "namespace A\nsection Foo\nprivate theorem x : True := trivial\nend Foo\n"
            "private theorem x : True := trivial\n"
            "structure S where\n  x : Nat\n  deriving BEq\n"
            "deriving instance DecidableEq for S\nend A\n"
            "deriving instance DecidableEq for A.S\n"
        )
        self.assertEqual(
            self._keys(src),
            [
                (5, "duplicate_private_lemma", "", "A.x"),
                (9, "redundant_beq_decidable_eq", "", "A.S"),
            ],
        )

    def test_cli_strict_fails_closed_on_empty_scan(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "notes.txt").write_text("dsimp [wpMirExecSym]\n", encoding="utf-8")
            for flags, want, want_ok in ((["--strict"], 1, False), ([], 0, True)):
                buf = io.StringIO()
                with mock.patch("sys.stdout", new=buf):
                    self.assertEqual(cli_main(["health", tmp, "--json", *flags]), want)
                self.assertEqual(json.loads(buf.getvalue())["ok"], want_ok)

    def test_deriving_respects_namespaces_and_multiline_clauses(self) -> None:
        clean_src = (
            "namespace A\nstructure S where\n  x : Nat\n  deriving BEq\nend A\n"
            "namespace B\nstructure S where\n  x : Nat\n  deriving DecidableEq\nend B\n"
        )
        self.assertEqual(self._keys(clean_src), [])
        bad_src = (
            "namespace A\nstructure S where\n  x : Nat\n  deriving\n    BEq,\n    Repr\nend A\n"
            "deriving instance\n  DecidableEq for\n  A.S\n"
            "structure M where\n  x : Nat\n  deriving\n    BEq,\n    DecidableEq\n"
        )
        self.assertEqual(
            self._keys(bad_src),
            [
                (8, "redundant_beq_decidable_eq", "", "A.S"),
                (13, "redundant_beq_decidable_eq", "", "M"),
            ],
        )

    def test_bitwise_and_body_projections_or_dotted_tactics_do_not_false_positive(self) -> None:
        src = (
            "theorem t : True := by\n"
            "  dsimp [Captured.body_3.locals, Mir.foo.body.basicBlocks]\n"
            "  dsimp [bitwiseNatRec', bitwiseAndBits.step_eq, bitwiseOrBits.spec]\n"
            "  unfold bitwiseNatRec' bitwiseAndBits.step_eq\n"
            "  exact foo.unfold bitwiseNatRec\n"
            "  exact h.dsimp [wpMirExecSym]\n"
        )
        self.assertEqual(self._keys(src, include_advisories=True), [])

    def test_fifo_and_bounded_read_fail_closed_without_blocking(self) -> None:
        import os

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            if hasattr(os, "mkfifo"):
                fifo = root / "Hang.lean"
                os.mkfifo(fifo)
                with self.assertRaisesRegex(ValueError, "Expected a regular Lean file"):
                    scan_path(root)
                with mock.patch("sys.stderr", new=io.StringIO()):
                    self.assertEqual(cli_main(["health", str(root)]), 1)
                fifo.unlink()

            big = root / "Big.lean"
            big.write_text("def x := " + "1" * 40 + "\n", encoding="utf-8")
            # Even if st_size appears small, bounded read must stop at cap + 1.
            real_fstat = os.fstat

            def small_fstat(fd: int):
                st = real_fstat(fd)
                return os.stat_result((st.st_mode, *st[1:6], 8, *st[7:]))

            with mock.patch("anneal_lsp.proof_health._MAX_FILE_BYTES", 16), \
                 mock.patch("anneal_lsp.proof_health.os.fstat", side_effect=small_fstat):
                with self.assertRaisesRegex(ValueError, "exceeds 16 B"):
                    scan_path(big)

    def test_comment_masking_eof_fix_vs_baseline_invariants(self) -> None:
        # Unclosed block comments ending with `-` or `/` emit 1 space/char.
        self.assertEqual(mask_lean_comments("/- a -"), "      ")
        self.assertEqual(mask_lean_comments("/-/"), "   ")
        self.assertEqual(mask_lean_comments("x /--"), "x    ")
        self.assertEqual(mask_lean_comments("/-! doc\n-"), "       \n ")

    def test_reverse_rewrite_caught_while_spaced_erasure_and_dotted_eq_def_skipped(self) -> None:
        src = (
            "theorem t : True := by\n"
            "  simp [<-foo.eq_def, <- wpMirExecSym]\n"
            "  simp only [<-Sequence.length]\n"
            "  dsimp [<-Mir.foo.body, ←Mir.a.body, <-bitwiseAndBits]\n"
            "  simp [- wpMirExecSym, - foo.eq_def, -foo.eq_def]\n"
            "  dsimp [- Mir.foo.body, - bitwiseAndBits, foo.eq_def.aux]\n"
        )
        self.assertEqual(
            self._keys(src),
            [
                (2, "dsimp_forbidden_sym", "eq_def", "foo.eq_def"),
                (2, "dsimp_forbidden_sym", "wpMirExecSym", "wpMirExecSym"),
                (3, "dsimp_forbidden_sym", "Sequence.length", "Sequence.length"),
                (4, "dsimp_mir_body_unfold", "mir_body", "Mir.a.body"),
                (4, "dsimp_mir_body_unfold", "mir_body", "Mir.foo.body"),
                (4, "raw_bitwise_unfold", "bitwiseAndBits", "bitwiseAndBits"),
            ],
        )

    def test_modified_section_openers_preserve_enclosing_namespace(self) -> None:
        src = (
            "private theorem x : True := trivial\n"
            "namespace A\n"
            "noncomputable section\n"
            "end\n"
            "@[expose] public section\n"
            "end\n"
            "private theorem x : True := trivial\n"
            "private theorem x : True := trivial\n"
            "private theorem getElem?_a : True := trivial\n"
            "private theorem getElem?_b : True := trivial\n"
            "end A\n"
            "namespace «B»\n"
            "private theorem x : True := trivial\n"
            "end «B»\n"
            "namespace «C.D»\n"
            "private theorem x : True := trivial\n"
            "private theorem x : True := trivial\n"
            "end «C.D»\n"
        )
        self.assertEqual(self._keys(src), [
            (8, "duplicate_private_lemma", "", "A.x"),
            (17, "duplicate_private_lemma", "", "«C.D».x"),
        ])

    def test_deriving_standalone_for_comments_and_def_abbrev_reset(self) -> None:
        clean = (
            "structure A where\n  x : Nat\n  deriving BEq\n"
            "deriving instance DecidableEq\n  -- comment line\n  for\n    B\n"
            "abbrev C := Nat\n  deriving DecidableEq\ndef D := Nat\n  deriving DecidableEq\n"
            "deriving instance\n  DecidableEq\n  for\tE\n"
        )
        self.assertEqual(self._keys(clean), [])
        both = (
            "abbrev C := Nat\n  deriving BEq, DecidableEq\n"
            "structure A where\n  x : Nat\n  deriving BEq\n"
            "deriving instance\n  -- note\n  DecidableEq\n  for\n    A\n"
        )
        self.assertEqual(self._keys(both), [
            (2, "redundant_beq_decidable_eq", "", "C"),
            (6, "redundant_beq_decidable_eq", "", "A"),
        ])

    def test_adversarial_redos_and_quadratic_inputs_run_in_bounded_time(self) -> None:
        import time

        prefix_bomb = ("open a in " * 200) + "private def x := 1\n"
        prefix_hit = ("open a in " * 200) + "private theorem y : True := trivial\n" * 2
        simp_bomb = ("simp [" * 20000) + " wpMirExecSym"
        simp_paren_bomb = "simp (" * 40000
        simp_opt_bomb = "simp " + ("-dsimp " * 4000) + "[wpMirExecSym]"
        simp_nested_paren_bomb = ("simp (" * 10000) + (")" * 10000) + " [wpMirExecSym]"
        mir_bomb = "dsimp [" + ("Mir." * 20000) + "x]"
        raw_str_bomb = "r" + ("#" * 40000) + '"' + ('"' * 40000) + "\ndef a := 1\n"
        nested_simp = ("simp [" * 2000) + " foo.eq_def" + ("]" * 2000)
        v2_bomb = ("apply execOutcomeStateV2_step (" * 20000) + "\n  dsimp only\n"
        deriv_bomb = "deriving instance Repr,\n" + ("  Hashable,\n" * 4000) + "  BEq for BigT\n"
        ns_bomb = ("namespace N\n" * 20000) + ("private def f := 1\n" * 100) + ("end N\n" * 20000)
        priv_ns_bomb = ("namespace N\n" * 8000) + "".join(
            f"private theorem t_{k} : True := trivial\n" for k in range(8000)
        )
        deriv_ns_bomb = ("namespace N\n" * 8000) + "".join(
            f"structure S{k} where\n  x : Nat\n  deriving BEq\n" for k in range(4000)
        )
        dup_priv_bomb = ("namespace N\n" * 4000) + ("private theorem t : True := trivial\n" * 4000)
        dup_deriv_bomb = ("namespace N\n" * 4000) + "".join(
            f"structure D{k} where\n  x : Nat\n  deriving BEq, DecidableEq\n" for k in range(2000)
        )

        t0 = time.perf_counter()
        self.assertEqual(len(mask_lean_comments(raw_str_bomb)), len(raw_str_bomb))
        self.assertEqual(self._keys(prefix_hit), [(2, "duplicate_private_lemma", "", "y")])
        for hit_src in (simp_bomb, simp_opt_bomb, simp_nested_paren_bomb):
            self.assertEqual(
                self._keys(hit_src), [(1, "dsimp_forbidden_sym", "wpMirExecSym", "wpMirExecSym")]
            )
        self.assertEqual(
            self._keys(nested_simp), [(1, "dsimp_forbidden_sym", "eq_def", "foo.eq_def")]
        )
        self.assertEqual(
            self._keys(v2_bomb, include_advisories=True),
            [(1, "raw_eval_step_v2_chain", "", "execOutcomeStateV2_step"),
             (2, "dsimp_in_v2_step", "", "dsimp only")],
        )
        for clean in (
            prefix_bomb, simp_paren_bomb, mir_bomb, deriv_bomb,
            ns_bomb, priv_ns_bomb, deriv_ns_bomb,
        ):
            self.assertEqual(self._keys(clean), [])
        self.assertEqual(len(scan_lean_text(dup_priv_bomb, "P.lean")), 3999)
        self.assertEqual(len(scan_lean_text(dup_deriv_bomb, "D.lean")), 2000)
        self.assertLess(time.perf_counter() - t0, 5.0)

    def test_extra_modifiers_stacked_end_and_projection_boundary(self) -> None:
        src = (
            "private theorem foo : True := trivial\nnonrec private theorem foo : True := trivial\n"
            "structure A where\n  x : Nat\n  deriving BEq\n"
            "deriving instance DecidableEq for Ψ\nderiving instance DecidableEq for «B»\n"
            "deriving instance BEq for Ψ\nunsafe inductive B\n  | a\nderiving DecidableEq\n"
            "partial def fn := 1\nderiving DecidableEq\n"
            "namespace X\nmeta section\nprivate theorem p : True := trivial\nend\n"
            "private theorem p : True := trivial\nend X\n"
            "namespace P\nnamespace Q\nprivate theorem q : True := trivial\nend P.Q\n"
            "private theorem q : True := trivial\nnamespace ℝ\n"
            "private theorem r : True := trivial\nprivate theorem r : True := trivial\nend ℝ\n"
            "set_option trace.profiler.threshold " + ("9" * 5000) + "\n"
            "theorem t : True := by\n  simp (config := by simp [wpMirExecSym]) [foo.eq_def]\n"
            "  simp -dsimp [Mir.A.body]\n  simp [α.eq_def]\n"
            "  simp [Mod.state.frames.head.locals, state.frames.head.locals]\n"
        )
        self.assertEqual(
            self._keys(src, include_advisories=True),
            [(2, "duplicate_private_lemma", "", "foo"),
             (8, "redundant_beq_decidable_eq", "", "Ψ"),
             (18, "duplicate_private_lemma", "", "X.p"),
             (27, "duplicate_private_lemma", "", "ℝ.r"),
             (31, "dsimp_forbidden_sym", "eq_def", "foo.eq_def"),
             (31, "dsimp_forbidden_sym", "wpMirExecSym", "wpMirExecSym"),
             (33, "dsimp_forbidden_sym", "eq_def", "α.eq_def"),
             (34, "simp_deep_projection_chain", "projection_chain", "state.frames.head.locals")],
        )


if __name__ == "__main__":
    unittest.main()
