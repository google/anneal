# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Tests for `bench-coverage` advisory rules and `Bench-Exempt:` trailers."""

from __future__ import annotations

import shutil
from pathlib import Path

from .support import (
    HEADER_LEAN,
    HEADER_PY,
    HEADER_RS,
    TRAILER,
    git,
)

_REPO_ROOT = Path(__file__).resolve().parents[2]
_EXP = "exper" + "imental"
_HDR_TOML = (
    "# Copyright 2026 The Fuchsia Authors\n"
    "#\n"
    "# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0\n"
    "# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT\n"
    "# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.\n"
    "# This file may not be copied, modified, or distributed except according to\n"
    "# those terms.\n"
)


class BenchCoverageCases:
    """Rules A/B/C, exemptions, and `Bench-Exempt:` trailer enforcement."""

    def _seed_coverage_base(self) -> None:
        cov = (_REPO_ROOT / "ci" / "bench" / "coverage_map.toml").read_text(
            encoding="utf-8"
        )
        self.write("ci/bench/coverage_map.toml", cov)
        self.write(
            "ci/bench/suites.toml",
            (_REPO_ROOT / "ci" / "bench" / "suites.toml").read_text(
                encoding="utf-8"
            ),
        )
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + "\n#[derive(Subcommand)]\nenum Command {\n    Verify(Args),\n}\n\n"
            + "enum Action {\n    Stop,\n}\n",
        )
        self.write(
            "tools/anneal-cpp/lower-cpp/src/main.rs",
            HEADER_RS
            + "\nfn parse(s: &str) -> Mode {\n    match s {\n"
            + '        "lower" => Mode::Lower,\n    }\n}\n',
        )
        self.write(
            "theory/Anneal/Existing/Helper.lean",
            HEADER_LEAN + "\ndef baseHelper : Nat := 1\n",
        )
        self.write(
            "ci/anneal_lsp/cli.py",
            HEADER_PY + "\ndef handle_init() -> None:\n    pass\n",
        )
        self.commit("Seed benchmark coverage map and baseline files")
        git(self.repo, "branch", "-f", "base")

    def _report(self) -> dict:
        return self.run_check()[1]

    def _warn_checks(self) -> list[dict]:
        return self._report().get("warnings", [])

    def test_routine_edits_and_exempt_paths_emit_zero_warnings(self) -> None:
        self._seed_coverage_base()
        self.write(
            "theory/Anneal/Existing/Helper.lean",
            HEADER_LEAN + "\ndef baseHelper : Nat := 2\n",
        )
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + "\n#[derive(Subcommand)]\nenum Command {\n    Verify(Args),\n}\n\n"
            + "enum Action {\n    Stop,\n    Restart,\n}\n",
        )
        self.write(
            "trusted/cargo-anneal/assets/demo/src/lib.rs",
            HEADER_RS + "\npub fn f() {}\n",
        )
        self.write(
            "tools/anneal-mir-eval/tests/extra_test.rs",
            HEADER_RS + "\nfn t() {}\n",
        )
        self.commit()
        rep = self._report()
        self.assertEqual(rep["findings"], [])
        self.assertFalse(
            any(w["check"] == "bench-coverage" for w in rep["warnings"]),
            rep["warnings"],
        )

    def test_rule_a_nested_crate_theory_cli_lsp_and_graduation(self) -> None:
        self._seed_coverage_base()

        # 1. Nested 4-deep crate triggers Rule A (advisory during 3-day window).
        self.write(
            "tools/anneal-cpp/deep/sub/Cargo.toml",
            _HDR_TOML + '\n[package]\nname = "sub"\nversion = "0.1.0"\n',
        )
        self.commit()
        rep = self._report()
        self.assertEqual(rep["findings"], [])
        self.assertTrue(
            any(
                w["check"] == "bench-coverage" and "new_tool_or_crate" not in w["message"]
                and "tools/anneal-cpp/deep/sub/Cargo.toml" in w["message"]
                for w in rep["warnings"]
            ),
            rep["warnings"],
        )

        # Reset branch and verify Clap tuple Subcommand after char literal & \n.
        git(self.repo, "reset", "--hard", "base")
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + '\nconst QUOTE: char = \'"\';\n'
            + 'const MULTI: &str = "line1 \\\nline2";\n'
            + "\n#[derive(Subcommand)]\nenum Command {\n"
            + "    Verify(Args),\n    Profile(ProfileArgs),\n}\n",
        )
        self.commit()
        self.assertTrue(
            any(
                w["check"] == "bench-coverage" and "subcommand" in w["message"]
                for w in self._warn_checks()
            )
        )

        # Inline attribute on variant triggers subcommand coverage.
        git(self.repo, "reset", "--hard", "base")
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + "\n#[derive(Subcommand)]\nenum Command {\n"
            + "    Verify(Args),\n"
            + "    #[arg(hide = true)] HiddenCmd(Args),\n}\n",
        )
        self.commit()
        self.assertTrue(
            any(
                w["check"] == "bench-coverage" and "subcommand" in w["message"]
                for w in self._warn_checks()
            )
        )

        # Single-line Subcommand enum body triggers; non-Subcommand does not.
        git(self.repo, "reset", "--hard", "base")
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS + "\nenum Command { Old, New }\n",
        )
        self.commit()
        self.assertTrue(
            any(
                w["check"] == "bench-coverage" and "subcommand" in w["message"]
                for w in self._warn_checks()
            )
        )
        # Unit variant without trailing comma triggers subcommand coverage.
        git(self.repo, "reset", "--hard", "base")
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + "\n#[derive(Subcommand)]\nenum Command {\n"
            + "    Verify(Args),\n    Status\n}\n",
        )
        self.commit()
        self.assertTrue(
            any(
                w["check"] == "bench-coverage" and "subcommand" in w["message"]
                for w in self._warn_checks()
            )
        )
        # Multi-line tuple variant inner type lines do NOT false-positive.
        git(self.repo, "reset", "--hard", "base")
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + "\n#[derive(Subcommand)]\nenum Command {\n"
            + "    Verify(\n        VerifyArgs,\n    ),\n}\n",
        )
        self.commit("Seed multi-line tuple variant")
        git(self.repo, "branch", "-f", "tuple_base")
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + "\n#[derive(Subcommand)]\nenum Command {\n"
            + "    Verify(\n        VerifyArgs,\n        ExtraTupleArg,\n    ),\n}\n",
        )
        self.commit()
        rep_tup = self.run_check(base="tuple_base")[1]
        self.assertFalse(
            any(w["check"] == "bench-coverage" for w in rep_tup["warnings"]),
            rep_tup["warnings"],
        )
        git(self.repo, "reset", "--hard", "base")
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS + "\nenum Action { Stop, Restart }\n",
        )
        self.commit()
        self.assertFalse(
            any(w["check"] == "bench-coverage" for w in self._warn_checks())
        )

        git(self.repo, "reset", "--hard", "base")
        self.write(
            "ci/anneal_lsp/cli.py",
            HEADER_PY
            + "\ndef handle_init() -> None:\n    pass\n\n"
            + "async def handle_proof_health() -> None:\n    pass\n",
        )
        self.commit()
        self.assertTrue(
            any(
                w["check"] == "bench-coverage" and "LSP handler" in w["message"]
                for w in self._warn_checks()
            )
        )

        # Experimental files do NOT trigger; deleting EXPERIMENT.toml + adding
        # non-experimental source DOES trigger.
        git(self.repo, "reset", "--hard", "base")
        self.write(
            f"{_EXP}/proto/EXPERIMENT.toml",
            _HDR_TOML + '\nowner = "joshlf"\nexpires_on = "2099-01-01"\n',
        )
        self.write(
            f"{_EXP}/proto/src/lib.rs",
            HEADER_RS + "\n" + "\n".join(f"pub fn f{i}() {{}}" for i in range(500)) + "\n",
        )
        self.commit()
        git(self.repo, "branch", "-f", "with_exp")
        self.assertFalse(
            any(w["check"] == "bench-coverage" for w in self._warn_checks())
        )

        git(self.repo, "rm", f"{_EXP}/proto/EXPERIMENT.toml")
        self.write(
            "tools/anneal-cpp/lower-cpp/src/grad.rs",
            HEADER_RS + "\npub fn grad() {}\n",
        )
        self.commit()
        rep_grad = self.run_check(base="with_exp")[1]
        self.assertTrue(
            any(w["check"] == "bench-coverage" for w in rep_grad["warnings"]),
            rep_grad,
        )

    def test_rule_b_and_rule_c_and_bench_touch_satisfaction(self) -> None:
        self._seed_coverage_base()

        # Rule B: >= 450 LOC new .rs module inside mapped subsystem triggers.
        big_rs = HEADER_RS + "\n" + "\n".join(f"pub fn fn_{i}() {{}}" for i in range(460)) + "\n"
        self.write("trusted/audit/src/huge_mod.rs", big_rs)
        self.commit()
        self.assertTrue(
            any(
                w["check"] == "bench-coverage" and "trusted/audit/src/huge_mod.rs" in w["message"]
                for w in self._warn_checks()
            )
        )

        # Updating ci/bench/adapters/ suppresses the warning cleanly.
        self.write("ci/bench/adapters/audit_smoke.py", HEADER_PY + "\nprint('{}')\n")
        self.commit()
        self.assertFalse(
            any(w["check"] == "bench-coverage" for w in self._warn_checks())
        )

        # Rule C: unmapped .rs file outside all subsystem_rules triggers.
        git(self.repo, "reset", "--hard", "base")
        self.write("tools/newthing/src/lib.rs", HEADER_RS + "\npub fn x() {}\n")
        self.commit()
        self.assertTrue(
            any(
                w["check"] == "bench-coverage" and "outside all mapped" in w["message"]
                for w in self._warn_checks()
            )
        )

    def test_malformed_coverage_map_regex_reports_structured_finding(self) -> None:
        self._seed_coverage_base()
        cov = (_REPO_ROOT / "ci" / "bench" / "coverage_map.toml").read_text(
            encoding="utf-8"
        )
        # 1. Candidate PR editing coverage_map.toml validates TOML syntax and
        # returns early on bench_touched without compiling candidate regexes.
        self.write(
            "ci/bench/coverage_map.toml",
            cov
            + "\n[[new_surface_rules]]\n"
            + 'id = "candidate_uncompiled"\n'
            + 'clap_subcommand_globs = ["trusted/cargo-anneal/src/cli.rs"]\n'
            + "clap_variant_regex = '(unclosed'\n",
        )
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + "\n#[derive(Subcommand)]\nenum Command {\n    Verify(Args),\n"
            + "    Extra(Args),\n}\n",
        )
        self.commit()
        rep_head = self._report()
        self.assertEqual(rep_head["findings"], [])
        self.assertFalse(
            any(w["check"] == "bench-coverage" for w in rep_head["warnings"])
        )

        # 2. Invalid TOML in candidate coverage_map.toml fails closed.
        git(self.repo, "reset", "--hard", "base")
        self.write("ci/bench/coverage_map.toml", "not = [valid toml\n")
        self.commit()
        self.assert_finding("bench-coverage", "invalid TOML")

        # 3. Malformed regex already on merge_base becomes a structured finding.
        git(self.repo, "reset", "--hard", "base")
        self.write(
            "ci/bench/coverage_map.toml",
            cov
            + "\n[[new_surface_rules]]\n"
            + 'id = "broken_regex"\n'
            + 'clap_subcommand_globs = ["trusted/cargo-anneal/src/cli.rs"]\n'
            + "clap_variant_regex = '(unclosed'\n",
        )
        self.commit("Seed broken base regex")
        git(self.repo, "branch", "-f", "broken_base")
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + "\n#[derive(Subcommand)]\nenum Command {\n    Verify(Args),\n"
            + "    Extra(Args),\n}\n",
        )
        self.commit()
        rep = self.run_check(base="broken_base")[1]
        msgs = [
            f["message"]
            for f in rep["findings"] + rep["warnings"]
            if f["check"] == "bench-coverage"
        ]
        self.assertTrue(
            any("malformed ci/bench/coverage_map.toml" in m for m in msgs), rep
        )

    def test_bench_exempt_valid_short_non_tip_and_theory_family(self) -> None:
        self._seed_coverage_base()
        # New theory subdir triggers Rule A.
        self.write("theory/Anneal/NewFam/Core.lean", HEADER_LEAN + "\ndef x := 1\n")
        self.commit()
        self.assertTrue(
            any(w["check"] == "bench-coverage" for w in self._warn_checks())
        )

        # Non-tip Bench-Exempt fails closed!
        git(self.repo, "reset", "--hard", "base")
        self.write("theory/Anneal/NewFam/Core.lean", HEADER_LEAN + "\ndef x := 1\n")
        self.commit(
            "[theory] Add NewFam\n\nAdd core.\n\n"
            "Bench-Exempt: Covered by existing theory_elab metrics.\n"
            f"{TRAILER}\n"
        )
        rep_ok = self._report()
        self.assertEqual(rep_ok["findings"], [])
        self.assertFalse(
            any(w["check"] == "bench-coverage" for w in rep_ok["warnings"])
        )
        self.assertEqual(len(rep_ok["opt_outs"]), 1)

        # Follow-up commit leaves Bench-Exempt on non-tip commit -> fails!
        self.write("theory/Anneal/NewFam/Extra.lean", HEADER_LEAN + "\ndef y := 2\n")
        self.commit()
        self.assert_finding("bench-exempt", "tip commit")

        # Short < 12 non-ws chars Bench-Exempt fails closed!
        git(self.repo, "reset", "--hard", "base")
        self.write("tools/newthing/src/lib.rs", HEADER_RS + "\npub fn x() {}\n")
        self.commit(
            "[tools] Add newthing\n\nBody.\n\n"
            "Bench-Exempt: too short\n"
            f"{TRAILER}\n"
        )
        self.assert_finding("bench-exempt", "at least 12 non-whitespace")

    def test_existing_surface_edits_do_not_false_positive_and_grad_sample(
        self,
    ) -> None:
        self._seed_coverage_base()
        # Seed existing CLI variant, tool mode dispatch arm, LSP handler, plus
        # an Unstable/ file and an experimental/ file on merge_base.
        self.write(
            "tools/anneal-mir-eval/src/main.rs",
            HEADER_RS
            + '\nfn parse(s: &str) {\n    match s {\n'
            + '        "json" => Format::Json,\n        _ => Format::Text,\n'
            + "    }\n}\n",
        )
        self.write(
            "ci/anneal_lsp/server.py",
            HEADER_PY + "\ndef handle_init(req):\n    return req\n",
        )
        self.write(
            "theory/Anneal/Core/Sub/Base.lean",
            HEADER_LEAN + "\ndef baseVal := 0\n",
        )
        self.write(
            "theory/Anneal/Unstable/Proto.lean",
            HEADER_LEAN + "\ndef proto := 1\n",
        )
        exp_doc = f"{_EXP}/demo/doc.md"
        exp_lib = f"{_EXP}/demo/lib.rs"
        self.write(
            exp_doc,
            "<!-- Copyright 2026 The Fuchsia Authors -->\nDemo notes.\n",
        )
        self.write(
            exp_lib,
            HEADER_RS + "\npub fn demo() -> u32 { 1 }\n",
        )
        self.commit("Seed existing surfaces")
        git(self.repo, "branch", "-f", "surf_base")

        # 1. Editing existing Verify(...), "json" => ..., and handle_init(...)
        # must NOT false-positive as new surfaces.
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + "\n#[derive(Subcommand)]\nenum Command {\n"
            + "    Verify(UpdatedArgs),\n}\n",
        )
        self.write(
            "tools/anneal-mir-eval/src/main.rs",
            HEADER_RS
            + '\nfn parse(s: &str) {\n    match s {\n'
            + '        "json" => Format::JsonV2,\n        _ => Format::Text,\n'
            + "    }\n}\n",
        )
        self.write(
            "ci/anneal_lsp/server.py",
            HEADER_PY + "\ndef handle_init(req, timeout=5):\n    return req\n",
        )
        self.commit()
        rep_edit = self.run_check(base="surf_base")[1]
        self.assertEqual(rep_edit["findings"], [])
        self.assertFalse(
            any(w["check"] == "bench-coverage" for w in rep_edit["warnings"]),
            rep_edit,
        )

        # 2. Simultaneous Unstable/ + docs/ + experimental/ renames report the
        # non-exempt experimental/ graduation path, not docs/ or Unstable/.
        git(self.repo, "reset", "--hard", "surf_base")
        git(
            self.repo,
            "mv",
            "theory/Anneal/Unstable/Proto.lean",
            "theory/Anneal/Core/Sub/Proto.lean",
        )
        (self.repo / "docs" / "grad").mkdir(parents=True, exist_ok=True)
        git(self.repo, "mv", exp_doc, "docs/grad/doc.md")
        (self.repo / "tools" / "anneal-mir-eval" / "src").mkdir(
            parents=True, exist_ok=True
        )
        git(
            self.repo,
            "mv",
            exp_lib,
            "tools/anneal-mir-eval/src/demo.rs",
        )
        self.commit()
        rep_grad = self.run_check(base="surf_base")[1]
        grad_msgs = [
            w["message"]
            for w in rep_grad["warnings"]
            if w["check"] == "bench-coverage"
            and "Graduated experimental module" in w["message"]
        ]
        self.assertEqual(len(grad_msgs), 1, rep_grad)
        self.assertIn("tools/anneal-mir-eval/src/demo.rs", grad_msgs[0])

        # 3. Single-line multi-variant Subcommand enums: adding `, NewCmd`
        # triggers, while reformatting existing `{ Verify, Existing }` across
        # multiple lines does NOT false-positive.
        git(self.repo, "reset", "--hard", "surf_base")
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS + "\n#[derive(Subcommand)]\nenum Command { Verify, Existing }\n",
        )
        self.commit("Seed single-line multi-variant enum")
        git(self.repo, "branch", "-f", "single_line_base")

        # 3a. Extending single-line enum with `, NewCmd` MUST trigger.
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + "\n#[derive(Subcommand)]\nenum Command { Verify, Existing, NewCmd }\n",
        )
        self.commit()
        rep_add = self.run_check(base="single_line_base")[1]
        self.assertTrue(
            any(
                w["check"] == "bench-coverage"
                and "New CLI subcommand variant" in w["message"]
                for w in rep_add["warnings"]
            ),
            rep_add,
        )

        # 3b. Reformatting `{ Verify, Existing }` across lines MUST NOT trigger.
        git(self.repo, "reset", "--hard", "single_line_base")
        self.write(
            "trusted/cargo-anneal/src/cli.rs",
            HEADER_RS
            + "\n#[derive(Subcommand)]\nenum Command {\n    Verify,\n"
            + "    Existing,\n}\n",
        )
        self.commit()
        rep_fmt = self.run_check(base="single_line_base")[1]
        self.assertEqual(rep_fmt["findings"], [])
        self.assertFalse(
            any(w["check"] == "bench-coverage" for w in rep_fmt["warnings"]),
            rep_fmt,
        )
