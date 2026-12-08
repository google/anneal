# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `ci/check_codeowners_boundary.py`."""

from __future__ import annotations

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_codeowners_boundary as ccb

REPO_ROOT = Path(__file__).resolve().parent.parent
O = "@a @b"


def owned(codeowners: str, path: str) -> bool:
    return bool(ccb.owners_of(path, ccb.parse_codeowners(codeowners)))


class FakeRepo:
    """A temporary tree with a `CODEOWNERS` file."""

    def __init__(self, codeowners: str, files: dict[str, str]) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.codeowners = codeowners
        for rel, text in files.items():
            self.write(rel, text)

    def write(self, rel: str, text: str = "") -> None:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text, encoding="utf-8")

    def violations(self) -> list[str]:
        return ccb.violations(self.root, self.codeowners)

    def __enter__(self) -> FakeRepo:
        return self

    def __exit__(self, *exc: object) -> None:
        self._tmp.cleanup()


class MatcherTests(unittest.TestCase):
    def test_pattern_semantics(self) -> None:
        cases = [
            # (pattern, path, owned)
            ("/ci/*.py", "ci/x.py", True),
            ("/ci/*.py", "ci/sub/x.py", False),
            ("/ci/*.py", "a/ci/x.py", False),
            # A wildcard rule does not own the contents of a directory whose
            # name it matches.
            ("/ci/*.py", "ci/evil.py/payload.sh", False),
            ("/trusted/*/Cargo.toml", "trusted/x/Cargo.toml", True),
            ("/trusted/*/Cargo.toml", "trusted/x/y/Cargo.toml", False),
            ("/ci/*_tests/**", "ci/foo_tests/a/b.py", True),
            ("/ci/*_tests/**", "ci/foo_tests", False),
            ("/.github/**", ".github/workflows/x.yml", True),
            ("/tools/**/Cargo.toml", "tools/a/Cargo.toml", True),
            ("/tools/**/Cargo.toml", "tools/a/b/c/Cargo.toml", True),
            ("/tools/**/Cargo.toml", "tools/a/src/main.rs", False),
            ("**/AGENTS.md", "AGENTS.md", True),
            ("**/AGENTS.md", "a/b/AGENTS.md", True),
            ("**/AGENTS.md", "a/AGENTS.md.bak", False),
            ("**/AGENTS.md", "a/AGENTS.md/x", False),
            # A leading-`/` literal also owns a directory's contents.
            ("/flake.nix", "flake.nix", True),
            ("/trusted/locks", "trusted/locks/a.json", True),
            # A basename matches at any depth, but only as a whole name.
            (".cargo", ".cargo", True),
            (".cargo", "a/.cargo", True),
            (".cargo", ".cargo/config.toml", False),
            # A trailing `/` owns everything below a directory.
            (".cargo/", ".cargo/config.toml", True),
            (".cargo/", "a/.cargo/config.toml", True),
            (".cargo/", ".cargo", False),
            ("/correspondence/Anneal/MiniRust/",
             "correspondence/Anneal/MiniRust/A.lean", True),
            ("/correspondence/Anneal/MiniRust/",
             "x/correspondence/Anneal/MiniRust/A.lean", False),
            # An inner `/` without a leading one anchors without descendants.
            ("a/b", "a/b", True),
            ("a/b", "x/a/b", False),
            ("a/b", "a/b/c", False),
            ("/a/b?.lean", "a/bc.lean", True),
            ("/a/b?.lean", "a/b/.lean", False),
            ("/a.b", "aXb", False),
            # A trailing-`/` pattern with an inner `/` must be anchored
            # explicitly, either at the root or at any depth.
            ("/a/b/", "a/b/c", True),
            ("/a/b/", "x/a/b/c", False),
            ("**/a/b/", "a/b/c", True),
            ("**/a/b/", "x/a/b/c", True),
            ("**/a/b/", "x/a/bc", False),
        ]
        for pattern, path, expected in cases:
            with self.subTest(pattern=pattern, path=path):
                self.assertEqual(owned(f"{pattern} {O}\n", path), expected)

    def test_last_match_wins(self) -> None:
        rules = ccb.parse_codeowners("/a/** @x\n/a/b.txt @y\n")
        self.assertEqual(ccb.owners_of("a/b.txt", rules), ("@y",))
        self.assertEqual(ccb.owners_of("a/c.txt", rules), ("@x",))
        self.assertEqual(ccb.owners_of("b/c.txt", rules), ())

    def test_rejects_unsupported_syntax(self) -> None:
        for line in [
            "/trusted/lean/Trusted/**",  # empty owner list
            "/a/** !@x",
            "!/a @x",
            "/a/[bc].lean @x",
            "/a/{b,c}.lean @x",
            "/a\\ b @x",
            "/a/***/b @x",
            "/a/../b @x",
            "//a @x",
            "/a// @x",
            "* @x",
            "/* @x",
            "/a @x foo@example.com",
            # GitHub anchors these at the root but `ci-core` matches them at
            # any depth, so they could hide an unowned file.
            "trusted/audit/ @x",
            "a/*/ @x",
        ]:
            with self.subTest(line=line):
                with self.assertRaises(ValueError):
                    ccb.parse_codeowners(line + "\n")


class AllowlistTests(unittest.TestCase):
    def test_candidate_surfaces_may_be_unowned(self) -> None:
        for path in [
            "trusted/lean/Trusted/MirSemantics/Ops.lean",
            "trusted/lean/Trusted/VettedLike.lean",
            "trusted/correspondence/Trusted/Correspondence.lean",
            "trusted/rustc-capture/src/extract/calls.rs",
            "trusted/mir-ir/src/lib.rs",
            "ci/fixtures/guard_mutation/x/Y.lean",
            "ci/guard_mutation/mir_ops.toml",
            "ci/guard_mutation/extract_capture.toml",
            "ci/stdlib_intrinsics.toml",
        ]:
            with self.subTest(path=path), FakeRepo("", {path: ""}) as repo:
                self.assertEqual(repo.violations(), [])

    def test_everything_else_must_be_owned(self) -> None:
        for path in [
            "trusted/lean/Trusted/Vetted/X.lean",
            "trusted/lean/Trusted/Vetted.lean",
            "trusted/lean/Trusted.lean",
            "trusted/lean/Evil.lean",
            "trusted/lean/lakefile.toml",
            "trusted/lean/candidate-bundle-manifest.json",
            "trusted/lean/Trusted/notes.md",
            "trusted/README.md",
            "trusted/new-crate/src/lib.rs",
            "trusted/core-verified/src/lib.rs",
            "trusted/rustc-capture/build.rs",
            "trusted/rustc-capture/Cargo.toml",
            "trusted/rustc-capture/Cargo.lock",
            "trusted/mir-ir/src/data.json",
            "trusted/cargo-anneal/src/verify.rs",
            "trusted/audit/TrustedBoundary.lean",
            "trusted/locks/cartridges.lock.json",
            "ci/evil_script.rb",
            "ci/new_dir/evil.py",
            "ci/guard_mutation/audit_boundary.toml",
            "ci/guard_mutation/new_kind.toml",
            "ci/guard_mutation/mir_ops.toml/x",
        ]:
            with self.subTest(path=path):
                with FakeRepo("", {path: ""}) as repo:
                    self.assertEqual(len(repo.violations()), 1)
                with FakeRepo(f"/{path} {O}\n", {path: ""}) as repo:
                    self.assertEqual(repo.violations(), [])

    def test_unowned_lean_cannot_declare_vetted(self) -> None:
        path = "trusted/lean/Trusted/MirSemantics/Ops.lean"
        for header in ("-- anneal-trust-tier: vetted\n",
                       "/- x -/\n \t-- anneal-trust-tier:  vetted \r\n"):
            with self.subTest(header=header):
                with FakeRepo("", {path: header}) as repo:
                    self.assertEqual(repo.violations(), [
                        f"`{path}` declares the vetted tier but is unowned",
                    ])
                with FakeRepo(f"/{path} {O}\n", {path: header}) as repo:
                    self.assertEqual(repo.violations(), [])
        with FakeRepo("", {
            path: "-- anneal-trust-tier: candidate:mir_semantics\n",
        }) as repo:
            self.assertEqual(repo.violations(), [])

    def test_candidate_manifest_unowned_and_rejects_owned_or_vetted_entries(self) -> None:
        manifest = "trusted/lean/candidate-manifest.json"
        mod = "trusted/lean/Trusted/MirSemantics/Ops.lean"
        valid_json = f'{{"schema_version": 1, "modules": ["{mod}"]}}\n'
        with FakeRepo("", {
            manifest: valid_json,
            mod: "-- anneal-trust-tier: candidate:mir_semantics\n",
        }) as repo:
            self.assertEqual(repo.violations(), [])
        # Owned module listed in candidate-manifest.json fails closed.
        with FakeRepo(f"/{mod} {O}\n", {
            manifest: valid_json,
            mod: "-- anneal-trust-tier: candidate:mir_semantics\n",
        }) as repo:
            self.assertTrue(any("lists owned path" in v for v in repo.violations()),
                            repo.violations())
        # Vetted namespace or invalid path in candidate-manifest.json fails
        # closed.
        for bad_path in (
            "trusted/lean/Trusted.lean",
            "trusted/lean/Trusted/Vetted/X.lean",
            "trusted/lean/Trusted/../Evil.lean",
        ):
            with FakeRepo("", {
                manifest: f'{{"schema_version": 1, "modules": ["{bad_path}"]}}\n',
            }) as repo:
                self.assertTrue(any("invalid candidate path" in v for v in repo.violations()),
                                repo.violations())


class GraduationTests(unittest.TestCase):
    """No module besides `trusted/lean/Trusted.lean` may be vetted while
    capture sources are unowned."""

    VETTED = "-- anneal-trust-tier: vetted\n"
    MODULES = ("trusted/lean/Trusted/Vetted/X.lean",
               "trusted/lean/Trusted/MirSemantics/Ops.lean",
               "trusted/correspondence/Trusted/Correspondence/Eval.lean")
    CAPTURE = ("trusted/rustc-capture/src/lib.rs", "trusted/mir-ir/src/lib.rs")

    def test_vetted_module_needs_owned_capture(self) -> None:
        for module in self.MODULES:
            for capture in self.CAPTURE:
                with self.subTest(module=module, capture=capture):
                    rules = f"/{module} {O}\n"
                    with FakeRepo(rules, {module: self.VETTED,
                                          capture: ""}) as repo:
                        self.assertEqual(repo.violations(), [
                            f"`{module}` declares the vetted tier while "
                            f"`{capture}` is unowned; capture sources must be "
                            f"owned before any module besides "
                            f"`trusted/lean/Trusted.lean` is vetted",
                        ])
                        # Owning the capture sources lifts the restriction.
                        repo.codeowners += (
                            f"/trusted/rustc-capture/ {O}\n"
                            f"/trusted/mir-ir/ {O}\n")
                        self.assertEqual(repo.violations(), [])

    def test_partly_owned_capture_still_blocks(self) -> None:
        module = self.MODULES[0]
        rules = (f"/{module} {O}\n/trusted/rustc-capture/ {O}\n"
                 f"/trusted/mir-ir/src/lib.rs {O}\n")
        with FakeRepo(rules, {module: self.VETTED,
                              **{c: "" for c in self.CAPTURE},
                              "trusted/mir-ir/src/new.rs": ""}) as repo:
            self.assertEqual(len(repo.violations()), 1)
            self.assertIn("`trusted/mir-ir/src/new.rs` is unowned",
                          repo.violations()[0])

    def test_root_module_and_candidates_are_exempt(self) -> None:
        files = {c: "" for c in self.CAPTURE}
        files["trusted/lean/Trusted.lean"] = self.VETTED
        for module in self.MODULES:
            files[module] = "-- anneal-trust-tier: candidate:mir_ast\n"
        rules = (f"/trusted/lean/Trusted.lean {O}\n"
                 f"/trusted/lean/Trusted/Vetted/** {O}\n")
        with FakeRepo(rules, files) as repo:
            self.assertEqual(repo.violations(), [])

    def test_unreadable_directives_fail_closed(self) -> None:
        # Owned modules are read too, whether or not capture is owned.
        module = self.MODULES[1]
        for header in (
            # Lean ignores these lines, so a reader could misjudge the tier.
            "--anneal-trust-tier: vetted\n",
            "/- x -/\n  --   anneal-trust-tier:vetted\n",
            "\f-- anneal-trust-tier: vetted\n",
            # Lean would reject these, but the check must not guess.
            self.VETTED * 2,
            "-- anneal-trust-tier: candidate:mir_ast\n" + self.VETTED,
            "-- anneal-trust-tier: vetted-ish\n",
            "-- anneal-trust-tier: vetted\f\n",
            "-- anneal-trust-tier: candidate:\n",
            "-- anneal-trust-tier:\n",
        ):
            for rules in ("", f"/{module} {O}\n/trusted/ {O}\n"):
                with self.subTest(header=header, rules=rules):
                    with FakeRepo(rules, {module: header}) as repo:
                        bad = repo.violations()
                        self.assertEqual(len(bad), 1, bad)
                        self.assertTrue(bad[0].startswith(f"`{module}`: "))

    def test_lone_carriage_return_does_not_split_lines(self) -> None:
        # Lean splits lines only at `\n`, so this module declares no tier.
        module = self.MODULES[1]
        with FakeRepo(f"/{module} {O}\n", {
            module: "x\r-- anneal-trust-tier: vetted\n",
            self.CAPTURE[0]: "",
        }) as repo:
            self.assertEqual(repo.violations(), [])

    def test_invalid_utf8_fails_closed(self) -> None:
        module = self.MODULES[1]
        with FakeRepo(f"/{module} {O}\n", {}) as repo:
            (repo.root / module).parent.mkdir(parents=True)
            (repo.root / module).write_bytes(b"\xff" + self.VETTED.encode())
            bad = repo.violations()
            self.assertEqual(len(bad), 1, bad)
            self.assertTrue(bad[0].startswith(f"`{module}`: "))
            repo.write(".github/CODEOWNERS", repo.codeowners)
            self.assertEqual(ccb.main(["--repo-root", str(repo.root)]), 1)

    def test_trust_tier_mirrors_lean_audit(self) -> None:
        for text, tier in [
            ("", None),
            ("-- anneal-trust-tier: vetted", "vetted"),
            ("prelude\n\t -- anneal-trust-tier:\tcandidate:mir_ast \r\n",
             "candidate:mir_ast"),
            # Mentions in prose are not directives.
            ("/-! See `-- anneal-trust-tier: vetted`. -/\n", None),
            ("-- The anneal-trust-tier directive.\n", None),
        ]:
            with self.subTest(text=text):
                self.assertEqual(ccb.trust_tier(text), tier)


class DependencyTests(unittest.TestCase):
    MANIFEST = ('[package]\nname = "a"\n[dependencies]\n'
                'b = { path = "../b" }\n')

    def test_owned_crate_dependencies_must_be_owned(self) -> None:
        files = {
            "trusted/a/Cargo.toml": self.MANIFEST,
            "trusted/a/src/lib.rs": "",
            "trusted/b/Cargo.toml": "",
            "trusted/rustc-capture/src/lib.rs": "",
        }
        manifests = f"/trusted/*/Cargo.toml {O}\n"
        with FakeRepo(manifests + f"/trusted/a/** {O}\n", files) as repo:
            # `trusted/b/Cargo.toml` is owned; move a source file into it.
            repo.write("trusted/b/src/lib.rs")
            self.assertEqual(len(repo.violations()), 2)
            repo.codeowners += f"/trusted/b/** {O}\n"
            self.assertEqual(repo.violations(), [])
        # A candidate crate may depend on anything.
        with FakeRepo(manifests, {
            "trusted/mir-ir/Cargo.toml": self.MANIFEST,
            "trusted/mir-ir/src/lib.rs": "",
            "trusted/rustc-capture/Cargo.toml": "",
            "trusted/rustc-capture/src/lib.rs": "",
        }) as repo:
            self.assertEqual(repo.violations(), [])

    def test_target_and_dev_dependencies_count(self) -> None:
        for table in ("dev-dependencies", "build-dependencies",
                      "dev_dependencies", "build_dependencies",
                      "target.'cfg(unix)'.dependencies",
                      "target.'cfg(unix)'.dev_dependencies"):
            with self.subTest(table=table):
                manifest = f'[{table}]\nb = {{ path = "../b" }}\n'
                with FakeRepo(f"/trusted/a/** {O}\n", {
                    "trusted/a/Cargo.toml": manifest,
                    "trusted/a/src/lib.rs": "",
                    "trusted/b/src/lib.rs": "",
                }) as repo:
                    self.assertTrue(
                        any("depends on" in v for v in repo.violations()))


    def test_owned_crate_without_src_is_checked(self) -> None:
        # Sources outside `src/` (a custom `[lib] path` or a build script)
        # still make a crate owned.
        for source in ("lib.rs", "build.rs"):
            with self.subTest(source=source):
                with FakeRepo(f"/trusted/a/** {O}\n", {
                    "trusted/a/Cargo.toml": self.MANIFEST,
                    f"trusted/a/{source}": "",
                    "trusted/b/src/lib.rs": "",
                }) as repo:
                    self.assertTrue(
                        any("depends on" in v for v in repo.violations()))

    def test_workspace_inherited_dependencies_count(self) -> None:
        member = ('[package]\nname = "a"\n[dependencies]\n'
                  'b = { workspace = true }\n')
        root = ('[workspace]\nmembers = ["trusted/a"]\n'
                '[workspace.dependencies]\n'
                'b = { path = "trusted/rustc-capture" }\n')
        files = {
            "Cargo.toml": root,
            "trusted/a/Cargo.toml": member,
            "trusted/a/src/lib.rs": "",
            "trusted/rustc-capture/Cargo.toml": "",
            "trusted/rustc-capture/src/lib.rs": "",
        }
        rules = f"/trusted/*/Cargo.toml {O}\n/trusted/a/** {O}\n"
        # An owned crate must not reach a candidate crate through
        # `[workspace.dependencies]`.
        with FakeRepo(rules, files) as repo:
            self.assertEqual(repo.violations(), [
                "owned `trusted/a` depends on `trusted/rustc-capture`, whose "
                "`trusted/rustc-capture/src/lib.rs` is unowned",
            ])
            repo.codeowners += f"/trusted/rustc-capture/** {O}\n"
            self.assertEqual(repo.violations(), [])
        # A candidate crate may inherit anything.
        with FakeRepo(rules, {**files, "trusted/mir-ir/Cargo.toml": member,
                              "trusted/mir-ir/src/lib.rs": ""}) as repo:
            self.assertFalse(any("`trusted/mir-ir`" in v
                                 for v in repo.violations()))
        # An inherited entry the root lacks fails closed.
        with FakeRepo(rules, {**files, "Cargo.toml": "[workspace]\n"}) as repo:
            with self.assertRaises(ValueError):
                repo.violations()
            repo.write(".github/CODEOWNERS", repo.codeowners)
            self.assertEqual(ccb.main(["--repo-root", str(repo.root)]), 1)

    def test_transitive_and_nested_dependencies_count(self) -> None:
        # Owned `a` -> owned `b` (nested inside owned `cargo-anneal`) ->
        # unowned `tools/x`: the unowned file is reported even though `b`'s
        # manifest is not at `trusted/*/Cargo.toml`.
        files = {
            "trusted/a/Cargo.toml":
                '[dependencies]\nb = { path = "../cargo-anneal/sub/b" }\n',
            "trusted/a/src/lib.rs": "",
            "trusted/cargo-anneal/sub/b/Cargo.toml":
                '[dependencies]\nx = { path = "../../../../tools/x" }\n',
            "trusted/cargo-anneal/sub/b/src/lib.rs": "",
            "tools/x/src/lib.rs": "",
        }
        rules = f"/trusted/a/** {O}\n/trusted/cargo-anneal/** {O}\n"
        with FakeRepo(rules, files) as repo:
            self.assertTrue(any("`tools/x/src/lib.rs` is unowned" in v
                                for v in repo.violations()))
            repo.codeowners += f"/tools/x/** {O}\n"
            self.assertEqual(repo.violations(), [])
        # A dependency cycle terminates.
        with FakeRepo(f"/trusted/** {O}\n", {
            "trusted/a/Cargo.toml": '[dependencies]\nb = { path = "../b" }\n',
            "trusted/b/Cargo.toml": '[dependencies]\na = { path = "../a" }\n',
        }) as repo:
            self.assertEqual(repo.violations(), [])

    def test_symlinked_dependency_fails(self) -> None:
        with FakeRepo(f"/trusted/a/** {O}\n", {
            "trusted/a/Cargo.toml":
                '[dependencies]\nb = { path = "../b" }\n',
            "trusted/a/src/lib.rs": "",
            "elsewhere/src/lib.rs": "",
        }) as repo:
            (repo.root / "trusted" / "b").symlink_to(
                repo.root / "elsewhere", target_is_directory=True)
            self.assertTrue(any("via a symlink" in v
                                for v in repo.violations()))

    def test_malformed_dependency_tables_fail(self) -> None:
        for manifest in ('dependencies = 3\n', 'target = 3\n',
                         '[target]\nunix = 3\n'):
            with self.subTest(manifest=manifest):
                with FakeRepo(f"/trusted/a/** {O}\n", {
                    "trusted/a/Cargo.toml": manifest,
                    "trusted/a/src/lib.rs": "",
                }) as repo:
                    with self.assertRaises(ValueError):
                        repo.violations()
        with FakeRepo(f"/trusted/a/** {O}\n", {
            "Cargo.toml": "workspace = 3\n",
            "trusted/a/Cargo.toml": "",
            "trusted/a/src/lib.rs": "",
        }) as repo:
            with self.assertRaises(ValueError):
                repo.violations()

    def test_dependency_outside_repository_fails(self) -> None:
        for dep in ("../../..", "../missing", "/abs"):
            with self.subTest(dep=dep):
                manifest = f'[dependencies]\nb = {{ path = "{dep}" }}\n'
                with FakeRepo(f"/trusted/a/** {O}\n", {
                    "trusted/a/Cargo.toml": manifest,
                    "trusted/a/src/lib.rs": "",
                }) as repo:
                    self.assertTrue(any("not a subdirectory" in v
                                        for v in repo.violations()))


class RepositoryTests(unittest.TestCase):
    def test_live_repository_passes(self) -> None:
        self.assertEqual(ccb.main(["--repo-root", str(REPO_ROOT)]), 0)

    def test_main_reports_stray_files(self) -> None:
        rules = f"/ci/*.py {O}\n**/__pycache__/ {O}\n"
        with FakeRepo(rules, {
            "ci/check.py": "",
            "ci/__pycache__/check.cpython.pyc": "",
            "trusted/lean/Trusted/A.lean": "",
        }) as repo:
            repo.write(".github/CODEOWNERS", repo.codeowners)
            self.assertEqual(ccb.main(["--repo-root", str(repo.root)]), 0)
            repo.write("trusted/lean/Evil.lean")
            self.assertEqual(ccb.main(["--repo-root", str(repo.root)]), 1)

    def test_bytecode_is_not_skipped(self) -> None:
        # Python can load `__pycache__` bytecode in place of an owned script,
        # so the check scans it like any other file.
        for path in ("ci/__pycache__/anneal_ci_lib.cpython-312.pyc",
                     "trusted/__pycache__/x.rs",
                     "trusted/lean/Trusted/__pycache__/A.lean.pyc"):
            with self.subTest(path=path):
                with FakeRepo(f"/ci/*.py {O}\n", {path: ""}) as repo:
                    self.assertEqual(len(repo.violations()), 1)
                with FakeRepo(f"**/__pycache__/ {O}\n", {path: ""}) as repo:
                    self.assertEqual(repo.violations(), [])

    def test_live_codeowners_owns_bytecode(self) -> None:
        text = (REPO_ROOT / ".github" / "CODEOWNERS").read_text(
            encoding="utf-8")
        for path in ("ci/__pycache__/x.cpython-312.pyc",
                     "trusted/__pycache__/x", "tools/a/b.pyc", "x.pyc"):
            with self.subTest(path=path):
                self.assertTrue(owned(text, path))

    def test_directory_symlink_counts_as_file(self) -> None:
        with FakeRepo("", {"elsewhere/x.lean": ""}) as repo:
            (repo.root / "trusted" / "lean" / "Trusted").mkdir(parents=True)
            (repo.root / "trusted" / "lean" / "Trusted" / "Link").symlink_to(
                repo.root / "elsewhere", target_is_directory=True)
            self.assertEqual(repo.violations(), [
                "`trusted/lean/Trusted/Link` is unowned and not on the "
                "candidate allowlist",
            ])

    def test_missing_codeowners_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            self.assertEqual(ccb.main(["--repo-root", tmp]), 1)


if __name__ == "__main__":
    unittest.main()
