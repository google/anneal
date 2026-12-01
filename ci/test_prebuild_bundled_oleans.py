# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Unit tests for `prebuild_bundled_oleans.py`."""

import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest

import prebuild_bundled_oleans


class PrebuildBundledOleansTests(unittest.TestCase):
    def test_module_keyword_detector_skips_comments(self):
        self.assertFalse(prebuild_bundled_oleans.source_starts_with_module_keyword(b"prelude\n"))
        self.assertTrue(
            prebuild_bundled_oleans.source_starts_with_module_keyword(
                b"-- comment\n/- nested /- block -/ -/\nmodule\nprelude\n"
            )
        )
        self.assertTrue(
            prebuild_bundled_oleans.source_starts_with_module_keyword(
                b"module--inline\nprelude\n"
            )
        )
        self.assertTrue(
            prebuild_bundled_oleans.source_starts_with_module_keyword(
                b"module/-inline-/\nprelude\n"
            )
        )
        self.assertFalse(
            prebuild_bundled_oleans.source_starts_with_module_keyword(b"module_foo\n")
        )
        self.assertFalse(
            prebuild_bundled_oleans.source_starts_with_module_keyword(b"modulefoo\n")
        )

    def test_prebuild_synthetic_pipeline_generates_valid_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "anneal"
            lean_prefix = Path(tmp) / "sysroot"
            out_dir = Path(tmp) / "prebuilt"
            (lean_prefix / "lib/lean/Init").mkdir(parents=True)
            (lean_prefix / "lib/lean/Std").mkdir(parents=True)
            (lean_prefix / "src/lean/Init").mkdir(parents=True)
            (lean_prefix / "src/lean/Std").mkdir(parents=True)
            (lean_prefix / "bin").mkdir(parents=True)
            init_core = lean_prefix / "lib/lean/Init/Core.olean"
            init_core.write_bytes(b"olean\x02synthetic-core")
            (lean_prefix / "lib/lean/Std/Basic.olean").write_bytes(b"olean\x02synthetic-std")
            (lean_prefix / "src/lean/Init/Core.lean").write_text("-- core\n", encoding="utf-8")
            (lean_prefix / "src/lean/Std/Basic.lean").write_text("-- std\n", encoding="utf-8")

            (root / "trusted/audit").mkdir(parents=True)
            (root / "trusted/lean/Trusted").mkdir(parents=True)
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "theory/Anneal").mkdir(parents=True)

            inspector = root / "trusted/audit/TrustedBoundary.lean"
            inspector.write_text("-- inspector\n", encoding="utf-8")
            spec_preflight = root / "trusted/audit/SpecPreflight.lean"
            spec_preflight.write_text("-- spec preflight\n", encoding="utf-8")
            (root / "trusted/lean/foundation-lock.json").write_text(
                json.dumps(
                    {
                        "modules": {"Init.Core": {}},
                        "graph": {"Init.Core": []},
                    }
                ),
                encoding="utf-8",
            )
            (root / "trusted/audit/library-lock.json").write_text(
                prebuild_bundled_oleans.render_library_lock_for_prefix(lean_prefix),
                encoding="utf-8",
            )

            mir_ast = root / "trusted/lean/Trusted/MirAst.lean"
            mir_ast.write_text("module\nprelude\npublic import Init.Core\n", encoding="utf-8")
            (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
                '    "trusted/lean/Trusted/MirAst.lean",\n'
                '];\n',
                encoding="utf-8",
            )

            wp = root / "theory/Anneal/MirWp.lean"
            wp.write_text("module\nprelude\npublic import Trusted.MirAst\n", encoding="utf-8")
            wp_sha = prebuild_bundled_oleans.sha256_file(wp)
            (root / "theory/bundle-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "modules": [{"path": "theory/Anneal/MirWp.lean", "sha256": wp_sha}],
                    }
                ),
                encoding="utf-8",
            )

            fake_lean = lean_prefix / "bin/lean"
            fake_lean.write_text(
                """#!/usr/bin/env python3
import json, pathlib, sys
args = sys.argv[1:]
if "--run" in args:
    req = json.loads(pathlib.Path(args[-2]).read_text())
    if req.get("mode") == "resolve-imports":
        res = {
            "ok": True,
            "result": {
                "graph": {
                    "Init.Core": [],
                    "Std.Basic": [
                        {"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}
                    ],
                }
            },
        }
        pathlib.Path(args[-1]).write_text(json.dumps(res))
        sys.exit(0)
    res = {
        "ok": True,
        "result": {
            "headers": [
                {
                    "module": "Trusted.MirAst",
                    "isModule": True,
                    "imports": [{"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}],
                },
                {
                    "module": "Anneal.MirWp",
                    "isModule": True,
                    "imports": [
                        {"module": "Trusted.MirAst", "isExported": True, "importAll": False, "isMeta": False},
                        {"module": "Std.Basic", "isExported": True, "importAll": False, "isMeta": False},
                    ],
                },
            ]
        },
    }
    pathlib.Path(args[-1]).write_text(json.dumps(res))
    sys.exit(0)
if "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(b"olean\\x024.34.1\\x00" + out.name.encode())
    if "--setup" in args:
        setup = json.loads(pathlib.Path(args[args.index("--setup") + 1]).read_text())
        if not setup.get("isModule"):
            sys.stderr.write("expected isModule=true in setup.json\\n")
            sys.exit(2)
        out.with_suffix(".olean.server").write_bytes(b"olean\\x024.34.1\\x00srv-" + out.name.encode())
        out.with_suffix(".olean.private").write_bytes(b"olean\\x024.34.1\\x00prv-" + out.name.encode())
        out.with_suffix(".ir").write_bytes(b"ir-discard")
    sys.exit(0)
sys.exit(1)
""",
                encoding="utf-8",
            )
            fake_lean.chmod(stat.S_IRWXU)

            manifest = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_dir,
                jobs=2,
            )
            self.assertEqual(manifest["schema_version"], 2)
            by_mod = {(e["kind"], e["module"]): e for e in manifest["entries"]}
            self.assertEqual(
                set(by_mod.keys()),
                {
                    ("inspector", "TrustedBoundary"),
                    ("inspector", "SpecPreflight"),
                    ("module", "Trusted.MirAst"),
                    ("module", "Anneal.MirWp"),
                },
            )
            mir_ast_entry = by_mod[("module", "Trusted.MirAst")]
            mir_wp_entry = by_mod[("module", "Anneal.MirWp")]
            self.assertTrue(mir_ast_entry["is_module"])
            self.assertTrue(mir_wp_entry["is_module"])
            self.assertEqual(
                [p["suffix"] for p in mir_ast_entry["parts"]],
                ["olean", "olean.server", "olean.private"],
            )
            self.assertEqual(
                mir_wp_entry["imports"][0]["part_sha256s"],
                [p["sha256"] for p in mir_ast_entry["parts"]],
            )
            self.assertEqual(
                mir_wp_entry["imports"][1]["part_sha256s"],
                [prebuild_bundled_oleans.sha256_file(lean_prefix / "lib/lean/Std/Basic.olean")],
            )
            self.assertEqual(len(mir_wp_entry["imports"][0]["transitive_sha256"]), 64)
            self.assertEqual(len(prebuild_bundled_oleans.compute_cache_key(mir_wp_entry)), 64)
            self.assertTrue((out_dir / "TrustedBoundary.olean").is_file())
            self.assertTrue((out_dir / "SpecPreflight.olean").is_file())
            self.assertTrue((out_dir / "lib/Trusted/MirAst.olean").is_file())
            self.assertTrue((out_dir / "lib/Trusted/MirAst.olean.server").is_file())
            self.assertTrue((out_dir / "lib/Trusted/MirAst.olean.private").is_file())
            self.assertFalse((out_dir / "lib/Trusted/MirAst.ir").exists())
            self.assertTrue((out_dir / "lib/Anneal/MirWp.olean").is_file())
            self.assertTrue((out_dir / "manifest.json").is_file())

    def test_prebuild_keeps_setup_is_module_consistent_with_manifest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "anneal"
            lean_prefix = Path(tmp) / "sysroot"
            out_dir = Path(tmp) / "prebuilt"
            recorded_setups = Path(tmp) / "recorded_setups.jsonl"
            for rel in ("lib/lean/Init", "lib/lean/Std", "src/lean/Init", "src/lean/Std", "bin"):
                (lean_prefix / rel).mkdir(parents=True)
            (lean_prefix / "lib/lean/Init/Core.olean").write_bytes(
                b"olean\x02synthetic-core"
            )

            (root / "trusted/audit").mkdir(parents=True)
            (root / "trusted/lean/Trusted").mkdir(parents=True)
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "theory/Anneal").mkdir(parents=True)

            (root / "trusted/audit/TrustedBoundary.lean").write_text(
                "-- inspector\n", encoding="utf-8"
            )
            (root / "trusted/audit/SpecPreflight.lean").write_text(
                "-- spec preflight\n", encoding="utf-8"
            )
            (root / "trusted/lean/foundation-lock.json").write_text(
                json.dumps(
                    {
                        "modules": {"Init.Core": {}},
                        "graph": {"Init.Core": []},
                    }
                ),
                encoding="utf-8",
            )
            (root / "trusted/audit/library-lock.json").write_text(
                prebuild_bundled_oleans.render_library_lock_for_prefix(lean_prefix),
                encoding="utf-8",
            )

            (root / "trusted/lean/Trusted/MirAst.lean").write_text(
                "prelude\nimport Init.Core\n", encoding="utf-8"
            )
            (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
                '    "trusted/lean/Trusted/MirAst.lean",\n'
                '];\n',
                encoding="utf-8",
            )

            wp = root / "theory/Anneal/MirWp.lean"
            wp.write_text(
                "-- leading comment\nmodule\nprelude\nimport Trusted.MirAst\n",
                encoding="utf-8",
            )
            wp_sha = prebuild_bundled_oleans.sha256_file(wp)
            (root / "theory/bundle-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "modules": [
                            {
                                "path": "theory/Anneal/MirWp.lean",
                                "sha256": wp_sha,
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )

            fake_lean = lean_prefix / "bin/lean"
            fake_lean.write_text(
                f"""#!/usr/bin/env python3
import json, pathlib, sys
args = sys.argv[1:]
if "--run" in args:
    res = {{
        "ok": True,
        "result": {{
            "headers": [
                {{
                    "module": "Trusted.MirAst",
                    "imports": [{{"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}}],
                }},
                {{
                    "module": "Anneal.MirWp",
                    "imports": [{{"module": "Trusted.MirAst", "isExported": True, "importAll": False, "isMeta": False}}],
                }},
            ]
        }},
    }}
    pathlib.Path(args[-1]).write_text(json.dumps(res))
    sys.exit(0)
if "--setup" in args:
    setup = json.loads(pathlib.Path(args[args.index("--setup") + 1]).read_text())
    with pathlib.Path({str(recorded_setups)!r}).open("a", encoding="utf-8") as f:
        f.write(json.dumps({{"name": setup["name"], "isModule": setup["isModule"]}}) + "\\n")
if "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(b"olean\\x024.34.1\\x00" + out.name.encode())
    sys.exit(0)
sys.exit(1)
""",
                encoding="utf-8",
            )
            fake_lean.chmod(stat.S_IRWXU)

            manifest = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_dir,
                jobs=1,
            )
            setup_by_mod = {
                row["name"]: row["isModule"]
                for row in (
                    json.loads(line)
                    for line in recorded_setups.read_text(encoding="utf-8").splitlines()
                )
            }
            by_mod = {
                e["module"]: e
                for e in manifest["entries"]
                if e["kind"] == "module"
            }
            self.assertEqual(
                setup_by_mod,
                {"Trusted.MirAst": False, "Anneal.MirWp": True},
            )
            for mod, expected in (
                ("Trusted.MirAst", False),
                ("Anneal.MirWp", True),
            ):
                self.assertEqual(by_mod[mod]["is_module"], expected)
                self.assertEqual(setup_by_mod[mod], by_mod[mod]["is_module"])

    def test_prebuild_rejects_legacy_or_tampered_library_lock(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "anneal"
            lean_prefix = Path(tmp) / "sysroot"
            out_dir = Path(tmp) / "prebuilt"
            for rel in ("lib/lean/Init", "lib/lean/Std", "src/lean/Init", "src/lean/Std", "bin"):
                (lean_prefix / rel).mkdir(parents=True)
            (lean_prefix / "lib/lean/Init/Core.olean").write_bytes(b"olean\x02synthetic")
            (root / "trusted/audit").mkdir(parents=True)
            (root / "trusted/lean").mkdir(parents=True)
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "theory").mkdir(parents=True)
            (root / "trusted/audit/TrustedBoundary.lean").write_text("-- inspector\n", encoding="utf-8")
            (root / "trusted/audit/SpecPreflight.lean").write_text("-- spec preflight\n", encoding="utf-8")
            (root / "trusted/lean/foundation-lock.json").write_text(
                json.dumps({"modules": {"Init.Core": {}}, "graph": {"Init.Core": []}}),
                encoding="utf-8",
            )
            (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &["trusted/lean/Trusted.lean"];\n',
                encoding="utf-8",
            )
            (root / "trusted/lean/Trusted.lean").write_text("prelude\nimport Init.Core\n", encoding="utf-8")
            theory_mod = root / "theory/Anneal.lean"
            theory_mod.write_text("prelude\nimport Init.Core\n", encoding="utf-8")
            (root / "theory/bundle-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "modules": [
                            {
                                "path": "theory/Anneal.lean",
                                "sha256": prebuild_bundled_oleans.sha256_file(theory_mod),
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )
            fake_lean = lean_prefix / "bin/lean"
            fake_lean.write_text("#!/usr/bin/env python3\nimport sys\nsys.exit(1)\n", encoding="utf-8")
            fake_lean.chmod(stat.S_IRWXU)

            lock_path = root / "trusted/audit/library-lock.json"
            lock_path.write_text(json.dumps({"modules": {}, "graph": {}}), encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, "invalid library-lock line"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=out_dir,
                    jobs=1,
                )

            valid_lines = prebuild_bundled_oleans.render_library_lock_for_prefix(lean_prefix).splitlines()
            tampered = [f"{'0' * 64}  lean/lib/lean/Init/**"] + valid_lines[1:]
            lock_path.write_text("\n".join(tampered) + "\n", encoding="utf-8")
            with self.assertRaisesRegex(RuntimeError, "SHA-256 mismatch"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=out_dir,
                    jobs=1,
                )

    def test_prebuild_barrel_transitive_sha256_tracks_indirect_leaf_changes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "anneal"
            lean_prefix = Path(tmp) / "sysroot"
            for rel in ("lib/lean/Init", "lib/lean/Std", "src/lean/Init", "src/lean/Std", "bin"):
                (lean_prefix / rel).mkdir(parents=True)
            (lean_prefix / "lib/lean/Init/Core.olean").write_bytes(
                b"olean\x02synthetic-core"
            )

            (root / "trusted/audit").mkdir(parents=True)
            (root / "trusted/lean/Trusted").mkdir(parents=True)
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "theory/Anneal").mkdir(parents=True)
            (root / "trusted/audit/TrustedBoundary.lean").write_text(
                "-- inspector\n", encoding="utf-8"
            )
            (root / "trusted/audit/SpecPreflight.lean").write_text(
                "-- spec preflight\n", encoding="utf-8"
            )
            (root / "trusted/lean/foundation-lock.json").write_text(
                json.dumps({"modules": {"Init.Core": {}}, "graph": {"Init.Core": []}}),
                encoding="utf-8",
            )
            (root / "trusted/audit/library-lock.json").write_text(
                prebuild_bundled_oleans.render_library_lock_for_prefix(lean_prefix),
                encoding="utf-8",
            )

            leaf = root / "trusted/lean/Trusted/Leaf.lean"
            barrel = root / "trusted/lean/Trusted/Barrel.lean"
            downstream = root / "theory/Anneal/Downstream.lean"
            leaf.write_text("prelude\nimport Init.Core\n-- rev 1\n", encoding="utf-8")
            barrel.write_text("prelude\nimport Trusted.Leaf\n", encoding="utf-8")
            downstream.write_text("prelude\nimport Trusted.Barrel\n", encoding="utf-8")

            (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
                '    "trusted/lean/Trusted/Leaf.lean",\n'
                '    "trusted/lean/Trusted/Barrel.lean",\n'
                '];\n',
                encoding="utf-8",
            )
            (root / "theory/bundle-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "modules": [
                            {
                                "path": "theory/Anneal/Downstream.lean",
                                "sha256": prebuild_bundled_oleans.sha256_file(downstream),
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )

            fake_lean = lean_prefix / "bin/lean"
            fake_lean.write_text(
                """#!/usr/bin/env python3
import json, pathlib, sys
args = sys.argv[1:]
if "--run" in args:
    res = {
        "ok": True,
        "result": {
            "headers": [
                {
                    "module": "Trusted.Leaf",
                    "imports": [{"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}],
                },
                {
                    "module": "Trusted.Barrel",
                    "imports": [{"module": "Trusted.Leaf", "isExported": True, "importAll": False, "isMeta": False}],
                },
                {
                    "module": "Anneal.Downstream",
                    "imports": [{"module": "Trusted.Barrel", "isExported": True, "importAll": False, "isMeta": False}],
                },
            ]
        },
    }
    pathlib.Path(args[-1]).write_text(json.dumps(res))
    sys.exit(0)
if "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    src_bytes = pathlib.Path(args[-1]).read_bytes()
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.name == "Leaf.olean":
        # Leaf `.olean` changes with source revision.
        out.write_bytes(b"olean\\x024.34.1\\x00" + src_bytes)
    else:
        # Declaration-free Barrel and Downstream keep identical `.olean`s.
        out.write_bytes(b"olean\\x024.34.1\\x00constant-" + out.name.encode())
    sys.exit(0)
sys.exit(1)
""",
                encoding="utf-8",
            )
            fake_lean.chmod(stat.S_IRWXU)

            m1 = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=Path(tmp) / "out1",
                jobs=2,
            )
            leaf.write_text("prelude\nimport Init.Core\n-- rev 2\n", encoding="utf-8")
            m2 = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=Path(tmp) / "out2",
                jobs=2,
            )

            e1 = {e["module"]: e for e in m1["entries"] if e["kind"] == "module"}
            e2 = {e["module"]: e for e in m2["entries"] if e["kind"] == "module"}
            d1 = e1["Anneal.Downstream"]
            d2 = e2["Anneal.Downstream"]

            # Direct barrel artifact digest stays identical across both runs.
            self.assertEqual(
                d1["imports"][0]["part_sha256s"], d2["imports"][0]["part_sha256s"]
            )
            # Transitive Merkle digest and final v2 cache key MUST change.
            self.assertNotEqual(
                d1["imports"][0]["transitive_sha256"],
                d2["imports"][0]["transitive_sha256"],
            )
            self.assertNotEqual(
                prebuild_bundled_oleans.compute_cache_key(d1),
                prebuild_bundled_oleans.compute_cache_key(d2),
            )

            with self.assertRaisesRegex(RuntimeError, "import cycle detected"):
                prebuild_bundled_oleans.compute_transitive_module_sha256(
                    "A",
                    {"A": ["aa" * 32], "B": ["bb" * 32]},
                    {
                        "A": [{"module": "B", "isExported": True, "importAll": False, "isMeta": False}],
                        "B": [{"module": "A", "isExported": True, "importAll": False, "isMeta": False}],
                    },
                    {},
                    set(),
                )
            with self.assertRaisesRegex(RuntimeError, "missing import graph entry for B"):
                prebuild_bundled_oleans.compute_transitive_module_sha256(
                    "A",
                    {"A": ["aa" * 32], "B": ["bb" * 32]},
                    {"A": [{"module": "B", "isExported": True, "importAll": False, "isMeta": False}]},
                    {},
                    set(),
                )
            with self.assertRaisesRegex(RuntimeError, "missing artifact digests for import B"):
                prebuild_bundled_oleans.compute_transitive_module_sha256(
                    "A",
                    {"A": ["aa" * 32]},
                    {
                        "A": [{"module": "B", "isExported": True, "importAll": False, "isMeta": False}],
                        "B": [],
                    },
                    {},
                    set(),
                )

    def test_compute_transitive_and_cache_key_parity_golden_vectors(self):
        # Cross-language parity fixture matched byte-for-byte in
        # `olean_cache::tests`.
        dep_parts = {
            "Init.Core": ["11" * 32],
            "Trusted.Leaf": ["22" * 32, "33" * 32],
            "Trusted.Barrel": ["44" * 32],
        }
        edge_leaf = {
            "module": "Trusted.Leaf",
            "isExported": True,
            "importAll": False,
            "isMeta": False,
        }
        edge_core = {
            "module": "Init.Core",
            "isExported": False,
            "importAll": False,
            "isMeta": True,
        }
        graph = {
            "Init.Core": [],
            "Trusted.Leaf": [
                {"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}
            ],
            "Trusted.Barrel": [edge_leaf, edge_core],
        }
        barrel_digest = prebuild_bundled_oleans.compute_transitive_module_sha256(
            "Trusted.Barrel", dep_parts, graph, {}, set()
        )
        self.assertEqual(
            barrel_digest,
            "a242a0e936fc66db2f2520751fc3ad4e9b29e255d7ea9fbf3d73e49f72bec6bf",
        )
        # Reordered edges must produce the exact same canonical Merkle digest.
        graph_reordered = dict(graph, **{"Trusted.Barrel": [edge_core, edge_leaf]})
        self.assertEqual(
            prebuild_bundled_oleans.compute_transitive_module_sha256(
                "Trusted.Barrel", dep_parts, graph_reordered, {}, set()
            ),
            barrel_digest,
        )
        entry = {
            "kind": "module",
            "module": "Anneal.Downstream",
            "lean_sha256": "AA" * 32,
            "sysroot_manifest_sha256": "BB" * 32,
            "source_sha256": "CC" * 32,
            "is_module": False,
            "flags": list(prebuild_bundled_oleans.CANONICAL_COMPILE_FLAGS),
            "imports": [
                {
                    "module": "Trusted.Barrel",
                    "is_exported": True,
                    "import_all": False,
                    "is_meta": False,
                    "part_sha256s": ["44" * 32],
                    "transitive_sha256": barrel_digest,
                }
            ],
        }
        self.assertEqual(
            prebuild_bundled_oleans.compute_cache_key(entry),
            "c3a4decebcd8ececefe5514fad6d3b409e7f8da2da1496de5310d612a7b89e09",
        )

    def test_loads_real_repo_trusted_and_theory_manifests(self):
        anneal_root = Path(__file__).resolve().parents[1]
        trusted = prebuild_bundled_oleans.load_trusted_module_sources(anneal_root)
        theory = prebuild_bundled_oleans.load_theory_module_sources(anneal_root)
        self.assertIn("Trusted", trusted)
        self.assertIn("Trusted.MirSemantics", trusted)
        self.assertIn("Anneal.MirWp", theory)
        self.assertIn("Anneal.AiPcc", theory)
        self.assertIn("Anneal.AiPcc.MirPcc", theory)
        self.assertIn("Anneal.MirTotal.Ops", theory)
        self.assertNotIn("Anneal.AiPcc.Canaries", theory)

    def test_standalone_single_file_execution_without_anneal_ci_lib(self) -> None:
        source_script = Path(__file__).resolve().parent / "prebuild_bundled_oleans.py"
        with tempfile.TemporaryDirectory() as tmp:
            standalone = Path(tmp) / "prebuild_bundled_oleans.py"
            standalone.write_text(
                source_script.read_text(encoding="utf-8"), encoding="utf-8"
            )
            sample = Path(tmp) / "sample.bin"
            sample.write_bytes(b"nix-standalone-payload\n")
            sample_link = Path(tmp) / "sample.link"
            sample_link.symlink_to(sample)
            manifest_out = Path(tmp) / "out/manifest.json"

            help_proc = subprocess.run(
                [sys.executable, "-I", "-B", str(standalone), "--help"],
                cwd=tmp,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(help_proc.returncode, 0, msg=help_proc.stderr)

            digest_proc = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    "-c",
                    (
                        "import importlib.util, pathlib\n"
                        f"spec = importlib.util.spec_from_file_location('pbo', {str(standalone)!r})\n"
                        "mod = importlib.util.module_from_spec(spec)\n"
                        "spec.loader.exec_module(mod)\n"
                        f"d1 = mod.sha256_file(pathlib.Path({str(sample)!r}))\n"
                        f"d2 = mod.sha256_file(pathlib.Path({str(sample_link)!r}))\n"
                        "assert d1 == d2\n"
                        "try:\n"
                        f"    mod.sha256_raw_file(pathlib.Path({str(sample_link)!r}))\n"
                        "    raise AssertionError('expected symlink error')\n"
                        "except RuntimeError:\n"
                        "    pass\n"
                        f"out = pathlib.Path({str(manifest_out)!r})\n"
                        "mod.atomic_write_text(out, '{}', mode=0o644)\n"
                        "assert (out.stat().st_mode & 0o777) == 0o644\n"
                        "print(d1)\n"
                    ),
                ],
                cwd=tmp,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(digest_proc.returncode, 0, msg=digest_proc.stderr)
            self.assertEqual(len(digest_proc.stdout.strip()), 64)

    def test_sysroot_manifest_includes_ir_and_ir_sig(self):
        with tempfile.TemporaryDirectory() as tmp:
            lib_dir = Path(tmp) / "lib/lean"
            (lib_dir / "Init").mkdir(parents=True)
            (lib_dir / "Init/Core.olean").write_bytes(b"olean\x02core")
            ir_path = lib_dir / "Init/Core.ir"
            ir_sig_path = lib_dir / "Init/Core.ir.sig"
            ir_path.write_bytes(b"ir-v1")
            ir_sig_path.write_bytes(b"ir-sig-v1")

            sha1, _ = prebuild_bundled_oleans.compute_sysroot_manifest(
                lib_dir, jobs=1
            )
            ir_path.write_bytes(b"ir-v2")
            sha2, _ = prebuild_bundled_oleans.compute_sysroot_manifest(
                lib_dir, jobs=1
            )
            self.assertNotEqual(sha1, sha2)

            ir_sig_path.write_bytes(b"ir-sig-v2")
            sha3, _ = prebuild_bundled_oleans.compute_sysroot_manifest(
                lib_dir, jobs=1
            )
            self.assertNotEqual(sha2, sha3)

    def test_sysroot_manifest_rejects_symlinked_top_level_pkg_dir(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            outside = tmp_path / "outside_init"
            outside.mkdir()
            (outside / "Core.olean").write_bytes(b"olean\x02core")
            lib_dir = tmp_path / "lib/lean"
            lib_dir.mkdir(parents=True)
            (lib_dir / "Init").symlink_to(outside, target_is_directory=True)
            with self.assertRaisesRegex(RuntimeError, "symlink forbidden in sysroot"):
                prebuild_bundled_oleans.compute_sysroot_manifest(lib_dir, jobs=1)

    def test_cache_dir_hit_skips_lean_and_rejects_one_byte_tamper_and_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "anneal"
            lean_prefix = Path(tmp) / "sysroot"
            cache_dir = Path(tmp) / "cache"
            lean_calls = Path(tmp) / "lean_calls.log"
            (lean_prefix / "lib/lean/Init").mkdir(parents=True)
            (lean_prefix / "lib/lean/Std").mkdir(parents=True)
            (lean_prefix / "src/lean/Init").mkdir(parents=True)
            (lean_prefix / "src/lean/Std").mkdir(parents=True)
            (lean_prefix / "bin").mkdir(parents=True)
            (lean_prefix / "lib/lean/Init/Core.olean").write_bytes(b"olean\x02synthetic-core")
            (lean_prefix / "lib/lean/Std/Basic.olean").write_bytes(b"olean\x02synthetic-std")
            (lean_prefix / "src/lean/Init/Core.lean").write_text("-- core\n", encoding="utf-8")
            (lean_prefix / "src/lean/Std/Basic.lean").write_text("-- std\n", encoding="utf-8")

            (root / "trusted/audit").mkdir(parents=True)
            (root / "trusted/lean/Trusted").mkdir(parents=True)
            (root / "trusted/cargo-anneal/src").mkdir(parents=True)
            (root / "theory/Anneal").mkdir(parents=True)
            (root / "trusted/audit/TrustedBoundary.lean").write_text("-- inspector\n", encoding="utf-8")
            (root / "trusted/audit/SpecPreflight.lean").write_text("-- spec preflight\n", encoding="utf-8")
            (root / "trusted/lean/foundation-lock.json").write_text(
                json.dumps({"modules": {"Init.Core": {}}, "graph": {"Init.Core": []}}),
                encoding="utf-8",
            )
            (root / "trusted/audit/library-lock.json").write_text(
                prebuild_bundled_oleans.render_library_lock_for_prefix(lean_prefix),
                encoding="utf-8",
            )
            (root / "trusted/lean/Trusted/MirAst.lean").write_text(
                "module\nprelude\npublic import Init.Core\n", encoding="utf-8"
            )
            (root / "trusted/cargo-anneal/src/trusted_bundle.rs").write_text(
                'pub const TRUSTED_BUNDLE_SOURCES: &[&str] = &[\n'
                '    "trusted/lean/Trusted/MirAst.lean",\n'
                '];\n',
                encoding="utf-8",
            )
            wp = root / "theory/Anneal/MirWp.lean"
            wp.write_text("module\nprelude\npublic import Trusted.MirAst\n", encoding="utf-8")
            (root / "theory/bundle-manifest.json").write_text(
                json.dumps(
                    {
                        "schema_version": 1,
                        "modules": [
                            {
                                "path": "theory/Anneal/MirWp.lean",
                                "sha256": prebuild_bundled_oleans.sha256_file(wp),
                            }
                        ],
                    }
                ),
                encoding="utf-8",
            )

            fake_lean = lean_prefix / "bin/lean"
            fake_lean.write_text(
                f"""#!/usr/bin/env python3
import json, pathlib, sys
with open({str(lean_calls)!r}, "a", encoding="utf-8") as fh:
    fh.write(" ".join(sys.argv[1:]) + "\\n")
args = sys.argv[1:]
if "--run" in args:
    req = json.loads(pathlib.Path(args[-2]).read_text())
    if req.get("mode") == "resolve-imports":
        res = {{"ok": True, "result": {{"graph": {{"Init.Core": [], "Std.Basic": []}}}}}}
        pathlib.Path(args[-1]).write_text(json.dumps(res))
        sys.exit(0)
    res = {{
        "ok": True,
        "result": {{
            "headers": [
                {{"module": "Trusted.MirAst", "isModule": True, "imports": [{{"module": "Init.Core", "isExported": True, "importAll": False, "isMeta": False}}]}},
                {{"module": "Anneal.MirWp", "isModule": True, "imports": [{{"module": "Trusted.MirAst", "isExported": True, "importAll": False, "isMeta": False}}]}},
            ]
        }},
    }}
    pathlib.Path(args[-1]).write_text(json.dumps(res))
    sys.exit(0)
if "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_bytes(b"olean\\x024.35.0\\x00" + out.name.encode())
    if "--setup" in args:
        out.with_suffix(".olean.server").write_bytes(b"olean\\x024.35.0\\x00srv-" + out.name.encode())
        out.with_suffix(".olean.private").write_bytes(b"olean\\x024.35.0\\x00prv-" + out.name.encode())
    sys.exit(0)
sys.exit(1)
""",
                encoding="utf-8",
            )
            fake_lean.chmod(stat.S_IRWXU)

            # 1. Cold miss compiles and populates cache_dir.
            out_cold = Path(tmp) / "out_cold"
            m_cold = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_cold,
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertTrue((cache_dir / "manifest.json").is_file())
            self.assertGreater(len(lean_calls.read_text(encoding="utf-8").splitlines()), 0)

            # 2. Warm hit skips Lean (0 calls) with identical manifest.
            lean_calls.unlink()
            out_warm = Path(tmp) / "out_warm"
            m_warm = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_warm,
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertFalse(lean_calls.exists(), "cache hit must not invoke lean")
            self.assertEqual(m_warm, m_cold)

            # 3. Negative control: 1-byte tamper in payload (past `olean\x02`
            # header) and companion `.olean.server` fail closed on SHA-256.
            tampered = cache_dir / "lib/Anneal/MirWp.olean"
            orig_bytes = tampered.read_bytes()
            flipped = orig_bytes[:-1] + bytes([orig_bytes[-1] ^ 0x01])
            self.assertTrue(flipped.startswith(b"olean\x02"))
            tampered.write_bytes(flipped)
            out_tamper = Path(tmp) / "out_tamper"
            m_tamper = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_tamper,
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertTrue(lean_calls.exists(), "1-byte tampered .olean payload must force rebuild")
            self.assertEqual((out_tamper / "lib/Anneal/MirWp.olean").read_bytes(), orig_bytes)
            self.assertEqual(m_tamper, m_cold)

            # 3b. Companion `.olean.server` tamper (`require_olean_v2=False`)
            # also fails closed on SHA-256.
            lean_calls.unlink()
            srv_tampered = cache_dir / "lib/Anneal/MirWp.olean.server"
            orig_srv_bytes = srv_tampered.read_bytes()
            srv_tampered.write_bytes(
                orig_srv_bytes[:-1] + bytes([orig_srv_bytes[-1] ^ 0x01])
            )
            out_srv_tamper = Path(tmp) / "out_srv_tamper"
            m_srv_tamper = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_srv_tamper,
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertTrue(
                lean_calls.exists(),
                "1-byte tampered .olean.server must force rebuild",
            )
            self.assertEqual(
                (out_srv_tamper / "lib/Anneal/MirWp.olean.server").read_bytes(),
                orig_srv_bytes,
            )
            self.assertEqual(m_srv_tamper, m_cold)

            # 4. Negative control: symlinked part fails closed and rebuilds
            # without crashing or overwriting the symlink target.
            lean_calls.unlink()
            outside_part = Path(tmp) / "outside.olean"
            outside_part.write_bytes(b"outside-untouched-sentinel")
            tampered.unlink()
            tampered.symlink_to(outside_part)
            out_symlink = Path(tmp) / "out_symlink"
            prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_symlink,
                jobs=2,
                cache_dir=cache_dir,
            )
            self.assertTrue(lean_calls.exists(), "symlinked cached .olean must force rebuild")
            self.assertEqual(outside_part.read_bytes(), b"outside-untouched-sentinel")

            # 5. Negative controls (closed schema, canonical `OLEAN_PARTS`
            # order, `transitive_sha256`, and sysroot import-edge digests) all
            # force rebuild.
            clean_cache = Path(tmp) / "clean_cache"
            prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=Path(tmp) / "out_seed_clean",
                jobs=2,
                cache_dir=clean_cache,
            )
            base_manifest_text = (clean_cache / "manifest.json").read_text(encoding="utf-8")

            def assert_manifest_mutation_forces_rebuild(label: str, mutator) -> None:
                lean_calls.unlink(missing_ok=True)
                mut_manifest = json.loads(base_manifest_text)
                mutator(mut_manifest)
                (clean_cache / "manifest.json").write_text(
                    json.dumps(mut_manifest, indent=2) + "\n", encoding="utf-8"
                )
                out_mut = Path(tmp) / f"out_mut_{label}"
                m_mut = prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=out_mut,
                    jobs=2,
                    cache_dir=clean_cache,
                )
                self.assertTrue(lean_calls.exists(), f"{label} must force rebuild")
                self.assertEqual(m_mut, m_cold, f"{label} rebuild must restore clean manifest")

            # 5a. Unknown top-level / entry / part / import-edge keys.
            assert_manifest_mutation_forces_rebuild(
                "unknown_top_key", lambda m: m.__setitem__("extra", 1)
            )
            assert_manifest_mutation_forces_rebuild(
                "unknown_entry_key", lambda m: m["entries"][0].__setitem__("extra", 1)
            )
            assert_manifest_mutation_forces_rebuild(
                "unknown_part_key", lambda m: m["entries"][0]["parts"][0].__setitem__("extra", 1)
            )
            assert_manifest_mutation_forces_rebuild(
                "unknown_module_part_key",
                lambda m: next(e for e in m["entries"] if e["kind"] == "module")["parts"][0].__setitem__("extra", 1),
            )
            assert_manifest_mutation_forces_rebuild(
                "unknown_edge_key",
                lambda m: next(e for e in m["entries"] if e["kind"] == "module")["imports"][0].__setitem__("extra", 1),
            )
            # 5b. Swapped OLEAN_PARTS order (olean.private before olean.server).
            def swap_parts(m):
                mod_entry = next(e for e in m["entries"] if e["module"] == "Anneal.MirWp")
                mod_entry["parts"][1], mod_entry["parts"][2] = (
                    mod_entry["parts"][2],
                    mod_entry["parts"][1],
                )
            assert_manifest_mutation_forces_rebuild("swapped_parts_order", swap_parts)
            # 5c. Stale/tampered transitive_sha256 on bundled import edge.
            def tamper_bundled_transitive(m):
                mod_entry = next(e for e in m["entries"] if e["module"] == "Anneal.MirWp")
                mod_entry["imports"][0]["transitive_sha256"] = "0" * 64
            assert_manifest_mutation_forces_rebuild(
                "tampered_bundled_transitive", tamper_bundled_transitive
            )
            # 5d. Stale/tampered sysroot import edge `part_sha256s` and
            # `transitive_sha256`.
            def tamper_sysroot_part(m):
                mod_entry = next(e for e in m["entries"] if e["module"] == "Trusted.MirAst")
                mod_entry["imports"][0]["part_sha256s"] = ["f" * 64]
            assert_manifest_mutation_forces_rebuild("tampered_sysroot_part", tamper_sysroot_part)
            def tamper_sysroot_transitive(m):
                mod_entry = next(e for e in m["entries"] if e["module"] == "Trusted.MirAst")
                mod_entry["imports"][0]["transitive_sha256"] = "e" * 64
            assert_manifest_mutation_forces_rebuild(
                "tampered_sysroot_transitive", tamper_sysroot_transitive
            )

            # 6. Negative controls for _populate_cache_dir:
            # 6a. Symlinked intermediate directory (`cache/lib -> outside`) must
            # never receive writes and must not crash prebuild().
            lean_calls.unlink(missing_ok=True)
            sym_dir_cache = Path(tmp) / "sym_dir_cache"
            sym_dir_cache.mkdir()
            outside_dir = Path(tmp) / "outside_dir"
            outside_dir.mkdir()
            (sym_dir_cache / "lib").symlink_to(outside_dir, target_is_directory=True)
            out_sym_dir = Path(tmp) / "out_sym_dir"
            m_sym_dir = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_sym_dir,
                jobs=2,
                cache_dir=sym_dir_cache,
            )
            self.assertEqual(m_sym_dir, m_cold)
            self.assertEqual(list(outside_dir.iterdir()), [], "must not write through symlinked cache/lib")

            # 6b. Symlinked cache_dir/manifest.json must not raise ValueError or
            # overwrite the symlink target after fallback rebuild.
            lean_calls.unlink(missing_ok=True)
            sym_manifest_cache = Path(tmp) / "sym_manifest_cache"
            sym_manifest_cache.mkdir()
            outside_manifest = Path(tmp) / "outside_manifest.json"
            outside_manifest.write_text('{"sentinel": true}\n', encoding="utf-8")
            (sym_manifest_cache / "manifest.json").symlink_to(outside_manifest)
            out_sym_manifest = Path(tmp) / "out_sym_manifest"
            m_sym_manifest = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_sym_manifest,
                jobs=2,
                cache_dir=sym_manifest_cache,
            )
            self.assertEqual(m_sym_manifest, m_cold)
            self.assertEqual(
                outside_manifest.read_text(encoding="utf-8"),
                '{"sentinel": true}\n',
            )

            # 7. Negative control: FIFO in cache_dir must fail closed via
            # O_NONBLOCK without blocking and trigger a rebuild.
            if hasattr(os, "mkfifo"):
                lean_calls.unlink(missing_ok=True)
                fifo_cache = Path(tmp) / "fifo_cache"
                shutil.copytree(clean_cache, fifo_cache)
                tb_olean = fifo_cache / "TrustedBoundary.olean"
                tb_olean.unlink()
                os.mkfifo(tb_olean)
                out_fifo = Path(tmp) / "out_fifo"
                m_fifo = prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=out_fifo,
                    jobs=2,
                    cache_dir=fifo_cache,
                )
                self.assertTrue(lean_calls.exists(), "FIFO cache entry must force rebuild")
                self.assertEqual(m_fifo, m_cold)
                self.assertTrue(stat.S_ISFIFO(os.lstat(tb_olean).st_mode))

            # 8. Negative control: --cache-dir overlapping anneal_root is
            # rejected lexically and via symlinks.
            in_checkout_cache = root / ".olean-cache"
            in_checkout_cache.mkdir()
            with self.assertRaisesRegex(ValueError, "must not overlap anneal root"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=Path(tmp) / "out_overlap_direct",
                    jobs=2,
                    cache_dir=in_checkout_cache,
                )
            symlink_to_checkout = Path(tmp) / "link_into_checkout"
            symlink_to_checkout.symlink_to(in_checkout_cache, target_is_directory=True)
            with self.assertRaisesRegex(ValueError, "must not overlap anneal root"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=Path(tmp) / "out_overlap_symlink",
                    jobs=2,
                    cache_dir=symlink_to_checkout,
                )

            # 8b. Even when --anneal-root is a disjoint staged copy (as in
            # pack_omnibus_archive.sh), repeatable --checkout-root rejects
            # overlap with any listed checkout/source root and CLI rejects "".
            real_checkout = Path(tmp) / "real_checkout"
            real_checkout_cache = real_checkout / ".olean-cache"
            real_checkout_cache.mkdir(parents=True)
            with self.assertRaisesRegex(ValueError, "must not overlap anneal root"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    checkout_roots=(Path(tmp) / "other_src", real_checkout),
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=Path(tmp) / "out_overlap_checkout_root",
                    jobs=2,
                    cache_dir=real_checkout_cache,
                )
            symlink_to_real_checkout = Path(tmp) / "link_to_real_checkout"
            symlink_to_real_checkout.symlink_to(
                real_checkout_cache, target_is_directory=True
            )
            with self.assertRaisesRegex(ValueError, "must not overlap anneal root"):
                prebuild_bundled_oleans.prebuild(
                    anneal_root=root,
                    checkout_roots=(real_checkout,),
                    lean_bin=fake_lean,
                    lean_exec=fake_lean,
                    lean_prefix=lean_prefix,
                    output_dir=Path(tmp) / "out_overlap_checkout_symlink",
                    jobs=2,
                    cache_dir=symlink_to_real_checkout,
                )
            empty_arg_proc = subprocess.run(
                [
                    sys.executable,
                    str(Path(prebuild_bundled_oleans.__file__)),
                    "--anneal-root",
                    str(root),
                    "--lean-bin",
                    str(fake_lean),
                    "--output-dir",
                    str(Path(tmp) / "out_empty_checkout"),
                    "--cache-dir",
                    str(clean_cache),
                    "--checkout-root",
                    "",
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(empty_arg_proc.returncode, 2)
            self.assertIn("--checkout-root must be non-empty", empty_arg_proc.stderr)
            empty_cache_proc = subprocess.run(
                [
                    sys.executable,
                    str(Path(prebuild_bundled_oleans.__file__)),
                    "--anneal-root",
                    str(root),
                    "--lean-bin",
                    str(fake_lean),
                    "--output-dir",
                    str(Path(tmp) / "out_empty_cache"),
                    "--cache-dir",
                    "",
                ],
                capture_output=True,
                text=True,
            )
            self.assertEqual(empty_cache_proc.returncode, 2)
            self.assertIn("--cache-dir must be non-empty", empty_cache_proc.stderr)

            # 9. Negative control: changing a bundled module's .lean source
            # between cold and warm runs must invalidate cache restore via
            # source_sha256 and force a rebuild.
            lean_calls.unlink(missing_ok=True)
            src_drift_cache = Path(tmp) / "src_drift_cache"
            shutil.copytree(clean_cache, src_drift_cache)
            mir_ast = root / "trusted/lean/Trusted/MirAst.lean"
            mir_ast.write_text(
                mir_ast.read_text(encoding="utf-8") + "-- source-drift\n",
                encoding="utf-8",
            )
            out_src_drift = Path(tmp) / "out_src_drift"
            m_src_drift = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_src_drift,
                jobs=2,
                cache_dir=src_drift_cache,
            )
            self.assertTrue(
                lean_calls.exists(), "bundled module source edit must force rebuild"
            )
            self.assertNotEqual(m_src_drift, m_cold)

            # 10. Negative control: editing the --lean-exec wrapper script while
            # lean_bin and all sources stay identical must invalidate cache
            # restore via lean-exec.sha256 and force a rebuild, and a symlinked
            # lean-exec.sha256 must fail closed without overwriting its target.
            mir_ast.write_text(
                "module\nprelude\npublic import Init.Core\n", encoding="utf-8"
            )
            lean_calls.unlink(missing_ok=True)
            wrapper_v2 = Path(tmp) / "fake_lean_wrapper_v2"
            wrapper_v2.write_text(
                fake_lean.read_text(encoding="utf-8") + "# wrapper-edit\n",
                encoding="utf-8",
            )
            wrapper_v2.chmod(0o755)
            exec_drift_cache = Path(tmp) / "exec_drift_cache"
            shutil.copytree(clean_cache, exec_drift_cache)
            out_exec_drift = Path(tmp) / "out_exec_drift"
            m_exec_drift = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=wrapper_v2,
                lean_prefix=lean_prefix,
                output_dir=out_exec_drift,
                jobs=2,
                cache_dir=exec_drift_cache,
            )
            self.assertTrue(
                lean_calls.exists(), "--lean-exec wrapper edit must force rebuild"
            )
            self.assertEqual(m_exec_drift, m_cold)
            self.assertFalse((out_exec_drift / "lean-exec.sha256").exists())

            lean_calls.unlink(missing_ok=True)
            sym_exec_cache = Path(tmp) / "sym_exec_cache"
            shutil.copytree(clean_cache, sym_exec_cache)
            outside_exec_sha = Path(tmp) / "outside_exec.sha256"
            outside_exec_sha.write_text("sentinel\n", encoding="utf-8")
            (sym_exec_cache / "lean-exec.sha256").unlink()
            (sym_exec_cache / "lean-exec.sha256").symlink_to(outside_exec_sha)
            out_sym_exec = Path(tmp) / "out_sym_exec"
            m_sym_exec = prebuild_bundled_oleans.prebuild(
                anneal_root=root,
                lean_bin=fake_lean,
                lean_exec=fake_lean,
                lean_prefix=lean_prefix,
                output_dir=out_sym_exec,
                jobs=2,
                cache_dir=sym_exec_cache,
            )
            self.assertTrue(
                lean_calls.exists(), "symlinked lean-exec.sha256 must force rebuild"
            )
            self.assertEqual(m_sym_exec, m_cold)
            self.assertEqual(
                outside_exec_sha.read_text(encoding="utf-8"), "sentinel\n"
            )


if __name__ == "__main__":
    unittest.main()
