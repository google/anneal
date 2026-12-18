#!/usr/bin/env python3
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Programmatically generate genuine Lean 4 NDJSON 3.1.0 2-kernel quorum and
Stage-1 structural-binding fixtures for `anneal.rs` using `lean` + `leanexport`.

Produces the directory layout consumed by `gen_site_assets.py --ndjson-dir`:
  - `track_b/bitmask_clean.ndjson.gz` (clean proof: both con-ron & nanoda pass)
  - `track_b/a1_sorryax.ndjson.gz` (`sorryAx` attack: both kernels reject)
  - `track_b/h1m_propext_spoof_min.ndjson.gz` (spoofed `axiom propext : False`:
    nanoda passes by name alone; con-ron rejects axiom shape mismatch)
  - `anchors/init_primitives_cone.ndjson.gz`
  - `anchors/zc03_sysroot_pins.ndjson.gz`
  - `zc03/expected_cone.ndjson.gz`
  - `zc03/meta.json.gz`
  - `zc03/proof_full.ndjson.gz` (Stage-1 + both kernels pass)
  - `zc03/attack_stmt_swap_proof_full.ndjson.gz` (both kernels pass; Stage-1
    structural claim binding rejects the swapped theorem statement)
"""

from __future__ import annotations

import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

PINNED_INIT_PRIMITIVES: tuple[str, ...] = (
    "Nat", "Nat.zero", "Nat.succ", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow",
    "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor",
    "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "String", "String.mk",
    "String.ofList", "Char", "Char.ofNat", "List", "List.nil", "List.cons",
    "Bool", "Bool.true", "Bool.false", "Eq", "Eq.refl", "Quot", "Quot.mk",
    "Quot.lift", "Quot.ind", "eagerReduce", "optParam", "autoParam",
    "semiOutParam", "outParam",
)
STANDARD_AXIOMS: tuple[str, ...] = ("Classical.choice", "Quot.sound", "propext")
SYSTEM_PLATFORM_DECLS: tuple[str, ...] = (
    "System.Platform.numBits",
    "System.Platform.getNumBits",
    "System.Platform.numBits_eq",
)


def write_gz(dest: Path, raw: bytes) -> None:
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_bytes(gzip.compress(raw, compresslevel=9, mtime=0))


def find_lean_tc(explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit.resolve()
    home_tc = Path.home() / ".elan/toolchains/leanprover--lean4---v4.35.0"
    if (home_tc / "bin/leanexport").is_file():
        return home_tc
    lean_bin = shutil.which("leanexport")
    if lean_bin:
        return Path(lean_bin).resolve().parents[1]
    raise SystemExit(
        "Cannot locate Lean 4 v4.35.0 toolchain containing `leanexport`; "
        "pass --lean-toolchain-dir or install leanprover/lean4:v4.35.0 via elan."
    )


def extract_declared_const_names(ndjson_bytes: bytes) -> set[str]:
    names_tbl: dict[int, str] = {0: ""}
    consts: set[str] = set()
    for line in ndjson_bytes.decode("utf-8").splitlines()[1:]:
        if not line:
            continue
        obj = json.loads(line)
        if "in" in obj:
            nid = obj["in"]
            if "str" in obj:
                pre = names_tbl.get(obj["str"]["pre"], "")
                s = obj["str"]["str"]
                names_tbl[nid] = f"{pre}.{s}" if pre else s
            elif "num" in obj:
                pre = names_tbl.get(obj["num"]["pre"], "")
                n = obj["num"]["i"]
                names_tbl[nid] = f"{pre}.{n}" if pre else str(n)
        else:
            for k in ("axiom", "def", "thm", "opaque", "quot", "ctor", "rec"):
                if k in obj and "name" in obj[k]:
                    nm = names_tbl.get(obj[k]["name"], "")
                    if nm:
                        consts.add(nm)
            if "inductive" in obj:
                for sub in ("types", "ctors", "recs"):
                    for item in obj["inductive"].get(sub, []):
                        nm = names_tbl.get(item.get("name"), "")
                        if nm:
                            consts.add(nm)
    return consts


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n", 1)[0])
    parser.add_argument("--out-dir", type=Path, required=True,
                        help="Output directory receiving anchors/, track_b/, and zc03/")
    parser.add_argument("--lean-toolchain-dir", type=Path, default=None,
                        help="Path to leanprover/lean4:v4.35.0 toolchain root")
    args = parser.parse_args(argv)

    tc = find_lean_tc(args.lean_toolchain_dir)
    lean = str(tc / "bin/lean")
    leanexport = str(tc / "bin/leanexport")
    sysroot_lib = str(tc / "lib/lean")
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="anneal-ndjson-gen-") as td:
        work = Path(td)
        env = dict(os.environ, LEAN_PATH=f"{work}:{sysroot_lib}")

        def compile_mod(mod_name: str, src: str) -> None:
            rel = mod_name.replace(".", "/")
            lf = work / f"{rel}.lean"
            of = work / f"{rel}.olean"
            lf.parent.mkdir(parents=True, exist_ok=True)
            lf.write_text(src, encoding="utf-8")
            subprocess.run(
                [lean, "-R", str(work), "-o", str(of), str(lf)],
                check=True, env=env,
            )

        def export_decls(modules: list[str], decls: list[str]) -> bytes:
            res = subprocess.run(
                [leanexport, *modules, "--", *decls],
                check=True, env=env, capture_output=True,
            )
            return res.stdout

        # 1. Track B standalone 2-kernel quorum fixtures
        compile_mod(
            "BitmaskClean",
            "prelude\nimport Init.Prelude\n"
            "def BitmaskSpec : Prop := ∀ n : Nat, Eq n n\n"
            "theorem bitmask_clean : BitmaskSpec := fun n => Eq.refl n\n",
        )
        write_gz(
            out_dir / "track_b/bitmask_clean.ndjson.gz",
            export_decls(["BitmaskClean"], ["bitmask_clean"]),
        )

        compile_mod(
            "SorryAx",
            "prelude\nimport Init.Prelude\n"
            "theorem a1_sorryax : False := sorryAx False false\n",
        )
        write_gz(
            out_dir / "track_b/a1_sorryax.ndjson.gz",
            export_decls(["SorryAx"], ["a1_sorryax"]),
        )

        compile_mod(
            "SpoofPropext",
            "prelude\ninductive False : Prop\n"
            "axiom propext : False\n"
            "theorem spoof : False := propext\n",
        )
        write_gz(
            out_dir / "track_b/h1m_propext_spoof_min.ndjson.gz",
            export_decls(["SpoofPropext"], ["spoof"]),
        )

        # 2. Clean sysroot init_primitives_cone anchor
        init_modules = [
            "Init.Prelude",
            "Init.Core",
            "Init.Data.Nat.Gcd",
            "Init.Data.Nat.Bitwise.Basic",
            "Init.System.Platform",
            "Init.Data.String.Basic",
        ]
        all_init_decls = list(PINNED_INIT_PRIMITIVES) + list(STANDARD_AXIOMS) + list(SYSTEM_PLATFORM_DECLS)
        init_cone = export_decls(init_modules, all_init_decls)
        write_gz(out_dir / "anchors/init_primitives_cone.ndjson.gz", init_cone)

        # 3. Stage-1 structural-binding challenge (`zc03`: clean vs statement-swap attack)
        compile_mod(
            "Trusted.MirSemantics",
            "prelude\nimport Init.Prelude\n"
            "namespace Trusted.MirSemantics\n"
            "structure Crate where\n  prog : Nat\n  spec : Nat\n"
            "def UnitTheorem (_c : Crate) : Prop := ∀ n : Nat, Eq n n\n"
            "end Trusted.MirSemantics\n",
        )
        compile_mod(
            "Captured",
            "prelude\nimport Init.Prelude\n"
            "namespace Captured\n"
            "def program : Nat := Nat.zero\n"
            "end Captured\n",
        )
        compile_mod(
            "Spec",
            "prelude\nimport Init.Prelude\n"
            "namespace Spec\n"
            "def specs : Nat := Nat.zero\n"
            "end Spec\n",
        )
        compile_mod(
            "Expected",
            "prelude\nimport Init.Prelude\nimport Trusted.MirSemantics\nimport Captured\nimport Spec\n"
            "namespace Expected\n"
            "def claim : Prop := Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\n"
            "end Expected\n",
        )
        compile_mod(
            "ProofClean",
            "prelude\nimport Init.Prelude\nimport Expected\n"
            "namespace Proof\n"
            "theorem verify : Expected.claim := fun n => Eq.refl n\n"
            "end Proof\n",
        )
        compile_mod(
            "ProofSwap",
            "prelude\nimport Init.Prelude\nimport Expected\n"
            "namespace Proof\n"
            "theorem verify : True := True.intro\n"
            "end Proof\n",
        )

        expected_cone = export_decls(["Expected"], ["Expected.claim"])
        proof_clean = export_decls(["ProofClean"], ["Proof.verify", "Expected.claim"])
        proof_swap = export_decls(["ProofSwap"], ["Proof.verify", "Expected.claim"])
        zc03_pins = export_decls(init_modules, all_init_decls + ["True", "True.intro"])

        sysroot_map = {
            nm: "Init.Prelude"
            for nm in sorted(extract_declared_const_names(zc03_pins))
        }
        meta = {
            "theorem_name": "Proof.verify",
            "expected_module": "Expected",
            "expected_declaration": "Expected.claim",
            "canonical_root": "Trusted.MirSemantics.UnitTheorem",
            "subject_declaration": "Captured.program",
            "specification_declaration": "Spec.specs",
            "forbidden_expected_roots": ["Anneal", "Proof"],
            "forbidden_expected_modules": ["Proof"],
            "sysroot_consts": sysroot_map,
            "target_origins": {
                "Trusted.MirSemantics.UnitTheorem": {
                    "module": "Trusted.MirSemantics", "role": "model", "paired_unsafe_rec": False,
                },
                "Trusted.MirSemantics.Crate": {
                    "module": "Trusted.MirSemantics", "role": "model", "paired_unsafe_rec": False,
                },
                "Trusted.MirSemantics.Crate.mk": {
                    "module": "Trusted.MirSemantics", "role": "model", "paired_unsafe_rec": False,
                },
                "Trusted.MirSemantics.Crate.rec": {
                    "module": "Trusted.MirSemantics", "role": "model", "paired_unsafe_rec": False,
                },
                "Captured.program": {
                    "module": "Captured", "role": "capture", "paired_unsafe_rec": False,
                },
                "Spec.specs": {
                    "module": "Spec", "role": "specification", "paired_unsafe_rec": False,
                },
                "Expected.claim": {
                    "module": "Expected", "role": "expected", "paired_unsafe_rec": False,
                },
            },
            "target_compiler_overrides": [],
        }

        write_gz(out_dir / "anchors/zc03_sysroot_pins.ndjson.gz", zc03_pins)
        write_gz(out_dir / "zc03/expected_cone.ndjson.gz", expected_cone)
        write_gz(out_dir / "zc03/meta.json.gz", (json.dumps(meta, indent=2) + "\n").encode("utf-8"))
        write_gz(out_dir / "zc03/proof_full.ndjson.gz", proof_clean)
        write_gz(out_dir / "zc03/attack_stmt_swap_proof_full.ndjson.gz", proof_swap)

    print(f"[ndjson] generated fixtures in {out_dir}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
