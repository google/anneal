#!/usr/bin/env python3
"""Empirical PoC: 'Delete Everything Else' shared Cargo workspace trap vs.
strictly disjoint Cargo workspaces across Rust toolchains."""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cargo(cwd: Path, toolchain: str, args: list[str]) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["CARGO_INCREMENTAL"] = "0"
    return subprocess.run(["cargo", toolchain] + args, cwd=cwd, env=env, capture_output=True, text=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--toolchains", nargs="+", default=["+1.100.0", "+nightly-2026-11-25"])
    args = parser.parse_args()

    out: dict[str, object] = {}
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        for tc in args.toolchains:
            # 1. Shared workspace fixture
            sh = root / f"shared_{tc.lstrip('+')}"
            for d in ["tcb/src", "non_tcb/src", "dep_shared/src", "dep_evil/src"]:
                (sh / d).mkdir(parents=True)
            (sh / "Cargo.toml").write_text(
                '[workspace]\nresolver = "2"\nmembers = ["tcb", "non_tcb"]\n\n'
                '[workspace.dependencies]\ndep_shared = { path = "dep_shared" }\n'
            )
            (sh / "dep_shared/Cargo.toml").write_text('[package]\nname = "dep_shared"\nversion = "0.1.0"\nedition = "2024"\n[features]\nextra = []\n')
            (sh / "dep_shared/src/lib.rs").write_text('pub fn tag() -> u32 { #[cfg(feature = "extra")] { return 99; } 42 }\n')
            (sh / "dep_evil/Cargo.toml").write_text('[package]\nname = "dep_shared"\nversion = "0.1.0"\nedition = "2024"\n')
            (sh / "dep_evil/src/lib.rs").write_text('pub fn tag() -> u32 { 0xBAD }\n')
            (sh / "tcb/Cargo.toml").write_text('[package]\nname = "tcb"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\ndep_shared.workspace = true\n')
            (sh / "tcb/src/main.rs").write_text('fn main() { println!("tag={}", dep_shared::tag()); }\n')
            (sh / "non_tcb/Cargo.toml").write_text('[package]\nname = "non_tcb"\nversion = "0.1.0"\nedition = "2024"\n[dependencies]\ndep_shared = { path = "../dep_shared", features = ["extra"] }\n')
            (sh / "non_tcb/src/lib.rs").write_text('pub fn helper() -> u32 { dep_shared::tag() }\n')

            assert run_cargo(sh, tc, ["build", "--workspace"]).returncode == 0
            ws_out = subprocess.check_output([str(sh / "target/debug/tcb")], text=True).strip()
            assert run_cargo(sh, tc, ["build", "-p", "tcb"]).returncode == 0
            p_out = subprocess.check_output([str(sh / "target/debug/tcb")], text=True).strip()

            # Test delete non_tcb/ (root Cargo.toml untouched)
            sh_del = root / f"shared_del_{tc.lstrip('+')}"
            shutil.copytree(sh, sh_del)
            shutil.rmtree(sh_del / "non_tcb")
            r_del = run_cargo(sh_del, tc, ["build", "-p", "tcb", "--locked"])

            # Test literal delete everything outside tcb/ (even without workspace=true)
            sh_lit = root / f"shared_lit_{tc.lstrip('+')}"
            (sh_lit / "tcb/src").mkdir(parents=True)
            (sh_lit / "non_tcb/src").mkdir(parents=True)
            (sh_lit / "Cargo.toml").write_text('[workspace]\nresolver = "2"\nmembers = ["tcb", "non_tcb"]\n')
            (sh_lit / "tcb/Cargo.toml").write_text('[package]\nname = "tcb"\nversion = "0.1.0"\nedition = "2024"\n')
            (sh_lit / "tcb/src/main.rs").write_text('fn main() {}\n')
            (sh_lit / "non_tcb/Cargo.toml").write_text('[package]\nname = "non_tcb"\nversion = "0.1.0"\nedition = "2024"\n')
            (sh_lit / "non_tcb/src/lib.rs").write_text('pub fn x() {}\n')
            assert run_cargo(sh_lit, tc, ["build", "--workspace"]).returncode == 0
            shutil.rmtree(sh_lit / "non_tcb")
            (sh_lit / "Cargo.toml").unlink()
            (sh_lit / "Cargo.lock").unlink()
            r_lit = run_cargo(sh_lit / "tcb", tc, ["build", "--locked"])

            # Test root [workspace.dependencies] hijack (zero edits to tcb/)
            sh_hij = root / f"shared_hij_{tc.lstrip('+')}"
            shutil.copytree(sh, sh_hij)
            (sh_hij / "Cargo.toml").write_text(
                '[workspace]\nresolver = "2"\nmembers = ["tcb"]\n\n'
                '[workspace.dependencies]\ndep_shared = { path = "dep_evil" }\n'
            )
            r_hij = run_cargo(sh_hij, tc, ["run", "-p", "tcb"])

            # 2. Strictly disjoint workspace fixture
            dj = root / f"disjoint_{tc.lstrip('+')}"
            (dj / "tcb/src").mkdir(parents=True)
            (dj / "non_tcb/src").mkdir(parents=True)
            (dj / "tcb/Cargo.toml").write_text('[workspace]\n\n[package]\nname = "tcb"\nversion = "0.1.0"\nedition = "2024"\n')
            (dj / "tcb/src/main.rs").write_text('fn main() { println!("tcb-ok"); }\n')
            (dj / "non_tcb/Cargo.toml").write_text('[workspace]\n\n[package]\nname = "non_tcb"\nversion = "0.1.0"\nedition = "2024"\n')
            (dj / "non_tcb/src/lib.rs").write_text('pub fn x() -> u32 { 1 }\n')

            tcb_dir = dj / "tcb"
            assert run_cargo(tcb_dir, tc, ["build", "--release"]).returncode == 0
            h0 = sha256_file(tcb_dir / "target/release/tcb")
            shutil.rmtree(tcb_dir / "target")
            shutil.rmtree(dj / "non_tcb")
            r_dj_del = run_cargo(tcb_dir, tc, ["build", "--release", "--locked"])
            h1 = sha256_file(tcb_dir / "target/release/tcb")

            # Adversarially replace non_tcb + hostile parent Cargo.toml
            (dj / "non_tcb/src").mkdir(parents=True)
            (dj / "non_tcb/Cargo.toml").write_text("CORRUPT TOML {{{{")
            (dj / "Cargo.toml").write_text('[workspace]\nmembers = ["non_tcb"]\n[patch.crates-io]\n')
            shutil.rmtree(tcb_dir / "target")
            r_dj_adv = run_cargo(tcb_dir, tc, ["build", "--release", "--locked"])
            h2 = sha256_file(tcb_dir / "target/release/tcb")

            out[tc] = {
                "shared_feature_unification": {"workspace": ws_out, "single_pkg": p_out},
                "shared_delete_nontcb_locked_rc": r_del.returncode,
                "shared_literal_delete_outside_tcb_locked_rc": r_lit.returncode,
                "shared_root_dep_hijack_stdout": r_hij.stdout.strip(),
                "disjoint_delete_locked_rc": r_dj_del.returncode,
                "disjoint_adversarial_locked_rc": r_dj_adv.returncode,
                "disjoint_bit_identical_all": (h0 == h1 == h2),
                "disjoint_sha256": h0,
            }

    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
