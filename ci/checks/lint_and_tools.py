#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Stage-2 `lint-and-tools` driver: scoped rustfmt, non-rustc_private clippy, wasm32, tools/*, and static lints."""

from __future__ import annotations

import argparse
import os
import pathlib
import sys
import tomllib

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _common  # noqa: E402
import _lint_helpers  # noqa: E402


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run lint-and-tools verification check.")
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--vendor-dir", type=pathlib.Path, default=_common.CANONICAL_VENDOR_DIR)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/lint"))
    ap.add_argument("--lean-bin", type=pathlib.Path, default=_common.DEFAULT_LEAN_BIN)
    ap.add_argument("--jobs", type=int, default=16)
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def read_rustfmt_nightly(work_dir: pathlib.Path) -> str:
    for rel in ("ci/pins/rustfmt-nightly.toml", "manifest/pins/rustfmt-nightly.toml"):
        pin = work_dir / rel
        if pin.is_file():
            data = tomllib.loads(pin.read_text(encoding="utf-8"))
            return str(data["nightly"])
    return "nightly-2026-05-31"


def discover_excluded_crates(work_dir: pathlib.Path) -> list[str]:
    """Auto-discover non-experimental standalone crates from root `[workspace].exclude`."""
    cargo_toml = work_dir / "Cargo.toml"
    if not cargo_toml.is_file():
        return []
    data = tomllib.loads(cargo_toml.read_text(encoding="utf-8"))
    excluded = data.get("workspace", {}).get("exclude", [])
    crates: list[str] = []
    for entry in excluded:
        norm = str(entry).strip().rstrip("/")
        if not norm or norm == "experimental" or norm.startswith("experimental/"):
            continue
        crates.append(norm)
    return sorted(crates)


def _build_rustfmt_steps(work: pathlib.Path, rustfmt_tc: str, excluded: list[str]) -> list[_lint_helpers.Step]:
    """Scope rustfmt strictly to `tools/*` and `crates/exocrate` (NEVER root workspace)."""
    steps: list[_lint_helpers.Step] = []
    for crate_rel in excluded:
        if not (crate_rel.startswith("tools/") or crate_rel == "crates/exocrate"):
            continue
        if crate_rel == "tools/anneal-stage-elab":
            steps.append((
                "rustfmt-tools-anneal-stage-elab",
                [
                    "bash", "-euo", "pipefail", "-c",
                    f'rustfmt +{rustfmt_tc} --edition 2024 --check "{work / crate_rel}"/src/*.rs',
                ],
                work,
                None,
            ))
        else:
            mf = work / crate_rel / "Cargo.toml"
            extra_fmt = ["--all"] if mf.is_file() and "[workspace]" in mf.read_text(encoding="utf-8") and "[package]" not in mf.read_text(encoding="utf-8") else []
            steps.append((
                f"rustfmt-{crate_rel}",
                ["cargo", f"+{rustfmt_tc}", "fmt", *extra_fmt, "--manifest-path", str(mf), "--", "--check"],
                work,
                None,
            ))
    return steps


def _build_standalone_crate_steps(
    work: pathlib.Path, excluded: list[str], offline: list[str], jobs: str, base_env: dict[str, str], lean_bin: pathlib.Path, scratch_dir: pathlib.Path,
) -> list[_lint_helpers.Step]:
    steps: list[_lint_helpers.Step] = []
    offline_str = " ".join(f"'{a}'" for a in offline)
    for crate_rel in excluded:
        manifest_path = str(work / crate_rel / "Cargo.toml")
        crate_env = dict(base_env)
        if crate_rel == "crates/exocrate":
            crate_env["RUSTFLAGS"] = "-Dwarnings"
            exo_copy = scratch_dir / "exocrate-work"
            copy_cmd = f'rm -rf "{exo_copy}" && cp -a "{work}/crates/exocrate" "{exo_copy}" && chmod -R u+w "{exo_copy}"'
            steps.append((
                f"standalone-test-{crate_rel}",
                ["bash", "-euo", "pipefail", "-c", f'{copy_cmd} && cargo test --locked --all-targets --manifest-path "{exo_copy}/Cargo.toml" -j {jobs} {offline_str}'],
                work,
                crate_env,
            ))
        else:
            if crate_rel == "tools/anneal-stage-elab":
                crate_env["ANNEAL_REQUIRE_LEAN"] = "1"
                crate_env["ANNEAL_LEAN"] = str(lean_bin)
            steps.append((
                f"standalone-test-{crate_rel}",
                ["cargo", "test", "--locked", "--all-targets", "--manifest-path", manifest_path, "-j", jobs, *offline],
                work,
                crate_env,
            ))
        steps.append((
            f"standalone-clippy-{crate_rel}",
            ["cargo", "clippy", "--locked", "--all-targets", "--manifest-path", manifest_path, "-j", jobs, *offline, "--", "-D", "warnings"],
            work,
            crate_env,
        ))
        if crate_rel == "crates/exocrate":
            exo_copy = scratch_dir / "exocrate-work"
            steps.append((
                "standalone-doc-crates/exocrate",
                ["cargo", "test", "--locked", "--doc", "--manifest-path", str(exo_copy / "Cargo.toml"), "-j", jobs, *offline],
                work,
                crate_env,
            ))
        elif crate_rel == "tools/anneal-spec":
            steps.extend([
                (
                    "anneal-spec-feature-clippy",
                    ["cargo", "clippy", "--locked", "-p", "anneal", "--features", "spec", "--all-targets", "--manifest-path", manifest_path, "-j", jobs, *offline, "--", "-D", "warnings"],
                    work,
                    crate_env,
                ),
                (
                    "anneal-spec-feature-test",
                    ["cargo", "test", "--locked", "-p", "anneal", "--features", "spec", "--manifest-path", manifest_path, "-j", jobs, *offline],
                    work,
                    crate_env,
                ),
                (
                    "anneal-spec-golden-check",
                    ["cargo", "test", "--locked", "--manifest-path", manifest_path, "golden", "-j", jobs, *offline],
                    work,
                    crate_env,
                ),
            ])
    return steps


def build_steps(args: argparse.Namespace) -> list[_lint_helpers.Step]:
    work = args.work_dir
    rustfmt_tc = read_rustfmt_nightly(work)
    jobs = str(max(1, min(args.jobs, os.cpu_count() or 1)))
    offline = _common.cargo_offline_args(args.vendor_dir)
    base_env = {
        "CARGO_TARGET_DIR": str(args.scratch_dir / "target"),
        "CARGO_HOME": str(args.scratch_dir / "cargo-home"),
        "CARGO_NET_OFFLINE": "true",
        "HOME": str(args.scratch_dir / "home"),
        "XDG_CACHE_HOME": str(args.scratch_dir / "xdg-cache"),
    }
    excluded = discover_excluded_crates(work)

    steps: list[_lint_helpers.Step] = []
    steps.extend(_build_rustfmt_steps(work, rustfmt_tc, excluded))
    steps.extend(_lint_helpers.build_shell_and_workflow_steps(work, jobs))
    steps.extend(_lint_helpers.build_static_security_and_site_steps(work, args.scratch_dir))
    steps.extend([
        ("clippy-cargo-anneal-no-default", ["cargo", "clippy", "--locked", "-p", "cargo-anneal", "--no-default-features", "--lib", "--bins", "-j", jobs, *offline, "--", "-A", "clippy::type_complexity", "-D", "warnings"], work, base_env),
        ("clippy-cargo-anneal-tests-no-default", ["cargo", "clippy", "--locked", "-p", "cargo-anneal-tests", "--no-default-features", "--test", "cli", "--test", "inspect", "-j", jobs, *offline, "--", "-A", "clippy::type_complexity", "-D", "warnings"], work, base_env),
        ("wasm32-cargo-anneal", ["cargo", "check", "--locked", "--target", "wasm32-unknown-unknown", "--lib", "-p", "cargo-anneal", "--no-default-features", "-j", jobs, *offline], work, base_env),
        ("wasm32-anneal-corpus-scan", ["cargo", "check", "--locked", "--target", "wasm32-unknown-unknown", "--lib", "--manifest-path", str(work / "tools/anneal-corpus-scan/Cargo.toml"), "-j", jobs, *offline], work, base_env),
        ("wasm32-anneal-mir-eval", ["cargo", "check", "--locked", "--target", "wasm32-unknown-unknown", "--lib", "--manifest-path", str(work / "tools/anneal-mir-eval/Cargo.toml"), "-j", jobs, *offline], work, base_env),
    ])
    steps.extend(_build_standalone_crate_steps(work, excluded, offline, jobs, base_env, args.lean_bin, args.scratch_dir))
    return steps


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if not args.dry_run:
        for d in (args.scratch_dir, args.scratch_dir / "home", args.scratch_dir / "xdg-cache"):
            d.mkdir(parents=True, exist_ok=True)
        _common.prepare_offline_cargo_home(args.scratch_dir / "cargo-home", args.vendor_dir)
    return _common.run_steps("lint-and-tools", build_steps(args), dry_run=args.dry_run, meta_path=args.meta_out)

if __name__ == "__main__":
    raise SystemExit(main())
