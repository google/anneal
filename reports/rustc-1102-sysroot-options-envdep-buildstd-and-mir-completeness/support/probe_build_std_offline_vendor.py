#!/usr/bin/env python3
"""Standalone probe reproducing and solving the offline `-Z build-std=core` vendoring collision.

Requires a nightly rustc/cargo toolchain with `rust-src` installed.
Creates a minimal `#![no_std]` crate in a temporary directory with an isolated empty
`CARGO_HOME` to prove:
  1. Pointing `[source.crates-io]` to a user-only `vendor/` directory breaks
     `cargo check --offline --locked -Z build-std=core` on `rustc-literal-escaper`.
  2. Merging `rust-src/library/vendor/` with the user's `vendor/` directory into a
     single directory source makes offline `--locked -Z build-std=core` succeed with
     `-Z always-encode-mir -Z mir-preserve-ub=yes -Z mir-opt-level=0`.
"""

from __future__ import annotations

import os
import pathlib
import subprocess
import tempfile


def main() -> int:
    sysroot = pathlib.Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
    rust_src_vendor = sysroot / "lib/rustlib/src/rust/library/vendor"
    if not rust_src_vendor.is_dir():
        raise SystemExit(f"rust-src vendor dir missing: {rust_src_vendor}")

    with tempfile.TemporaryDirectory(prefix="buildstd_vendor_probe_") as td:
        work = pathlib.Path(td)
        ws = work / "ws"
        (ws / "src").mkdir(parents=True)
        (ws / "vendor").mkdir()
        (ws / ".cargo").mkdir()
        (ws / "Cargo.toml").write_text(
            '[package]\nname = "nostd_probe"\nversion = "0.1.0"\nedition = "2024"\n'
        )
        (ws / "src/lib.rs").write_text("#![no_std]\npub fn add(a: u32, b: u32) -> u32 { a.wrapping_add(b) }\n")

        subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=ws, check=True)

        empty_cargo_home = work / "empty_cargo_home"
        empty_cargo_home.mkdir()
        env = os.environ.copy()
        env["CARGO_HOME"] = str(empty_cargo_home)
        env["RUSTFLAGS"] = "-Z always-encode-mir -Z mir-preserve-ub=yes -Z mir-opt-level=0"

        # 1. Collision: user-only vendor/
        (ws / ".cargo/config.toml").write_text(
            '[source.crates-io]\nreplace-with = "vendored-sources"\n\n'
            '[source.vendored-sources]\ndirectory = "vendor"\n'
        )
        p_fail = subprocess.run(
            ["cargo", "check", "--target", "thumbv7m-none-eabi", "-Z", "build-std=core",
             "--offline", "--locked", "--target-dir", str(work / "t_fail")],
            cwd=ws, env=env, capture_output=True, text=True,
        )
        print(f"[collision] exit={p_fail.returncode}")
        for line in p_fail.stderr.splitlines():
            if "error:" in line or "location searched:" in line or "required by package" in line:
                print(f"  {line}")
        assert p_fail.returncode != 0, "expected vendoring collision failure"

        # 2. Solution: unified merged vendor directory (rust-src/library/vendor + user vendor)
        merged = work / "merged_vendor"
        merged.mkdir()
        for entry in sorted(rust_src_vendor.iterdir()):
            os.symlink(entry, merged / entry.name)
        (ws / ".cargo/config.toml").write_text(
            '[source.crates-io]\nreplace-with = "vendored-sources"\n\n'
            f'[source.vendored-sources]\ndirectory = "{merged}"\n'
        )
        p_ok = subprocess.run(
            ["cargo", "check", "-vv", "--target", "thumbv7m-none-eabi", "-Z", "build-std=core",
             "--offline", "--locked", "--target-dir", str(work / "t_ok")],
            cwd=ws, env=env, capture_output=True, text=True,
        )
        print(f"[solved] exit={p_ok.returncode}")
        assert p_ok.returncode == 0, p_ok.stderr
        for line in p_ok.stderr.splitlines():
            if "Running `" in line and "--crate-name" in line:
                print("  RUSTC:", line.split("rustc ", 1)[-1][:260])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
