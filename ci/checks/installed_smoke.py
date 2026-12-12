#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Installed-binary smoke driver: full omnibus `.tar.zst`, `setup --local-archive`, probes, `installed_smoke`, `cargo package`."""

from __future__ import annotations

import argparse
import os
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import _bundle_stage  # noqa: E402
import _common  # noqa: E402


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    ap = argparse.ArgumentParser(description="Run omnibus archive + installed cargo-anneal smoke checks.")
    ap.add_argument("--work-dir", type=pathlib.Path, default=_common.CANONICAL_WORK)
    ap.add_argument("--bundle-dir", type=pathlib.Path, default=_common.CANONICAL_BUNDLE_DIR)
    ap.add_argument("--vendor-dir", type=pathlib.Path, default=_common.CANONICAL_VENDOR_DIR)
    ap.add_argument("--target-dir", type=pathlib.Path, default=_common.CANONICAL_TARGET_DIR)
    ap.add_argument("--scratch-dir", type=pathlib.Path, default=pathlib.Path("/scratch/installed-smoke"))
    ap.add_argument("--lean-bin", type=pathlib.Path, default=_common.DEFAULT_LEAN_BIN)
    ap.add_argument("--zerocopy-root", type=pathlib.Path, default=pathlib.Path("/opt/zerocopy-dogfood/zerocopy"))
    ap.add_argument("--meta-out", type=pathlib.Path, default=None)
    ap.add_argument("--dry-run", action="store_true")
    return ap.parse_args(argv)


def build_steps(args: argparse.Namespace) -> list[tuple[str, list[str], pathlib.Path | None, dict[str, str] | None]]:
    work, scratch = args.work_dir, args.scratch_dir
    archive = scratch / "anneal-omnibus.tar.zst"
    xdg_cache = scratch / "xdg-cache"
    bundle_env = scratch / "bundle.env"
    diag_dir = scratch / "diag"
    smoke_target = scratch / "smoke-target"
    cargo_anneal = args.bundle_dir / "anneal-ws-nextest-archive-v1/cargo-anneal"
    capture_bin = args.bundle_dir / "anneal-rustc-capture-v1/anneal-rustc-capture"
    oleans_archive = args.bundle_dir / "anneal-bundled-oleans-v1/bundled-oleans.tar.zst"
    lean_root = args.lean_bin.parent.parent
    jobs = str(min(16, max(1, os.cpu_count() or 1)))
    opt_str = " ".join(f"'{a}'" for a in _bundle_stage.FULL_OPT_ARGS)
    offline_str = " ".join(f"'{a}'" for a in _common.cargo_offline_args(args.vendor_dir))

    runtime_env = _common.test_runtime_env(
        args.bundle_dir, args.target_dir, scratch, lean_bin=args.lean_bin, zerocopy_root=args.zerocopy_root,
    )
    sysroot = runtime_env["ANNEAL_SYSROOT"]
    env = {
        **runtime_env,
        **_common.cargo_offline_env(args.vendor_dir, cargo_home=scratch / "cargo-home"),
        "HOME": str(scratch / "home"),
        "RUSTC": f"{sysroot}/bin/rustc",
        "RUSTDOC": f"{sysroot}/bin/rustdoc",
        "PATH": f"{sysroot}/bin:{args.lean_bin.parent}:{os.environ.get('PATH', '/usr/local/bin:/usr/bin:/bin')}",
        "XDG_CACHE_HOME": str(xdg_cache),
        "ANNEAL_TEST_CARGO_ANNEAL": str(cargo_anneal),
        "ANNEAL_TEST_AUDITOR": str(smoke_target / "debug/anneal-audit"),
        "ANNEAL_TEST_DIAGNOSTICS": str(diag_dir),
        "ANNEAL_TEST_JOBS": jobs,
        "ANNEAL_TEST_TIMEOUT_SECS": "120",
    }

    assemble_script = (
        f'rm -rf "{scratch}/prebuilt-base-cache" "{scratch}/omnibus-work" "{archive}" && '
        f'mkdir -p "{scratch}/prebuilt-base-cache" "{scratch}/omnibus-work" && '
        f'tar --zstd -xf "{oleans_archive}" -C "{scratch}/prebuilt-base-cache" && '
        f'sha256sum "{args.lean_bin}" | awk \'{{print $1}}\' > "{scratch}/prebuilt-base-cache/lean-exec.sha256" && '
        f'bash "{work}/ci/pack_omnibus_archive.sh" --platform linux --anneal-root "{work}" '
        f'--rust-toolchain "{sysroot}" --lean-toolchain "{lean_root}" --lean-exec "{args.lean_bin}" '
        f'--rustc-capture-bin "{capture_bin}" '
        f'--libz "{_common.DEFAULT_RUNTIME_LIBS}/libz.so.1" '
        f'--libgcc-s "{_common.DEFAULT_RUNTIME_LIBS}/libgcc_s.so.1" '
        f'--python /usr/bin/python3 --work-dir "{scratch}/omnibus-work" '
        f'--prebuild-jobs {jobs} --zstd-jobs {jobs} '
        f'--prebuilt-oleans-base-cache "{scratch}/prebuilt-base-cache" --output-archive "{archive}" && '
        f'rm -rf "{scratch}/prebuilt-base-cache" "{scratch}/omnibus-work"'
    )

    setup_script = (
        f'rm -rf "{xdg_cache}" "{scratch}/setup-project" "{diag_dir}" && '
        f'mkdir -p "{xdg_cache}" "{scratch}/setup-project/src" "{diag_dir}" && '
        f'printf "[package]\\nname = \\"anneal-setup-smoke\\"\\nversion = \\"0.0.0\\"\\nedition = \\"2024\\"\\n" '
        f'> "{scratch}/setup-project/Cargo.toml" && touch "{scratch}/setup-project/src/lib.rs" && '
        f'(cd "{scratch}/setup-project" && "{cargo_anneal}" setup --local-archive "{archive}") && '
        f'rm -f "{archive}" && '
        f'REV="$(git -C "{work}" rev-parse --verify HEAD 2>/dev/null || '
        f'printf "manifest-sha256:%s" "$(sha256sum "{work}/trusted/root-manifest.sha256" | awk \'{{print $1}}\')")"; '
        f'python3 -I -B "{work}/ci/check_bundle_tree.py" --cache-root "{xdg_cache}" --discover-single '
        f'--diagnostics "{diag_dir}/installation.json" --source-revision "$REV" | '
        f'while IFS="=" read -r k v; do [ -n "$k" ] && printf "export %s=%q\\n" "$k" "$v"; done > "{bundle_env}" && '
        f'printf "export ANNEAL_TEST_SOURCE_REVISION=%q\\n" "$REV" >> "{bundle_env}" && '
        f'cargo build --locked -p anneal-audit --bin anneal-audit --target-dir "{smoke_target}" {opt_str} {offline_str}'
    )

    scalar_probe_script = (
        f'test -d "{work}/trusted/cargo-anneal/assets/scalar" && '
        f'python3 -I -B "{work}/ci/probe_alpha.py" --cli "{cargo_anneal}"'
    )

    callback_probe_script = (
        f'set -a; source "{bundle_env}"; set +a; '
        f'rm -rf "{scratch}/driver-probe" && mkdir -p "{scratch}/driver-probe" && '
        f'printf "pub fn identity(n: u32) -> u32 {{ n }}\\n" > "{scratch}/driver-probe/probe.rs" && '
        f'(cd "{scratch}/driver-probe" && env -i "$ANNEAL_TEST_INSTALL_ROOT/bin/anneal-rustc-capture" '
        f'--edition=2024 --crate-type=lib --emit=metadata probe.rs -o probe.rmeta) '
        f'> "{diag_dir}/driver.stdout" 2> "{diag_dir}/driver.stderr" && '
        f'test -s "{scratch}/driver-probe/probe.rmeta" && test ! -s "{diag_dir}/driver.stdout" && '
        f'grep -Fx "note: anneal-rustc-capture: compiler analysis callback reached; verification not performed" "{diag_dir}/driver.stderr"'
    )

    zerocopy_canary_script = (
        f'set -a; source "{bundle_env}"; set +a; '
        f'python3 -I -B "{work}/ci/verify_zerocopy.py" '
        f'--proofs-dir "{args.zerocopy_root}/proofs" --src-dir "{args.zerocopy_root}/src" '
        f'--unit 01_usize_pointer_metadata --unit 08_byte_slice_split_at_unchecked '
        f'--cli "{cargo_anneal}" --capture "$ANNEAL_CAPTURE" --sysroot "$ANNEAL_SYSROOT" '
        f'--lean "$ANNEAL_LEAN" --prebuilt-dir "$ANNEAL_TEST_INSTALL_ROOT/share/anneal/prebuilt" --jobs {jobs}'
    )

    ignored_script = (
        f'set -a; source "{bundle_env}"; set +a; '
        f'cargo test --locked -p cargo-anneal-tests --test installed_smoke '
        f'--target-dir "{smoke_target}" {opt_str} {offline_str} -- "$@"'
    )

    stage_pkg, unpacked_pkg = scratch / "stage-pkg", scratch / "crate-unpacked"
    package_roundtrip_script = (
        f'set -a; source "{bundle_env}"; set +a; '
        f'rm -rf "{stage_pkg}" "{unpacked_pkg}" "{scratch}/pkg-target" "{scratch}/crate-check-target" && '
        f'mkdir -p "{stage_pkg}" "{unpacked_pkg}" && '
        f'cp -a "{work}/Cargo.toml" "{work}/Cargo.lock" "{work}/README.md" "{work}"/LICENSE-* "{stage_pkg}/" && '
        f'cp -a "{work}/trusted" "{work}/theory" "{work}/tests" "{work}/correspondence" "{work}/vendor" "{stage_pkg}/" && '
        f'chmod -R u+w "{stage_pkg}" && '
        f'(cd "{stage_pkg}" && '
        f'cargo run --locked -p cargo-anneal --example regenerate_bundle --target-dir "{smoke_target}" {opt_str} {offline_str} -- --root . --stage-package && '
        f'cargo package --allow-dirty --no-verify --registry crates-io -p cargo-anneal --target-dir "{scratch}/pkg-target" {opt_str} {offline_str}) && '
        f'CRATE_FILE="$(ls "{scratch}"/pkg-target/package/cargo-anneal-*.crate | head -n1)" && '
        f'tar -xzf "$CRATE_FILE" -C "{unpacked_pkg}" && '
        f'CRATE_DIR="$(find "{unpacked_pkg}" -mindepth 1 -maxdepth 1 -type d | head -n1)" && '
        f'cargo build --locked --manifest-path "$CRATE_DIR/Cargo.toml" --lib --bins --target-dir "{scratch}/crate-check-target" {opt_str} {offline_str} && '
        f'cargo test --locked --manifest-path "$CRATE_DIR/Cargo.toml" --no-run --target-dir "{scratch}/crate-check-target" {opt_str} {offline_str}'
    )

    return [
        ("assemble-omnibus-archive", ["bash", "-euo", "pipefail", "-c", assemble_script], work, env),
        ("setup-local-archive", ["bash", "-euo", "pipefail", "-c", setup_script], work, env),
        ("probe-alpha-scalar", ["bash", "-euo", "pipefail", "-c", scalar_probe_script], work, env),
        ("standalone-driver-callback-probe", ["bash", "-euo", "pipefail", "-c", callback_probe_script], work, env),
        ("zerocopy-canary", ["bash", "-euo", "pipefail", "-c", zerocopy_canary_script], work, env),
        ("installed-smoke-ignored-tests", ["bash", "-euo", "pipefail", "-c", ignored_script, "_", "--ignored", "--exact", "installed_smoke", "--nocapture"], work, env),
        ("stage-and-cargo-package-roundtrip", ["bash", "-euo", "pipefail", "-c", package_roundtrip_script], work, env),
    ]


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    if not args.dry_run:
        for d in (args.scratch_dir, args.scratch_dir / "home"):
            d.mkdir(parents=True, exist_ok=True)
        _common.prepare_offline_cargo_home(args.scratch_dir / "cargo-home", args.vendor_dir)
    return _common.run_steps("installed-smoke", build_steps(args), dry_run=args.dry_run, meta_path=args.meta_out)


if __name__ == "__main__":
    raise SystemExit(main())
