#!/usr/bin/env python3
"""Standalone probe for Clean 20-rlib MIR sysroot isolation, verbatim zerocopy MIR callee census,
and offline cross-target sysroot rebuild viability.

Runs strictly inside tempfile.TemporaryDirectory() without writing into any source checkout.
"""
from __future__ import annotations

import argparse
import os
import pathlib
import re
import shutil
import subprocess
import tempfile


def get_sysroot(tc: str) -> pathlib.Path:
    return pathlib.Path(
        subprocess.check_output(["rustc", f"+{tc}", "--print", "sysroot"], text=True).strip()
    )


def build_offline_rlibs(
    tc: str,
    target: str,
    manifest_rel: str,
    out_rlib_dir: pathlib.Path,
    patch_std_rlib_only: bool = False,
) -> tuple[int, int, str]:
    sr = get_sysroot(tc)
    orig_lib = sr / "lib/rustlib/src/rust/library"
    with tempfile.TemporaryDirectory(prefix=f"sys_{target}_") as td:
        root = pathlib.Path(td)
        if patch_std_rlib_only:
            lib_dir = root / "library"
            shutil.copytree(orig_lib, lib_dir, symlinks=True)
            st = lib_dir / "std/Cargo.toml"
            st.write_text(st.read_text().replace('crate-type = ["dylib", "rlib"]', 'crate-type = ["rlib"]'))
        else:
            lib_dir = orig_lib
        tdir = root / "target"
        chome = root / "cargo_home"
        chome.mkdir()
        env = {
            "PATH": os.environ["PATH"],
            "HOME": str(root),
            "CARGO_HOME": str(chome),
            "CARGO_TARGET_DIR": str(tdir),
            "CARGO_INCREMENTAL": "0",
            "CARGO_NET_OFFLINE": "true",
            "RUSTC_BOOTSTRAP": "1",
            "RUSTFLAGS": (
                "-Zforce-unstable-if-unmarked -Zalways-encode-mir=yes -Zembed-metadata=yes "
                "-Zmir-preserve-ub=yes -Zmir-opt-level=0 --cfg=bootstrap --remap-path-scope=all "
                f"--remap-path-prefix={lib_dir}=/rustc/library -Zremap-cwd-prefix=/build/cwd"
            ),
            "RUSTUP_TOOLCHAIN": tc,
            "RUSTUP_HOME": os.environ.get("RUSTUP_HOME", os.path.expanduser("~/.rustup")),
        }
        proc = subprocess.run(
            [
                "cargo", f"+{tc}", "build",
                "--manifest-path", str(lib_dir / manifest_rel),
                "--target", target,
                "--release", "--offline", "--locked",
                "--config", 'source.crates-io.replace-with="vendored-sources"',
                "--config", f'source.vendored-sources.directory="{lib_dir / "vendor"}"',
            ],
            cwd=str(root), env=env, capture_output=True, text=True,
        )
        count = 0
        if proc.returncode == 0:
            out_rlib_dir.mkdir(parents=True, exist_ok=True)
            for p in sorted((tdir / target / "release").rglob("*.rlib")):
                if p.parent.name in ("out", "deps"):
                    shutil.copy2(p, out_rlib_dir / p.name)
                    count += 1
        return proc.returncode, count, proc.stderr[-1200:]


def parse_census(stderr: str) -> dict[str, str]:
    m = re.search(r"MIR_CENSUS_START\n(.*?)\nMIR_CENSUS_END", stderr, re.S)
    assert m, f"Missing MIR_CENSUS block:\n{stderr[-1000:]}"
    out = {}
    for line in m.group(1).splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            out[k.strip()] = v.strip()
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--toolchain", default="nightly")
    ap.add_argument("--aarch64-toolchain", default="nightly-2026-11-25")
    ap.add_argument("--zerocopy-dir", type=pathlib.Path, default=None)
    args = ap.parse_args()

    sr = get_sysroot(args.toolchain)
    driver_src = pathlib.Path(__file__).resolve().parent / "mir_census_driver.rs"

    with tempfile.TemporaryDirectory(prefix="census_cross_") as td:
        root = pathlib.Path(td)
        clean_sr = root / "clean_sysroot"
        rc, n_rlibs, err = build_offline_rlibs(
            args.toolchain, "x86_64-unknown-linux-gnu", "sysroot/Cargo.toml",
            clean_sr / "lib/rustlib/x86_64-unknown-linux-gnu/lib",
        )
        assert rc == 0 and n_rlibs == 20, f"Expected 20 rlibs, got rc={rc} n={n_rlibs}: {err}"
        assert len(list(clean_sr.rglob("*.so*"))) == 0, "Expected 0 ET_DYN files in Clean sysroot"

        driver_bin = root / "mir_census_driver"
        subprocess.check_call([
            "rustc", f"+{args.toolchain}", "--edition=2024", "-O",
            "-L", f"dependency={sr}/lib/rustlib/x86_64-unknown-linux-gnu/lib",
            "-C", f"link-arg=-Wl,--disable-new-dtags,-rpath,{sr}/lib",
            "-o", str(driver_bin), str(driver_src),
        ])

        # 1. Verify E0463 isolation against adversarial sysroot proc-macro / rustc-dev crates
        for name, code in [
            ("thiserror_impl", "extern crate thiserror_impl;\n"),
            ("serde_derive", "extern crate serde_derive;\n"),
            ("rustc_driver", "#![feature(rustc_private)]\nextern crate rustc_driver;\n"),
        ]:
            rs = root / f"{name}.rs"
            rs.write_text(code)
            env = {k: v for k, v in os.environ.items() if k != "LD_LIBRARY_PATH"}
            p = subprocess.run(
                [str(driver_bin), "--crate-type=lib", "--edition=2024", "--sysroot", str(clean_sr), str(rs), "-o", str(root / f"lib{name}.rmeta")],
                env=env, capture_output=True, text=True,
            )
            assert p.returncode != 0 and "E0463" in p.stderr, f"Expected E0463 for {name}: {p.stderr}"
        print("[PASS] Clean 20-rlib sysroot isolation: 0 ET_DYN, E0463 on rustc-dev/proc-macros")

        # 2. Verbatim zerocopy MIR census (if --zerocopy-dir provided)
        if args.zerocopy_dir is not None:
            zc_dir = args.zerocopy_dir.resolve()
            vendor = zc_dir / "vendor"
            for sr_label, sr_path, expect_zero_missing in [
                ("clean_rebuilt_20_rlib", clean_sr, True),
                ("stock_rustup", sr, False),
            ]:
                for cfg_name, fargs in [
                    ("no_default", ["--no-default-features"]),
                    ("alloc", ["--no-default-features", "--features", "alloc"]),
                    ("std", ["--no-default-features", "--features", "std"]),
                    ("derive", ["--no-default-features", "--features", "derive"]),
                    ("alloc_std_derive", ["--no-default-features", "--features", "alloc,std,derive"]),
                ]:
                    tdir = root / f"t_{sr_label}_{cfg_name}"
                    chome = root / f"ch_{sr_label}_{cfg_name}"
                    chome.mkdir()
                    env = {
                        "PATH": os.environ["PATH"],
                        "HOME": os.environ["HOME"],
                        "RUSTUP_HOME": os.environ.get("RUSTUP_HOME", os.path.expanduser("~/.rustup")),
                        "RUSTUP_TOOLCHAIN": args.toolchain,
                        "CARGO_HOME": str(chome),
                        "CARGO_TARGET_DIR": str(tdir),
                        "CARGO_INCREMENTAL": "0",
                        "RUSTC_WRAPPER": str(driver_bin),
                        "MIR_CENSUS_CRATE": "zerocopy",
                        "RUSTFLAGS": f"--sysroot={sr_path}",
                    }
                    cmd = ["cargo", f"+{args.toolchain}", "check", "--manifest-path", str(zc_dir / "Cargo.toml"), "--lib"] + fargs
                    if vendor.exists():
                        cmd.extend([
                            "--offline",
                            "--config", 'source.crates-io.replace-with="vendored-sources"',
                            "--config", f'source.vendored-sources.directory="{vendor}"',
                        ])
                    p = subprocess.run(cmd, env=env, capture_output=True, text=True)
                    assert p.returncode == 0 and "E0460" not in p.stderr and "E0463" not in p.stderr, p.stderr[-1200:]
                    c = parse_census(p.stderr)
                    print(f"[CENSUS {sr_label}/{cfg_name}] mir_keys={c['local_mir_keys']} trans={c['trans_counts']} missing={c['trans_missing_count']}")
                    if expect_zero_missing:
                        assert c["trans_missing_count"] == "0", f"Unexpected missing MIR: {c}"
                    else:
                        assert int(c["trans_missing_count"]) > 0, "Expected stock rustup to have missing MIR"

        # 3. Cross-target offline viability checks
        for target, tc, manifest, patch_std, expect_rc, expect_min_rlibs in [
            ("thumbv7m-none-eabi", args.toolchain, "alloc/Cargo.toml", False, 0, 3),
            ("wasm32-unknown-unknown", args.toolchain, "sysroot/Cargo.toml", False, 0, 20),
            ("x86_64-unknown-linux-musl", args.toolchain, "sysroot/Cargo.toml", False, 0, 20),
        ]:
            rc, n, err = build_offline_rlibs(tc, target, manifest, root / f"x_{target}/lib/rustlib/{target}/lib", patch_std_rlib_only=patch_std)
            print(f"[CROSS {target}] rc={rc} rlibs={n}")
            assert rc == expect_rc and n >= expect_min_rlibs, f"Cross build failed for {target}: {err}"

        # Optional aarch64-unknown-linux-gnu rlib-only probe if toolchain is installed
        if subprocess.run(["rustc", f"+{args.aarch64_toolchain}", "-V"], capture_output=True).returncode == 0:
            rc, n, err = build_offline_rlibs(
                args.aarch64_toolchain, "aarch64-unknown-linux-gnu", "sysroot/Cargo.toml",
                root / "x_aarch64/lib/rustlib/aarch64-unknown-linux-gnu/lib", patch_std_rlib_only=True,
            )
            print(f"[CROSS aarch64-unknown-linux-gnu (rlib-only)] rc={rc} rlibs={n}")
            assert rc == 0 and n == 20, f"aarch64 rlib-only failed: {err}"

    print("[PASS] All census and cross-target checks passed.")


if __name__ == "__main__":
    main()
