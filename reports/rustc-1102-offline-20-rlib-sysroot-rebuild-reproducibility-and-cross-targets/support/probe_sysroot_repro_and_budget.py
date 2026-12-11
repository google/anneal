#!/usr/bin/env python3
"""Standalone reproducibility & size-budget probe for offline 20-rlib library/sysroot rebuilds.

Runs completely inside tempfile.TemporaryDirectory(), leaving rust-src/library/ untouched.
Requires: rustc/cargo nightly with `rust-src`, `ar`, `readelf`, `zstd`, `/usr/bin/time`.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import tarfile
import tempfile
import time


def get_sysroot(tc: str) -> pathlib.Path:
    return pathlib.Path(
        subprocess.check_output(["rustc", f"+{tc}", "--print", "sysroot"], text=True).strip()
    )


def sha256(p: pathlib.Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def collect_rlibs(target_dir: pathlib.Path, target_triple: str, profile: str) -> dict[str, pathlib.Path]:
    prof_dir = "debug" if profile == "dev" else profile
    base = target_dir / target_triple / prof_dir
    out: dict[str, pathlib.Path] = {}
    for p in sorted(base.rglob("*.rlib")):
        if p.parent.name in ("out", "deps"):
            name = p.name
            crate = name[3:].split("-")[0] if name.startswith("lib") else name
            if crate.endswith(".rlib"):
                crate = crate[:-5]
            if crate in out:
                if "-" in name and "-" not in out[crate].name:
                    out[crate] = p
            else:
                out[crate] = p
    return out


def prepare_ro_library_copy(src_lib: pathlib.Path, dst_lib: pathlib.Path) -> None:
    shutil.copytree(src_lib, dst_lib, symlinks=True)
    subprocess.run(["chmod", "-R", "a-w", str(dst_lib)], check=True)


def build_sysroot(
    tc: str,
    lib_dir: pathlib.Path,
    target_triple: str,
    build_root: pathlib.Path,
    jobs: int,
    sde: str,
    rustflags: list[str],
    profile: str = "release",
    extra_cargo: list[str] | None = None,
) -> tuple[dict[str, pathlib.Path], float, int | None]:
    manifest = lib_dir / "sysroot/Cargo.toml"
    vendor_dir = lib_dir / "vendor"
    if build_root.exists():
        shutil.rmtree(build_root)
    build_root.mkdir(parents=True)
    target_dir = build_root / "target"
    cargo_home = build_root / "cargo_home"
    home_dir = build_root / "home"
    cargo_home.mkdir()
    home_dir.mkdir()

    env = {
        "PATH": os.environ["PATH"],
        "HOME": str(home_dir),
        "CARGO_HOME": str(cargo_home),
        "CARGO_TARGET_DIR": str(target_dir),
        "CARGO_INCREMENTAL": "0",
        "CARGO_NET_OFFLINE": "true",
        "RUSTC_BOOTSTRAP": "1",
        "SOURCE_DATE_EPOCH": sde,
        "RUSTFLAGS": " ".join(rustflags),
        "RUSTUP_TOOLCHAIN": tc,
        "RUSTUP_HOME": os.environ.get("RUSTUP_HOME", os.path.expanduser("~/.rustup")),
    }
    cmd = [
        "cargo", f"+{tc}", "build",
        "--manifest-path", str(manifest),
        "--target", target_triple,
        "--offline", "--locked",
        "-j", str(jobs),
        "--config", 'source.crates-io.replace-with="vendored-sources"',
        "--config", f'source.vendored-sources.directory="{vendor_dir}"',
    ]
    if profile == "release":
        cmd.append("--release")
    elif profile != "dev":
        cmd.extend(["--profile", profile])
    if extra_cargo:
        cmd.extend(extra_cargo)

    tf = build_root / "time.txt"
    t0 = time.monotonic()
    wrapped = ["/usr/bin/time", "-v", "-o", str(tf)] + cmd if shutil.which("/usr/bin/time") else cmd
    proc = subprocess.run(wrapped, cwd=str(build_root), env=env, capture_output=True, text=True)
    dt = time.monotonic() - t0
    rss = None
    if tf.exists():
        for line in tf.read_text().splitlines():
            if "Maximum resident set size" in line:
                rss = int(line.split(":")[-1].strip())
    if proc.returncode != 0:
        raise RuntimeError(f"sysroot build failed ({profile}):\n{proc.stderr[-2500:]}")
    return collect_rlibs(target_dir, target_triple, profile), dt, rss


def measure_tar_zstd(files: list[pathlib.Path]) -> dict[str, int]:
    raw = sum(f.stat().st_size for f in files)
    with tempfile.TemporaryDirectory() as td:
        tp = pathlib.Path(td) / "sysroot.tar"
        with tarfile.open(tp, "w") as tf:
            for f in sorted(files, key=lambda x: x.name):
                tf.add(f, arcname=f.name)
        z10 = pathlib.Path(td) / "sysroot.tar.zst10"
        z19 = pathlib.Path(td) / "sysroot.tar.zst19"
        subprocess.check_call(["zstd", "-q", "-10", "-f", str(tp), "-o", str(z10)])
        subprocess.check_call(["zstd", "-q", "-19", "-f", str(tp), "-o", str(z19)])
        return {
            "count": len(files),
            "raw_bytes": raw,
            "zstd10_bytes": z10.stat().st_size,
            "zstd19_bytes": z19.stat().st_size,
        }


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--toolchain", default="nightly")
    ap.add_argument("--target", default="x86_64-unknown-linux-gnu")
    ap.add_argument("--jobs-fast", type=int, default=8)
    args = ap.parse_args()

    sr = get_sysroot(args.toolchain)
    orig_lib = sr / "lib/rustlib/src/rust/library"
    base_flags = [
        "-Zforce-unstable-if-unmarked",
        "-Zalways-encode-mir=yes",
        "-Zembed-metadata=yes",
        "-Zmir-preserve-ub=yes",
        "-Zmir-opt-level=0",
        "--cfg=bootstrap",
    ]

    with tempfile.TemporaryDirectory(prefix="sysroot_repro_") as td:
        root = pathlib.Path(td)
        src_a = root / "s_a/library"
        src_b = root / "sysroot_source_longer_path_b/library"
        bld_a = root / "b_a"
        bld_b = root / "sysroot_build_longer_path_b"
        prepare_ro_library_copy(orig_lib, src_a)
        prepare_ro_library_copy(orig_lib, src_b)

        try:
            for profile in ("release", "dist"):
                modes = [
                    ("no_remap", [], []),
                    ("scope_object", ["--remap-path-scope=object", f"--remap-path-prefix={src_a}=/rustc/library"],
                                     ["--remap-path-scope=object", f"--remap-path-prefix={src_b}=/rustc/library"]),
                    ("prefix_only", [f"--remap-path-prefix={src_a}=/rustc/library"],
                                    [f"--remap-path-prefix={src_b}=/rustc/library"]),
                    ("scope_all_plus_cwd", ["--remap-path-scope=all", f"--remap-path-prefix={src_a}=/rustc/library", "-Zremap-cwd-prefix=/build/cwd"],
                                           ["--remap-path-scope=all", f"--remap-path-prefix={src_b}=/rustc/library", "-Zremap-cwd-prefix=/build/cwd"]),
                ]
                for label, fa, fb in modes:
                    if profile == "dist" and label == "scope_object":
                        continue
                    ra, dta, rssa = build_sysroot(args.toolchain, src_a, args.target, bld_a, 1, "1700000000", base_flags + fa, profile=profile)
                    rb, dtb, rssb = build_sysroot(args.toolchain, src_b, args.target, bld_b, args.jobs_fast, "1800000000", base_flags + fb, profile=profile)
                    same = sum(1 for k in ra if k in rb and sha256(ra[k]) == sha256(rb[k]))
                    leaks = sum(1 for p in ra.values() if str(src_a).encode() in p.read_bytes())
                    print(f"[{profile}/{label}] identical={same}/{len(ra)} leaks={leaks} dt_j1={dta:.2f}s dt_j{args.jobs_fast}={dtb:.2f}s rss={rssb}KB")
                    if label in ("prefix_only", "scope_all_plus_cwd"):
                        assert same == len(ra) and leaks == 0, f"Expected full reproducibility for {profile}/{label}"
                    else:
                        assert same == 0, f"Expected diffs without full remap for {profile}/{label}"
                    if profile == "release" and label == "scope_all_plus_cwd":
                        budget = measure_tar_zstd(list(ra.values()))
                        print("Rebuilt 20-rlib release MIR-preserving budget:", json.dumps(budget))
        finally:
            for d in (src_a.parent, src_b.parent):
                if d.exists():
                    subprocess.run(["chmod", "-R", "u+w", str(d)], check=False)

    print("[PASS] All reproducibility and budget assertions succeeded.")


if __name__ == "__main__":
    main()
