#!/usr/bin/env python3

# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

"""Shared zero-dependency helpers for `anneal-ci` check drivers (`python3 -I -B`)."""

from __future__ import annotations

import hashlib, json, os, pathlib, shutil, stat, subprocess, sys, time
from typing import Mapping, Sequence

TIER_THRESHOLD_MIB = 16_384
PASS1_MEM_LIMIT_MIB = 2_048
PASS2_MEM_LIMIT_MIB = 4_096
CANONICAL_WORK = pathlib.Path("/work")
CANONICAL_TARGET_DIR = pathlib.Path("/scratch/ws-nextest-extracted/target")
CANONICAL_BUNDLE_DIR = pathlib.Path("/scratch/ws-bundle")
CANONICAL_VENDOR_DIR = pathlib.Path("/opt/anneal-cargo-vendor")
DEFAULT_STABLE_BIN = pathlib.Path("/opt/anneal-rust-stable/bin")
DEFAULT_STABLE_RUSTUP = pathlib.Path("/opt/anneal-rust-stable-rustup")
DEFAULT_LEAN_BIN = pathlib.Path("/opt/anneal-lean/bin/lean")
DEFAULT_RUNTIME_LIBS = pathlib.Path("/opt/anneal-nix/runtime-libs")
DEFAULT_BUILD_RUSTC = pathlib.Path("/opt/anneal-nix/build-rustc")
MAX_TAIL_LINES = 80


def compute_lean_workers(eff_mem_mib: int, nproc: int) -> dict[str, int]:
    """Tiered Lean worker scaling matching `spec/SPEC.md` §3.5 and `scaling.rs`."""
    if eff_mem_mib < 0 or nproc < 0:
        raise ValueError("eff_mem_mib and nproc must be non-negative")
    p1_cap, p2_cap = (4, 3) if eff_mem_mib <= TIER_THRESHOLD_MIB else ((eff_mem_mib * 7) // 20_480, (eff_mem_mib * 13) // 81_920)
    return {
        "pass1_workers": min(nproc, p1_cap), "pass1_mem_mib": PASS1_MEM_LIMIT_MIB,
        "pass2_workers": min(nproc, p2_cap), "pass2_mem_mib": PASS2_MEM_LIMIT_MIB,
    }


def detect_effective_mem_mib() -> int:
    """Detect effective memory limit in MiB (min of cgroup limit and /proc/meminfo)."""
    host_mib = 16_384
    try:
        for line in pathlib.Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
            if line.startswith("MemTotal:"):
                host_mib = int(line.split()[1]) // 1024
                break
    except OSError:
        pass
    for cg in ("/sys/fs/cgroup/memory.max", "/sys/fs/cgroup/memory/memory.limit_in_bytes"):
        try:
            raw = pathlib.Path(cg).read_text(encoding="utf-8").strip()
            if raw.isdigit() and 0 < (cg_mib := int(raw) // (1024 * 1024)) < host_mib:
                return cg_mib
        except OSError:
            pass
    return host_mib


def verify_regular_file(path: pathlib.Path, expected_sha256: str | None = None) -> str:
    """Open `path` with `O_NOFOLLOW`, assert `S_ISREG`, and return/verify SHA-256."""
    fd = os.open(str(path), os.O_RDONLY | os.O_NOFOLLOW)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f"expected regular file, got mode {oct(st.st_mode)}: {path}")
        h = hashlib.sha256()
        with os.fdopen(fd, "rb") as fh:
            for chunk in iter(lambda: fh.read(1 << 20), b""):
                h.update(chunk)
    except BaseException:
        try:
            os.close(fd)
        except OSError:
            pass
        raise
    digest = h.hexdigest()
    if expected_sha256 is not None and digest != expected_sha256.lower():
        raise ValueError(f"digest mismatch for {path}: expected {expected_sha256}, got {digest}")
    return digest


def tail_lines(text: str, max_lines: int = MAX_TAIL_LINES) -> str:
    lines = text.splitlines()
    return "\n".join(lines[-max_lines:] if len(lines) > max_lines else lines)

def format_local_repro(check_id: str, shard: str | None = None) -> str:
    return f"./ci/anneal-ci local {check_id}" + (f" --shard {shard}" if shard else "")


def cargo_offline_args(vendor_dir: pathlib.Path = CANONICAL_VENDOR_DIR) -> list[str]:
    return ["--offline", "--config", 'source.crates-io.replace-with="vendored-sources"', "--config", f'source.vendored-sources.directory="{vendor_dir}"']

def cargo_offline_env(vendor_dir: pathlib.Path = CANONICAL_VENDOR_DIR, cargo_home: pathlib.Path | None = None) -> dict[str, str]:
    return {"CARGO_NET_OFFLINE": "true", **({"CARGO_HOME": str(cargo_home)} if cargo_home is not None else {})}

def prepare_offline_cargo_home(cargo_home: pathlib.Path, vendor_dir: pathlib.Path = CANONICAL_VENDOR_DIR) -> None:
    cargo_home.mkdir(parents=True, exist_ok=True)
    cfg = f'[source.crates-io]\nreplace-with = "vendored-sources"\n[source.vendored-sources]\ndirectory = "{vendor_dir}"\n'
    (cargo_home / "config.toml").write_text(cfg, encoding="utf-8")


def detect_rust_sysroot(rustc: str = "rustc", fallback: pathlib.Path = DEFAULT_BUILD_RUSTC) -> str:
    if env_val := os.environ.get("ANNEAL_SYSROOT"):
        return env_val
    exe = shutil.which(rustc) if os.sep not in rustc else rustc
    if exe and pathlib.Path(exe).exists():
        proc = subprocess.run([exe, "--print", "sysroot"], text=True, capture_output=True)
        if proc.returncode == 0 and proc.stdout.strip():
            return proc.stdout.strip()
    return str(fallback)


def test_runtime_env(
    bundle_dir: pathlib.Path, target_dir: pathlib.Path, scratch_dir: pathlib.Path, *,
    lean_bin: pathlib.Path = DEFAULT_LEAN_BIN, zerocopy_root: pathlib.Path | None = None,
    starnix_root: pathlib.Path | None = None, sysroot: str | None = None,
) -> dict[str, str]:
    """Export canonical Stage-2 runtime env vars (`EXTERNAL_CONTRACTS.md` §3.4)."""
    rustc = os.environ.get("RUSTC") or shutil.which("rustc") or "rustc"
    rustdoc = os.environ.get("RUSTDOC") or shutil.which("rustdoc") or "rustdoc"
    resolved = sysroot or detect_rust_sysroot(rustc)
    ld_parts = [f"{resolved}/lib", str(DEFAULT_RUNTIME_LIBS)]
    if existing_ld := os.environ.get("LD_LIBRARY_PATH"):
        ld_parts.append(existing_ld)
    rf = os.environ.get("RUSTFLAGS", "").strip()
    nf = f"-Lnative={resolved}/lib"
    env = {
        "CARGO_TARGET_DIR": str(target_dir), "ANNEAL_TEST_INSTALL_ROOT": str(bundle_dir),
        "ANNEAL_LEAN": str(lean_bin), "ANNEAL_CAPTURE": str(bundle_dir / "anneal-rustc-capture-v1/anneal-rustc-capture"),
        "ANNEAL_SYSROOT": resolved, "ANNEAL_TEST_RUST_SYSROOT": resolved, "RUSTC": rustc, "RUSTDOC": rustdoc,
        "LD_LIBRARY_PATH": ":".join(ld_parts), "RUSTFLAGS": f"{rf} {nf}".strip() if nf not in rf else rf,
        "XDG_CACHE_HOME": str(scratch_dir / "xdg-cache"),
    }
    if zerocopy_root is not None:
        env["ANNEAL_ZEROCOPY_ROOT"] = str(zerocopy_root)
    if starnix_root is not None:
        env["ANNEAL_STARNIX_SOURCE_DIR"] = str(starnix_root)
    return env


def emit_step_summary(
    check_id: str, passed: bool, duration_s: float, tail: str = "",
    shard: str | None = None, extra: Mapping[str, object] | None = None,
) -> None:
    summary_env = os.environ.get("GITHUB_STEP_SUMMARY")
    if not summary_env:
        return
    lines = [f"### `{check_id}` ({'PASS' if passed else 'FAIL'}, {duration_s:.1f}s)", f"- Local repro: `{format_local_repro(check_id, shard)}`"]
    lines.extend(f"- {k}: `{v}`" for k, v in sorted((extra or {}).items()))
    if tail and not passed:
        lines.extend(["", "```text", tail_lines(tail, MAX_TAIL_LINES), "```"])
    with open(summary_env, "a", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")


def emit_check_meta(meta_path: pathlib.Path | None, payload: Mapping[str, object]) -> None:
    if meta_path is None:
        return
    meta_path.parent.mkdir(parents=True, exist_ok=True)
    tmp = meta_path.with_suffix(meta_path.suffix + ".tmp")
    tmp.write_text(json.dumps(payload, sort_keys=True, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, meta_path)


def run_steps(
    check_id: str, steps: Sequence[tuple[str, list[str], pathlib.Path | None, Mapping[str, str] | None]],
    *, dry_run: bool = False, meta_path: pathlib.Path | None = None, shard: str | None = None,
) -> int:
    start = time.monotonic()
    if dry_run:
        plan = [{"label": lbl, "cmd": cmd, "cwd": str(cwd) if cwd else None, "env": dict(env or {})} for lbl, cmd, cwd, env in steps]
        print(json.dumps({"check_id": check_id, "dry_run": True, "steps": plan}, sort_keys=True))
        return 0
    for label, cmd, cwd, extra_env in steps:
        print(f"[{check_id}] step `{label}`...", file=sys.stderr, flush=True)
        proc = subprocess.run(cmd, cwd=str(cwd) if cwd else None, env={**os.environ, **(extra_env or {})}, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode != 0:
            dur = time.monotonic() - start
            bounded = tail_lines(proc.stdout or "", MAX_TAIL_LINES)
            print(f"[{check_id}] step `{label}` failed (exit {proc.returncode}):\n{bounded}", file=sys.stderr)
            emit_step_summary(check_id, False, dur, tail=bounded, shard=shard)
            emit_check_meta(meta_path, {"check_id": check_id, "status": "failed", "failed_step": label, "exit_code": proc.returncode, "duration_secs": round(dur, 3), "repro": format_local_repro(check_id, shard)})
            return proc.returncode
    dur = time.monotonic() - start
    emit_step_summary(check_id, True, dur, shard=shard)
    emit_check_meta(meta_path, {"check_id": check_id, "status": "passed", "duration_secs": round(dur, 3), "repro": format_local_repro(check_id, shard)})
    return 0
