#!/usr/bin/env python3
"""
Standalone probe for:
  (A) Zero-divergence Phase-2 frozen-manifest replay (zero build.rs re-execution)
      on google/zerocopy and on a synthetic OUT_DIR-generating crate, testing
      artifact determinism with and without --remap-path-prefix.
  (B) Single-invocation certifying build combining UB-preserved MIR capture
      (-Z mir-opt-level=0 -Z mir-preserve-ub=yes) with -C opt-level=3 LLVM
      codegen, measuring MIR PlaceMention retention, LLVM IR size, .rlib/.text
      size, and runtime benchmark deltas against default -C opt-level=3.

Usage:
  python3 probe_phase2_replay_and_codegen.py --zerocopy-dir /path/to/zerocopy/crate
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shlex
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(
    cmd: list[str], *, cwd: Path | None = None, env: dict[str, str] | None = None
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd) if cwd else None,
        env=env,
        text=True,
        capture_output=True,
    )


def maybe_wrap_cargo(cmd: list[str]) -> list[str]:
    wrapper = os.environ.get("CARGO_RUN_WRAPPER", "").strip()
    if wrapper:
        return [wrapper, *cmd]
    return cmd


def parse_text_section_size(elf_path: Path) -> int:
    proc = run_cmd(["readelf", "-SW", str(elf_path)])
    if proc.returncode != 0:
        raise RuntimeError(f"readelf failed: {proc.stderr}")
    for line in proc.stdout.splitlines():
        m = re.search(
            r"\s\.text\s+PROGBITS\s+[0-9a-fA-F]+\s+[0-9a-fA-F]+\s+([0-9a-fA-F]+)",
            line,
        )
        if m:
            return int(m.group(1), 16)
    raise RuntimeError(f".text section not found in {elf_path}")


def capture_phase1_zerocopy(zerocopy_dir: Path, work_dir: Path) -> dict:
    target_dir = work_dir / "phase1_target"
    env = os.environ.copy()
    env["RUSTC_WRAPPER"] = ""
    cmd = maybe_wrap_cargo([
        "cargo", "build",
        "--manifest-path", str(zerocopy_dir / "Cargo.toml"),
        "--target-dir", str(target_dir),
        "--features", "alloc,std,simd",
        "-vv",
    ])
    proc = run_cmd(cmd, env=env)
    if proc.returncode != 0:
        raise RuntimeError(f"Phase-1 cargo build failed:\n{proc.stdout}\n{proc.stderr}")

    combined = proc.stdout + "\n" + proc.stderr
    build_directives = []
    rustc_line = None
    for line in combined.splitlines():
        m_dir = re.match(r"^\[zerocopy [^\]]+\]\s+(cargo:.+)$", line.strip())
        if m_dir:
            build_directives.append(m_dir.group(1))
        if "Running `" in line and "--crate-name zerocopy " in line:
            m_run = re.search(r"Running `(.+)`$", line)
            if m_run:
                rustc_line = m_run.group(1)
    if not rustc_line:
        raise RuntimeError("Could not find rustc invocation for zerocopy in Phase-1 log")

    tokens = shlex.split(rustc_line)
    effective_envs: dict[str, str] = {}
    i = 0
    while (
        i < len(tokens)
        and "=" in tokens[i]
        and not tokens[i].startswith("/")
        and not tokens[i].startswith("-")
    ):
        k, v = tokens[i].split("=", 1)
        effective_envs[k] = v
        i += 1
    rustc_bin = tokens[i]
    raw_args = tokens[i + 1 :]
    if Path(rustc_bin).name == "sccache":
        rustc_bin = raw_args[0]
        raw_args = raw_args[1:]

    effective_cfgs = []
    effective_check_cfgs = []
    cleaned_args = []
    j = 0
    while j < len(raw_args):
        arg = raw_args[j]
        if arg == "--cfg" and j + 1 < len(raw_args):
            effective_cfgs.append(raw_args[j + 1])
            cleaned_args.extend([arg, raw_args[j + 1]])
            j += 2
        elif arg == "--check-cfg" and j + 1 < len(raw_args):
            effective_check_cfgs.append(raw_args[j + 1])
            cleaned_args.extend([arg, raw_args[j + 1]])
            j += 2
        elif arg in ("--out-dir", "--error-format", "--json"):
            j += 2
        elif (
            arg.startswith("--emit=")
            or arg.startswith("--error-format=")
            or arg.startswith("--json=")
        ):
            j += 1
        elif arg == "-C" and j + 1 < len(raw_args) and (
            raw_args[j + 1].startswith("extra-filename=")
            or raw_args[j + 1].startswith("debuginfo=")
            or raw_args[j + 1].startswith("embed-bitcode=")
            or raw_args[j + 1].startswith("link-arg=")
        ):
            j += 2
        elif arg == "-Z" and j + 1 < len(raw_args) and raw_args[j + 1].startswith("embed-metadata="):
            j += 2
        else:
            cleaned_args.append(arg)
            j += 1

    src_out_dir = Path(effective_envs["OUT_DIR"])
    frozen_out_dir = work_dir / "frozen_out_dir"
    shutil.copytree(src_out_dir, frozen_out_dir)

    keep_prefixes = (
        "CARGO_PKG_",
        "CARGO_CRATE_NAME",
        "CARGO_MANIFEST_DIR",
        "CARGO_MANIFEST_PATH",
    )
    frozen_envs = {k: v for k, v in effective_envs.items() if k.startswith(keep_prefixes)}
    frozen_envs["OUT_DIR"] = str(frozen_out_dir)

    return {
        "rustc_bin": rustc_bin,
        "build_directives_count": len(build_directives),
        "build_directives_sample": build_directives[:6],
        "out_dir_files": sorted(
            str(p.relative_to(frozen_out_dir))
            for p in frozen_out_dir.rglob("*")
            if p.is_file()
        ),
        "effective_cfgs": effective_cfgs,
        "effective_check_cfgs_count": len(effective_check_cfgs),
        "frozen_envs": frozen_envs,
        "cleaned_args": cleaned_args,
    }


CONSUMER_RS = r"""
extern crate zerocopy;
use zerocopy::{FromBytes, IntoBytes, Unalign, Ref, transmute};

fn main() {
    let raw: [u8; 16] = [
        0x01, 0x02, 0x03, 0x04,
        0x10, 0x20, 0x30, 0x40,
        0xaa, 0xbb, 0xcc, 0xdd,
        0x11, 0x22, 0x33, 0x44,
    ];
    let u: Unalign<u64> = Unalign::read_from_bytes(&raw[1..9]).expect("read unaligned u64");
    let v: u64 = u.get();
    let words: [u32; 4] = transmute!(raw);
    let r: Ref<&[u8], [u32; 4]> = Ref::from_bytes(&raw[..]).expect("aligned slice ref");
    let bytes: &[u8] = words.as_bytes();
    let sum: u64 = v
        .wrapping_add(words[0] as u64)
        .wrapping_add(r[3] as u64)
        .wrapping_add(bytes[15] as u64);
    println!("zerocopy_consumer_ok sum={:#x}", sum);
}
"""


BENCH_RS = r"""
extern crate zerocopy;
use std::hint::black_box;
use std::time::Instant;
use zerocopy::{FromBytes, IntoBytes, Unalign, Ref, transmute};

#[inline(never)]
pub fn scan_and_checksum(buf: &[u8]) -> u64 {
    let mut acc: u64 = 0x9e37_79b9_7f4a_7c15;
    if let Ok((words, _rest)) = Ref::<&[u8], [u64]>::from_prefix_with_elems(buf, buf.len() / 8) {
        for &w in words.iter() {
            acc = acc.rotate_left(7).wrapping_add(w ^ 0xa5a5_5a5a_a5a5_5a5a);
        }
    }
    let mut i = 1usize;
    while i + 8 <= buf.len() {
        let u = Unalign::<u64>::read_from_bytes(&buf[i..i + 8]).unwrap();
        let bytes: [u8; 8] = transmute!(u.get());
        let back = u64::from_le_bytes(*bytes.as_bytes().first_chunk::<8>().unwrap());
        acc = acc.wrapping_add(back.rotate_right(3));
        i += 16;
    }
    acc
}

fn main() {
    const BUF_LEN: usize = 16 * 1024 * 1024;
    let mut buf = vec![0u8; BUF_LEN];
    for (i, b) in buf.iter_mut().enumerate() {
        *b = ((i.wrapping_mul(31) ^ (i >> 5)) & 0xff) as u8;
    }
    black_box(scan_and_checksum(black_box(&buf)));

    let start = Instant::now();
    let mut total: u64 = 0;
    for _ in 0..25 {
        total = total.wrapping_add(scan_and_checksum(black_box(&buf)));
    }
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    println!("BENCH_RESULT checksum={:#018x} elapsed_ms={:.3}", total, elapsed_ms);
}
"""


def test_frozen_replay(zerocopy_dir: Path, manifest: dict, work_dir: Path) -> dict:
    rustc_bin = manifest["rustc_bin"]
    replay_runs = []
    rlib_path = None
    for run_idx in (1, 2):
        out_dir = work_dir / f"replay_run_{run_idx}"
        out_dir.mkdir(parents=True, exist_ok=True)
        clean_env = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "HOME": os.environ.get("HOME", "/tmp"),
        }
        clean_env.update(manifest["frozen_envs"])
        args = [
            str(zerocopy_dir / "src" / "lib.rs") if a == "src/lib.rs" else a
            for a in manifest["cleaned_args"]
        ]
        empty_cwd = work_dir / f"empty_cwd_{run_idx}"
        empty_cwd.mkdir(parents=True, exist_ok=True)
        t0 = time.monotonic()
        proc = run_cmd(
            [rustc_bin, *args, "--emit=mir,metadata,link", "--out-dir", str(out_dir)],
            cwd=empty_cwd,
            env=clean_env,
        )
        dt = time.monotonic() - t0
        if proc.returncode != 0:
            raise RuntimeError(f"Frozen replay run {run_idx} failed:\n{proc.stderr}")
        rlib = out_dir / "libzerocopy.rlib"
        rmeta = out_dir / "libzerocopy.rmeta"
        mir = out_dir / "zerocopy.mir"
        rlib_path = rlib
        replay_runs.append({
            "run": run_idx,
            "rc": proc.returncode,
            "wall_s": round(dt, 3),
            "rlib_bytes": rlib.stat().st_size,
            "rlib_sha256": sha256_file(rlib),
            "rmeta_bytes": rmeta.stat().st_size,
            "rmeta_sha256": sha256_file(rmeta),
            "mir_bytes": mir.stat().st_size,
            "mir_sha256": sha256_file(mir),
        })

    remapped_runs = []
    for run_idx in (1, 2):
        out_dir = work_dir / f"replay_remap_{run_idx}"
        out_dir.mkdir(parents=True, exist_ok=True)
        clean_env = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "HOME": os.environ.get("HOME", "/tmp"),
        }
        clean_env.update(manifest["frozen_envs"])
        args = [
            str(zerocopy_dir / "src" / "lib.rs") if a == "src/lib.rs" else a
            for a in manifest["cleaned_args"]
        ]
        empty_cwd = work_dir / f"remap_cwd_{run_idx}"
        empty_cwd.mkdir(parents=True, exist_ok=True)
        proc_rm = run_cmd(
            [
                rustc_bin,
                *args,
                "--remap-path-prefix",
                f"{empty_cwd}=/build",
                "--emit=mir,metadata,link",
                "--out-dir",
                str(out_dir),
            ],
            cwd=empty_cwd,
            env=clean_env,
        )
        if proc_rm.returncode != 0:
            raise RuntimeError(f"Remapped replay {run_idx} failed:\n{proc_rm.stderr}")
        remapped_runs.append({
            "rlib_sha256": sha256_file(out_dir / "libzerocopy.rlib"),
            "rmeta_sha256": sha256_file(out_dir / "libzerocopy.rmeta"),
            "mir_sha256": sha256_file(out_dir / "zerocopy.mir"),
        })

    cons_dir = work_dir / "consumer"
    cons_dir.mkdir(parents=True, exist_ok=True)
    cons_rs = cons_dir / "consumer.rs"
    cons_rs.write_text(CONSUMER_RS)
    cons_bin = cons_dir / "consumer"
    proc = run_cmd([
        rustc_bin,
        "--edition=2021",
        str(cons_rs),
        "--extern",
        f"zerocopy={rlib_path}",
        "-o",
        str(cons_bin),
    ])
    if proc.returncode != 0:
        raise RuntimeError(f"Consumer link failed:\n{proc.stderr}")
    run_proc = run_cmd([str(cons_bin)])
    if run_proc.returncode != 0:
        raise RuntimeError(f"Consumer exec failed:\n{run_proc.stderr}")

    return {
        "replay_runs": replay_runs,
        "deterministic_without_remap_rlib": replay_runs[0]["rlib_sha256"] == replay_runs[1]["rlib_sha256"],
        "deterministic_without_remap_rmeta": replay_runs[0]["rmeta_sha256"] == replay_runs[1]["rmeta_sha256"],
        "deterministic_without_remap_mir": replay_runs[0]["mir_sha256"] == replay_runs[1]["mir_sha256"],
        "deterministic_with_remap_rlib": remapped_runs[0]["rlib_sha256"] == remapped_runs[1]["rlib_sha256"],
        "deterministic_with_remap_rmeta": remapped_runs[0]["rmeta_sha256"] == remapped_runs[1]["rmeta_sha256"],
        "deterministic_with_remap_mir": remapped_runs[0]["mir_sha256"] == remapped_runs[1]["mir_sha256"],
        "remapped_rlib_sha256": remapped_runs[0]["rlib_sha256"],
        "consumer_link_rc": proc.returncode,
        "consumer_exec_rc": run_proc.returncode,
        "consumer_stdout": run_proc.stdout.strip(),
    }


def test_synthetic_outdir_replay(rustc_bin: str, work_dir: Path) -> dict:
    crate_dir = work_dir / "synth_outdir_crate"
    (crate_dir / "src").mkdir(parents=True, exist_ok=True)
    (crate_dir / "Cargo.toml").write_text(
        '[package]\nname = "synth_outdir"\nversion = "0.1.0"\nedition = "2021"\n'
    )
    (crate_dir / "build.rs").write_text(
        'use std::{env, fs, path::PathBuf};\n'
        'fn main() {\n'
        '    let out = PathBuf::from(env::var("OUT_DIR").unwrap());\n'
        '    fs::write(out.join("gen.rs"), "pub const GEN_MAGIC: u64 = 0x51a7_cafe;\\n").unwrap();\n'
        '    println!("cargo:rustc-cfg=synth_phase1_ok");\n'
        '    println!("cargo:rustc-env=SYNTH_STAMP=frozen_2026");\n'
        '}\n'
    )
    (crate_dir / "src" / "lib.rs").write_text(
        'include!(concat!(env!("OUT_DIR"), "/gen.rs"));\n'
        '#[cfg(synth_phase1_ok)]\n'
        'pub fn stamp_and_magic() -> (&\'static str, u64) {\n'
        '    (env!("SYNTH_STAMP"), GEN_MAGIC)\n'
        '}\n'
    )
    target_dir = work_dir / "synth_phase1_target"
    env = os.environ.copy()
    env["RUSTC_WRAPPER"] = ""
    proc = run_cmd(
        maybe_wrap_cargo([
            "cargo", "build",
            "--manifest-path", str(crate_dir / "Cargo.toml"),
            "--target-dir", str(target_dir),
            "-vv",
        ]),
        env=env,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"Synthetic Phase-1 build failed:\n{proc.stderr}")

    gen_matches = list((target_dir / "debug" / "build").rglob("gen.rs"))
    src_out = gen_matches[0].parent
    frozen_out = work_dir / "synth_frozen_out"
    shutil.copytree(src_out, frozen_out)
    (crate_dir / "build.rs").unlink()

    replay_out = work_dir / "synth_replay_out"
    replay_out.mkdir(parents=True, exist_ok=True)
    clean_env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": os.environ.get("HOME", "/tmp"),
        "OUT_DIR": str(frozen_out),
        "SYNTH_STAMP": "frozen_2026",
    }
    p2 = run_cmd(
        [
            rustc_bin, "--crate-name", "synth_outdir", "--edition=2021",
            "--crate-type=lib", "--cfg", "synth_phase1_ok",
            "--emit=mir,metadata,link",
            "--out-dir", str(replay_out),
            str(crate_dir / "src" / "lib.rs"),
        ],
        cwd=replay_out,
        env=clean_env,
    )
    if p2.returncode != 0:
        raise RuntimeError(f"Synthetic frozen replay failed:\n{p2.stderr}")

    cons_rs = replay_out / "use_synth.rs"
    cons_rs.write_text(
        'extern crate synth_outdir;\n'
        'fn main() { let (s, m) = synth_outdir::stamp_and_magic(); println!("{}:{:#x}", s, m); }\n'
    )
    cons_bin = replay_out / "use_synth"
    p_link = run_cmd([
        rustc_bin, "--edition=2021", str(cons_rs),
        "--extern", f"synth_outdir={replay_out / 'libsynth_outdir.rlib'}",
        "-o", str(cons_bin),
    ])
    if p_link.returncode != 0:
        raise RuntimeError(f"Synthetic consumer link failed:\n{p_link.stderr}")
    p_run = run_cmd([str(cons_bin)])
    return {
        "build_rs_deleted_before_replay": not (crate_dir / "build.rs").exists(),
        "frozen_out_files": [p.name for p in frozen_out.iterdir()],
        "replay_rc": p2.returncode,
        "consumer_rc": p_run.returncode,
        "consumer_stdout": p_run.stdout.strip(),
    }


def test_single_invocation_certifying_build(zerocopy_dir: Path, manifest: dict, work_dir: Path) -> dict:
    rustc_bin = manifest["rustc_bin"]
    regimes = [
        ("M0_default_opt3", ["-C", "opt-level=3"]),
        ("M1_mir0_opt3", ["-Z", "mir-opt-level=0", "-C", "opt-level=3"]),
        ("M2_mir0_preserve_ub_opt3", ["-Z", "mir-opt-level=0", "-Z", "mir-preserve-ub=yes", "-C", "opt-level=3"]),
        ("M3_mir0_preserve_ub_ubchecks_opt3", ["-Z", "mir-opt-level=0", "-Z", "mir-preserve-ub=yes", "-Z", "ub-checks=yes", "-C", "opt-level=3"]),
    ]

    clean_env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "HOME": os.environ.get("HOME", "/tmp"),
    }
    clean_env.update(manifest["frozen_envs"])
    zc_args = [
        str(zerocopy_dir / "src" / "lib.rs") if a == "src/lib.rs" else a
        for a in manifest["cleaned_args"]
    ]
    bench_rs = work_dir / "bench_zerocopy.rs"
    bench_rs.write_text(BENCH_RS)

    results = {}
    for name, flags in regimes:
        rdir = work_dir / f"regime_{name}"
        rdir.mkdir(parents=True, exist_ok=True)
        t0 = time.monotonic()
        p_zc = run_cmd(
            [rustc_bin, *zc_args, *flags, "--emit=mir,llvm-ir,link", "--out-dir", str(rdir)],
            cwd=rdir,
            env=clean_env,
        )
        zc_compile_s = time.monotonic() - t0
        if p_zc.returncode != 0:
            raise RuntimeError(f"zerocopy regime {name} failed:\n{p_zc.stderr}")

        zc_mir = (rdir / "zerocopy.mir").read_text(errors="replace")
        zc_ll = (rdir / "zerocopy.ll").read_text(errors="replace")
        zc_rlib = rdir / "libzerocopy.rlib"

        bdir = rdir / "bench"
        bdir.mkdir(parents=True, exist_ok=True)
        t1 = time.monotonic()
        p_b = run_cmd(
            [
                rustc_bin, "--crate-name", "bench_zerocopy", "--edition=2021",
                "--crate-type=bin", *flags, "--emit=mir,llvm-ir,link",
                "--extern", f"zerocopy={zc_rlib}",
                "--out-dir", str(bdir), str(bench_rs),
            ],
            cwd=bdir,
            env={"PATH": clean_env["PATH"], "HOME": clean_env["HOME"]},
        )
        bench_compile_s = time.monotonic() - t1
        if p_b.returncode != 0:
            raise RuntimeError(f"bench regime {name} failed:\n{p_b.stderr}")

        b_bin = bdir / "bench_zerocopy"
        b_mir = (bdir / "bench_zerocopy.mir").read_text(errors="replace")
        b_ll = (bdir / "bench_zerocopy.ll").read_text(errors="replace")
        m_fn = re.search(r"define[^\n]*scan_and_checksum[^\n]*\{.*?\n\}", b_ll, re.DOTALL)
        scan_ir_lines = len(m_fn.group(0).splitlines()) if m_fn else -1

        times_ms = []
        checksum = None
        for _ in range(9):
            pr = run_cmd([str(b_bin)])
            if pr.returncode != 0:
                raise RuntimeError(f"bench run failed: {pr.stderr}")
            m = re.search(r"checksum=(0x[0-9a-f]+)\s+elapsed_ms=([0-9.]+)", pr.stdout)
            if not m:
                raise RuntimeError(f"unexpected bench output: {pr.stdout}")
            checksum = m.group(1)
            times_ms.append(float(m.group(2)))

        results[name] = {
            "flags": flags,
            "zerocopy": {
                "rc": p_zc.returncode,
                "compile_s": round(zc_compile_s, 3),
                "rlib_bytes": zc_rlib.stat().st_size,
                "mir_bytes": (rdir / "zerocopy.mir").stat().st_size,
                "mir_place_mentions": zc_mir.count("PlaceMention("),
                "ll_lines": len(zc_ll.splitlines()),
                "ll_defines": sum(1 for l in zc_ll.splitlines() if l.startswith("define ")),
            },
            "bench": {
                "rc": p_b.returncode,
                "compile_s": round(bench_compile_s, 3),
                "bin_bytes": b_bin.stat().st_size,
                "text_bytes": parse_text_section_size(b_bin),
                "mir_place_mentions": b_mir.count("PlaceMention("),
                "ll_lines": len(b_ll.splitlines()),
                "ll_defines": sum(1 for l in b_ll.splitlines() if l.startswith("define ")),
                "scan_and_checksum_ll_lines": scan_ir_lines,
                "checksum": checksum,
                "median_ms": round(statistics.median(times_ms), 3),
                "min_ms": round(min(times_ms), 3),
                "max_ms": round(max(times_ms), 3),
            },
        }
    return results


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--zerocopy-dir", required=True, type=Path, help="Path to zerocopy crate root")
    args = ap.parse_args()

    rustc_ver = run_cmd(["rustc", "--version"]).stdout.strip()
    with tempfile.TemporaryDirectory(prefix="phase2_replay_") as td:
        work_dir = Path(td)
        manifest = capture_phase1_zerocopy(args.zerocopy_dir.resolve(), work_dir)
        replay = test_frozen_replay(args.zerocopy_dir.resolve(), manifest, work_dir)
        synth = test_synthetic_outdir_replay(manifest["rustc_bin"], work_dir)
        cert = test_single_invocation_certifying_build(args.zerocopy_dir.resolve(), manifest, work_dir)
        print(json.dumps({
            "rustc_version": rustc_ver,
            "phase1_capture": {
                "build_directives_count": manifest["build_directives_count"],
                "build_directives_sample": manifest["build_directives_sample"],
                "out_dir_files": manifest["out_dir_files"],
                "effective_cfgs": manifest["effective_cfgs"],
                "effective_check_cfgs_count": manifest["effective_check_cfgs_count"],
            },
            "part_a_zerocopy_frozen_replay": replay,
            "part_a_synthetic_outdir_replay": synth,
            "part_b_single_invocation_certifying_build": cert,
        }, indent=2))


if __name__ == "__main__":
    main()
