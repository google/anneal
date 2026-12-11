#!/usr/bin/env python3
"""Standalone probe: build reproducibility and glibc vs. static-PIE musl
multi-core scaling benchmark for leanprover/con-ron (--no-default-features,
overflow-checks=true).

Usage:
    python3 -B probe_repro_and_musl_scaling.py \
        --con-ron-repo /path/to/con-ron \
        --rev dd8d8218892c871276b1e569d3decbb368bba1b6 \
        --cone zc01=/path/to/zc01.ndjson \
        --cone Init=/path/to/Init.ndjson \
        --jobs 1,2,4,8 \
        --json-out /tmp/con_ron_repro_musl.json
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import tempfile
import time


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def build_con_ron(repo_dir: pathlib.Path, target_dir: pathlib.Path, target: str | None,
                  epoch: int, rustup_home: str | None, strip_build_id: bool = True) -> pathlib.Path:
    env = os.environ.copy()
    env["CARGO_INCREMENTAL"] = "0"
    env["CARGO_TARGET_DIR"] = str(target_dir)
    env["SOURCE_DATE_EPOCH"] = str(epoch)
    flags = [
        f"--remap-path-prefix={repo_dir}=/src",
        f"--remap-path-prefix={target_dir}=/target",
        "-C", "codegen-units=1",
    ]
    if rustup_home:
        flags.append(f"--remap-path-prefix={rustup_home}=/rustup")
    cmd = ["cargo", "build", "--release", "-p", "con-ron", "--no-default-features"]
    if target == "x86_64-unknown-linux-musl":
        flags.extend([
            "-C", "target-feature=+crt-static",
            "-C", "linker=rust-lld",
            "-C", "link-self-contained=yes",
        ])
        if strip_build_id:
            flags.extend(["-C", "link-arg=--build-id=none"])
        cmd.extend(["--target", target])
        out_bin = target_dir / target / "release/con-ron"
    else:
        if strip_build_id:
            flags.extend(["-C", "link-arg=-Wl,--build-id=none"])
        out_bin = target_dir / "release/con-ron"
    env["RUSTFLAGS"] = " ".join(flags)
    subprocess.run(cmd, cwd=repo_dir, env=env, check=True)
    return out_bin


def run_timed(bin_path: pathlib.Path, cone_path: pathlib.Path, jobs: int) -> dict:
    cmd = ["/usr/bin/time", "-v", str(bin_path), "--verified", f"--jobs={jobs}", str(cone_path)]
    t0 = time.monotonic()
    res = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
    wall = time.monotonic() - t0
    rss_m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", res.stderr)
    usr_m = re.search(r"User time \(seconds\):\s*([\d.]+)", res.stderr)
    sys_m = re.search(r"System time \(seconds\):\s*([\d.]+)", res.stderr)
    rss_kib = int(rss_m.group(1)) if rss_m else -1
    return {
        "rc": res.returncode,
        "wall_s": round(wall, 4),
        "user_s": float(usr_m.group(1)) if usr_m else -1.0,
        "sys_s": float(sys_m.group(1)) if sys_m else -1.0,
        "rss_mib": round(rss_kib / 1024.0, 2) if rss_kib >= 0 else -1.0,
        "stdout": res.stdout.strip().splitlines()[0] if res.stdout.strip() else "",
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--con-ron-repo", type=pathlib.Path, required=True)
    ap.add_argument("--rev", required=True)
    ap.add_argument("--cone", action="append", default=[], help="name=/path/to/file.ndjson")
    ap.add_argument("--jobs", default="1,2,4,8")
    ap.add_argument("--json-out", type=pathlib.Path)
    args = ap.parse_args()

    jobs_list = [int(x) for x in args.jobs.split(",") if x.strip()]
    rustup_home = os.environ.get("RUSTUP_HOME")
    out = {"rev": args.rev, "reproducibility": {}, "benchmarks": []}

    with tempfile.TemporaryDirectory(prefix="conron_repro_") as td:
        base = pathlib.Path(td)
        dir_a = base / "dirA"
        dir_b = base / "dirB_longer_path_name"
        for wt in (dir_a, dir_b):
            subprocess.run(["git", "-C", str(args.con_ron_repo), "worktree", "add", "--detach", str(wt), args.rev],
                           check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        try:
            bins = {}
            for label, target in [("glibc", None), ("musl_static_pie", "x86_64-unknown-linux-musl")]:
                bin_a = build_con_ron(dir_a, base / f"tA_{label}", target, 1700000000, rustup_home)
                bin_b = build_con_ron(dir_b, base / f"tB_{label}", target, 1800000000, rustup_home)
                sha_a, sha_b = sha256_file(bin_a), sha256_file(bin_b)
                out["reproducibility"][label] = {
                    "size_bytes": bin_a.stat().st_size,
                    "sha256_dirA": sha_a,
                    "sha256_dirB": sha_b,
                    "bit_for_bit_identical": sha_a == sha_b,
                }
                print(f"[repro] {label:16s} identical={sha_a == sha_b} size={bin_a.stat().st_size:,} sha256={sha_a}")
                bins[label] = bin_a

            for spec in args.cone:
                cname, cpath = spec.split("=", 1)
                for label, bpath in bins.items():
                    for j in jobs_list:
                        r = run_timed(bpath, pathlib.Path(cpath), j)
                        r.update({"target": label, "cone": cname, "jobs": j})
                        out["benchmarks"].append(r)
                        print(f"[bench] {label:16s} {cname:6s} -j{j} rc={r['rc']} wall={r['wall_s']:7.3f}s usr={r['user_s']:.2f}s sys={r['sys_s']:.2f}s rss={r['rss_mib']:.1f}MiB")
        finally:
            for wt in (dir_a, dir_b):
                subprocess.run(["git", "-C", str(args.con_ron_repo), "worktree", "remove", "--force", str(wt)],
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    if args.json_out:
        args.json_out.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
