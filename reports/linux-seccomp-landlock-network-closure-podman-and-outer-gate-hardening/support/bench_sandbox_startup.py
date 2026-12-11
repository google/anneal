#!/usr/bin/env python3
"""Benchmark per-invocation startup latency: direct vs Landlock+seccomp vs bwrap vs rootless podman.

Usage:
  python3 bench_sandbox_startup.py --harness /tmp/landlock_seccomp_harness [--podman-image ubuntu:24.04]
"""
import argparse
import shutil
import statistics
import subprocess
import time


def bench(name, cmd, iters):
    rc = subprocess.run(cmd).returncode
    if rc != 0:
        print(f"{name:30s} FAILED warmup rc={rc}")
        return
    times = []
    for _ in range(iters):
        t0 = time.perf_counter()
        rc = subprocess.run(cmd).returncode
        t1 = time.perf_counter()
        if rc != 0:
            raise RuntimeError(f"{name} failed rc={rc}")
        times.append((t1 - t0) * 1000.0)
    times.sort()
    p95 = times[min(len(times) - 1, int(0.95 * len(times)))]
    print(
        f"{name:30s} n={iters:2d} min={times[0]:7.2f}ms "
        f"median={statistics.median(times):7.2f}ms p95={p95:7.2f}ms max={times[-1]:7.2f}ms"
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--harness", required=True, help="Path to compiled landlock_seccomp_harness")
    ap.add_argument("--podman-image", default=None, help="Optional local OCI image ID/tag for rootless podman")
    ap.add_argument("--iters", type=int, default=15)
    ap.add_argument("--podman-iters", type=int, default=10)
    args = ap.parse_args()

    bench("direct_true", ["/bin/true"], args.iters)
    bench("landlock_seccomp_true", [args.harness, "--std-sys-ro", "--", "/bin/true"], args.iters)
    if shutil.which("bwrap"):
        bench(
            "bwrap_unshare_all_true",
            [
                "bwrap", "--unshare-all", "--new-session", "--die-with-parent",
                "--ro-bind", "/usr", "/usr",
                "--symlink", "usr/bin", "/bin",
                "--symlink", "usr/lib", "/lib",
                "--symlink", "usr/lib64", "/lib64",
                "--", "/bin/true",
            ],
            args.iters,
        )
    if args.podman_image and shutil.which("podman"):
        bench(
            "podman_rootless_ro_netnone",
            ["podman", "run", "--rm", "--network=none", "--read-only", args.podman_image, "/bin/true"],
            args.podman_iters,
        )


if __name__ == "__main__":
    main()
