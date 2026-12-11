#!/usr/bin/env python3
"""Parameterized reproduction benchmark for real-scale google/zerocopy MIR-to-NDJSON
serialization and con-ron --verified vs. nanoda_bin 0.4.19 checker scaling across
6 MB, ~24 MB, ~100 MB, ~346 MB (Init.Prelude), and ~415 MB cones.
"""
import argparse
import json
import os
import shlex
import subprocess
import sys
import tempfile
import threading
import time

sys.dont_write_bytecode = True


def measure_cmd(cmd, env=None, cwd=None, timeout=600, ulimit_v_kb=None):
    full_cmd = ["/usr/bin/time", "-v"] + cmd
    if ulimit_v_kb is not None:
        quoted = " ".join(shlex.quote(c) for c in full_cmd)
        run_args = ["bash", "-c", f"ulimit -v {ulimit_v_kb}; exec {quoted}"]
    else:
        run_args = full_cmd
    t0 = time.monotonic()
    proc = subprocess.Popen(run_args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    peak_vm_kb = 0
    stop = threading.Event()

    def poll():
        nonlocal peak_vm_kb
        while not stop.is_set():
            pids = [proc.pid]
            try:
                for c in open(f"/proc/{proc.pid}/task/{proc.pid}/children").read().split():
                    if c.isdigit():
                        pids.append(int(c))
            except Exception:
                pass
            for pid in pids:
                try:
                    for line in open(f"/proc/{pid}/status"):
                        if line.startswith("VmPeak:"):
                            val = int(line.split()[1])
                            if val > peak_vm_kb:
                                peak_vm_kb = val
                            break
                except Exception:
                    pass
            time.sleep(0.015)

    th = threading.Thread(target=poll, daemon=True)
    th.start()
    so, se = proc.communicate(timeout=timeout)
    stop.set()
    th.join(timeout=1.0)
    wall = round(time.monotonic() - t0, 3)
    rss_kb = -1
    for line in se.splitlines():
        if "Maximum resident set size (kbytes):" in line:
            rss_kb = int(line.split(":")[-1].strip())
            break
    return {"rc": proc.returncode, "wall_s": wall, "rss_kb": rss_kb, "vm_peak_kb": peak_vm_kb, "stdout": so.strip()[:200]}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nightly-toolchain", required=True, help="Path to nightly rustc toolchain sysroot")
    ap.add_argument("--lean-bin", required=True, help="Path to Lean v4.35.0 bin directory (containing lean, leanexport, con-ron, nanoda_bin)")
    ap.add_argument("--zerocopy-dir", required=True, help="Path to zerocopy crate directory (containing Cargo.toml)")
    ap.add_argument("--skip-large", action="store_true", help="Skip ~100 MB, ~346 MB, and ~415 MB stress tiers")
    ap.add_argument("--json-out", default=None, help="Optional JSON output path")
    args = ap.parse_args()

    here = os.path.dirname(os.path.abspath(__file__))
    rustc = os.path.join(args.nightly_toolchain, "bin", "rustc")
    cargo = os.path.join(args.nightly_toolchain, "bin", "cargo")
    libdir = os.path.join(args.nightly_toolchain, "lib")
    rlibdir = os.path.join(args.nightly_toolchain, "lib", "rustlib", "x86_64-unknown-linux-gnu", "lib")
    lean = os.path.join(args.lean_bin, "lean")
    leanexport = os.path.join(args.lean_bin, "leanexport")
    con_ron = os.path.join(args.lean_bin, "con-ron")
    nanoda = os.path.join(args.lean_bin, "nanoda_bin")

    results = {}
    with tempfile.TemporaryDirectory(prefix="zc_ndjson_bench_") as td:
        # 1. Build MirBase.ndjson
        base_dir = os.path.join(td, "mir_base")
        os.makedirs(base_dir)
        base_lean = os.path.join(base_dir, "MirBase.lean")
        open(base_lean, "w").write(open(os.path.join(here, "MirBase.lean")).read())
        subprocess.run([lean, "-o", os.path.join(base_dir, "MirBase.olean"), base_lean], cwd=base_dir, check=True)
        base_ndjson = os.path.join(base_dir, "MirBase.ndjson")
        env_le = os.environ.copy()
        env_le["PATH"] = f"{args.lean_bin}:/usr/bin:/bin"
        env_le["LEAN_PATH"] = base_dir
        with open(base_ndjson, "wb") as bf:
            subprocess.run([leanexport, "MirBase"], env=env_le, stdout=bf, check=True)

        # 2. Build zc_mir_ndjson_driver
        drv_bin = os.path.join(td, "zc_mir_ndjson_driver")
        subprocess.run([
            rustc, "--edition=2024", "-O", "-L", rlibdir,
            "-C", f"link-arg=-Wl,-rpath,{libdir}",
            "-C", f"link-arg=-Wl,-rpath,{rlibdir}",
            os.path.join(here, "zc_mir_ndjson_driver.rs"), "-o", drv_bin,
        ], check=True)

        # 3. Emit default zerocopy (100, 1000, ALL) + 100 shards
        out_def = os.path.join(td, "zc_default")
        stats_def = os.path.join(td, "stats_default.json")
        env = os.environ.copy()
        env.update({
            "RUSTC": rustc, "RUSTC_WRAPPER": drv_bin,
            "CARGO_TARGET_DIR": os.path.join(td, "tgt_default"),
            "PROBE_CRATE_FILTER": "zerocopy",
            "NDJSON_BASE": base_ndjson, "NDJSON_OUT_DIR": out_def,
            "NDJSON_STATS_OUT": stats_def, "NDJSON_LIMITS": "100,1000,0",
            "NDJSON_REPLICAS": "1", "NDJSON_SHARD_COUNT": "100",
        })
        subprocess.run([cargo, "build", "--lib", "--offline"], cwd=args.zerocopy_dir, env=env, check=True)
        st = json.load(open(stats_def))
        results["default_emission"] = st

        all_p = st["runs"][-1]["path"]
        bench = {}
        for j in (1, 2, 4):
            bench[f"con_ron_j{j}"] = measure_cmd([con_ron, "--verified", f"--jobs={j}", all_p])
        ncfg = os.path.join(td, "nanoda.json")
        json.dump({"export_file_path": all_p, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": True, "nat_extension": False, "string_extension": False, "print_success_message": True}, open(ncfg, "w"))
        bench["nanoda_bin"] = measure_cmd([nanoda, ncfg])
        results["default_all_checkers"] = bench

        if not args.skip_large:
            large = {}
            for rep_n, tag in [(4, "x4"), (18, "x18"), (72, "x72")]:
                od = os.path.join(td, tag)
                sp = os.path.join(td, f"{tag}.json")
                env2 = os.environ.copy()
                env2.update({
                    "RUSTC": rustc, "RUSTC_WRAPPER": drv_bin,
                    "CARGO_TARGET_DIR": os.path.join(td, f"tgt_{tag}"),
                    "PROBE_CRATE_FILTER": "zerocopy",
                    "NDJSON_BASE": base_ndjson, "NDJSON_OUT_DIR": od,
                    "NDJSON_STATS_OUT": sp, "NDJSON_LIMITS": "",
                    "NDJSON_REPLICAS": str(rep_n), "NDJSON_SHARD_COUNT": "0",
                })
                subprocess.run([cargo, "build", "--lib", "--offline", "--all-features"], cwd=args.zerocopy_dir, env=env2, check=True)
                rr = json.load(open(sp))["replica_run"]
                rp = rr["path"]
                tier = {"emission": rr, "con_ron": {}}
                for j in (1, 2, 4):
                    tier["con_ron"][f"j{j}"] = measure_cmd([con_ron, "--verified", f"--jobs={j}", rp])
                nc = os.path.join(td, f"nanoda_{tag}.json")
                json.dump({"export_file_path": rp, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": True, "nat_extension": False, "string_extension": False, "print_success_message": True}, open(nc, "w"))
                tier["nanoda_bin"] = measure_cmd([nanoda, nc])
                large[tag] = tier
            results["scaled_tiers"] = large

    if args.json_out:
        with open(args.json_out, "w") as f:
            json.dump(results, f, indent=2)
    else:
        print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
