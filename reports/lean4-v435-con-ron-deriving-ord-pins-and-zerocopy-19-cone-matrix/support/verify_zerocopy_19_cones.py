#!/usr/bin/env python3
"""Batch export and verification harness for all 19 google/zerocopy proof units.

Runs `cargo-anneal verify --export-lean-lib` (falling back to compiling
`<artifacts>/authored/Proof.lean` into `<artifacts>/lean-lib/Proof.olean` when
`cargo-anneal`'s internal `nanoda_bin` audit crashes after Lean elaboration),
exports `Proof -- Proof.verify` via `leanexport 3.1.0`, and measures exact
wall time, peak RSS, and VmPeak across:
  - `con-ron --verified --jobs=1`
  - `con-ron --verified` (default `-j`)
  - optional `--con-ron-master --verified --jobs=1`
  - `leanchecker --from-export` (`addDeclCore` NDJSON replay)
  - `nanoda_bin`
"""
import argparse
import json
import os
import subprocess
import sys
import threading
import time
from pathlib import Path


def measure_child_direct(argv, env=None, timeout=300):
    t0 = time.monotonic()
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
    vm_peak_kb = 0
    vm_hwm_kb = 0
    status_path = Path(f"/proc/{p.pid}/status")
    stop_ev = threading.Event()

    def poller():
        nonlocal vm_peak_kb, vm_hwm_kb
        while not stop_ev.is_set():
            try:
                for line in status_path.read_text().splitlines():
                    if line.startswith("VmPeak:"):
                        vm_peak_kb = max(vm_peak_kb, int(line.split()[1]))
                    elif line.startswith("VmHWM:"):
                        vm_hwm_kb = max(vm_hwm_kb, int(line.split()[1]))
            except OSError:
                pass
            stop_ev.wait(0.005)

    th = threading.Thread(target=poller, daemon=True)
    th.start()
    out_chunks, err_chunks = [], []
    t_out = threading.Thread(target=lambda: out_chunks.append(p.stdout.read()), daemon=True)
    t_err = threading.Thread(target=lambda: err_chunks.append(p.stderr.read()), daemon=True)
    t_out.start()
    t_err.start()
    deadline = t0 + timeout
    rc, ru, timed_out = None, None, False
    while True:
        pid, status, rusage = os.wait4(p.pid, os.WNOHANG)
        if pid == p.pid:
            rc = os.waitstatus_to_exitcode(status)
            ru = rusage
            break
        if time.monotonic() > deadline:
            p.kill()
            os.wait4(p.pid, 0)
            timed_out = True
            rc = -1
            break
        time.sleep(0.005)
    stop_ev.set()
    th.join(timeout=1)
    t_out.join(timeout=2)
    t_err.join(timeout=2)
    rss_kb = max(ru.ru_maxrss if ru else 0, vm_hwm_kb)
    return {
        "rc": rc,
        "timeout": timed_out,
        "wall_s": round(time.monotonic() - t0, 4),
        "user_s": round(ru.ru_utime, 4) if ru else None,
        "sys_s": round(ru.ru_stime, 4) if ru else None,
        "rss_mib": round(rss_kb / 1024.0, 2),
        "vm_peak_mib": round(vm_peak_kb / 1024.0, 2) if vm_peak_kb else None,
        "stdout": "".join(out_chunks).strip()[:300],
        "stderr": "".join(err_chunks).strip()[:300],
    }


def count_ndjson_decls(ndjson_path):
    lines = decls = 0
    kinds = {}
    with open(ndjson_path, "r") as f:
        for line in f:
            if not line.strip():
                continue
            lines += 1
            obj = json.loads(line)
            for k in ("def", "thm", "opaque", "axiom", "inductive", "quot"):
                if k in obj:
                    decls += 1
                    kinds[k] = kinds.get(k, 0) + 1
                    break
    return lines, decls, kinds


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--proofs-dir", required=True, help="Path to zerocopy/proofs/")
    ap.add_argument("--cargo-anneal", required=True, help="Path to cargo-anneal binary")
    ap.add_argument("--capture", required=True, help="Path to anneal-rustc-capture binary")
    ap.add_argument("--sysroot", required=True, help="Path to rustc sysroot paired with --capture")
    ap.add_argument("--lean-bin", required=True, help="Path to Lean v4.35.0 bin/ directory")
    ap.add_argument("--con-ron-master", default="", help="Optional second con-ron binary")
    ap.add_argument("--work-dir", required=True, help="Scratch directory for artifacts, olean cache, and NDJSON")
    ap.add_argument("--json-out", required=True, help="Output JSON matrix path")
    ap.add_argument("--units", default="", help="Optional comma-separated subset of unit directory names")
    args = ap.parse_args()

    proofs_dir = Path(args.proofs_dir)
    lean_bin = Path(args.lean_bin)
    work_dir = Path(args.work_dir)
    artifacts_root = work_dir / "zc_artifacts"
    olean_cache = work_dir / "zc_olean_cache"
    ndjson_root = work_dir / "zc_ndjson"
    for d in (artifacts_root, olean_cache, ndjson_root):
        d.mkdir(parents=True, exist_ok=True)

    units = sorted(d.name for d in proofs_dir.iterdir() if d.is_dir())
    if args.units:
        want = set(args.units.split(","))
        units = [u for u in units if u in want]

    results = {}
    json_out = Path(args.json_out)

    for idx, unit in enumerate(units, 1):
        req_path = proofs_dir / unit / "request.json"
        req = json.loads(req_path.read_text())
        thm = req["proof"]["theorem"]
        art_dir = artifacts_root / unit
        lean_lib = art_dir / "lean-lib"
        proof_olean = lean_lib / "Proof.olean"
        print(f"[{idx:02d}/{len(units)}] {unit} (thm={thm})", flush=True)

        if not proof_olean.exists():
            pv = subprocess.run([
                args.cargo_anneal, "verify",
                "--request", str(req_path),
                "--capture", args.capture,
                "--sysroot", args.sysroot,
                "--lean", str(lean_bin / "lean"),
                "--allow-unpinned-lean",
                "--olean-cache-dir", str(olean_cache),
                "--artifacts", str(art_dir),
                "--overwrite-artifacts",
                "--export-lean-lib",
                "--format", "json",
            ], capture_output=True, text=True, timeout=600)
            if not proof_olean.exists() and (lean_lib / "Expected.olean").exists():
                # Elaborate Proof.lean directly if internal nanoda_bin audit aborted
                env_c = os.environ.copy()
                env_c["LEAN_PATH"] = f"{lean_lib}:{lean_bin.parent / 'lib' / 'lean'}"
                pl = subprocess.run(
                    [str(lean_bin / "lean"), "-R", str(art_dir / "authored"), "-o", str(proof_olean), str(art_dir / "authored" / "Proof.lean")],
                    capture_output=True, text=True, env=env_c, timeout=300
                )
                if pl.returncode != 0:
                    results[unit] = {"stage": "lean_proof", "rc": pl.returncode, "stdout": pl.stdout[:400]}
                    json_out.write_text(json.dumps(results, indent=2))
                    continue
            elif not proof_olean.exists():
                results[unit] = {"stage": "verify", "rc": pv.returncode, "stdout": pv.stdout[:400], "stderr": pv.stderr[:400]}
                json_out.write_text(json.dumps(results, indent=2))
                continue

        ndjson_path = ndjson_root / f"{unit}.ndjson"
        env_lean = os.environ.copy()
        env_lean["LEAN_PATH"] = f"{lean_lib}:{lean_bin.parent / 'lib' / 'lean'}"
        pe = subprocess.run([str(lean_bin / "leanexport"), "Proof", "--", thm], capture_output=True, text=True, env=env_lean, timeout=300)
        assert pe.returncode == 0, f"leanexport failed on {unit}: {pe.stderr[:200]}"
        ndjson_path.write_text(pe.stdout)
        ndjson_lines, decl_count, decl_kinds = count_ndjson_decls(ndjson_path)

        ncfg = ndjson_root / f"{unit}_nanoda.json"
        ncfg.write_text(json.dumps({
            "export_file_path": str(ndjson_path), "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True, "nat_extension": True, "string_extension": True,
        }))

        rec = {
            "theorem": thm,
            "ndjson_bytes": ndjson_path.stat().st_size,
            "ndjson_lines": ndjson_lines,
            "decl_count": decl_count,
            "decl_kinds": decl_kinds,
            "con_ron_j1": measure_child_direct([str(lean_bin / "con-ron"), "--verified", "--jobs=1", str(ndjson_path)]),
            "con_ron_default_j": measure_child_direct([str(lean_bin / "con-ron"), "--verified", str(ndjson_path)]),
            "leanchecker_from_export": measure_child_direct([str(lean_bin / "leanchecker"), "--from-export", str(ndjson_path)]),
            "nanoda_bin": measure_child_direct([str(lean_bin / "nanoda_bin"), str(ncfg)]),
        }
        if args.con_ron_master and Path(args.con_ron_master).exists():
            rec["con_ron_master_j1"] = measure_child_direct([args.con_ron_master, "--verified", "--jobs=1", str(ndjson_path)])
        results[unit] = rec
        json_out.write_text(json.dumps(results, indent=2))
        print(f"  bytes={rec['ndjson_bytes']:,} decls={decl_count} cr1={rec['con_ron_j1']['rc']} lc={rec['leanchecker_from_export']['rc']} nanoda={rec['nanoda_bin']['rc']}", flush=True)


if __name__ == "__main__":
    main()
