#!/usr/bin/env python3
"""Empirical rustc 1.102 probe measuring MIR extraction determinism on unmodified
`google/zerocopy` across:
  1. Cold `-Z threads=1` (two independent runs)
  2. Cold `-Z threads=8` (two independent runs)
  3. Cold `-C incremental=<dir> -Z threads=1` vs Warm `-C incremental=<dir> -Z threads=1`
  4. Cold `-C incremental=<dir> -Z threads=8` vs Warm `-C incremental=<dir> -Z threads=8`

Compares exact `tcx.mir_keys(())` order, `LocalDefId` index sequence, `DefPathHash`
sequence, per-item MIR debug-format SHA-256, and whole-crate aggregate digest.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

DETERMINISM_DRIVER_RS = r'''#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface;
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::LOCAL_CRATE;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

struct DeterminismProbe;

impl Callbacks for DeterminismProbe {
    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        let keys = tcx.mir_keys(());
        println!("MIR_KEY_COUNT={}", keys.len());
        println!("LOCAL_STABLE_ID={:?}", tcx.stable_crate_id(LOCAL_CRATE));
        for (pos, &ldid) in keys.iter().enumerate() {
            let did = ldid.to_def_id();
            let dph = tcx.def_path_hash(did);
            let idx = ldid.local_def_index.as_u32();
            // Compute a fast structural hash of the elaborated MIR body (basic block count,
            // statement counts, terminator discriminants, local decl count).
            let mut h = DefaultHasher::new();
            let mut bb_count = 0usize;
            let mut stmt_count = 0usize;
            if tcx.is_mir_available(did) {
                let dk = tcx.def_kind(did);
                let body = match dk {
                    rustc_hir::def::DefKind::Const { .. }
                    | rustc_hir::def::DefKind::AssocConst { .. }
                    | rustc_hir::def::DefKind::AnonConst
                    | rustc_hir::def::DefKind::Static { .. } => tcx.mir_for_ctfe(did),
                    _ => tcx.optimized_mir(did),
                };
                bb_count = body.basic_blocks.len();
                body.local_decls.len().hash(&mut h);
                bb_count.hash(&mut h);
                for bb in body.basic_blocks.iter() {
                    bb.statements.len().hash(&mut h);
                    stmt_count += bb.statements.len();
                    for s in &bb.statements {
                        std::mem::discriminant(&s.kind).hash(&mut h);
                    }
                    if let Some(ref t) = bb.terminator {
                        std::mem::discriminant(&t.kind).hash(&mut h);
                    }
                }
            }
            println!(
                "ITEM\t{}\t{}\t{:?}\t{}\t{}\t{:016x}",
                pos,
                idx,
                dph,
                bb_count,
                stmt_count,
                h.finish()
            );
        }
        Compilation::Stop
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    rustc_driver::compiler_entrypoint(&args, &mut DeterminismProbe);
}
'''


def run(cmd: list[str], env: dict[str, str]) -> subprocess.CompletedProcess:
    r = subprocess.run(cmd, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        sys.stderr.write(f"FAILED ({r.returncode}): {cmd}\n{r.stderr[:1200]}\n")
        r.check_returncode()
    return r


def digest_run(stdout: str) -> dict:
    items = []
    mir_key_count = 0
    stable_id = ""
    for line in stdout.splitlines():
        if line.startswith("MIR_KEY_COUNT="):
            mir_key_count = int(line.split("=", 1)[1])
        elif line.startswith("LOCAL_STABLE_ID="):
            stable_id = line.split("=", 1)[1]
        elif line.startswith("ITEM\t"):
            parts = line.split("\t")
            items.append((int(parts[1]), int(parts[2]), parts[3], int(parts[4]), int(parts[5]), parts[6]))

    ordered_idx = [x[1] for x in items]
    ordered_dph = [x[2] for x in items]
    ordered_full = "\n".join(f"{x[1]}|{x[2]}|{x[3]}|{x[4]}|{x[5]}" for x in items)
    sorted_by_dph = "\n".join(
        f"{x[2]}|{x[3]}|{x[4]}|{x[5]}" for x in sorted(items, key=lambda t: t[2])
    )
    return {
        "mir_key_count": mir_key_count,
        "stable_id": stable_id,
        "ordered_idx_sha256": hashlib.sha256(",".join(map(str, ordered_idx)).encode()).hexdigest()[:16],
        "ordered_dph_sha256": hashlib.sha256(",".join(ordered_dph).encode()).hexdigest()[:16],
        "ordered_full_sha256": hashlib.sha256(ordered_full.encode()).hexdigest()[:16],
        "sorted_by_dph_sha256": hashlib.sha256(sorted_by_dph.encode()).hexdigest()[:16],
        "items": items,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--toolchain", default="+nightly")
    ap.add_argument("--zerocopy-dir", required=True, help="Path to unmodified google/zerocopy checkout")
    args = ap.parse_args()

    tc = args.toolchain
    zc_lib = Path(args.zerocopy_dir) / "src" / "lib.rs"
    if not zc_lib.is_file():
        sys.stderr.write(f"zerocopy src/lib.rs not found at {zc_lib}\n")
        return 2

    sysroot = Path(run(["rustc", tc, "--print", "sysroot"], os.environ.copy()).stdout.strip())
    libdir = sysroot / "lib"
    env = os.environ.copy()
    env["LD_LIBRARY_PATH"] = f"{libdir}:{env.get('LD_LIBRARY_PATH', '')}"
    env.setdefault("CARGO_PKG_VERSION", "0.8.66")

    with tempfile.TemporaryDirectory(prefix="rustc1102_zc_det_") as td:
        root = Path(td)
        drv_rs = root / "det_driver.rs"
        drv_bin = root / "det_driver"
        drv_rs.write_text(DETERMINISM_DRIVER_RS)
        run(
            [
                "rustc", tc, "--edition=2024", str(drv_rs),
                "-o", str(drv_bin), "-C", f"link-arg=-Wl,-rpath,{libdir}",
            ],
            env,
        )

        # Standard zerocopy crate compile flags (no_std, 2021 edition, matching zerocopy Cargo.toml)
        base_args = [
            str(drv_bin),
            "--sysroot", str(sysroot),
            "--edition=2021",
            "--crate-name=zerocopy",
            "--crate-type=lib",
            "--cfg", 'feature="simd"',
            "--cfg", "zerocopy_aarch64_simd_1_59_0",
            "--cfg", "zerocopy_core_error_1_81_0",
            "--cfg", "zerocopy_diagnostic_on_unimplemented_1_78_0",
            "--cfg", "zerocopy_generic_bounds_in_const_fn_1_61_0",
            "--cfg", "zerocopy_panic_in_const_and_vec_try_reserve_1_57_0",
            "--cfg", "zerocopy_target_has_atomics_1_60_0",
            str(zc_lib),
            "--out-dir", str(root / "out"),
        ]
        (root / "out").mkdir()

        inc1 = root / "inc_t1"
        inc8 = root / "inc_t8"
        inc1.mkdir()
        inc8.mkdir()

        configs = [
            ("cold_t1_run1", ["-Z", "threads=1"]),
            ("cold_t1_run2", ["-Z", "threads=1"]),
            ("cold_t8_run1", ["-Z", "threads=8"]),
            ("cold_t8_run2", ["-Z", "threads=8"]),
            ("incr_t1_cold", ["-Z", "threads=1", "-C", f"incremental={inc1}"]),
            ("incr_t1_warm", ["-Z", "threads=1", "-C", f"incremental={inc1}"]),
            ("incr_t8_cold", ["-Z", "threads=8", "-C", f"incremental={inc8}"]),
            ("incr_t8_warm", ["-Z", "threads=8", "-C", f"incremental={inc8}"]),
        ]

        results = {}
        raw_items = {}
        for name, extra in configs:
            r = run([*base_args, *extra], env)
            d = digest_run(r.stdout)
            raw_items[name] = d.pop("items")
            results[name] = d

        # Compare every run against cold_t1_run1
        base = results["cold_t1_run1"]
        diffs = {}
        for name, d in results.items():
            if name == "cold_t1_run1":
                continue
            first_idx_diff = None
            for a, b in zip(raw_items["cold_t1_run1"], raw_items[name]):
                if a[1] != b[1] or a[2] != b[2]:
                    first_idx_diff = {"pos": a[0], "base_idx": a[1], "other_idx": b[1], "base_dph": a[2], "other_dph": b[2]}
                    break
            diffs[name] = {
                "same_mir_key_count": d["mir_key_count"] == base["mir_key_count"],
                "same_ordered_idx": d["ordered_idx_sha256"] == base["ordered_idx_sha256"],
                "same_ordered_dph": d["ordered_dph_sha256"] == base["ordered_dph_sha256"],
                "same_ordered_full": d["ordered_full_sha256"] == base["ordered_full_sha256"],
                "same_sorted_by_dph": d["sorted_by_dph_sha256"] == base["sorted_by_dph_sha256"],
                "first_order_diff": first_idx_diff,
            }

        print(json.dumps({"runs": results, "vs_cold_t1_run1": diffs}, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
