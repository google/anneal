#!/usr/bin/env python3
"""Empirical rustc 1.102 probe for:
1. Extended SVH / StableCrateId / CrateDisambiguator perturbation matrix
   (unused --cfg, active #[cfg(feature = "extra")], -C opt-level={0,2,3},
   -C overflow-checks={yes,no}, -Z ub-checks={yes,no}, -C panic={unwind,abort},
   -Z threads={1,4}, --remap-path-prefix, -C metadata, and upstream crate_0 SVH mutation).
2. Cross-crate #[inline] & generic monomorphization flag-drift hazard:
   compiles crate_a under `-C overflow-checks=yes -Z ub-checks=yes -C panic=unwind -C opt-level=0`,
   then compiles crate_b under `-C overflow-checks=no -Z ub-checks=no -C target-feature=+avx2 -C opt-level=2`
   (and separately `-C panic=abort`) and verifies runtime behavior + LLVM-IR + ASM.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

INSPECTOR_RS = r'''#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;

use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface;
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::LOCAL_CRATE;

struct Inspector;

impl Callbacks for Inspector {
    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        println!("LOCAL\t{:?}", tcx.stable_crate_id(LOCAL_CRATE));
        for &cnum in tcx.crates(()) {
            let name = tcx.crate_name(cnum);
            if name.as_str() == "crate_a" || name.as_str() == "crate_0" {
                println!(
                    "EXT\t{}\t{:?}\t{:?}",
                    name,
                    tcx.stable_crate_id(cnum),
                    tcx.crate_hash(cnum),
                );
            }
        }
        Compilation::Stop
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    rustc_driver::compiler_entrypoint(&args, &mut Inspector);
}
'''

CRATE_0_V1 = "pub fn base_val(x: u32) -> u32 { x.wrapping_add(1) }\n"
CRATE_0_V2 = "pub fn base_val(x: u32) -> u32 { x.wrapping_add(2) }\n"

CRATE_A_SRC = r'''pub fn plain_add(x: u32, y: u32) -> u32 {
    crate_0::base_val(x) + y
}

#[inline]
pub fn inline_add(x: u32, y: u32) -> u32 {
    x + y
}

pub fn generic_add<T: Copy + Into<u32>>(x: T, y: u32) -> u32 {
    x.into() + y
}

#[inline]
pub unsafe fn inline_ptr_read(p: *const u32) -> u32 {
    unsafe { *p }
}

pub unsafe fn generic_ptr_read<T: Copy>(p: *const T) -> T {
    unsafe { *p }
}

#[inline]
pub unsafe fn inline_core_ptr_read(p: *const u32) -> u32 {
    unsafe { core::ptr::read(p) }
}

pub fn plain_catch_panic() -> bool {
    std::panic::catch_unwind(|| {
        let _ = plain_add(u32::MAX - 1, 1);
    })
    .is_err()
}

pub fn generic_sum_slice<const N: usize>(a: &[u32; N], b: &[u32; N], out: &mut [u32; N]) {
    for i in 0..N {
        out[i] = a[i].wrapping_add(b[i]);
    }
}

#[cfg(feature = "extra")]
pub fn extra_feature_fn(x: u32) -> u32 {
    x.wrapping_add(99)
}
'''

CRATE_B_INSPECT_SRC = "pub fn use_a(x: u32) -> u32 { crate_a::plain_add(x, 1) }\n"

CRATE_B_DRIFT_SRC = r'''#[derive(Clone, Copy)]
pub struct MyU32(pub u32);
impl From<MyU32> for u32 {
    fn from(v: MyU32) -> u32 { v.0 }
}

#[unsafe(no_mangle)]
pub extern "C" fn wrap_plain_add(x: u32, y: u32) -> u32 { crate_a::plain_add(x, y) }
#[unsafe(no_mangle)]
pub extern "C" fn wrap_inline_add(x: u32, y: u32) -> u32 { crate_a::inline_add(x, y) }
#[unsafe(no_mangle)]
pub extern "C" fn wrap_generic_add(x: u32, y: u32) -> u32 { crate_a::generic_add(MyU32(x), y) }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn wrap_inline_ptr_read(p: *const u32) -> u32 { unsafe { crate_a::inline_ptr_read(p) } }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn wrap_generic_ptr_read(p: *const MyU32) -> u32 { unsafe { crate_a::generic_ptr_read(p).0 } }
#[unsafe(no_mangle)]
pub unsafe extern "C" fn wrap_core_ptr_read(p: *const u32) -> u32 { unsafe { crate_a::inline_core_ptr_read(p) } }
#[unsafe(no_mangle)]
pub extern "C" fn wrap_generic_sum(a: &[u32; 32], b: &[u32; 32], out: &mut [u32; 32]) {
    crate_a::generic_sum_slice(a, b, out);
}

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
    match mode.as_str() {
        "plain_add" => println!("plain_add={}", wrap_plain_add(u32::MAX - 1, 1)),
        "inline_add" => println!("inline_add={}", wrap_inline_add(u32::MAX, 1)),
        "generic_add" => println!("generic_add={}", wrap_generic_add(u32::MAX, 1)),
        "inline_ptr_unaligned" => {
            let buf = [0u8; 8];
            let p = unsafe { buf.as_ptr().add(1) as *const u32 };
            println!("inline_ptr={}", unsafe { wrap_inline_ptr_read(p) });
        }
        "generic_ptr_unaligned" => {
            let buf = [0u8; 8];
            let p = unsafe { buf.as_ptr().add(1) as *const MyU32 };
            println!("generic_ptr={}", unsafe { wrap_generic_ptr_read(p) });
        }
        "core_ptr_unaligned" => {
            let buf = [0u8; 8];
            let p = unsafe { buf.as_ptr().add(1) as *const u32 };
            println!("core_ptr={}", unsafe { wrap_core_ptr_read(p) });
        }
        "catch_panic" => println!("caught={}", crate_a::plain_catch_panic()),
        _ => println!("ok"),
    }
}
'''


def run(cmd: list[str], env: dict[str, str] | None = None, check: bool = True) -> subprocess.CompletedProcess:
    r = subprocess.run(cmd, env=env, capture_output=True, text=True, check=False)
    if check and r.returncode != 0:
        sys.stderr.write(f"CMD FAILED ({r.returncode}): {cmd}\nSTDERR:\n{r.stderr}\n")
        r.check_returncode()
    return r


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_inspector(stdout: str) -> dict[str, dict[str, str]]:
    out: dict[str, dict[str, str]] = {}
    for line in stdout.splitlines():
        if line.startswith("EXT\t"):
            parts = line.split("\t")
            if len(parts) == 4:
                out[parts[1]] = {"stable_crate_id": parts[2], "svh": parts[3]}
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--toolchain", default="+nightly")
    args = ap.parse_args()

    tc = args.toolchain
    sysroot = Path(run(["rustc", tc, "--print", "sysroot"]).stdout.strip())
    libdir = sysroot / "lib"
    env = os.environ.copy()
    env["LD_LIBRARY_PATH"] = f"{libdir}:{env.get('LD_LIBRARY_PATH', '')}"

    with tempfile.TemporaryDirectory(prefix="rustc1102_svh_drift_") as td:
        root = Path(td)
        insp_rs = root / "inspector.rs"
        insp_bin = root / "inspector"
        insp_rs.write_text(INSPECTOR_RS)
        run(
            ["rustc", tc, "--edition=2024", str(insp_rs), "-o", str(insp_bin),
             "-C", f"link-arg=-Wl,-rpath,{libdir}"],
            env=env,
        )

        # Build crate_0 variants (v1 unwind, v2 unwind, v1 panic=abort)
        d0_v1, d0_v2, d0_pa = root / "c0_v1", root / "c0_v2", root / "c0_pa"
        for d in (d0_v1, d0_v2, d0_pa):
            d.mkdir()
        (root / "c0_v1.rs").write_text(CRATE_0_V1)
        (root / "c0_v2.rs").write_text(CRATE_0_V2)
        run(["rustc", tc, "--edition=2024", "--crate-name=crate_0", "--crate-type=rlib",
             str(root / "c0_v1.rs"), "--out-dir", str(d0_v1)], env=env)
        run(["rustc", tc, "--edition=2024", "--crate-name=crate_0", "--crate-type=rlib",
             str(root / "c0_v2.rs"), "--out-dir", str(d0_v2)], env=env)
        run(["rustc", tc, "--edition=2024", "--crate-name=crate_0", "--crate-type=rlib",
             "-C", "panic=abort", str(root / "c0_v1.rs"), "--out-dir", str(d0_pa)], env=env)

        src_dir = root / "src_a"
        src_dir.mkdir()
        ca_rs = src_dir / "lib.rs"
        ca_rs.write_text(CRATE_A_SRC)
        cb_insp_rs = root / "cb_insp.rs"
        cb_insp_rs.write_text(CRATE_B_INSPECT_SRC)

        base_flags = ["-C", "opt-level=0", "-C", "overflow-checks=yes", "-Z", "ub-checks=yes", "-C", "panic=unwind"]
        scenarios: list[tuple[str, Path, list[str], bool]] = [
            ("baseline", d0_v1, base_flags, False),
            ("cfg_unused", d0_v1, ["--cfg", "unused_cfg_key", *base_flags], False),
            ("cfg_feature_active", d0_v1, ["--cfg", 'feature="extra"', *base_flags], False),
            ("opt_level_2", d0_v1, ["-C", "opt-level=2", "-C", "overflow-checks=yes", "-Z", "ub-checks=yes", "-C", "panic=unwind"], False),
            ("opt_level_3", d0_v1, ["-C", "opt-level=3", "-C", "overflow-checks=yes", "-Z", "ub-checks=yes", "-C", "panic=unwind"], False),
            ("overflow_checks_no", d0_v1, ["-C", "opt-level=0", "-C", "overflow-checks=no", "-Z", "ub-checks=yes", "-C", "panic=unwind"], False),
            ("ub_checks_no", d0_v1, ["-C", "opt-level=0", "-C", "overflow-checks=yes", "-Z", "ub-checks=no", "-C", "panic=unwind"], False),
            ("panic_abort", d0_pa, ["-C", "opt-level=0", "-C", "overflow-checks=yes", "-Z", "ub-checks=yes", "-C", "panic=abort"], True),
            ("z_threads_1", d0_v1, ["-Z", "threads=1", *base_flags], False),
            ("z_threads_4", d0_v1, ["-Z", "threads=4", *base_flags], False),
            ("remap_path_prefix", d0_v1, [f"--remap-path-prefix={src_dir}=/virtual/src", *base_flags], False),
            ("c_metadata_alt", d0_v1, ["-C", "metadata=alt123", *base_flags], False),
            ("upstream_crate0_mutated", d0_v2, base_flags, False),
        ]

        matrix = []
        base_tuple = None
        for name, c0_dir, flags, is_pa in scenarios:
            out_dir = root / f"sc_{name}"
            out_dir.mkdir()
            c0_rlib = c0_dir / "libcrate_0.rlib"
            run(["rustc", tc, "--edition=2024", "--crate-name=crate_a", "--crate-type=rlib",
                 "--extern", f"crate_0={c0_rlib}", "-L", f"dependency={c0_dir}",
                 *flags, str(ca_rs), "--out-dir", str(out_dir)], env=env)
            ca_rlib = out_dir / "libcrate_a.rlib"
            iflags = ["--sysroot", str(sysroot), "--edition=2024", "--crate-type=lib",
                      "--extern", f"crate_a={ca_rlib}", "-L", f"dependency={c0_dir}", str(cb_insp_rs)]
            if is_pa:
                iflags = ["-C", "panic=abort", *iflags]
            parsed = parse_inspector(run([str(insp_bin), *iflags], env=env).stdout)
            ca_i, c0_i = parsed["crate_a"], parsed["crate_0"]
            rsha = sha256_file(ca_rlib)
            if base_tuple is None:
                base_tuple = (ca_i["stable_crate_id"], ca_i["svh"], rsha)
            matrix.append({
                "scenario": name,
                "stable_id_changed": ca_i["stable_crate_id"] != base_tuple[0],
                "svh_changed": ca_i["svh"] != base_tuple[1],
                "rlib_bytes_changed": rsha != base_tuple[2],
                "crate_a_stable_id": ca_i["stable_crate_id"],
                "crate_a_svh": ca_i["svh"],
                "crate_0_svh": c0_i["svh"],
            })

        # 2. Cross-crate flag-drift runtime + IR/ASM probe
        drift_dir = root / "drift"
        drift_dir.mkdir()
        ca_strict = root / "sc_baseline" / "libcrate_a.rlib"
        cb_rs = drift_dir / "crate_b.rs"
        cb_rs.write_text(CRATE_B_DRIFT_SRC)

        # Build crate_b with drifted overflow/ub/opt/avx2 flags
        run(["rustc", tc, "--edition=2024", "--crate-name=cb_drift", "--crate-type=bin",
             "--emit=link,llvm-ir,asm", "--extern", f"crate_a={ca_strict}",
             "-L", f"dependency={d0_v1}",
             "-C", "opt-level=2", "-C", "overflow-checks=no", "-Z", "ub-checks=no",
             "-C", "panic=unwind", "-C", "target-feature=+avx2",
             str(cb_rs), "--out-dir", str(drift_dir)], env=env)

        # Build crate_b with drifted -C panic=abort against panic=unwind crate_a
        r_pa_build = run(["rustc", tc, "--edition=2024", "--crate-name=cb_panic_abort", "--crate-type=bin",
                          "--extern", f"crate_a={ca_strict}", "-L", f"dependency={d0_v1}",
                          "-C", "panic=abort", str(cb_rs), "--out-dir", str(drift_dir)], env=env, check=False)

        runtime_drift = {}
        for mode in ("plain_add", "inline_add", "generic_add", "inline_ptr_unaligned", "generic_ptr_unaligned", "core_ptr_unaligned", "catch_panic"):
            rr = run([str(drift_dir / "cb_drift"), mode], check=False)
            runtime_drift[mode] = {"rc": rr.returncode, "stdout": rr.stdout.strip()}

        r_pa_run = run([str(drift_dir / "cb_panic_abort"), "catch_panic"], check=False)
        asm = (drift_dir / "cb_drift.s").read_text()
        m_sum = re.search(r"^wrap_generic_sum:\n(.*?)(?=\n\.Lfunc_end|\n\t\.size)", asm, re.M | re.S)
        ymm_count = len(re.findall(r"%ymm\d+", m_sum.group(1))) if m_sum else 0

        # Assertions encoding empirical invariants
        assert runtime_drift["plain_add"]["rc"] != 0
        assert runtime_drift["inline_add"] == {"rc": 0, "stdout": "inline_add=0"}
        assert runtime_drift["generic_add"] == {"rc": 0, "stdout": "generic_add=0"}
        assert runtime_drift["inline_ptr_unaligned"]["rc"] != 0
        assert runtime_drift["generic_ptr_unaligned"]["rc"] != 0
        assert runtime_drift["core_ptr_unaligned"] == {"rc": 0, "stdout": "core_ptr=0"}
        assert runtime_drift["catch_panic"] == {"rc": 0, "stdout": "caught=true"}
        assert r_pa_build.returncode == 0
        assert r_pa_run.returncode != 0
        assert ymm_count > 0

        print(json.dumps({
            "svh_matrix": matrix,
            "runtime_drift_vs_strict_crate_a": runtime_drift,
            "panic_abort_against_unwind_crate_a": {
                "compile_rc": r_pa_build.returncode,
                "catch_panic_run_rc": r_pa_run.returncode,
            },
            "generic_sum_avx2_ymm_refs": ymm_count,
        }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
