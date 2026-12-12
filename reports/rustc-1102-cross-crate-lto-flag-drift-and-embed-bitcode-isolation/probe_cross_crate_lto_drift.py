#!/usr/bin/env python3
"""Deterministic probe of cross-crate LTO (-C lto=off|thin|fat) and -C embed-bitcode=no
flag/target-feature/optimization drift on non-inline, non-generic upstream functions."""
import json
import os
import shutil
import subprocess
import tempfile

CRATE_A_RS = r"""
#![allow(dead_code)]
use std::panic::{self, AssertUnwindSafe};

#[inline(never)]
pub fn plain_add(a: u32, b: u32) -> u32 {
    a + b
}

#[inline(never)]
pub fn plain_read_ptr(p: *const u32) -> u32 {
    unsafe { *p }
}

#[inline(never)]
pub fn plain_sum_loop(xs: &[u32; 32]) -> u32 {
    let mut acc = 0u32;
    let mut i = 0usize;
    while i < 32 {
        acc = acc.wrapping_add(xs[i]);
        i += 1;
    }
    acc
}

#[inline(never)]
pub fn plain_secret_wipe(secret: u8) -> usize {
    let mut buf = [secret; 64];
    // Prevent buf init optimization before wipe by doing a black_box read
    let mut i = 0usize;
    while i < 64 {
        buf[i] = 0;
        i += 1;
    }
    // Return length only; without volatile, LTO+opt=3 may eliminate stores
    buf.len()
}

#[inline(never)]
pub fn plain_catch_add(a: u32, b: u32) -> i32 {
    let res = panic::catch_unwind(AssertUnwindSafe(|| plain_add(a, b)));
    match res {
        Ok(v) => v as i32,
        Err(_) => -99,
    }
}
"""

CRATE_B_RS = r"""
extern crate crate_a;
use std::env;

fn main() {
    let mode = env::args().nth(1).unwrap_or_else(|| "add".to_string());
    match mode.as_str() {
        "add" => {
            let v = crate_a::plain_add(std::hint::black_box(u32::MAX), std::hint::black_box(1));
            println!("ADD={v}");
        }
        "align" => {
            let raw = [0x11u8, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
            let p = unsafe { raw.as_ptr().add(1) as *const u32 };
            let v = crate_a::plain_read_ptr(std::hint::black_box(p));
            println!("ALIGN={v:#x}");
        }
        "sum" => {
            let arr = [3u32; 32];
            let v = crate_a::plain_sum_loop(std::hint::black_box(&arr));
            println!("SUM={v}");
        }
        "wipe" => {
            let n = crate_a::plain_secret_wipe(std::hint::black_box(0xA5));
            println!("WIPE_LEN={n}");
        }
        "catch" => {
            let v = crate_a::plain_catch_add(std::hint::black_box(u32::MAX), std::hint::black_box(1));
            println!("CATCH={v}");
        }
        _ => std::process::exit(2),
    }
}
"""


def run(cmd, env=None):
    p = subprocess.run(cmd, capture_output=True, text=True, env=env)
    return p.returncode, p.stdout.strip(), p.stderr.strip()


def count_avx2_ymm(objdump_path, bin_path, sym_substr):
    rc, out, _ = run([objdump_path, "-d", bin_path])
    if rc != 0:
        return -1, []
    lines = out.splitlines()
    in_fn = False
    ymm_count = 0
    fn_insns = []
    for ln in lines:
        if ln.endswith(">:") and "<" in ln:
            in_fn = sym_substr in ln
        elif in_fn:
            if not ln.strip():
                in_fn = False
            else:
                fn_insns.append(ln)
                if "%ymm" in ln or "vpadd" in ln:
                    ymm_count += 1
    return ymm_count, fn_insns


def main():
    rustc = shutil.which("rustc")
    objdump = shutil.which("objdump") or "/usr/bin/objdump"
    _, ver, _ = run([rustc, "--version"])
    results = {"rustc_version": ver, "scenarios": {}}

    with tempfile.TemporaryDirectory() as tmp:
        a_rs = os.path.join(tmp, "crate_a.rs")
        b_rs = os.path.join(tmp, "crate_b.rs")
        open(a_rs, "w").write(CRATE_A_RS)
        open(b_rs, "w").write(CRATE_B_RS)

        # Build crate_a with bitcode (default) and without bitcode (-C embed-bitcode=no)
        a_rlib_bc = os.path.join(tmp, "libcrate_a_bc.rlib")
        rc, _, err = run([
            rustc, "--edition=2024", "--crate-name", "crate_a", "--crate-type=rlib",
            "-C", "opt-level=0", "-C", "overflow-checks=yes", "-Z", "ub-checks=yes",
            "-C", "panic=unwind", a_rs, "-o", a_rlib_bc
        ])
        assert rc == 0, err

        a_rlib_nobc = os.path.join(tmp, "libcrate_a_nobc.rlib")
        rc, _, err = run([
            rustc, "--edition=2024", "--crate-name", "crate_a", "--crate-type=rlib",
            "-C", "opt-level=0", "-C", "overflow-checks=yes", "-Z", "ub-checks=yes",
            "-C", "panic=unwind", "-C", "embed-bitcode=no", a_rs, "-o", a_rlib_nobc
        ])
        assert rc == 0, err

        configs = [
            ("baseline_lto_off_match", a_rlib_bc, ["-C", "lto=off", "-C", "opt-level=0", "-C", "overflow-checks=yes", "-Z", "ub-checks=yes", "-C", "panic=unwind"]),
            ("drift_lto_off", a_rlib_bc, ["-C", "lto=off", "-C", "opt-level=3", "-C", "overflow-checks=no", "-Z", "ub-checks=no", "-C", "target-feature=+avx2", "-C", "panic=unwind"]),
            ("drift_lto_thin", a_rlib_bc, ["-C", "lto=thin", "-C", "opt-level=3", "-C", "overflow-checks=no", "-Z", "ub-checks=no", "-C", "target-feature=+avx2", "-C", "panic=unwind"]),
            ("drift_lto_fat", a_rlib_bc, ["-C", "lto=fat", "-C", "opt-level=3", "-C", "overflow-checks=no", "-Z", "ub-checks=no", "-C", "target-feature=+avx2", "-C", "panic=unwind"]),
            ("drift_lto_fat_panic_abort", a_rlib_bc, ["-C", "lto=fat", "-C", "opt-level=3", "-C", "overflow-checks=no", "-Z", "ub-checks=no", "-C", "target-feature=+avx2", "-C", "panic=abort"]),
            ("nobc_vs_lto_thin", a_rlib_nobc, ["-C", "lto=thin", "-C", "opt-level=3", "-C", "overflow-checks=no", "-Z", "ub-checks=no", "-C", "target-feature=+avx2", "-C", "panic=unwind"]),
            ("nobc_vs_lto_fat", a_rlib_nobc, ["-C", "lto=fat", "-C", "opt-level=3", "-C", "overflow-checks=no", "-Z", "ub-checks=no", "-C", "target-feature=+avx2", "-C", "panic=unwind"]),
        ]

        for name, rlib, flags in configs:
            out_bin = os.path.join(tmp, f"bin_{name}")
            cmd = [rustc, "--edition=2024", "--extern", f"crate_a={rlib}"] + flags + [b_rs, "-o", out_bin]
            rc_c, out_c, err_c = run(cmd)
            entry = {"compile_rc": rc_c, "compile_err": err_c[:400]}
            if rc_c == 0:
                modes = {}
                for m in ["add", "align", "sum", "wipe", "catch"]:
                    rc_r, out_r, err_r = run([out_bin, m])
                    modes[m] = {"rc": rc_r, "stdout": out_r, "stderr": err_r.splitlines()[-1] if err_r else ""}
                ymm_sum, sum_insns = count_avx2_ymm(objdump, out_bin, "plain_sum_loop")
                # Check if plain_secret_wipe still stores 0x0 or 0xa5 on stack (not folded to trivial ret)
                _, wipe_insns = count_avx2_ymm(objdump, out_bin, "plain_secret_wipe")
                entry["modes"] = modes
                entry["plain_sum_loop_ymm_count"] = ymm_sum
                entry["plain_sum_loop_insn_count"] = len(sum_insns)
                entry["plain_secret_wipe_insn_count"] = len(wipe_insns)
            results["scenarios"][name] = entry

    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
