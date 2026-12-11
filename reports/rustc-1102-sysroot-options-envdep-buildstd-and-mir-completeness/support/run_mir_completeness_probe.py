#!/usr/bin/env python3
"""Runner for `probe_mir_completeness_and_non_mir.rs`.

Compiles the `rustc_private` driver into a temporary directory and runs it against
a multi-crate fixture comparing `dep_lib` compiled as:
  1. default `--emit=metadata` (`.rmeta`, no `-Z always-encode-mir`),
  2. default `--crate-type=rlib` (no `-Z always-encode-mir`), and
  3. `--emit=metadata -Z always-encode-mir -Z mir-preserve-ub=yes -Z mir-opt-level=0`.
"""

from __future__ import annotations

import pathlib
import subprocess
import tempfile

DEP_SRC = """pub fn dep_non_inline(x: u32) -> u32 { x.wrapping_add(1) }
#[inline]
pub fn dep_inline(x: u32) -> u32 { x.wrapping_add(2) }
pub fn dep_generic<T: Copy>(x: T) -> T { x }
pub const DEP_CONST: u32 = 10 + 32;
pub static DEP_STATIC: u32 = 99;
pub struct DepDrop(pub u32);
impl Drop for DepDrop { fn drop(&mut self) { core::hint::black_box(self.0); } }
pub trait DepTrait { fn speak(&self) -> u32; }
impl DepTrait for DepDrop { fn speak(&self) -> u32 { self.0 } }
"""

MAIN_SRC = """#![feature(intrinsics, linkage)]

#[rustc_intrinsic]
const fn size_of<T>() -> usize;

#[rustc_intrinsic]
unsafe fn copy_nonoverlapping<T>(src: *const T, dst: *mut T, count: usize);

pub struct LocalImpl(pub u32);
impl dep_lib::DepTrait for LocalImpl { fn speak(&self) -> u32 { self.0.wrapping_mul(3) } }

pub struct LocalDrop(pub dep_lib::DepDrop);
impl Drop for LocalDrop { fn drop(&mut self) { core::hint::black_box(self.0.0); } }

pub const LOCAL_CONST: u32 = 7 + 8;
pub static LOCAL_STATIC: u32 = 123;

pub fn invoke_virtual(d: &dyn dep_lib::DepTrait) -> u32 { d.speak() }

pub fn exercise_all(x: u32) -> u32 {
    let a = dep_lib::dep_non_inline(x);
    let b = dep_lib::dep_inline(a);
    let c = dep_lib::dep_generic::<u32>(b);
    let d1 = dep_lib::DepDrop(c);
    let d2 = LocalImpl(c);
    let v1 = invoke_virtual(&d1);
    let v2 = invoke_virtual(&d2);
    let ld = LocalDrop(d1);
    drop(ld);
    let ic: u32 = const { 20 + 22 };
    let sz = size_of::<u64>() as u32;
    let mut dst = 0u32;
    unsafe { copy_nonoverlapping(&v1, &mut dst, 1); }
    v2.wrapping_add(ic).wrapping_add(sz).wrapping_add(dst)
        .wrapping_add(LOCAL_CONST).wrapping_add(LOCAL_STATIC)
        .wrapping_add(dep_lib::DEP_CONST).wrapping_add(dep_lib::DEP_STATIC)
}

#[allow(dead_code)]
fn uncalled_private_fn() -> u32 { 42 }

core::arch::global_asm!(".globl _probe_global_asm_sym", "_probe_global_asm_sym:", "ret");

#[unsafe(naked)]
pub unsafe extern "C" fn probe_naked_fn() { core::arch::naked_asm!("ret"); }

extern "C" fn probe_ctor() {}

#[used]
#[unsafe(link_section = ".init_array")]
pub static PROBE_INIT: extern "C" fn() = probe_ctor;

#[unsafe(no_mangle)]
pub extern "C" fn probe_no_mangle_fn() -> u32 { 1 }

#[unsafe(export_name = "custom_exported_sym")]
pub extern "C" fn probe_export_name_fn() -> u32 { 2 }

#[linkage = "weak"]
#[unsafe(no_mangle)]
pub extern "C" fn probe_weak_fn() -> u32 { 3 }

#[link(name = "c")]
unsafe extern "C" { fn abs(x: i32) -> i32; }

pub fn call_ffi(x: i32) -> i32 { unsafe { abs(x) } }
"""


def main() -> int:
    here = pathlib.Path(__file__).resolve().parent
    driver_src = here / "probe_mir_completeness_and_non_mir.rs"
    sysroot = pathlib.Path(subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip())
    host = next(
        l.split(": ", 1)[1].strip()
        for l in subprocess.check_output(["rustc", "-vV"], text=True).splitlines()
        if l.startswith("host: ")
    )

    with tempfile.TemporaryDirectory(prefix="mir_completeness_probe_") as td:
        work = pathlib.Path(td)
        driver_bin = work / "probe_mir_driver"
        subprocess.run(
            [
                "rustc", "--edition=2024", "-O",
                "-L", f"dependency={sysroot / 'lib/rustlib' / host / 'lib'}",
                "-C", f"link-arg=-Wl,--disable-new-dtags,-rpath,{sysroot / 'lib'}",
                "-o", str(driver_bin), str(driver_src),
            ],
            check=True,
        )
        dep_rs = work / "dep_lib.rs"
        main_rs = work / "main_probe.rs"
        dep_rs.write_text(DEP_SRC)
        main_rs.write_text(MAIN_SRC)

        modes = [
            ("default_rmeta", ["--crate-type=lib", "--emit=metadata"], "libdep_lib_meta.rmeta"),
            ("default_rlib", ["--crate-type=rlib"], "libdep_lib.rlib"),
            ("always_encode_mir", ["--crate-type=lib", "--emit=metadata", "-Z", "always-encode-mir", "-Z", "mir-preserve-ub=yes", "-Z", "mir-opt-level=0"], "libdep_lib_aem.rmeta"),
        ]
        for name, flags, out_name in modes:
            dep_out = work / out_name
            subprocess.run(
                ["rustc", "--edition=2024", "--crate-name=dep_lib"] + flags + ["-o", str(dep_out), str(dep_rs)],
                check=True,
            )
            p = subprocess.run(
                [str(driver_bin), "--edition=2024", "--crate-type=lib", "--crate-name=main_probe",
                 "--extern", f"dep_lib={dep_out}", str(main_rs)],
                capture_output=True, text=True,
            )
            print(f"\n================ {name} (exit={p.returncode}) ================")
            if p.returncode != 0:
                print(p.stderr.strip())
            print(p.stdout.strip())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
