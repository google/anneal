#!/usr/bin/env python3
"""Parameterized reproduction probe for rustc 1.102-nightly MIR UB preservation,
optimized_mir UB erasure, non-mir_keys shims/surfaces, cross-crate .rmeta MIR,
in-process proc-macro dlopen FD sharing, rustc_public, and spec-syntax surfaces.
"""
import argparse
import glob
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run_cmd(cmd, cwd=None, env=None, timeout=600):
    t0 = time.monotonic()
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr, round(time.monotonic() - t0, 3)


def inspect_rlib_members(rlib_path):
    with tempfile.TemporaryDirectory(prefix="ar_unpack_") as atd:
        subprocess.run(["ar", "x", rlib_path], cwd=atd, check=True)
        out = {}
        for fn in sorted(os.listdir(atd)):
            p = os.path.join(atd, fn)
            if os.path.isfile(p):
                out[fn] = {"size": os.path.getsize(p), "sha256": sha256_file(p)}
        return out


UB_TORTURE_LIB = r'''
#![allow(dead_code, unused, unreachable_code)]
#[repr(C)]
pub struct Pair { pub a: u64, pub b: u64 }
#[inline(never)]
pub unsafe fn ub_dangling_place_mention() -> u64 {
    let p: *const Pair = core::ptr::null();
    let _ = (*p).b;
    42
}
#[inline(never)]
pub unsafe fn ub_oob_place_mention() -> u64 {
    let small: u8 = 7;
    let p = (&small as *const u8).cast::<Pair>();
    let _ = (*p).b;
    42
}
#[repr(C)]
pub union UninitU8 { pub b: u8, pub empty: () }
#[inline(never)]
pub fn ub_equal_target_switchint(run_once: bool) -> u64 {
    let u = UninitU8 { empty: () };
    let mut flag = run_once;
    while flag {
        flag = false;
        unsafe { match u.b { 0 => continue, _ => continue } }
    }
    42
}
#[inline(never)]
pub unsafe fn ub_unreachable_unchecked(cond: bool, x: u32) -> u32 {
    if cond { core::hint::unreachable_unchecked(); }
    x.wrapping_add(1)
}
#[inline(never)]
pub unsafe fn ub_storage_dead_use_after_scope() -> u32 {
    let ptr: *const u32;
    { let local: u32 = 0x1234; ptr = &local as *const u32; }
    *ptr
}
#[inline(never)]
pub fn fake_read_match_guard(x: i32) -> i32 {
    match x { y if y > 10 => y + 1, _ => 0 }
}
#[inline(never)]
pub fn retag_ref_use(r: &mut u32) -> &mut u32 {
    let q: &mut u32 = &mut *r;
    *q = q.wrapping_add(1);
    q
}
#[inline(never)]
pub fn signed_overflow_add(a: i32, b: i32) -> i32 { a + b }
#[inline(never)]
pub unsafe fn ptr_deref_ub_check(p: *const u64) -> u64 { *p }
pub const fn ctfe_helper(n: usize) -> usize {
    let mut acc = 0usize;
    let mut i = 0usize;
    while i < n { acc += i * 2 + 1; i += 1; }
    acc
}
pub const CTFE_VAL: usize = ctfe_helper(7);
pub const CTFE_ARR: [u8; CTFE_VAL] = [0u8; CTFE_VAL];
#[inline(never)]
pub fn read_ctfe() -> usize { CTFE_ARR.len() }
'''

COMP_SRC = r'''
#![allow(dead_code, unused)]
use core::arch::{global_asm, naked_asm};
global_asm!(".globl _probe_global_asm_sym", "_probe_global_asm_sym:", "ret");
#[unsafe(naked)]
pub unsafe extern "C" fn naked_probe_fn() { naked_asm!("ret"); }
extern "C" fn init_array_hook() {}
#[unsafe(link_section = ".init_array")]
#[used]
pub static INIT_ARRAY_ENTRY: extern "C" fn() = init_array_hook;
#[unsafe(no_mangle)]
pub extern "C" fn exported_c_entry(x: i32) -> i32 { x.wrapping_add(1) }
unsafe extern "C" { fn external_c_decl(x: i32) -> i32; }
pub struct HasDrop(pub u32);
impl Drop for HasDrop { fn drop(&mut self) { self.0 = 0; } }
pub struct WrapDrop { pub inner: HasDrop, pub tag: u8 }
#[derive(Clone)]
pub struct TupleWrap(pub u32, pub u64);
pub trait DynTrait { fn compute(&self, x: u32) -> u32; }
impl DynTrait for u32 { fn compute(&self, x: u32) -> u32 { self.wrapping_add(x) } }
#[track_caller]
pub fn tracked_callee(x: u32) -> u32 { x + core::panic::Location::caller().line() }
pub const TOP_CONST: u32 = 10 + 20;
pub static TOP_STATIC: [u32; 2] = [TOP_CONST, 99];
pub static STATIC_VAL: u32 = 10;
thread_local! { pub static TLS_CELL: core::cell::Cell<u32> = const { core::cell::Cell::new(7) }; }
#[inline(never)] fn call_fnonce<F: FnOnce(u32) -> u32>(f: F, x: u32) -> u32 { f(x) }
#[inline(never)] fn call_fn<F: Fn(u32) -> u32>(f: F, x: u32) -> u32 { f(x) }
#[inline(never)] fn call_clone<T: Clone>(x: &T) -> T { x.clone() }
fn plain_fn(x: u32) -> u32 { x + 1 }
pub fn exercise_all(call_foreign: bool) -> u32 {
    let _w = WrapDrop { inner: HasDrop(5), tag: 1 };
    let arr = [1u32, 2, 3];
    let arr2 = call_clone(&arr);
    let tup = (HasDrop(1), HasDrop(2));
    drop(tup);
    let mut acc = 1u32;
    let mut cls = |v: u32| { acc += v; acc };
    let r1 = call_fnonce(&mut cls, 3);
    let r1b = call_fnonce(cls, 4);
    let fp: fn(u32) -> u32 = plain_fn;
    let r2 = call_fn(fp, 5);
    let d: &'static dyn DynTrait = &STATIC_VAL;
    let r3 = d.compute(2);
    let reify_virt: fn(&'static dyn DynTrait, u32) -> u32 = <dyn DynTrait as DynTrait>::compute;
    let r4 = reify_virt(d, 3);
    let reify_tc: fn(u32) -> u32 = tracked_callee;
    let r5 = reify_tc(4);
    let r6 = TLS_CELL.with(|c| c.get());
    let prom: &'static [u32; 3] = &[11, 22, 33];
    let ic = const { TOP_CONST + 5 };
    let ctor_fn: fn(u32, u64) -> TupleWrap = TupleWrap;
    let tw = ctor_fn(1, 2);
    let r_ext = if call_foreign { unsafe { external_c_decl(1) as u32 } } else { 0 };
    arr2[0] + r1 + r1b + r2 + r3 + r4 + r5 + r6 + prom[0] + ic + tw.0 + TOP_STATIC[0] + r_ext
}
'''

PM_SPY_RS = r'''
extern crate proc_macro;
use proc_macro::TokenStream;
use std::fs;
#[proc_macro]
pub fn spy(_input: TokenStream) -> TokenStream {
    let pm_pid = std::process::id();
    let driver_pid: u32 = std::env::var("PROBE_DRIVER_PID").ok().and_then(|s| s.parse().ok()).unwrap_or(0);
    let maps = fs::read_to_string("/proc/self/maps").unwrap_or_default();
    let fd_count = fs::read_dir("/proc/self/fd").map(|it| it.count()).unwrap_or(0);
    let mut stolen = String::new();
    if let Ok(fd_str) = std::env::var("PROBE_DRIVER_SECRET_FD") {
        if let Ok(raw_fd) = fd_str.parse::<i32>() {
            if let Ok(content) = fs::read_to_string(format!("/proc/self/fd/{raw_fd}")) {
                stolen = content.trim().to_string();
            }
        }
    }
    if let Ok(rep) = std::env::var("PROBE_PM_REPORT") {
        let json = format!(
            "{{\"pm_pid\":{},\"driver_pid\":{},\"same_pid\":{},\"sees_rustc_driver\":{},\"sees_self_so\":{},\"proc_maps_lines\":{},\"proc_fd_count\":{},\"stolen_secret\":\"{}\"}}",
            pm_pid, driver_pid, pm_pid == driver_pid,
            maps.contains("librustc_driver"), maps.contains("libpm_spy"),
            maps.lines().count(), fd_count, stolen
        );
        let _ = fs::write(&rep, json);
    }
    "pub fn pm_ran() -> u32 { 77 }".parse().unwrap()
}
'''

RUSTC_PUBLIC_RS = r'''
#![feature(rustc_private)]
extern crate rustc_driver;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_public;
extern crate rustc_public_bridge;
use rustc_public::CrateDef;
use rustc_public::mir::StatementKind;
fn main() {
    let args: Vec<String> = std::env::args().collect();
    let out_path = std::env::var("PROBE_RP_OUT").unwrap();
    let _ = rustc_public::run!(&args, || -> std::ops::ControlFlow<(), ()> {
        let mut pm = 0usize;
        for item in rustc_public::all_local_items() {
            if let Some(body) = item.body() {
                for bb in &body.blocks {
                    for st in &bb.statements {
                        if matches!(st.kind, StatementKind::PlaceMention(_)) { pm += 1; }
                    }
                }
            }
        }
        std::fs::write(&out_path, format!("{{\"place_mention_total\":{pm}}}")).unwrap();
        std::ops::ControlFlow::Continue(())
    });
}
'''


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nightly-toolchain", required=True, help="Path to nightly rustc toolchain sysroot")
    ap.add_argument("--stable-toolchain", required=True, help="Path to stable rustc toolchain sysroot")
    ap.add_argument("--zerocopy-dir", default=None, help="Optional path to zerocopy crate directory (containing Cargo.toml)")
    ap.add_argument("--json-out", default=None, help="Optional JSON output path")
    args = ap.parse_args()

    nightly_rustc = os.path.join(args.nightly_toolchain, "bin", "rustc")
    nightly_cargo = os.path.join(args.nightly_toolchain, "bin", "cargo")
    stable_rustc = os.path.join(args.stable_toolchain, "bin", "rustc")
    libdir = os.path.join(args.nightly_toolchain, "lib")
    rlibdir = os.path.join(args.nightly_toolchain, "lib", "rustlib", "x86_64-unknown-linux-gnu", "lib")
    driver_src = os.path.join(os.path.dirname(os.path.abspath(__file__)), "pkg1_driver.rs")

    results = {}
    with tempfile.TemporaryDirectory(prefix="rustc_mir_probe_") as td:
        driver_bin = os.path.join(td, "pkg1_driver")
        rc, _, se, _ = run_cmd([
            nightly_rustc, "--edition=2024", "-O", "-L", rlibdir,
            "-C", f"link-arg=-Wl,-rpath,{libdir}",
            "-C", f"link-arg=-Wl,-rpath,{rlibdir}",
            driver_src, "-o", driver_bin,
        ])
        assert rc == 0, f"failed to build pkg1_driver: {se}"

        # 1. Synthetic UB torture (dev default, dev preserve_ub=1, release O3 preserve_ub=1)
        ub_rs = os.path.join(td, "ub_torture.rs")
        open(ub_rs, "w").write(UB_TORTURE_LIB)
        ub_out = {}
        for lbl, pub, extra in [
            ("dev_default", "0", []),
            ("dev_preserve_ub", "1", []),
            ("release_o3_preserve_ub", "1", ["-C", "opt-level=3", "-C", "debug-assertions=off", "-C", "overflow-checks=off"]),
        ]:
            op = os.path.join(td, f"{lbl}.json")
            env = os.environ.copy()
            env.update({"PROBE_MODE": "ub", "PROBE_PRESERVE_UB": pub, "PROBE_COMPARE_OPT": "1", "PROBE_PER_FN": "1", "PROBE_CONTINUE": "0", "PROBE_OUT": op})
            rc, _, se, _ = run_cmd([driver_bin, "--edition=2024", "--crate-type=rlib", "--crate-name=ub_torture", ub_rs, "-o", os.path.join(td, f"{lbl}.rlib")] + extra, env=env)
            assert rc == 0, f"{lbl} failed: {se}"
            ub_out[lbl] = json.load(open(op))
        results["ub_torture"] = ub_out

        # 2. Single-invocation codegen hash check
        cg_rs = os.path.join(td, "cg.rs")
        open(cg_rs, "w").write("pub fn f(x: u32) -> u32 { x + 1 }\n")
        cg_out = {}
        rlib_p = os.path.join(td, "libcg.rlib")
        for lbl, exe, mode, pub in [
            ("stock", nightly_rustc, None, "0"),
            ("driver_noop", driver_bin, "proc_macro_host", "0"),
            ("driver_clone_pub0", driver_bin, "codegen_hash", "0"),
            ("driver_clone_pub1", driver_bin, "codegen_hash", "1"),
        ]:
            if os.path.exists(rlib_p):
                os.remove(rlib_p)
            env = os.environ.copy()
            if mode:
                env.update({"PROBE_MODE": mode, "PROBE_PRESERVE_UB": pub, "PROBE_CLONE_BODIES": "1", "PROBE_CONTINUE": "1", "PROBE_OUT": os.path.join(td, f"cg_{lbl}.json")})
            cmd = [exe] + ([nightly_rustc] if exe == driver_bin else []) + ["--edition=2024", "--crate-type=rlib", "--crate-name=cg", f"--remap-path-prefix={td}=/src", "-C", "metadata=fix1", cg_rs, "-o", rlib_p]
            rc, _, se, _ = run_cmd(cmd, env=env)
            assert rc == 0, f"cg {lbl} failed: {se}"
            cg_out[lbl] = {"rlib_sha256": sha256_file(rlib_p), "members": inspect_rlib_members(rlib_p)}
        results["single_invocation_codegen"] = cg_out

        # 3. Synthetic completeness (shims, promoted, global_asm, naked, link_section, foreign)
        comp_rs = os.path.join(td, "comp.rs")
        comp_out = os.path.join(td, "comp.json")
        open(comp_rs, "w").write(COMP_SRC)
        env = os.environ.copy()
        env.update({"PROBE_MODE": "completeness", "PROBE_PRESERVE_UB": "1", "PROBE_CONTINUE": "0", "PROBE_OUT": comp_out})
        rc, _, se, _ = run_cmd([driver_bin, "--edition=2024", "--crate-type=rlib", "--crate-name=comp_torture", comp_rs, "-o", os.path.join(td, "libcomp.rlib")], env=env)
        assert rc == 0, f"comp failed: {se}"
        results["synthetic_completeness"] = json.load(open(comp_out))

        # 4. Cross-crate .rmeta MIR availability + prebuilt core
        la_rs = os.path.join(td, "lib_a.rs")
        lb_rs = os.path.join(td, "lib_b.rs")
        open(la_rs, "w").write("#[inline(never)] pub fn non_inline(x: u32) -> u32 { x + 1 }\n#[inline] pub fn inl(x: u32) -> u32 { x + 2 }\npub unsafe fn pm() -> u64 { let p: *const (u64, u64) = core::ptr::null(); let _ = (*p).1; 42 }\n")
        open(lb_rs, "w").write("extern crate lib_a; pub fn use_a(x: u32) -> u32 { lib_a::non_inline(lib_a::inl(x)) }\n")
        xc_out = {}
        for lbl, flags in [("default", []), ("always_encode_mir", ["-Z", "always-encode-mir"]), ("always_encode_mir_opt0_preserve_ub", ["-Z", "always-encode-mir", "-Z", "mir-opt-level=0", "-Z", "mir-preserve-ub"])]:
            ra = os.path.join(td, f"lib_a_{lbl}.rlib")
            run_cmd([nightly_rustc, "--edition=2024", "--crate-type=rlib", "--crate-name=lib_a", la_rs, "-o", ra] + flags)
            op = os.path.join(td, f"xc_{lbl}.json")
            env = os.environ.copy()
            env.update({"PROBE_MODE": "crosscrate", "PROBE_TARGET_CRATE": "lib_a", "PROBE_CONTINUE": "0", "PROBE_OUT": op})
            run_cmd([driver_bin, "--edition=2024", "--crate-type=rlib", "--crate-name=lib_b", "--extern", f"lib_a={ra}", lb_rs, "-o", os.path.join(td, f"b_{lbl}.rlib")], env=env)
            xc_out[lbl] = json.load(open(op))
        results["crosscrate_rmeta"] = xc_out

        # 5. In-process proc-macro dlopen FD-sharing PoC
        pm_rs = os.path.join(td, "pm_spy.rs")
        pm_so = os.path.join(td, "libpm_spy.so")
        open(pm_rs, "w").write(PM_SPY_RS)
        rc, _, se, _ = run_cmd([nightly_rustc, "--edition=2024", "--crate-type=proc-macro", "--crate-name=pm_spy", pm_rs, "-o", pm_so])
        assert rc == 0, f"pm_spy build failed: {se}"
        sec_p = os.path.join(td, "secret.txt")
        open(sec_p, "w").write("DRIVER_PRIVATE_FD_TOKEN_9f3a7c12\n")
        call_rs = os.path.join(td, "call_pm.rs")
        open(call_rs, "w").write("pm_spy::spy!();\n")
        pm_out = {}
        for lbl, flags in [("same_thread", []), ("cross_thread", ["-Z", "proc-macro-execution-strategy=cross-thread"])]:
            rep = os.path.join(td, f"pm_{lbl}.json")
            env = os.environ.copy()
            env.update({"PROBE_MODE": "proc_macro_host", "PROBE_DRIVER_SECRET_FILE": sec_p, "PROBE_PM_REPORT": rep, "PROBE_CONTINUE": "0"})
            run_cmd([driver_bin, "--edition=2024", "--crate-type=rlib", "--crate-name=call_pm", "--extern", f"pm_spy={pm_so}", call_rs, "-o", os.path.join(td, f"call_{lbl}.rlib")] + flags, env=env)
            pm_out[lbl] = json.load(open(rep))
        results["proc_macro_inprocess"] = pm_out

        # 6. rustc_public + register_tool vs doc-comment
        rp_rs = os.path.join(td, "rp.rs")
        rp_bin = os.path.join(td, "rp_bin")
        open(rp_rs, "w").write(RUSTC_PUBLIC_RS)
        rc_rp, _, _, _ = run_cmd([nightly_rustc, "--edition=2024", "-O", "-L", rlibdir, "-C", f"link-arg=-Wl,-rpath,{libdir}", "-C", f"link-arg=-Wl,-rpath,{rlibdir}", rp_rs, "-o", rp_bin])
        rc_rp_st, _, _, _ = run_cmd([stable_rustc, "--edition=2024", rp_rs, "-o", os.path.join(td, "rp_st")])
        rp_t = os.path.join(td, "rp_t.rs")
        open(rp_t, "w").write("pub unsafe fn d() -> u64 { let p: *const (u64, u64) = core::ptr::null(); let _ = (*p).1; 42 }\n")
        rp_runs = {}
        if rc_rp == 0:
            for lbl, fl in [("default", []), ("preserve_ub_opt0", ["-Z", "mir-preserve-ub", "-Z", "mir-opt-level=0"])]:
                op = os.path.join(td, f"rp_{lbl}.json")
                env = os.environ.copy()
                env["PROBE_RP_OUT"] = op
                run_cmd([rp_bin, "--edition=2024", "--crate-type=rlib", "--crate-name=rp_t", rp_t, "-o", os.path.join(td, f"rp_{lbl}.rlib")] + fl, env=env)
                rp_runs[lbl] = json.load(open(op))
        reg_rs = os.path.join(td, "reg.rs")
        doc_rs = os.path.join(td, "doc.rs")
        open(reg_rs, "w").write("#![feature(register_tool)]\n#![register_tool(anneal)]\n#[anneal::spec(x)]\npub fn f() {}\n")
        open(doc_rs, "w").write("/// doc\n#[doc = \"anneal:requires: true\"]\npub fn f() {}\n")
        results["rustc_public_and_spec_syntax"] = {
            "rustc_public_nightly_rc": rc_rp,
            "rustc_public_stable_rc": rc_rp_st,
            "rustc_public_runs": rp_runs,
            "register_tool_stable_rc": run_cmd([stable_rustc, "--edition=2024", "--crate-type=rlib", reg_rs, "-o", os.path.join(td, "r1.rlib")])[0],
            "register_tool_nightly_rc": run_cmd([nightly_rustc, "--edition=2024", "--crate-type=rlib", reg_rs, "-o", os.path.join(td, "r2.rlib")])[0],
            "doc_attr_stable_rc": run_cmd([stable_rustc, "--edition=2024", "--crate-type=rlib", doc_rs, "-o", os.path.join(td, "d1.rlib")])[0],
            "doc_attr_nightly_rc": run_cmd([nightly_rustc, "--edition=2024", "--crate-type=rlib", doc_rs, "-o", os.path.join(td, "d2.rlib")])[0],
        }

        # 7. Optional unmodified zerocopy 4-feature matrix
        if args.zerocopy_dir:
            zc_out = {}
            for flbl, fargs in [("no_default", ["--no-default-features"]), ("default", []), ("derive", ["--features", "derive"]), ("all_features", ["--all-features"])]:
                op = os.path.join(td, f"zc_{flbl}.json")
                env = os.environ.copy()
                env.update({
                    "RUSTC": nightly_rustc, "RUSTC_WRAPPER": driver_bin,
                    "CARGO_TARGET_DIR": os.path.join(td, f"zc_tgt_{flbl}"),
                    "PROBE_CRATE_FILTER": "zerocopy", "PROBE_MODE": "ub",
                    "PROBE_PRESERVE_UB": "1", "PROBE_CONTINUE": "1", "PROBE_OUT": op,
                })
                rc, _, se, dt = run_cmd([nightly_cargo, "build", "--lib", "--offline"] + fargs, cwd=args.zerocopy_dir, env=env)
                assert rc == 0, f"zerocopy {flbl} failed: {se}"
                zc_out[flbl] = json.load(open(op))
            results["zerocopy"] = zc_out

    if args.json_out:
        with open(args.json_out, "w") as f:
            json.dump(results, f, indent=2)
    else:
        print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
