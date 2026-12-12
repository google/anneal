#!/usr/bin/env python3
"""Complete strace build-input closure audit across Linux x86_64 TCB-launcher regimes.

Compares four clean offline builds under `strace -f -e trace=%file,execve`:
  - Regime A: C confinement shim (`gcc`) + Rust `std` outer gate (`x86_64-unknown-linux-gnu` static-PIE)
  - Regime B0 (contrast): Pure-Rust `std` (`x86_64-unknown-linux-gnu` static-PIE, zero C shim)
  - Regime B: Pure-Rust `std` (`x86_64-unknown-linux-musl` static-PIE + bundled `rust-lld`, zero `cc`/`gcc`)
  - Regime C: Pure-Rust `#![no_std]` + `#![no_main]` direct-syscall confinement trampoline (`rust-lld -nostdlib`)

Prints a JSON summary categorizing every successfully opened file and executed binary.
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

C_SHIM_SRC = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/audit.h>
#include <linux/close_range.h>
#include <linux/filter.h>
#include <linux/landlock.h>
#include <linux/seccomp.h>
#include <stdint.h>
#include <sys/prctl.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <unistd.h>

int c_shim_confine_probe(void) {
    if (prctl(PR_SET_DUMPABLE, 0, 0, 0, 0) != 0) return -1;
    struct rlimit rl = {0, 0};
    if (setrlimit(RLIMIT_CORE, &rl) != 0) return -2;
    if (syscall(SYS_close_range, 3U, ~0U, 0U) != 0) return -3;
    long abi = syscall(SYS_landlock_create_ruleset, NULL, 0, LANDLOCK_CREATE_RULESET_VERSION);
    if (abi < 1) return -4;
    if (prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0) return -5;
    struct sock_filter f[] = {
        BPF_STMT(BPF_LD | BPF_W | BPF_ABS, 0),
        BPF_STMT(BPF_RET | BPF_K, SECCOMP_RET_ALLOW),
    };
    struct sock_fprog prog = { .len = 2, .filter = f };
    if (syscall(SYS_seccomp, SECCOMP_SET_MODE_FILTER, 0, &prog) != 0) return -6;
    return (int)abi;
}
"""

RUST_GATE_CALLING_C = r"""
unsafe extern "C" {
    fn c_shim_confine_probe() -> i32;
}
fn main() {
    let abi = unsafe { c_shim_confine_probe() };
    if abi < 1 {
        std::process::exit(1);
    }
    println!("c_shim_abi={}", abi);
}
"""

NOSTD_TRAMPOLINE_RS = r"""
#![no_std]
#![no_main]

use core::arch::asm;
use core::mem::size_of;
use core::panic::PanicInfo;

const NR_CLOSE: usize = 3;
const NR_WRITE: usize = 1;
const NR_EXECVE: usize = 59;
const NR_PRCTL: usize = 157;
const NR_SETRLIMIT: usize = 160;
const NR_EXIT_GROUP: usize = 231;
const NR_SECCOMP: usize = 317;
const NR_CLOSE_RANGE: usize = 436;
const NR_LANDLOCK_CREATE_RULESET: usize = 444;
const NR_LANDLOCK_RESTRICT_SELF: usize = 446;

const PR_SET_DUMPABLE: usize = 4;
const PR_SET_NO_NEW_PRIVS: usize = 38;
const RLIMIT_CORE: usize = 4;
const SECCOMP_SET_MODE_FILTER: usize = 1;
const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;
const SECCOMP_RET_ERRNO: u32 = 0x0005_0000;
const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
const AUDIT_ARCH_X86_64: u32 = 0xc000_003e;
const NR_SOCKET: u32 = 41;
const EPERM: u32 = 1;

const BPF_LD_W_ABS: u16 = 0x20;
const BPF_JMP_JEQ_K: u16 = 0x15;
const BPF_RET_K: u16 = 0x06;

#[repr(C)]
struct RLimit64 { rlim_cur: u64, rlim_max: u64 }
#[repr(C)]
struct LandlockRulesetAttrV1 { handled_access_fs: u64 }
#[repr(C)]
struct SockFilter { code: u16, jt: u8, jf: u8, k: u32 }
#[repr(C)]
struct SockFprog { len: u16, filter: *const SockFilter }

#[inline(always)]
unsafe fn sc1(nr: usize, a0: usize) -> isize {
    let ret: isize;
    unsafe { asm!("syscall", inlateout("rax") nr => ret, in("rdi") a0, lateout("rcx") _, lateout("r11") _, options(nostack)); }
    ret
}
#[inline(always)]
unsafe fn sc2(nr: usize, a0: usize, a1: usize) -> isize {
    let ret: isize;
    unsafe { asm!("syscall", inlateout("rax") nr => ret, in("rdi") a0, in("rsi") a1, lateout("rcx") _, lateout("r11") _, options(nostack)); }
    ret
}
#[inline(always)]
unsafe fn sc3(nr: usize, a0: usize, a1: usize, a2: usize) -> isize {
    let ret: isize;
    unsafe { asm!("syscall", inlateout("rax") nr => ret, in("rdi") a0, in("rsi") a1, in("rdx") a2, lateout("rcx") _, lateout("r11") _, options(nostack)); }
    ret
}
#[inline(always)]
unsafe fn sc5(nr: usize, a0: usize, a1: usize, a2: usize, a3: usize, a4: usize) -> isize {
    let ret: isize;
    unsafe { asm!("syscall", inlateout("rax") nr => ret, in("rdi") a0, in("rsi") a1, in("rdx") a2, in("r10") a3, in("r8") a4, lateout("rcx") _, lateout("r11") _, options(nostack)); }
    ret
}

#[inline(always)]
fn is_err(r: isize) -> bool { (r as usize) >= (-4095isize as usize) }

#[inline(always)]
fn exit(code: usize) -> ! {
    unsafe { let _ = sc1(NR_EXIT_GROUP, code); }
    loop {}
}

#[unsafe(naked)]
#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    // Linux x86_64 kernel enters _start with RSP 16-byte aligned; align and
    // transfer via `call` so rust_entry observes SysV ABI (RSP % 16 == 8).
    core::arch::naked_asm!(
        "and rsp, -16",
        "call {entry}",
        entry = sym rust_entry,
    );
}

extern "C" fn rust_entry() -> ! {
    unsafe {
        if is_err(sc5(NR_PRCTL, PR_SET_DUMPABLE, 0, 0, 0, 0)) { exit(101); }
        let rl = RLimit64 { rlim_cur: 0, rlim_max: 0 };
        if is_err(sc2(NR_SETRLIMIT, RLIMIT_CORE, (&rl as *const RLimit64) as usize)) { exit(102); }
        if is_err(sc3(NR_CLOSE_RANGE, 3, u32::MAX as usize, 0)) { exit(103); }
        let attr = LandlockRulesetAttrV1 { handled_access_fs: (1u64 << 13) - 1 };
        let rfd = sc3(NR_LANDLOCK_CREATE_RULESET, (&attr as *const LandlockRulesetAttrV1) as usize, size_of::<LandlockRulesetAttrV1>(), 0);
        if is_err(rfd) { exit(104); }
        if is_err(sc5(NR_PRCTL, PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0)) { exit(105); }
        if is_err(sc2(NR_LANDLOCK_RESTRICT_SELF, rfd as usize, 0)) { exit(106); }
        let _ = sc1(NR_CLOSE, rfd as usize);
        let filter7: [SockFilter; 7] = [
            SockFilter { code: BPF_LD_W_ABS, jt: 0, jf: 0, k: 4 },
            SockFilter { code: BPF_JMP_JEQ_K, jt: 0, jf: 4, k: AUDIT_ARCH_X86_64 },
            SockFilter { code: BPF_LD_W_ABS, jt: 0, jf: 0, k: 0 },
            SockFilter { code: BPF_JMP_JEQ_K, jt: 1, jf: 0, k: NR_SOCKET },
            SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_ALLOW },
            SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_ERRNO | EPERM },
            SockFilter { code: BPF_RET_K, jt: 0, jf: 0, k: SECCOMP_RET_KILL_PROCESS },
        ];
        let prog = SockFprog { len: 7, filter: filter7.as_ptr() };
        if is_err(sc3(NR_SECCOMP, SECCOMP_SET_MODE_FILTER, 0, (&prog as *const SockFprog) as usize)) { exit(107); }
        // Verify seccomp blocks socket(2) with EPERM (-1)
        let s = sc3(NR_SOCKET as usize, 2, 1, 0);
        if s != -(EPERM as isize) { exit(108); }
        let _execve_nr = NR_EXECVE;
        let msg = b"nostd_confined_ok\n";
        let _ = sc3(NR_WRITE, 1, msg.as_ptr() as usize, msg.len());
    }
    exit(0)
}

#[panic_handler]
fn panic(_: &PanicInfo) -> ! { exit(255) }
"""

OPENAT_RE = re.compile(r'^\d+\s+(?:openat|openat2)\([^,]+,\s*"([^"]+)",\s*([^)]+)\)\s*=\s*(-?\d+)')
OPEN_RE = re.compile(r'^\d+\s+open\("([^"]+)",\s*([^)]+)\)\s*=\s*(-?\d+)')
EXECVE_RE = re.compile(r'^\d+\s+execve\("([^"]+)",\s*\[(.*?)\],\s*.*?\)\s*=\s*(\d+)')
READLINK_RE = re.compile(r'^\d+\s+readlink')


def normalize_path(p: str, cwd: str) -> str:
    if not p.startswith("/"):
        p = os.path.join(cwd, p)
    return os.path.normpath(p)


def classify_file(path: str, sysroot: str, workdir: str, extra_sources=()) -> str:
    if path.startswith(workdir) or path.startswith("/tmp/") or path in extra_sources:
        return "workspace_or_tmp"
    if path.startswith(sysroot):
        if "/self-contained/" in path or path.endswith((".o", ".a")):
            return "pinned_rust_sysroot_crt_or_libc"
        if path.endswith(".rlib"):
            return "pinned_rust_sysroot_rlib"
        if path.endswith(".rmeta"):
            return "pinned_rust_sysroot_rmeta"
        if path.endswith(".so") or ".so." in os.path.basename(path):
            return "pinned_rust_sysroot_runtime_so"
        return "pinned_rust_sysroot_other"
    if path.startswith("/proc/") or path.startswith("/sys/") or path.startswith("/dev/"):
        return "kernel_pseudo_fs"
    if "/bfd-plugins/" in path:
        return "unpinned_host_bfd_plugins"
    if path.startswith("/usr/lib/linux/uapi/") or path.startswith("/usr/include/") or ("/usr/lib/gcc/" in path and "/include" in path):
        if "/linux/" in path or "/asm" in path:
            return "unpinned_host_linux_uapi_headers"
        return "unpinned_host_c_headers"
    if path.startswith("/usr/lib/gcc/") or path.startswith("/usr/lib/x86_64-linux-gnu/") or path.startswith("/lib/x86_64-linux-gnu/"):
        base = os.path.basename(path)
        if base.endswith((".o", ".a")) or base.endswith(".specs"):
            return "unpinned_host_crt_and_static_archives"
        if any(k in base for k in [
            "libgmp", "libmpfr", "libmpc", "libisl", "libjansson", "libzstd",
            "libbfd", "libopcodes", "libctf", "libsframe", "libelf"
        ]):
            return "unpinned_host_c_compiler_libs"
        if "gconv" in path:
            return "unpinned_host_os_config_and_locale"
        if base in ("libc.so.6", "libdl.so.2", "libgcc_s.so.1", "libm.so.6", "libpthread.so.0", "librt.so.1", "libz.so.1"):
            return "unpinned_host_rustc_runtime_so"
        if base.endswith(".so") or ".so." in base:
            return "unpinned_host_extra_c_plugin_so"
        return "unpinned_host_toolchain_other"
    if path.startswith("/usr/libexec/gcc/") or path.startswith("/usr/bin/"):
        return "unpinned_host_toolchain_binaries"
    if path.startswith("/etc/") or "locale" in path or "gconv" in path:
        return "unpinned_host_os_config_and_locale"
    return "other_host_file"


def run_straced(label: str, cmd, env, cwd: str, sysroot: str, workdir: str, out_bin: str, extra_sources=()):
    trace_file = os.path.join(workdir, f"strace_{label}.log")
    strace_bin = shutil.which("strace")
    if not strace_bin:
        raise RuntimeError("strace not found in PATH")
    full_cmd = [strace_bin, "-f", "-e", "trace=%file,execve", "-s", "256", "-o", trace_file] + cmd
    p = subprocess.run(full_cmd, env=env, cwd=cwd, capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(f"{label} failed (rc={p.returncode}):\nSTDOUT:{p.stdout}\nSTDERR:{p.stderr}")

    opened_files = set()
    execs = []
    with open(trace_file, "r", errors="replace") as f:
        for line in f:
            m = EXECVE_RE.match(line)
            if m:
                prog, argv_str, rc = m.group(1), m.group(2), int(m.group(3))
                if rc == 0:
                    execs.append(prog)
                continue
            m = OPENAT_RE.match(line) or OPEN_RE.match(line)
            if m:
                path, flags, rc = m.group(1), m.group(2), int(m.group(3))
                if rc < 0:
                    continue
                if "O_DIRECTORY" in flags:
                    continue
                if "O_WRONLY" in flags or "O_CREAT" in flags:
                    # Only count readable inputs, not newly created outputs
                    if "O_RDWR" not in flags:
                        continue
                norm = normalize_path(path, cwd)
                if os.path.isdir(norm):
                    continue
                opened_files.add(norm)

    by_cat = {}
    for path in sorted(opened_files):
        cat = classify_file(path, sysroot, workdir, extra_sources=extra_sources)
        by_cat.setdefault(cat, []).append(path)

    # Compute exact counts:
    # (1) semantic build-input files whose bytes/headers/code flow into emitted artifact
    unpinned_semantic_cats = [
        "unpinned_host_linux_uapi_headers",
        "unpinned_host_c_headers",
        "unpinned_host_crt_and_static_archives",
        "unpinned_host_bfd_plugins",
        "unpinned_host_toolchain_other",
    ]
    # (2) C compiler & plugin runtime libraries (zero in pure-Rust musl/no_std!)
    unpinned_c_runtime_cats = [
        "unpinned_host_c_compiler_libs",
        "unpinned_host_extra_c_plugin_so",
        "unpinned_host_toolchain_binaries",
    ]
    # (3) All non-sysroot host files including rustc/rust-lld's own glibc runtime .so + /etc/ld.so.cache
    unpinned_all_cats = unpinned_semantic_cats + unpinned_c_runtime_cats + [
        "unpinned_host_rustc_runtime_so",
        "unpinned_host_os_config_and_locale",
        "other_host_file",
    ]

    unpinned_semantic = sum(len(by_cat.get(c, [])) for c in unpinned_semantic_cats)
    unpinned_c_runtime = sum(len(by_cat.get(c, [])) for c in unpinned_c_runtime_cats)
    unpinned_total = sum(len(by_cat.get(c, [])) for c in unpinned_all_cats)
    pinned_total = sum(len(by_cat.get(c, [])) for c in by_cat if c.startswith("pinned_"))

    # Execute produced binary to confirm it runs cleanly
    run_p = subprocess.run([out_bin], capture_output=True, text=True)
    bin_size = os.path.getsize(out_bin)
    stripped_bin = out_bin + ".stripped"
    shutil.copy2(out_bin, stripped_bin)
    subprocess.run(["strip", "--strip-all", stripped_bin], check=True)
    stripped_size = os.path.getsize(stripped_bin)

    return {
        "label": label,
        "execve_binaries": sorted(set(execs)),
        "execve_count": len(execs),
        "gcc_or_cc_invocations": sum(
            1 for e in execs
            if os.path.basename(e) in ("gcc", "cc", "cc1", "as", "collect2", "ar", "ld", "ld.bfd")
            or os.path.basename(e).endswith("-as")
        ),
        "unique_opened_files_total": len(opened_files),
        "pinned_rust_sysroot_total": pinned_total,
        "unpinned_host_semantic_inputs": unpinned_semantic,
        "unpinned_host_c_toolchain_runtime": unpinned_c_runtime,
        "unpinned_host_total_incl_runtime_so_and_etc": unpinned_total,
        "category_counts": {k: len(v) for k, v in sorted(by_cat.items())},
        "categories": by_cat,
        "binary_bytes": bin_size,
        "binary_stripped_bytes": stripped_size,
        "runtime_check_rc": run_p.returncode,
        "runtime_check_stdout": run_p.stdout.strip(),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pure-rust-src", help="Path to pure_rust_confinement.rs")
    ap.add_argument("--out-json", help="Optional output JSON path")
    args = ap.parse_args()

    script_dir = os.path.dirname(os.path.abspath(__file__))
    pure_rust_src = args.pure_rust_src or os.path.join(script_dir, "pure_rust_confinement.rs")
    if not os.path.exists(pure_rust_src):
        sys.exit(f"Missing {pure_rust_src}")

    sysroot = subprocess.check_output(["rustc", "--print", "sysroot"], text=True).strip()
    rustc_bin = os.path.join(sysroot, "bin/rustc")
    rust_lld = os.path.join(sysroot, "lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld")
    if not os.path.exists(rust_lld):
        sys.exit(f"Missing bundled rust-lld at {rust_lld}")

    musl_lib_dir = os.path.join(sysroot, "lib/rustlib/x86_64-unknown-linux-musl/lib")
    has_musl = os.path.isdir(musl_lib_dir)

    with tempfile.TemporaryDirectory(prefix="strace_closure_audit_") as workdir:
        c_src = os.path.join(workdir, "confinement_shim.c")
        c_obj = os.path.join(workdir, "confinement_shim.o")
        c_lib = os.path.join(workdir, "libconfine_shim.a")
        rs_c_gate = os.path.join(workdir, "rust_c_gate.rs")
        nostd_rs = os.path.join(workdir, "nostd_trampoline.rs")

        with open(c_src, "w") as f:
            f.write(C_SHIM_SRC)
        with open(rs_c_gate, "w") as f:
            f.write(RUST_GATE_CALLING_C)
        with open(nostd_rs, "w") as f:
            f.write(NOSTD_TRAMPOLINE_RS)

        env_clean = dict(os.environ)
        env_clean.pop("RUSTC_WRAPPER", None)
        env_clean.pop("RUSTFLAGS", None)

        results = {
            "rustc_version": subprocess.check_output([rustc_bin, "-Vv"], text=True).splitlines()[0],
            "sysroot": sysroot,
            "has_musl_target": has_musl,
            "regimes": {},
        }

        # Regime A: C confinement shim (gcc + ar) + Rust std outer gate (gnu static-PIE)
        bin_a = os.path.join(workdir, "regime_a_bin")
        build_a_sh = os.path.join(workdir, "build_a.sh")
        with open(build_a_sh, "w") as f:
            f.write(
                f"#!/bin/sh\nset -e\n"
                f"gcc -O2 -fPIE -c {c_src} -o {c_obj}\n"
                f"ar rcs {c_lib} {c_obj}\n"
                f"{rustc_bin} --edition=2024 -O -C target-feature=+crt-static -C relocation-model=pie "
                f"-L native={workdir} -l static=confine_shim {rs_c_gate} -o {bin_a}\n"
            )
        os.chmod(build_a_sh, 0o755)
        results["regimes"]["regime_a_c_shim_gnu_spie"] = run_straced(
            "regime_a", [build_a_sh], env_clean, workdir, sysroot, workdir, bin_a
        )

        # Regime B0 (contrast): Pure-Rust std (gnu static-PIE, zero C shim, zero libc crate)
        bin_b0 = os.path.join(workdir, "regime_b0_bin")
        results["regimes"]["regime_b0_pure_rust_gnu_spie"] = run_straced(
            "regime_b0",
            [
                rustc_bin, "--edition=2021", "-O",
                "-C", "target-feature=+crt-static",
                "-C", "relocation-model=pie",
                pure_rust_src, "-o", bin_b0,
            ],
            env_clean, workdir, sysroot, workdir, bin_b0,
            extra_sources=(os.path.normpath(pure_rust_src),),
        )
        # Note: pure_rust_confinement expects --self-test; re-verify cleanly
        p_b0 = subprocess.run([bin_b0, "--self-test"], capture_output=True, text=True)
        results["regimes"]["regime_b0_pure_rust_gnu_spie"]["runtime_check_rc"] = p_b0.returncode
        results["regimes"]["regime_b0_pure_rust_gnu_spie"]["runtime_check_stdout"] = p_b0.stdout.strip()

        if has_musl:
            # Regime B: Pure-Rust std (musl static-PIE + bundled rust-lld, zero cc/gcc)
            bin_b = os.path.join(workdir, "regime_b_bin")
            env_b = {"PATH": "/nonexistent"}
            results["regimes"]["regime_b_pure_rust_musl_spie_lld"] = run_straced(
                "regime_b",
                [
                    rustc_bin, "--edition=2021", "-O",
                    "--target", "x86_64-unknown-linux-musl",
                    "-C", "target-feature=+crt-static",
                    "-C", "relocation-model=pie",
                    "-C", "link-self-contained=yes",
                    "-C", f"linker={rust_lld}",
                    "-C", "linker-flavor=ld.lld",
                    pure_rust_src, "-o", bin_b,
                ],
                env_b, workdir, sysroot, workdir, bin_b,
                extra_sources=(os.path.normpath(pure_rust_src),),
            )
            p_b = subprocess.run([bin_b, "--self-test"], capture_output=True, text=True)
            results["regimes"]["regime_b_pure_rust_musl_spie_lld"]["runtime_check_rc"] = p_b.returncode
            results["regimes"]["regime_b_pure_rust_musl_spie_lld"]["runtime_check_stdout"] = p_b.stdout.strip()

            # Regime C (PIE): #![no_std] + #![no_main] pure-Rust trampoline (rust-lld -nostdlib -pie --no-dynamic-linker)
            bin_c_pie = os.path.join(workdir, "regime_c_pie_bin")
            results["regimes"]["regime_c_nostd_pie_lld"] = run_straced(
                "regime_c_pie",
                [
                    rustc_bin, "--edition=2024", "-C", "opt-level=z", "-C", "panic=abort",
                    "--target", "x86_64-unknown-linux-musl",
                    "-C", "relocation-model=pie",
                    "-C", "link-self-contained=no",
                    "-C", f"linker={rust_lld}",
                    "-C", "linker-flavor=ld.lld",
                    "-C", "link-arg=-nostdlib",
                    "-C", "link-arg=-pie",
                    "-C", "link-arg=--no-dynamic-linker",
                    "-C", "link-arg=--gc-sections",
                    "-C", "link-arg=--build-id=none",
                    nostd_rs, "-o", bin_c_pie,
                ],
                env_b, workdir, sysroot, workdir, bin_c_pie,
            )

            # Regime C (ET_EXEC): #![no_std] + #![no_main] pure-Rust trampoline (rust-lld -nostdlib -static)
            bin_c_exec = os.path.join(workdir, "regime_c_exec_bin")
            results["regimes"]["regime_c_nostd_exec_lld"] = run_straced(
                "regime_c_exec",
                [
                    rustc_bin, "--edition=2024", "-C", "opt-level=z", "-C", "panic=abort",
                    "--target", "x86_64-unknown-linux-musl",
                    "-C", "relocation-model=static",
                    "-C", "link-self-contained=no",
                    "-C", f"linker={rust_lld}",
                    "-C", "linker-flavor=ld.lld",
                    "-C", "link-arg=-nostdlib",
                    "-C", "link-arg=-static",
                    "-C", "link-arg=--gc-sections",
                    "-C", "link-arg=--build-id=none",
                    nostd_rs, "-o", bin_c_exec,
                ],
                env_b, workdir, sysroot, workdir, bin_c_exec,
            )

        if args.out_json:
            with open(args.out_json, "w") as f:
                json.dump(results, f, indent=2)

        # Print concise summary table
        summary = {}
        for k, v in results["regimes"].items():
            summary[k] = {
                "execve_binaries": v["execve_binaries"],
                "gcc_or_cc_invocations": v["gcc_or_cc_invocations"],
                "unique_opened_files_total": v["unique_opened_files_total"],
                "pinned_rust_sysroot_total": v["pinned_rust_sysroot_total"],
                "unpinned_host_semantic_inputs": v["unpinned_host_semantic_inputs"],
                "unpinned_host_total_incl_runtime_so_and_etc": v["unpinned_host_total_incl_runtime_so_and_etc"],
                "category_counts": v["category_counts"],
                "binary_bytes": v["binary_bytes"],
                "binary_stripped_bytes": v["binary_stripped_bytes"],
                "runtime_check_rc": v["runtime_check_rc"],
            }
        print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
