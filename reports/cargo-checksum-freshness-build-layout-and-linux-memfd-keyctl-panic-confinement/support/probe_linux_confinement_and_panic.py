#!/usr/bin/env python3
"""Reproducible Linux x86_64 confinement and Rust panic/seccomp probes:
1. Landlock ABI v9 (0 EXECUTE grants on /) vs dynamic ELF and pure static ELF in memfd_create + execveat(AT_EMPTY_PATH), plus seccomp closure.
2. Linux KEY_SPEC_USER_KEYRING (-4) persistence across direct child, same bwrap invocation, and cross host->bwrap boundaries.
3. Rust (1.100.0) panic=unwind (catch_unwind, thread panic, uncaught panic, abort) and panic=abort under signal-blocking seccomp.
"""
from __future__ import annotations

import argparse
import json
import os
import platform
import struct
import subprocess
import sys
import tempfile


PROBE_RS = r'''use std::{env, ffi::CString, fs, os::raw::{c_char, c_int, c_long, c_uint, c_void}, ptr};

#[repr(C)]
struct LandlockRulesetAttr {
    handled_access_fs: u64,
    handled_access_net: u64,
    scoped: u64,
}

#[repr(C)]
struct LandlockPathBeneathAttr {
    allowed_access: u64,
    parent_fd: i32,
}

#[repr(C)]
struct SockFprog {
    len: u16,
    filter: *const SockFilter,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct SockFilter {
    code: u16,
    jt: u8,
    jf: u8,
    k: u32,
}

unsafe extern "C" {
    fn syscall(num: c_long, ...) -> c_long;
    fn prctl(option: c_int, ...) -> c_int;
    fn open(pathname: *const c_char, flags: c_int, ...) -> c_int;
    fn close(fd: c_int) -> c_int;
    fn write(fd: c_int, buf: *const c_void, count: usize) -> isize;
    fn fork() -> c_int;
    fn waitpid(pid: c_int, status: *mut c_int, options: c_int) -> c_int;
    fn execve(pathname: *const c_char, argv: *const *const c_char, envp: *const *const c_char) -> c_int;
    fn __errno_location() -> *mut c_int;
}

const O_PATH: c_int = 0o10000000;
const O_CLOEXEC: c_int = 0o2000000;
const PR_SET_NO_NEW_PRIVS: c_int = 38;
const PR_SET_SECCOMP: c_int = 22;
const SECCOMP_MODE_FILTER: c_int = 2;

const SYS_LANDLOCK_CREATE_RULESET: c_long = 444;
const SYS_LANDLOCK_ADD_RULE: c_long = 445;
const SYS_LANDLOCK_RESTRICT_SELF: c_long = 446;
const SYS_MEMFD_CREATE: c_long = 319;
const SYS_EXECVEAT: c_long = 322;
const SYS_ADD_KEY: c_long = 248;
const SYS_KEYCTL: c_long = 250;

const LANDLOCK_RULE_PATH_BENEATH: c_uint = 1;
const LANDLOCK_ACCESS_FS_EXECUTE: u64 = 1 << 0;
const LANDLOCK_ACCESS_FS_READ_FILE: u64 = 1 << 2;
const LANDLOCK_ACCESS_FS_READ_DIR: u64 = 1 << 3;

fn last_errno() -> i32 { unsafe { *__errno_location() } }

fn install_landlock_no_exec() -> Result<(), String> {
    let attr = LandlockRulesetAttr {
        handled_access_fs: LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR,
        handled_access_net: 0,
        scoped: 0,
    };
    let rs = unsafe { syscall(SYS_LANDLOCK_CREATE_RULESET, &attr as *const _, std::mem::size_of::<LandlockRulesetAttr>(), 0) };
    if rs < 0 { return Err(format!("create_ruleset errno={}", last_errno())); }
    let root_c = CString::new("/").unwrap();
    let root_fd = unsafe { open(root_c.as_ptr(), O_PATH | O_CLOEXEC) };
    if root_fd < 0 { return Err(format!("open / errno={}", last_errno())); }
    let pb = LandlockPathBeneathAttr {
        allowed_access: LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR,
        parent_fd: root_fd,
    };
    let r_add = unsafe { syscall(SYS_LANDLOCK_ADD_RULE, rs as c_int, LANDLOCK_RULE_PATH_BENEATH, &pb as *const _, 0) };
    unsafe { close(root_fd) };
    if r_add < 0 { return Err(format!("add_rule errno={}", last_errno())); }
    if unsafe { prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) } != 0 {
        return Err(format!("no_new_privs errno={}", last_errno()));
    }
    let r_res = unsafe { syscall(SYS_LANDLOCK_RESTRICT_SELF, rs as c_int, 0) };
    unsafe { close(rs as c_int) };
    if r_res < 0 { return Err(format!("restrict_self errno={}", last_errno())); }
    Ok(())
}

fn install_seccomp_block_syscalls(blocked: &[u32], errno_val: u32) -> Result<(), String> {
    if unsafe { prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) } != 0 {
        return Err(format!("no_new_privs errno={}", last_errno()));
    }
    let mut prog: Vec<SockFilter> = Vec::new();
    prog.push(SockFilter { code: 0x20, jt: 0, jf: 0, k: 4 });
    prog.push(SockFilter { code: 0x15, jt: 1, jf: 0, k: 0xc000003e });
    prog.push(SockFilter { code: 0x06, jt: 0, jf: 0, k: 0 });
    prog.push(SockFilter { code: 0x20, jt: 0, jf: 0, k: 0 });
    for (i, &nr) in blocked.iter().enumerate() {
        let remaining = blocked.len() - 1 - i;
        prog.push(SockFilter { code: 0x15, jt: (remaining + 1) as u8, jf: 0, k: nr });
    }
    prog.push(SockFilter { code: 0x06, jt: 0, jf: 0, k: 0x7fff0000 });
    prog.push(SockFilter { code: 0x06, jt: 0, jf: 0, k: 0x00050000 | (errno_val & 0xffff) });
    let fprog = SockFprog { len: prog.len() as u16, filter: prog.as_ptr() };
    if unsafe { prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, &fprog as *const _, 0, 0) } != 0 {
        return Err(format!("seccomp errno={}", last_errno()));
    }
    Ok(())
}

fn try_exec_path(path: &str) -> String {
    let pid = unsafe { fork() };
    if pid == 0 {
        let p = CString::new(path).unwrap();
        let argv = [p.as_ptr(), ptr::null()];
        let envp: [*const c_char; 1] = [ptr::null()];
        unsafe { execve(p.as_ptr(), argv.as_ptr(), envp.as_ptr()) };
        let e = last_errno();
        std::process::exit(if e == 13 { 113 } else { 100 + (e & 0x7f) });
    }
    let mut st: c_int = 0;
    unsafe { waitpid(pid, &mut st, 0) };
    if (st & 0x7f) == 0 { format!("exit={}", (st >> 8) & 0xff) } else { format!("sig={}", st & 0x7f) }
}

fn try_memfd_exec(payload_bytes: &[u8]) -> String {
    let name = CString::new("x").unwrap();
    let mfd = unsafe { syscall(SYS_MEMFD_CREATE, name.as_ptr(), 1u32) };
    if mfd < 0 { return format!("memfd_create_err={}", last_errno()); }
    let fd = mfd as c_int;
    let mut off = 0;
    while off < payload_bytes.len() {
        let w = unsafe { write(fd, payload_bytes[off..].as_ptr() as *const c_void, payload_bytes.len() - off) };
        if w <= 0 { break; }
        off += w as usize;
    }
    let pid = unsafe { fork() };
    if pid == 0 {
        let empty = CString::new("").unwrap();
        let argv = [empty.as_ptr(), ptr::null()];
        let envp: [*const c_char; 1] = [ptr::null()];
        unsafe { syscall(SYS_EXECVEAT, fd, empty.as_ptr(), argv.as_ptr(), envp.as_ptr(), 0x1000) };
        let e = last_errno();
        std::process::exit(100 + (e & 0x7f));
    }
    let mut st: c_int = 0;
    unsafe { waitpid(pid, &mut st, 0) };
    unsafe { close(fd) };
    if (st & 0x7f) == 0 { format!("exit={}", (st >> 8) & 0xff) } else { format!("sig={}", st & 0x7f) }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    match args[1].as_str() {
        "landlock_memfd" => {
            let block_seccomp = args.get(2).map(|s| s == "seccomp").unwrap_or(false);
            let bytes = fs::read(&args[3]).unwrap();
            let ll = install_landlock_no_exec();
            let sc = if block_seccomp { install_seccomp_block_syscalls(&[319, 322], 1) } else { Ok(()) };
            let path_exec = try_exec_path("/usr/bin/true");
            let memfd_exec = try_memfd_exec(&bytes);
            println!("LL={:?} SC={:?} PATH_EXEC={} MEMFD_EXEC={}", ll, sc, path_exec, memfd_exec);
        }
        "key_write" => {
            let ring_id: c_int = if args[2] == "user" { -4 } else { -3 };
            let kt = CString::new("user").unwrap();
            let desc = CString::new("confinement_probe_key").unwrap();
            let payload = b"secret123";
            let kid = unsafe { syscall(SYS_ADD_KEY, kt.as_ptr(), desc.as_ptr(), payload.as_ptr(), payload.len(), ring_id) };
            println!("ADD_KEY id={} errno={}", kid, if kid < 0 { last_errno() } else { 0 });
        }
        "key_read" => {
            let ring_id: c_int = if args[2] == "user" { -4 } else { -3 };
            let kt = CString::new("user").unwrap();
            let desc = CString::new("confinement_probe_key").unwrap();
            let kid = unsafe { syscall(SYS_KEYCTL, 10, ring_id, kt.as_ptr(), desc.as_ptr(), 0) };
            println!("SEARCH_KEY id={} errno={}", kid, if kid < 0 { last_errno() } else { 0 });
        }
        "key_cleanup" => {
            let ring_id: c_int = if args[2] == "user" { -4 } else { -3 };
            let kt = CString::new("user").unwrap();
            let desc = CString::new("confinement_probe_key").unwrap();
            let kid = unsafe { syscall(SYS_KEYCTL, 10, ring_id, kt.as_ptr(), desc.as_ptr(), 0) };
            let inv = if kid >= 0 { unsafe { syscall(SYS_KEYCTL, 21, kid) } } else { -1 };
            println!("CLEANUP found={} inv={}", kid, inv);
        }
        "seccomp_exec" => {
            let blocked: Vec<u32> = if args[2].is_empty() { vec![] } else { args[2].split(',').map(|x| x.parse().unwrap()).collect() };
            if !blocked.is_empty() {
                install_seccomp_block_syscalls(&blocked, 1).unwrap();
            }
            let prog = CString::new(args[3].as_str()).unwrap();
            let cargs: Vec<CString> = args[3..].iter().map(|s| CString::new(s.as_str()).unwrap()).collect();
            let mut ptrs: Vec<*const c_char> = cargs.iter().map(|s| s.as_ptr()).collect();
            ptrs.push(ptr::null());
            let envp: [*const c_char; 1] = [ptr::null()];
            unsafe { execve(prog.as_ptr(), ptrs.as_ptr(), envp.as_ptr()) };
            panic!("execve failed {}", last_errno());
        }
        _ => panic!("unknown mode"),
    }
}
'''


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--toolchain", default="1.100.0")
    ap.add_argument("--json-out")
    args = ap.parse_args()

    if platform.machine() != "x86_64" or platform.system() != "Linux":
        raise SystemExit("Requires Linux x86_64")

    results: dict = {}
    with tempfile.TemporaryDirectory() as tmp:
        cargo_home = os.path.join(tmp, "ch")
        os.makedirs(cargo_home)
        rust_env = {
            "PATH": os.path.expanduser("~/.cargo/bin") + ":/usr/local/bin:/usr/bin:/bin",
            "HOME": tmp,
            "CARGO_HOME": cargo_home,
            "RUSTUP_HOME": os.environ.get("RUSTUP_HOME", os.path.expanduser("~/.rustup")),
        }
        tc_flag = f"+{args.toolchain}"

        payload_rs = os.path.join(tmp, "payload.rs")
        payload_bin = os.path.join(tmp, "payload_bin")
        static_bin = os.path.join(tmp, "static_bin")
        probe_rs = os.path.join(tmp, "probe.rs")
        probe_bin = os.path.join(tmp, "probe")
        panic_rs = os.path.join(tmp, "panic.rs")
        pu_bin = os.path.join(tmp, "panic_unwind")
        pa_bin = os.path.join(tmp, "panic_abort")

        with open(payload_rs, "w", encoding="utf-8") as f:
            f.write('fn main() { println!("MEMFD_PAYLOAD_EXECUTED"); }\n')
        with open(probe_rs, "w", encoding="utf-8") as f:
            f.write(PROBE_RS)
        with open(panic_rs, "w", encoding="utf-8") as f:
            f.write(r'''use std::{env, panic, thread};
fn main() {
    match env::args().nth(1).as_deref() {
        Some("catch") => println!("CAUGHT_ERR={}", panic::catch_unwind(|| panic!("caught")).is_err()),
        Some("thread") => println!("THREAD_ERR={}", thread::spawn(|| panic!("thread")).join().is_err()),
        Some("uncaught") => panic!("uncaught"),
        Some("abort") => std::process::abort(),
        _ => panic!("bad arg"),
    }
}
''')

        code = b"\xb8\x3c\x00\x00\x00\xbf\x2a\x00\x00\x00\x0f\x05"
        ehdr_size, phdr_size = 64, 56
        entry = 0x400000 + ehdr_size + phdr_size
        filesz = ehdr_size + phdr_size + len(code)
        ehdr = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01" + b"\x00" * 9, 2, 0x3E, 1, entry, ehdr_size, 0, 0, ehdr_size, phdr_size, 1, 0, 0, 0)
        phdr = struct.pack("<IIQQQQQQ", 1, 5, 0, 0x400000, 0x400000, filesz, filesz, 0x1000)
        with open(static_bin, "wb") as sf:
            sf.write(ehdr + phdr + code)
        os.chmod(static_bin, 0o755)

        subprocess.run(["rustc", tc_flag, "--edition", "2024", "-O", payload_rs, "-o", payload_bin], env=rust_env, check=True)
        subprocess.run(["rustc", tc_flag, "--edition", "2024", "-O", probe_rs, "-o", probe_bin], env=rust_env, check=True)
        subprocess.run(["rustc", tc_flag, "--edition", "2024", "-O", panic_rs, "-o", pu_bin], env=rust_env, check=True)
        subprocess.run(["rustc", tc_flag, "--edition", "2024", "-O", "-C", "panic=abort", panic_rs, "-o", pa_bin], env=rust_env, check=True)

        bwrap_all = ["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--ro-bind", tmp, tmp, "--unshare-all", "--die-with-parent"]
        bwrap_no_user = ["bwrap", "--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc", "--tmpfs", "/tmp", "--ro-bind", tmp, tmp, "--unshare-pid", "--unshare-net", "--unshare-ipc"]

        results["landlock_memfd"] = {
            "dynamic_elf_landlock_no_exec": subprocess.run([*bwrap_all, probe_bin, "landlock_memfd", "no", payload_bin], capture_output=True, text=True).stdout.strip(),
            "static_elf_landlock_no_exec": subprocess.run([*bwrap_all, probe_bin, "landlock_memfd", "no", static_bin], capture_output=True, text=True).stdout.strip(),
            "static_elf_landlock_plus_seccomp": subprocess.run([*bwrap_all, probe_bin, "landlock_memfd", "seccomp", static_bin], capture_output=True, text=True).stdout.strip(),
        }

        seq_cmd = f"{probe_bin} key_write user; {probe_bin} key_read user"
        r_host_w = subprocess.run([probe_bin, "key_write", "user"], capture_output=True, text=True).stdout.strip()
        r_direct_r = subprocess.run([probe_bin, "key_read", "user"], capture_output=True, text=True).stdout.strip()
        r_cross_all = subprocess.run([*bwrap_all, probe_bin, "key_read", "user"], capture_output=True, text=True).stdout.strip()
        r_cross_no_u = subprocess.run([*bwrap_no_user, probe_bin, "key_read", "user"], capture_output=True, text=True).stdout.strip()
        r_cleanup = subprocess.run([probe_bin, "key_cleanup", "user"], capture_output=True, text=True).stdout.strip()
        results["keyrings"] = {
            "in_bwrap_same_userns": subprocess.run([*bwrap_no_user, "sh", "-c", seq_cmd], capture_output=True, text=True).stdout.strip(),
            "in_bwrap_unshare_all": subprocess.run([*bwrap_all, "sh", "-c", seq_cmd], capture_output=True, text=True).stdout.strip(),
            "host_write": r_host_w,
            "direct_host_child_read": r_direct_r,
            "cross_host_to_unshare_user": r_cross_all,
            "cross_host_to_bwrap_without_unshare_user": r_cross_no_u,
            "host_cleanup": r_cleanup,
        }

        sig_blocked = "62,200,234,424"
        panics = {}
        for label, bpath, cases in [("panic_unwind", pu_bin, ["catch", "thread", "uncaught", "abort"]), ("panic_abort", pa_bin, ["uncaught", "abort"])]:
            for case in cases:
                for slabel, blk in [("baseline", ""), ("seccomp_no_signals", sig_blocked)]:
                    p = subprocess.run([probe_bin, "seccomp_exec", blk, bpath, case], capture_output=True, text=True)
                    panics[f"{label}_{case}_{slabel}"] = {"rc": p.returncode, "stdout": p.stdout.strip()}
        results["rust_panic_seccomp"] = panics

    text = json.dumps(results, indent=2)
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            f.write(text + "\n")
    else:
        print(text)
    return 0


if __name__ == "__main__":
    sys.exit(main())
