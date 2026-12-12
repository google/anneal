//! Pure-Rust direct Linux UAPI syscall confinement prototype (`x86_64` + `aarch64`).
//!
//! Zero `libc` crate, zero C headers, zero external dependencies.
//! Implements `landlock_create_ruleset`, `landlock_add_rule`, `landlock_restrict_self`,
//! `prctl` (`PR_SET_NO_NEW_PRIVS`, `PR_SET_DUMPABLE`, `PR_SET_CHILD_SUBREAPER`),
//! `seccomp` (`SECCOMP_SET_MODE_FILTER`), `close_range`, `setrlimit` / `prlimit64`,
//! and `execve` via `core::arch::asm!`.
//!
//! Usage:
//!   pure_rust_confinement --self-test
//!   pure_rust_confinement --confine <allow_ro_dir> <child_bin> [child_args...]
//!   pure_rust_confinement --child-probe <allowed_file> <denied_file> <leaked_fd>

use core::mem::{offset_of, size_of};
use std::env;
use std::ffi::CString;
use std::fs;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::process;

// ---------------------------------------------------------------------------
// Architecture-pinned Linux UAPI syscall numbers & divergent constants
// ---------------------------------------------------------------------------

#[cfg(target_arch = "x86_64")]
mod arch {
    use core::arch::asm;
    pub const NR_READ: usize = 0;
    pub const NR_CLOSE: usize = 3;
    pub const NR_SOCKET: usize = 41;
    pub const NR_FORK: usize = 57;
    pub const NR_EXECVE: usize = 59;
    pub const NR_WAIT4: usize = 61;
    pub const NR_GETRLIMIT: usize = 97;
    pub const NR_PTRACE: usize = 101;
    pub const NR_PRCTL: usize = 157;
    pub const NR_SETRLIMIT: usize = 160;
    pub const NR_EXIT_GROUP: usize = 231;
    pub const NR_OPENAT: usize = 257;
    pub const NR_PRLIMIT64: usize = 302;
    pub const NR_SECCOMP: usize = 317;
    pub const NR_CLOSE_RANGE: usize = 436;
    pub const NR_LANDLOCK_CREATE_RULESET: usize = 444;
    pub const NR_LANDLOCK_ADD_RULE: usize = 445;
    pub const NR_LANDLOCK_RESTRICT_SELF: usize = 446;

    // EM_X86_64 (62) | __AUDIT_ARCH_64BIT (0x80000000) | __AUDIT_ARCH_LE (0x40000000)
    pub const AUDIT_ARCH_CURRENT: u32 = 0xc000_003e;

    // Architecture-dependent openat(2) flags (differ from aarch64!)
    pub const O_DIRECTORY: usize = 0x10000; // 0o0200000
    pub const O_NOFOLLOW: usize = 0x20000;  // 0o0400000
    pub const O_CLOEXEC: usize = 0x80000;   // 0o2000000
    pub const O_PATH: usize = 0x200000;     // 0o10000000

    #[inline(always)]
    pub unsafe fn syscall1(nr: usize, a0: usize) -> isize {
        let ret: isize;
        unsafe {
            asm!(
                "syscall",
                inlateout("rax") nr => ret,
                in("rdi") a0,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack),
            );
        }
        ret
    }

    #[inline(always)]
    pub unsafe fn syscall2(nr: usize, a0: usize, a1: usize) -> isize {
        let ret: isize;
        unsafe {
            asm!(
                "syscall",
                inlateout("rax") nr => ret,
                in("rdi") a0,
                in("rsi") a1,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack),
            );
        }
        ret
    }

    #[inline(always)]
    pub unsafe fn syscall3(nr: usize, a0: usize, a1: usize, a2: usize) -> isize {
        let ret: isize;
        unsafe {
            asm!(
                "syscall",
                inlateout("rax") nr => ret,
                in("rdi") a0,
                in("rsi") a1,
                in("rdx") a2,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack),
            );
        }
        ret
    }

    #[inline(always)]
    pub unsafe fn syscall4(nr: usize, a0: usize, a1: usize, a2: usize, a3: usize) -> isize {
        let ret: isize;
        unsafe {
            asm!(
                "syscall",
                inlateout("rax") nr => ret,
                in("rdi") a0,
                in("rsi") a1,
                in("rdx") a2,
                in("r10") a3,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack),
            );
        }
        ret
    }

    #[inline(always)]
    pub unsafe fn syscall5(
        nr: usize,
        a0: usize,
        a1: usize,
        a2: usize,
        a3: usize,
        a4: usize,
    ) -> isize {
        let ret: isize;
        unsafe {
            asm!(
                "syscall",
                inlateout("rax") nr => ret,
                in("rdi") a0,
                in("rsi") a1,
                in("rdx") a2,
                in("r10") a3,
                in("r8") a4,
                lateout("rcx") _,
                lateout("r11") _,
                options(nostack),
            );
        }
        ret
    }
}

#[cfg(target_arch = "aarch64")]
mod arch {
    use core::arch::asm;
    pub const NR_OPENAT: usize = 56;
    pub const NR_CLOSE: usize = 57;
    pub const NR_READ: usize = 63;
    pub const NR_EXIT_GROUP: usize = 94;
    pub const NR_PTRACE: usize = 117;
    pub const NR_GETRLIMIT: usize = 163;
    pub const NR_SETRLIMIT: usize = 164;
    pub const NR_PRCTL: usize = 167;
    pub const NR_SOCKET: usize = 198;
    pub const NR_CLONE: usize = 220;
    pub const NR_EXECVE: usize = 221;
    pub const NR_WAIT4: usize = 260;
    pub const NR_PRLIMIT64: usize = 261;
    pub const NR_SECCOMP: usize = 277;
    pub const NR_CLOSE_RANGE: usize = 436;
    pub const NR_LANDLOCK_CREATE_RULESET: usize = 444;
    pub const NR_LANDLOCK_ADD_RULE: usize = 445;
    pub const NR_LANDLOCK_RESTRICT_SELF: usize = 446;

    // EM_AARCH64 (183) | __AUDIT_ARCH_64BIT (0x80000000) | __AUDIT_ARCH_LE (0x40000000)
    pub const AUDIT_ARCH_CURRENT: u32 = 0xc000_00b7;

    // Architecture-dependent openat(2) flags (differ from x86_64!)
    pub const O_DIRECTORY: usize = 0x4000;  // 0o0040000 (0x10000 is O_DIRECT on aarch64!)
    pub const O_NOFOLLOW: usize = 0x8000;   // 0o0100000 (0x20000 is O_LARGEFILE on aarch64!)
    pub const O_CLOEXEC: usize = 0x80000;   // 0o2000000
    pub const O_PATH: usize = 0x200000;     // 0o10000000

    #[inline(always)]
    pub unsafe fn syscall1(nr: usize, a0: usize) -> isize {
        let ret: isize;
        unsafe {
            asm!(
                "svc #0",
                in("x8") nr,
                inlateout("x0") a0 => ret,
                options(nostack),
            );
        }
        ret
    }

    #[inline(always)]
    pub unsafe fn syscall2(nr: usize, a0: usize, a1: usize) -> isize {
        let ret: isize;
        unsafe {
            asm!(
                "svc #0",
                in("x8") nr,
                inlateout("x0") a0 => ret,
                in("x1") a1,
                options(nostack),
            );
        }
        ret
    }

    #[inline(always)]
    pub unsafe fn syscall3(nr: usize, a0: usize, a1: usize, a2: usize) -> isize {
        let ret: isize;
        unsafe {
            asm!(
                "svc #0",
                in("x8") nr,
                inlateout("x0") a0 => ret,
                in("x1") a1,
                in("x2") a2,
                options(nostack),
            );
        }
        ret
    }

    #[inline(always)]
    pub unsafe fn syscall4(nr: usize, a0: usize, a1: usize, a2: usize, a3: usize) -> isize {
        let ret: isize;
        unsafe {
            asm!(
                "svc #0",
                in("x8") nr,
                inlateout("x0") a0 => ret,
                in("x1") a1,
                in("x2") a2,
                in("x3") a3,
                options(nostack),
            );
        }
        ret
    }

    #[inline(always)]
    pub unsafe fn syscall5(
        nr: usize,
        a0: usize,
        a1: usize,
        a2: usize,
        a3: usize,
        a4: usize,
    ) -> isize {
        let ret: isize;
        unsafe {
            asm!(
                "svc #0",
                in("x8") nr,
                inlateout("x0") a0 => ret,
                in("x1") a1,
                in("x2") a2,
                in("x3") a3,
                in("x4") a4,
                options(nostack),
            );
        }
        ret
    }
}

// ---------------------------------------------------------------------------
// Architecture-invariant Linux UAPI constants & exact ABI structs
// ---------------------------------------------------------------------------

const AT_FDCWD: usize = (-100isize) as usize;
const O_RDONLY: usize = 0;
const O_WRONLY: usize = 1;

const PR_GET_DUMPABLE: usize = 3;
const PR_SET_DUMPABLE: usize = 4;
const PR_SET_CHILD_SUBREAPER: usize = 36;
const PR_GET_CHILD_SUBREAPER: usize = 37;
const PR_SET_NO_NEW_PRIVS: usize = 38;
const PR_GET_NO_NEW_PRIVS: usize = 39;

const RLIMIT_CORE: usize = 4;
const RLIMIT_NOFILE: usize = 7;

const AF_INET: usize = 2;
const SOCK_STREAM: usize = 1;
const PTRACE_TRACEME: usize = 0;

const EPERM: i32 = 1;
const EBADF: i32 = 9;
const EACCES: i32 = 13;

const LANDLOCK_CREATE_RULESET_VERSION: usize = 1 << 0;
const LANDLOCK_RULE_PATH_BENEATH: usize = 1;

const LANDLOCK_ACCESS_FS_EXECUTE: u64 = 1 << 0;
const LANDLOCK_ACCESS_FS_WRITE_FILE: u64 = 1 << 1;
const LANDLOCK_ACCESS_FS_READ_FILE: u64 = 1 << 2;
const LANDLOCK_ACCESS_FS_READ_DIR: u64 = 1 << 3;
const LANDLOCK_ACCESS_FS_REMOVE_DIR: u64 = 1 << 4;
const LANDLOCK_ACCESS_FS_REMOVE_FILE: u64 = 1 << 5;
const LANDLOCK_ACCESS_FS_MAKE_CHAR: u64 = 1 << 6;
const LANDLOCK_ACCESS_FS_MAKE_DIR: u64 = 1 << 7;
const LANDLOCK_ACCESS_FS_MAKE_REG: u64 = 1 << 8;
const LANDLOCK_ACCESS_FS_MAKE_SOCK: u64 = 1 << 9;
const LANDLOCK_ACCESS_FS_MAKE_FIFO: u64 = 1 << 10;
const LANDLOCK_ACCESS_FS_MAKE_BLOCK: u64 = 1 << 11;
const LANDLOCK_ACCESS_FS_MAKE_SYM: u64 = 1 << 12;

const LANDLOCK_FS_V1_ALL: u64 = LANDLOCK_ACCESS_FS_EXECUTE
    | LANDLOCK_ACCESS_FS_WRITE_FILE
    | LANDLOCK_ACCESS_FS_READ_FILE
    | LANDLOCK_ACCESS_FS_READ_DIR
    | LANDLOCK_ACCESS_FS_REMOVE_DIR
    | LANDLOCK_ACCESS_FS_REMOVE_FILE
    | LANDLOCK_ACCESS_FS_MAKE_CHAR
    | LANDLOCK_ACCESS_FS_MAKE_DIR
    | LANDLOCK_ACCESS_FS_MAKE_REG
    | LANDLOCK_ACCESS_FS_MAKE_SOCK
    | LANDLOCK_ACCESS_FS_MAKE_FIFO
    | LANDLOCK_ACCESS_FS_MAKE_BLOCK
    | LANDLOCK_ACCESS_FS_MAKE_SYM;

const LANDLOCK_FS_DIR_RO_EXEC: u64 =
    LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR;
const LANDLOCK_FS_FILE_RO_EXEC: u64 =
    LANDLOCK_ACCESS_FS_EXECUTE | LANDLOCK_ACCESS_FS_READ_FILE;

const SECCOMP_SET_MODE_FILTER: usize = 1;
const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
const SECCOMP_RET_ERRNO: u32 = 0x0005_0000;
const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;

const BPF_LD: u16 = 0x00;
const BPF_W: u16 = 0x00;
const BPF_ABS: u16 = 0x20;
const BPF_JMP: u16 = 0x05;
const BPF_JEQ: u16 = 0x10;
const BPF_K: u16 = 0x00;
const BPF_RET: u16 = 0x06;

const SECCOMP_DATA_NR_OFF: u32 = 0;
const SECCOMP_DATA_ARCH_OFF: u32 = 4;

#[repr(C)]
struct LandlockRulesetAttrV1 {
    handled_access_fs: u64,
}

/// Exact UAPI `struct landlock_path_beneath_attr`: MUST be `#[repr(C, packed)]`
/// (12 bytes total; `#[repr(C)]` would pad to 16 bytes!).
#[repr(C, packed)]
struct LandlockPathBeneathAttr {
    allowed_access: u64,
    parent_fd: i32,
}

#[repr(C)]
#[derive(Copy, Clone)]
struct SockFilter {
    code: u16,
    jt: u8,
    jf: u8,
    k: u32,
}

/// Exact UAPI `struct sock_fprog`: MUST be `#[repr(C)]` (16 bytes on 64-bit,
/// with 6 bytes padding before `filter` at offset 8 — NOT `packed`!).
#[repr(C)]
struct SockFprog {
    len: u16,
    filter: *const SockFilter,
}

#[repr(C)]
#[derive(Copy, Clone, Debug)]
struct RLimit64 {
    rlim_cur: u64,
    rlim_max: u64,
}

// Compile-time Linux UAPI ABI layout invariants (fail build on any mismatch).
const _: () = {
    assert!(size_of::<LandlockRulesetAttrV1>() == 8);
    assert!(size_of::<LandlockPathBeneathAttr>() == 12);
    assert!(offset_of!(LandlockPathBeneathAttr, allowed_access) == 0);
    assert!(offset_of!(LandlockPathBeneathAttr, parent_fd) == 8);
    assert!(size_of::<SockFilter>() == 8);
    assert!(size_of::<SockFprog>() == 16);
    assert!(offset_of!(SockFprog, len) == 0);
    assert!(offset_of!(SockFprog, filter) == 8);
    assert!(size_of::<RLimit64>() == 16);
};

/// Exact Linux kernel `IS_ERR_VALUE` decoding: errors occupy `-4095..=-1`
/// (`(usize::MAX - 4094)..=usize::MAX`), NOT all negative `isize` values.
#[inline(always)]
fn decode_syscall(raw: isize) -> Result<usize, i32> {
    let u = raw as usize;
    if u >= (-4095isize as usize) {
        Err((-(raw)) as i32)
    } else {
        Ok(u)
    }
}

fn sys_openat(path: &CString, flags: usize) -> Result<i32, i32> {
    let raw = unsafe {
        arch::syscall4(
            arch::NR_OPENAT,
            AT_FDCWD,
            path.as_ptr() as usize,
            flags,
            0,
        )
    };
    decode_syscall(raw).map(|fd| fd as i32)
}

fn sys_close(fd: i32) -> Result<(), i32> {
    let raw = unsafe { arch::syscall1(arch::NR_CLOSE, fd as usize) };
    decode_syscall(raw).map(|_| ())
}

fn sys_read(fd: i32, buf: &mut [u8]) -> Result<usize, i32> {
    let raw = unsafe {
        arch::syscall3(arch::NR_READ, fd as usize, buf.as_mut_ptr() as usize, buf.len())
    };
    decode_syscall(raw)
}

fn sys_close_range(first: u32, last: u32, flags: u32) -> Result<(), i32> {
    let raw = unsafe {
        arch::syscall3(
            arch::NR_CLOSE_RANGE,
            first as usize,
            last as usize,
            flags as usize,
        )
    };
    decode_syscall(raw).map(|_| ())
}

fn sys_prctl(op: usize, a2: usize, a3: usize, a4: usize, a5: usize) -> Result<usize, i32> {
    let raw = unsafe { arch::syscall5(arch::NR_PRCTL, op, a2, a3, a4, a5) };
    decode_syscall(raw)
}

fn sys_setrlimit(resource: usize, rlim: &RLimit64) -> Result<(), i32> {
    let raw = unsafe {
        arch::syscall2(arch::NR_SETRLIMIT, resource, (rlim as *const RLimit64) as usize)
    };
    decode_syscall(raw).map(|_| ())
}

fn sys_prlimit64(
    pid: i32,
    resource: usize,
    new_lim: Option<&RLimit64>,
    old_lim: Option<&mut RLimit64>,
) -> Result<(), i32> {
    let new_ptr = new_lim.map_or(0, |r| (r as *const RLimit64) as usize);
    let old_ptr = old_lim.map_or(0, |r| (r as *mut RLimit64) as usize);
    let raw = unsafe { arch::syscall4(arch::NR_PRLIMIT64, pid as usize, resource, new_ptr, old_ptr) };
    decode_syscall(raw).map(|_| ())
}

fn sys_getrlimit(resource: usize) -> Result<RLimit64, i32> {
    let mut out = RLimit64 {
        rlim_cur: u64::MAX,
        rlim_max: u64::MAX,
    };
    let raw = unsafe {
        arch::syscall2(
            arch::NR_GETRLIMIT,
            resource,
            (&mut out as *mut RLimit64) as usize,
        )
    };
    decode_syscall(raw).map(|_| out)
}

fn sys_landlock_abi_version() -> Result<usize, i32> {
    let raw = unsafe {
        arch::syscall3(
            arch::NR_LANDLOCK_CREATE_RULESET,
            0,
            0,
            LANDLOCK_CREATE_RULESET_VERSION,
        )
    };
    decode_syscall(raw)
}

fn sys_landlock_create_ruleset(handled_fs: u64) -> Result<i32, i32> {
    let attr = LandlockRulesetAttrV1 {
        handled_access_fs: handled_fs,
    };
    let raw = unsafe {
        arch::syscall3(
            arch::NR_LANDLOCK_CREATE_RULESET,
            (&attr as *const LandlockRulesetAttrV1) as usize,
            size_of::<LandlockRulesetAttrV1>(),
            0,
        )
    };
    decode_syscall(raw).map(|fd| fd as i32)
}

fn sys_landlock_add_path_beneath(ruleset_fd: i32, path: &Path, is_dir: bool) -> Result<(), i32> {
    let cpath = CString::new(path.as_os_str().as_bytes()).map_err(|_| 22)?;
    let mut flags = arch::O_PATH | arch::O_CLOEXEC | arch::O_NOFOLLOW;
    if is_dir {
        flags |= arch::O_DIRECTORY;
    }
    let pfd = sys_openat(&cpath, flags)?;
    let attr = LandlockPathBeneathAttr {
        allowed_access: if is_dir {
            LANDLOCK_FS_DIR_RO_EXEC
        } else {
            LANDLOCK_FS_FILE_RO_EXEC
        },
        parent_fd: pfd,
    };
    let raw = unsafe {
        arch::syscall4(
            arch::NR_LANDLOCK_ADD_RULE,
            ruleset_fd as usize,
            LANDLOCK_RULE_PATH_BENEATH,
            (&attr as *const LandlockPathBeneathAttr) as usize,
            0,
        )
    };
    let _ = sys_close(pfd);
    decode_syscall(raw).map(|_| ())
}

fn sys_landlock_restrict_self(ruleset_fd: i32) -> Result<(), i32> {
    let raw = unsafe { arch::syscall2(arch::NR_LANDLOCK_RESTRICT_SELF, ruleset_fd as usize, 0) };
    decode_syscall(raw).map(|_| ())
}

fn sys_seccomp_install_filter() -> Result<(), i32> {
    let filter: [SockFilter; 8] = [
        // 0: load seccomp_data.arch
        SockFilter {
            code: BPF_LD | BPF_W | BPF_ABS,
            jt: 0,
            jf: 0,
            k: SECCOMP_DATA_ARCH_OFF,
        },
        // 1: if arch == AUDIT_ARCH_CURRENT goto 2 else goto 7 (KILL_PROCESS)
        SockFilter {
            code: BPF_JMP | BPF_JEQ | BPF_K,
            jt: 0,
            jf: 5,
            k: arch::AUDIT_ARCH_CURRENT,
        },
        // 2: load seccomp_data.nr
        SockFilter {
            code: BPF_LD | BPF_W | BPF_ABS,
            jt: 0,
            jf: 0,
            k: SECCOMP_DATA_NR_OFF,
        },
        // 3: if nr == NR_SOCKET goto 6 (ERRNO | EPERM)
        SockFilter {
            code: BPF_JMP | BPF_JEQ | BPF_K,
            jt: 2,
            jf: 0,
            k: arch::NR_SOCKET as u32,
        },
        // 4: if nr == NR_PTRACE goto 6 (ERRNO | EPERM)
        SockFilter {
            code: BPF_JMP | BPF_JEQ | BPF_K,
            jt: 1,
            jf: 0,
            k: arch::NR_PTRACE as u32,
        },
        // 5: ALLOW
        SockFilter {
            code: BPF_RET | BPF_K,
            jt: 0,
            jf: 0,
            k: SECCOMP_RET_ALLOW,
        },
        // 6: ERRNO(EPERM)
        SockFilter {
            code: BPF_RET | BPF_K,
            jt: 0,
            jf: 0,
            k: SECCOMP_RET_ERRNO | (EPERM as u32),
        },
        // 7: KILL_PROCESS on wrong ABI/arch
        SockFilter {
            code: BPF_RET | BPF_K,
            jt: 0,
            jf: 0,
            k: SECCOMP_RET_KILL_PROCESS,
        },
    ];
    let prog = SockFprog {
        len: filter.len() as u16,
        filter: filter.as_ptr(),
    };
    let raw = unsafe {
        arch::syscall3(
            arch::NR_SECCOMP,
            SECCOMP_SET_MODE_FILTER,
            0,
            (&prog as *const SockFprog) as usize,
        )
    };
    decode_syscall(raw).map(|_| ())
}

fn sys_fork() -> Result<i32, i32> {
    #[cfg(target_arch = "x86_64")]
    let raw = unsafe { arch::syscall1(arch::NR_FORK, 0) };
    #[cfg(target_arch = "aarch64")]
    let raw = unsafe {
        // SIGCHLD = 17; aarch64 has no fork(2) syscall and uses clone(SIGCHLD, 0, 0, 0, 0)
        arch::syscall5(arch::NR_CLONE, 17, 0, 0, 0, 0)
    };
    decode_syscall(raw).map(|pid| pid as i32)
}

fn sys_wait4(pid: i32) -> Result<i32, i32> {
    let mut status: i32 = 0;
    let raw = unsafe {
        arch::syscall4(
            arch::NR_WAIT4,
            pid as usize,
            (&mut status as *mut i32) as usize,
            0,
            0,
        )
    };
    decode_syscall(raw).map(|_| status)
}

fn sys_execve(path: &CString, argv: &[CString], envp: &[CString]) -> i32 {
    let mut argv_ptrs: Vec<*const u8> = argv.iter().map(|s| s.as_ptr() as *const u8).collect();
    argv_ptrs.push(core::ptr::null());
    let mut envp_ptrs: Vec<*const u8> = envp.iter().map(|s| s.as_ptr() as *const u8).collect();
    envp_ptrs.push(core::ptr::null());
    let raw = unsafe {
        arch::syscall3(
            arch::NR_EXECVE,
            path.as_ptr() as usize,
            argv_ptrs.as_ptr() as usize,
            envp_ptrs.as_ptr() as usize,
        )
    };
    match decode_syscall(raw) {
        Ok(_) => 0,
        Err(e) => e,
    }
}

fn sys_exit_group(code: i32) -> ! {
    unsafe {
        let _ = arch::syscall1(arch::NR_EXIT_GROUP, code as usize);
    }
    loop {}
}

fn apply_confinement_and_exec(
    allow_dirs: &[&Path],
    allow_files: &[&Path],
    child_bin: &CString,
    child_argv: &[CString],
    child_envp: &[CString],
) -> ! {
    // 1. Disable core dumps and ptrace attach in the pre-exec trampoline
    if sys_prctl(PR_SET_DUMPABLE, 0, 0, 0, 0).is_err() {
        sys_exit_group(101);
    }
    if sys_prctl(PR_GET_DUMPABLE, 0, 0, 0, 0) != Ok(0) {
        sys_exit_group(112);
    }
    // 2. Hard resource limits via both setrlimit(2) and prlimit64(2)
    let core_zero = RLimit64 {
        rlim_cur: 0,
        rlim_max: 0,
    };
    if sys_setrlimit(RLIMIT_CORE, &core_zero).is_err() {
        sys_exit_group(102);
    }
    let nofile_lim = RLimit64 {
        rlim_cur: 64,
        rlim_max: 64,
    };
    if sys_prlimit64(0, RLIMIT_NOFILE, Some(&nofile_lim), None).is_err() {
        sys_exit_group(103);
    }
    // 3. Close all inherited file descriptors >= 3 before building ruleset
    if sys_close_range(3, u32::MAX, 0).is_err() {
        sys_exit_group(104);
    }
    // 4. Build Landlock ruleset (ABI >= 1) allowing only allow_dirs + allow_files
    let ruleset_fd = match sys_landlock_create_ruleset(LANDLOCK_FS_V1_ALL) {
        Ok(fd) => fd,
        Err(_) => sys_exit_group(105),
    };
    for d in allow_dirs {
        if d.exists() && sys_landlock_add_path_beneath(ruleset_fd, d, true).is_err() {
            sys_exit_group(106);
        }
    }
    for f in allow_files {
        if f.exists() && sys_landlock_add_path_beneath(ruleset_fd, f, false).is_err() {
            sys_exit_group(107);
        }
    }
    // 5. Enforce PR_SET_NO_NEW_PRIVS (prerequisite for unprivileged Landlock & seccomp)
    if sys_prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0).is_err() {
        sys_exit_group(108);
    }
    // 6. Activate Landlock and close ruleset fd
    if sys_landlock_restrict_self(ruleset_fd).is_err() {
        sys_exit_group(109);
    }
    let _ = sys_close(ruleset_fd);
    // 7. Install seccomp-bpf filter (after Landlock so openat/landlock syscalls are done)
    if sys_seccomp_install_filter().is_err() {
        sys_exit_group(110);
    }
    // 8. Execute confined child with scrubbed envp
    let _err = sys_execve(child_bin, child_argv, child_envp);
    sys_exit_group(111)
}

fn run_child_probe(allowed_file: &str, denied_file: &str, leaked_fd: i32) {
    let nnp = sys_prctl(PR_GET_NO_NEW_PRIVS, 0, 0, 0, 0).unwrap_or(999);
    // Note: Linux execve(2) resets PR_SET_DUMPABLE to 1 for readable non-setuid
    // executables; record the post-exec value and verify re-locking to 0 works.
    let dumpable_post_exec = sys_prctl(PR_GET_DUMPABLE, 0, 0, 0, 0).unwrap_or(999);
    let _ = sys_prctl(PR_SET_DUMPABLE, 0, 0, 0, 0);
    let dumpable_after_relock = sys_prctl(PR_GET_DUMPABLE, 0, 0, 0, 0).unwrap_or(999);
    let rlim_core = sys_getrlimit(RLIMIT_CORE)
        .map(|r| (r.rlim_cur, r.rlim_max))
        .unwrap_or((u64::MAX, u64::MAX));

    let mut leak_buf = [0u8; 8];
    let leaked_fd_err = match sys_read(leaked_fd, &mut leak_buf) {
        Ok(_) => 0,
        Err(e) => e,
    };

    let c_allowed = CString::new(allowed_file).unwrap();
    let allowed_read_ok = match sys_openat(&c_allowed, O_RDONLY | arch::O_CLOEXEC) {
        Ok(fd) => {
            let mut b = [0u8; 32];
            let n = sys_read(fd, &mut b).unwrap_or(0);
            let _ = sys_close(fd);
            String::from_utf8_lossy(&b[..n]).trim() == "ALLOWED_SENTINEL"
        }
        Err(_) => false,
    };

    let allowed_write_err = match sys_openat(&c_allowed, O_WRONLY | arch::O_CLOEXEC) {
        Ok(fd) => {
            let _ = sys_close(fd);
            0
        }
        Err(e) => e,
    };

    let c_denied = CString::new(denied_file).unwrap();
    let denied_read_err = match sys_openat(&c_denied, O_RDONLY | arch::O_CLOEXEC) {
        Ok(fd) => {
            let _ = sys_close(fd);
            0
        }
        Err(e) => e,
    };

    let socket_err = match decode_syscall(unsafe {
        arch::syscall3(arch::NR_SOCKET, AF_INET, SOCK_STREAM, 0)
    }) {
        Ok(fd) => {
            let _ = sys_close(fd as i32);
            0
        }
        Err(e) => e,
    };

    let ptrace_err = match decode_syscall(unsafe {
        arch::syscall4(arch::NR_PTRACE, PTRACE_TRACEME, 0, 0, 0)
    }) {
        Ok(_) => 0,
        Err(e) => e,
    };

    let all_ok = nnp == 1
        && dumpable_after_relock == 0
        && rlim_core == (0, 0)
        && leaked_fd_err == EBADF
        && allowed_read_ok
        && allowed_write_err == EACCES
        && denied_read_err == EACCES
        && socket_err == EPERM
        && ptrace_err == EPERM;

    println!(
        "{{\"child_ok\":{},\"no_new_privs\":{},\"dumpable_post_exec\":{},\"dumpable_after_relock\":{},\"rlimit_core\":[{},{}],\"leaked_fd_errno\":{},\"allowed_read_ok\":{},\"allowed_write_errno\":{},\"denied_read_errno\":{},\"socket_errno\":{},\"ptrace_errno\":{}}}",
        all_ok,
        nnp,
        dumpable_post_exec,
        dumpable_after_relock,
        rlim_core.0,
        rlim_core.1,
        leaked_fd_err,
        allowed_read_ok,
        allowed_write_err,
        denied_read_err,
        socket_err,
        ptrace_err
    );
    process::exit(if all_ok { 0 } else { 2 });
}

fn run_self_test() {
    let abi = sys_landlock_abi_version().expect("landlock_create_ruleset(VERSION)");

    // Verify PR_SET_CHILD_SUBREAPER / PR_GET_CHILD_SUBREAPER in parent
    sys_prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0).expect("PR_SET_CHILD_SUBREAPER");
    let mut subreaper: i32 = 0;
    sys_prctl(
        PR_GET_CHILD_SUBREAPER,
        (&mut subreaper as *mut i32) as usize,
        0,
        0,
        0,
    )
    .expect("PR_GET_CHILD_SUBREAPER");

    let pid = process::id();
    let root = Path::new("/tmp").join(format!("pure_rust_confinement_selftest_{}", pid));
    let allow_dir = root.join("allowed");
    let deny_dir = root.join("denied");
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&allow_dir).unwrap();
    fs::create_dir_all(&deny_dir).unwrap();
    let allow_file = allow_dir.join("ok.txt");
    let deny_file = deny_dir.join("secret.txt");
    fs::write(&allow_file, b"ALLOWED_SENTINEL\n").unwrap();
    fs::write(&deny_file, b"DENIED_SECRET\n").unwrap();

    // Open a real leaked file descriptor (>= 3, WITHOUT O_CLOEXEC) to prove close_range closes it.
    let c_deny = CString::new(deny_file.as_os_str().as_bytes()).unwrap();
    let leaked_fd = sys_openat(&c_deny, O_RDONLY).expect("open leaked_fd");
    assert!(leaked_fd >= 3);

    let self_exe = fs::read_link("/proc/self/exe").expect("read_link /proc/self/exe");
    let c_exe = CString::new(self_exe.as_os_str().as_bytes()).unwrap();
    let child_argv = vec![
        c_exe.clone(),
        CString::new("--child-probe").unwrap(),
        CString::new(allow_file.as_os_str().as_bytes()).unwrap(),
        CString::new(deny_file.as_os_str().as_bytes()).unwrap(),
        CString::new(leaked_fd.to_string()).unwrap(),
    ];
    let child_envp: Vec<CString> = Vec::new();

    // Detect if current binary is dynamically linked (PT_INTERP) so dynamic glibc runs
    // still have read/exec access to shared libraries, while static-PIE musl needs ZERO
    // system directories in its Landlock ruleset!
    let exe_bytes = fs::read(&self_exe).unwrap_or_default();
    let is_dynamic = exe_bytes.windows(16).any(|w| w.starts_with(b"/lib64/ld-linux"));

    let mut allow_dir_bufs = vec![allow_dir.clone()];
    if is_dynamic {
        for sysdir in ["/lib", "/lib64", "/usr/lib"] {
            if let Ok(canon) = fs::canonicalize(sysdir) {
                if canon.is_dir() && !allow_dir_bufs.contains(&canon) {
                    allow_dir_bufs.push(canon);
                }
            }
        }
    }
    let allow_dirs: Vec<&Path> = allow_dir_bufs.iter().map(|p| p.as_path()).collect();
    let mut allow_files: Vec<&Path> = vec![self_exe.as_path()];
    if is_dynamic && Path::new("/etc/ld.so.cache").is_file() {
        allow_files.push(Path::new("/etc/ld.so.cache"));
    }

    println!(
        "{{\"parent_landlock_abi\":{},\"parent_subreaper\":{},\"leaked_fd\":{},\"self_exe_dynamic\":{},\"landlock_allow_dir_count\":{},\"struct_sizes\":{{\"landlock_path_beneath_attr\":{},\"sock_fprog\":{},\"sock_filter\":{},\"rlimit64\":{}}}}}",
        abi,
        subreaper,
        leaked_fd,
        is_dynamic,
        allow_dirs.len(),
        size_of::<LandlockPathBeneathAttr>(),
        size_of::<SockFprog>(),
        size_of::<SockFilter>(),
        size_of::<RLimit64>()
    );

    let child_pid = sys_fork().expect("fork");
    if child_pid == 0 {
        apply_confinement_and_exec(&allow_dirs, &allow_files, &c_exe, &child_argv, &child_envp);
    }
    let _ = sys_close(leaked_fd);
    let status = sys_wait4(child_pid).expect("wait4");
    let _ = fs::remove_dir_all(&root);

    let exit_code = if (status & 0x7f) == 0 {
        (status >> 8) & 0xff
    } else {
        128 + (status & 0x7f)
    };
    if exit_code != 0 || subreaper != 1 {
        eprintln!("self-test failed: child_exit_code={} subreaper={}", exit_code, subreaper);
        process::exit(1);
    }
}

fn main() {
    let args: Vec<String> = env::args().collect();
    match args.get(1).map(String::as_str) {
        Some("--self-test") => run_self_test(),
        Some("--child-probe") if args.len() == 5 => {
            let leaked_fd: i32 = args[4].parse().expect("leaked_fd int");
            run_child_probe(&args[2], &args[3], leaked_fd);
        }
        Some("--confine") if args.len() >= 4 => {
            let allow_dir = Path::new(&args[2]);
            let child_bin = CString::new(args[3].as_str()).unwrap();
            let child_argv: Vec<CString> = args[3..]
                .iter()
                .map(|a| CString::new(a.as_str()).unwrap())
                .collect();
            let child_envp: Vec<CString> = Vec::new();
            let child_path = Path::new(&args[3]);
            apply_confinement_and_exec(&[allow_dir], &[child_path], &child_bin, &child_argv, &child_envp);
        }
        _ => {
            eprintln!("Usage:\n  {} --self-test\n  {} --confine <allow_ro_dir> <child_bin> [args...]", args[0], args[0]);
            process::exit(2);
        }
    }
}
