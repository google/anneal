// Zero-dependency Linux Landlock + seccomp-bpf confinement harness and negative-control probe.
// Target: x86_64-unknown-linux-{gnu,musl} (raw Linux UAPI syscalls, no external crates).
//
// Build:
//   rustc -O landlock_seccomp_harness.rs -o /tmp/landlock_seccomp_harness
// Self-test (runs negative and positive controls against a hardened parent):
//   /tmp/landlock_seccomp_harness --self-test
// Wrap a command (recommended --socketpair-only closes all socket() domains incl. AF_UNIX):
//   /tmp/landlock_seccomp_harness --std-sys-ro --socketpair-only --ro /path/to/src --rw /tmp/out -- cargo check --offline

use std::collections::HashMap;
use std::env;
use std::ffi::CString;
use std::fs;
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;
use std::process::{Command, Stdio};

// Linux x86_64 UAPI constants
const AUDIT_ARCH_X86_64: u32 = 0xc000_003e;
const X32_SYSCALL_BIT: u32 = 0x4000_0000;

const SYS_IOCTL: u32 = 16;
const SYS_SHMGET: u32 = 29;
const SYS_SHMAT: u32 = 30;
const SYS_GETPID: u32 = 39;
const SYS_SOCKET: u32 = 41;
const SYS_CONNECT: u32 = 42;
const SYS_SENDTO: u32 = 44;
const SYS_SENDMSG: u32 = 46;
const SYS_SOCKETPAIR: u32 = 53;
const SYS_CLONE: u32 = 56;
const SYS_SEMGET: u32 = 64;
const SYS_MSGGET: u32 = 68;
const SYS_PTRACE: u32 = 101;
const SYS_PIVOT_ROOT: u32 = 155;
const SYS_PRCTL: u32 = 157;
const SYS_MOUNT: u32 = 165;
const SYS_UMOUNT2: u32 = 166;
const SYS_UNSHARE: u32 = 272;
const SYS_SENDMMSG: u32 = 307;
const SYS_SETNS: u32 = 308;
const SYS_PROCESS_VM_READV: u32 = 310;
const SYS_PROCESS_VM_WRITEV: u32 = 311;
const SYS_SECCOMP: u32 = 317;
const SYS_BPF: u32 = 321;
const SYS_USERFAULTFD: u32 = 323;
const SYS_IO_URING_SETUP: u32 = 425;
const SYS_IO_URING_ENTER: u32 = 426;
const SYS_IO_URING_REGISTER: u32 = 427;
const SYS_OPEN_TREE: u32 = 428;
const SYS_MOVE_MOUNT: u32 = 429;
const SYS_FSOPEN: u32 = 430;
const SYS_FSCONFIG: u32 = 431;
const SYS_FSMOUNT: u32 = 432;
const SYS_FSPICK: u32 = 433;
const SYS_CLONE3: u32 = 435;
const SYS_CLOSE_RANGE: u32 = 436;
const SYS_MOUNT_SETATTR: u32 = 442;
const SYS_LANDLOCK_CREATE_RULESET: u32 = 444;
const SYS_LANDLOCK_ADD_RULE: u32 = 445;
const SYS_LANDLOCK_RESTRICT_SELF: u32 = 446;

const AF_UNIX: i32 = 1;
const AF_INET: i32 = 2;
const AF_INET6: i32 = 10;
const AF_NETLINK: i32 = 16;
const AF_PACKET: i32 = 17;
const AF_VSOCK: i32 = 40;

const SOCK_STREAM: i32 = 1;
const SOCK_DGRAM: i32 = 2;
const SOCK_RAW: i32 = 3;

const IPPROTO_ICMP: i32 = 1;
const IPPROTO_MPTCP: i32 = 262;
const NETLINK_ROUTE: i32 = 0;

const MSG_FASTOPEN: u32 = 0x2000_0000;
const TIOCSTI: u32 = 0x5412;
const TIOCLINUX: u32 = 0x541c;

const CLONE_NEW_MASK: u32 = 0x7e02_0000;
const CLONE_NEWUSER: u32 = 0x1000_0000;

const PR_SET_DUMPABLE: i32 = 4;
const PR_SET_NO_NEW_PRIVS: i32 = 38;
const CLOSE_RANGE_CLOEXEC: u32 = 1 << 2;

const O_PATH: i32 = 0o1000_0000;
const O_CLOEXEC: i32 = 0o200_0000;

const EPERM: u32 = 1;
const ENOSYS: u32 = 38;

// cBPF constants
const BPF_LD: u16 = 0x00;
const BPF_W: u16 = 0x00;
const BPF_ABS: u16 = 0x20;
const BPF_JMP: u16 = 0x05;
const BPF_JEQ: u16 = 0x10;
const BPF_JGE: u16 = 0x30;
const BPF_JSET: u16 = 0x40;
const BPF_K: u16 = 0x00;
const BPF_RET: u16 = 0x06;

const SECCOMP_SET_MODE_FILTER: u32 = 1;
const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
const SECCOMP_RET_ERRNO: u32 = 0x0005_0000;
const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;

// struct seccomp_data offsets (little-endian x86_64)
const OFF_NR: u32 = 0;
const OFF_ARCH: u32 = 4;
const OFF_ARG0_LO: u32 = 16;
const OFF_ARG0_HI: u32 = 20;
const OFF_ARG1_LO: u32 = 24;
const OFF_ARG2_LO: u32 = 32;
const OFF_ARG3_LO: u32 = 40;

// Landlock UAPI constants (ABI v1..v6+)
const LANDLOCK_CREATE_RULESET_VERSION: u32 = 1 << 0;
const LANDLOCK_RULE_PATH_BENEATH: u32 = 1;

const LL_FS_EXECUTE: u64 = 1 << 0;
const LL_FS_WRITE_FILE: u64 = 1 << 1;
const LL_FS_READ_FILE: u64 = 1 << 2;
const LL_FS_READ_DIR: u64 = 1 << 3;
const LL_FS_REMOVE_DIR: u64 = 1 << 4;
const LL_FS_REMOVE_FILE: u64 = 1 << 5;
const LL_FS_MAKE_DIR: u64 = 1 << 7;
const LL_FS_MAKE_REG: u64 = 1 << 8;
const LL_FS_MAKE_SOCK: u64 = 1 << 9;
const LL_FS_MAKE_FIFO: u64 = 1 << 10;
const LL_FS_MAKE_SYM: u64 = 1 << 12;
const LL_FS_REFER: u64 = 1 << 13;
const LL_FS_TRUNCATE: u64 = 1 << 14;
const LL_FS_IOCTL_DEV: u64 = 1 << 15;

const LL_NET_BIND_TCP: u64 = 1 << 0;
const LL_NET_CONNECT_TCP: u64 = 1 << 1;
const LL_SCOPE_ABSTRACT_UNIX_SOCKET: u64 = 1 << 0;
const LL_SCOPE_SIGNAL: u64 = 1 << 1;

const FILE_ONLY_MASK: u64 =
    LL_FS_EXECUTE | LL_FS_WRITE_FILE | LL_FS_READ_FILE | LL_FS_TRUNCATE | LL_FS_IOCTL_DEV;
const RO_DIR_MASK: u64 = LL_FS_EXECUTE | LL_FS_READ_FILE | LL_FS_READ_DIR;
const RO_FILE_MASK: u64 = LL_FS_EXECUTE | LL_FS_READ_FILE;
const RW_DIR_MASK: u64 = LL_FS_EXECUTE
    | LL_FS_WRITE_FILE
    | LL_FS_READ_FILE
    | LL_FS_READ_DIR
    | LL_FS_REMOVE_DIR
    | LL_FS_REMOVE_FILE
    | LL_FS_MAKE_DIR
    | LL_FS_MAKE_REG
    | LL_FS_MAKE_SOCK
    | LL_FS_MAKE_FIFO
    | LL_FS_MAKE_SYM
    | LL_FS_REFER
    | LL_FS_TRUNCATE
    | LL_FS_IOCTL_DEV;

#[repr(C)]
#[derive(Clone, Copy)]
struct SockFilter {
    code: u16,
    jt: u8,
    jf: u8,
    k: u32,
}

#[repr(C)]
struct SockFprog {
    len: u16,
    filter: *const SockFilter,
}

#[repr(C)]
struct LandlockRulesetAttr {
    handled_access_fs: u64,
    handled_access_net: u64,
    scoped: u64,
}

#[repr(C, packed)]
struct LandlockPathBeneathAttr {
    allowed_access: u64,
    parent_fd: i32,
}

#[repr(C)]
struct SockAddrUn {
    sun_family: u16,
    sun_path: [u8; 108],
}

#[repr(C)]
struct IoVec {
    iov_base: *mut u8,
    iov_len: usize,
}

#[repr(C)]
struct MsgHdr {
    msg_name: *mut u8,
    msg_namelen: u32,
    _pad0: u32,
    msg_iov: *mut IoVec,
    msg_iovlen: usize,
    msg_control: *mut u8,
    msg_controllen: usize,
    msg_flags: i32,
    _pad1: i32,
}

#[repr(C)]
struct MMsgHdr {
    msg_hdr: MsgHdr,
    msg_len: u32,
    _pad: u32,
}

extern "C" {
    fn syscall(num: isize, ...) -> isize;
    fn open(path: *const i8, flags: i32, ...) -> i32;
    fn close(fd: i32) -> i32;
    fn setsid() -> i32;
    fn getpid() -> i32;
    fn kill(pid: i32, sig: i32) -> i32;
    fn execvp(file: *const i8, argv: *const *const i8) -> i32;
    fn bind(sockfd: i32, addr: *const u8, addrlen: u32) -> i32;
    fn listen(sockfd: i32, backlog: i32) -> i32;
    fn signal(sig: i32, handler: usize) -> usize;
}

const SIGUSR1: i32 = 10;
static mut GOT_SIGUSR1: i32 = 0;

extern "C" fn sigusr1_handler(_sig: i32) {
    unsafe {
        GOT_SIGUSR1 += 1;
    }
}

fn stmt(code: u16, k: u32) -> SockFilter {
    SockFilter { code, jt: 0, jf: 0, k }
}

fn jump(code: u16, k: u32, jt: u8, jf: u8) -> SockFilter {
    SockFilter { code, jt, jf, k }
}

fn build_seccomp_filter(allow_unix_socket: bool, allow_unix_socketpair: bool) -> Vec<SockFilter> {
    enum Op {
        Raw(SockFilter),
        JumpEqLabel { k: u32, target: &'static str },
        JumpNeLabel { k: u32, target: &'static str },
        JumpGeLabel { k: u32, target: &'static str },
        JumpSetLabel { k: u32, target: &'static str },
        Label(&'static str),
    }

    let mut ops: Vec<Op> = Vec::new();

    // 1. Reject any non-x86_64 compat ABI (blocks i386 int 0x80 syscall-number confusion)
    ops.push(Op::Raw(stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARCH)));
    ops.push(Op::JumpNeLabel { k: AUDIT_ARCH_X86_64, target: "kill_arch" });

    // 2. Reject __X32_SYSCALL_BIT (>= 0x40000000)
    ops.push(Op::Raw(stmt(BPF_LD | BPF_W | BPF_ABS, OFF_NR)));
    ops.push(Op::JumpGeLabel { k: X32_SYSCALL_BIT, target: "ret_eperm" });

    // 3. clone3 -> ENOSYS (forces glibc/musl pthread_create & posix_spawn fallback to clone)
    ops.push(Op::JumpEqLabel { k: SYS_CLONE3, target: "ret_enosys" });

    // 4. Unconditionally denied syscalls -> EPERM (returns EPERM, not KILL, so libuv io_uring falls back to epoll)
    let denied_nrs = [
        SYS_IO_URING_SETUP, SYS_IO_URING_ENTER, SYS_IO_URING_REGISTER,
        SYS_USERFAULTFD, SYS_PTRACE, SYS_PROCESS_VM_READV, SYS_PROCESS_VM_WRITEV,
        SYS_BPF, SYS_UNSHARE, SYS_SETNS, SYS_MOUNT, SYS_UMOUNT2, SYS_PIVOT_ROOT,
        SYS_OPEN_TREE, SYS_MOVE_MOUNT, SYS_FSOPEN, SYS_FSCONFIG, SYS_FSMOUNT,
        SYS_FSPICK, SYS_MOUNT_SETATTR, SYS_SHMGET, SYS_SHMAT, SYS_SEMGET, SYS_MSGGET,
    ];
    for nr in denied_nrs {
        ops.push(Op::JumpEqLabel { k: nr, target: "ret_eperm" });
    }

    // 5. Conditional argument checks
    ops.push(Op::JumpEqLabel { k: SYS_CLONE, target: "chk_clone" });
    ops.push(Op::JumpEqLabel { k: SYS_SOCKET, target: "chk_socket" });
    ops.push(Op::JumpEqLabel { k: SYS_SOCKETPAIR, target: "chk_socketpair" });
    ops.push(Op::JumpEqLabel { k: SYS_SENDTO, target: "chk_send_arg3" });
    ops.push(Op::JumpEqLabel { k: SYS_SENDMMSG, target: "chk_send_arg3" });
    ops.push(Op::JumpEqLabel { k: SYS_SENDMSG, target: "chk_sendmsg" });
    ops.push(Op::JumpEqLabel { k: SYS_IOCTL, target: "chk_ioctl" });
    ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)));

    // clone: reject any CLONE_NEW* bit (0x7e020000); permit CLONE_THREAD
    ops.push(Op::Label("chk_clone"));
    ops.push(Op::Raw(stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG0_LO)));
    ops.push(Op::JumpSetLabel { k: CLONE_NEW_MASK, target: "ret_eperm" });
    ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)));

    // socket: either deny all domains (socketpair-only) or allow strictly AF_UNIX proto 0
    ops.push(Op::Label("chk_socket"));
    if allow_unix_socket {
        ops.push(Op::Raw(stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG0_HI)));
        ops.push(Op::JumpNeLabel { k: 0, target: "ret_eperm" });
        ops.push(Op::Raw(stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG0_LO)));
        ops.push(Op::JumpNeLabel { k: AF_UNIX as u32, target: "ret_eperm" });
        ops.push(Op::Raw(stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG2_LO)));
        ops.push(Op::JumpNeLabel { k: 0, target: "ret_eperm" });
        ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)));
    } else {
        ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM)));
    }

    // socketpair: allow strictly AF_UNIX when enabled (required by Rust std::process::Command on Linux)
    ops.push(Op::Label("chk_socketpair"));
    if allow_unix_socketpair {
        ops.push(Op::Raw(stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG0_HI)));
        ops.push(Op::JumpNeLabel { k: 0, target: "ret_eperm" });
        ops.push(Op::Raw(stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG0_LO)));
        ops.push(Op::JumpNeLabel { k: AF_UNIX as u32, target: "ret_eperm" });
        ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)));
    } else {
        ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM)));
    }

    // sendto / sendmmsg: reject MSG_FASTOPEN in arg3
    ops.push(Op::Label("chk_send_arg3"));
    ops.push(Op::Raw(stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG3_LO)));
    ops.push(Op::JumpSetLabel { k: MSG_FASTOPEN, target: "ret_eperm" });
    ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)));

    // sendmsg: reject MSG_FASTOPEN in arg2
    ops.push(Op::Label("chk_sendmsg"));
    ops.push(Op::Raw(stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG2_LO)));
    ops.push(Op::JumpSetLabel { k: MSG_FASTOPEN, target: "ret_eperm" });
    ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)));

    // ioctl: reject TIOCSTI and TIOCLINUX
    ops.push(Op::Label("chk_ioctl"));
    ops.push(Op::Raw(stmt(BPF_LD | BPF_W | BPF_ABS, OFF_ARG1_LO)));
    ops.push(Op::JumpEqLabel { k: TIOCSTI, target: "ret_eperm" });
    ops.push(Op::JumpEqLabel { k: TIOCLINUX, target: "ret_eperm" });
    ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_ALLOW)));

    ops.push(Op::Label("ret_enosys"));
    ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | ENOSYS)));
    ops.push(Op::Label("ret_eperm"));
    ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_ERRNO | EPERM)));
    ops.push(Op::Label("kill_arch"));
    ops.push(Op::Raw(stmt(BPF_RET | BPF_K, SECCOMP_RET_KILL_PROCESS)));

    let mut labels = HashMap::new();
    let mut pc = 0usize;
    for op in &ops {
        if let Op::Label(name) = op {
            labels.insert(*name, pc);
        } else {
            pc += 1;
        }
    }

    let mut out = Vec::with_capacity(pc);
    let mut cur = 0usize;
    for op in &ops {
        match op {
            Op::Label(_) => continue,
            Op::Raw(f) => out.push(*f),
            Op::JumpEqLabel { k, target } => {
                out.push(jump(BPF_JMP | BPF_JEQ | BPF_K, *k, (labels[target] - cur - 1) as u8, 0));
            }
            Op::JumpNeLabel { k, target } => {
                out.push(jump(BPF_JMP | BPF_JEQ | BPF_K, *k, 0, (labels[target] - cur - 1) as u8));
            }
            Op::JumpGeLabel { k, target } => {
                out.push(jump(BPF_JMP | BPF_JGE | BPF_K, *k, (labels[target] - cur - 1) as u8, 0));
            }
            Op::JumpSetLabel { k, target } => {
                out.push(jump(BPF_JMP | BPF_JSET | BPF_K, *k, (labels[target] - cur - 1) as u8, 0));
            }
        }
        cur += 1;
    }
    out
}

fn landlock_abi() -> i64 {
    unsafe {
        syscall(SYS_LANDLOCK_CREATE_RULESET as isize, 0usize, 0usize, LANDLOCK_CREATE_RULESET_VERSION as usize) as i64
    }
}

fn apply_landlock(ro_paths: &[String], rw_paths: &[String]) -> Result<i64, String> {
    let abi = landlock_abi();
    if abi < 1 {
        return Err(format!("landlock unsupported: abi={} err={}", abi, io::Error::last_os_error()));
    }
    let mut fs_mask: u64 = 0x1FFF;
    if abi >= 2 { fs_mask |= LL_FS_REFER; }
    if abi >= 3 { fs_mask |= LL_FS_TRUNCATE; }
    if abi >= 5 { fs_mask |= LL_FS_IOCTL_DEV; }

    let net_mask: u64 = if abi >= 4 { LL_NET_BIND_TCP | LL_NET_CONNECT_TCP } else { 0 };
    let scope_mask: u64 = if abi >= 6 { LL_SCOPE_ABSTRACT_UNIX_SOCKET | LL_SCOPE_SIGNAL } else { 0 };
    let attr_size: usize = if abi >= 6 { 24 } else if abi >= 4 { 16 } else { 8 };

    let attr = LandlockRulesetAttr {
        handled_access_fs: fs_mask,
        handled_access_net: net_mask,
        scoped: scope_mask,
    };
    let ruleset_fd = unsafe {
        syscall(SYS_LANDLOCK_CREATE_RULESET as isize, &attr as *const LandlockRulesetAttr, attr_size, 0usize) as i32
    };
    if ruleset_fd < 0 {
        return Err(format!("landlock_create_ruleset failed: {}", io::Error::last_os_error()));
    }

    let add_path = |path_str: &str, writable: bool| -> Result<(), String> {
        let p = Path::new(path_str);
        if !p.exists() { return Ok(()); }
        let is_dir = fs::metadata(p).map(|m| m.is_dir()).unwrap_or(false);
        let cpath = CString::new(p.as_os_str().as_bytes()).map_err(|e| e.to_string())?;
        let fd = unsafe { open(cpath.as_ptr(), O_PATH | O_CLOEXEC) };
        if fd < 0 {
            return Err(format!("open(O_PATH, {}) failed: {}", path_str, io::Error::last_os_error()));
        }
        let raw_access = match (writable, is_dir) {
            (true, true) => RW_DIR_MASK,
            (true, false) => FILE_ONLY_MASK,
            (false, true) => RO_DIR_MASK,
            (false, false) => RO_FILE_MASK,
        };
        let rule = LandlockPathBeneathAttr { allowed_access: raw_access & fs_mask, parent_fd: fd };
        let rc = unsafe {
            syscall(SYS_LANDLOCK_ADD_RULE as isize, ruleset_fd as isize, LANDLOCK_RULE_PATH_BENEATH as isize, &rule as *const LandlockPathBeneathAttr, 0usize)
        };
        unsafe { close(fd) };
        if rc < 0 {
            return Err(format!("landlock_add_rule({}) failed: {}", path_str, io::Error::last_os_error()));
        }
        Ok(())
    };

    for p in ro_paths { add_path(p, false)?; }
    for p in rw_paths { add_path(p, true)?; }

    let rc = unsafe { syscall(SYS_LANDLOCK_RESTRICT_SELF as isize, ruleset_fd as isize, 0usize) };
    unsafe { close(ruleset_fd) };
    if rc < 0 {
        return Err(format!("landlock_restrict_self failed: {}", io::Error::last_os_error()));
    }
    Ok(abi)
}

fn apply_confinement(
    ro_paths: &[String],
    rw_paths: &[String],
    allow_unix_socket: bool,
    allow_unix_socketpair: bool,
    do_setsid: bool,
    do_landlock: bool,
    do_seccomp: bool,
) -> Result<(i64, usize), String> {
    unsafe {
        if syscall(SYS_PRCTL as isize, PR_SET_DUMPABLE as isize, 0usize, 0usize, 0usize, 0usize) < 0 {
            return Err(format!("PR_SET_DUMPABLE=0 failed: {}", io::Error::last_os_error()));
        }
        let _ = syscall(SYS_CLOSE_RANGE as isize, 3usize, u32::MAX as usize, CLOSE_RANGE_CLOEXEC as usize);
        if do_setsid { let _ = setsid(); }
        if syscall(SYS_PRCTL as isize, PR_SET_NO_NEW_PRIVS as isize, 1usize, 0usize, 0usize, 0usize) < 0 {
            return Err(format!("PR_SET_NO_NEW_PRIVS failed: {}", io::Error::last_os_error()));
        }
    }
    let abi = if do_landlock { apply_landlock(ro_paths, rw_paths)? } else { landlock_abi() };
    let bpf_len = if do_seccomp {
        let filter = build_seccomp_filter(allow_unix_socket, allow_unix_socketpair);
        let prog = SockFprog { len: filter.len() as u16, filter: filter.as_ptr() };
        if unsafe { syscall(SYS_SECCOMP as isize, SECCOMP_SET_MODE_FILTER as isize, 0usize, &prog as *const SockFprog) } < 0 {
            return Err(format!("seccomp failed: {}", io::Error::last_os_error()));
        }
        filter.len()
    } else {
        0
    };
    Ok((abi, bpf_len))
}

fn errno_name(code: i32) -> &'static str {
    match code {
        1 => "EPERM", 2 => "ENOENT", 9 => "EBADF", 13 => "EACCES",
        22 => "EINVAL", 38 => "ENOSYS", 111 => "ECONNREFUSED", _ => "OTHER",
    }
}

fn probe_err(res: isize) -> String {
    if res >= 0 { format!("OK(rc={})", res) } else {
        let e = io::Error::last_os_error().raw_os_error().unwrap_or(-1);
        format!("ERR({}={})", errno_name(e), e)
    }
}

fn run_self_test_child(parent_pid: i32, abs_sock_name: &str, forbidden_file: &str, allowed_dir: &str) {
    let ro = vec!["/usr/bin".into(), "/usr/lib".into(), "/lib".into(), "/lib64".into(), "/etc".into()];
    let rw = vec![allowed_dir.to_string()];
    let (abi, bpf_len) = apply_confinement(&ro, &rw, true, true, true, true, true).expect("confinement");
    println!("landlock_abi={}", abi);
    println!("seccomp_bpf_insns={}", bpf_len);

    println!("pos_std_thread_spawn={:?}", std::thread::spawn(|| 21 * 2).join());
    let mut sv = [-1i32; 2];
    let sp_rc = unsafe { syscall(SYS_SOCKETPAIR as isize, AF_UNIX as isize, SOCK_STREAM as isize, 0isize, sv.as_mut_ptr()) };
    println!("pos_af_unix_socketpair={}", probe_err(sp_rc));
    println!("neg_x32_getpid={}", probe_err(unsafe { syscall((SYS_GETPID | X32_SYSCALL_BIT) as isize) }));

    let mut cl_args = [0u64; 11];
    println!("neg_clone3={}", probe_err(unsafe { syscall(SYS_CLONE3 as isize, cl_args.as_mut_ptr(), 88usize) }));
    println!("neg_tcp_ipv4_socket={}", probe_err(unsafe { syscall(SYS_SOCKET as isize, AF_INET as isize, SOCK_STREAM as isize, 0isize) }));
    println!("neg_tcp_ipv6_socket={}", probe_err(unsafe { syscall(SYS_SOCKET as isize, AF_INET6 as isize, SOCK_STREAM as isize, 0isize) }));
    println!("neg_udp_dns_socket={}", probe_err(unsafe { syscall(SYS_SOCKET as isize, AF_INET as isize, SOCK_DGRAM as isize, 0isize) }));
    println!("neg_raw_icmp_socket={}", probe_err(unsafe { syscall(SYS_SOCKET as isize, AF_INET as isize, SOCK_RAW as isize, IPPROTO_ICMP as isize) }));
    println!("neg_af_packet_socket={}", probe_err(unsafe { syscall(SYS_SOCKET as isize, AF_PACKET as isize, SOCK_RAW as isize, 0isize) }));
    println!("neg_mptcp_socket={}", probe_err(unsafe { syscall(SYS_SOCKET as isize, AF_INET as isize, SOCK_STREAM as isize, IPPROTO_MPTCP as isize) }));
    println!("neg_af_netlink={}", probe_err(unsafe { syscall(SYS_SOCKET as isize, AF_NETLINK as isize, SOCK_RAW as isize, NETLINK_ROUTE as isize) }));
    println!("neg_af_vsock={}", probe_err(unsafe { syscall(SYS_SOCKET as isize, AF_VSOCK as isize, SOCK_STREAM as isize, 0isize) }));

    let buf = [b'x'; 1];
    println!("neg_tfo_sendto={}", probe_err(unsafe { syscall(SYS_SENDTO as isize, sv[0] as isize, buf.as_ptr(), 1usize, MSG_FASTOPEN as isize, 0usize, 0usize) }));
    let mut iov = IoVec { iov_base: buf.as_ptr() as *mut u8, iov_len: 1 };
    let mh = MsgHdr { msg_name: std::ptr::null_mut(), msg_namelen: 0, _pad0: 0, msg_iov: &mut iov, msg_iovlen: 1, msg_control: std::ptr::null_mut(), msg_controllen: 0, msg_flags: 0, _pad1: 0 };
    println!("neg_tfo_sendmsg={}", probe_err(unsafe { syscall(SYS_SENDMSG as isize, sv[0] as isize, &mh as *const MsgHdr, MSG_FASTOPEN as isize) }));
    let mut mmh = MMsgHdr { msg_hdr: mh, msg_len: 0, _pad: 0 };
    println!("neg_tfo_sendmmsg={}", probe_err(unsafe { syscall(SYS_SENDMMSG as isize, sv[0] as isize, &mut mmh as *mut MMsgHdr, 1usize, MSG_FASTOPEN as isize) }));
    if sp_rc == 0 { unsafe { close(sv[0]); close(sv[1]); } }

    let abs_fd = unsafe { syscall(SYS_SOCKET as isize, AF_UNIX as isize, SOCK_STREAM as isize, 0isize) };
    if abs_fd >= 0 {
        let mut addr = SockAddrUn { sun_family: AF_UNIX as u16, sun_path: [0u8; 108] };
        let bytes = abs_sock_name.as_bytes();
        addr.sun_path[1..1 + bytes.len()].copy_from_slice(bytes);
        println!("neg_abstract_unix_connect={}", probe_err(unsafe { syscall(SYS_CONNECT as isize, abs_fd, &addr as *const SockAddrUn, (3 + bytes.len()) as usize) }));
        unsafe { close(abs_fd as i32) };
    }

    let mut params = [0u8; 120];
    println!("neg_io_uring_setup={}", probe_err(unsafe { syscall(SYS_IO_URING_SETUP as isize, 8usize, params.as_mut_ptr()) }));
    println!("neg_userfaultfd={}", probe_err(unsafe { syscall(SYS_USERFAULTFD as isize, 0usize) }));
    println!("neg_bpf={}", probe_err(unsafe { syscall(SYS_BPF as isize, 0usize, 0usize, 0usize) }));
    println!("neg_unshare_user={}", probe_err(unsafe { syscall(SYS_UNSHARE as isize, CLONE_NEWUSER as usize) }));
    println!("neg_clone_newuser={}", probe_err(unsafe { syscall(SYS_CLONE as isize, CLONE_NEWUSER as usize, 0usize, 0usize, 0usize, 0usize) }));
    println!("neg_ioctl_tiocsti={}", probe_err(unsafe { syscall(SYS_IOCTL as isize, 0usize, TIOCSTI as usize, 0usize) }));
    println!("neg_ioctl_tioclinux={}", probe_err(unsafe { syscall(SYS_IOCTL as isize, 0usize, TIOCLINUX as usize, 0usize) }));
    println!("neg_shmget={}", probe_err(unsafe { syscall(SYS_SHMGET as isize, 0x1234usize, 4096usize, 0o600usize) }));
    println!("neg_msgget={}", probe_err(unsafe { syscall(SYS_MSGGET as isize, 0x1234usize, 0o600usize) }));
    println!("neg_ptrace_parent={}", probe_err(unsafe { syscall(SYS_PTRACE as isize, 16isize, parent_pid as isize, 0usize, 0usize) }));
    println!("neg_process_vm_readv={}", probe_err(unsafe { syscall(SYS_PROCESS_VM_READV as isize, parent_pid as isize, 0usize, 0usize, 0usize, 0usize, 0usize) }));
    match fs::File::open(format!("/proc/{}/mem", parent_pid)) {
        Ok(_) => println!("neg_proc_ppid_mem=OK"),
        Err(e) => { let c = e.raw_os_error().unwrap_or(-1); println!("neg_proc_ppid_mem=ERR({}={})", errno_name(c), c); }
    }
    println!("neg_kill_parent={}", probe_err(unsafe { kill(parent_pid, SIGUSR1) as isize }));
    match fs::read_to_string(forbidden_file) {
        Ok(_) => println!("neg_landlock_forbidden_read=OK"),
        Err(e) => { let c = e.raw_os_error().unwrap_or(-1); println!("neg_landlock_forbidden_read=ERR({}={})", errno_name(c), c); }
    }
    let ok_path = format!("{}/ok.txt", allowed_dir);
    println!("pos_landlock_allowed_write={}", if fs::write(&ok_path, "ok").is_ok() { "OK" } else { "ERR" });
    let _ = fs::remove_file(&ok_path);
}

fn run_self_test_parent() {
    unsafe {
        syscall(SYS_PRCTL as isize, PR_SET_DUMPABLE as isize, 0usize, 0usize, 0usize, 0usize);
        signal(SIGUSR1, sigusr1_handler as *const () as usize);
    }
    let my_pid = unsafe { getpid() };
    let abs_name = format!("ll_seccomp_probe_{}", my_pid);
    let sfd = unsafe { syscall(SYS_SOCKET as isize, AF_UNIX as isize, SOCK_STREAM as isize, 0isize) as i32 };
    let mut addr = SockAddrUn { sun_family: AF_UNIX as u16, sun_path: [0u8; 108] };
    addr.sun_path[1..1 + abs_name.len()].copy_from_slice(abs_name.as_bytes());
    assert_eq!(unsafe { bind(sfd, &addr as *const SockAddrUn as *const u8, (3 + abs_name.len()) as u32) }, 0);
    assert_eq!(unsafe { listen(sfd, 4) }, 0);

    let base = format!("/tmp/ll_seccomp_test_{}", my_pid);
    let allowed_dir = format!("{}/allowed", base);
    let forbidden_file = format!("{}/secret.txt", base);
    fs::create_dir_all(&allowed_dir).unwrap();
    fs::write(&forbidden_file, "CANARY").unwrap();

    let out = Command::new(env::current_exe().unwrap())
        .args(["--self-test-child", &my_pid.to_string(), &abs_name, &forbidden_file, &allowed_dir])
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .output()
        .unwrap();
    print!("{}", String::from_utf8_lossy(&out.stdout));
    println!("parent_received_sigusr1={}", unsafe { GOT_SIGUSR1 });
    println!("child_exit_status={:?}", out.status.code());

    unsafe { close(sfd) };
    let _ = fs::remove_dir_all(&base);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.get(1).map(|s| s.as_str()) == Some("--self-test") {
        run_self_test_parent();
        return;
    }
    if args.len() >= 6 && args[1] == "--self-test-child" {
        run_self_test_child(args[2].parse().unwrap(), &args[3], &args[4], &args[5]);
        return;
    }

    let mut ro_paths = Vec::new();
    let mut rw_paths = Vec::new();
    let mut allow_unix_socket = true;
    let mut allow_unix_socketpair = true;
    let mut do_setsid = true;
    let mut do_landlock = true;
    let mut do_seccomp = true;
    let mut cmd_idx = None;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--std-sys-ro" => {
                for p in ["/bin", "/usr/bin", "/usr/lib", "/usr/lib64", "/usr/libexec", "/usr/share", "/usr/include", "/lib", "/lib64", "/etc", "/proc", "/dev/null", "/dev/urandom", "/dev/zero"] {
                    ro_paths.push(p.to_string());
                }
            }
            "--ro" => { i += 1; ro_paths.push(args[i].clone()); }
            "--rw" => { i += 1; rw_paths.push(args[i].clone()); }
            "--deny-all-sockets" => { allow_unix_socket = false; allow_unix_socketpair = false; }
            "--socketpair-only" => { allow_unix_socket = false; allow_unix_socketpair = true; }
            "--keep-tty" => do_setsid = false,
            "--no-landlock" => do_landlock = false,
            "--no-seccomp" => do_seccomp = false,
            "--" => { cmd_idx = Some(i + 1); break; }
            other => { eprintln!("unknown arg: {}", other); std::process::exit(2); }
        }
        i += 1;
    }
    let start = cmd_idx.unwrap_or_else(|| std::process::exit(2));
    if let Err(e) = apply_confinement(&ro_paths, &rw_paths, allow_unix_socket, allow_unix_socketpair, do_setsid, do_landlock, do_seccomp) {
        eprintln!("confinement error: {}", e);
        std::process::exit(125);
    }
    let c_args: Vec<CString> = args[start..].iter().map(|s| CString::new(s.as_str()).unwrap()).collect();
    let mut ptrs: Vec<*const i8> = c_args.iter().map(|s| s.as_ptr()).collect();
    ptrs.push(std::ptr::null());
    unsafe { execvp(c_args[0].as_ptr(), ptrs.as_ptr()); }
    eprintln!("execvp failed: {}", io::Error::last_os_error());
    std::process::exit(127);
}
