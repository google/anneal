//! anneal-pm-worker: Out-of-process proc-macro worker with in-process Landlock + seccomp-bpf confinement.
//! Zero external crate dependencies; compiles with stock rustc.
//!
//! Usage:
//!   anneal-pm-worker [--no-sandbox] [--persistent] <untrusted.so> <decls_symbol> [ro_allow_path...]
//!
//! Expects an AF_UNIX SOCK_STREAM socketpair endpoint on fd 3.
//! Self-confines with Landlock (FS + Net + Scope) and seccomp-bpf strictly BEFORE calling dlopen(),
//! so even hostile ELF .init_array constructors execute inside the sandbox.

use std::ffi::{CStr, CString, c_char, c_int, c_long, c_ulong, c_void};
use std::fs::File;
use std::io::{Read, Write};
use std::mem::ManuallyDrop;
use std::os::fd::FromRawFd;

// ---- proc_macro::bridge #[repr(C)] ABI mirrors (rustc 1.102.0-nightly 3ef0c22cd) ----

#[repr(C)]
pub struct Buffer {
    data: *mut u8,
    len: usize,
    capacity: usize,
    reserve: extern "C" fn(Buffer, usize) -> Buffer,
    drop: extern "C" fn(Buffer),
}

#[repr(C)]
pub struct Closure {
    call: extern "C" fn(*mut u8, Buffer) -> Buffer,
    env: *mut u8,
}

#[repr(C)]
pub struct BridgeConfig {
    input: Buffer,
    dispatch: Closure,
    force_show_panics: bool,
}

#[repr(C)]
#[derive(Copy, Clone)]
pub struct Client {
    run: extern "C" fn(BridgeConfig) -> Buffer,
}

fn to_vec(b: Buffer) -> Vec<u8> {
    let b = ManuallyDrop::new(b);
    unsafe { Vec::from_raw_parts(b.data, b.len, b.capacity) }
}

extern "C" fn buf_reserve(b: Buffer, additional: usize) -> Buffer {
    let mut v = to_vec(b);
    v.reserve(additional);
    from_vec(v)
}

extern "C" fn buf_drop(b: Buffer) {
    drop(to_vec(b));
}

fn from_vec(v: Vec<u8>) -> Buffer {
    let mut v = ManuallyDrop::new(v);
    Buffer {
        data: v.as_mut_ptr(),
        len: v.len(),
        capacity: v.capacity(),
        reserve: buf_reserve,
        drop: buf_drop,
    }
}

fn buf_bytes(b: &Buffer) -> &[u8] {
    unsafe { std::slice::from_raw_parts(b.data, b.len) }
}

fn drop_foreign(b: Buffer) {
    let d = b.drop;
    d(b);
}

// ---- libc / Linux syscall FFI ----

unsafe extern "C" {
    fn dlopen(filename: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(handle: *mut c_void, symbol: *const c_char) -> *mut c_void;
    fn dlerror() -> *const c_char;
    fn syscall(num: c_long, ...) -> c_long;
    fn open(pathname: *const c_char, flags: c_int, ...) -> c_int;
    fn close(fd: c_int) -> c_int;
    fn prctl(option: c_int, arg2: c_ulong, arg3: c_ulong, arg4: c_ulong, arg5: c_ulong) -> c_int;
}

const SYS_LANDLOCK_CREATE_RULESET: c_long = 444;
const SYS_LANDLOCK_ADD_RULE: c_long = 445;
const SYS_LANDLOCK_RESTRICT_SELF: c_long = 446;

const LANDLOCK_CREATE_RULESET_VERSION: u32 = 1 << 0;
const LANDLOCK_RULE_PATH_BENEATH: u32 = 1;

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
const LANDLOCK_ACCESS_FS_REFER: u64 = 1 << 13;
const LANDLOCK_ACCESS_FS_TRUNCATE: u64 = 1 << 14;
const LANDLOCK_ACCESS_FS_IOCTL_DEV: u64 = 1 << 15;

const LANDLOCK_ACCESS_NET_BIND_TCP: u64 = 1 << 0;
const LANDLOCK_ACCESS_NET_CONNECT_TCP: u64 = 1 << 1;

const LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET: u64 = 1 << 0;
const LANDLOCK_SCOPE_SIGNAL: u64 = 1 << 1;

const O_PATH: c_int = 0o10000000;
const O_CLOEXEC: c_int = 0o2000000;

const PR_SET_NO_NEW_PRIVS: c_int = 38;
const PR_SET_SECCOMP: c_int = 22;
const SECCOMP_MODE_FILTER: c_ulong = 2;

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
#[derive(Copy, Clone)]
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

fn apply_landlock(ro_paths: &[String]) -> Result<(), String> {
    let abi = unsafe {
        syscall(
            SYS_LANDLOCK_CREATE_RULESET,
            std::ptr::null::<c_void>(),
            0usize,
            LANDLOCK_CREATE_RULESET_VERSION,
        )
    };
    if abi < 1 {
        return Err(format!("landlock unsupported (abi={abi})"));
    }

    let mut handled_fs = LANDLOCK_ACCESS_FS_EXECUTE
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
    if abi >= 2 {
        handled_fs |= LANDLOCK_ACCESS_FS_REFER;
    }
    if abi >= 3 {
        handled_fs |= LANDLOCK_ACCESS_FS_TRUNCATE;
    }
    if abi >= 5 {
        handled_fs |= LANDLOCK_ACCESS_FS_IOCTL_DEV;
    }

    let handled_net = if abi >= 4 {
        LANDLOCK_ACCESS_NET_BIND_TCP | LANDLOCK_ACCESS_NET_CONNECT_TCP
    } else {
        0
    };
    let scoped = if abi >= 6 {
        LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET | LANDLOCK_SCOPE_SIGNAL
    } else {
        0
    };

    let attr = LandlockRulesetAttr {
        handled_access_fs: handled_fs,
        handled_access_net: handled_net,
        scoped,
    };
    let attr_size = if abi >= 6 {
        std::mem::size_of::<LandlockRulesetAttr>()
    } else if abi >= 4 {
        16
    } else {
        8
    };

    let ruleset_fd = unsafe {
        syscall(
            SYS_LANDLOCK_CREATE_RULESET,
            &attr as *const LandlockRulesetAttr,
            attr_size,
            0u32,
        )
    };
    if ruleset_fd < 0 {
        return Err(format!("landlock_create_ruleset failed: {}", std::io::Error::last_os_error()));
    }

    for p in ro_paths {
        let Ok(cpath) = CString::new(p.as_str()) else { continue };
        let fd = unsafe { open(cpath.as_ptr(), O_PATH | O_CLOEXEC) };
        if fd < 0 {
            continue;
        }
        let is_dir = std::path::Path::new(p).is_dir();
        let allowed = if is_dir {
            LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_READ_DIR | LANDLOCK_ACCESS_FS_EXECUTE
        } else {
            LANDLOCK_ACCESS_FS_READ_FILE | LANDLOCK_ACCESS_FS_EXECUTE
        };
        let rule = LandlockPathBeneathAttr {
            allowed_access: allowed,
            parent_fd: fd,
        };
        let rc = unsafe {
            syscall(
                SYS_LANDLOCK_ADD_RULE,
                ruleset_fd as c_int,
                LANDLOCK_RULE_PATH_BENEATH,
                &rule as *const LandlockPathBeneathAttr,
                0u32,
            )
        };
        unsafe { close(fd) };
        if rc < 0 {
            unsafe { close(ruleset_fd as c_int) };
            return Err(format!(
                "landlock_add_rule({p}) failed: {}",
                std::io::Error::last_os_error()
            ));
        }
    }

    if unsafe { prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) } != 0 {
        unsafe { close(ruleset_fd as c_int) };
        return Err(format!("PR_SET_NO_NEW_PRIVS failed: {}", std::io::Error::last_os_error()));
    }
    if unsafe { syscall(SYS_LANDLOCK_RESTRICT_SELF, ruleset_fd as c_int, 0u32) } != 0 {
        unsafe { close(ruleset_fd as c_int) };
        return Err(format!("landlock_restrict_self failed: {}", std::io::Error::last_os_error()));
    }
    unsafe { close(ruleset_fd as c_int) };
    Ok(())
}

fn apply_seccomp() -> Result<(), String> {
    // Classic BPF filter on x86_64: check AUDIT_ARCH_X86_64, then deny network/process-spawn/ptrace/mount syscalls with EPERM.
    const BPF_LD: u16 = 0x00;
    const BPF_W: u16 = 0x00;
    const BPF_ABS: u16 = 0x20;
    const BPF_JMP: u16 = 0x05;
    const BPF_JEQ: u16 = 0x10;
    const BPF_K: u16 = 0x00;
    const BPF_RET: u16 = 0x06;

    const AUDIT_ARCH_X86_64: u32 = 0xc000_003e;
    const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;
    const SECCOMP_RET_ERRNO_EPERM: u32 = 0x0005_0000 | 1; // EPERM = 1
    const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;

    // Blocked x86_64 syscall numbers:
    // socket(41), connect(42), accept(43), sendto(44), recvfrom(45), sendmsg(46), recvmsg(47),
    // bind(49), listen(50), socketpair(53), clone(56), fork(57), vfork(58), execve(59),
    // ptrace(101), mount(165), umount2(166), unshare(272), accept4(288), setns(308),
    // process_vm_readv(310), process_vm_writev(311), memfd_create(319), bpf(321),
    // execveat(322), io_uring_setup(425), clone3(435)
    const DENIED: &[u32] = &[
        41, 42, 43, 44, 45, 46, 47, 49, 50, 53,
        56, 57, 58, 59, 101, 165, 166, 272, 288,
        308, 310, 311, 319, 321, 322, 425, 435,
    ];

    let mut prog: Vec<SockFilter> = Vec::with_capacity(DENIED.len() + 6);
    // Load arch (offset 4 in seccomp_data)
    prog.push(SockFilter { code: BPF_LD | BPF_W | BPF_ABS, jt: 0, jf: 0, k: 4 });
    // If arch == AUDIT_ARCH_X86_64, skip kill
    prog.push(SockFilter { code: BPF_JMP | BPF_JEQ | BPF_K, jt: 1, jf: 0, k: AUDIT_ARCH_X86_64 });
    prog.push(SockFilter { code: BPF_RET | BPF_K, jt: 0, jf: 0, k: SECCOMP_RET_KILL_PROCESS });
    // Load syscall nr (offset 0 in seccomp_data)
    prog.push(SockFilter { code: BPF_LD | BPF_W | BPF_ABS, jt: 0, jf: 0, k: 0 });
    let total = DENIED.len();
    for (i, &nr) in DENIED.iter().enumerate() {
        // If match, jump to DENY at index (4 + total + 1)
        let rem = (total - 1 - i) as u8;
        prog.push(SockFilter { code: BPF_JMP | BPF_JEQ | BPF_K, jt: rem + 1, jf: 0, k: nr });
    }
    prog.push(SockFilter { code: BPF_RET | BPF_K, jt: 0, jf: 0, k: SECCOMP_RET_ALLOW });
    prog.push(SockFilter { code: BPF_RET | BPF_K, jt: 0, jf: 0, k: SECCOMP_RET_ERRNO_EPERM });

    let fprog = SockFprog {
        len: prog.len() as u16,
        filter: prog.as_ptr(),
    };
    if unsafe { prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) } != 0 {
        return Err(format!("PR_SET_NO_NEW_PRIVS failed: {}", std::io::Error::last_os_error()));
    }
    if unsafe {
        prctl(
            PR_SET_SECCOMP,
            SECCOMP_MODE_FILTER,
            &fprog as *const SockFprog as c_ulong,
            0,
            0,
        )
    } != 0
    {
        return Err(format!("PR_SET_SECCOMP failed: {}", std::io::Error::last_os_error()));
    }
    Ok(())
}

// ---- Wire framing ----

const T_INPUT: u8 = 0;
const T_REQ: u8 = 1;
const T_DONE: u8 = 2;
const T_RESP: u8 = 3;
const T_SHUTDOWN: u8 = 4;

fn send_frame(s: &mut File, tag: u8, payload: &[u8]) {
    let mut hdr = [0u8; 5];
    hdr[0] = tag;
    hdr[1..5].copy_from_slice(&(payload.len() as u32).to_le_bytes());
    if s.write_all(&hdr).and_then(|_| s.write_all(payload)).is_err() {
        std::process::exit(4);
    }
}

fn recv_frame(s: &mut File) -> Option<(u8, Vec<u8>)> {
    let mut hdr = [0u8; 5];
    if let Err(e) = s.read_exact(&mut hdr) {
        if e.kind() == std::io::ErrorKind::UnexpectedEof {
            return None;
        }
        std::process::exit(4);
    }
    let n = u32::from_le_bytes([hdr[1], hdr[2], hdr[3], hdr[4]]) as usize;
    let mut pl = vec![0u8; n];
    if s.read_exact(&mut pl).is_err() {
        std::process::exit(4);
    }
    Some((hdr[0], pl))
}

extern "C" fn worker_dispatch(env: *mut u8, b: Buffer) -> Buffer {
    let s = unsafe { &mut *(env as *mut File) };
    send_frame(s, T_REQ, buf_bytes(&b));
    let Some((tag, pl)) = recv_frame(s) else {
        std::process::exit(5);
    };
    if tag != T_RESP {
        std::process::exit(5);
    }
    let mut b = b;
    b.len = 0;
    if b.capacity < pl.len() {
        let r = b.reserve;
        b = r(b, pl.len());
    }
    unsafe {
        std::ptr::copy_nonoverlapping(pl.as_ptr(), b.data, pl.len());
    }
    b.len = pl.len();
    b
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mut sandbox = true;
    let mut persistent = false;
    let mut positional: Vec<String> = Vec::new();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--no-sandbox" => sandbox = false,
            "--persistent" => persistent = true,
            _ => positional.push(a),
        }
    }
    if positional.len() < 2 {
        eprintln!("usage: anneal-pm-worker [--no-sandbox] [--persistent] <untrusted.so> <decls_sym> [ro_paths...]");
        std::process::exit(2);
    }
    let so_path = positional[0].clone();
    let decls_sym = positional[1].clone();
    let mut ro_paths: Vec<String> = Vec::new();
    ro_paths.push(so_path.clone());
    ro_paths.extend(positional[2..].iter().cloned());

    // Self-confine STRICTLY BEFORE dlopen() so .init_array runs inside the sandbox.
    if sandbox {
        if let Err(e) = apply_landlock(&ro_paths) {
            eprintln!("anneal-pm-worker: landlock failed: {e}");
            std::process::exit(10);
        }
        if let Err(e) = apply_seccomp() {
            eprintln!("anneal-pm-worker: seccomp failed: {e}");
            std::process::exit(11);
        }
    }

    let c_so = CString::new(so_path).unwrap();
    let c_sym = CString::new(decls_sym).unwrap();
    const RTLD_NOW: c_int = 2;
    let handle = unsafe { dlopen(c_so.as_ptr(), RTLD_NOW) };
    if handle.is_null() {
        let err = unsafe {
            let p = dlerror();
            if p.is_null() { "unknown".to_string() } else { CStr::from_ptr(p).to_string_lossy().into_owned() }
        };
        eprintln!("anneal-pm-worker: dlopen failed: {err}");
        std::process::exit(7);
    }
    let sym_ptr = unsafe { dlsym(handle, c_sym.as_ptr()) } as *const &'static [Client];
    if sym_ptr.is_null() {
        eprintln!("anneal-pm-worker: dlsym failed");
        std::process::exit(8);
    }
    let clients: &[Client] = unsafe { *sym_ptr };

    let mut sock = unsafe { File::from_raw_fd(3) };

    loop {
        let Some((tag, pl)) = recv_frame(&mut sock) else {
            break;
        };
        if tag == T_SHUTDOWN {
            break;
        }
        if tag != T_INPUT || pl.len() < 5 {
            std::process::exit(6);
        }
        let force_show_panics = pl[0] == 1;
        let idx = u32::from_le_bytes([pl[1], pl[2], pl[3], pl[4]]) as usize;
        if idx >= clients.len() {
            std::process::exit(9);
        }
        let input = pl[5..].to_vec();
        let cfg = BridgeConfig {
            input: from_vec(input),
            dispatch: Closure {
                call: worker_dispatch,
                env: &mut sock as *mut File as *mut u8,
            },
            force_show_panics,
        };
        let out = (clients[idx].run)(cfg);
        let out_bytes = buf_bytes(&out).to_vec();
        drop_foreign(out);
        send_frame(&mut sock, T_DONE, &out_bytes);
        if !persistent {
            break;
        }
    }
}
