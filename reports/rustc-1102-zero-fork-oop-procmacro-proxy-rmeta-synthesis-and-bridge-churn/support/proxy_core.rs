//! Trusted OOP proc-macro proxy runtime (`libpm_proxy_core.rlib`).
//! Linked into each per-crate `libpm_proxy.so` shim (which carries ONLY a trusted stub `.rustc`
//! section and a tiny static `DECLS` table).

use std::io::{Read, Write};
use std::mem::ManuallyDrop;
use std::os::fd::FromRawFd;
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::process::{Child, Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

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
    pub run: extern "C" fn(BridgeConfig) -> Buffer,
}
unsafe impl Sync for Client {}

pub struct ProxyConfig {
    pub worker_bin: &'static str,
    pub untrusted_so: &'static str,
    pub untrusted_sym: &'static str,
    pub ro_paths: &'static [&'static str],
    pub sandbox: bool,
    pub persistent: bool,
    pub allow_expand_expr: bool,
    pub forward_env_prefixes: &'static [&'static str],
    pub timeout_ms: u64,
}

struct PersistentWorker {
    child: Child,
    sock: UnixStream,
}

static PERSISTENT_POOL: Mutex<Option<PersistentWorker>> = Mutex::new(None);

const MAX_FRAME: usize = 16 << 20;
const MAX_CALLS: usize = 1 << 20;
const MAX_API_TAG: u8 = 30; // 31 methods in rustc 1.102 library/proc_macro/src/bridge/mod.rs
const TAG_TS_EXPAND_EXPR: u8 = 7;

const T_INPUT: u8 = 0;
const T_REQ: u8 = 1;
const T_DONE: u8 = 2;
const T_RESP: u8 = 3;

unsafe extern "C" {
    fn socketpair(domain: i32, ty: i32, protocol: i32, sv: *mut i32) -> i32;
    fn dup2(oldfd: i32, newfd: i32) -> i32;
    fn close(fd: i32) -> i32;
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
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

fn err_buffer(msg: &str) -> Buffer {
    // Result::<TokenStream, PanicMessage>::Err(PanicMessage::String(msg))
    // Wire encoding in rustc 1.102: Err=1, Some=0, u64 len LE, UTF-8 bytes.
    let mut v = vec![1u8, 0u8];
    v.extend_from_slice(&(msg.len() as u64).to_le_bytes());
    v.extend_from_slice(msg.as_bytes());
    from_vec(v)
}

fn send_frame(s: &mut UnixStream, tag: u8, pl: &[u8]) -> Result<(), String> {
    let mut h = [0u8; 5];
    h[0] = tag;
    h[1..5].copy_from_slice(&(pl.len() as u32).to_le_bytes());
    s.write_all(&h)
        .and_then(|_| s.write_all(pl))
        .map_err(|e| format!("send: {e}"))
}

fn read_deadline(s: &mut UnixStream, buf: &mut [u8], dl: Instant) -> Result<(), String> {
    let rem = dl.saturating_duration_since(Instant::now());
    if rem.is_zero() {
        return Err("per-invocation wall-clock timeout".into());
    }
    s.set_read_timeout(Some(rem)).map_err(|e| e.to_string())?;
    s.read_exact(buf).map_err(|e| match e.kind() {
        std::io::ErrorKind::UnexpectedEof => "worker closed socket before DONE".into(),
        std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut => {
            "per-invocation wall-clock timeout".into()
        }
        _ => format!("recv: {e}"),
    })
}

pub fn run_proxy(untrusted_idx: usize, cfg: BridgeConfig, pcfg: &ProxyConfig) -> Buffer {
    let BridgeConfig { input, dispatch, force_show_panics } = cfg;
    let in_bytes = buf_bytes(&input).to_vec();
    drop_foreign(input);

    let res = if pcfg.persistent {
        run_persistent_session(untrusted_idx, &in_bytes, &dispatch, force_show_panics, pcfg)
    } else {
        run_session(untrusted_idx, &in_bytes, &dispatch, force_show_panics, pcfg)
    };
    match res {
        Ok(out) => from_vec(out),
        Err(msg) => err_buffer(&format!("oop-pm-proxy fail-closed: {msg}")),
    }
}

fn spawn_worker(pcfg: &ProxyConfig, persistent: bool) -> Result<(Child, UnixStream), String> {
    let mut sv = [0i32; 2];
    const AF_UNIX: i32 = 1;
    const SOCK_STREAM_CLOEXEC: i32 = 1 | 0o2000000;
    if unsafe { socketpair(AF_UNIX, SOCK_STREAM_CLOEXEC, 0, sv.as_mut_ptr()) } != 0 {
        return Err("socketpair failed".into());
    }
    let (parent_fd, child_fd) = (sv[0], sv[1]);

    let mut cmd = Command::new(pcfg.worker_bin);
    if !pcfg.sandbox {
        cmd.arg("--no-sandbox");
    }
    if persistent {
        cmd.arg("--persistent");
    }
    cmd.arg(pcfg.untrusted_so);
    cmd.arg(pcfg.untrusted_sym);
    for p in pcfg.ro_paths {
        cmd.arg(p);
    }
    cmd.env_clear();
    for (k, v) in std::env::vars() {
        if pcfg.forward_env_prefixes.iter().any(|pfx| k.starts_with(pfx)) {
            cmd.env(k, v);
        }
    }
    cmd.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::inherit());
    unsafe {
        cmd.pre_exec(move || {
            const F_SETFD: i32 = 2;
            if dup2(child_fd, 3) < 0 || fcntl(3, F_SETFD, 0) < 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let child = cmd.spawn().map_err(|e| format!("spawn worker: {e}"))?;
    unsafe { close(child_fd) };
    let sock = unsafe { UnixStream::from_raw_fd(parent_fd) };
    Ok((child, sock))
}

fn run_persistent_session(
    untrusted_idx: usize,
    input: &[u8],
    dispatch: &Closure,
    force_show_panics: bool,
    pcfg: &ProxyConfig,
) -> Result<Vec<u8>, String> {
    // If re-entered while locked (nested expand_expr), fall back cleanly to one-shot worker!
    let Ok(mut guard) = PERSISTENT_POOL.try_lock() else {
        return run_session(untrusted_idx, input, dispatch, force_show_panics, pcfg);
    };
    if guard.is_none() {
        let (child, sock) = spawn_worker(pcfg, true)?;
        *guard = Some(PersistentWorker { child, sock });
    }
    let dl = Instant::now() + Duration::from_millis(pcfg.timeout_ms);
    let pw = guard.as_mut().unwrap();
    let res = drive_rpc(&mut pw.sock, untrusted_idx, input, dispatch, force_show_panics, pcfg, dl);
    if res.is_err() {
        if let Some(mut dead) = guard.take() {
            let _ = dead.child.kill();
            let _ = dead.child.wait();
        }
    }
    res
}

fn run_session(
    untrusted_idx: usize,
    input: &[u8],
    dispatch: &Closure,
    force_show_panics: bool,
    pcfg: &ProxyConfig,
) -> Result<Vec<u8>, String> {
    let (mut child, mut sock) = spawn_worker(pcfg, false)?;
    let dl = Instant::now() + Duration::from_millis(pcfg.timeout_ms);

    let res = drive_rpc(&mut sock, untrusted_idx, input, dispatch, force_show_panics, pcfg, dl);
    let res = res.and_then(|out| {
        drop(sock);
        loop {
            match child.try_wait() {
                Ok(Some(st)) if st.success() => return Ok(out),
                Ok(Some(st)) => return Err(format!("worker exited with {st}")),
                Ok(None) if Instant::now() < dl => std::thread::sleep(Duration::from_millis(1)),
                Ok(None) => return Err("worker did not exit after DONE".into()),
                Err(e) => return Err(format!("wait: {e}")),
            }
        }
    });
    if res.is_err() {
        let _ = child.kill();
    }
    let _ = child.wait();
    res
}

fn drive_rpc(
    sock: &mut UnixStream,
    untrusted_idx: usize,
    input: &[u8],
    dispatch: &Closure,
    force_show_panics: bool,
    pcfg: &ProxyConfig,
    dl: Instant,
) -> Result<Vec<u8>, String> {
    let mut pl0 = Vec::with_capacity(5 + input.len());
    pl0.push(force_show_panics as u8);
    pl0.extend_from_slice(&(untrusted_idx as u32).to_le_bytes());
    pl0.extend_from_slice(input);
    send_frame(sock, T_INPUT, &pl0)?;

    let mut calls = 0usize;
    loop {
        let mut hdr = [0u8; 5];
        read_deadline(sock, &mut hdr, dl)?;
        let len = u32::from_le_bytes([hdr[1], hdr[2], hdr[3], hdr[4]]) as usize;
        if len > MAX_FRAME {
            return Err(format!("frame length {len} exceeds cap {MAX_FRAME}"));
        }
        let mut pl = vec![0u8; len];
        read_deadline(sock, &mut pl, dl)?;
        match hdr[0] {
            T_REQ => {
                let Some(&api) = pl.first() else {
                    return Err("empty REQ frame".into());
                };
                if api > MAX_API_TAG {
                    return Err(format!("ApiTags discriminant {api} > {MAX_API_TAG}"));
                }
                if api == TAG_TS_EXPAND_EXPR && !pcfg.allow_expand_expr {
                    return Err("blocked ApiTags::ts_expand_expr by policy".into());
                }
                calls += 1;
                if calls > MAX_CALLS {
                    return Err("RPC call cap exceeded".into());
                }
                let r = (dispatch.call)(dispatch.env, from_vec(pl));
                let out = buf_bytes(&r).to_vec();
                drop_foreign(r);
                send_frame(sock, T_RESP, &out)?;
            }
            T_DONE => {
                if pl.is_empty() || pl[0] > 1 {
                    return Err("malformed DONE frame".into());
                }
                return Ok(pl);
            }
            t => return Err(format!("unexpected frame tag {t}")),
        }
    }
}
