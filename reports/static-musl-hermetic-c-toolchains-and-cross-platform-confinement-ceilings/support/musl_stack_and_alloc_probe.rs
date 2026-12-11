// Zero-dependency probe for static x86_64-unknown-linux-musl vs glibc:
// 1. Raw Linux syscalls (PR_SET_DUMPABLE=0, close_range, Landlock ABI, openat2)
// 2. Secondary-thread stack size & overflow matrix:
//      raw pthread_create(NULL) vs std::thread::spawn vs thread::Builder::stack_size
//      under default flags, -Wl,-z,stack-size=8388608, and RUST_MIN_STACK=8388608
// 3. Multi-threaded allocator contention (musl mallocng vs glibc ptmalloc2)
//    and zero-allocation parallel SHA-256 throughput (1, 4, 8 threads)
//
// Build (musl static-PIE):
//   rustc -O --target x86_64-unknown-linux-musl -C target-feature=+crt-static \
//     -C link-self-contained=yes musl_stack_and_alloc_probe.rs -o /tmp/musl_probe
// Build (musl static-PIE with PT_GNU_STACK p_memsz = 8 MiB):
//   rustc -O --target x86_64-unknown-linux-musl -C target-feature=+crt-static \
//     -C link-self-contained=yes -C link-arg=-Wl,-z,stack-size=8388608 \
//     musl_stack_and_alloc_probe.rs -o /tmp/musl_probe_z8m
// Build (glibc dynamic):
//   rustc -O --target x86_64-unknown-linux-gnu musl_stack_and_alloc_probe.rs -o /tmp/gnu_probe

use std::env;
use std::hint::black_box;
use std::io;
use std::os::raw::c_void;
use std::thread;
use std::time::Instant;

const SYS_PRCTL: isize = 157;
const SYS_CLOSE_RANGE: isize = 436;
const SYS_OPENAT2: isize = 437;
const SYS_LANDLOCK_CREATE_RULESET: isize = 444;
const PR_SET_DUMPABLE: isize = 4;
const CLOSE_RANGE_CLOEXEC: usize = 1 << 2;
const LANDLOCK_CREATE_RULESET_VERSION: usize = 1;
const RESOLVE_BENEATH: u64 = 0x08;
const RESOLVE_NO_SYMLINKS: u64 = 0x04;
const AT_FDCWD: isize = -100;

#[repr(C)]
struct OpenHow {
    flags: u64,
    mode: u64,
    resolve: u64,
}

#[repr(C)]
struct PthreadAttr {
    _opaque: [u64; 16],
}

extern "C" {
    fn syscall(num: isize, ...) -> isize;
    fn close(fd: i32) -> i32;
    fn pthread_create(
        thread: *mut usize,
        attr: *const c_void,
        f: extern "C" fn(*mut c_void) -> *mut c_void,
        arg: *mut c_void,
    ) -> i32;
    fn pthread_join(thread: usize, retval: *mut *mut c_void) -> i32;
    fn pthread_self() -> usize;
    fn pthread_getattr_np(thread: usize, attr: *mut PthreadAttr) -> i32;
    fn pthread_attr_getstacksize(attr: *const PthreadAttr, stacksize: *mut usize) -> i32;
    fn pthread_attr_destroy(attr: *mut PthreadAttr) -> i32;
}

fn current_thread_stack_size() -> usize {
    unsafe {
        let mut attr = PthreadAttr { _opaque: [0; 16] };
        let mut sz: usize = 0;
        if pthread_getattr_np(pthread_self(), &mut attr) == 0 {
            pthread_attr_getstacksize(&attr, &mut sz);
            pthread_attr_destroy(&mut attr);
        }
        sz
    }
}

fn mode_syscalls() {
    let pr = unsafe { syscall(SYS_PRCTL, PR_SET_DUMPABLE, 0usize, 0usize, 0usize, 0usize) };
    let cr = unsafe { syscall(SYS_CLOSE_RANGE, 3usize, u32::MAX as usize, CLOSE_RANGE_CLOEXEC) };
    let ll = unsafe {
        syscall(SYS_LANDLOCK_CREATE_RULESET, 0usize, 0usize, LANDLOCK_CREATE_RULESET_VERSION)
    };
    let how = OpenHow { flags: 0, mode: 0, resolve: RESOLVE_BENEATH | RESOLVE_NO_SYMLINKS };
    let path = b"nonexistent_probe_file\0";
    let o2 = unsafe {
        syscall(SYS_OPENAT2, AT_FDCWD, path.as_ptr(), &how as *const OpenHow, std::mem::size_of::<OpenHow>())
    };
    let o2_err = if o2 < 0 {
        io::Error::last_os_error().raw_os_error().unwrap_or(-1)
    } else {
        unsafe { close(o2 as i32) };
        0
    };
    println!(
        "syscalls: prctl_dumpable0={} close_range={} landlock_abi={} openat2_errno={}",
        pr, cr, ll, o2_err
    );
}

#[inline(never)]
fn parse_nested_expr(depth: usize, seed: u64) -> u64 {
    let mut frame_buf = [0u8; 4096];
    frame_buf[0] = (depth as u8).wrapping_add(seed as u8);
    frame_buf[4095] = (seed >> 8) as u8;
    black_box(&mut frame_buf);
    if depth == 0 {
        return frame_buf[0] as u64;
    }
    parse_nested_expr(depth - 1, seed.wrapping_mul(6364136223846793005).wrapping_add(1))
        .wrapping_add(frame_buf[0] as u64)
}

static mut RAW_DEPTH: usize = 0;

extern "C" fn raw_pthread_entry(_: *mut c_void) -> *mut c_void {
    let sz = current_thread_stack_size();
    println!("raw_pthread_stack_bytes={}", sz);
    let d = unsafe { RAW_DEPTH };
    let r = parse_nested_expr(d, 7);
    println!("raw_pthread_recurse_ok depth={} res={}", d, r);
    std::ptr::null_mut()
}

// Compact FIPS 180-4 SHA-256 (zero external crates)
const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn sha256_compress(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        w[i] = u32::from_be_bytes([block[4 * i], block[4 * i + 1], block[4 * i + 2], block[4 * i + 3]]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g; g = f; f = e; e = d.wrapping_add(t1);
        d = c; c = b; b = a; a = t1.wrapping_add(t2);
    }
    state[0] = state[0].wrapping_add(a); state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c); state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e); state[5] = state[5].wrapping_add(f);
    state[6] = state[6].wrapping_add(g); state[7] = state[7].wrapping_add(h);
}

fn mode_bench_alloc(threads: usize, ops_per_thread: usize) {
    let t0 = Instant::now();
    let handles: Vec<_> = (0..threads)
        .map(|tid| {
            thread::Builder::new().stack_size(2 * 1024 * 1024).spawn(move || {
                let mut acc = 0usize;
                let mut ring: Vec<Vec<u8>> = Vec::with_capacity(64);
                for i in 0..ops_per_thread {
                    let sz = 64 + ((i * 37 + tid * 13) % 1984);
                    let mut v = Vec::with_capacity(sz);
                    v.resize(sz, (i as u8) ^ (tid as u8));
                    acc = acc.wrapping_add(v[sz - 1] as usize);
                    if ring.len() == 64 { ring.swap_remove(i % 64); }
                    ring.push(v);
                }
                black_box(acc)
            }).unwrap()
        })
        .collect();
    let total: usize = handles.into_iter().map(|h| h.join().unwrap()).sum();
    let dt = t0.elapsed().as_secs_f64();
    println!(
        "bench_alloc threads={} total_ops={} elapsed_ms={:.2} mops_per_sec={:.2} acc={}",
        threads, threads * ops_per_thread, dt * 1000.0, ((threads * ops_per_thread) as f64 / dt) / 1e6, total
    );
}

fn mode_bench_sha256(threads: usize, mib_per_thread: usize) {
    let blocks_per_thread = (mib_per_thread * 1024 * 1024) / 64;
    let t0 = Instant::now();
    let handles: Vec<_> = (0..threads)
        .map(|tid| {
            thread::Builder::new().stack_size(2 * 1024 * 1024).spawn(move || {
                let mut state = [
                    0x6a09e667u32, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
                ];
                let mut block = [tid as u8; 64];
                for b in 0..blocks_per_thread {
                    block[0] = (b & 0xff) as u8;
                    block[1] = ((b >> 8) & 0xff) as u8;
                    sha256_compress(&mut state, &block);
                }
                black_box(state[0])
            }).unwrap()
        })
        .collect();
    let acc: u32 = handles.into_iter().fold(0, |a, h| a ^ h.join().unwrap());
    let dt = t0.elapsed().as_secs_f64();
    println!(
        "bench_sha256 threads={} total_mib={} elapsed_ms={:.2} mib_per_sec={:.2} acc={:#x}",
        threads, threads * mib_per_thread, dt * 1000.0, (threads * mib_per_thread) as f64 / dt, acc
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    match args.get(1).map(|s| s.as_str()) {
        Some("syscalls") => mode_syscalls(),
        Some("raw-pthread") => {
            let depth: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(48);
            unsafe {
                RAW_DEPTH = depth;
                let mut tid: usize = 0;
                assert_eq!(pthread_create(&mut tid, std::ptr::null(), raw_pthread_entry, std::ptr::null_mut()), 0);
                assert_eq!(pthread_join(tid, std::ptr::null_mut()), 0);
            }
        }
        Some("std-spawn") => {
            let depth: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(600);
            thread::spawn(move || {
                println!("std_spawn_stack_bytes={}", current_thread_stack_size());
                println!("std_spawn_recurse_ok depth={} res={}", depth, parse_nested_expr(depth, 7));
            }).join().unwrap();
        }
        Some("std-builder") => {
            let depth: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(600);
            let sz: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(8 * 1024 * 1024);
            thread::Builder::new().stack_size(sz).spawn(move || {
                println!("std_builder_stack_bytes={}", current_thread_stack_size());
                println!("std_builder_recurse_ok depth={} res={}", depth, parse_nested_expr(depth, 7));
            }).unwrap().join().unwrap();
        }
        Some("bench-alloc") => {
            let th: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(4);
            let ops: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(250_000);
            mode_bench_alloc(th, ops);
        }
        Some("bench-sha256") => {
            let th: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(4);
            let mib: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(32);
            mode_bench_sha256(th, mib);
        }
        _ => {
            eprintln!("usage: musl_stack_and_alloc_probe <syscalls|raw-pthread|std-spawn|std-builder|bench-alloc|bench-sha256>");
            std::process::exit(2);
        }
    }
}
