// Zero-dependency pure-Rust multi-threaded startup closure SHA-256 hasher.
// Benchmarks cold-ish (POSIX_FADV_DONTNEED) vs warm wall-clock latency across thread counts.
// Compile: rustc --edition 2021 -O closure_hasher.rs -o /tmp/closure_hasher

use std::env;
use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::os::unix::io::AsRawFd;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const POSIX_FADV_DONTNEED: i32 = 4;

extern "C" {
    fn posix_fadvise(fd: i32, offset: i64, len: i64, advice: i32) -> i32;
}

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

struct Sha256 {
    h: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Sha256 {
    fn new() -> Self {
        Self {
            h: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
                0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
            ],
            buf: [0u8; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    #[inline(always)]
    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[4 * i],
                block[4 * i + 1],
                block[4 * i + 2],
                block[4 * i + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        self.h[0] = self.h[0].wrapping_add(a);
        self.h[1] = self.h[1].wrapping_add(b);
        self.h[2] = self.h[2].wrapping_add(c);
        self.h[3] = self.h[3].wrapping_add(d);
        self.h[4] = self.h[4].wrapping_add(e);
        self.h[5] = self.h[5].wrapping_add(f);
        self.h[6] = self.h[6].wrapping_add(g);
        self.h[7] = self.h[7].wrapping_add(h);
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_len += data.len() as u64;
        if self.buf_len > 0 {
            let need = 64 - self.buf_len;
            if data.len() < need {
                self.buf[self.buf_len..self.buf_len + data.len()].copy_from_slice(data);
                self.buf_len += data.len();
                return;
            }
            self.buf[self.buf_len..64].copy_from_slice(&data[..need]);
            let blk = self.buf;
            self.compress(&blk);
            self.buf_len = 0;
            data = &data[need..];
        }
        while data.len() >= 64 {
            let blk: &[u8; 64] = data[..64].try_into().unwrap();
            self.compress(blk);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_len * 8;
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            for b in &mut self.buf[self.buf_len..64] {
                *b = 0;
            }
            let blk = self.buf;
            self.compress(&blk);
            self.buf_len = 0;
        }
        for b in &mut self.buf[self.buf_len..56] {
            *b = 0;
        }
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let blk = self.buf;
        self.compress(&blk);
        let mut out = [0u8; 32];
        for (i, word) in self.h.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }
}

fn hash_file(path: &str, buf: &mut [u8]) -> std::io::Result<([u8; 32], u64)> {
    let mut f = File::open(path)?;
    let mut hasher = Sha256::new();
    let mut bytes = 0u64;
    loop {
        let n = f.read(buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
        bytes += n as u64;
    }
    Ok((hasher.finalize(), bytes))
}

fn evict_files(paths: &[String]) -> usize {
    let mut evicted = 0usize;
    for p in paths {
        if let Ok(f) = File::open(p) {
            let rc = unsafe { posix_fadvise(f.as_raw_fd(), 0, 0, POSIX_FADV_DONTNEED) };
            if rc == 0 {
                evicted += 1;
            }
        }
    }
    evicted
}

fn run_hash_pass(paths: Arc<Vec<String>>, threads: usize) -> (f64, u64, [u8; 32]) {
    let t0 = Instant::now();
    let idx = Arc::new(AtomicUsize::new(0));
    let mut handles = Vec::with_capacity(threads);
    for _ in 0..threads {
        let p = Arc::clone(&paths);
        let c = Arc::clone(&idx);
        handles.push(thread::spawn(move || {
            let mut buf = vec![0u8; 65536];
            let mut local_bytes = 0u64;
            let mut xor_acc = [0u8; 32];
            loop {
                let i = c.fetch_add(1, Ordering::Relaxed);
                if i >= p.len() {
                    break;
                }
                let (digest, sz) = hash_file(&p[i], &mut buf)
                    .unwrap_or_else(|e| panic!("failed reading {}: {}", p[i], e));
                local_bytes += sz;
                for j in 0..32 {
                    xor_acc[j] ^= digest[j];
                }
            }
            (local_bytes, xor_acc)
        }));
    }
    let mut total_bytes = 0u64;
    let mut final_xor = [0u8; 32];
    for h in handles {
        let (b, x) = h.join().unwrap();
        total_bytes += b;
        for j in 0..32 {
            final_xor[j] ^= x[j];
        }
    }
    (t0.elapsed().as_secs_f64(), total_bytes, final_xor)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("usage: closure_hasher <manifest_file_list> [--threads 1,4,8] [--evict]");
        std::process::exit(2);
    }
    let list_path = &args[1];
    let mut thread_counts = vec![1usize, 4, 8];
    let mut do_evict = false;
    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--threads" => {
                i += 1;
                thread_counts = args[i].split(',').map(|s| s.parse().unwrap()).collect();
            }
            "--evict" => do_evict = true,
            other => {
                eprintln!("unknown arg: {}", other);
                std::process::exit(2);
            }
        }
        i += 1;
    }

    let empty_h = Sha256::new().finalize();
    assert_eq!(empty_h[0], 0xe3);
    assert_eq!(empty_h[31], 0x55);

    let f = File::open(list_path).expect("open manifest list");
    let paths: Vec<String> = BufReader::new(f)
        .lines()
        .map(|l| l.unwrap().trim().to_string())
        .filter(|l| !l.is_empty())
        .collect();
    let paths = Arc::new(paths);

    print!("{{\"file_count\":{},\"runs\":[", paths.len());
    let mut first = true;
    for &t in &thread_counts {
        if do_evict {
            let evicted = evict_files(&paths);
            let (cold_s, bytes, xor_c) = run_hash_pass(Arc::clone(&paths), t);
            let (warm_s, bytes_w, xor_w) = run_hash_pass(Arc::clone(&paths), t);
            assert_eq!(bytes, bytes_w);
            assert_eq!(xor_c, xor_w);
            if !first { print!(","); }
            first = false;
            print!(
                "{{\"threads\":{},\"evicted\":{},\"total_bytes\":{},\"cold_s\":{:.4},\"warm_s\":{:.4},\"xor_prefix\":\"{:02x}{:02x}{:02x}{:02x}\"}}",
                t, evicted, bytes, cold_s, warm_s, xor_c[0], xor_c[1], xor_c[2], xor_c[3]
            );
        } else {
            let (warm_s, bytes, xor_w) = run_hash_pass(Arc::clone(&paths), t);
            if !first { print!(","); }
            first = false;
            print!(
                "{{\"threads\":{},\"total_bytes\":{},\"warm_s\":{:.4},\"xor_prefix\":\"{:02x}{:02x}{:02x}{:02x}\"}}",
                t, bytes, warm_s, xor_w[0], xor_w[1], xor_w[2], xor_w[3]
            );
        }
    }
    println!("]}}");
}
