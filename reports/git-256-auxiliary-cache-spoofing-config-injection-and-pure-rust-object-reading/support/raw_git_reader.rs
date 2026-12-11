//! Minimal zero-dependency pure-Rust raw Git object & packfile v2 reader.
//!
//! Compile standalone (zero external crates, zero `unsafe`):
//!   rustc --edition 2021 -O raw_git_reader.rs -o raw_git_reader
//!
//! Run against any bare or non-bare `.git` directory:
//!   ./raw_git_reader /path/to/repo.git <40-hex-commit-oid>
//!
//! Security properties:
//! - Ignores `.idx`, `multi-pack-index`, `commit-graph`, `.bitmap`, `.git/config`,
//!   `.gitattributes`, `refs/replace/*`, `info/grafts`, `shallow`, and `alternates`.
//! - Verifies packfile v2 trailing SHA-1 checksum and Adler-32 of every zlib stream.
//! - Re-hashes EVERY object (loose and packed, including `OBJ_OFS_DELTA` and
//!   `OBJ_REF_DELTA` reconstructions) from its decompressed bytes and fails closed
//!   on any hash-path mismatch or corruption.
//! - Strictly validates every traversed Git tree (canonical sorting, no duplicate
//!   entry names, no `.git`/`..`/`.`/`/` entries, canonical file modes only).
//! - Computes a canonical SHA-256 tree digest over `(mode, path, blob_bytes)`
//!   independent of Git's SHA-1 tree OID.

use std::collections::{HashMap, VecDeque};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

// ============================ SHA-1 (FIPS 180-4) ============================

#[derive(Clone)]
struct Sha1 {
    h: [u32; 5],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Sha1 {
    fn new() -> Self {
        Self {
            h: [0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0],
            buf: [0u8; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    #[inline(always)]
    fn compress(h: &mut [u32; 5], block: &[u8; 64]) {
        let mut w = [0u32; 80];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..80 {
            w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        }
        let [mut a, mut b, mut c, mut d, mut e] = *h;
        for (i, &wi) in w.iter().enumerate() {
            let (f, k) = match i {
                0..=19 => ((b & c) | ((!b) & d), 0x5A827999u32),
                20..=39 => (b ^ c ^ d, 0x6ED9EBA1u32),
                40..=59 => ((b & c) | (b & d) | (c & d), 0x8F1BBCDCu32),
                _ => (b ^ c ^ d, 0xCA62C1D6u32),
            };
            let t = a
                .rotate_left(5)
                .wrapping_add(f)
                .wrapping_add(e)
                .wrapping_add(k)
                .wrapping_add(wi);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = t;
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_len += data.len() as u64;
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                Self::compress(&mut self.h, &block);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let block: &[u8; 64] = data[..64].try_into().unwrap();
            Self::compress(&mut self.h, block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    fn finalize(mut self) -> [u8; 20] {
        let bit_len = self.total_len * 8;
        self.buf[self.buf_len] = 0x80;
        self.buf_len += 1;
        if self.buf_len > 56 {
            self.buf[self.buf_len..64].fill(0);
            let block = self.buf;
            Self::compress(&mut self.h, &block);
            self.buf_len = 0;
        }
        self.buf[self.buf_len..56].fill(0);
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        Self::compress(&mut self.h, &block);
        let mut out = [0u8; 20];
        for (i, &w) in self.h.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&w.to_be_bytes());
        }
        out
    }

    fn digest(data: &[u8]) -> [u8; 20] {
        let mut s = Self::new();
        s.update(data);
        s.finalize()
    }
}

// ============================ SHA-256 (FIPS 180-4) ============================

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

#[derive(Clone)]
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
    fn compress(h: &mut [u32; 8], block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = *h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    fn update(&mut self, mut data: &[u8]) {
        self.total_len += data.len() as u64;
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                Self::compress(&mut self.h, &block);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let block: &[u8; 64] = data[..64].try_into().unwrap();
            Self::compress(&mut self.h, block);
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
            self.buf[self.buf_len..64].fill(0);
            let block = self.buf;
            Self::compress(&mut self.h, &block);
            self.buf_len = 0;
        }
        self.buf[self.buf_len..56].fill(0);
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        Self::compress(&mut self.h, &block);
        let mut out = [0u8; 32];
        for (i, &w) in self.h.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&w.to_be_bytes());
        }
        out
    }
}

// ============================ Zlib / DEFLATE (RFC 1950 / 1951) ============================

struct BitReader<'a> {
    data: &'a [u8],
    pos: usize,
    bit_buf: u64,
    bit_cnt: u32,
}

impl<'a> BitReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0, bit_buf: 0, bit_cnt: 0 }
    }

    #[inline(always)]
    fn refill(&mut self) {
        while self.bit_cnt <= 56 && self.pos < self.data.len() {
            self.bit_buf |= (self.data[self.pos] as u64) << self.bit_cnt;
            self.bit_cnt += 8;
            self.pos += 1;
        }
    }

    #[inline(always)]
    fn read_bits(&mut self, n: u32) -> Result<u32, String> {
        if self.bit_cnt < n {
            self.refill();
            if self.bit_cnt < n {
                return Err("unexpected EOF in deflate stream".into());
            }
        }
        let val = (self.bit_buf & ((1u64 << n) - 1)) as u32;
        self.bit_buf >>= n;
        self.bit_cnt -= n;
        Ok(val)
    }

    #[inline(always)]
    fn peek_bits(&mut self, n: u32) -> u32 {
        if self.bit_cnt < n {
            self.refill();
        }
        (self.bit_buf & ((1u64 << n) - 1)) as u32
    }

    #[inline(always)]
    fn consume(&mut self, n: u32) {
        self.bit_buf >>= n;
        self.bit_cnt -= n;
    }

    fn align_byte(&mut self) {
        let drop = self.bit_cnt & 7;
        self.bit_buf >>= drop;
        self.bit_cnt -= drop;
    }

    fn byte_pos(&self) -> usize {
        self.pos - (self.bit_cnt / 8) as usize
    }

    fn read_aligned_bytes(&mut self, n: usize) -> Result<&'a [u8], String> {
        self.align_byte();
        let p = self.byte_pos();
        if p + n > self.data.len() {
            return Err("unexpected EOF reading aligned bytes".into());
        }
        self.pos = p + n;
        self.bit_buf = 0;
        self.bit_cnt = 0;
        Ok(&self.data[p..p + n])
    }
}

const FAST_BITS: u32 = 9;
const FAST_MASK: usize = (1 << FAST_BITS) - 1;

struct HuffTable {
    fast: [u16; 1 << FAST_BITS],
    count: [u16; 16],
    first_code: [u32; 16],
    first_sym: [u16; 16],
    syms: Vec<u16>,
    max_bits: u32,
}

fn reverse_bits(mut v: u32, len: u32) -> u32 {
    let mut r = 0u32;
    for _ in 0..len {
        r = (r << 1) | (v & 1);
        v >>= 1;
    }
    r
}

impl HuffTable {
    fn build(lengths: &[u8]) -> Result<Self, String> {
        let mut count = [0u16; 16];
        let mut max_bits = 0u32;
        for &l in lengths {
            if l > 15 {
                return Err("huffman length > 15".into());
            }
            if l > 0 {
                count[l as usize] += 1;
                max_bits = max_bits.max(l as u32);
            }
        }
        let mut first_code = [0u32; 16];
        let mut first_sym = [0u16; 16];
        let mut code = 0u32;
        let mut sym_off = 0u16;
        for bits in 1..=15 {
            first_code[bits] = code;
            first_sym[bits] = sym_off;
            code = (code + count[bits] as u32) << 1;
            sym_off += count[bits];
        }
        let mut syms = vec![0u16; sym_off as usize];
        let mut next_sym = first_sym;
        let mut next_code = first_code;
        let mut fast = [0u16; 1 << FAST_BITS];
        for (sym, &l) in lengths.iter().enumerate() {
            if l == 0 {
                continue;
            }
            let lu = l as usize;
            syms[next_sym[lu] as usize] = sym as u16;
            next_sym[lu] += 1;
            let c = next_code[lu];
            next_code[lu] += 1;
            if (l as u32) <= FAST_BITS {
                let rev = reverse_bits(c, l as u32) as usize;
                let step = 1usize << l;
                let entry = ((l as u16) << 10) | (sym as u16);
                let mut idx = rev;
                while idx <= FAST_MASK {
                    fast[idx] = entry;
                    idx += step;
                }
            }
        }
        Ok(Self { fast, count, first_code, first_sym, syms, max_bits })
    }

    #[inline(always)]
    fn decode(&self, br: &mut BitReader) -> Result<u16, String> {
        let peek = br.peek_bits(FAST_BITS) as usize;
        let entry = self.fast[peek];
        if entry != 0 {
            let len = (entry >> 10) as u32;
            if br.bit_cnt < len {
                return Err("truncated huffman code".into());
            }
            br.consume(len);
            return Ok(entry & 0x3FF);
        }
        let mut code = 0u32;
        for bits in 1..=self.max_bits as usize {
            code = (code << 1) | br.read_bits(1)?;
            let cnt = self.count[bits] as u32;
            let fc = self.first_code[bits];
            if code >= fc && code - fc < cnt {
                return Ok(self.syms[self.first_sym[bits] as usize + (code - fc) as usize]);
            }
        }
        Err("invalid huffman code".into())
    }
}

fn adler32(data: &[u8]) -> u32 {
    const MOD: u32 = 65521;
    let mut s1 = 1u32;
    let mut s2 = 0u32;
    for chunk in data.chunks(5552) {
        for &b in chunk {
            s1 += b as u32;
            s2 += s1;
        }
        s1 %= MOD;
        s2 %= MOD;
    }
    (s2 << 16) | s1
}

fn zlib_decompress(input: &[u8], expected_hint: usize) -> Result<(Vec<u8>, usize), String> {
    if input.len() < 6 {
        return Err("zlib stream too short".into());
    }
    let cmf = input[0];
    let flg = input[1];
    if (cmf & 0x0F) != 8 || (((cmf as u16) << 8 | flg as u16) % 31) != 0 {
        return Err("invalid zlib header".into());
    }
    if (flg & 0x20) != 0 {
        return Err("zlib preset dictionary unsupported".into());
    }

    const LEN_BASE: [u16; 29] = [
        3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
        35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258,
    ];
    const LEN_EXTRA: [u8; 29] = [
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
        3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
    ];
    const DIST_BASE: [u16; 30] = [
        1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
        257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
    ];
    const DIST_EXTRA: [u8; 30] = [
        0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
        7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13,
    ];
    const CL_ORDER: [usize; 19] = [
        16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
    ];

    let mut br = BitReader::new(&input[2..]);
    let mut out = Vec::with_capacity(expected_hint.min(16 * 1024 * 1024));

    loop {
        let bfinal = br.read_bits(1)?;
        let btype = br.read_bits(2)?;
        match btype {
            0 => {
                let hdr = br.read_aligned_bytes(4)?;
                let len = u16::from_le_bytes([hdr[0], hdr[1]]);
                let nlen = u16::from_le_bytes([hdr[2], hdr[3]]);
                if len != !nlen {
                    return Err("invalid stored deflate block length".into());
                }
                out.extend_from_slice(br.read_aligned_bytes(len as usize)?);
            }
            1 | 2 => {
                let (lit_table, dist_table) = if btype == 1 {
                    let mut ll = [0u8; 288];
                    ll[0..144].fill(8);
                    ll[144..256].fill(9);
                    ll[256..280].fill(7);
                    ll[280..288].fill(8);
                    let dl = [5u8; 32];
                    (HuffTable::build(&ll)?, HuffTable::build(&dl)?)
                } else {
                    let hlit = br.read_bits(5)? as usize + 257;
                    let hdist = br.read_bits(5)? as usize + 1;
                    let hclen = br.read_bits(4)? as usize + 4;
                    let mut cl_lens = [0u8; 19];
                    for i in 0..hclen {
                        cl_lens[CL_ORDER[i]] = br.read_bits(3)? as u8;
                    }
                    let cl_table = HuffTable::build(&cl_lens)?;
                    let total = hlit + hdist;
                    let mut lens = Vec::with_capacity(total);
                    while lens.len() < total {
                        let s = cl_table.decode(&mut br)?;
                        match s {
                            0..=15 => lens.push(s as u8),
                            16 => {
                                let prev = *lens.last().ok_or("repeat with no previous length")?;
                                let rep = br.read_bits(2)? as usize + 3;
                                lens.extend(std::iter::repeat_n(prev, rep));
                            }
                            17 => {
                                let rep = br.read_bits(3)? as usize + 3;
                                lens.extend(std::iter::repeat_n(0u8, rep));
                            }
                            18 => {
                                let rep = br.read_bits(7)? as usize + 11;
                                lens.extend(std::iter::repeat_n(0u8, rep));
                            }
                            _ => return Err("invalid code-length symbol".into()),
                        }
                    }
                    if lens.len() != total {
                        return Err("code-length table overflow".into());
                    }
                    (HuffTable::build(&lens[..hlit])?, HuffTable::build(&lens[hlit..])?)
                };

                loop {
                    let sym = lit_table.decode(&mut br)?;
                    if sym < 256 {
                        out.push(sym as u8);
                    } else if sym == 256 {
                        break;
                    } else {
                        let li = (sym - 257) as usize;
                        if li >= 29 {
                            return Err("invalid length symbol".into());
                        }
                        let length = LEN_BASE[li] as usize
                            + br.read_bits(LEN_EXTRA[li] as u32)? as usize;
                        let di = dist_table.decode(&mut br)? as usize;
                        if di >= 30 {
                            return Err("invalid distance symbol".into());
                        }
                        let dist = DIST_BASE[di] as usize
                            + br.read_bits(DIST_EXTRA[di] as u32)? as usize;
                        if dist == 0 || dist > out.len() {
                            return Err("deflate distance before output start".into());
                        }
                        let start = out.len() - dist;
                        if dist >= length {
                            out.extend_from_within(start..start + length);
                        } else {
                            for i in 0..length {
                                let b = out[start + (i % dist)];
                                out.push(b);
                            }
                        }
                    }
                }
            }
            _ => return Err("reserved deflate block type 3".into()),
        }
        if bfinal == 1 {
            break;
        }
    }

    let adler_bytes = br.read_aligned_bytes(4)?;
    let expected_adler = u32::from_be_bytes([
        adler_bytes[0],
        adler_bytes[1],
        adler_bytes[2],
        adler_bytes[3],
    ]);
    let actual_adler = adler32(&out);
    if actual_adler != expected_adler {
        return Err(format!(
            "zlib adler32 mismatch: expected {:08x}, got {:08x}",
            expected_adler, actual_adler
        ));
    }
    Ok((out, 2 + br.byte_pos()))
}

// ============================ Git Objects & Packfile v2 ============================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ObjKind {
    Commit,
    Tree,
    Blob,
    Tag,
}

impl ObjKind {
    fn as_str(self) -> &'static str {
        match self {
            ObjKind::Commit => "commit",
            ObjKind::Tree => "tree",
            ObjKind::Blob => "blob",
            ObjKind::Tag => "tag",
        }
    }
}

type Oid = [u8; 20];

fn hex_encode(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0xF) as usize] as char);
    }
    s
}

fn hex_decode_20(s: &str) -> Result<Oid, String> {
    let b = s.trim().as_bytes();
    if b.len() != 40 {
        return Err(format!("expected 40 hex chars, got {}", b.len()));
    }
    let mut out = [0u8; 20];
    for i in 0..20 {
        let hi = (b[i * 2] as char).to_digit(16).ok_or("bad hex")?;
        let lo = (b[i * 2 + 1] as char).to_digit(16).ok_or("bad hex")?;
        out[i] = ((hi << 4) | lo) as u8;
    }
    Ok(out)
}

fn git_object_sha1(kind: ObjKind, payload: &[u8]) -> Oid {
    let hdr = format!("{} {}\0", kind.as_str(), payload.len());
    let mut s = Sha1::new();
    s.update(hdr.as_bytes());
    s.update(payload);
    s.finalize()
}

fn read_delta_varint(data: &[u8], pos: &mut usize) -> Result<usize, String> {
    let mut val = 0usize;
    let mut shift = 0u32;
    loop {
        if *pos >= data.len() {
            return Err("truncated delta varint".into());
        }
        let b = data[*pos];
        *pos += 1;
        val |= ((b & 0x7F) as usize) << shift;
        if (b & 0x80) == 0 {
            return Ok(val);
        }
        shift += 7;
        if shift >= 63 {
            return Err("delta varint overflow".into());
        }
    }
}

fn apply_git_delta(base: &[u8], delta: &[u8]) -> Result<Vec<u8>, String> {
    let mut pos = 0;
    let src_len = read_delta_varint(delta, &mut pos)?;
    let dst_len = read_delta_varint(delta, &mut pos)?;
    if src_len != base.len() {
        return Err(format!("delta base len mismatch: expected {}, got {}", src_len, base.len()));
    }
    let mut out = Vec::with_capacity(dst_len);
    while pos < delta.len() {
        let cmd = delta[pos];
        pos += 1;
        if (cmd & 0x80) != 0 {
            let mut cp_off = 0usize;
            let mut cp_len = 0usize;
            if (cmd & 0x01) != 0 { cp_off |= delta[pos] as usize; pos += 1; }
            if (cmd & 0x02) != 0 { cp_off |= (delta[pos] as usize) << 8; pos += 1; }
            if (cmd & 0x04) != 0 { cp_off |= (delta[pos] as usize) << 16; pos += 1; }
            if (cmd & 0x08) != 0 { cp_off |= (delta[pos] as usize) << 24; pos += 1; }
            if (cmd & 0x10) != 0 { cp_len |= delta[pos] as usize; pos += 1; }
            if (cmd & 0x20) != 0 { cp_len |= (delta[pos] as usize) << 8; pos += 1; }
            if (cmd & 0x40) != 0 { cp_len |= (delta[pos] as usize) << 16; pos += 1; }
            if cp_len == 0 {
                cp_len = 0x10000;
            }
            if cp_off + cp_len > base.len() {
                return Err("delta copy out of base bounds".into());
            }
            out.extend_from_slice(&base[cp_off..cp_off + cp_len]);
        } else if cmd != 0 {
            let len = cmd as usize;
            if pos + len > delta.len() {
                return Err("delta literal out of bounds".into());
            }
            out.extend_from_slice(&delta[pos..pos + len]);
            pos += len;
        } else {
            return Err("reserved delta opcode 0".into());
        }
    }
    if out.len() != dst_len {
        return Err(format!("delta dst len mismatch: expected {}, got {}", dst_len, out.len()));
    }
    Ok(out)
}

#[derive(Clone)]
enum PackEntryKind {
    Base(ObjKind),
    OfsDelta(usize),
    RefDelta(Oid),
}

#[derive(Clone)]
struct PackEntryMeta {
    raw_kind: PackEntryKind,
    z_start: usize,
    unpacked_len: usize,
}

struct ObjectCache {
    map: HashMap<(usize, usize), (ObjKind, Vec<u8>)>,
    order: VecDeque<(usize, usize)>,
    bytes: usize,
    max_bytes: usize,
}

impl ObjectCache {
    fn new(max_bytes: usize) -> Self {
        Self { map: HashMap::new(), order: VecDeque::new(), bytes: 0, max_bytes }
    }

    fn get(&self, key: (usize, usize)) -> Option<&(ObjKind, Vec<u8>)> {
        self.map.get(&key)
    }

    fn insert(&mut self, key: (usize, usize), val: (ObjKind, Vec<u8>)) {
        if val.1.len() > self.max_bytes / 2 || self.map.contains_key(&key) {
            return;
        }
        let sz = val.1.len();
        while self.bytes + sz > self.max_bytes {
            if let Some(old_k) = self.order.pop_front() {
                if let Some((_, old_v)) = self.map.remove(&old_k) {
                    self.bytes -= old_v.len();
                }
            } else {
                break;
            }
        }
        self.bytes += sz;
        self.map.insert(key, val);
        self.order.push_back(key);
    }
}

struct RawGitStore {
    packs: Vec<Vec<u8>>,
    by_offset: Vec<HashMap<usize, PackEntryMeta>>,
    oid_to_pack: HashMap<Oid, (usize, usize)>,
    loose_objects: HashMap<Oid, (ObjKind, Vec<u8>)>,
    cache: ObjectCache,
    verified_pack_objects: usize,
    verified_loose_objects: usize,
    total_delta_objects: usize,
}

impl RawGitStore {
    fn open_and_verify(git_dir: &Path) -> Result<Self, String> {
        let mut store = Self {
            packs: Vec::new(),
            by_offset: Vec::new(),
            oid_to_pack: HashMap::new(),
            loose_objects: HashMap::new(),
            cache: ObjectCache::new(128 * 1024 * 1024),
            verified_pack_objects: 0,
            verified_loose_objects: 0,
            total_delta_objects: 0,
        };

        let obj_dir = git_dir.join("objects");
        if obj_dir.is_dir() {
            for entry in fs::read_dir(&obj_dir).map_err(|e| e.to_string())? {
                let entry = entry.map_err(|e| e.to_string())?;
                let name = entry.file_name();
                let ns = name.to_string_lossy();
                if ns.len() == 2 && ns.bytes().all(|b| b.is_ascii_hexdigit()) && entry.path().is_dir() {
                    for sub in fs::read_dir(entry.path()).map_err(|e| e.to_string())? {
                        let sub = sub.map_err(|e| e.to_string())?;
                        let sn = sub.file_name();
                        let sns = sn.to_string_lossy();
                        if sns.len() != 38 || !sns.bytes().all(|b| b.is_ascii_hexdigit()) {
                            continue;
                        }
                        let expected_oid = hex_decode_20(&format!("{}{}", ns, sns))?;
                        let comp = fs::read(sub.path()).map_err(|e| e.to_string())?;
                        let (raw, consumed) = zlib_decompress(&comp, 4096)?;
                        if consumed != comp.len() {
                            return Err(format!("trailing bytes in loose object {}{}", ns, sns));
                        }
                        let actual_oid = Sha1::digest(&raw);
                        if actual_oid != expected_oid {
                            return Err(format!(
                                "loose object hash-path mismatch: path {}{} hashes to {}",
                                ns, sns, hex_encode(&actual_oid)
                            ));
                        }
                        let nul = raw.iter().position(|&b| b == 0).ok_or("missing NUL in loose header")?;
                        let hdr = std::str::from_utf8(&raw[..nul]).map_err(|_| "bad loose header utf8")?;
                        let (ty_s, len_s) = hdr.split_once(' ').ok_or("malformed loose header")?;
                        let kind = match ty_s {
                            "commit" => ObjKind::Commit,
                            "tree" => ObjKind::Tree,
                            "blob" => ObjKind::Blob,
                            "tag" => ObjKind::Tag,
                            _ => return Err(format!("unknown loose object type {}", ty_s)),
                        };
                        let declared_len: usize = len_s.parse().map_err(|_| "bad loose len")?;
                        let payload = raw[nul + 1..].to_vec();
                        if payload.len() != declared_len {
                            return Err("loose object length mismatch".into());
                        }
                        store.loose_objects.insert(expected_oid, (kind, payload));
                        store.verified_loose_objects += 1;
                    }
                }
            }
        }

        let pack_dir = obj_dir.join("pack");
        let mut pack_paths: Vec<PathBuf> = Vec::new();
        if pack_dir.is_dir() {
            for entry in fs::read_dir(&pack_dir).map_err(|e| e.to_string())? {
                let p = entry.map_err(|e| e.to_string())?.path();
                if p.extension().and_then(|s| s.to_str()) == Some("pack") {
                    pack_paths.push(p);
                }
            }
        }
        pack_paths.sort();

        for path in pack_paths {
            let bytes = fs::read(&path).map_err(|e| format!("read {:?}: {}", path, e))?;
            store.load_and_verify_pack(bytes)?;
        }
        Ok(store)
    }

    fn load_and_verify_pack(&mut self, pack: Vec<u8>) -> Result<(), String> {
        if pack.len() < 32 || &pack[0..4] != b"PACK" {
            return Err("invalid pack header".into());
        }
        let ver = u32::from_be_bytes(pack[4..8].try_into().unwrap());
        if ver != 2 {
            return Err(format!("unsupported pack version {}", ver));
        }
        let obj_count = u32::from_be_bytes(pack[8..12].try_into().unwrap()) as usize;

        let expected_tail = &pack[pack.len() - 20..];
        let actual_tail = Sha1::digest(&pack[..pack.len() - 20]);
        if actual_tail != expected_tail {
            return Err("packfile trailing SHA-1 checksum mismatch".into());
        }

        let pack_idx = self.packs.len();
        self.packs.push(pack);
        self.by_offset.push(HashMap::with_capacity(obj_count));

        let mut pos = 12usize;
        let data_end = self.packs[pack_idx].len() - 20;
        let mut unresolved_ref_deltas: Vec<(usize, Oid, usize, usize)> = Vec::new();

        for _ in 0..obj_count {
            let obj_off = pos;
            let pack_ref = &self.packs[pack_idx];
            if pos >= data_end {
                return Err("pack truncated before object count reached".into());
            }
            let first = pack_ref[pos];
            pos += 1;
            let type_code = (first >> 4) & 0x07;
            let mut size = (first & 0x0F) as usize;
            let mut shift = 4u32;
            let mut cont = (first & 0x80) != 0;
            while cont {
                let b = pack_ref[pos];
                pos += 1;
                size |= ((b & 0x7F) as usize) << shift;
                shift += 7;
                cont = (b & 0x80) != 0;
            }

            let raw_kind = match type_code {
                1 => PackEntryKind::Base(ObjKind::Commit),
                2 => PackEntryKind::Base(ObjKind::Tree),
                3 => PackEntryKind::Base(ObjKind::Blob),
                4 => PackEntryKind::Base(ObjKind::Tag),
                6 => {
                    let mut b = pack_ref[pos];
                    pos += 1;
                    let mut back = (b & 0x7F) as usize;
                    while (b & 0x80) != 0 {
                        b = pack_ref[pos];
                        pos += 1;
                        back = ((back + 1) << 7) | (b & 0x7F) as usize;
                    }
                    if back > obj_off {
                        return Err("OFS_DELTA negative offset out of bounds".into());
                    }
                    PackEntryKind::OfsDelta(obj_off - back)
                }
                7 => {
                    if pos + 20 > data_end {
                        return Err("REF_DELTA truncated base oid".into());
                    }
                    let base_oid: Oid = pack_ref[pos..pos + 20].try_into().unwrap();
                    pos += 20;
                    PackEntryKind::RefDelta(base_oid)
                }
                _ => return Err(format!("invalid pack object type {}", type_code)),
            };

            let z_start = pos;
            let (inflated, consumed) = zlib_decompress(&self.packs[pack_idx][z_start..data_end], size)?;
            if inflated.len() != size {
                return Err(format!(
                    "pack object at {} inflated len {} != header len {}",
                    obj_off, inflated.len(), size
                ));
            }
            pos = z_start + consumed;

            match raw_kind {
                PackEntryKind::Base(kind) => {
                    let oid = git_object_sha1(kind, &inflated);
                    self.by_offset[pack_idx].insert(obj_off, PackEntryMeta { raw_kind, z_start, unpacked_len: size });
                    self.oid_to_pack.insert(oid, (pack_idx, obj_off));
                    self.cache.insert((pack_idx, obj_off), (kind, inflated));
                    self.verified_pack_objects += 1;
                }
                PackEntryKind::OfsDelta(base_off) => {
                    self.total_delta_objects += 1;
                    let (base_kind, base_bytes) = self.read_by_offset(pack_idx, base_off)?;
                    let full = apply_git_delta(&base_bytes, &inflated)?;
                    let oid = git_object_sha1(base_kind, &full);
                    self.by_offset[pack_idx].insert(obj_off, PackEntryMeta { raw_kind, z_start, unpacked_len: size });
                    self.oid_to_pack.insert(oid, (pack_idx, obj_off));
                    self.cache.insert((pack_idx, obj_off), (base_kind, full));
                    self.verified_pack_objects += 1;
                }
                PackEntryKind::RefDelta(base_oid) => {
                    self.total_delta_objects += 1;
                    if let Ok((base_kind, base_bytes)) = self.read_object(&base_oid) {
                        let full = apply_git_delta(&base_bytes, &inflated)?;
                        let oid = git_object_sha1(base_kind, &full);
                        self.by_offset[pack_idx].insert(obj_off, PackEntryMeta { raw_kind, z_start, unpacked_len: size });
                        self.oid_to_pack.insert(oid, (pack_idx, obj_off));
                        self.cache.insert((pack_idx, obj_off), (base_kind, full));
                        self.verified_pack_objects += 1;
                    } else {
                        unresolved_ref_deltas.push((obj_off, base_oid, z_start, size));
                    }
                }
            }
        }

        if pos != data_end {
            return Err(format!("trailing bytes in packfile: pos={} != data_end={}", pos, data_end));
        }

        while !unresolved_ref_deltas.is_empty() {
            let mut next = Vec::new();
            let mut progress = false;
            for (obj_off, base_oid, z_start, size) in unresolved_ref_deltas {
                if let Ok((base_kind, base_bytes)) = self.read_object(&base_oid) {
                    let (delta, _) = zlib_decompress(&self.packs[pack_idx][z_start..data_end], size)?;
                    let full = apply_git_delta(&base_bytes, &delta)?;
                    let oid = git_object_sha1(base_kind, &full);
                    self.by_offset[pack_idx].insert(obj_off, PackEntryMeta {
                        raw_kind: PackEntryKind::RefDelta(base_oid),
                        z_start,
                        unpacked_len: size,
                    });
                    self.oid_to_pack.insert(oid, (pack_idx, obj_off));
                    self.cache.insert((pack_idx, obj_off), (base_kind, full));
                    self.verified_pack_objects += 1;
                    progress = true;
                } else {
                    next.push((obj_off, base_oid, z_start, size));
                }
            }
            if !progress {
                return Err(format!("{} unresolved REF_DELTA objects", next.len()));
            }
            unresolved_ref_deltas = next;
        }
        Ok(())
    }

    fn read_by_offset(&mut self, pack_idx: usize, offset: usize) -> Result<(ObjKind, Vec<u8>), String> {
        if let Some(hit) = self.cache.get((pack_idx, offset)) {
            return Ok(hit.clone());
        }
        let meta = self.by_offset[pack_idx]
            .get(&offset)
            .ok_or_else(|| format!("missing pack entry at offset {}", offset))?
            .clone();
        let data_end = self.packs[pack_idx].len() - 20;
        let (inflated, _) = zlib_decompress(&self.packs[pack_idx][meta.z_start..data_end], meta.unpacked_len)?;
        let res = match meta.raw_kind {
            PackEntryKind::Base(kind) => (kind, inflated),
            PackEntryKind::OfsDelta(base_off) => {
                let (bk, bb) = self.read_by_offset(pack_idx, base_off)?;
                (bk, apply_git_delta(&bb, &inflated)?)
            }
            PackEntryKind::RefDelta(base_oid) => {
                let (bk, bb) = self.read_object(&base_oid)?;
                (bk, apply_git_delta(&bb, &inflated)?)
            }
        };
        self.cache.insert((pack_idx, offset), res.clone());
        Ok(res)
    }

    fn read_object(&mut self, oid: &Oid) -> Result<(ObjKind, Vec<u8>), String> {
        if let Some(v) = self.loose_objects.get(oid) {
            return Ok(v.clone());
        }
        if let Some(&(pidx, off)) = self.oid_to_pack.get(oid) {
            let (k, b) = self.read_by_offset(pidx, off)?;
            if &git_object_sha1(k, &b) != oid {
                return Err(format!("hash mismatch re-reading {}", hex_encode(oid)));
            }
            return Ok((k, b));
        }
        Err(format!("object not found: {}", hex_encode(oid)))
    }
}

// ============================ Strict Tree Walk & Canonical SHA-256 ============================

fn git_tree_sort_key(name: &[u8], is_dir: bool) -> Vec<u8> {
    let mut k = Vec::with_capacity(name.len() + 1);
    k.extend_from_slice(name);
    if is_dir {
        k.push(b'/');
    }
    k
}

fn parse_commit_tree_oid(commit_bytes: &[u8]) -> Result<Oid, String> {
    let s = std::str::from_utf8(commit_bytes).map_err(|_| "commit not utf8")?;
    let first = s.lines().next().ok_or("empty commit")?;
    let hex = first.strip_prefix("tree ").ok_or("commit missing tree header")?;
    hex_decode_20(hex)
}

fn hash_tree_canonical_sha256(
    store: &mut RawGitStore,
    tree_oid: &Oid,
    prefix: &str,
    hasher: &mut Sha256,
    file_count: &mut usize,
    total_blob_bytes: &mut u64,
) -> Result<(), String> {
    let (kind, data) = store.read_object(tree_oid)?;
    if kind != ObjKind::Tree {
        return Err(format!("expected tree for {}, got {:?}", hex_encode(tree_oid), kind));
    }
    let mut pos = 0usize;
    let mut prev_sort_key: Option<Vec<u8>> = None;
    let mut prev_name: Option<Vec<u8>> = None;

    while pos < data.len() {
        let sp = data[pos..].iter().position(|&b| b == b' ').ok_or("malformed tree mode")?;
        let mode = std::str::from_utf8(&data[pos..pos + sp]).map_err(|_| "bad mode utf8")?;
        if !matches!(mode, "40000" | "100644" | "100755" | "120000" | "160000") {
            return Err(format!("non-canonical tree mode: {}", mode));
        }
        pos += sp + 1;

        let nul = data[pos..].iter().position(|&b| b == 0).ok_or("malformed tree name")?;
        let name = &data[pos..pos + nul];
        if name.is_empty() || name == b"." || name == b".." || name.eq_ignore_ascii_case(b".git") || name.contains(&b'/') {
            return Err(format!("forbidden tree entry name: {:?}", String::from_utf8_lossy(name)));
        }
        pos += nul + 1;
        if pos + 20 > data.len() {
            return Err("truncated tree entry oid".into());
        }
        let child_oid: Oid = data[pos..pos + 20].try_into().unwrap();
        pos += 20;

        let is_dir = mode == "40000";
        let sk = git_tree_sort_key(name, is_dir);
        if let Some(ref pn) = prev_name {
            if pn.as_slice() == name {
                return Err(format!("duplicate tree entry: {}", String::from_utf8_lossy(name)));
            }
        }
        if let Some(ref psk) = prev_sort_key {
            if sk <= *psk {
                return Err(format!("unsorted tree entry: {}", String::from_utf8_lossy(name)));
            }
        }
        prev_name = Some(name.to_vec());
        prev_sort_key = Some(sk);

        let name_str = std::str::from_utf8(name).map_err(|_| "non-utf8 path")?;
        let full_path = if prefix.is_empty() {
            name_str.to_string()
        } else {
            format!("{}/{}", prefix, name_str)
        };

        if is_dir {
            hash_tree_canonical_sha256(store, &child_oid, &full_path, hasher, file_count, total_blob_bytes)?;
        } else if mode == "160000" {
            hasher.update(format!("160000 {}\0{}\0", full_path, hex_encode(&child_oid)).as_bytes());
            *file_count += 1;
        } else {
            let (bk, blob) = store.read_object(&child_oid)?;
            if bk != ObjKind::Blob {
                return Err(format!("expected blob at {}, got {:?}", full_path, bk));
            }
            let norm_mode = if mode == "100755" || mode == "120000" { mode } else { "100644" };
            hasher.update(format!("{} {}\0{}\0", norm_mode, full_path, blob.len()).as_bytes());
            hasher.update(&blob);
            *file_count += 1;
            *total_blob_bytes += blob.len() as u64;
        }
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage: {} <git_dir> <commit_oid_hex>", args[0]);
        std::process::exit(2);
    }
    let git_dir = PathBuf::from(&args[1]);
    let commit_oid = hex_decode_20(&args[2]).unwrap_or_else(|e| {
        eprintln!("ERROR: invalid commit oid: {}", e);
        std::process::exit(2);
    });

    let t0 = Instant::now();
    let mut store = RawGitStore::open_and_verify(&git_dir).unwrap_or_else(|e| {
        eprintln!("VERIFY_ERROR: {}", e);
        std::process::exit(1);
    });
    let t_verify = t0.elapsed();

    let (ck, cbytes) = store.read_object(&commit_oid).unwrap_or_else(|e| {
        eprintln!("READ_COMMIT_ERROR: {}", e);
        std::process::exit(1);
    });
    if ck != ObjKind::Commit {
        eprintln!("READ_COMMIT_ERROR: target is not a commit");
        std::process::exit(1);
    }
    let tree_oid = parse_commit_tree_oid(&cbytes).unwrap_or_else(|e| {
        eprintln!("PARSE_COMMIT_ERROR: {}", e);
        std::process::exit(1);
    });

    let t1 = Instant::now();
    let mut hasher = Sha256::new();
    let mut file_count = 0usize;
    let mut total_blob_bytes = 0u64;
    hash_tree_canonical_sha256(&mut store, &tree_oid, "", &mut hasher, &mut file_count, &mut total_blob_bytes)
        .unwrap_or_else(|e| {
            eprintln!("TREE_ERROR: {}", e);
            std::process::exit(1);
        });
    let digest = hex_encode(&hasher.finalize());
    let t_walk = t1.elapsed();

    println!(
        "{{\"commit\":\"{}\",\"tree\":\"{}\",\"canonical_sha256\":\"{}\",\"files\":{},\"total_blob_bytes\":{},\"verified_pack_objects\":{},\"verified_loose_objects\":{},\"delta_objects\":{},\"verify_ms\":{:.1},\"walk_ms\":{:.1},\"total_ms\":{:.1}}}",
        hex_encode(&commit_oid),
        hex_encode(&tree_oid),
        digest,
        file_count,
        total_blob_bytes,
        store.verified_pack_objects,
        store.verified_loose_objects,
        store.total_delta_objects,
        t_verify.as_secs_f64() * 1000.0,
        t_walk.as_secs_f64() * 1000.0,
        t0.elapsed().as_secs_f64() * 1000.0,
    );
}
