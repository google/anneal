#![forbid(unsafe_code)]
//! Zero-external-dependency, `#![forbid(unsafe_code)]` Rust verifier probe covering:
//! 1. FIPS 180-4 SHA-256
//! 2. FIPS 180-4 SHA-512 (required by RFC 8032 Ed25519)
//! 3. GF(2^255 - 19) + RFC 8032 Ed25519 signature verification (strict canonical +
//!    small-order rejection vs. ZIP-215 cofactored comparison toggle)
//! 4. Strict RFC 4648 Section 3.5 base64 + C2SP `signed-note` (`0x01`) verification
//! 5. Canonical POSIX ustar `.tar` archive reader (rejecting non-regular entries,
//!    absolute paths, and `..` traversal)
//!
//! Verification-only: handles zero secret keys, so constant-time execution is not
//! required for key confidentiality. Compile & run:
//!   rustc --edition=2024 -O support/zero_dep_ed25519_c2sp_tar.rs -o /tmp/ed25519_probe && /tmp/ed25519_probe

// --- SECTION: sha256 ---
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

fn sha256(data: &[u8]) -> [u8; 32] {
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64) * 8;
    let mut padded = data.to_vec();
    padded.push(0x80);
    while padded.len() % 64 != 56 { padded.push(0); }
    padded.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in padded.chunks_exact(64) {
        let mut w = [0u32; 64];
        for i in 0..16 { w[i] = u32::from_be_bytes(chunk[4 * i..4 * i + 4].try_into().unwrap()); }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        for (dst, v) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) { *dst = dst.wrapping_add(v); }
    }
    let mut out = [0u8; 32];
    for (i, v) in h.iter().enumerate() { out[4 * i..4 * i + 4].copy_from_slice(&v.to_be_bytes()); }
    out
}

// --- SECTION: sha512 ---
const SHA512_K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

fn sha512(parts: &[&[u8]]) -> [u8; 64] {
    let mut h: [u64; 8] = [
        0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
        0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
    ];
    let mut buf = Vec::new();
    for p in parts { buf.extend_from_slice(p); }
    let bit_len = (buf.len() as u128) * 8;
    buf.push(0x80);
    while buf.len() % 128 != 112 { buf.push(0); }
    buf.extend_from_slice(&bit_len.to_be_bytes());
    for chunk in buf.chunks_exact(128) {
        let mut w = [0u64; 80];
        for i in 0..16 { w[i] = u64::from_be_bytes(chunk[8 * i..8 * i + 8].try_into().unwrap()); }
        for i in 16..80 {
            let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
            let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..80 {
            let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA512_K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g; g = f; f = e; e = d.wrapping_add(t1);
            d = c; c = b; b = a; a = t1.wrapping_add(t2);
        }
        for (dst, v) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) { *dst = dst.wrapping_add(v); }
    }
    let mut out = [0u8; 64];
    for (i, v) in h.iter().enumerate() { out[8 * i..8 * i + 8].copy_from_slice(&v.to_be_bytes()); }
    out
}

// --- SECTION: ed25519 ---
#[derive(Copy, Clone)]
struct Fe([u64; 5]);
const MASK51: u64 = (1u64 << 51) - 1;
const ZERO: Fe = Fe([0, 0, 0, 0, 0]);
const ONE: Fe = Fe([1, 0, 0, 0, 0]);
const D: Fe = Fe([
    0x34dca135978a3, 0x1a8283b156ebd, 0x5e7a26001c029, 0x739c663a03cbb, 0x52036cee2b6ff,
]);
const SQRT_M1: Fe = Fe([
    0x61b274a0ea0b0, 0x0d5a5fc8f189d, 0x7ef5e9cbd0c60, 0x78595a6804c9e, 0x2b8324804fc1d,
]);
const BX: Fe = Fe([
    0x62d608f25d51a, 0x412a4b4f6592a, 0x75b7171a4b31d, 0x1ff60527118fe, 0x216936d3cd6e5,
]);
const BY: Fe = Fe([
    0x6666666666658, 0x4cccccccccccc, 0x1999999999999, 0x3333333333333, 0x6666666666666,
]);

impl Fe {
    fn reduce(mut l: [u128; 5]) -> Fe {
        for _ in 0..2 {
            let mut c = 0u128;
            for v in &mut l {
                *v += c;
                c = *v >> 51;
                *v &= MASK51 as u128;
            }
            l[0] += c * 19;
        }
        Fe([l[0] as u64, l[1] as u64, l[2] as u64, l[3] as u64, l[4] as u64])
    }
    fn add(self, o: Fe) -> Fe {
        Self::reduce([
            self.0[0] as u128 + o.0[0] as u128,
            self.0[1] as u128 + o.0[1] as u128,
            self.0[2] as u128 + o.0[2] as u128,
            self.0[3] as u128 + o.0[3] as u128,
            self.0[4] as u128 + o.0[4] as u128,
        ])
    }
    fn sub(self, o: Fe) -> Fe {
        const P2: [u128; 5] = [
            ((1u128 << 51) - 19) * 2,
            ((1u128 << 51) - 1) * 2,
            ((1u128 << 51) - 1) * 2,
            ((1u128 << 51) - 1) * 2,
            ((1u128 << 51) - 1) * 2,
        ];
        Self::reduce([
            self.0[0] as u128 + P2[0] - o.0[0] as u128,
            self.0[1] as u128 + P2[1] - o.0[1] as u128,
            self.0[2] as u128 + P2[2] - o.0[2] as u128,
            self.0[3] as u128 + P2[3] - o.0[3] as u128,
            self.0[4] as u128 + P2[4] - o.0[4] as u128,
        ])
    }
    fn neg(self) -> Fe { ZERO.sub(self) }
    fn mul(self, o: Fe) -> Fe {
        let a = self.0.map(|x| x as u128);
        let b = o.0.map(|x| x as u128);
        let mut r = [0u128; 5];
        for i in 0..5 {
            for j in 0..5 {
                let k = i + j;
                if k < 5 { r[k] += a[i] * b[j]; } else { r[k - 5] += 19 * a[i] * b[j]; }
            }
        }
        Self::reduce(r)
    }
    fn sq(self) -> Fe { self.mul(self) }
    fn to_bytes(self) -> [u8; 32] {
        let mut t = Self::reduce(self.0.map(|x| x as u128)).0;
        let q = (t[0] + 19) >> 51;
        let q = (t[1] + q) >> 51;
        let q = (t[2] + q) >> 51;
        let q = (t[3] + q) >> 51;
        let q = (t[4] + q) >> 51;
        if q != 0 {
            let mut c = 19u64;
            for v in &mut t { *v += c; c = *v >> 51; *v &= MASK51; }
        }
        let mut out = [0u8; 32];
        for bit in 0..255 {
            if (t[bit / 51] >> (bit % 51)) & 1 != 0 { out[bit / 8] |= 1 << (bit % 8); }
        }
        out
    }
    fn eq_canon(self, o: Fe) -> bool { self.to_bytes() == o.to_bytes() }
    fn is_zero(self) -> bool { self.to_bytes() == [0u8; 32] }
    fn pow_p58(self) -> Fe {
        let mut e = [0xffu8; 32];
        e[0] = 0x0f;
        e[31] = 0xfd;
        let mut acc = ONE;
        for byte in e {
            for b in (0..8).rev() {
                acc = acc.sq();
                if (byte >> b) & 1 == 1 { acc = acc.mul(self); }
            }
        }
        acc
    }
    fn from_bytes_le(b: &[u8; 32], strict_canonical: bool) -> Option<Fe> {
        let mut raw = *b;
        raw[31] &= 0x7f;
        let mut l = [0u64; 5];
        for bit in 0..255 {
            if (raw[bit / 8] >> (bit % 8)) & 1 != 0 { l[bit / 51] |= 1u64 << (bit % 51); }
        }
        let fe = Fe(l);
        if strict_canonical && fe.to_bytes() != raw { return None; }
        Some(fe)
    }
}

#[derive(Copy, Clone)]
struct Point { x: Fe, y: Fe, z: Fe, t: Fe }

impl Point {
    fn identity() -> Point { Point { x: ZERO, y: ONE, z: ONE, t: ZERO } }
    fn base() -> Point { Point { x: BX, y: BY, z: ONE, t: BX.mul(BY) } }
    fn add(self, o: Point) -> Point {
        let a = self.y.sub(self.x).mul(o.y.sub(o.x));
        let b = self.y.add(self.x).mul(o.y.add(o.x));
        let c = self.t.mul(D.add(D)).mul(o.t);
        let d = self.z.add(self.z).mul(o.z);
        let e = b.sub(a);
        let f = d.sub(c);
        let g = d.add(c);
        let h = b.add(a);
        Point { x: e.mul(f), y: g.mul(h), t: e.mul(h), z: f.mul(g) }
    }
    fn mul_scalar(self, s_le: &[u8; 32]) -> Point {
        let mut acc = Point::identity();
        for i in (0..32).rev() {
            for b in (0..8).rev() {
                acc = acc.add(acc);
                if (s_le[i] >> b) & 1 == 1 { acc = acc.add(self); }
            }
        }
        acc
    }
    fn mul_cofactor(self) -> Point { let p2 = self.add(self); let p4 = p2.add(p2); p4.add(p4) }
    fn eq_proj(self, o: Point) -> bool {
        self.x.mul(o.z).eq_canon(o.x.mul(self.z)) && self.y.mul(o.z).eq_canon(o.y.mul(self.z))
    }
    fn decompress(b: &[u8; 32], strict_rfc8032: bool) -> Option<Point> {
        let sign = (b[31] >> 7) & 1;
        let y = Fe::from_bytes_le(b, strict_rfc8032)?;
        let y2 = y.sq();
        let u = y2.sub(ONE);
        let v = D.mul(y2).add(ONE);
        let v3 = v.sq().mul(v);
        let v7 = v3.sq().mul(v);
        let mut x = u.mul(v3).mul(u.mul(v7).pow_p58());
        let vx2 = v.mul(x.sq());
        if !vx2.eq_canon(u) {
            if vx2.eq_canon(u.neg()) { x = x.mul(SQRT_M1); } else { return None; }
        }
        if x.is_zero() {
            if strict_rfc8032 && sign == 1 { return None; }
        } else if (x.to_bytes()[0] & 1) != sign {
            x = x.neg();
        }
        Some(Point { x, y, z: ONE, t: x.mul(y) })
    }
}

const L_LE: [u8; 32] = [
    0xed, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58, 0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x10,
];

fn lt_le(a: &[u8; 32], b: &[u8; 32]) -> bool {
    for i in (0..32).rev() {
        if a[i] != b[i] { return a[i] < b[i]; }
    }
    false
}

fn reduce_mod_l(h: &[u8; 64]) -> [u8; 32] {
    let mut rem = [0u8; 33];
    for byte_i in (0..64).rev() {
        for bit_i in (0..8).rev() {
            let mut carry = (h[byte_i] >> bit_i) & 1;
            for r in &mut rem {
                let next_c = *r >> 7;
                *r = (*r << 1) | carry;
                carry = next_c;
            }
            if rem[32] != 0 || !lt_le(rem[..32].try_into().unwrap(), &L_LE) {
                let mut borrow = 0u16;
                for i in 0..32 {
                    let sub = L_LE[i] as u16 + borrow;
                    if (rem[i] as u16) >= sub {
                        rem[i] = (rem[i] as u16 - sub) as u8;
                        borrow = 0;
                    } else {
                        rem[i] = (rem[i] as u16 + 256 - sub) as u8;
                        borrow = 1;
                    }
                }
                rem[32] = rem[32].wrapping_sub(borrow as u8);
            }
        }
    }
    rem[..32].try_into().unwrap()
}

#[derive(Copy, Clone)]
enum Ed25519Policy {
    StrictRfc8032NoSmallOrder,
    Zip215Cofactored,
}

fn ed25519_verify(pk: &[u8; 32], msg: &[u8], sig: &[u8; 64], policy: Ed25519Policy) -> bool {
    let r_bytes: &[u8; 32] = sig[..32].try_into().unwrap();
    let s_bytes: &[u8; 32] = sig[32..].try_into().unwrap();
    if !lt_le(s_bytes, &L_LE) { return false; }
    let strict = matches!(policy, Ed25519Policy::StrictRfc8032NoSmallOrder);
    let Some(a_pt) = Point::decompress(pk, strict) else { return false };
    let Some(r_pt) = Point::decompress(r_bytes, strict) else { return false };
    if strict {
        let id = Point::identity();
        if a_pt.mul_cofactor().eq_proj(id) || r_pt.mul_cofactor().eq_proj(id) { return false; }
    }
    let k = reduce_mod_l(&sha512(&[r_bytes, pk, msg]));
    let lhs = Point::base().mul_scalar(s_bytes);
    let rhs = r_pt.add(a_pt.mul_scalar(&k));
    match policy {
        Ed25519Policy::StrictRfc8032NoSmallOrder => lhs.eq_proj(rhs),
        Ed25519Policy::Zip215Cofactored => lhs.mul_cofactor().eq_proj(rhs.mul_cofactor()),
    }
}

// --- SECTION: c2sp_note ---
fn b64_decode_strict(s: &str) -> Option<Vec<u8>> {
    let b = s.as_bytes();
    if b.is_empty() || b.len() % 4 != 0 { return None; }
    let val = |c: u8| -> Option<u8> {
        match c {
            b'A'..=b'Z' => Some(c - b'A'),
            b'a'..=b'z' => Some(c - b'a' + 26),
            b'0'..=b'9' => Some(c - b'0' + 52),
            b'+' => Some(62),
            b'/' => Some(63),
            _ => None,
        }
    };
    let mut out = Vec::with_capacity((b.len() / 4) * 3);
    for (ci, ch) in b.chunks_exact(4).enumerate() {
        let last = ci + 1 == b.len() / 4;
        let (a, b1) = (val(ch[0])?, val(ch[1])?);
        if ch[2] == b'=' && ch[3] == b'=' {
            if !last || (b1 & 0x0f) != 0 { return None; }
            out.push((a << 2) | (b1 >> 4));
        } else if ch[3] == b'=' {
            let c = val(ch[2])?;
            if !last || (c & 0x03) != 0 { return None; }
            out.push((a << 2) | (b1 >> 4));
            out.push((b1 << 4) | (c >> 2));
        } else {
            let (c, d) = (val(ch[2])?, val(ch[3])?);
            out.push((a << 2) | (b1 >> 4));
            out.push((b1 << 4) | (c >> 2));
            out.push((c << 6) | d);
        }
    }
    Some(out)
}

fn c2sp_verify_ed25519_note(vkey: &str, note: &str) -> bool {
    let parts: Vec<&str> = vkey.split('+').collect();
    if parts.len() != 3 { return false; }
    let (name, hex_id, key_b64) = (parts[0], parts[1], parts[2]);
    let Some(key_raw) = b64_decode_strict(key_b64) else { return false };
    if key_raw.len() != 33 || key_raw[0] != 0x01 { return false; }
    let mut pre = Vec::with_capacity(name.len() + 34);
    pre.extend_from_slice(name.as_bytes());
    pre.push(b'\n');
    pre.extend_from_slice(&key_raw);
    let kid = &sha256(&pre)[..4];
    if hex_id != format!("{:02x}{:02x}{:02x}{:02x}", kid[0], kid[1], kid[2], kid[3]) {
        return false;
    }
    let Some((body_no_nl, sigs)) = note.split_once("\n\n") else { return false };
    let msg = format!("{body_no_nl}\n");
    let pk: [u8; 32] = key_raw[1..33].try_into().unwrap();
    for line in sigs.lines() {
        let Some(rest) = line.strip_prefix("— ") else { return false };
        let Some((sname, sb64)) = rest.split_once(' ') else { return false };
        if sname != name { continue; }
        let Some(raw) = b64_decode_strict(sb64) else { return false };
        if raw.len() == 68 && &raw[..4] == kid {
            let sig: [u8; 64] = raw[4..68].try_into().unwrap();
            return ed25519_verify(&pk, msg.as_bytes(), &sig, Ed25519Policy::StrictRfc8032NoSmallOrder);
        }
    }
    false
}

// --- SECTION: ustar_tar ---
fn parse_ustar_archive(tar: &[u8]) -> Result<Vec<(String, Vec<u8>)>, &'static str> {
    if tar.len() % 512 != 0 { return Err("tar length not multiple of 512"); }
    let mut pos = 0;
    let mut entries = Vec::new();
    while pos + 512 <= tar.len() {
        let hdr = &tar[pos..pos + 512];
        if hdr.iter().all(|&b| b == 0) { break; }
        if &hdr[257..263] != b"ustar\0" { return Err("non-ustar header"); }
        let parse_oct = |s: &[u8]| -> Result<usize, &'static str> {
            let t = std::str::from_utf8(s).map_err(|_| "bad utf8")?.trim_matches(|c| c == '\0' || c == ' ');
            usize::from_str_radix(t, 8).map_err(|_| "bad octal")
        };
        let want_sum = parse_oct(&hdr[148..156])?;
        let calc_sum: usize = hdr.iter().enumerate()
            .map(|(i, &b)| if (148..156).contains(&i) { b' ' as usize } else { b as usize })
            .sum();
        if want_sum != calc_sum { return Err("bad header checksum"); }
        let typeflag = hdr[156];
        if typeflag != b'0' && typeflag != 0 { return Err("non-regular entry rejected"); }
        let name = std::str::from_utf8(&hdr[0..100]).map_err(|_| "bad name")?.trim_end_matches('\0');
        let prefix = std::str::from_utf8(&hdr[345..500]).map_err(|_| "bad prefix")?.trim_end_matches('\0');
        let path = if prefix.is_empty() { name.to_string() } else { format!("{prefix}/{name}") };
        if path.is_empty() || path.starts_with('/') || path.split('/').any(|s| s == "..") {
            return Err("unsafe tar path");
        }
        let size = parse_oct(&hdr[124..136])?;
        pos += 512;
        if pos + size > tar.len() { return Err("truncated entry"); }
        entries.push((path, tar[pos..pos + size].to_vec()));
        pos += (size + 511) & !511;
    }
    Ok(entries)
}

// --- SECTION: tests ---
fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn make_ustar_entry(path: &str, typeflag: u8, data: &[u8]) -> Vec<u8> {
    let mut hdr = [0u8; 512];
    hdr[..path.len()].copy_from_slice(path.as_bytes());
    hdr[100..108].copy_from_slice(b"0000644\0");
    hdr[124..136].copy_from_slice(format!("{:011o}\0", data.len()).as_bytes());
    hdr[148..156].copy_from_slice(b"        ");
    hdr[156] = typeflag;
    hdr[257..263].copy_from_slice(b"ustar\0");
    hdr[263..265].copy_from_slice(b"00");
    let sum: usize = hdr.iter().map(|&b| b as usize).sum();
    hdr[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    let mut out = hdr.to_vec();
    out.extend_from_slice(data);
    while out.len() % 512 != 0 { out.push(0); }
    out.extend_from_slice(&[0u8; 1024]);
    out
}

fn main() {
    // 1. Official RFC 8032 §7.1 Test Vectors (TEST 1, TEST 2, TEST 3)
    let vectors = [
        (
            "RFC 8032 TEST 1 (empty)",
            "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a",
            "",
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e065224901555fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b",
        ),
        (
            "RFC 8032 TEST 2 (0x72)",
            "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
            "72",
            "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
        ),
        (
            "RFC 8032 TEST 3 (0xaf82)",
            "fc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025",
            "af82",
            "6291d657deec24024827e69c3abe01a30ce548a284743a445e3680d7db5ac3ac18ff9b538d16f290ae67f760984dc6594a7c15e9716ed28dc027beceea1ec40a",
        ),
    ];
    for (label, pk_h, msg_h, sig_h) in vectors {
        let pk: [u8; 32] = unhex(pk_h).try_into().unwrap();
        let msg = unhex(msg_h);
        let sig: [u8; 64] = unhex(sig_h).try_into().unwrap();
        assert!(ed25519_verify(&pk, &msg, &sig, Ed25519Policy::StrictRfc8032NoSmallOrder));
        assert!(ed25519_verify(&pk, &msg, &sig, Ed25519Policy::Zip215Cofactored));
        let mut bad = sig;
        bad[0] ^= 1;
        assert!(!ed25519_verify(&pk, &msg, &bad, Ed25519Policy::StrictRfc8032NoSmallOrder));
        println!("PASS {label}");
    }

    // 2. Malleability & RFC 8032 vs ZIP-215 split-brain
    let mut id_pt = [0u8; 32];
    id_pt[0] = 1; // (0, 1) order-1 identity
    let mut small_sig = [0u8; 64];
    small_sig[0] = 1; // R=(0,1), S=0
    assert!(!ed25519_verify(&id_pt, b"arbitrary", &small_sig, Ed25519Policy::StrictRfc8032NoSmallOrder));
    assert!(ed25519_verify(&id_pt, b"arbitrary", &small_sig, Ed25519Policy::Zip215Cofactored));

    // Non-canonical y = p + 1 (0xed + 1 = 0xee? No: p = 2^255 - 19 = [0xed, 0xff*30, 0x7f], so y = p + 1 = [0xee, 0xff*30, 0x7f] -> y mod p = 1)
    let mut non_canon_y = [0xffu8; 32];
    non_canon_y[0] = 0xee;
    non_canon_y[31] = 0x7f;
    let mut nc_sig = [0u8; 64];
    nc_sig[..32].copy_from_slice(&non_canon_y);
    assert!(!ed25519_verify(&non_canon_y, b"arbitrary", &nc_sig, Ed25519Policy::StrictRfc8032NoSmallOrder));
    assert!(ed25519_verify(&non_canon_y, b"arbitrary", &nc_sig, Ed25519Policy::Zip215Cofactored));

    // Non-canonical S = L (both reject)
    let pk1: [u8; 32] = unhex(vectors[0].1).try_into().unwrap();
    let mut bad_s = [0u8; 64];
    bad_s[32..].copy_from_slice(&L_LE);
    assert!(!ed25519_verify(&pk1, b"", &bad_s, Ed25519Policy::StrictRfc8032NoSmallOrder));
    assert!(!ed25519_verify(&pk1, b"", &bad_s, Ed25519Policy::Zip215Cofactored));
    println!("PASS Ed25519 malleability & RFC 8032 vs ZIP-215 split-brain tests");

    // 3. Official C2SP signed-note.md test vector
    let vkey = "example.com/foo+530d903a+AekyeRrm56hApGFkyQR4ZCbV54Id2LKaANYcrnKv3U2k";
    let note = "This is an example message.\n\n— example.com/foo Uw2QOkn8srV1yJGh2VYRlL1Tnagv1YEq6TfXppzi2ONncAlTgK7Ztg1ERYNZXsYjOBH3mFXmRKuwHjG1Yu72IneyaQM=\n";
    assert!(c2sp_verify_ed25519_note(vkey, note));
    assert!(!c2sp_verify_ed25519_note(vkey, &note.replace("example", "tampered")));
    println!("PASS C2SP signed-note.md official vector");

    // 4. Canonical POSIX ustar .tar reader tests
    let ok_tar = make_ustar_entry("release/manifest.json", b'0', b"{\"ok\":true}\n");
    let entries = parse_ustar_archive(&ok_tar).unwrap();
    assert_eq!(entries, vec![("release/manifest.json".to_string(), b"{\"ok\":true}\n".to_vec())]);
    let bad_path = make_ustar_entry("../escape.txt", b'0', b"x");
    assert_eq!(parse_ustar_archive(&bad_path).unwrap_err(), "unsafe tar path");
    let bad_symlink = make_ustar_entry("link", b'2', b"");
    assert_eq!(parse_ustar_archive(&bad_symlink).unwrap_err(), "non-regular entry rejected");
    println!("PASS canonical POSIX ustar .tar reader & negative controls");
}
