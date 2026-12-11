//! Standalone zero-dependency, zero-`unsafe` compact pure-Rust SHA-1DC prototype
//! implementing Marc Stevens' counter-cryptanalysis collision detection (all 32
//! Type-I and Type-II disturbance vectors) with optional safe-hash mitigation.
//!
//! Compile and run:
//!   rustc -C opt-level=3 --edition=2021 compact_sha1dc.rs -o /tmp/compact_sha1dc && /tmp/compact_sha1dc

pub mod sha1dc {
    const IV: [u32; 5] = [0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0];
    const K: [u32; 4] = [0x5A827999, 0x6ED9EBA1, 0x8F1BBCDC, 0xCA62C1D6];

    // Exact 16-word windows at step K for Type-I(K, 0) and Type-II(K, 0) from
    // cr-marcstevens/sha1collisiondetection (lib/ubc_check.c). Type B=2 rotates each word left by 2.
    const SEED_I: [u32; 16] = [
        0x00000010, 0xa0000000, 0x00000000, 0x20000000, 0x20000000, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0x00000001,
    ];
    const SEED_II: [u32; 16] = [
        0x20000000, 0x80000000, 0x00000010, 0x00000000, 0x20000010, 0xa0000000, 0, 0x20000000,
        0x20000000, 0, 0, 0, 0, 0, 0, 0x00000001,
    ];

    // All 32 SHA-1DC disturbance vectors: (is_type_ii, k, b, test_t).
    pub const DV_SPECS: [(bool, usize, u32, usize); 32] = [
        (false, 43, 0, 58), (false, 44, 0, 58), (false, 45, 0, 58), (false, 46, 0, 58),
        (false, 46, 2, 58), (false, 47, 0, 58), (false, 47, 2, 58), (false, 48, 0, 58),
        (false, 48, 2, 58), (false, 49, 0, 58), (false, 49, 2, 58), (false, 50, 0, 65),
        (false, 50, 2, 65), (false, 51, 0, 65), (false, 51, 2, 65), (false, 52, 0, 65),
        (true, 45, 0, 58),  (true, 46, 0, 58),  (true, 46, 2, 58),  (true, 47, 0, 58),
        (true, 48, 0, 58),  (true, 49, 0, 58),  (true, 49, 2, 58),  (true, 50, 0, 65),
        (true, 50, 2, 65),  (true, 51, 0, 65),  (true, 51, 2, 65),  (true, 52, 0, 65),
        (true, 53, 0, 65),  (true, 54, 0, 65),  (true, 55, 0, 65),  (true, 56, 0, 65),
    ];

    pub struct DvTable {
        pub dms: [[u32; 80]; 32],
        pub test_ts: [usize; 32],
    }

    pub fn build_dv_table() -> DvTable {
        let mut dms = [[0u32; 80]; 32];
        let mut test_ts = [0usize; 32];
        for (idx, &(is_ii, k, b, test_t)) in DV_SPECS.iter().enumerate() {
            let seed = if is_ii { &SEED_II } else { &SEED_I };
            let w = &mut dms[idx];
            for i in 0..16 {
                w[k + i] = seed[i].rotate_left(b);
            }
            for t in (k + 16)..80 {
                w[t] = (w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16]).rotate_left(1);
            }
            for t in (0..k).rev() {
                w[t] = w[t + 16].rotate_right(1) ^ w[t + 13] ^ w[t + 8] ^ w[t + 2];
            }
            test_ts[idx] = test_t;
        }
        DvTable { dms, test_ts }
    }

    #[inline(always)]
    fn round_f_k(t: usize, b: u32, c: u32, d: u32) -> (u32, u32) {
        match t {
            0..=19 => ((d ^ (b & (c ^ d))), K[0]),
            20..=39 => (b ^ c ^ d, K[1]),
            40..=59 => (((b & c) | (d & (b | c))), K[2]),
            _ => (b ^ c ^ d, K[3]),
        }
    }

    #[inline(always)]
    fn step_fwd(s: &mut [u32; 5], t: usize, wt: u32) {
        let (f, k) = round_f_k(t, s[1], s[2], s[3]);
        let next_a = s[0].rotate_left(5).wrapping_add(f).wrapping_add(s[4]).wrapping_add(k).wrapping_add(wt);
        *s = [next_a, s[0], s[1].rotate_left(30), s[2], s[3]];
    }

    #[inline(always)]
    fn step_bwd(s: &mut [u32; 5], t: usize, wt: u32) {
        let [next_a, a, b_rot, c, d] = *s;
        let b = b_rot.rotate_right(30);
        let (f, k) = round_f_k(t, b, c, d);
        let e = next_a.wrapping_sub(a.rotate_left(5)).wrapping_sub(f).wrapping_sub(k).wrapping_sub(wt);
        *s = [a, b, c, d, e];
    }

    fn compress_w(ihv: &mut [u32; 5], w: &[u32; 80]) {
        let mut s = *ihv;
        for t in 0..80 {
            step_fwd(&mut s, t, w[t]);
        }
        for i in 0..5 {
            ihv[i] = ihv[i].wrapping_add(s[i]);
        }
    }

    fn compress_states(ihv: &mut [u32; 5], block: &[u8; 64], w: &mut [u32; 80]) -> ([u32; 5], [u32; 5]) {
        for i in 0..16 {
            w[i] = u32::from_be_bytes([block[4 * i], block[4 * i + 1], block[4 * i + 2], block[4 * i + 3]]);
        }
        for t in 16..80 {
            w[t] = (w[t - 3] ^ w[t - 8] ^ w[t - 14] ^ w[t - 16]).rotate_left(1);
        }
        let mut s = *ihv;
        let mut st58 = [0u32; 5];
        let mut st65 = [0u32; 5];
        for t in 0..80 {
            if t == 58 { st58 = s; }
            if t == 65 { st65 = s; }
            step_fwd(&mut s, t, w[t]);
        }
        for i in 0..5 {
            ihv[i] = ihv[i].wrapping_add(s[i]);
        }
        (st58, st65)
    }

    fn recompress_from_step(step: usize, state_at_step: [u32; 5], m2: &[u32; 80]) -> [u32; 5] {
        let mut bwd = state_at_step;
        for t in (0..step).rev() {
            step_bwd(&mut bwd, t, m2[t]);
        }
        let mut fwd = state_at_step;
        for t in step..80 {
            step_fwd(&mut fwd, t, m2[t]);
        }
        let mut out = [0u32; 5];
        for i in 0..5 {
            out[i] = bwd[i].wrapping_add(fwd[i]);
        }
        out
    }

    pub struct Sha1Dc<'a> {
        dvs: &'a DvTable,
        ihv: [u32; 5],
        len_bytes: u64,
        buf: [u8; 64],
        buf_len: usize,
        pub detect_coll: bool,
        pub safe_hash: bool,
        pub ubc_filter: Option<fn(&[u32; 80]) -> u32>,
        pub collision_found: bool,
    }

    impl<'a> Sha1Dc<'a> {
        pub fn new(dvs: &'a DvTable, detect_coll: bool, safe_hash: bool, ubc_filter: Option<fn(&[u32; 80]) -> u32>) -> Self {
            Self { dvs, ihv: IV, len_bytes: 0, buf: [0u8; 64], buf_len: 0, detect_coll, safe_hash, ubc_filter, collision_found: false }
        }

        fn process_block(&mut self, block: &[u8; 64]) {
            let mut w = [0u32; 80];
            let (st58, st65) = compress_states(&mut self.ihv, block, &mut w);
            if !self.detect_coll {
                return;
            }
            let mask = match self.ubc_filter {
                Some(f) => f(&w),
                None => u32::MAX,
            };
            if mask == 0 {
                return;
            }
            let mut m2 = [0u32; 80];
            for i in 0..32 {
                if (mask & (1u32 << i)) == 0 {
                    continue;
                }
                let dm = &self.dvs.dms[i];
                for j in 0..80 {
                    m2[j] = w[j] ^ dm[j];
                }
                let step = self.dvs.test_ts[i];
                let st = if step == 58 { st58 } else { st65 };
                if recompress_from_step(step, st, &m2) == self.ihv {
                    self.collision_found = true;
                    if self.safe_hash {
                        compress_w(&mut self.ihv, &w);
                        compress_w(&mut self.ihv, &w);
                    }
                    break;
                }
            }
        }

        pub fn update(&mut self, mut data: &[u8]) {
            self.len_bytes = self.len_bytes.wrapping_add(data.len() as u64);
            if self.buf_len > 0 {
                let take = (64 - self.buf_len).min(data.len());
                self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
                self.buf_len += take;
                data = &data[take..];
                if self.buf_len == 64 {
                    let blk = self.buf;
                    self.buf_len = 0;
                    self.process_block(&blk);
                }
            }
            while data.len() >= 64 {
                let blk: [u8; 64] = data[..64].try_into().unwrap();
                self.process_block(&blk);
                data = &data[64..];
            }
            if !data.is_empty() {
                self.buf[..data.len()].copy_from_slice(data);
                self.buf_len = data.len();
            }
        }

        pub fn finalize(mut self) -> ([u8; 20], bool) {
            let bit_len = self.len_bytes.wrapping_mul(8);
            let mut pad = [0u8; 72];
            pad[0] = 0x80;
            let pad_len = if self.buf_len < 56 { 56 - self.buf_len } else { 120 - self.buf_len };
            pad[pad_len..pad_len + 8].copy_from_slice(&bit_len.to_be_bytes());
            self.update(&pad[..pad_len + 8]);
            let mut out = [0u8; 20];
            for (i, word) in self.ihv.iter().enumerate() {
                out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
            }
            (out, self.collision_found)
        }
    }
}

// --- Test vectors & benchmark harness (outside the core SHA-1DC TCB) ---
use std::time::Instant;

// Authentic 320-byte SHAttered PDF colliding prefix pair (Stevens et al., 2017).
const SHATTERED_1_HEX: &str = concat!(
    "255044462d312e330a25e2e3cfd30a0a0a312030206f626a0a3c3c2f57696474",
    "682032203020522f4865696768742033203020522f547970652034203020522f",
    "537562747970652035203020522f46696c7465722036203020522f436f6c6f72",
    "53706163652037203020522f4c656e6774682038203020522f42697473506572",
    "436f6d706f6e656e7420383e3e0a73747265616d0affd8fffe00245348412d31",
    "20697320646561642121212121852fec092339759c39b1a1c63c4c97e1fffe01",
    "7346dc9166b67e118f029ab621b2560ff9ca67cca8c7f85ba84c79030c2b3de2",
    "18f86db3a90901d5df45c14f26fedfb3dc38e96ac22fe7bd728f0e45bce046d2",
    "3c570feb141398bb552ef5a0a82be331fea48037b8b5d71f0e332edf93ac3500",
    "eb4ddc0decc1a864790c782c76215660dd309791d06bd0af3f98cda4bc4629b1",
);
const SHATTERED_2_HEX: &str = concat!(
    "255044462d312e330a25e2e3cfd30a0a0a312030206f626a0a3c3c2f57696474",
    "682032203020522f4865696768742033203020522f547970652034203020522f",
    "537562747970652035203020522f46696c7465722036203020522f436f6c6f72",
    "53706163652037203020522f4c656e6774682038203020522f42697473506572",
    "436f6d706f6e656e7420383e3e0a73747265616d0affd8fffe00245348412d31",
    "20697320646561642121212121852fec092339759c39b1a1c63c4c97e1fffe01",
    "7f46dc93a6b67e013b029aaa1db2560b45ca67d688c7f84b8c4c791fe02b3df6",
    "14f86db1690901c56b45c1530afedfb76038e972722fe7ad728f0e4904e046c2",
    "30570fe9d41398abe12ef5bc942be33542a4802d98b5d70f2a332ec37fac3514",
    "e74ddc0f2cc1a874cd0c78305a21566461309789606bd0bf3f98cda8044629a1",
);
// Authentic 640-byte SHA-1-is-a-Shambles chosen-prefix pair (Leurent & Peyrin, 2020).
const SHAMBLES_1_HEX: &str = concat!(
    "99040d047fe81780012000ff4b65792069732070617274206f66206120636f6c",
    "6c6973696f6e212049742773206120747261702179c61af0afcc054515d9274e",
    "7307624b1dc7fb23988bb8de8b575dba7b9eab31c1674b6d974378a827732ff5",
    "851c76a2e60772b5a47ce1eac40bb993c12d8c70e24a4f8d5fcdedc1b32c9cf1",
    "9e31af2429759d42e4dfdb31719f587623ee552939b6dcdc459fca53553b70f8",
    "7ede30a247ea3af6c759a2f20b320d760db64ff479084fd3ccb3cdd48362d96a",
    "9c430617caff6c36c637e53fde28417f626fec54ed7943a46e5f5730f2bb38fb",
    "1df6e0090010d00e24ad78bf92641993608e8d158a789f34c46fe1e6027f35a4",
    "cbfb827076c50eca0e8b7cca69bb2c2b790259f9bf9570dd8d4437a3115faff7",
    "c3cac09ad25266055c27104755178eaeff825a2caa2acfb5de64ce7641dc59a5",
    "41a9fc9c756756e2e23dc713c8c24c9790aa6b0e38a7f55f14452a1ca2850ddd",
    "9562fd9a18ad42496aa97008f74672f68ef461eb88b09933d626b4f918749cc0",
    "27fddd6c425fc4216835d0134d15285bab2cb784a4f7cbb4fb514d4bf0f6237c",
    "f00a9e9f132b9a066e6fd17f6c42987478586ff651af96747fb426b9872b9a88",
    "e4063f59bb334cc00650f83a80c42751b71974d300fc2819a2e8f1e32c1b51cb",
    "18e6bfc4db9baef675d4aaf5b1574a047f8f6dd2ec153a93412293974d928f88",
    "ced9363cfef97ce2e742bf34c96b8ef3875676fea5cca8e5f7dea0bab2413d4d",
    "e00ee71ee01f162bdb6d1eafd925e6aebaae6a354ef17cf205a404fbdb12fc45",
    "4d41fdd95cf2459664a2ad032d1da60a73264075d7f1e0d6c1403ae7a0d861df",
    "3fe5707188dd5e07d1589b9f8b6630553f8fc352b3e0c27da80bddba4c64020d",
);
const SHAMBLES_2_HEX: &str = concat!(
    "99030d047fe81780011800ff50726163746963616c205348412d312063686f73",
    "656e2d70726566697820636f6c6c6973696f6e211d276c6ba661e1040e1f7d76",
    "7f076249ddc7fb332c8bb8c2b7575dbec79eab2be1674b7db34378b4cb732fe1",
    "891c76a0260772a5107ce1f6e80bb9977d2d8c68524a4f9d5fcdedcd0b2c9ce1",
    "9231af26e9759d5250dfdb2d4d9f58729fee553319b6dccc619fca4fb93b70ec",
    "72de30a087ea3ae67359a2ee27320d72b1b64fecc9084fc3ccb3cdd83b62d97a",
    "904306150aff6c267237e523e228417bde6fec4ecd7943b44a5f572c1ebb38ef",
    "11f6e00bc010d01e90ad78a3be641997dc8e8d0d3a789f24c46fe1eaba7f35b4",
    "c7fb8272b6c50edaba8b7cd655bb2c2fc50259e39f9570cda94437bffd5fafe3",
    "cfcac09812526615e827105b79178eaa43825a341a2acfa5de64ce7af9dc59b5",
    "4da9fc9eb56756f2563dc70ff4c24c932caa6b1418a7f54f30452a004e850dc9",
    "9962fd98d8ad4259dea97014db4672f232f461f338b09923d626b4f5a0749cd0",
    "2bfddd6e825fc431dc35d00f7115285f172cb79e84f7cba4df514d571cf62368",
    "fc0a9e9dd32b9a16da6fd16340429870c4586feee1af96647fb426b53f2b9a98",
    "e8063f5b7b334cd0b250f826bcc427550b1974c920fc280986e8f1ffc01b51df",
    "14e6bfc61b9baee6c1d4aae99d574a00c38f6dca5c153a834122939bf5928f98",
    "c2d9363e3ef97cf25342bf28f56b8ef73b5676e485cca8f5d3dea0a65e413d59",
    "ec0ee71c201f163b6f6d1eb3f525e6aa06ae6a2dfef17ce205a404f76312fc55",
    "4141fddb9cf24586d0a2ad1f111da60ecf26406ff7f1e0c6e5403afb4cd861cb",
    "33e5707348dd5e1765589b83a7663051838fc34a03e0c26da80bddb6f464021d",
);

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn hash_one(dvs: &sha1dc::DvTable, data: &[u8], detect: bool, safe: bool) -> (String, bool) {
    let mut h = sha1dc::Sha1Dc::new(dvs, detect, safe, None);
    h.update(data);
    let (d, c) = h.finalize();
    (hex(&d), c)
}

fn main() {
    let dvs = sha1dc::build_dv_table();

    // 1. Standard NIST SHA-1 vectors (must NOT trigger collision)
    let million_a = vec![b'a'; 1_000_000];
    let nist: &[(&str, &[u8], &str)] = &[
        ("empty", b"", "da39a3ee5e6b4b0d3255bfef95601890afd80709"),
        ("abc", b"abc", "a9993e364706816aba3e25717850c26c9cd0d89d"),
        ("448-bit", b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq", "84983e441c3bd26ebaae4aa1f95129e5e54670f1"),
        ("1M 'a'", &million_a, "34aa973cd4c4daa4f61eeb2bdbad27316534016f"),
    ];
    for &(name, data, expected) in nist {
        let (digest, coll) = hash_one(&dvs, data, true, true);
        assert!(!coll, "false positive on NIST vector {name}");
        assert_eq!(digest, expected, "mismatch on NIST vector {name}");
        println!("NIST {name:8}: {digest} coll={coll} OK");
    }

    // 2. Authentic SHAttered & Shambles collision vectors
    let vectors = [
        ("shattered-1", unhex(SHATTERED_1_HEX), "f92d74e3874587aaf443d1db961d4e26dde13e9c", "7117b3cb9225aaf0d8ef1a40e493957b0bf8693d"),
        ("shattered-2", unhex(SHATTERED_2_HEX), "f92d74e3874587aaf443d1db961d4e26dde13e9c", "29f38ae9fd98e2931120fa0bf213e024250d3f6a"),
        ("shambles-1",  unhex(SHAMBLES_1_HEX),  "8ac60ba76f1999a1ab70223f225aefdc78d4ddc0", "4f3d9be4a472c4dae83c6314aa6c36a064c1fd14"),
        ("shambles-2",  unhex(SHAMBLES_2_HEX),  "8ac60ba76f1999a1ab70223f225aefdc78d4ddc0", "9ed5d77a4f48be1dbf3e9e15650733eb850897f2"),
    ];
    for (name, data, exp_raw, exp_safe) in &vectors {
        let (raw, raw_coll) = hash_one(&dvs, data, false, false);
        assert_eq!(raw, *exp_raw);
        assert!(!raw_coll);
        let (safe, coll) = hash_one(&dvs, data, true, true);
        assert!(coll, "MISSED collision on {name}!");
        assert_eq!(safe, *exp_safe, "safe-hash mismatch on {name}");
        println!("COLL {name:11}: raw={raw} -> detected={coll} safe={safe} OK");
    }

    // 3. Throughput benchmarks on 1 MiB and 10 MiB deterministic payloads
    for &mb in &[1usize, 10usize] {
        let n = mb * 1024 * 1024;
        let mut buf = vec![0u8; n];
        let mut x = 0x1234_5678_9abc_def0u64;
        for b in &mut buf {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            *b = x as u8;
        }
        let t0 = Instant::now();
        let (d_plain, c_plain) = hash_one(&dvs, &buf, false, false);
        let dt_plain = t0.elapsed().as_secs_f64();
        assert!(!c_plain);

        let t1 = Instant::now();
        let (d_dc, c_dc) = hash_one(&dvs, &buf, true, true);
        let dt_dc = t1.elapsed().as_secs_f64();
        assert!(!c_dc);
        assert_eq!(d_plain, d_dc);

        println!(
            "BENCH {:2} MiB: plain={:.2} MiB/s ({:.1} ms) | compact-UBC-free={:.2} MiB/s ({:.1} ms) | ratio={:.2}x",
            mb, (mb as f64) / dt_plain, dt_plain * 1e3, (mb as f64) / dt_dc, dt_dc * 1e3, dt_dc / dt_plain
        );
    }
}
