//! 10-workload runtime throughput benchmark harness (21 trials + 3 warmups per
//! workload, `std::hint::black_box` guarded, reporting median and IQR in ns/op)
//! exercising `google/zerocopy` (`0.8.66`) and `core` indexing primitives.

use std::hint::black_box;
use std::time::Instant;
use zc_helper::{mix_u64, parse_hdr_sum, PacketHdr};
use zerocopy::byteorder::big_endian::{U16, U32};
use zerocopy::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

#[derive(FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy)]
#[repr(C)]
struct WireFrameHdr {
    version_flags: U16,
    payload_len: U16,
    seq: U32,
    checksum: U32,
}

fn time_workload<F: FnMut() -> u64>(name: &str, ops_per_trial: u64, trials: usize, mut f: F) {
    let mut sink = 0u64;
    for _ in 0..3 {
        sink ^= black_box(f());
    }
    let mut samples_ns = Vec::with_capacity(trials);
    for _ in 0..trials {
        let t0 = Instant::now();
        sink ^= black_box(f());
        samples_ns.push(t0.elapsed().as_nanos() as f64 / (ops_per_trial as f64));
    }
    black_box(sink);
    samples_ns.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let med = samples_ns[trials / 2];
    let p25 = samples_ns[trials / 4];
    let p75 = samples_ns[(3 * trials) / 4];
    println!(
        "BENCH|{name}|median_ns={med:.4}|p25_ns={p25:.4}|p75_ns={p75:.4}|iqr_ns={:.4}",
        p75 - p25
    );
}

fn main() {
    const TRIALS: usize = 21;
    let mut hdrs = vec![
        PacketHdr { a: 0x1122_3344_5566_7788, b: 0x99aa_bbcc_ddee_ff00, c: 7, d: 13 };
        170
    ];
    for (i, h) in hdrs.iter_mut().enumerate() {
        h.a = h.a.wrapping_add(i as u64);
        h.b = h.b.wrapping_add((i as u64) * 31);
        h.c = i as u32;
        h.d = (i as u32) ^ 0x5a5a;
    }

    let buf: &[u8] = hdrs.as_bytes();
    let iters = 2_000u64;
    let ops = iters * (hdrs.len() as u64);

    time_workload("w1_ref_from_bytes_aligned", ops, TRIALS, || {
        let mut acc = 0u64;
        let b = black_box(buf);
        for _ in 0..iters {
            for chunk in b.chunks_exact(24) {
                if let Ok(h) = PacketHdr::ref_from_bytes(chunk) {
                    acc = acc.wrapping_add(h.a ^ h.b).wrapping_add(h.c as u64);
                }
            }
        }
        acc
    });

    {
        let mut mut_hdrs = hdrs.clone();
        time_workload("w2_mut_from_bytes_aligned", ops, TRIALS, || {
            let b = black_box(mut_hdrs.as_mut_bytes());
            let mut acc = 0u64;
            for _ in 0..iters {
                for chunk in b.chunks_exact_mut(24) {
                    if let Ok(h) = PacketHdr::mut_from_bytes(chunk) {
                        h.c = h.c.wrapping_add(1);
                        acc = acc.wrapping_add(h.c as u64);
                    }
                }
            }
            acc
        });
    }

    {
        let mut raw = vec![0u8; 4096];
        raw[1..1 + buf.len()].copy_from_slice(buf);
        time_workload("w3_read_from_bytes_unaligned", iters * 169, TRIALS, || {
            let b = black_box(&raw[1..1 + 169 * 24]);
            let mut acc = 0u64;
            for _ in 0..iters {
                for chunk in b.chunks_exact(24) {
                    if let Ok(h) = PacketHdr::read_from_bytes(chunk) {
                        acc = acc.wrapping_add(h.a.wrapping_add(h.b));
                    }
                }
            }
            acc
        });
    }

    time_workload("w4_as_bytes_fold", ops, TRIALS, || {
        let s = black_box(hdrs.as_slice());
        let mut acc = 0u64;
        for _ in 0..iters {
            for h in s {
                let b = h.as_bytes();
                acc = acc.wrapping_add((b[0] as u64) + (b[7] as u64) + (b[23] as u64));
            }
        }
        acc
    });

    {
        let blocks: Vec<[u32; 4]> =
            (0..256u32).map(|i| [i, i.wrapping_mul(3), i ^ 0xaa, i + 7]).collect();
        time_workload("w5_transmute_ref", iters * (blocks.len() as u64), TRIALS, || {
            let s = black_box(blocks.as_slice());
            let mut acc = 0u64;
            for _ in 0..iters {
                for blk in s {
                    let bytes: &[u8; 16] = zerocopy::transmute_ref!(blk);
                    acc = acc.wrapping_add((bytes[0] as u64) ^ ((bytes[15] as u64) << 8));
                }
            }
            acc
        });
    }

    time_workload("w6_slice_ref_from_bytes", ops, TRIALS, || {
        let b = black_box(buf);
        let mut acc = 0u64;
        for _ in 0..iters {
            if let Ok(slice) = <[PacketHdr]>::ref_from_bytes(b) {
                for h in slice {
                    acc = acc.wrapping_add(h.a ^ (h.d as u64));
                }
            }
        }
        acc
    });

    time_workload("w7_cross_crate_wrapper", ops, TRIALS, || {
        let b = black_box(buf);
        let mut acc = 0u64;
        for _ in 0..iters {
            for chunk in b.chunks_exact(24) {
                acc = mix_u64(acc, parse_hdr_sum(chunk));
            }
        }
        acc
    });

    {
        let vals: Vec<u64> = (0..1024u64).map(|i| i.wrapping_mul(2654435761)).collect();
        let idxs: Vec<usize> = (0..1024usize).map(|i| (i * 17 + 3) & 1023).collect();
        let idx_ops = 1_000u64 * 1024;
        time_workload("w8a_checked_indexing", idx_ops, TRIALS, || {
            let v = black_box(vals.as_slice());
            let ix = black_box(idxs.as_slice());
            let mut acc = 0u64;
            for _ in 0..1_000u64 {
                for &k in ix {
                    acc = acc.wrapping_add(v[k]);
                }
            }
            acc
        });
        time_workload("w8b_unchecked_indexing", idx_ops, TRIALS, || {
            let v = black_box(vals.as_slice());
            let ix = black_box(idxs.as_slice());
            let mut acc = 0u64;
            for _ in 0..1_000u64 {
                for &k in ix {
                    acc = acc.wrapping_add(unsafe { *v.get_unchecked(k) });
                }
            }
            acc
        });
    }

    {
        let mut stream = Vec::with_capacity(64 * 64);
        for seq in 0..64u32 {
            let hdr = WireFrameHdr {
                version_flags: U16::new(0x0102),
                payload_len: U16::new(52),
                seq: U32::new(seq),
                checksum: U32::new(0),
            };
            stream.extend_from_slice(hdr.as_bytes());
            for j in 0..52u8 {
                stream.push(j.wrapping_add(seq as u8));
            }
        }
        time_workload("w9_packet_adler32_codec", iters * 64, TRIALS, || {
            let mut acc = 0u64;
            let data = black_box(stream.as_slice());
            for _ in 0..iters {
                let mut rest = data;
                while let Ok((hdr, after_hdr)) = WireFrameHdr::ref_from_prefix(rest) {
                    let plen = hdr.payload_len.get() as usize;
                    if after_hdr.len() < plen {
                        break;
                    }
                    let (payload, next) = after_hdr.split_at(plen);
                    let mut s1 = 1u32;
                    let mut s2 = 0u32;
                    for &b in payload {
                        s1 = (s1 + b as u32) % 65521;
                        s2 = (s2 + s1) % 65521;
                    }
                    acc = acc.wrapping_add((((s2 << 16) | s1) ^ hdr.seq.get()) as u64);
                    rest = next;
                }
            }
            acc
        });
    }
}
