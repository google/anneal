// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cross-ISA verified stencil emitter (for live QEMU differential parity) and
//! native `x86_64` runtime/gate latency microbenchmark harness.

use std::env;

use isa_generic_live_jit::*;

fn from_hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn to_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write as _;
        let _ = write!(&mut out, "{b:02x}");
    }
    out
}

fn build_sidecar(
    arch: Arch,
    policy: u32,
    slots: &[(PatchSlotKind, u8, u32)],
    template: &[u8],
) -> Vec<u8> {
    let mut buf = vec![0u8; HDR_LEN];
    buf[0..8].copy_from_slice(MAGIC);
    buf[8..12].copy_from_slice(&SCHEMA_VERSION.to_le_bytes());
    buf[12..14].copy_from_slice(&(arch as u16).to_le_bytes());
    buf[14] = 12;
    buf[15] = if arch.is_arm32_family() {
        UnwindFormat::ArmExidxLeafOnly as u8
    } else {
        UnwindFormat::NoneOrAbort as u8
    };
    buf[20..24].copy_from_slice(&policy.to_le_bytes());
    buf[128..132].copy_from_slice(&(slots.len() as u32).to_le_bytes());
    buf[132..136].copy_from_slice(&(template.len() as u32).to_le_bytes());
    for &(kind, hole, off) in slots {
        let mut rec = [0u8; SLOT_LEN];
        rec[0] = kind as u8;
        rec[1] = hole;
        rec[4..8].copy_from_slice(&off.to_le_bytes());
        rec[12..16].copy_from_slice(&i32::MIN.to_le_bytes());
        rec[16..20].copy_from_slice(&i32::MAX.to_le_bytes());
        buf.extend_from_slice(&rec);
    }
    buf.extend_from_slice(template);
    buf
}

fn emit_stencils() {
    struct TargetSpec {
        name: &'static str,
        arch: Arch,
        policy: u32,
        template_hex: &'static str,
        slots: &'static [(PatchSlotKind, u8, u32)],
        aligns: &'static [u64],
        elems: &'static [u64],
    }

    let targets = [
        TargetSpec {
            name: "x86_64",
            arch: Arch::X86_64,
            policy: 0,
            template_hex: "83e70f89f183e10731c04809f97401c348c1ee03488932b801000000c3",
            slots: &[
                (PatchSlotKind::X86Imm8Sx, 0, 2),
                (PatchSlotKind::X86Imm8Sx, 1, 7),
                (PatchSlotKind::X86Shift8, 2, 19),
            ],
            aligns: &[1, 4, 16, 64, 128],
            elems: &[1, 2, 8, 32],
        },
        TargetSpec {
            name: "x86_32",
            arch: Arch::X86_32,
            policy: 0,
            template_hex: "5683e00f89d683e60709c6740431c05ec3c1ea038911b0015ec3",
            slots: &[
                (PatchSlotKind::X86Imm8Sx, 0, 3),
                (PatchSlotKind::X86Imm8Sx, 1, 8),
                (PatchSlotKind::X86Shift8, 2, 19),
            ],
            aligns: &[1, 4, 16, 64, 128],
            elems: &[1, 2, 8, 32],
        },
        TargetSpec {
            name: "aarch64",
            arch: Arch::AArch64,
            policy: 0,
            template_hex: "1f0c0072e0031f2ac100005428084092880000b528fc43d320008052480000f9c0035fd6",
            slots: &[
                (PatchSlotKind::AArch64Bitmask13, 0, 0),
                (PatchSlotKind::AArch64Bitmask13, 1, 12),
                (PatchSlotKind::AArch64Shift6, 2, 20),
            ],
            aligns: &[2, 8, 16, 64, 256],
            elems: &[2, 8, 32, 128],
        },
        TargetSpec {
            name: "arm32",
            arch: Arch::Arm32,
            policy: 0,
            template_hex: "0f0000e2073001e2000093e10000a0e3a101a001000082050100a0031eff2fe1",
            slots: &[
                (PatchSlotKind::Arm32ModImm12, 0, 0),
                (PatchSlotKind::Arm32ModImm12, 1, 4),
                (PatchSlotKind::Arm32Shift5, 2, 16),
            ],
            aligns: &[2, 8, 16, 64, 128],
            elems: &[2, 8, 32],
        },
        TargetSpec {
            name: "thumb2",
            arch: Arch::Thumb2,
            policy: 0,
            template_hex: "00f00f0001f00703184311bf0020c808106001207047",
            slots: &[
                (PatchSlotKind::Thumb2ModImm12, 0, 0),
                (PatchSlotKind::Thumb2ModImm12, 1, 4),
                (PatchSlotKind::Thumb16LsrsImm5, 2, 14),
            ],
            aligns: &[2, 8, 16, 64, 128],
            elems: &[2, 8, 32],
        },
        TargetSpec {
            name: "rv64",
            arch: Arch::Rv64,
            policy: 0,
            template_hex: "9376f50013050000639c060093f675006398060093d535002330b6001305100067800000",
            slots: &[
                (PatchSlotKind::RiscvImm12, 0, 0),
                (PatchSlotKind::RiscvImm12, 1, 12),
                (PatchSlotKind::RiscvShamt, 2, 20),
            ],
            aligns: &[1, 4, 16, 64, 1024],
            elems: &[1, 2, 8, 32],
        },
        TargetSpec {
            name: "rv64c",
            arch: Arch::Rv64,
            policy: POL_RVC,
            template_hex: "9376f500014599e693f6750081e68d810ce205458280",
            slots: &[
                (PatchSlotKind::RiscvImm12, 0, 0),
                (PatchSlotKind::RiscvImm12, 1, 8),
                (PatchSlotKind::RiscvRvcShamt, 2, 14),
            ],
            aligns: &[1, 4, 16, 64, 1024],
            elems: &[2, 8, 32],
        },
        TargetSpec {
            name: "rv32",
            arch: Arch::Rv32,
            policy: 0,
            template_hex: "1375f50093f6750033e5a60063060500130500006780000093d535002320b6001305100067800000",
            slots: &[
                (PatchSlotKind::RiscvImm12, 0, 0),
                (PatchSlotKind::RiscvImm12, 1, 4),
                (PatchSlotKind::RiscvShamt, 2, 24),
            ],
            aligns: &[1, 4, 16, 64, 1024],
            elems: &[1, 2, 8, 32],
        },
    ];

    let mut out = [0u8; 128];
    for t in &targets {
        let tmpl = from_hex(t.template_hex);
        let sc = build_sidecar(t.arch, t.policy, t.slots, &tmpl);
        let verified = VerifiedSidecar::verify(&sc, GateCfg::default())
            .unwrap_or_else(|e| panic!("verify failed for {}: {:?}", t.name, e));
        for &align in t.aligns {
            for &elem in t.elems {
                let holes = zc_pow2_holes(align, elem).unwrap();
                let n = verified
                    .instantiate(&holes, None, &mut out)
                    .unwrap_or_else(|e| {
                        panic!("instantiate failed for {} ({align},{elem}): {e:?}", t.name)
                    });
                let thumb_bit = if sign_dispatch_ptr(t.arch, 0) == 1 { 1 } else { 0 };
                println!("{} {} {} {} {}", t.name, align, elem, thumb_bit, to_hex(&out[..n]));
            }
        }
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[inline(never)]
fn generic_aot_zc_validate_pow2(
    addr: usize,
    bytes_len: usize,
    align_mask: usize,
    elem_mask: usize,
    elem_shift: u32,
    out_count: &mut usize,
) -> u8 {
    if (addr & align_mask) != 0 || (bytes_len & elem_mask) != 0 {
        return 0;
    }
    *out_count = bytes_len >> elem_shift;
    1
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn run_bench() {
    use isa_generic_live_jit_runtime::epoch::{DispatchSlot, EpochDomain};
    use isa_generic_live_jit_runtime::slab::{PublishPolicy, SlabBatchBuilder};
    use std::hint::black_box;
    use std::time::Instant;

    let tmpl = from_hex("83e70f89f183e10731c04809f97401c348c1ee03488932b801000000c3");
    let sc = build_sidecar(
        Arch::X86_64,
        0,
        &[
            (PatchSlotKind::X86Imm8Sx, 0, 2),
            (PatchSlotKind::X86Imm8Sx, 1, 7),
            (PatchSlotKind::X86Shift8, 2, 19),
        ],
        &tmpl,
    );
    let holes = zc_pow2_holes(32, 16).unwrap();

    // 1. Phase-1 `VerifiedSidecar::verify` latency.
    let verify_iters = 100_000u64;
    let t0 = Instant::now();
    for _ in 0..verify_iters {
        let v = VerifiedSidecar::verify(black_box(&sc), GateCfg::default()).unwrap();
        black_box(v.template().len());
    }
    let verify_ns = t0.elapsed().as_nanos() as f64 / verify_iters as f64;

    // 2. Phase-2 `VerifiedSidecar::instantiate` latency (zero allocation).
    let verified = VerifiedSidecar::verify(&sc, GateCfg::default()).unwrap();
    let inst_iters = 200_000u64;
    let mut out = [0u8; 64];
    let t0 = Instant::now();
    for _ in 0..inst_iters {
        let n = verified
            .instantiate(black_box(&holes), None, &mut out)
            .unwrap();
        black_box(n);
    }
    let inst_ns = t0.elapsed().as_nanos() as f64 / inst_iters as f64;

    // 3. `LinuxSealedMemfd` slab seal: batch=1 vs batch=64.
    let seal1_iters = 50u64;
    let t0 = Instant::now();
    for _ in 0..seal1_iters {
        let mut b = SlabBatchBuilder::new(Arch::X86_64, 12, LiteralLoadKind::X86RipRel).unwrap();
        b.push_verified_stencil(&verified, &holes, None, 0, None, None)
            .unwrap();
        let batch = b.seal(PublishPolicy::SealedMemfdOnly).unwrap();
        black_box(batch.stencils()[0].signed_entry);
    }
    let seal1_us = (t0.elapsed().as_nanos() as f64 / seal1_iters as f64) / 1000.0;

    let seal64_iters = 25u64;
    let t0 = Instant::now();
    for _ in 0..seal64_iters {
        let mut b = SlabBatchBuilder::new(Arch::X86_64, 12, LiteralLoadKind::X86RipRel).unwrap();
        for _ in 0..64 {
            b.push_verified_stencil(&verified, &holes, None, 0, None, None)
                .unwrap();
        }
        let batch = b.seal(PublishPolicy::SealedMemfdOnly).unwrap();
        black_box(batch.stencils().len());
    }
    let seal64_batch_us = (t0.elapsed().as_nanos() as f64 / seal64_iters as f64) / 1000.0;
    let seal64_per_stencil_us = seal64_batch_us / 64.0;

    // 4. Hot-path latency: generic AOT vs Epoch+Dispatch+JIT vs direct JIT.
    let mut b = SlabBatchBuilder::new(Arch::X86_64, 12, LiteralLoadKind::X86RipRel).unwrap();
    b.push_verified_stencil(&verified, &holes, None, 0, None, None)
        .unwrap();
    let batch = b.seal(PublishPolicy::SealedMemfdOnly).unwrap();
    let domain: EpochDomain<16> = EpochDomain::new();
    let mut handle = domain.register_thread().unwrap();
    let slot = DispatchSlot::new(batch.stencils()[0].signed_entry);
    type ZcFn = unsafe extern "C" fn(usize, usize, *mut usize) -> u8;

    let call_iters = 5_000_000u64;
    let mut acc = 0usize;
    let t0 = Instant::now();
    for i in 0..call_iters {
        let mut out_c = 0usize;
        let ok = generic_aot_zc_validate_pow2(
            black_box((i as usize) << 5),
            black_box((i as usize) << 4),
            black_box(31),
            black_box(15),
            black_box(4),
            &mut out_c,
        );
        acc = acc.wrapping_add(ok as usize).wrapping_add(out_c);
    }
    let aot_ns = t0.elapsed().as_nanos() as f64 / call_iters as f64;
    black_box(acc);

    let mut acc_ep = 0usize;
    let t0 = Instant::now();
    for i in 0..call_iters {
        let _g = handle.enter();
        let entry = slot.load_entry();
        // SAFETY: `entry` is a verified sealed `x86_64` `zc_validate_pow2`.
        let f: ZcFn = unsafe { core::mem::transmute(entry) };
        let mut out_c = 0usize;
        let ok = unsafe { f(black_box((i as usize) << 5), black_box((i as usize) << 4), &mut out_c) };
        acc_ep = acc_ep.wrapping_add(ok as usize).wrapping_add(out_c);
    }
    let epoch_jit_ns = t0.elapsed().as_nanos() as f64 / call_iters as f64;
    black_box(acc_ep);

    let mut acc_dir = 0usize;
    let t0 = Instant::now();
    {
        let _g = handle.enter();
        let entry = slot.load_entry();
        // SAFETY: `entry` is a verified sealed `x86_64` `zc_validate_pow2`.
        let f: ZcFn = unsafe { core::mem::transmute(entry) };
        for i in 0..call_iters {
            let mut out_c = 0usize;
            let ok = unsafe {
                f(
                    black_box((i as usize) << 5),
                    black_box((i as usize) << 4),
                    &mut out_c,
                )
            };
            acc_dir = acc_dir.wrapping_add(ok as usize).wrapping_add(out_c);
        }
    }
    let direct_jit_ns = t0.elapsed().as_nanos() as f64 / call_iters as f64;
    black_box(acc_dir);

    println!("BENCH_VERIFY_NS={verify_ns:.1}");
    println!("BENCH_INSTANTIATE_NS={inst_ns:.1}");
    println!("BENCH_SEAL_BATCH1_US={seal1_us:.1}");
    println!("BENCH_SEAL_BATCH64_US={seal64_batch_us:.1}");
    println!("BENCH_SEAL_BATCH64_PER_STENCIL_US={seal64_per_stencil_us:.2}");
    println!("BENCH_CALL_AOT_NS={aot_ns:.2}");
    println!("BENCH_CALL_EPOCH_JIT_NS={epoch_jit_ns:.2}");
    println!("BENCH_CALL_DIRECT_JIT_NS={direct_jit_ns:.2}");
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
fn run_bench() {
    println!("BENCH_SKIPPED=unsupported_host");
}

fn main() {
    match env::args().nth(1).as_deref() {
        Some("--emit-stencils") => emit_stencils(),
        Some("--bench") => run_bench(),
        _ => {
            eprintln!("usage: bench_and_emit [--emit-stencils | --bench]");
            std::process::exit(2);
        }
    }
}
