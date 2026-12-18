// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cross-ISA positive and adversarial negative-control test suite for the
//! `ANLJIT02` `#![no_std] #![forbid(unsafe_code)]` verification gate.

use isa_generic_live_jit::*;

fn from_hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

struct SidecarBuilder {
    arch: Arch,
    page_log2: u8,
    unwind: UnwindFormat,
    cfi_flags: u32,
    policy: u32,
    scs_reg: u8,
    slots: Vec<(PatchSlotKind, u8, u32, u32, i32, i32)>,
    template: Vec<u8>,
}

impl SidecarBuilder {
    fn new(arch: Arch, template: Vec<u8>) -> Self {
        let unwind = if arch.is_arm32_family() {
            UnwindFormat::ArmExidxLeafOnly
        } else {
            UnwindFormat::NoneOrAbort
        };
        Self {
            arch,
            page_log2: 12,
            unwind,
            cfi_flags: 0,
            policy: 0,
            scs_reg: 0,
            slots: Vec::new(),
            template,
        }
    }

    fn policy(mut self, policy: u32) -> Self {
        self.policy = policy;
        self
    }

    fn cfi(mut self, flags: u32) -> Self {
        self.cfi_flags = flags;
        self
    }

    fn unwind(mut self, unwind: UnwindFormat) -> Self {
        self.unwind = unwind;
        self
    }

    fn scs_reg(mut self, reg: u8) -> Self {
        self.scs_reg = reg;
        self
    }

    fn slot(mut self, kind: PatchSlotKind, hole: u8, off: u32) -> Self {
        self.slots
            .push((kind, hole, off, 0, i32::MIN, i32::MAX));
        self
    }

    fn paired_slot(mut self, kind: PatchSlotKind, hole: u8, off: u32, aux: u32) -> Self {
        self.slots
            .push((kind, hole, off, aux, i32::MIN, i32::MAX));
        self
    }

    fn build(&self) -> Vec<u8> {
        let mut buf = vec![0u8; HDR_LEN];
        buf[0..8].copy_from_slice(MAGIC);
        buf[8..12].copy_from_slice(&SCHEMA_VERSION.to_le_bytes());
        buf[12..14].copy_from_slice(&(self.arch as u16).to_le_bytes());
        buf[14] = self.page_log2;
        buf[15] = self.unwind as u8;
        buf[16..20].copy_from_slice(&self.cfi_flags.to_le_bytes());
        buf[20..24].copy_from_slice(&self.policy.to_le_bytes());
        buf[128..132].copy_from_slice(&(self.slots.len() as u32).to_le_bytes());
        buf[132..136].copy_from_slice(&(self.template.len() as u32).to_le_bytes());
        buf[148] = self.scs_reg;
        for &(kind, hole, off, aux, min, max) in &self.slots {
            let mut rec = [0u8; SLOT_LEN];
            rec[0] = kind as u8;
            rec[1] = hole;
            rec[4..8].copy_from_slice(&off.to_le_bytes());
            rec[8..12].copy_from_slice(&aux.to_le_bytes());
            rec[12..16].copy_from_slice(&min.to_le_bytes());
            rec[16..20].copy_from_slice(&max.to_le_bytes());
            buf.extend_from_slice(&rec);
        }
        buf.extend_from_slice(&self.template);
        buf
    }
}

#[test]
fn zc_validate_pow2_exact_oracle_all_six_targets() {
    let holes_32_16 = zc_pow2_holes(32, 16).unwrap();
    let mut out = [0u8; 128];

    // x86_64 (29 B): clang-19 -O2 zc_validate_pow2 (16, 8) -> (32, 16)
    let sc_x86 = SidecarBuilder::new(
        Arch::X86_64,
        from_hex("83e70f89f183e10731c04809f97401c348c1ee03488932b801000000c3"),
    )
    .slot(PatchSlotKind::X86Imm8Sx, 0, 2)
    .slot(PatchSlotKind::X86Imm8Sx, 1, 7)
    .slot(PatchSlotKind::X86Shift8, 2, 19)
    .build();
    let n = instantiate_stencil(&sc_x86, &holes_32_16, None, GateCfg::default(), &mut out).unwrap();
    assert_eq!(
        &out[..n],
        &from_hex("83e71f89f183e10f31c04809f97401c348c1ee04488932b801000000c3")[..]
    );

    // AArch64 (36 B): clang-19 -O2 zc_validate_pow2 (16, 8) -> (16, 32)
    let holes_16_32 = zc_pow2_holes(16, 32).unwrap();
    let sc_a64 = SidecarBuilder::new(
        Arch::AArch64,
        from_hex("1f0c0072e0031f2ac100005428084092880000b528fc43d320008052480000f9c0035fd6"),
    )
    .slot(PatchSlotKind::AArch64Bitmask13, 0, 0)
    .slot(PatchSlotKind::AArch64Bitmask13, 1, 12)
    .slot(PatchSlotKind::AArch64Shift6, 2, 20)
    .build();
    let n = instantiate_stencil(&sc_a64, &holes_16_32, None, GateCfg::default(), &mut out).unwrap();
    assert_eq!(
        &out[..n],
        &from_hex("1f0c0072e0031f2ac100005428104092880000b528fc45d320008052480000f9c0035fd6")[..]
    );

    // RV64 fixed-width -c default (36 B): (16, 8) -> (32, 16)
    let sc_rv64 = SidecarBuilder::new(
        Arch::Rv64,
        from_hex("9376f50013050000639c060093f675006398060093d535002330b6001305100067800000"),
    )
    .slot(PatchSlotKind::RiscvImm12, 0, 0)
    .slot(PatchSlotKind::RiscvImm12, 1, 12)
    .slot(PatchSlotKind::RiscvShamt, 2, 20)
    .build();
    let n = instantiate_stencil(&sc_rv64, &holes_32_16, None, GateCfg::default(), &mut out).unwrap();
    assert_eq!(
        &out[..n],
        &from_hex("9376f50113050000639c060093f6f5006398060093d545002330b6001305100067800000")[..]
    );

    // RV64C opt-in POL_RVC (22 B, 39% smaller): (16, 8) -> (32, 16)
    let sc_rv64c = SidecarBuilder::new(
        Arch::Rv64,
        from_hex("9376f500014599e693f6750081e68d810ce205458280"),
    )
    .policy(POL_RVC)
    .slot(PatchSlotKind::RiscvImm12, 0, 0)
    .slot(PatchSlotKind::RiscvImm12, 1, 8)
    .slot(PatchSlotKind::RiscvRvcShamt, 2, 14)
    .build();
    let n = instantiate_stencil(&sc_rv64c, &holes_32_16, None, GateCfg::default(), &mut out).unwrap();
    assert_eq!(
        &out[..n],
        &from_hex("9376f501014599e693f6f50081e691810ce205458280")[..]
    );

    // ARM32 (32 B): (16, 8) -> (32, 16)
    let sc_arm32 = SidecarBuilder::new(
        Arch::Arm32,
        from_hex("0f0000e2073001e2000093e10000a0e3a101a001000082050100a0031eff2fe1"),
    )
    .slot(PatchSlotKind::Arm32ModImm12, 0, 0)
    .slot(PatchSlotKind::Arm32ModImm12, 1, 4)
    .slot(PatchSlotKind::Arm32Shift5, 2, 16)
    .build();
    let n = instantiate_stencil(&sc_arm32, &holes_32_16, None, GateCfg::default(), &mut out).unwrap();
    assert_eq!(
        &out[..n],
        &from_hex("1f0000e20f3001e2000093e10000a0e32102a001000082050100a0031eff2fe1")[..]
    );

    // Thumb-2 (22 B, slot 2 sits inside `iteee ne` IT block at offset 10):
    // (16, 8) -> (32, 16)
    let sc_t2 = SidecarBuilder::new(
        Arch::Thumb2,
        from_hex("00f00f0001f00703184311bf0020c808106001207047"),
    )
    .slot(PatchSlotKind::Thumb2ModImm12, 0, 0)
    .slot(PatchSlotKind::Thumb2ModImm12, 1, 4)
    .slot(PatchSlotKind::Thumb16LsrsImm5, 2, 14)
    .build();
    let n = instantiate_stencil(&sc_t2, &holes_32_16, None, GateCfg::default(), &mut out).unwrap();
    assert_eq!(
        &out[..n],
        &from_hex("00f01f0001f00f03184311bf00200809106001207047")[..]
    );
    assert_eq!(sign_dispatch_ptr(Arch::Thumb2, 0x1000), 0x1001);
    assert_eq!(sign_dispatch_ptr(Arch::Arm32, 0x1000), 0x1000);
}

#[test]
fn atomic_paired_constant_codecs_across_isas() {
    let mut out = [0u8; 64];
    let target_k: i64 = 0x1234_5fff; // Bit 11 = 1 triggers RISC-V LUI carry!

    // RV64 LUI + ADDIW carry test
    let sc_rv = SidecarBuilder::new(
        Arch::Rv64,
        from_hex("b75534129b8585673345b50067800000"),
    )
    .paired_slot(PatchSlotKind::RiscvHi20Lo12Pair, 0, 0, 4)
    .build();
    let n = instantiate_stencil(&sc_rv, &[target_k], None, GateCfg::default(), &mut out).unwrap();
    assert_eq!(&out[..n], &from_hex("b76534129b85f5ff3345b50067800000")[..]);
    for &edge in &[0i64, 0x7ff, 0x800, -1, -2048, -2049, i32::MIN as i64, i32::MAX as i64] {
        let m = instantiate_stencil(&sc_rv, &[edge], None, GateCfg::default(), &mut out).unwrap();
        let lui = u32::from_le_bytes(out[0..4].try_into().unwrap());
        let addiw = u32::from_le_bytes(out[4..8].try_into().unwrap());
        assert_eq!(m, 16);
        assert_eq!(rv64_lui_addiw_value(lui, addiw), edge);
    }

    // AArch64 MOVZ + MOVK pair
    let sc_a64 = SidecarBuilder::new(
        Arch::AArch64,
        from_hex("08cf8a528846a272000008cac0035fd6"),
    )
    .paired_slot(PatchSlotKind::AArch64MoveWidePair, 0, 0, 4)
    .build();
    let n = instantiate_stencil(&sc_a64, &[target_k], None, GateCfg::default(), &mut out).unwrap();
    assert_eq!(&out[..n], &from_hex("e8ff8b528846a272000008cac0035fd6")[..]);

    // ARM32 MOVW + MOVT pair
    let sc_arm = SidecarBuilder::new(
        Arch::Arm32,
        from_hex("781605e3341241e3010020e01eff2fe1"),
    )
    .paired_slot(PatchSlotKind::Arm32MovWT, 0, 0, 4)
    .build();
    let n = instantiate_stencil(&sc_arm, &[target_k], None, GateCfg::default(), &mut out).unwrap();
    assert_eq!(&out[..n], &from_hex("ff1f05e3341241e3010020e01eff2fe1")[..]);

    // Thumb-2 MOVW + MOVT pair
    let sc_t2 = SidecarBuilder::new(Arch::Thumb2, from_hex("45f27861c1f2342148407047"))
        .paired_slot(PatchSlotKind::Thumb2MovWT, 0, 0, 4)
        .build();
    let n = instantiate_stencil(&sc_t2, &[target_k], None, GateCfg::default(), &mut out).unwrap();
    assert_eq!(&out[..n], &from_hex("45f6ff71c1f2342148407047")[..]);

    // x86_64 blinded imm64 pair: requires non-zero blinding key
    let tmpl_blind = [
        0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, // movabs rax, imm64
        0x48, 0xba, 0, 0, 0, 0, 0, 0, 0, 0, // movabs rdx, key64
        0x48, 0x31, 0xd0, // xor rax, rdx
        0xc3, // ret
    ];
    let sc_blind = SidecarBuilder::new(Arch::X86_64, tmpl_blind.to_vec())
        .paired_slot(PatchSlotKind::X86BlindedImm64Pair, 0, 2, 12)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_blind, &[0x1122_3344_5566_7788], None, GateCfg::default(), &mut out),
        Err(Reject::ZeroBlindingKey)
    );
    assert_eq!(
        instantiate_stencil(&sc_blind, &[0x1122_3344_5566_7788], Some(0), GateCfg::default(), &mut out),
        Err(Reject::ZeroBlindingKey)
    );
    let key = 0xfeed_face_cafe_babeu64;
    let val = 0x1122_3344_5566_7788i64;
    let n = instantiate_stencil(&sc_blind, &[val], Some(key), GateCfg::default(), &mut out).unwrap();
    assert_eq!(n, tmpl_blind.len());
    let lo = u64::from_le_bytes(out[2..10].try_into().unwrap());
    let hi = u64::from_le_bytes(out[12..20].try_into().unwrap());
    assert_eq!(hi, key);
    assert_eq!(lo ^ hi, val as u64);
}

#[test]
fn x86_kcfi_preamble_exclusion_and_negative_controls() {
    // Real clang-19 x86_64 KCFI+IBT stencil whose verified tag `0x80cdd471`
    // contains bytes `cd 80` (`int 0x80`) in little-endian at offset 14..16.
    let tmpl = from_hex(
        "9090909090909090909090b871d4cd80f30f1efa83e70f48c1ea03488d043ac3",
    );
    let sc_no_kcfi = SidecarBuilder::new(Arch::X86_64, tmpl.clone())
        .slot(PatchSlotKind::X86Imm8Sx, 0, 0x16)
        .slot(PatchSlotKind::X86Shift8, 1, 0x1a)
        .build();
    let mut out = [0u8; 64];

    // Without verified KCFI exclusion, `cd 80` in the tag bytes is rejected.
    assert_eq!(
        instantiate_stencil(&sc_no_kcfi, &[7, 5], None, GateCfg::default(), &mut out),
        Err(Reject::TrapInWindow)
    );

    // With verified KCFI+IBT preamble, exact match succeeds and matches clang.
    let sc_kcfi = SidecarBuilder::new(Arch::X86_64, tmpl.clone())
        .cfi(CFI_KCFI | CFI_CET_IBT)
        .slot(PatchSlotKind::X86Imm8Sx, 0, 0x16)
        .slot(PatchSlotKind::X86Shift8, 1, 0x1a)
        .build();
    let good_cfg = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 0x10,
            kcfi_tag: Some(0x80cd_d471),
            has_pac_unwind_cfa: false,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    let n = instantiate_stencil(&sc_kcfi, &[7, 5], None, good_cfg, &mut out).unwrap();
    assert_eq!(
        &out[..n],
        &from_hex("9090909090909090909090b871d4cd80f30f1efa83e70748c1ea05488d043ac3")[..]
    );

    // 1-bit KCFI tag flip fails closed.
    let bad_tag_cfg = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 0x10,
            kcfi_tag: Some(0x80cd_d470),
            has_pac_unwind_cfa: false,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    assert_eq!(
        instantiate_stencil(&sc_kcfi, &[7, 5], None, bad_tag_cfg, &mut out),
        Err(Reject::CfiPreamble)
    );

    // Missing `endbr64` fails closed.
    let mut no_endbr = tmpl.clone();
    no_endbr[0x10] = 0x90;
    let sc_no_endbr = SidecarBuilder::new(Arch::X86_64, no_endbr)
        .cfi(CFI_KCFI | CFI_CET_IBT)
        .slot(PatchSlotKind::X86Imm8Sx, 0, 0x16)
        .slot(PatchSlotKind::X86Shift8, 1, 0x1a)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_no_endbr, &[7, 5], None, good_cfg, &mut out),
        Err(Reject::CfiPreamble)
    );

    // Slot targeting KCFI tag byte or `endbr64` fails closed.
    let sc_clobber_tag = SidecarBuilder::new(Arch::X86_64, tmpl.clone())
        .cfi(CFI_KCFI | CFI_CET_IBT)
        .slot(PatchSlotKind::X86Imm8Sx, 0, 0x0e)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_clobber_tag, &[7], None, good_cfg, &mut out),
        Err(Reject::CfiPreamble)
    );
    let sc_clobber_endbr = SidecarBuilder::new(Arch::X86_64, tmpl.clone())
        .cfi(CFI_KCFI | CFI_CET_IBT)
        .slot(PatchSlotKind::X86Imm8Sx, 0, 0x11)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_clobber_endbr, &[7], None, good_cfg, &mut out),
        Err(Reject::CfiPreamble)
    );

    // Body `0f 05` (`syscall`) is still rejected with tag exclusion active.
    let mut body_trap = tmpl;
    body_trap[0x1b] = 0x0f;
    body_trap[0x1c] = 0x05;
    let sc_trap = SidecarBuilder::new(Arch::X86_64, body_trap)
        .cfi(CFI_KCFI | CFI_CET_IBT)
        .slot(PatchSlotKind::X86Imm8Sx, 0, 0x16)
        .slot(PatchSlotKind::X86Shift8, 1, 0x1a)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_trap, &[7, 5], None, good_cfg, &mut out),
        Err(Reject::TrapInWindow)
    );
}

#[test]
fn aarch64_rv64_and_arm32_cfi_and_unwind_policies() {
    let mut out = [0u8; 64];

    // AArch64 KCFI + PACIASP requires `DW_CFA_AARCH64_negate_ra_state` and
    // `DwarfEhFramePac`.
    let mut a64_pac = Vec::new();
    a64_pac.extend_from_slice(&0xdead_beefu32.to_le_bytes()); // [0..4) KCFI tag
    a64_pac.extend_from_slice(&0xd503_233fu32.to_le_bytes()); // [4..8) paciasp
    a64_pac.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // [8..12) ret

    let sc_pac_ok = SidecarBuilder::new(Arch::AArch64, a64_pac.clone())
        .cfi(CFI_KCFI | CFI_PAC)
        .unwind(UnwindFormat::DwarfEhFramePac)
        .build();
    let cfg_pac_ok = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 4,
            kcfi_tag: Some(0xdead_beef),
            has_pac_unwind_cfa: true,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    assert_eq!(instantiate_stencil(&sc_pac_ok, &[], None, cfg_pac_ok, &mut out), Ok(12));

    let cfg_pac_no_cfa = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 4,
            kcfi_tag: Some(0xdead_beef),
            has_pac_unwind_cfa: false,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    assert_eq!(
        instantiate_stencil(&sc_pac_ok, &[], None, cfg_pac_no_cfa, &mut out),
        Err(Reject::PacMissingUnwindCfa)
    );

    // RV64 KCFI rejects 2-byte RVC drift (`entry = 6` not 4B-aligned)
    let mut rv_drift = vec![0x01, 0x00]; // 2-byte c.nop prefix
    rv_drift.extend_from_slice(&0xcafe_babeu32.to_le_bytes());
    rv_drift.extend_from_slice(&0x0000_8067u32.to_le_bytes()); // ret
    let sc_rv_drift = SidecarBuilder::new(Arch::Rv64, rv_drift)
        .policy(POL_RVC)
        .cfi(CFI_KCFI)
        .build();
    let cfg_rv_drift = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 6,
            kcfi_tag: Some(0xcafe_babe),
            has_pac_unwind_cfa: false,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    assert_eq!(
        instantiate_stencil(&sc_rv_drift, &[], None, cfg_rv_drift, &mut out),
        Err(Reject::CfiPreamble)
    );

    // ARM32 rejects DWARF unwind format and rejects KCFI
    let sc_arm_bad_unwind = SidecarBuilder::new(Arch::Arm32, from_hex("1eff2fe1"))
        .unwind(UnwindFormat::DwarfEhFrame)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_arm_bad_unwind, GateCfg::default()).unwrap_err(),
        Reject::Arm32UnwindDisallowed
    );
    let sc_arm_kcfi = SidecarBuilder::new(Arch::Arm32, from_hex("1eff2fe1"))
        .cfi(CFI_KCFI)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_arm_kcfi, GateCfg::default()).unwrap_err(),
        Reject::BadCfiFlags
    );

    // ShadowCallStack register validation (`x18` on AArch64, `gp` (3) on RV64)
    let sc_scs_a64 = SidecarBuilder::new(Arch::AArch64, from_hex("c0035fd6"))
        .cfi(CFI_SCS)
        .scs_reg(18)
        .build();
    assert!(VerifiedSidecar::verify(&sc_scs_a64, GateCfg::default()).is_ok());
    let sc_scs_bad = SidecarBuilder::new(Arch::AArch64, from_hex("c0035fd6"))
        .cfi(CFI_SCS)
        .scs_reg(3)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_scs_bad, GateCfg::default()).unwrap_err(),
        Reject::BadScsReg
    );
}

#[test]
fn adversarial_sidecond_codec_it_block_trap_and_reach_rejections() {
    let mut out = [0u8; 256];

    // SideCond rejects non-power-of-two `align=3` (whose mask `2` is a valid
    // AArch64 bitmask!), plus 0 and > 4096.
    assert_eq!(zc_pow2_holes(3, 8), Err(Reject::SideCond));
    assert_eq!(zc_pow2_holes(0, 8), Err(Reject::SideCond));
    assert_eq!(zc_pow2_holes(8192, 8), Err(Reject::SideCond));

    // AArch64Bitmask13 rejects non-bitmasks `0` and `0b101` (5).
    let sc_a64 = SidecarBuilder::new(
        Arch::AArch64,
        from_hex("1f0c0072e0031f2ac100005428084092880000b528fc43d320008052480000f9c0035fd6"),
    )
    .slot(PatchSlotKind::AArch64Bitmask13, 0, 0)
    .slot(PatchSlotKind::AArch64Bitmask13, 1, 12)
    .slot(PatchSlotKind::AArch64Shift6, 2, 20)
    .build();
    assert_eq!(
        instantiate_stencil(&sc_a64, &[0, 7, 3], None, GateCfg::default(), &mut out),
        Err(Reject::NotEncodable)
    );
    assert_eq!(
        instantiate_stencil(&sc_a64, &[5, 7, 3], None, GateCfg::default(), &mut out),
        Err(Reject::NotEncodable)
    );

    // RVC `c.andi` rejects `align = 64` (mask 63 > signed 6-bit max 31), and
    // rejects RVC slot when `POL_RVC` policy bit is clear.
    let sc_rvc = SidecarBuilder::new(Arch::Rv64, from_hex("3d89133515008280"))
        .policy(POL_RVC)
        .slot(PatchSlotKind::RiscvRvcImm6, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_rvc, &[63], None, GateCfg::default(), &mut out),
        Err(Reject::Domain)
    );
    let sc_rvc_no_pol = SidecarBuilder::new(Arch::Rv64, from_hex("3d89133515008280"))
        .slot(PatchSlotKind::RiscvRvcImm6, 0, 0)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_rvc_no_pol, GateCfg::default()).unwrap_err(),
        Reject::KindArchMismatch
    );

    // ARM32 / Thumb-16 shift codecs reject 0 (encodes LSR #32).
    let sc_arm_sh = SidecarBuilder::new(
        Arch::Arm32,
        from_hex("0f0000e2073001e2000093e10000a0e3a101a001000082050100a0031eff2fe1"),
    )
    .slot(PatchSlotKind::Arm32Shift5, 0, 16)
    .build();
    assert_eq!(
        instantiate_stencil(&sc_arm_sh, &[0], None, GateCfg::default(), &mut out),
        Err(Reject::Domain)
    );

    // Thumb-2 slot overlapping `IT` instruction itself (offset 10) is rejected.
    let sc_it_overlap = SidecarBuilder::new(
        Arch::Thumb2,
        from_hex("00f00f0001f00703184311bf0020c808106001207047"),
    )
    .slot(PatchSlotKind::Thumb16LsrsImm5, 0, 10)
    .build();
    assert_eq!(
        instantiate_stencil(&sc_it_overlap, &[3], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );

    // Direct `verify_thumb2_it_blocks` rejection when a valid Thumb-16 `LSRS`
    // opcode is not present or a slot targets an IT instruction directly via
    // a 16-bit slot: verify `IT` overlap specifically with a synthetic T16
    // template containing an `IT` instruction at offset 0 and a slot at 0.
    // Even if codec checked first, `Thumb16LsrsImm5` rejects `0xbf11` as wrong
    // template shape, while `SlabRoPoolPtr32` overlapping `IT` at offset 0
    // reaches `verify_thumb2_it_blocks` and returns `ItBlockViolation`.
    let sc_it_ro = SidecarBuilder::new(Arch::Thumb2, from_hex("11bf0020c808106001207047"))
        .slot(PatchSlotKind::SlabRoPoolPtr32, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_it_ro, &[0x2000_bf11], None, GateCfg::default(), &mut out),
        Err(Reject::ItBlockViolation)
    );

    // > 128 slots rejected with `TooManySlots`.
    let mut b = SidecarBuilder::new(Arch::X86_64, vec![0x90; 256]);
    for i in 0..129u32 {
        b = b.slot(PatchSlotKind::X86Shift8, 0, i);
    }
    assert_eq!(
        VerifiedSidecar::verify(&b.build(), GateCfg::default()).unwrap_err(),
        Reject::TooManySlots
    );

    // Trap scans reject syscall/break opcodes on AArch64, RV64, ARM32, Thumb-2.
    let sc_a64_svc = SidecarBuilder::new(Arch::AArch64, from_hex("010000d4c0035fd6")).build();
    assert_eq!(
        instantiate_stencil(&sc_a64_svc, &[], None, GateCfg::default(), &mut out),
        Err(Reject::TrapInWindow)
    );
    let sc_rv_ecall = SidecarBuilder::new(Arch::Rv64, from_hex("7300000067800000")).build();
    assert_eq!(
        instantiate_stencil(&sc_rv_ecall, &[], None, GateCfg::default(), &mut out),
        Err(Reject::TrapInWindow)
    );
    let sc_rv_cebreak = SidecarBuilder::new(Arch::Rv64, from_hex("02908280"))
        .policy(POL_RVC)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_rv_cebreak, &[], None, GateCfg::default(), &mut out),
        Err(Reject::TrapInWindow)
    );
    let sc_arm_svc = SidecarBuilder::new(Arch::Arm32, from_hex("000000ef1eff2fe1")).build();
    assert_eq!(
        instantiate_stencil(&sc_arm_svc, &[], None, GateCfg::default(), &mut out),
        Err(Reject::TrapInWindow)
    );
    let sc_t2_bkpt = SidecarBuilder::new(Arch::Thumb2, from_hex("00be7047")).build();
    assert_eq!(
        instantiate_stencil(&sc_t2_bkpt, &[], None, GateCfg::default(), &mut out),
        Err(Reject::TrapInWindow)
    );

    // Per-ISA literal-pool reach checks.
    assert!(validate_literal_pool_reach(
        Arch::AArch64,
        LiteralLoadKind::AArch64LdrLiteral,
        0,
        (1 << 20) - 4
    )
    .is_ok());
    assert_eq!(
        validate_literal_pool_reach(Arch::AArch64, LiteralLoadKind::AArch64LdrLiteral, 0, 1 << 20),
        Err(Reject::LiteralReachExceeded)
    );
    assert!(validate_literal_pool_reach(
        Arch::AArch64,
        LiteralLoadKind::AArch64AdrpLdr,
        0,
        3 * (1 << 20)
    )
    .is_ok());
    assert!(validate_literal_pool_reach(Arch::Arm32, LiteralLoadKind::ArmPcRelLdr, 0, 4103).is_ok());
    assert_eq!(
        validate_literal_pool_reach(Arch::Arm32, LiteralLoadKind::ArmPcRelLdr, 0, 4104),
        Err(Reject::LiteralReachExceeded)
    );
    assert!(validate_literal_pool_reach(
        Arch::Thumb2,
        LiteralLoadKind::InlineImmediate,
        0,
        8 * (1 << 20)
    )
    .is_ok());
}

#[test]
fn header_and_slot_geometry_negative_controls() {
    let mut out = [0u8; 64];
    let base = SidecarBuilder::new(
        Arch::Rv64,
        from_hex("9376f50013050000639c060093f675006398060093d535002330b6001305100067800000"),
    )
    .slot(PatchSlotKind::RiscvImm12, 0, 0)
    .slot(PatchSlotKind::RiscvImm12, 1, 12)
    .build();

    assert_eq!(parse_header(&base[..HDR_LEN - 1]), Err(Reject::Truncated));

    let mut bad = base.clone();
    bad[0] = b'X';
    assert_eq!(parse_header(&bad), Err(Reject::BadMagic));

    let mut bad = base.clone();
    bad[8..12].copy_from_slice(&1u32.to_le_bytes());
    assert_eq!(parse_header(&bad), Err(Reject::BadVersion));

    let mut bad = base.clone();
    bad[12..14].copy_from_slice(&99u16.to_le_bytes());
    assert_eq!(parse_header(&bad), Err(Reject::BadArch));

    let mut bad = base.clone();
    bad[14] = 13;
    assert_eq!(parse_header(&bad), Err(Reject::BadPageLog2));

    let mut bad = base.clone();
    bad[15] = 9;
    assert_eq!(parse_header(&bad), Err(Reject::BadUnwindFormat));

    let mut bad = base.clone();
    bad[20..24].copy_from_slice(&0x8000_0000u32.to_le_bytes());
    assert_eq!(parse_header(&bad), Err(Reject::BadPolicyFlags));

    let mut bad = base.clone();
    bad[159] = 1;
    assert_eq!(parse_header(&bad), Err(Reject::ReservedNonZero));

    let mut bad = base.clone();
    bad.push(0);
    assert_eq!(parse_header(&bad), Err(Reject::CountMismatch));

    // Non-zero reserved byte inside slot descriptor fails closed.
    let mut bad = base.clone();
    bad[HDR_LEN + 2] = 1;
    assert_eq!(
        VerifiedSidecar::verify(&bad, GateCfg::default()).unwrap_err(),
        Reject::ReservedNonZero
    );

    // Unknown slot kind fails closed.
    let mut bad = base.clone();
    bad[HDR_LEN] = 0xff;
    assert_eq!(
        VerifiedSidecar::verify(&bad, GateCfg::default()).unwrap_err(),
        Reject::UnknownKind
    );

    // RV64 fixed-width `-c` rejects 2-byte aligned RiscvImm12 slot.
    let sc_rv_misalign = SidecarBuilder::new(
        Arch::Rv64,
        from_hex("9376f50013050000639c060093f67500"),
    )
    .slot(PatchSlotKind::RiscvImm12, 0, 2)
    .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_rv_misalign, GateCfg::default()).unwrap_err(),
        Reject::SlotMisaligned
    );

    // Overlapping / unsorted / OOB slots fail closed.
    let sc_overlap = SidecarBuilder::new(
        Arch::Rv64,
        from_hex("9376f50013050000639c060093f67500"),
    )
    .slot(PatchSlotKind::RiscvImm12, 0, 0)
    .slot(PatchSlotKind::RiscvImm12, 1, 0)
    .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_overlap, GateCfg::default()).unwrap_err(),
        Reject::SlotOverlap
    );
    let sc_unsorted = SidecarBuilder::new(
        Arch::Rv64,
        from_hex("9376f50013050000639c060093f67500"),
    )
    .slot(PatchSlotKind::RiscvImm12, 0, 12)
    .slot(PatchSlotKind::RiscvImm12, 1, 0)
    .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_unsorted, GateCfg::default()).unwrap_err(),
        Reject::SlotOverlap
    );
    let sc_oob = SidecarBuilder::new(Arch::Rv64, from_hex("9376f500"))
        .slot(PatchSlotKind::RiscvImm12, 0, 4)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_oob, GateCfg::default()).unwrap_err(),
        Reject::SlotOob
    );

    // Missing hole index and undersized output buffer fail closed.
    let verified = VerifiedSidecar::verify(&base, GateCfg::default()).unwrap();
    assert_eq!(verified.instantiate(&[15], None, &mut out), Err(Reject::HoleIdx));
    let mut tiny = [0u8; 4];
    assert_eq!(verified.instantiate(&[15, 7], None, &mut tiny), Err(Reject::OutTooSmall));
}

#[test]
fn wide_unsigned_signed_and_remaining_codecs_and_two_phase_reuse() {
    let mut out = [0u8; 64];

    // Full-width u32 values >= 0x8000_0000 in AArch64MoveWidePair, Arm32MovWT,
    // Thumb2MovWT, and SlabRoPoolPtr32.
    let high_u32: i64 = 0xf00d_cafe;
    let sc_a64_mw = SidecarBuilder::new(
        Arch::AArch64,
        from_hex("08cf8a528846a272000008cac0035fd6"),
    )
    .paired_slot(PatchSlotKind::AArch64MoveWidePair, 0, 0, 4)
    .build();
    let n = instantiate_stencil(&sc_a64_mw, &[high_u32], None, GateCfg::default(), &mut out).unwrap();
    assert_eq!(n, 16);

    let sc_arm_mw = SidecarBuilder::new(
        Arch::Arm32,
        from_hex("781605e3341241e3010020e01eff2fe1"),
    )
    .paired_slot(PatchSlotKind::Arm32MovWT, 0, 0, 4)
    .build();
    assert_eq!(
        instantiate_stencil(&sc_arm_mw, &[high_u32], None, GateCfg::default(), &mut out),
        Ok(16)
    );

    let sc_t2_mw = SidecarBuilder::new(Arch::Thumb2, from_hex("45f27861c1f2342148407047"))
        .paired_slot(PatchSlotKind::Thumb2MovWT, 0, 0, 4)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_t2_mw, &[high_u32], None, GateCfg::default(), &mut out),
        Ok(12)
    );

    // 64-bit AArch64Bitmask13 with bit 63 set
    // (`-16i64 == 0xffff_ffff_ffff_fff0`).
    let sc_a64_neg = SidecarBuilder::new(
        Arch::AArch64,
        from_hex("28084092c0035fd6"), // and x8, x1, #7; ret
    )
    .slot(PatchSlotKind::AArch64Bitmask13, 0, 0)
    .build();
    assert_eq!(
        instantiate_stencil(&sc_a64_neg, &[-16i64], None, GateCfg::default(), &mut out),
        Ok(8)
    );

    // AArch64MoveWide16, AArch64Imm12, Thumb2Shamt32Comp, and negative
    // RiscvImm12 / RiscvRvcImm6.
    let sc_a64_imm12 = SidecarBuilder::new(
        Arch::AArch64,
        from_hex("00040091c0035fd6"), // add x0, x0, #1; ret
    )
    .slot(PatchSlotKind::AArch64Imm12, 0, 0)
    .build();
    assert_eq!(
        instantiate_stencil(&sc_a64_imm12, &[4095], None, GateCfg::default(), &mut out),
        Ok(8)
    );
    assert_eq!(
        instantiate_stencil(&sc_a64_imm12, &[4096], None, GateCfg::default(), &mut out),
        Err(Reject::Domain)
    );

    let sc_a64_mw16 = SidecarBuilder::new(
        Arch::AArch64,
        from_hex("000080d2c0035fd6"), // movz x0, #0; ret
    )
    .slot(PatchSlotKind::AArch64MoveWide16, 0, 0)
    .build();
    assert_eq!(
        instantiate_stencil(&sc_a64_mw16, &[0xabcd], None, GateCfg::default(), &mut out),
        Ok(8)
    );

    let sc_t2_comp = SidecarBuilder::new(
        Arch::Thumb2,
        from_hex("4fea00007047"), // lsl.w r0, r0, #0; bx lr
    )
    .slot(PatchSlotKind::Thumb2Shamt32Comp, 0, 0)
    .build();
    assert_eq!(
        instantiate_stencil(&sc_t2_comp, &[3], None, GateCfg::default(), &mut out),
        Ok(6)
    );
    assert_eq!(
        instantiate_stencil(&sc_t2_comp, &[0], None, GateCfg::default(), &mut out),
        Err(Reject::Domain)
    );

    let sc_rv_neg = SidecarBuilder::new(Arch::Rv64, from_hex("9376f50067800000"))
        .slot(PatchSlotKind::RiscvImm12, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_rv_neg, &[-2048], None, GateCfg::default(), &mut out),
        Ok(8)
    );
    assert_eq!(
        instantiate_stencil(&sc_rv_neg, &[-2049], None, GateCfg::default(), &mut out),
        Err(Reject::Domain)
    );

    let sc_rvc_neg = SidecarBuilder::new(Arch::Rv64, from_hex("3d89133515008280"))
        .policy(POL_RVC)
        .slot(PatchSlotKind::RiscvRvcImm6, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_rvc_neg, &[-32], None, GateCfg::default(), &mut out),
        Ok(8)
    );
    assert_eq!(
        instantiate_stencil(&sc_rvc_neg, &[-33], None, GateCfg::default(), &mut out),
        Err(Reject::Domain)
    );

    // Zero-slot x86 stencil containing `0f 05` (`syscall`) is rejected.
    let sc_x86_zero_slot_trap = SidecarBuilder::new(Arch::X86_64, from_hex("0f05c3")).build();
    assert_eq!(
        instantiate_stencil(&sc_x86_zero_slot_trap, &[], None, GateCfg::default(), &mut out),
        Err(Reject::TrapInWindow)
    );

    // Two-phase VerifiedSidecar reuse across multiple power-of-two configs.
    let sc_rv64 = SidecarBuilder::new(
        Arch::Rv64,
        from_hex("9376f50013050000639c060093f675006398060093d535002330b6001305100067800000"),
    )
    .slot(PatchSlotKind::RiscvImm12, 0, 0)
    .slot(PatchSlotKind::RiscvImm12, 1, 12)
    .slot(PatchSlotKind::RiscvShamt, 2, 20)
    .build();
    let verified = VerifiedSidecar::verify(&sc_rv64, GateCfg::default()).unwrap();
    for align in [1u64, 2, 8, 64, 2048] {
        for elem in [1u64, 4, 16, 1024] {
            let holes = zc_pow2_holes(align, elem).unwrap();
            assert_eq!(verified.instantiate(&holes, None, &mut out), Ok(36));
        }
    }
}

#[test]
fn gate1_adversarial_codec_it_reach_and_sidecar_regressions() {
    let mut out = [0u8; 128];

    // 1. Exhaustive 12-bit round-trip for T32 ThumbExpandImm (including all
    //    255 `0xXY00XY00` constants) and A32 modified immediates.
    assert_eq!(t2_encode_modimm(0xab00_ab00), Some(0x2ab));
    assert_eq!(t2_decode_modimm(0x2ab), 0xab00_ab00);
    for x in 0..4096u32 {
        let v = t2_decode_modimm(x);
        let enc = t2_encode_modimm(v).expect("valid ThumbExpandImm must encode");
        assert!(enc < 4096);
        assert_eq!(t2_decode_modimm(enc), v);

        let av = arm_decode_modimm(x);
        let aenc = arm_encode_modimm(av).expect("valid A32 modimm must encode");
        assert!(aenc < 4096);
        assert_eq!(arm_decode_modimm(aenc), av);
    }

    // 2. X86BlindedImm64Pair opcode overlap and CFI preamble overlap checks.
    let tmpl_blind_overlap = [
        0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0x48, 0xba, // aux = off + 8 overlaps!
        0, 0, 0, 0, 0, 0, 0, 0, 0xc3,
    ];
    let sc_blind_aux_overlap = SidecarBuilder::new(Arch::X86_64, tmpl_blind_overlap.to_vec())
        .paired_slot(PatchSlotKind::X86BlindedImm64Pair, 0, 2, 10)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_blind_aux_overlap, GateCfg::default()).unwrap_err(),
        Reject::SlotOverlap
    );

    let tmpl_blind_prev_clobber = [
        0x83, 0xe7, 0x0f, // earlier slot at off=2 ends at 3
        0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, // movabs at 3..5, imm at 5..13
        0x48, 0xba, 0, 0, 0, 0, 0, 0, 0, 0, 0xc3,
    ];
    let sc_blind_prev_clobber =
        SidecarBuilder::new(Arch::X86_64, tmpl_blind_prev_clobber.to_vec())
            .slot(PatchSlotKind::X86Imm8Sx, 0, 2)
            .paired_slot(PatchSlotKind::X86BlindedImm64Pair, 1, 4, 14)
            .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_blind_prev_clobber, GateCfg::default()).unwrap_err(),
        Reject::SlotOverlap
    );

    let sc_blind_off_lt2 = SidecarBuilder::new(Arch::X86_64, vec![0x90; 24])
        .paired_slot(PatchSlotKind::X86BlindedImm64Pair, 0, 1, 12)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_blind_off_lt2, GateCfg::default()).unwrap_err(),
        Reject::TemplateShape
    );

    // 3. Thumb2MovWT rejects B.W/BL (`h2[15] == 1`) and `Rd in {13, 15}`.
    let sc_t2_branch = SidecarBuilder::new(Arch::Thumb2, from_hex("45f278e1c1f234217047"))
        .paired_slot(PatchSlotKind::Thumb2MovWT, 0, 0, 4)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_t2_branch, &[0x1234], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );
    let sc_t2_rd15 = SidecarBuilder::new(Arch::Thumb2, from_hex("45f2786fc1f2342f7047"))
        .paired_slot(PatchSlotKind::Thumb2MovWT, 0, 0, 4)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_t2_rd15, &[0x1234], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );

    // 4. ARM32 codecs reject `cond == 0xf`, non-modimm `MOVW`/`NOP`, and
    //    mismatched condition codes across MOVW/MOVT.
    let sc_arm_cond_f = SidecarBuilder::new(Arch::Arm32, from_hex("0f0000f21eff2fe1"))
        .slot(PatchSlotKind::Arm32ModImm12, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_arm_cond_f, &[7], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );
    let sc_arm_nop_as_modimm = SidecarBuilder::new(Arch::Arm32, from_hex("00f020e31eff2fe1"))
        .slot(PatchSlotKind::Arm32ModImm12, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_arm_nop_as_modimm, &[7], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );
    let sc_arm_sh_cond_f = SidecarBuilder::new(Arch::Arm32, from_hex("a101a0f11eff2fe1"))
        .slot(PatchSlotKind::Arm32Shift5, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_arm_sh_cond_f, &[3], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );
    let sc_arm_mw_mismatch =
        SidecarBuilder::new(Arch::Arm32, from_hex("78160503341241131eff2fe1"))
            .paired_slot(PatchSlotKind::Arm32MovWT, 0, 0, 4)
            .build();
    assert_eq!(
        instantiate_stencil(&sc_arm_mw_mismatch, &[0x1234], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );

    // 5. Thumb-2 IT-block validator rejects injected IT or width flip outside
    //    original IT blocks, UNPREDICTABLE IT headers, and unaligned templates.
    let sc_t2_inject_it = SidecarBuilder::new(Arch::Thumb2, from_hex("002001207047"))
        .slot(PatchSlotKind::SlabRoPoolPtr32, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_t2_inject_it, &[0x2001_bf18], None, GateCfg::default(), &mut out),
        Err(Reject::ItBlockViolation)
    );
    assert_eq!(
        instantiate_stencil(&sc_t2_inject_it, &[0x0000_f000], None, GateCfg::default(), &mut out),
        Err(Reject::ItBlockViolation)
    );
    let sc_t2_unpred_it_f = SidecarBuilder::new(Arch::Thumb2, from_hex("f8bf00207047")).build();
    assert_eq!(
        instantiate_stencil(&sc_t2_unpred_it_f, &[], None, GateCfg::default(), &mut out),
        Err(Reject::ItBlockViolation)
    );
    let sc_t2_unpred_it_e = SidecarBuilder::new(Arch::Thumb2, from_hex("ecbf002001207047")).build();
    assert_eq!(
        instantiate_stencil(&sc_t2_unpred_it_e, &[], None, GateCfg::default(), &mut out),
        Err(Reject::ItBlockViolation)
    );
    let sc_a64_unaligned_len = SidecarBuilder::new(Arch::AArch64, vec![0; 6]).build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_a64_unaligned_len, GateCfg::default()).unwrap_err(),
        Reject::TemplateShape
    );
    let sc_t2_unaligned_len = SidecarBuilder::new(Arch::Thumb2, vec![0; 3]).build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_t2_unaligned_len, GateCfg::default()).unwrap_err(),
        Reject::TemplateShape
    );

    // 6. Literal-pool reach: IA-32 rejects X86RipRel; AArch64AdrpLdr checks
    //    signed 21-bit page delta; RV64 RiscvAuipcLoad rejects carry-wrap.
    assert_eq!(
        validate_literal_pool_reach(Arch::X86_32, LiteralLoadKind::X86RipRel, 0, 64),
        Err(Reject::KindArchMismatch)
    );
    assert_eq!(
        validate_literal_pool_reach(Arch::AArch64, LiteralLoadKind::AArch64AdrpLdr, 4, 1 << 32),
        Err(Reject::LiteralReachExceeded)
    );
    assert!(validate_literal_pool_reach(
        Arch::AArch64,
        LiteralLoadKind::AArch64AdrpLdr,
        0,
        (1 << 32) - 8
    )
    .is_ok());
    assert_eq!(
        validate_literal_pool_reach(
            Arch::AArch64,
            LiteralLoadKind::AArch64AdrpLdr,
            0,
            (1 << 32) - 1
        ),
        Err(Reject::LiteralReachExceeded)
    );
    assert_eq!(
        validate_literal_pool_reach(Arch::AArch64, LiteralLoadKind::AArch64AdrpLdr, 0, 4),
        Err(Reject::LiteralReachExceeded)
    );
    assert!(validate_literal_pool_reach(
        Arch::Rv64,
        LiteralLoadKind::RiscvAuipcLoad,
        0,
        0x7fff_f7ff
    )
    .is_ok());
    assert_eq!(
        validate_literal_pool_reach(Arch::Rv64, LiteralLoadKind::RiscvAuipcLoad, 0, 0x7fff_f800),
        Err(Reject::LiteralReachExceeded)
    );
    assert!(validate_literal_pool_reach(
        Arch::Rv64,
        LiteralLoadKind::RiscvAuipcLoad,
        0x8000_0800,
        0
    )
    .is_ok());
    assert_eq!(
        validate_literal_pool_reach(Arch::Rv64, LiteralLoadKind::RiscvAuipcLoad, 0x8000_0801, 0),
        Err(Reject::LiteralReachExceeded)
    );

    // 7. RiscvShamt funct6 validation (rejects Zbb `clz`) and AArch64MoveWide16
    //    unallocated 32-bit `hw >= 2`.
    let sc_rv_zbb = SidecarBuilder::new(Arch::Rv64, from_hex("1315056067800000"))
        .slot(PatchSlotKind::RiscvShamt, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_rv_zbb, &[3], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );
    let sc_a64_mw16_bad_hw = SidecarBuilder::new(Arch::AArch64, from_hex("0000c052c0035fd6"))
        .slot(PatchSlotKind::AArch64MoveWide16, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_a64_mw16_bad_hw, &[1], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );

    // 8. `a64_decode_bitmask` fails closed without panic on out-of-range
    //    inputs.
    assert_eq!(a64_decode_bitmask(2, 0, 0, true), None);
    assert_eq!(a64_decode_bitmask(2, 0, 0, false), None);
    assert_eq!(a64_decode_bitmask(u32::MAX, 0, 0, true), None);
    assert_eq!(a64_decode_bitmask(0, 64, 0, true), None);
    assert_eq!(a64_decode_bitmask(0, 0, 64, true), None);
    assert_eq!(a64_decode_bitmask(1, 0, 0, false), None);

    // 9. Arch-mismatched UnwindFormat and non-zero unused Slot.aux rejected.
    let sc_bad_exidx = SidecarBuilder::new(Arch::X86_64, vec![0xc3])
        .unwind(UnwindFormat::ArmExidxLeafOnly)
        .build();
    assert_eq!(parse_header(&sc_bad_exidx), Err(Reject::BadUnwindFormat));
    let sc_bad_pac_unwind = SidecarBuilder::new(Arch::Rv64, from_hex("67800000"))
        .unwind(UnwindFormat::DwarfEhFramePac)
        .build();
    assert_eq!(parse_header(&sc_bad_pac_unwind), Err(Reject::BadUnwindFormat));

    let sc_unused_aux = SidecarBuilder::new(Arch::Rv64, from_hex("9376f50067800000"))
        .paired_slot(PatchSlotKind::RiscvImm12, 0, 0, 4)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_unused_aux, GateCfg::default()).unwrap_err(),
        Reject::ReservedNonZero
    );
}

#[test]
fn gate1_r2_varwidth_boundaries_pac_traps_kcfi_excl_and_remaining_isas() {
    let mut out = [0u8; 128];

    // 1. Variable-width instruction-boundary checks for Thumb-2 and RISC-V
    //    `POL_RVC`: reject mid-instruction and cross-instruction slots plus
    //    truncated or >32-bit encodings.
    let sc_t2_mid16 = SidecarBuilder::new(Arch::Thumb2, from_hex("00f00f087047"))
        .slot(PatchSlotKind::Thumb16LsrsImm5, 0, 2)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_t2_mid16, GateCfg::default()).unwrap_err(),
        Reject::SlotMisaligned
    );

    let sc_t2_straddle32 = SidecarBuilder::new(Arch::Thumb2, from_hex("00f000f000207047"))
        .slot(PatchSlotKind::Thumb2ModImm12, 0, 2)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_t2_straddle32, GateCfg::default()).unwrap_err(),
        Reject::SlotMisaligned
    );

    let sc_t2_trunc32 = SidecarBuilder::new(Arch::Thumb2, from_hex("704700f0")).build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_t2_trunc32, GateCfg::default()).unwrap_err(),
        Reject::TemplateShape
    );

    let sc_rvc_mid32 = SidecarBuilder::new(Arch::Rv64, from_hex("373513008280"))
        .policy(POL_RVC)
        .slot(PatchSlotKind::RiscvImm12, 0, 2)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_rvc_mid32, GateCfg::default()).unwrap_err(),
        Reject::SlotMisaligned
    );

    let sc_rvc_gt32 = SidecarBuilder::new(Arch::Rv64, from_hex("1f008280"))
        .policy(POL_RVC)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_rvc_gt32, GateCfg::default()).unwrap_err(),
        Reject::TemplateShape
    );

    let sc_rvc_trunc32 = SidecarBuilder::new(Arch::Rv64, from_hex("82801300"))
        .policy(POL_RVC)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_rvc_trunc32, GateCfg::default()).unwrap_err(),
        Reject::TemplateShape
    );

    // 2. AArch64 PAC + `UnwindFormat::NoneOrAbort` succeeds with
    //    `has_pac_unwind_cfa == false`, while `DwarfEhFrame` fails closed.
    let mut a64_pac = Vec::new();
    a64_pac.extend_from_slice(&0xdead_beefu32.to_le_bytes());
    a64_pac.extend_from_slice(&0xd503_233fu32.to_le_bytes()); // paciasp
    a64_pac.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
    let sc_pac_abort = SidecarBuilder::new(Arch::AArch64, a64_pac.clone())
        .cfi(CFI_KCFI | CFI_PAC)
        .unwind(UnwindFormat::NoneOrAbort)
        .build();
    let cfg_no_cfa = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 4,
            kcfi_tag: Some(0xdead_beef),
            has_pac_unwind_cfa: false,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    assert_eq!(
        instantiate_stencil(&sc_pac_abort, &[], None, cfg_no_cfa, &mut out),
        Ok(12)
    );
    let sc_pac_plain_eh = SidecarBuilder::new(Arch::AArch64, a64_pac)
        .cfi(CFI_KCFI | CFI_PAC)
        .unwind(UnwindFormat::DwarfEhFrame)
        .build();
    let cfg_with_cfa = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 4,
            kcfi_tag: Some(0xdead_beef),
            has_pac_unwind_cfa: true,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    assert_eq!(
        instantiate_stencil(&sc_pac_plain_eh, &[], None, cfg_with_cfa, &mut out),
        Err(Reject::PacMissingUnwindCfa)
    );

    // 3. ARM32 and Thumb-2 `HVC`, `SMC`, and ARMv8 `HLT` traps fail closed.
    for hex in ["700040e11eff2fe1", "700060e11eff2fe1", "700000e11eff2fe1"] {
        let sc = SidecarBuilder::new(Arch::Arm32, from_hex(hex)).build();
        assert_eq!(
            instantiate_stencil(&sc, &[], None, GateCfg::default(), &mut out),
            Err(Reject::TrapInWindow)
        );
    }
    for hex in ["80ba7047", "e0f700807047", "f0f700807047"] {
        let sc = SidecarBuilder::new(Arch::Thumb2, from_hex(hex)).build();
        assert_eq!(
            instantiate_stencil(&sc, &[], None, GateCfg::default(), &mut out),
            Err(Reject::TrapInWindow)
        );
    }

    // 4. Verified AArch64 and RV64 KCFI tags matching trap bit patterns are
    //    excluded from `trap_scan`, while unverified tags or body traps fail.
    let mut a64_tag_trap = Vec::new();
    a64_tag_trap.extend_from_slice(&0xd400_0001u32.to_le_bytes()); // tag == svc #0
    a64_tag_trap.extend_from_slice(&0xd503_245fu32.to_le_bytes()); // bti c
    a64_tag_trap.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // ret
    let sc_a64_no_kcfi = SidecarBuilder::new(Arch::AArch64, a64_tag_trap.clone()).build();
    assert_eq!(
        instantiate_stencil(&sc_a64_no_kcfi, &[], None, GateCfg::default(), &mut out),
        Err(Reject::TrapInWindow)
    );
    let sc_a64_kcfi = SidecarBuilder::new(Arch::AArch64, a64_tag_trap.clone())
        .cfi(CFI_KCFI | CFI_BTI)
        .build();
    let cfg_a64_tag = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 4,
            kcfi_tag: Some(0xd400_0001),
            has_pac_unwind_cfa: false,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    assert_eq!(
        instantiate_stencil(&sc_a64_kcfi, &[], None, cfg_a64_tag, &mut out),
        Ok(12)
    );
    let mut a64_body_trap = a64_tag_trap;
    a64_body_trap[8..12].copy_from_slice(&0xd400_0001u32.to_le_bytes());
    let sc_a64_body_trap = SidecarBuilder::new(Arch::AArch64, a64_body_trap)
        .cfi(CFI_KCFI | CFI_BTI)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_a64_body_trap, &[], None, cfg_a64_tag, &mut out),
        Err(Reject::TrapInWindow)
    );

    let mut rv_tag_trap = Vec::new();
    rv_tag_trap.extend_from_slice(&0x9002_0073u32.to_le_bytes()); // tag contains c.ebreak
    rv_tag_trap.extend_from_slice(&0x8082u16.to_le_bytes()); // c.ret
    let sc_rv_no_kcfi = SidecarBuilder::new(Arch::Rv64, rv_tag_trap.clone())
        .policy(POL_RVC)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_rv_no_kcfi, &[], None, GateCfg::default(), &mut out),
        Err(Reject::TrapInWindow)
    );
    let sc_rv_kcfi = SidecarBuilder::new(Arch::Rv64, rv_tag_trap)
        .policy(POL_RVC)
        .cfi(CFI_KCFI)
        .build();
    let cfg_rv_tag = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 4,
            kcfi_tag: Some(0x9002_0073),
            has_pac_unwind_cfa: false,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    assert_eq!(
        instantiate_stencil(&sc_rv_kcfi, &[], None, cfg_rv_tag, &mut out),
        Ok(6)
    );

    // 5. Coverage for Arch::Rv32, RiscvHi20Lo12Pair `addi` carry-wrap on
    //    Arch::Rv64, Arch::X86_32, X86Imm32/Disp32/Imm64, and positive
    //    SlabRoPoolPtr64/32.
    let sc_rv32 = SidecarBuilder::new(
        Arch::Rv32,
        from_hex("9376f50093d53500b75534129385856767800000"),
    )
    .slot(PatchSlotKind::RiscvImm12, 0, 0)
    .slot(PatchSlotKind::RiscvShamt, 1, 4)
    .paired_slot(PatchSlotKind::RiscvHi20Lo12Pair, 2, 8, 12)
    .build();
    assert_eq!(
        instantiate_stencil(&sc_rv32, &[31, 31, 0x7fff_f800], None, GateCfg::default(), &mut out),
        Ok(20)
    );
    assert_eq!(
        instantiate_stencil(&sc_rv32, &[31, 32, 0x1234], None, GateCfg::default(), &mut out),
        Err(Reject::Domain)
    );
    // RV32 RiscvShamt rejects bit-25 set; RV32 RiscvHi20Lo12Pair rejects addiw.
    let sc_rv32_sh_bit25 = SidecarBuilder::new(Arch::Rv32, from_hex("93d5050267800000"))
        .slot(PatchSlotKind::RiscvShamt, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_rv32_sh_bit25, &[3], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );
    let sc_rv32_addiw = SidecarBuilder::new(Arch::Rv32, from_hex("b75534129b85856767800000"))
        .paired_slot(PatchSlotKind::RiscvHi20Lo12Pair, 0, 0, 4)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_rv32_addiw, &[0x1234], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );
    // RV64 RiscvHi20Lo12Pair with `addi` accepts 0x7fff_f7ff and rejects
    // 0x7fff_f800 (64-bit sign-extension carry wrap).
    let sc_rv64_addi = SidecarBuilder::new(Arch::Rv64, from_hex("b75534129385856767800000"))
        .paired_slot(PatchSlotKind::RiscvHi20Lo12Pair, 0, 0, 4)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_rv64_addi, &[0x7fff_f7ff], None, GateCfg::default(), &mut out),
        Ok(12)
    );
    assert_eq!(
        instantiate_stencil(&sc_rv64_addi, &[0x7fff_f800], None, GateCfg::default(), &mut out),
        Err(Reject::DecodeMismatch)
    );

    // Arch::X86_32 ENDBR32 + 31-bit shift cap + X86Imm64 rejection.
    let sc_x86_32 = SidecarBuilder::new(Arch::X86_32, from_hex("f30f1efbc1e803b800000000c3"))
        .cfi(CFI_CET_IBT)
        .slot(PatchSlotKind::X86Shift8, 0, 6)
        .slot(PatchSlotKind::X86Imm32, 1, 8)
        .build();
    let cfg_x86_32 = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 0,
            kcfi_tag: None,
            has_pac_unwind_cfa: false,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    assert_eq!(
        instantiate_stencil(&sc_x86_32, &[31, -42], None, cfg_x86_32, &mut out),
        Ok(13)
    );
    assert_eq!(
        instantiate_stencil(&sc_x86_32, &[32, -42], None, cfg_x86_32, &mut out),
        Err(Reject::Domain)
    );
    let sc_x86_32_imm64 = SidecarBuilder::new(Arch::X86_32, vec![0x90; 16])
        .slot(PatchSlotKind::X86Imm64, 0, 0)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_x86_32_imm64, GateCfg::default()).unwrap_err(),
        Reject::KindArchMismatch
    );

    // X86Imm32, X86Disp32, X86Imm64, and positive SlabRoPoolPtr64 / Ptr32.
    let sc_x86_64_imms = SidecarBuilder::new(
        Arch::X86_64,
        from_hex("b800000000e90000000048b80000000000000000c3"),
    )
    .slot(PatchSlotKind::X86Imm32, 0, 1)
    .slot(PatchSlotKind::X86Disp32, 1, 6)
    .slot(PatchSlotKind::X86Imm64, 2, 12)
    .build();
    let n = instantiate_stencil(
        &sc_x86_64_imms,
        &[0x1234_5678, -16, 0x0123_4567_89ab_cdef],
        None,
        GateCfg::default(),
        &mut out,
    )
    .unwrap();
    assert_eq!(n, 21);
    assert_eq!(&out[1..5], &0x1234_5678u32.to_le_bytes());
    assert_eq!(&out[6..10], &(-16i32).to_le_bytes());
    assert_eq!(&out[12..20], &0x0123_4567_89ab_cdefu64.to_le_bytes());

    let sc_pool64 = SidecarBuilder::new(Arch::X86_64, vec![0u8; 8])
        .slot(PatchSlotKind::SlabRoPoolPtr64, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_pool64, &[0x0000_7fff_1234_5678], None, GateCfg::default(), &mut out),
        Ok(8)
    );
    assert_eq!(&out[0..8], &0x0000_7fff_1234_5678u64.to_le_bytes());

    let sc_pool32 = SidecarBuilder::new(Arch::Arm32, vec![0u8; 4])
        .slot(PatchSlotKind::SlabRoPoolPtr32, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_pool32, &[0x8000_1234], None, GateCfg::default(), &mut out),
        Ok(4)
    );
    assert_eq!(&out[0..4], &0x8000_1234u32.to_le_bytes());
}

#[test]
fn gate1_r3_kcfi_oob_arm32_traps_movwt_it_reach_and_rvc_regressions() {
    let mut out = [0u8; 128];

    // 1. RISC-V KCFI rejects `entry == bytes.len()` (no executable bytes after
    //    the tag).
    let sc_rv_empty_body = SidecarBuilder::new(Arch::Rv64, 0xcafe_babeu32.to_le_bytes().to_vec())
        .cfi(CFI_KCFI)
        .build();
    let cfg_rv_oob = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 4,
            kcfi_tag: Some(0xcafe_babe),
            has_pac_unwind_cfa: false,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    assert_eq!(
        VerifiedSidecar::verify(&sc_rv_empty_body, cfg_rv_oob).unwrap_err(),
        Reject::CfiPreamble
    );

    // 2. ARM32 `trap_scan` rejects non-AL (`cond in 0x0..=0xd`) BKPT and HLT.
    for hex in ["700020011eff2fe1", "700000111eff2fe1"] {
        let sc = SidecarBuilder::new(Arch::Arm32, from_hex(hex)).build();
        assert_eq!(
            instantiate_stencil(&sc, &[], None, GateCfg::default(), &mut out),
            Err(Reject::TrapInWindow)
        );
    }

    // 3. Thumb-2 `Thumb2MovWT` paired `IT`-block predication matching and
    //    nested `IT` rejection in `orig`.
    //    - `ITT NE` (`1cbf`): both `movwne` and `movtne` have `(0, NE)` -> Ok!
    let sc_t2_itt_ok =
        SidecarBuilder::new(Arch::Thumb2, from_hex("1cbf45f27861c1f234217047"))
            .paired_slot(PatchSlotKind::Thumb2MovWT, 0, 2, 6)
            .build();
    assert_eq!(
        instantiate_stencil(&sc_t2_itt_ok, &[0x1234_5fff], None, GateCfg::default(), &mut out),
        Ok(12)
    );
    //    - `ITE NE` (`14bf`): `movwne` (NE) + `movteq` (EQ) -> torn!
    let sc_t2_ite_torn =
        SidecarBuilder::new(Arch::Thumb2, from_hex("14bf45f27861c1f234217047"))
            .paired_slot(PatchSlotKind::Thumb2MovWT, 0, 2, 6)
            .build();
    assert_eq!(
        instantiate_stencil(&sc_t2_ite_torn, &[0x1234_5fff], None, GateCfg::default(), &mut out),
        Err(Reject::ItBlockViolation)
    );
    //    - `IT NE` (`18bf`): `movwne` inside IT, `movt` outside IT -> torn!
    let sc_t2_it_half =
        SidecarBuilder::new(Arch::Thumb2, from_hex("18bf45f27861c1f234217047"))
            .paired_slot(PatchSlotKind::Thumb2MovWT, 0, 2, 6)
            .build();
    assert_eq!(
        instantiate_stencil(&sc_t2_it_half, &[0x1234_5fff], None, GateCfg::default(), &mut out),
        Err(Reject::ItBlockViolation)
    );
    //    - Nested `IT` inside `orig` (`1cbf 18bf 0020 7047`) -> rejected!
    let sc_t2_nested_it = SidecarBuilder::new(Arch::Thumb2, from_hex("1cbf18bf00207047")).build();
    assert_eq!(
        instantiate_stencil(&sc_t2_nested_it, &[], None, GateCfg::default(), &mut out),
        Err(Reject::ItBlockViolation)
    );

    // 4. `validate_literal_pool_reach` ARM32/Thumb-2 PC bias, AArch64 literal
    //    alignment, and X86RipRel instruction-length margin.
    assert_eq!(
        validate_literal_pool_reach(Arch::Arm32, LiteralLoadKind::ArmPcRelLdr, 4096, 4),
        Err(Reject::LiteralReachExceeded)
    );
    assert!(validate_literal_pool_reach(Arch::Arm32, LiteralLoadKind::ArmPcRelLdr, 4096, 9).is_ok());
    assert_eq!(
        validate_literal_pool_reach(Arch::Arm32, LiteralLoadKind::ArmPcRelLdr, 2, 8),
        Err(Reject::LiteralReachExceeded)
    );
    assert_eq!(
        validate_literal_pool_reach(Arch::Thumb2, LiteralLoadKind::ArmPcRelLdr, 4096, 4),
        Err(Reject::LiteralReachExceeded)
    );
    assert!(validate_literal_pool_reach(Arch::Thumb2, LiteralLoadKind::ArmPcRelLdr, 4094, 4).is_ok());
    assert_eq!(
        validate_literal_pool_reach(Arch::Thumb2, LiteralLoadKind::ArmPcRelLdr, 0, 4100),
        Err(Reject::LiteralReachExceeded)
    );
    assert!(validate_literal_pool_reach(Arch::Thumb2, LiteralLoadKind::ArmPcRelLdr, 0, 4099).is_ok());
    assert_eq!(
        validate_literal_pool_reach(Arch::AArch64, LiteralLoadKind::AArch64LdrLiteral, 1, 5),
        Err(Reject::LiteralReachExceeded)
    );
    assert_eq!(
        validate_literal_pool_reach(
            Arch::X86_64,
            LiteralLoadKind::X86RipRel,
            0x8000_0000,
            0
        ),
        Err(Reject::LiteralReachExceeded)
    );
    assert!(validate_literal_pool_reach(
        Arch::X86_64,
        LiteralLoadKind::X86RipRel,
        0x8000_0000,
        15
    )
    .is_ok());

    // 5. Public `verify_cfi_preamble` rejects unknown / arch-mismatched flags.
    assert_eq!(
        verify_cfi_preamble(Arch::Rv64, UnwindFormat::NoneOrAbort, CFI_BTI, &[0; 4], None),
        Err(Reject::BadCfiFlags)
    );
    assert_eq!(
        verify_cfi_preamble(Arch::Arm32, UnwindFormat::ArmExidxLeafOnly, CFI_CET_IBT, &[0; 4], None),
        Err(Reject::BadCfiFlags)
    );
    assert_eq!(
        verify_cfi_preamble(Arch::X86_64, UnwindFormat::NoneOrAbort, 1 << 31, &[0xc3], None),
        Err(Reject::BadCfiFlags)
    );

    // 6. RV32C `RiscvRvcShamt` rejects bit-12 (`shamt[5] == 1`) in template.
    let sc_rv32c_bit12 = SidecarBuilder::new(Arch::Rv32, from_hex("85918280"))
        .policy(POL_RVC)
        .slot(PatchSlotKind::RiscvRvcShamt, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_rv32c_bit12, &[3], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );

    // 7. Empty 0-byte templates fail closed with `TemplateShape`.
    let sc_empty = SidecarBuilder::new(Arch::X86_64, Vec::new()).build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_empty, GateCfg::default()).unwrap_err(),
        Reject::TemplateShape
    );

    // 8. Non-instruction slots (`SlabRoPoolPtr32`/`64`) cannot start or end
    //    mid-instruction on Thumb-2 or RISC-V `POL_RVC`.
    //    - Thumb-2 start-straddle: `and.w` at [2..6), slot at [4..8)
    let sc_t2_pool_start = SidecarBuilder::new(Arch::Thumb2, from_hex("002000f00f0000207047"))
        .slot(PatchSlotKind::SlabRoPoolPtr32, 0, 4)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_t2_pool_start, GateCfg::default()).unwrap_err(),
        Reject::SlotMisaligned
    );
    //    - Thumb-2 end-straddle: `movs` [0..2), `and.w` [2..6), slot [0..4)
    let sc_t2_pool_end = SidecarBuilder::new(Arch::Thumb2, from_hex("002000f00f007047"))
        .slot(PatchSlotKind::SlabRoPoolPtr32, 0, 0)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_t2_pool_end, GateCfg::default()).unwrap_err(),
        Reject::SlotMisaligned
    );
    //    - RV32 `POL_RVC` start-straddle & end-straddle
    let sc_rv32_pool_start = SidecarBuilder::new(Arch::Rv32, from_hex("01459376f50001458280"))
        .policy(POL_RVC)
        .slot(PatchSlotKind::SlabRoPoolPtr32, 0, 4)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_rv32_pool_start, GateCfg::default()).unwrap_err(),
        Reject::SlotMisaligned
    );
    let sc_rv32_pool_end = SidecarBuilder::new(Arch::Rv32, from_hex("01459376f5008280"))
        .policy(POL_RVC)
        .slot(PatchSlotKind::SlabRoPoolPtr32, 0, 0)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_rv32_pool_end, GateCfg::default()).unwrap_err(),
        Reject::SlotMisaligned
    );
    //    - RV64 `POL_RVC` 8-byte pool end-straddle (`[6..10)` is 32-bit insn)
    let sc_rv64_pool_end =
        SidecarBuilder::new(Arch::Rv64, from_hex("0145014501459376f5008280"))
            .policy(POL_RVC)
            .slot(PatchSlotKind::SlabRoPoolPtr64, 0, 0)
            .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_rv64_pool_end, GateCfg::default()).unwrap_err(),
        Reject::SlotMisaligned
    );

    // 9. ARM32 `trap_scan` rejects CONSTRAINED UNPREDICTABLE SMC with non-zero
    //    SBZ bits `[19:8]` (`0xe160_0170`).
    let sc_arm_smc_sbz = SidecarBuilder::new(Arch::Arm32, from_hex("700160e11eff2fe1")).build();
    assert_eq!(
        instantiate_stencil(&sc_arm_smc_sbz, &[], None, GateCfg::default(), &mut out),
        Err(Reject::TrapInWindow)
    );

    // 10. AArch64 `DwarfEhFramePac` rejected when `CFI_PAC` is clear.
    let sc_pac_unwind_no_flag = SidecarBuilder::new(Arch::AArch64, from_hex("c0035fd6"))
        .unwind(UnwindFormat::DwarfEhFramePac)
        .build();
    assert_eq!(parse_header(&sc_pac_unwind_no_flag), Err(Reject::BadUnwindFormat));
    assert_eq!(
        verify_cfi_preamble(
            Arch::AArch64,
            UnwindFormat::DwarfEhFramePac,
            0,
            &from_hex("c0035fd6"),
            None
        ),
        Err(Reject::BadUnwindFormat)
    );

    // 11. `Thumb2Shamt32Comp` rejects SP/PC (`13`/`15`), `Arm32Shift5` rejects
    //     PC (`15`), and public `slot_at` enforces `i < slot_count`.
    for hex in ["4fea000d7047", "4fea0d007047", "4fea000f7047", "4fea0f007047"] {
        let sc = SidecarBuilder::new(Arch::Thumb2, from_hex(hex))
            .slot(PatchSlotKind::Thumb2Shamt32Comp, 0, 0)
            .build();
        assert_eq!(
            instantiate_stencil(&sc, &[3], None, GateCfg::default(), &mut out),
            Err(Reject::TemplateShape)
        );
    }
    let sc_arm_sh_pc = SidecarBuilder::new(Arch::Arm32, from_hex("a1f1a0011eff2fe1"))
        .slot(PatchSlotKind::Arm32Shift5, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_arm_sh_pc, &[3], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );
    let sc_slot_bounds = SidecarBuilder::new(Arch::X86_64, vec![0x90; 48]).build();
    assert_eq!(slot_at(&sc_slot_bounds, 0), Err(Reject::SlotOob));
    assert_eq!(slot_at(&sc_slot_bounds[..HDR_LEN - 1], 0), Err(Reject::Truncated));

    // 12. `Arm32ModImm12` rejects PC writes (`Rd == 15`), non-zero SBZ `Rd` on
    //     TST/CMP, and non-zero SBZ `Rn` on MOV/MVN.
    for hex in [
        "01f000e21eff2fe1", // and pc, r0, #1 (Rd == 15)
        "011050e31eff2fe1", // cmp r0, #1 with Rd == 1 (SBZ violation)
        "0100a1e31eff2fe1", // mov r0, #1 with Rn == 1 (SBZ violation)
    ] {
        let sc = SidecarBuilder::new(Arch::Arm32, from_hex(hex))
            .slot(PatchSlotKind::Arm32ModImm12, 0, 0)
            .build();
        assert_eq!(
            instantiate_stencil(&sc, &[7], None, GateCfg::default(), &mut out),
            Err(Reject::TemplateShape)
        );
    }

    // 13. `Thumb2ModImm12` enforces ARMv7 BadReg (SP/PC) rules per opcode.
    for hex in [
        "00f0010f7047", // and.w pc, r0, #1 (S == 0, Rd == 15)
        "0df001007047", // and.w r0, sp, #1 (Rn == 13)
        "4ff0010f7047", // mov.w pc, #1 (Rd == 15)
        "00f1010d7047", // add.w sp, r0, #1 (Rd == 13 && Rn != 13)
    ] {
        let sc = SidecarBuilder::new(Arch::Thumb2, from_hex(hex))
            .slot(PatchSlotKind::Thumb2ModImm12, 0, 0)
            .build();
        assert_eq!(
            instantiate_stencil(&sc, &[7], None, GateCfg::default(), &mut out),
            Err(Reject::TemplateShape)
        );
    }
    // Valid `tst.w r0, #imm` (`op=0, S=1, Rd=15`) and `add.w sp, sp, #imm`
    // (`op=8, Rn=13, Rd=13`) remain accepted.
    for hex in ["10f0010f7047", "0df1040d7047"] {
        let sc = SidecarBuilder::new(Arch::Thumb2, from_hex(hex))
            .slot(PatchSlotKind::Thumb2ModImm12, 0, 0)
            .build();
        assert_eq!(
            instantiate_stencil(&sc, &[8], None, GateCfg::default(), &mut out),
            Ok(6)
        );
    }

    // 14. Public `verify_cfi_preamble` enforces full arch/unwind invariants.
    assert_eq!(
        verify_cfi_preamble(
            Arch::X86_64,
            UnwindFormat::ArmExidxLeafOnly,
            0,
            &[0xc3],
            None
        ),
        Err(Reject::BadUnwindFormat)
    );
    assert_eq!(
        verify_cfi_preamble(
            Arch::Arm32,
            UnwindFormat::DwarfEhFrame,
            0,
            &from_hex("1eff2fe1"),
            None
        ),
        Err(Reject::Arm32UnwindDisallowed)
    );

    // 15. RISC-V `POL_RVC` + `CFI_KCFI` with `entry == 8` decodes `[0..4)`:
    //     accepts valid pre-tag slot, rejects `>32-bit` and tag-straddling
    //     pre-tag instructions.
    let mut rv_pre_ok = from_hex("9376f500"); // [0..4): valid RiscvImm12
    rv_pre_ok.extend_from_slice(&0xcafe_babeu32.to_le_bytes()); // [4..8): KCFI tag
    rv_pre_ok.extend_from_slice(&0x8082u16.to_le_bytes()); // [8..10): c.ret
    let sc_rv_pre_ok = SidecarBuilder::new(Arch::Rv64, rv_pre_ok)
        .policy(POL_RVC)
        .cfi(CFI_KCFI)
        .slot(PatchSlotKind::RiscvImm12, 0, 0)
        .build();
    let cfg_rv_e8 = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 8,
            kcfi_tag: Some(0xcafe_babe),
            has_pac_unwind_cfa: false,
        }),
        max_slots: MAX_SLOTS_PER_STENCIL,
    };
    assert_eq!(
        instantiate_stencil(&sc_rv_pre_ok, &[31], None, cfg_rv_e8, &mut out),
        Ok(10)
    );
    let mut rv_pre_straddle = from_hex("01459376"); // [0..2) 16b, [2..6) 32b straddles tag!
    rv_pre_straddle.extend_from_slice(&0xcafe_babeu32.to_le_bytes());
    rv_pre_straddle.extend_from_slice(&0x8082u16.to_le_bytes());
    let sc_rv_pre_straddle = SidecarBuilder::new(Arch::Rv64, rv_pre_straddle)
        .policy(POL_RVC)
        .cfi(CFI_KCFI)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_rv_pre_straddle, cfg_rv_e8).unwrap_err(),
        Reject::TemplateShape
    );
    let mut rv_pre_gt32 = from_hex("1f000145"); // [0..2) >32-bit unsupported encoding
    rv_pre_gt32.extend_from_slice(&0xcafe_babeu32.to_le_bytes());
    rv_pre_gt32.extend_from_slice(&0x8082u16.to_le_bytes());
    let sc_rv_pre_gt32 = SidecarBuilder::new(Arch::Rv64, rv_pre_gt32)
        .policy(POL_RVC)
        .cfi(CFI_KCFI)
        .build();
    assert_eq!(
        VerifiedSidecar::verify(&sc_rv_pre_gt32, cfg_rv_e8).unwrap_err(),
        Reject::TemplateShape
    );

    // 16. `AArch64MoveWidePair` rejects `Rd == 31` (`WZR`), and
    //     `AArch64Bitmask13` rejects unallocated `sf == 0, N == 1`.
    let sc_a64_wzr_pair = SidecarBuilder::new(Arch::AArch64, from_hex("1f0080521f00a072c0035fd6"))
        .paired_slot(PatchSlotKind::AArch64MoveWidePair, 0, 0, 4)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_a64_wzr_pair, &[0x1234], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );
    let sc_a64_sf0_n1 = SidecarBuilder::new(Arch::AArch64, from_hex("1f0c4072c0035fd6"))
        .slot(PatchSlotKind::AArch64Bitmask13, 0, 0)
        .build();
    assert_eq!(
        instantiate_stencil(&sc_a64_sf0_n1, &[7], None, GateCfg::default(), &mut out),
        Err(Reject::TemplateShape)
    );
}
