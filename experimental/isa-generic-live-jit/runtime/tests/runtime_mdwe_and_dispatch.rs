// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration, `PR_SET_MDWE`, split `RX + PF_R` literal-pool, unwind policy,
//! and multi-threaded `D1A_epoch_tls` reclamation tests for
//! `isa-generic-live-jit-runtime`.

use isa_generic_live_jit::*;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use isa_generic_live_jit_runtime::epoch::DispatchSlot;
use isa_generic_live_jit_runtime::epoch::EpochDomain;
use isa_generic_live_jit_runtime::icache::ctr_el0_info;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use isa_generic_live_jit_runtime::slab::{host_page_size, PublishMode, PublishedBatch};
use isa_generic_live_jit_runtime::slab::{
    compute_signed_entry, trap_pad_unit, PublishPolicy, SealedSlab, SlabBatchBuilder, SlabLayout,
};
use isa_generic_live_jit_runtime::unwind::{
    AArch64PacCfa, AArch64PacKey, DwarfAbsptrRecord, PolicyCheckedRegistrar, UnwindRegistrar,
    UnwindRegistration, DW_CFA_AARCH64_NEGATE_RA_STATE, DW_CFA_ADVANCE_LOC_4,
};
use isa_generic_live_jit_runtime::{host_arch, host_supports_arch, RuntimeError};

fn from_hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn build_sidecar(
    arch: Arch,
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

#[test]
fn slab_layout_ctr_el0_and_unwind_policies() {
    // SlabLayout across 4 KiB, 16 KiB, and 64 KiB page geometries.
    let l4 = SlabLayout::compute(4096, 12, 29, 8).unwrap();
    assert_eq!(l4.effective_align, 4096);
    assert_eq!(l4.code_map_len, 4096);
    assert_eq!(l4.pool_map_len, 4096);
    assert_eq!(l4.total_len, 8192);

    let l64 = SlabLayout::compute(4096, 16, 100, 0).unwrap();
    assert_eq!(l64.effective_align, 65536);
    assert_eq!(l64.code_map_len, 65536);
    assert_eq!(l64.pool_map_len, 0);

    let l16 = SlabLayout::compute(16384, 12, 16385, 16).unwrap();
    assert_eq!(l16.code_map_len, 32768);
    assert_eq!(l16.pool_map_len, 16384);

    assert_eq!(
        SlabLayout::compute(3000, 12, 16, 0),
        Err(RuntimeError::InvalidPageSize)
    );
    assert_eq!(
        SlabLayout::compute(4096, 13, 16, 0),
        Err(RuntimeError::InvalidPageSize)
    );
    assert_eq!(
        SlabLayout::compute(4096, 12, 0, 0),
        Err(RuntimeError::InvalidLayout)
    );

    // AArch64 CTR_EL0 decoding per ARM DDI 0487: IminLine [3:0] (3 -> 32 B),
    // DminLine [19:16] (4 -> 64 B), IDC=1, DIC=0.
    let ctr = 3u64 | (4u64 << 16) | (1u64 << 28);
    assert_eq!(ctr_el0_info(ctr), (64, 32, true, false));
    // Asymmetric IminLine=2 (16 B) vs DminLine=4 (64 B).
    let ctr_asym = 2u64 | (4u64 << 16);
    assert_eq!(ctr_el0_info(ctr_asym), (64, 16, false, false));
    // Apple Silicon / Neoverse 128 B lines (5), IDC=1, DIC=1.
    let ctr_128 = 5u64 | (5u64 << 16) | (1u64 << 28) | (1u64 << 29);
    assert_eq!(ctr_el0_info(ctr_128), (128, 128, true, true));

    // ISA-exact trap-word padding (no non-trapping 0x00 on ARM32/Thumb-2, and
    // permanent all-ones [0xff, 0xff] on RISC-V to avoid ecall synthesis).
    assert_eq!(trap_pad_unit(Arch::X86_64), &[0xcc]);
    assert_eq!(trap_pad_unit(Arch::X86_32), &[0xcc]);
    assert_eq!(trap_pad_unit(Arch::AArch64), &[0x00, 0x00, 0x00, 0x00]);
    assert_eq!(trap_pad_unit(Arch::Rv64), &[0xff, 0xff]);
    assert_eq!(trap_pad_unit(Arch::Rv32), &[0xff, 0xff]);
    assert_eq!(trap_pad_unit(Arch::Arm32), &[0xf0, 0x00, 0xf0, 0xe7]);
    assert_eq!(trap_pad_unit(Arch::Thumb2), &[0x00, 0xde]);

    // Foreign-ISA `SealedSlab::publish` MUST fail closed with `BadArch` before
    // mapping executable pages.
    let foreign_arch = match host_arch() {
        Some(Arch::Arm32 | Arch::Thumb2) => Arch::X86_64,
        _ => Arch::Arm32,
    };
    assert!(!host_supports_arch(foreign_arch));
    assert_eq!(
        SealedSlab::publish(
            foreign_arch,
            &[0x1e, 0xff, 0x2f, 0xe1],
            &[],
            12,
            PublishPolicy::SealedMemfdOnly,
        )
        .err(),
        Some(RuntimeError::Gate(Reject::BadArch))
    );

    // Pure cross-ISA entry alignment, policy, and Thumb-2 LSB-tagging checks.
    assert_eq!(
        compute_signed_entry(Arch::Thumb2, 0, 0x1000, 4, 0),
        Ok(0x1001)
    );
    assert_eq!(
        compute_signed_entry(Arch::Thumb2, 0, 0x1000, 4, 2),
        Ok(0x1003)
    );
    assert_eq!(
        compute_signed_entry(Arch::Thumb2, 0, 0x1000, 4, 1),
        Err(RuntimeError::EntryOutOfBounds)
    );
    assert_eq!(
        compute_signed_entry(Arch::Thumb2, POL_RVC, 0x1000, 4, 0),
        Err(RuntimeError::Gate(Reject::BadPolicyFlags))
    );
    assert_eq!(
        compute_signed_entry(Arch::Rv64, 0, 0x2000, 4, 2),
        Err(RuntimeError::EntryOutOfBounds)
    );
    assert_eq!(
        compute_signed_entry(Arch::Rv64, POL_RVC, 0x2000, 4, 2),
        Ok(0x2002)
    );
    assert_eq!(
        compute_signed_entry(Arch::X86_64, 0, 0, 4, 0),
        Err(RuntimeError::InvalidLayout)
    );
    assert_eq!(
        compute_signed_entry(Arch::Thumb2, 0, 0x1001, 4, 0),
        Err(RuntimeError::InvalidLayout)
    );
    assert_eq!(
        compute_signed_entry(Arch::Rv64, 0, 0x2002, 4, 0),
        Err(RuntimeError::InvalidLayout)
    );
    assert_eq!(
        compute_signed_entry(Arch::Rv64, POL_RVC, 0x2002, 4, 0),
        Ok(0x2002)
    );

    // DWARF `.eh_frame` `DW_EH_PE_absptr` records + ARM32 leaf/abort gate.
    let mut reg = PolicyCheckedRegistrar::new();
    let r_x86 = reg
        .register_stencil(
            Arch::X86_64,
            UnwindFormat::DwarfEhFrame,
            0,
            None,
            0x7f00_0000_1000,
            64,
        )
        .unwrap();
    assert_eq!(reg.active_count(), 1);
    match &r_x86 {
        UnwindRegistration::DwarfRecord(rec) => {
            assert!(!rec.has_pac_cfa);
            assert_eq!(rec.pac_cfa, None);
            assert!(rec.verify_structure());
        }
        _ => panic!("expected DwarfRecord"),
    }
    reg.deregister_stencil(r_x86);
    assert_eq!(reg.active_count(), 0);

    // AArch64 PAC A-key (`retaa`) uses `"zR\0"` + `advance_loc 4` + `0x2d`.
    let pac_a = AArch64PacCfa::entry_reta(AArch64PacKey::AKey);
    let r_pac_a = reg
        .register_stencil(
            Arch::AArch64,
            UnwindFormat::DwarfEhFramePac,
            CFI_PAC,
            Some(pac_a),
            0x0000_ffff_8000_0000,
            64,
        )
        .unwrap();
    match &r_pac_a {
        UnwindRegistration::DwarfRecord(rec) => {
            assert!(rec.has_pac_cfa);
            assert_eq!(rec.pac_cfa, Some(pac_a));
            assert!(rec.verify_structure());
            assert!(!rec.bytes.windows(4).any(|w| w == b"zBR\0"));
            assert!(rec
                .bytes
                .windows(2)
                .any(|w| w == [DW_CFA_ADVANCE_LOC_4, DW_CFA_AARCH64_NEGATE_RA_STATE]));
        }
        _ => panic!("expected A-key PAC DwarfRecord"),
    }
    reg.deregister_stencil(r_pac_a);

    // AArch64 PAC B-key (`pacibsp` after 4 B KCFI tag + `autibsp; ret`) uses
    // `"zBR\0"` and toggles `RA_SIGN_STATE` on at +8 and off at +80.
    let pac_b_kcfi = AArch64PacCfa {
        key: AArch64PacKey::BKey,
        sign_insn_offset: 4,
        auth_insn_offset: Some(76),
    };
    let r_pac_b = reg
        .register_stencil(
            Arch::AArch64,
            UnwindFormat::DwarfEhFramePac,
            CFI_PAC | CFI_KCFI,
            Some(pac_b_kcfi),
            0x0000_ffff_8000_0000,
            84,
        )
        .unwrap();
    match &r_pac_b {
        UnwindRegistration::DwarfRecord(rec) => {
            assert!(rec.has_pac_cfa);
            assert_eq!(rec.pac_cfa, Some(pac_b_kcfi));
            assert!(rec.verify_structure());
            assert!(rec.bytes.windows(4).any(|w| w == b"zBR\0"));
        }
        _ => panic!("expected B-key PAC+KCFI DwarfRecord"),
    }
    reg.deregister_stencil(r_pac_b);
    assert_eq!(reg.active_count(), 0);

    // Fail-closed unwind policy and bounds checks.
    assert_eq!(
        DwarfAbsptrRecord::build(
            Arch::AArch64,
            UnwindFormat::DwarfEhFrame,
            CFI_PAC,
            None,
            0x1000,
            64,
        ),
        Err(RuntimeError::UnwindPolicy(Reject::PacMissingUnwindCfa))
    );
    assert_eq!(
        reg.register_stencil(
            Arch::AArch64,
            UnwindFormat::DwarfEhFrame,
            CFI_PAC,
            None,
            0x1000,
            64,
        ),
        Err(RuntimeError::UnwindPolicy(Reject::PacMissingUnwindCfa))
    );
    assert_eq!(
        DwarfAbsptrRecord::build(
            Arch::X86_64,
            UnwindFormat::DwarfEhFrame,
            CFI_BTI,
            None,
            0x1000,
            64,
        ),
        Err(RuntimeError::UnwindPolicy(Reject::BadCfiFlags))
    );
    assert_eq!(
        DwarfAbsptrRecord::build(
            Arch::AArch64,
            UnwindFormat::DwarfEhFrame,
            1 << 31,
            None,
            0x1000,
            64,
        ),
        Err(RuntimeError::UnwindPolicy(Reject::BadCfiFlags))
    );
    assert_eq!(
        DwarfAbsptrRecord::build(
            Arch::AArch64,
            UnwindFormat::DwarfEhFramePac,
            0,
            Some(pac_a),
            0x1000,
            64,
        ),
        Err(RuntimeError::UnwindPolicy(Reject::BadUnwindFormat))
    );
    assert_eq!(
        DwarfAbsptrRecord::build(
            Arch::AArch64,
            UnwindFormat::DwarfEhFramePac,
            CFI_PAC,
            None,
            0x1000,
            64,
        ),
        Err(RuntimeError::UnwindPolicy(Reject::BadUnwindFormat))
    );
    assert_eq!(
        DwarfAbsptrRecord::build(
            Arch::AArch64,
            UnwindFormat::DwarfEhFrame,
            0,
            Some(pac_a),
            0x1000,
            64,
        ),
        Err(RuntimeError::UnwindPolicy(Reject::BadUnwindFormat))
    );
    assert_eq!(
        DwarfAbsptrRecord::build(
            Arch::AArch64,
            UnwindFormat::DwarfEhFramePac,
            CFI_PAC,
            Some(pac_a),
            0x1000,
            4,
        ),
        Err(RuntimeError::InvalidLayout)
    );
    // Misaligned AArch64 code_addr must fail closed.
    assert_eq!(
        DwarfAbsptrRecord::build(
            Arch::AArch64,
            UnwindFormat::DwarfEhFramePac,
            CFI_PAC,
            Some(pac_a),
            0x1002,
            16,
        ),
        Err(RuntimeError::InvalidLayout)
    );
    assert_eq!(
        reg.register_stencil(Arch::Arm32, UnwindFormat::DwarfEhFrame, 0, None, 0x1000, 64),
        Err(RuntimeError::UnwindPolicy(Reject::Arm32UnwindDisallowed))
    );
    assert_eq!(
        reg.register_stencil(Arch::Thumb2, UnwindFormat::ArmExidxLeafOnly, 0, None, 0x1000, 64),
        Ok(UnwindRegistration::NoneRequired)
    );
    assert_eq!(
        reg.register_stencil(Arch::X86_64, UnwindFormat::DarwinCompact, 0, None, 0x1000, 64),
        Err(RuntimeError::UnwindPolicy(Reject::BadUnwindFormat))
    );
    // 32-bit targets use 4-byte `ptr_size` and reject zero addr or `>= 1<<32`.
    let mut rec_rv32 =
        DwarfAbsptrRecord::build(Arch::Rv32, UnwindFormat::DwarfEhFrame, 0, None, 0x1000, 64)
            .unwrap();
    assert_eq!(rec_rv32.ptr_size, 4);
    assert!(rec_rv32.verify_structure());
    // Mutating the FDE augmentation length byte to non-zero must fail.
    let cie_len = u32::from_le_bytes(rec_rv32.bytes[0..4].try_into().unwrap()) as usize;
    let fde_aug_off = 4 + cie_len + 8 + 2 * (rec_rv32.ptr_size as usize);
    rec_rv32.bytes[fde_aug_off] = 1;
    assert!(!rec_rv32.verify_structure());
    let rec_x86_32 =
        DwarfAbsptrRecord::build(Arch::X86_32, UnwindFormat::DwarfEhFrame, 0, None, 0x1000, 64)
            .unwrap();
    assert_eq!(rec_x86_32.ptr_size, 4);
    assert!(rec_x86_32.verify_structure());
    assert_eq!(
        DwarfAbsptrRecord::build(Arch::X86_32, UnwindFormat::DwarfEhFrame, 0, None, 0, 1u64 << 32),
        Err(RuntimeError::InvalidLayout)
    );
    assert_eq!(
        DwarfAbsptrRecord::build(
            Arch::X86_32,
            UnwindFormat::DwarfEhFrame,
            0,
            None,
            0xffff_ff00,
            0x100,
        ),
        Err(RuntimeError::InvalidLayout)
    );
    assert_eq!(
        DwarfAbsptrRecord::build(
            Arch::X86_32,
            UnwindFormat::DwarfEhFrame,
            0,
            None,
            0xffff_ff00,
            0x200,
        ),
        Err(RuntimeError::InvalidLayout)
    );
    assert_eq!(
        DwarfAbsptrRecord::build(Arch::X86_64, UnwindFormat::DwarfEhFrame, 0, None, 0, 64),
        Err(RuntimeError::InvalidLayout)
    );
    assert_eq!(
        DwarfAbsptrRecord::build(Arch::X86_64, UnwindFormat::DwarfEhFrame, 0, None, u64::MAX, 1),
        Err(RuntimeError::InvalidLayout)
    );
}

#[test]
fn batch_builder_negative_controls_and_epoch_capacity() {
    let empty = SlabBatchBuilder::new(Arch::X86_64, 12, LiteralLoadKind::X86RipRel).unwrap();
    assert_eq!(
        empty.seal(PublishPolicy::SealedMemfdOnly).err(),
        Some(RuntimeError::BatchEmpty)
    );

    // Arch mismatch fails closed.
    let sc_rv = build_sidecar(Arch::Rv64, &[], &from_hex("67800000"));
    let v_rv = VerifiedSidecar::verify(&sc_rv, GateCfg::default()).unwrap();
    let mut b = SlabBatchBuilder::new(Arch::X86_64, 12, LiteralLoadKind::X86RipRel).unwrap();
    assert_eq!(
        b.push_verified_stencil(&v_rv, &[], None, 0, None, None),
        Err(RuntimeError::Gate(Reject::BadArch))
    );

    // ARM32 PC-relative literal pool exceeds 4095 B when code_map_len == 4096
    // (`pc_offset=0, base=8, pool_offset=4096 -> 4088 <= 4095` OK, whereas
    // `pool_rel=8 -> pool_offset=4104 -> 4096 > 4095` fails closed!).
    let sc_arm = build_sidecar(Arch::Arm32, &[], &from_hex("1eff2fe1"));
    let v_arm = VerifiedSidecar::verify(&sc_arm, GateCfg::default()).unwrap();
    let mut b_arm = SlabBatchBuilder::new(Arch::Arm32, 12, LiteralLoadKind::ArmPcRelLdr).unwrap();
    b_arm
        .push_verified_stencil(&v_arm, &[], None, 0, Some(0), Some(&[0u8; 8]))
        .unwrap();
    b_arm
        .push_verified_stencil(&v_arm, &[], None, 0, Some(0), Some(&[0u8; 8]))
        .unwrap();
    // Stencil 0 has pc=0, pool_rel=0 -> off=4096-8=4088 (OK);
    // Stencil 1 has pc=16, pool_rel=8 -> off=4104-24=4080 (OK).
    // Now add a 64 KiB page alignment so pool sits at 65536 > 4095!
    let mut b_arm_far =
        SlabBatchBuilder::new(Arch::Arm32, 16, LiteralLoadKind::ArmPcRelLdr).unwrap();
    b_arm_far
        .push_verified_stencil(&v_arm, &[], None, 0, Some(0), Some(&[0u8; 4]))
        .unwrap();
    #[cfg(target_os = "linux")]
    assert_eq!(
        b_arm_far.seal(PublishPolicy::SealedMemfdOnly).err(),
        Some(RuntimeError::LiteralReach(Reject::LiteralReachExceeded))
    );

    // Valid CFI_SCS-only AArch64 stencil (no preamble flag, x18 reserved) is
    // accepted into `SlabBatchBuilder` with `GateCfg::default()` (`cfi: None`),
    // and fails closed with `BadArch` if sealed on a non-AArch64 host.
    let mut sc_scs = build_sidecar(Arch::AArch64, &[], &from_hex("c0035fd6"));
    sc_scs[16..20].copy_from_slice(&CFI_SCS.to_le_bytes());
    sc_scs[148] = 18;
    let v_scs = VerifiedSidecar::verify(&sc_scs, GateCfg::default()).unwrap();
    let mut b_scs =
        SlabBatchBuilder::new(Arch::AArch64, 12, LiteralLoadKind::AArch64AdrpLdr).unwrap();
    b_scs
        .push_verified_stencil(&v_scs, &[], None, 0, None, None)
        .unwrap();
    #[cfg(all(target_os = "linux", not(target_arch = "aarch64")))]
    assert_eq!(
        b_scs.seal(PublishPolicy::SealedMemfdOnly).err(),
        Some(RuntimeError::Gate(Reject::BadArch))
    );

    // Consecutive 16-byte stencils must still receive a full `INT3` trap pad
    // separator (`code_offset == 32`, bytes `[16..32)` all `0xcc`) so cross-
    // stencil byte boundaries cannot synthesize forbidden opcodes.
    let mut tmpl16 = [0x90u8; 16];
    tmpl16[15] = 0xc3;
    let sc16 = build_sidecar(Arch::X86_64, &[], &tmpl16);
    let v16 = VerifiedSidecar::verify(&sc16, GateCfg::default()).unwrap();
    let mut b_sep = SlabBatchBuilder::new(Arch::X86_64, 12, LiteralLoadKind::X86RipRel).unwrap();
    b_sep
        .push_verified_stencil(&v16, &[], None, 0, None, None)
        .unwrap();
    b_sep
        .push_verified_stencil(&v16, &[], None, 0, None, None)
        .unwrap();
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let pub_sep = b_sep.seal(PublishPolicy::SealedMemfdOnly).unwrap();
        assert_eq!(pub_sep.stencils()[0].code_offset, 0);
        assert_eq!(pub_sep.stencils()[1].code_offset, 32);
        // SAFETY: `[16..32)` lies inside the live `PROT_READ | PROT_EXEC` slab.
        let pad = unsafe { core::slice::from_raw_parts(pub_sep.slab().code_ptr().add(16), 16) };
        assert!(pad.iter().all(|&b| b == 0xcc));
    }

    // Atomic `push_verified_stencil`: rejecting empty `pool_entry` must not
    // append orphaned bytes to `code_buf`.
    let sc_x86_ret = build_sidecar(Arch::X86_64, &[], &[0xc3]);
    let v_x86_ret = VerifiedSidecar::verify(&sc_x86_ret, GateCfg::default()).unwrap();
    let mut b_atomic =
        SlabBatchBuilder::new(Arch::X86_64, 12, LiteralLoadKind::X86RipRel).unwrap();
    b_atomic
        .push_verified_stencil(&v_x86_ret, &[], None, 0, None, None)
        .unwrap();
    assert_eq!(
        b_atomic.push_verified_stencil(&v_x86_ret, &[], None, 0, Some(0), Some(&[])),
        Err(RuntimeError::InvalidLayout)
    );
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        let published = b_atomic.seal(PublishPolicy::SealedMemfdOnly).unwrap();
        assert_eq!(published.stencils().len(), 1);
        assert_eq!(published.slab().code_used(), 1);
    }

    // CFI preamble entry enforcement: skipping `endbr64` (entry_rel != 0) or
    // mismatching verified KCFI entry_rel == 16 must fail closed.
    let mut sc_cet = build_sidecar(Arch::X86_64, &[], &[0xf3, 0x0f, 0x1e, 0xfa, 0xc3]);
    sc_cet[16..20].copy_from_slice(&CFI_CET_IBT.to_le_bytes());
    let cfg_cet = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 0,
            kcfi_tag: None,
            has_pac_unwind_cfa: false,
        }),
        ..GateCfg::default()
    };
    let v_cet = VerifiedSidecar::verify(&sc_cet, cfg_cet).unwrap();
    let mut b_cet = SlabBatchBuilder::new(Arch::X86_64, 12, LiteralLoadKind::X86RipRel).unwrap();
    assert_eq!(
        b_cet.push_verified_stencil(&v_cet, &[], None, 4, None, None),
        Err(RuntimeError::Gate(Reject::CfiPreamble))
    );
    b_cet
        .push_verified_stencil(&v_cet, &[], None, 0, None, None)
        .unwrap();

    // x86_64 KCFI preamble (11*nop + mov eax, tag + endbr64 + ret) at entry 16.
    let kcfi_tag = 0x1234_5678u32;
    let mut kcfi_tmpl = vec![0x90u8; 11];
    kcfi_tmpl.push(0xb8);
    kcfi_tmpl.extend_from_slice(&kcfi_tag.to_le_bytes());
    kcfi_tmpl.extend_from_slice(&[0xf3, 0x0f, 0x1e, 0xfa, 0xc3]);
    let mut sc_kcfi = build_sidecar(Arch::X86_64, &[], &kcfi_tmpl);
    sc_kcfi[16..20].copy_from_slice(&(CFI_KCFI | CFI_CET_IBT).to_le_bytes());
    let cfg_kcfi = GateCfg {
        cfi: Some(CfiPreambleExpectation {
            entry: 16,
            kcfi_tag: Some(kcfi_tag),
            has_pac_unwind_cfa: false,
        }),
        ..GateCfg::default()
    };
    let v_kcfi = VerifiedSidecar::verify(&sc_kcfi, cfg_kcfi).unwrap();
    assert_eq!(
        b_cet.push_verified_stencil(&v_kcfi, &[], None, 0, None, None),
        Err(RuntimeError::Gate(Reject::CfiPreamble))
    );
    assert_eq!(
        b_cet.push_verified_stencil(&v_kcfi, &[], None, 20, None, None),
        Err(RuntimeError::Gate(Reject::CfiPreamble))
    );
    b_cet
        .push_verified_stencil(&v_kcfi, &[], None, 16, None, None)
        .unwrap();

    // EpochDomain capacity, odd-only epoch stepping, and slot reclamation.
    let domain: EpochDomain<2> = EpochDomain::new();
    assert_eq!(domain.current_epoch(), 1);
    let mut h1 = domain.register_thread().unwrap();
    let _h2 = domain.register_thread().unwrap();
    assert_eq!(
        domain.register_thread().err(),
        Some(RuntimeError::EpochRegistryFull)
    );
    {
        let _g = h1.enter();
    }
    drop(h1);
    let _h3 = domain.register_thread().unwrap();
    assert_eq!(domain.reclaim_barrier().unwrap(), 3);
    assert_eq!(domain.reclaim_barrier().unwrap(), 5);
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn ref_zc_validate_pow2(addr: usize, bytes_len: usize, align: u64, elem_size: u64) -> Option<usize> {
    if (addr as u64) & (align - 1) != 0 || (bytes_len as u64) & (elem_size - 1) != 0 {
        None
    } else {
        Some(bytes_len >> elem_size.trailing_zeros())
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn live_x86_64_zc_validate_pow2_batched_sealed_slab_execution() {
    // Real clang-19 -O2 x86_64 zc_validate_pow2 (29 B):
    //   bool fn(usize addr, usize bytes_len, usize *out_count)
    let tmpl = from_hex("83e70f89f183e10731c04809f97401c348c1ee03488932b801000000c3");
    let sc = build_sidecar(
        Arch::X86_64,
        &[
            (PatchSlotKind::X86Imm8Sx, 0, 2),
            (PatchSlotKind::X86Imm8Sx, 1, 7),
            (PatchSlotKind::X86Shift8, 2, 19),
        ],
        &tmpl,
    );
    let verified = VerifiedSidecar::verify(&sc, GateCfg::default()).unwrap();

    let mut builder =
        SlabBatchBuilder::new(Arch::X86_64, 12, LiteralLoadKind::X86RipRel).unwrap();
    let mut configs = Vec::new();
    for align in [1u64, 2, 4, 8, 16, 32, 64, 128] {
        for elem in [1u64, 2, 8, 32] {
            let holes = zc_pow2_holes(align, elem).unwrap();
            let idx = builder
                .push_verified_stencil(&verified, &holes, None, 0, None, None)
                .unwrap();
            configs.push((idx, align, elem));
        }
    }
    assert_eq!(configs.len(), 32);

    let batch = builder.seal(PublishPolicy::SealedMemfdOnly).unwrap();
    assert_eq!(batch.slab().mode(), PublishMode::LinuxSealedMemfd);
    assert_eq!(batch.stencils().len(), 32);

    type ZcFn = unsafe extern "C" fn(usize, usize, *mut usize) -> u8;
    let mut total_calls = 0usize;
    for (idx, align, elem) in configs {
        let entry = batch.stencils()[idx].signed_entry;
        // SAFETY: `entry` points to a verified, sealed, icache-flushed x86_64
        // `zc_validate_pow2` function matching `ZcFn` SysV ABI.
        let func: ZcFn = unsafe { core::mem::transmute(entry) };
        for addr in [0usize, 1, 2, 4, 7, 8, 16, 31, 32, 64, 128, 192, 256] {
            for len in [0usize, 1, 2, 3, 8, 15, 16, 32, 64, 128, 1024] {
                let mut out_count = usize::MAX;
                // SAFETY: `out_count` is a valid aligned writable pointer.
                let ok = unsafe { func(addr, len, &mut out_count) };
                let expected = ref_zc_validate_pow2(addr, len, align, elem);
                match expected {
                    Some(cnt) => {
                        assert_eq!(ok, 1, "align={align} elem={elem} addr={addr} len={len}");
                        assert_eq!(out_count, cnt);
                    }
                    None => {
                        assert_eq!(ok, 0, "align={align} elem={elem} addr={addr} len={len}");
                    }
                }
                total_calls += 1;
            }
        }
    }
    assert_eq!(total_calls, 32 * 13 * 11);

    // Verify 64 KiB (`min_page_align_log2 = 16`) base and split alignment even
    // on a 4 KiB host kernel.
    let slab64k = SealedSlab::publish(
        Arch::X86_64,
        &[0xc3],
        &[0x42u8; 8],
        16,
        PublishPolicy::SealedMemfdOnly,
    )
    .unwrap();
    assert_eq!(slab64k.arch(), Arch::X86_64);
    assert_eq!((slab64k.code_ptr() as usize) % 65536, 0);
    assert_eq!(slab64k.layout().code_map_len, 65536);
    assert_eq!(slab64k.layout().pool_map_len, 65536);
    assert_eq!(
        (slab64k.pool_ptr().unwrap() as usize) - (slab64k.code_ptr() as usize),
        65536
    );
    // Cross-ISA mismatch on `entry_addr` and foreign-ISA `publish` fail closed.
    assert_eq!(
        slab64k.entry_addr(Arch::Thumb2, 0, 0),
        Err(RuntimeError::Gate(Reject::BadArch))
    );
    assert_eq!(
        SealedSlab::publish(
            Arch::Thumb2,
            &[0x70, 0x47, 0x70, 0x47],
            &[],
            12,
            PublishPolicy::SealedMemfdOnly,
        )
        .err(),
        Some(RuntimeError::Gate(Reject::BadArch))
    );
    assert_eq!(
        SealedSlab::publish(
            Arch::Rv64,
            &[0x67, 0x80, 0x00, 0x00],
            &[],
            12,
            PublishPolicy::SealedMemfdOnly,
        )
        .err(),
        Some(RuntimeError::Gate(Reject::BadArch))
    );

    // Kernel write-seal negative control: `mprotect(PROT_READ | PROT_WRITE)` on
    // a `F_SEAL_WRITE` `MAP_SHARED` slab MUST fail closed with `EACCES`.
    extern "C" {
        fn mprotect(addr: *mut core::ffi::c_void, len: usize, prot: i32) -> i32;
    }
    // SAFETY: `code_ptr()` / `code_map_len` is our live mapped RX region.
    let rc = unsafe {
        mprotect(
            batch.slab().code_ptr() as *mut core::ffi::c_void,
            batch.slab().layout().code_map_len,
            0x1 | 0x2, // PROT_READ | PROT_WRITE
        )
    };
    assert_eq!(rc, -1, "write-sealed RX slab must reject mprotect(RW)");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
extern "C" fn aot_fallback_target(a: u64, b: u64) -> u64 {
    a.wrapping_mul(31).wrapping_add(b).wrapping_add(7)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn live_split_rx_ro_literal_pool_tail_jump_and_pr_set_mdwe_enforcement() {
    const MDWE_CHILD_ENV: &str = "ANNEAL_ISA_JIT_MDWE_CHILD";

    let page_size = host_page_size().unwrap();
    // 6-byte x86_64 RIP-relative indirect tail jump:
    //   ff 25 <disp32>   ; jmp qword ptr [rip + disp32]
    // Next RIP is at offset 6; pool page starts at `page_size`.
    let disp = (page_size - 6) as i64;
    let sc_tail = build_sidecar(
        Arch::X86_64,
        &[(PatchSlotKind::X86Disp32, 0, 2)],
        &[0xff, 0x25, 0, 0, 0, 0],
    );
    let verified_tail = VerifiedSidecar::verify(&sc_tail, GateCfg::default()).unwrap();
    let target_addr = (aot_fallback_target as *const () as usize) as u64;
    let pool_bytes = target_addr.to_le_bytes();
    type TailFn = unsafe extern "C" fn(u64, u64) -> u64;

    if std::env::var_os(MDWE_CHILD_ENV).is_some() {
        // Isolated single-threaded child process: enable irreversible
        // `PR_SET_MDWE` and prove:
        // 1. Anonymous `RW -> RX` `mprotect` fails with `EACCES`.
        // 2. `LinuxSealedMemfd` split `[RX][PF_R]` succeeds and executes live.
        // 3. `mprotect(code, RW)` and `mprotect(pool, RX)` both fail closed.
        extern "C" {
            fn prctl(option: i32, ...) -> i32;
            fn mmap(
                addr: *mut core::ffi::c_void,
                length: usize,
                prot: i32,
                flags: i32,
                fd: i32,
                offset: i64,
            ) -> *mut core::ffi::c_void;
            fn mprotect(addr: *mut core::ffi::c_void, length: usize, prot: i32) -> i32;
            fn munmap(addr: *mut core::ffi::c_void, length: usize) -> i32;
        }
        const PR_SET_MDWE: i32 = 65;
        const PR_MDWE_REFUSE_EXEC_GAIN: usize = 1;
        const PROT_READ: i32 = 1;
        const PROT_WRITE: i32 = 2;
        const PROT_EXEC: i32 = 4;
        const MAP_PRIVATE: i32 = 0x02;
        const MAP_ANONYMOUS: i32 = 0x20;
        const MAP_FAILED: *mut core::ffi::c_void = (!0usize) as *mut core::ffi::c_void;

        // SAFETY: `prctl(PR_SET_MDWE, 1, 0, 0, 0)` takes scalar arguments.
        let pr_rc = unsafe { prctl(PR_SET_MDWE, PR_MDWE_REFUSE_EXEC_GAIN, 0usize, 0usize, 0usize) };
        let mdwe_active = pr_rc == 0;

        if mdwe_active {
            // Confirm `MDWE` actively blocks anonymous `RW -> RX` promotion.
            // SAFETY: Valid anonymous 1-page mapping.
            let anon = unsafe {
                mmap(
                    core::ptr::null_mut(),
                    page_size,
                    PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS,
                    -1,
                    0,
                )
            };
            assert!(anon != MAP_FAILED && !anon.is_null());
            let mp_rc = unsafe { mprotect(anon, page_size, PROT_READ | PROT_EXEC) };
            let _ = unsafe { munmap(anon, page_size) };
            assert_eq!(mp_rc, -1, "PR_SET_MDWE must block anonymous RW -> RX");
        }

        // Publish & execute split `[RX][PF_R]` slab under active `PR_SET_MDWE`.
        let mut child_code = [0u8; 6];
        verified_tail
            .instantiate(&[disp], None, &mut child_code)
            .unwrap();
        let slab = SealedSlab::publish(
            Arch::X86_64,
            &child_code,
            &pool_bytes,
            12,
            PublishPolicy::SealedMemfdOnly,
        )
        .unwrap();
        let child_entry = slab.entry_addr(Arch::X86_64, 0, 0).unwrap();
        // SAFETY: Validated `jmp qword ptr [rip + disp32]` into `PF_R` pool.
        let f: TailFn = unsafe { core::mem::transmute(child_entry) };
        assert_eq!(unsafe { f(123, 456) }, aot_fallback_target(123, 456));

        // Write-sealed code page must reject `RW`; `PF_R` pool must reject `RX`
        // under `MDWE`.
        let rw_rc = unsafe {
            mprotect(
                slab.code_ptr() as *mut core::ffi::c_void,
                slab.layout().code_map_len,
                PROT_READ | PROT_WRITE,
            )
        };
        assert_eq!(rw_rc, -1, "write-sealed code must reject mprotect(RW)");
        if mdwe_active {
            let pool_ptr = slab.pool_ptr().unwrap();
            let rx_rc = unsafe {
                mprotect(
                    pool_ptr as *mut core::ffi::c_void,
                    slab.layout().pool_map_len,
                    PROT_READ | PROT_EXEC,
                )
            };
            assert_eq!(rx_rc, -1, "PF_R pool must reject mprotect(RX) under MDWE");
        }
        return;
    }

    // First verify in-process execution across the split `[RX][PF_R]` boundary.
    let mut b = SlabBatchBuilder::new(Arch::X86_64, 12, LiteralLoadKind::X86RipRel).unwrap();
    b.push_verified_stencil(&verified_tail, &[disp], None, 0, Some(0), Some(&pool_bytes))
        .unwrap();
    let batch = b.seal(PublishPolicy::SealedMemfdOnly).unwrap();
    assert!(batch.slab().pool_ptr().is_some());
    let entry = batch.stencils()[0].signed_entry;
    // SAFETY: `entry` is a verified `jmp qword ptr [rip + disp32]` into the
    // `PF_R` pool holding `aot_fallback_target` (matching `TailFn` SysV ABI).
    let tail_fn: TailFn = unsafe { core::mem::transmute(entry) };
    for i in 0..64u64 {
        assert_eq!(unsafe { tail_fn(i, i + 3) }, aot_fallback_target(i, i + 3));
    }

    // Re-exec this test binary in a clean single-threaded subprocess so
    // `PR_SET_MDWE` is exercised without raw `fork()` inside a multi-threaded
    // test harness.
    let exe = std::env::current_exe().unwrap();
    let output = std::process::Command::new(exe)
        .arg("--exact")
        .arg("live_split_rx_ro_literal_pool_tail_jump_and_pr_set_mdwe_enforcement")
        .arg("--test-threads=1")
        .env(MDWE_CHILD_ENV, "1")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "MDWE subprocess failed: status={:?} stdout={} stderr={}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn multithreaded_epoch_dispatch_hot_swap_and_reclamation_stress() {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::Arc;
    use std::thread;

    let tmpl = from_hex("83e70f89f183e10731c04809f97401c348c1ee03488932b801000000c3");
    let sc = build_sidecar(
        Arch::X86_64,
        &[
            (PatchSlotKind::X86Imm8Sx, 0, 2),
            (PatchSlotKind::X86Imm8Sx, 1, 7),
            (PatchSlotKind::X86Shift8, 2, 19),
        ],
        &tmpl,
    );
    let verified = VerifiedSidecar::verify(&sc, GateCfg::default()).unwrap();

    let publish_for = |align: u64, elem: u64| -> PublishedBatch {
        let holes = zc_pow2_holes(align, elem).unwrap();
        let mut b = SlabBatchBuilder::new(Arch::X86_64, 12, LiteralLoadKind::X86RipRel).unwrap();
        b.push_verified_stencil(&verified, &holes, None, 0, None, None)
            .unwrap();
        b.seal(PublishPolicy::SealedMemfdOnly).unwrap()
    };

    let mut current_batch = publish_for(16, 8);
    let domain = Arc::new(EpochDomain::<32>::new());
    let slot = Arc::new(DispatchSlot::new(current_batch.stencils()[0].signed_entry));
    let done = Arc::new(AtomicBool::new(false));
    let total_calls = Arc::new(AtomicUsize::new(0));

    type ZcFn = unsafe extern "C" fn(usize, usize, *mut usize) -> u8;

    let mut readers = Vec::new();
    for _ in 0..8 {
        let d = Arc::clone(&domain);
        let s = Arc::clone(&slot);
        let stop = Arc::clone(&done);
        let calls = Arc::clone(&total_calls);
        readers.push(thread::spawn(move || {
            let mut handle = d.register_thread().unwrap();
            let mut local_calls = 0usize;
            while !stop.load(Ordering::Relaxed) || local_calls < 1000 {
                let _guard = handle.enter();
                let entry = s.load_entry();
                // SAFETY: Epoch guard keeps the loaded slab mapped for the
                // duration of the call; all generations use `align` in
                // `16..=128` and `elem = 8`, so `(128, 64)` yields `8`.
                let f: ZcFn = unsafe { core::mem::transmute(entry) };
                let mut out_cnt = 0usize;
                let ok = unsafe { f(128, 64, &mut out_cnt) };
                assert_eq!(ok, 1);
                assert_eq!(out_cnt, 8);
                local_calls += 1;
            }
            calls.fetch_add(local_calls, Ordering::Relaxed);
        }));
    }

    // Writer repeatedly publishes fresh sealed slabs, swaps `DispatchSlot`,
    // drains active readers via `reclaim_barrier()`, and immediately unmaps
    // the retired slab.
    let aligns = [16u64, 32, 64, 128];
    for round in 0..16usize {
        let next_batch = publish_for(aligns[round % aligns.len()], 8);
        slot.publish_entry(next_batch.stencils()[0].signed_entry);
        let _epoch = domain.reclaim_barrier().unwrap();
        // Safe to drop (unmap) the retired slab only after `reclaim_barrier()`.
        drop(current_batch);
        current_batch = next_batch;
    }

    done.store(true, Ordering::Release);
    for r in readers {
        r.join().unwrap();
    }
    assert!(total_calls.load(Ordering::Relaxed) >= 8000);
    drop(current_batch);
}
