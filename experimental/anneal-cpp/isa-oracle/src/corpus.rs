// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Built-in dual-ISA canonical and adversarial differential test corpus.

use crate::{Arch, CaseExpectation, CaseSpec, X86DecoderLane};

/// Return the built-in adversarial and canonical dual-ISA test corpus covering
/// `x86-64` (`Anneal.ElfX86` + `WordSimd`) and `AArch64` (`Anneal.ElfAArch64`).
pub fn default_adversarial_corpus() -> Vec<CaseSpec> {
    vec![
        CaseSpec {
            id: "x86_41_90_xchg".to_string(),
            description: "REX.B + 0x90 decodes as xchg eax, r8d (not nop)".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![0x41, 0x90],
            expectation: CaseExpectation::FullMatch,
        },
        CaseSpec {
            id: "x86_redundant_66_nop".to_string(),
            description: "Legal multi-0x66 alignment NOP (66 66 90)".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![0x66, 0x66, 0x90],
            expectation: CaseExpectation::FullMatch,
        },
        CaseSpec {
            id: "x86_prefix_ret_and_nops".to_string(),
            description: "Canonical rep ret (F3 C3), rex.W nop (48 90), and cs multi-byte nop"
                .to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![
                0x66, 0x2E, 0x0F, 0x1F, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x90, 0xF3, 0xC3,
            ],
            expectation: CaseExpectation::FullMatch,
        },
        CaseSpec {
            id: "x86_over_15b_gp0".to_string(),
            description: "16-byte instruction exceeds x86-64 #GP(0) 15-byte cap".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![
                0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
                0x66, 0x90,
            ],
            expectation: CaseExpectation::ExpectedDecodeNone,
        },
        CaseSpec {
            id: "x86_lock_on_reg_ud".to_string(),
            description: "LOCK prefix on register-operand ADD is #UD".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![0xF0, 0x01, 0xC0],
            expectation: CaseExpectation::ExpectedDecodeNone,
        },
        CaseSpec {
            id: "x86_vex_l0_vpaddw".to_string(),
            description: "VEX.128 (L=0) vpaddw xmm1, xmm2, xmm3".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![0xC5, 0xE9, 0xFD, 0xCB],
            expectation: CaseExpectation::FullMatch,
        },
        CaseSpec {
            id: "x86_vex_l1_vpaddw".to_string(),
            description: "VEX.256 (L=1) vpaddw ymm1, ymm2, ymm3".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![0xC5, 0xED, 0xFD, 0xCB],
            expectation: CaseExpectation::FullMatch,
        },
        CaseSpec {
            id: "x86_vpmaxuw_and_vpbroadcastd".to_string(),
            description: "VEX.256 vpmaxuw (0F38 3E) and vpbroadcastd ymm0, [rdi]".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![0xC4, 0xE2, 0x6D, 0x3E, 0xCB, 0xC4, 0xE2, 0x7D, 0x58, 0x07],
            expectation: CaseExpectation::FullMatch,
        },
        CaseSpec {
            id: "x86_vpminud_0x3b_gap".to_string(),
            description: "VEX.256 vpminud (0F38 3B) fails closed (distinct from vpmaxuw 0x3E)"
                .to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![0xC4, 0xE2, 0x6D, 0x3B, 0xCB],
            expectation: CaseExpectation::ExpectedDecodeNone,
        },
        CaseSpec {
            id: "x86_movsxd_and_mov32".to_string(),
            description: "Sign-extending movsxd vs zero-extending mov r8d, [rsi+4]".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![0x48, 0x63, 0x06, 0x44, 0x8B, 0x46, 0x04],
            expectation: CaseExpectation::FullMatch,
        },
        CaseSpec {
            id: "x86_imul_imm8_0x6b".to_string(),
            description: "0x6B imul r32, r/m32, imm8 full oracle parity".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![0x6B, 0xC0, 0x02],
            expectation: CaseExpectation::FullMatch,
        },
        CaseSpec {
            id: "x86_lock_imul_6b".to_string(),
            description: "LOCK 0x6B imul fails closed as DECODE_NONE".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![0xF0, 0x6B, 0xC0, 0x02],
            expectation: CaseExpectation::ExpectedDecodeNone,
        },
        CaseSpec {
            id: "x86_word_simd_loop_kernel".to_string(),
            description: "34-byte looped AVX2 16-bit word SIMD kernel".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            bytes: vec![
                0x41, 0x80, 0x38, 0x00, 0x74, 0x0C, 0x48, 0x63, 0x06, 0xC5, 0xFD, 0xFD, 0x04, 0x07,
                0xC5, 0xFE, 0x7F, 0x07, 0x49, 0x83, 0xC0, 0x01, 0x48, 0x83, 0xC6, 0x04, 0xFF, 0xC9,
                0x75, 0xE2, 0xC5, 0xF8, 0x77, 0xC3,
            ],
            expectation: CaseExpectation::FullMatch,
        },
        CaseSpec {
            id: "a64_ret_nop_udiv".to_string(),
            description: "AArch64 udiv x0, x0, x1; nop; ret".to_string(),
            arch: Arch::AArch64,
            x86_lane: X86DecoderLane::Base,
            bytes: vec![
                0x00, 0x08, 0xC1, 0x9A, // udiv x0, x0, x1
                0x1F, 0x20, 0x03, 0xD5, // nop
                0xC0, 0x03, 0x5F, 0xD6, // ret
            ],
            expectation: CaseExpectation::FullMatch,
        },
        CaseSpec {
            id: "a64_ldp_overlap_unpred".to_string(),
            description: "AArch64 ldp x0, x0, [x0] (Rt == Rt2 UNPREDICTABLE)".to_string(),
            arch: Arch::AArch64,
            x86_lane: X86DecoderLane::Base,
            bytes: vec![0x00, 0x00, 0x40, 0xA9],
            expectation: CaseExpectation::ExpectedDecodeNone,
        },
        CaseSpec {
            id: "a64_x31_sp_vs_xzr".to_string(),
            description: "AArch64 x31 disambiguation: add sp, adds xzr, ands xzr (tst)".to_string(),
            arch: Arch::AArch64,
            x86_lane: X86DecoderLane::Base,
            bytes: vec![
                0xFF, 0x43, 0x00, 0x91, // add sp, sp, #0x10 (x31 = SP)
                0x1F, 0x00, 0x00, 0xB1, // adds xzr, x0, #0 / cmn x0, #0 (x31 = XZR)
                0x1F, 0x00, 0x01, 0xEA, // ands xzr, x0, x1 / tst x0, x1 (x31 = XZR)
            ],
            expectation: CaseExpectation::FullMatch,
        },
    ]
}
