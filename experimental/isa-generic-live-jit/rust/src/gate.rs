// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Two-phase `#![no_std]` zero-allocation `ANLJIT02` verification and stencil
//! instantiation gate.

use crate::codecs::encode_slot;
use crate::profiles::{
    trap_scan, verify_cfi_preamble, verify_thumb2_it_blocks, verify_varwidth_slot_boundaries,
    CfiPreambleExpectation, PreambleProtection,
};
use crate::sidecar::{
    parse_header, slot_at, template_bytes, Arch, Header, PatchSlotKind, Reject,
    MAX_SLOTS_PER_STENCIL,
};

/// Gate admission configuration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GateCfg {
    /// Optional CFI/KCFI preamble expectations for the stencil entry point.
    pub cfi: Option<CfiPreambleExpectation>,
    /// Maximum allowed patch slots per stencil (defaults to
    /// `MAX_SLOTS_PER_STENCIL = 128`).
    pub max_slots: u32,
}

impl Default for GateCfg {
    fn default() -> Self {
        Self {
            cfi: None,
            max_slots: MAX_SLOTS_PER_STENCIL,
        }
    }
}

/// Literal-pool PC-relative addressing sequence selected for tail fallbacks or
/// wide constants in an adjacent read-only `PF_R` slab page.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LiteralLoadKind {
    /// `x86_64` RIP-relative (`+-2 GiB`).
    X86RipRel,
    /// `AArch64` `ldr Xt, #imm19` literal load (`< 1 MiB` reach ceiling).
    AArch64LdrLiteral,
    /// `AArch64` `adrp + ldr [base, #:lo12:]` (`+-4 GiB` page reach).
    AArch64AdrpLdr,
    /// `RISC-V` `auipc + ld/lw` (`+-2 GiB` reach).
    RiscvAuipcLoad,
    /// `ARM32` / `Thumb-2` PC-relative `ldr ip, [pc, #off]` (`<= 4095 B`).
    ArmPcRelLdr,
    /// Inline `MOVW`/`MOVT` or `MOVZ`/`MOVK` (unbounded absolute address).
    InlineImmediate,
}

/// Validate per-ISA hardware reach bounds from `pc_offset` to `pool_offset`
/// inside a split `RX + PF_R` slab.
///
/// `pc_offset` is the byte offset of the addressing instruction itself. For
/// `X86RipRel`, the signed lower bound reserves 15 bytes for the maximum x86-64
/// instruction length so `pool_offset - (pc_offset + insn_len)` always fits in
/// `i32`. For `ArmPcRelLdr`, ARM32 (`pc_offset + 8`) and Thumb-2
/// (`Align(pc_offset + 4, 4)`) hardware PC biases are applied directly.
pub const fn validate_literal_pool_reach(
    arch: Arch,
    load_kind: LiteralLoadKind,
    pc_offset: u64,
    pool_offset: u64,
) -> Result<(), Reject> {
    let signed_delta = (pool_offset as i128) - (pc_offset as i128);
    match (arch, load_kind) {
        (_, LiteralLoadKind::InlineImmediate) => Ok(()),
        (Arch::X86_64, LiteralLoadKind::X86RipRel) => {
            if signed_delta >= (i32::MIN as i128) + 15 && signed_delta <= i32::MAX as i128 {
                Ok(())
            } else {
                Err(Reject::LiteralReachExceeded)
            }
        }
        (Arch::AArch64, LiteralLoadKind::AArch64LdrLiteral) => {
            // `ldr literal` encodes a signed 19-bit word offset:
            // `[-1 MiB, +1 MiB - 4]` with 4-byte aligned PC and literal.
            if pc_offset % 4 == 0
                && pool_offset % 4 == 0
                && signed_delta >= -(1i128 << 20)
                && signed_delta <= (1i128 << 20) - 4
            {
                Ok(())
            } else {
                Err(Reject::LiteralReachExceeded)
            }
        }
        (Arch::AArch64, LiteralLoadKind::AArch64AdrpLdr) => {
            // `adrp` encodes a signed 21-bit 4 KiB page delta
            // `[-(1 << 20), (1 << 20) - 1]`, and 64-bit
            // `ldr Xt, [base, #:lo12:]` requires 8-byte `pool_offset`
            // alignment.
            let page_delta = ((pool_offset >> 12) as i128) - ((pc_offset >> 12) as i128);
            if pc_offset % 4 == 0
                && pool_offset % 8 == 0
                && page_delta >= -(1i128 << 20)
                && page_delta <= (1i128 << 20) - 1
            {
                Ok(())
            } else {
                Err(Reject::LiteralReachExceeded)
            }
        }
        (Arch::Rv64, LiteralLoadKind::RiscvAuipcLoad) => {
            // `auipc` + signed 12-bit `lo12` on RV64 reaches
            // `[-0x8000_0800, +0x7fff_f7ff]` without 32-bit `auipc` carry wrap.
            if pc_offset % 2 == 0 && signed_delta >= -0x8000_0800 && signed_delta <= 0x7fff_f7ff {
                Ok(())
            } else {
                Err(Reject::LiteralReachExceeded)
            }
        }
        (Arch::Rv32, LiteralLoadKind::RiscvAuipcLoad) => {
            if pc_offset % 2 == 0
                && signed_delta >= i32::MIN as i128
                && signed_delta <= i32::MAX as i128
            {
                Ok(())
            } else {
                Err(Reject::LiteralReachExceeded)
            }
        }
        (Arch::Arm32, LiteralLoadKind::ArmPcRelLdr) => {
            // A32 `ldr Rt, [pc, #+/-imm12]` uses `base = pc_offset + 8`.
            let off = (pool_offset as i128) - ((pc_offset as i128) + 8);
            if pc_offset % 4 == 0 && off >= -4095 && off <= 4095 {
                Ok(())
            } else {
                Err(Reject::LiteralReachExceeded)
            }
        }
        (Arch::Thumb2, LiteralLoadKind::ArmPcRelLdr) => {
            // T32 `ldr.w Rt, [pc, #+/-imm12]` uses `Align(pc_offset + 4, 4)`.
            let base = ((pc_offset as i128) + 4) & !3;
            let off = (pool_offset as i128) - base;
            if pc_offset % 2 == 0 && off >= -4095 && off <= 4095 {
                Ok(())
            } else {
                Err(Reject::LiteralReachExceeded)
            }
        }
        _ => Err(Reject::KindArchMismatch),
    }
}

/// Side condition for the `zerocopy` power-of-two layout validation stencil
/// family: derives `[align - 1, elem_size - 1, log2(elem_size)]` when both
/// `align` and `elem_size` are powers of two in `1..=4096`.
pub const fn zc_pow2_holes(align: u64, elem_size: u64) -> Result<[i64; 3], Reject> {
    let valid_align = align != 0 && (align & (align - 1)) == 0 && align <= 4096;
    let valid_elem = elem_size != 0 && (elem_size & (elem_size - 1)) == 0 && elem_size <= 4096;
    if !valid_align || !valid_elem {
        return Err(Reject::SideCond);
    }
    Ok([
        (align - 1) as i64,
        (elem_size - 1) as i64,
        elem_size.trailing_zeros() as i64,
    ])
}

/// Load-time authenticated `ANLJIT02` sidecar ready for hot-path stencil
/// instantiation.
#[derive(Debug, Clone, Copy)]
pub struct VerifiedSidecar<'a> {
    sidecar: &'a [u8],
    header: Header,
    template: &'a [u8],
    cfg: GateCfg,
    prot: PreambleProtection,
}

fn overlaps(a0: usize, a1: usize, b0: usize, b1: usize) -> bool {
    b1 > b0 && a0 < b1 && a1 > b0
}

impl<'a> VerifiedSidecar<'a> {
    /// Phase 1 (load-time): validate header, slot table geometry, CFI/KCFI
    /// preamble, and sorted pairwise-disjoint slot invariants.
    pub fn verify(sidecar: &'a [u8], cfg: GateCfg) -> Result<Self, Reject> {
        let header = parse_header(sidecar)?;
        let template = template_bytes(sidecar, &header)?;
        if template.is_empty()
            || template.len() % header.arch.template_alignment(header.isa_feature_policy) != 0
        {
            return Err(Reject::TemplateShape);
        }
        if header.slot_count > cfg.max_slots || header.slot_count > MAX_SLOTS_PER_STENCIL {
            return Err(Reject::TooManySlots);
        }

        let prot = verify_cfi_preamble(
            header.arch,
            header.unwind_format,
            header.cfi_profile_flags,
            template,
            cfg.cfi,
        )?;

        let mut prev_end = 0usize;
        for i in 0..header.slot_count as usize {
            let s = slot_at(sidecar, i)?;
            if !s.kind.compatible_with(header.arch, header.isa_feature_policy) {
                return Err(Reject::KindArchMismatch);
            }
            if s.min > s.max {
                return Err(Reject::Domain);
            }
            let (w, aw, al) = s.kind.span(header.arch, header.isa_feature_policy);
            let off = s.off as usize;
            if off % al != 0 {
                return Err(Reject::SlotMisaligned);
            }
            let end = off.checked_add(w).ok_or(Reject::SlotOob)?;
            if end > template.len() {
                return Err(Reject::SlotOob);
            }
            if s.kind == PatchSlotKind::X86BlindedImm64Pair {
                if off < 2 {
                    return Err(Reject::TemplateShape);
                }
                if off - 2 < prev_end {
                    return Err(Reject::SlotOverlap);
                }
                if overlaps(off - 2, off, prot.protected_span.0, prot.protected_span.1) {
                    return Err(Reject::CfiPreamble);
                }
            } else if off < prev_end {
                return Err(Reject::SlotOverlap);
            }
            if overlaps(off, end, prot.protected_span.0, prot.protected_span.1) {
                return Err(Reject::CfiPreamble);
            }
            prev_end = end;

            if aw == 0 {
                if s.aux != 0 {
                    return Err(Reject::ReservedNonZero);
                }
            } else {
                let aux = s.aux as usize;
                if aux % al != 0 {
                    return Err(Reject::SlotMisaligned);
                }
                let aux_end = aux.checked_add(aw).ok_or(Reject::SlotOob)?;
                if aux_end > template.len() {
                    return Err(Reject::SlotOob);
                }
                if s.kind == PatchSlotKind::X86BlindedImm64Pair {
                    let min_aux = end.checked_add(2).ok_or(Reject::SlotOob)?;
                    if aux < min_aux {
                        return Err(Reject::SlotOverlap);
                    }
                    if overlaps(aux - 2, aux, prot.protected_span.0, prot.protected_span.1) {
                        return Err(Reject::CfiPreamble);
                    }
                } else if aux < end {
                    return Err(Reject::SlotOverlap);
                }
                if overlaps(aux, aux_end, prot.protected_span.0, prot.protected_span.1) {
                    return Err(Reject::CfiPreamble);
                }
                prev_end = aux_end;
            }
        }

        verify_varwidth_slot_boundaries(
            header.arch,
            header.isa_feature_policy,
            template,
            sidecar,
            header.slot_count as usize,
            prot,
        )?;

        Ok(Self {
            sidecar,
            header,
            template,
            cfg,
            prot,
        })
    }

    pub const fn header(&self) -> &Header {
        &self.header
    }

    pub const fn template(&self) -> &'a [u8] {
        self.template
    }

    /// Returns the CFI/KCFI preamble expectation authenticated at verify time.
    pub const fn cfi_expectation(&self) -> Option<CfiPreambleExpectation> {
        self.cfg.cfi
    }

    /// Phase 2 (hot-path, zero allocation): instantiate `holes` into `out`,
    /// re-verify non-slot bytes via segmented compare, enforce Thumb-2
    /// `IT`-block width preservation, re-verify CFI preamble, and run
    /// ISA-exact trap-window scanning. Returns the instantiated image length.
    pub fn instantiate(
        &self,
        holes: &[i64],
        blind_key: Option<u64>,
        out: &mut [u8],
    ) -> Result<usize, Reject> {
        let t = self.template;
        if out.len() < t.len() {
            return Err(Reject::OutTooSmall);
        }
        let img = &mut out[..t.len()];
        img.copy_from_slice(t);

        let nslots = self.header.slot_count as usize;
        for i in 0..nslots {
            let s = slot_at(self.sidecar, i)?;
            let v = *holes.get(s.hole as usize).ok_or(Reject::HoleIdx)?;
            encode_slot(self.header.arch, &s, v, blind_key, t, img)?;
        }

        // Segmented byte comparison outside declared slot spans.
        let mut cur = 0usize;
        for i in 0..nslots {
            let s = slot_at(self.sidecar, i)?;
            let (w, aw, _) = s.kind.span(self.header.arch, self.header.isa_feature_policy);
            let off = s.off as usize;
            if img[cur..off] != t[cur..off] {
                return Err(Reject::DecodeMismatch);
            }
            cur = off + w;
            if aw > 0 {
                let aux = s.aux as usize;
                if img[cur..aux] != t[cur..aux] {
                    return Err(Reject::DecodeMismatch);
                }
                cur = aux + aw;
            }
        }
        if img[cur..] != t[cur..] {
            return Err(Reject::DecodeMismatch);
        }

        if self.header.arch == Arch::Thumb2 {
            verify_thumb2_it_blocks(t, img, self.sidecar, nslots, self.header.isa_feature_policy)?;
        }

        // Re-verify CFI preamble on instantiated bytes.
        verify_cfi_preamble(
            self.header.arch,
            self.header.unwind_format,
            self.header.cfi_profile_flags,
            img,
            self.cfg.cfi,
        )?;

        trap_scan(self.header.arch, img, self.prot.trap_scan_excl)?;

        Ok(t.len())
    }
}

/// Convenience one-shot wrapper running Phase 1 verification and Phase 2
/// instantiation.
pub fn instantiate_stencil(
    sidecar: &[u8],
    holes: &[i64],
    blind_key: Option<u64>,
    cfg: GateCfg,
    out: &mut [u8],
) -> Result<usize, Reject> {
    let verified = VerifiedSidecar::verify(sidecar, cfg)?;
    verified.instantiate(holes, blind_key, out)
}
