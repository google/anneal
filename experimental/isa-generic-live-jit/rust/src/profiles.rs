// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cross-ISA CFI/KCFI preamble verification, Thumb-2 `IT`-block invariant
//! validation, dispatch-pointer tagging, and instruction trap-window scanning.

use crate::sidecar::{
    rd_u16, rd_u32, slot_at, validate_cfi_flags, validate_unwind_format, Arch, PatchSlotKind,
    Reject, UnwindFormat, CFI_BTI, CFI_CET_IBT, CFI_KCFI, CFI_PAC, POL_RVC,
};

const ENDBR64: [u8; 4] = [0xf3, 0x0f, 0x1e, 0xfa];
const ENDBR32: [u8; 4] = [0xf3, 0x0f, 0x1e, 0xfb];
const A64_BTI_C: u32 = 0xd503_245f;
const A64_PACIASP: u32 = 0xd503_233f;
const A64_PACIBSP: u32 = 0xd503_237f;

/// Caller-supplied CFI/KCFI expectations for a stencil entry point.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CfiPreambleExpectation {
    /// Entry offset inside the stencil buffer.
    pub entry: usize,
    /// Expected 32-bit KCFI type hash when `CFI_KCFI` is active.
    pub kcfi_tag: Option<u32>,
    /// True iff `.eh_frame` FDE carries `DW_CFA_AARCH64_negate_ra_state`.
    pub has_pac_unwind_cfa: bool,
}

/// Byte ranges protected by a verified CFI/KCFI preamble.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct PreambleProtection {
    /// Byte span `[start .. end)` that no patch slot may overlap.
    pub protected_span: (usize, usize),
    /// Byte span `[start .. end)` wholly inside verified KCFI tag bytes
    /// excluded from `trap_scan` across x86, AArch64, and RISC-V.
    pub trap_scan_excl: (usize, usize),
}

/// Apply ISA-specific dispatch pointer encoding before publishing to an atomic
/// dispatch slot (`entry | 1` for Thumb-2 interworking; identity otherwise).
pub const fn sign_dispatch_ptr(arch: Arch, raw_entry: usize) -> usize {
    match arch {
        Arch::Thumb2 => raw_entry | 1,
        _ => raw_entry,
    }
}

/// Verify ISA-exact CFI/KCFI preambles and return protected byte spans.
pub fn verify_cfi_preamble(
    arch: Arch,
    unwind: UnwindFormat,
    cfi_flags: u32,
    bytes: &[u8],
    exp: Option<CfiPreambleExpectation>,
) -> Result<PreambleProtection, Reject> {
    validate_cfi_flags(arch, cfi_flags)?;
    validate_unwind_format(arch, unwind, cfi_flags)?;
    let need_kcfi = cfi_flags & CFI_KCFI != 0;
    let need_cet = cfi_flags & CFI_CET_IBT != 0;
    let need_bti = cfi_flags & CFI_BTI != 0;
    let need_pac = cfi_flags & CFI_PAC != 0;
    let need_any = need_kcfi || need_cet || need_bti || need_pac;

    let Some(exp) = exp else {
        return if need_any {
            Err(Reject::CfiPreamble)
        } else {
            Ok(PreambleProtection::default())
        };
    };

    if !need_any && exp.kcfi_tag.is_none() {
        return Ok(PreambleProtection::default());
    }

    let entry = exp.entry;
    match arch {
        Arch::X86_64 | Arch::X86_32 => {
            let mut prot_lo = entry;
            let mut prot_hi = entry;
            let mut excl = (0usize, 0usize);

            if need_kcfi || exp.kcfi_tag.is_some() {
                let tag = exp.kcfi_tag.ok_or(Reject::CfiPreamble)?;
                if entry % 16 != 0 || entry < 16 || entry > bytes.len() {
                    return Err(Reject::CfiPreamble);
                }
                let pre = &bytes[entry - 16..entry];
                if pre[..11].iter().any(|&b| b != 0x90)
                    || pre[11] != 0xb8
                    || rd_u32(pre, 12) != tag
                {
                    return Err(Reject::CfiPreamble);
                }
                prot_lo = entry - 16;
                excl = (entry - 16, entry);
            }

            if need_cet || need_kcfi || exp.kcfi_tag.is_some() {
                let end = entry.checked_add(4).ok_or(Reject::CfiPreamble)?;
                if end > bytes.len() {
                    return Err(Reject::CfiPreamble);
                }
                let want = if arch == Arch::X86_64 {
                    ENDBR64
                } else {
                    ENDBR32
                };
                if bytes[entry..end] != want {
                    return Err(Reject::CfiPreamble);
                }
                prot_hi = end;
            }

            Ok(PreambleProtection {
                protected_span: (prot_lo, prot_hi),
                trap_scan_excl: excl,
            })
        }
        Arch::AArch64 => {
            if entry % 4 != 0 || entry > bytes.len() {
                return Err(Reject::CfiPreamble);
            }
            let mut prot_lo = entry;
            let mut prot_hi = entry;
            let mut excl = (0usize, 0usize);

            if need_kcfi || exp.kcfi_tag.is_some() {
                let tag = exp.kcfi_tag.ok_or(Reject::CfiPreamble)?;
                if entry < 4 || rd_u32(bytes, entry - 4) != tag {
                    return Err(Reject::CfiPreamble);
                }
                prot_lo = entry - 4;
                excl = (entry - 4, entry);
            }

            if need_bti || need_pac || need_kcfi || exp.kcfi_tag.is_some() {
                let end = entry.checked_add(4).ok_or(Reject::CfiPreamble)?;
                if end > bytes.len() {
                    return Err(Reject::CfiPreamble);
                }
                let w = rd_u32(bytes, entry);
                let is_pac = w == A64_PACIASP || w == A64_PACIBSP;
                let is_bti = w == A64_BTI_C;
                if need_pac && !is_pac {
                    return Err(Reject::CfiPreamble);
                }
                if !(is_bti || is_pac) {
                    return Err(Reject::CfiPreamble);
                }
                if is_pac {
                    let cfa_ok = unwind == UnwindFormat::NoneOrAbort
                        || (unwind == UnwindFormat::DwarfEhFramePac && exp.has_pac_unwind_cfa);
                    if !cfa_ok {
                        return Err(Reject::PacMissingUnwindCfa);
                    }
                }
                prot_hi = end;
            }

            Ok(PreambleProtection {
                protected_span: (prot_lo, prot_hi),
                trap_scan_excl: excl,
            })
        }
        Arch::Rv64 | Arch::Rv32 => {
            if need_kcfi || exp.kcfi_tag.is_some() {
                let tag = exp.kcfi_tag.ok_or(Reject::CfiPreamble)?;
                // Enforce 4-byte alignment so RVC relaxation cannot drift tag,
                // and require at least one instruction (`>= 2 B`, or `>= 4 B`
                // via `template_alignment` when `POL_RVC` is clear) at `entry`.
                let has_code = match entry.checked_add(2) {
                    Some(end) => end <= bytes.len(),
                    None => false,
                };
                if entry % 4 != 0 || entry < 4 || !has_code {
                    return Err(Reject::CfiPreamble);
                }
                if rd_u32(bytes, entry - 4) != tag {
                    return Err(Reject::CfiPreamble);
                }
                Ok(PreambleProtection {
                    protected_span: (entry - 4, entry),
                    trap_scan_excl: (entry - 4, entry),
                })
            } else {
                Ok(PreambleProtection::default())
            }
        }
        Arch::Arm32 | Arch::Thumb2 => {
            if need_kcfi || exp.kcfi_tag.is_some() {
                Err(Reject::CfiPreamble)
            } else {
                Ok(PreambleProtection::default())
            }
        }
    }
}

#[inline]
fn is_t32_first_halfword(hw: u16) -> bool {
    (hw >> 11) >= 0b11101
}

#[inline]
fn is_thumb_it(hw: u16) -> bool {
    (hw & 0xff00) == 0xbf00 && (hw & 0x000f) != 0
}

/// Validate Thumb-2 `IT`-block structural invariants:
/// 1. No patch slot overlaps any `IT` instruction (`[ito .. ito + 2)`).
/// 2. Every instruction preserves its exact 16-bit vs 32-bit encoding width
///    after patching and never introduces or nests an `IT` instruction.
/// 3. Every paired `Thumb2MovWT` (`MOVW`/`MOVT`) slot has identical
///    enclosing `IT`-block predication `(it_start, effective_cond)` on both
///    `off` and `aux`.
pub(crate) fn verify_thumb2_it_blocks(
    orig: &[u8],
    patched: &[u8],
    sidecar: &[u8],
    slot_count: usize,
    pol: u32,
) -> Result<(), Reject> {
    if orig.len() != patched.len() {
        return Err(Reject::DecodeMismatch);
    }
    if orig.len() % 2 != 0 {
        return Err(Reject::TemplateShape);
    }

    // Track sorted `Thumb2MovWT` slots in O(1) space: since slots are strictly
    // sorted and pairwise disjoint, at most one `Thumb2MovWT` pair is open at
    // any program counter.
    let mut movwt_idx = 0usize;
    let next_movwt = |idx: &mut usize| -> Result<Option<(usize, usize)>, Reject> {
        while *idx < slot_count {
            let s = slot_at(sidecar, *idx)?;
            *idx += 1;
            if s.kind == PatchSlotKind::Thumb2MovWT {
                return Ok(Some((s.off as usize, s.aux as usize)));
            }
        }
        Ok(None)
    };
    let mut cur_movwt = next_movwt(&mut movwt_idx)?;
    let mut open_pred: Option<(usize, Option<(usize, u16)>)> = None;

    let mut check_movwt = |pc: usize, pred: Option<(usize, u16)>| -> Result<(), Reject> {
        if let Some((expected_aux, off_pred)) = open_pred {
            if pc == expected_aux {
                if pred != off_pred {
                    return Err(Reject::ItBlockViolation);
                }
                open_pred = None;
                cur_movwt = next_movwt(&mut movwt_idx)?;
            } else if pc > expected_aux {
                return Err(Reject::ItBlockViolation);
            }
        }
        if open_pred.is_none() {
            if let Some((m_off, m_aux)) = cur_movwt {
                if pc == m_off {
                    open_pred = Some((m_aux, pred));
                } else if pc > m_off {
                    return Err(Reject::ItBlockViolation);
                }
            }
        }
        Ok(())
    };

    let mut o = 0usize;
    while o + 2 <= orig.len() {
        let hw = rd_u16(orig, o);
        if is_thumb_it(hw) {
            // Reject UNPREDICTABLE IT headers (`firstcond == 0xf`, or
            // `firstcond == 0xe` with `mask != 0x8`).
            let firstcond = (hw >> 4) & 0xf;
            let mask = hw & 0xf;
            if firstcond == 0xf || (firstcond == 0xe && mask != 0x8) {
                return Err(Reject::ItBlockViolation);
            }
            let it_start = o;
            let it_end = o + 2;
            // No slot (primary or aux) may overlap the IT instruction itself.
            for i in 0..slot_count {
                let s = slot_at(sidecar, i)?;
                let (w, aw, _) = s.kind.span(Arch::Thumb2, pol);
                let s0 = s.off as usize;
                let e0 = s0.checked_add(w).ok_or(Reject::SlotOob)?;
                if s0 < it_end && e0 > it_start {
                    return Err(Reject::ItBlockViolation);
                }
                if aw > 0 {
                    let s1 = s.aux as usize;
                    let e1 = s1.checked_add(aw).ok_or(Reject::SlotOob)?;
                    if s1 < it_end && e1 > it_start {
                        return Err(Reject::ItBlockViolation);
                    }
                }
            }
            // IT instruction bytes themselves must remain identical.
            if rd_u16(patched, it_start) != hw {
                return Err(Reject::ItBlockViolation);
            }
            let cnt = 4 - mask.trailing_zeros() as usize;
            let mut cur = it_end;
            let mut k = 0usize;
            while k < cnt {
                if cur + 2 > orig.len() {
                    return Err(Reject::ItBlockViolation);
                }
                let orig_hw = rd_u16(orig, cur);
                let new_hw = rd_u16(patched, cur);
                let orig_32 = is_t32_first_halfword(orig_hw);
                let new_32 = is_t32_first_halfword(new_hw);
                if orig_32 != new_32 || is_thumb_it(orig_hw) || is_thumb_it(new_hw) {
                    return Err(Reject::ItBlockViolation);
                }
                let eff_cond = if k == 0 {
                    firstcond
                } else {
                    (firstcond & 0xe) | ((mask >> (4 - k)) & 1)
                };
                check_movwt(cur, Some((it_start, eff_cond)))?;
                let step = if orig_32 { 4 } else { 2 };
                if cur + step > orig.len() {
                    return Err(Reject::ItBlockViolation);
                }
                cur += step;
                k += 1;
            }
            o = cur;
        } else {
            let new_hw = rd_u16(patched, o);
            let orig_32 = is_t32_first_halfword(hw);
            let new_32 = is_t32_first_halfword(new_hw);
            if orig_32 != new_32 || is_thumb_it(new_hw) {
                return Err(Reject::ItBlockViolation);
            }
            check_movwt(o, None)?;
            let step = if orig_32 { 4 } else { 2 };
            if o + step > orig.len() {
                return Err(Reject::TemplateShape);
            }
            o += step;
        }
    }
    if open_pred.is_some() || cur_movwt.is_some() {
        return Err(Reject::ItBlockViolation);
    }
    Ok(())
}

/// Validate decoded instruction boundaries for variable-width 2-byte-aligned
/// ISAs (`Thumb2` and RISC-V with `POL_RVC`):
/// - Every instruction-patching slot span (primary and aux) must match an exact
///   decoded `(pc, width)` instruction boundary.
/// - Every non-instruction slot span (`SlabRoPoolPtr32`/`SlabRoPoolPtr64`) must
///   start and end on exact decoded instruction boundaries without straddling a
///   32-bit instruction.
/// - Truncated trailing 32-bit halfwords and unsupported `>32-bit` RISC-V
///   encodings are rejected with `Reject::TemplateShape`.
pub(crate) fn verify_varwidth_slot_boundaries(
    arch: Arch,
    pol: u32,
    template: &[u8],
    sidecar: &[u8],
    slot_count: usize,
    prot: PreambleProtection,
) -> Result<(), Reject> {
    let kcfi_tag = match arch {
        Arch::Thumb2 => None,
        Arch::Rv64 | Arch::Rv32 if (pol & POL_RVC) != 0 => {
            if prot.protected_span.1 > prot.protected_span.0 {
                Some(prot.protected_span)
            } else {
                None
            }
        }
        _ => return Ok(()),
    };

    // Helper cursor yielding all sorted `(off, width, is_instruction_slot)`
    // spans without allocating.
    let mut slot_idx = 0usize;
    let mut in_aux = false;
    let next_span =
        |idx: &mut usize, aux_phase: &mut bool| -> Result<Option<(usize, usize, bool)>, Reject> {
            if *idx < slot_count {
                let s = slot_at(sidecar, *idx)?;
                let is_insn = s.kind.is_instruction_slot();
                let (w, aw, _) = s.kind.span(arch, pol);
                if !*aux_phase {
                    if aw > 0 {
                        *aux_phase = true;
                    } else {
                        *idx += 1;
                    }
                    return Ok(Some((s.off as usize, w, is_insn)));
                } else {
                    *idx += 1;
                    *aux_phase = false;
                    return Ok(Some((s.aux as usize, aw, is_insn)));
                }
            }
            Ok(None)
        };

    let mut pending = next_span(&mut slot_idx, &mut in_aux)?;
    let mut in_data_end: Option<usize> = None;
    let mut pc = 0usize;
    while pc < template.len() {
        if let Some((tag_lo, tag_hi)) = kcfi_tag {
            if pc == tag_lo {
                if in_data_end.is_some() {
                    return Err(Reject::SlotMisaligned);
                }
                pc = tag_hi;
                continue;
            }
        }
        if pc + 2 > template.len() {
            return Err(Reject::TemplateShape);
        }
        let hw = rd_u16(template, pc);
        let step = match arch {
            Arch::Thumb2 => {
                if is_t32_first_halfword(hw) {
                    4
                } else {
                    2
                }
            }
            Arch::Rv64 | Arch::Rv32 => {
                if (hw & 0b11) != 0b11 {
                    2
                } else if (hw & 0x1c) != 0x1c {
                    4
                } else {
                    return Err(Reject::TemplateShape);
                }
            }
            _ => unreachable!(),
        };
        if pc + step > template.len() {
            return Err(Reject::TemplateShape);
        }
        let next_pc = pc + step;
        if let Some((tag_lo, _)) = kcfi_tag {
            if pc < tag_lo && next_pc > tag_lo {
                return Err(Reject::TemplateShape);
            }
        }
        if let Some(end) = in_data_end {
            if next_pc > end {
                return Err(Reject::SlotMisaligned);
            }
            if next_pc == end {
                in_data_end = None;
                pending = next_span(&mut slot_idx, &mut in_aux)?;
            }
        } else if let Some((need_off, need_w, is_insn)) = pending {
            if need_off < pc {
                return Err(Reject::SlotMisaligned);
            }
            if need_off == pc {
                if is_insn {
                    if need_w != step {
                        return Err(Reject::SlotMisaligned);
                    }
                    pending = next_span(&mut slot_idx, &mut in_aux)?;
                } else {
                    let end = need_off.checked_add(need_w).ok_or(Reject::SlotOob)?;
                    if next_pc > end {
                        return Err(Reject::SlotMisaligned);
                    }
                    if next_pc == end {
                        pending = next_span(&mut slot_idx, &mut in_aux)?;
                    } else {
                        in_data_end = Some(end);
                    }
                }
            }
        }
        pc = next_pc;
    }

    if in_data_end.is_some() || pending.is_some() {
        return Err(Reject::SlotMisaligned);
    }
    Ok(())
}

/// Scan instantiated machine code for forbidden syscall/trap/break opcodes.
pub(crate) fn trap_scan(
    arch: Arch,
    img: &[u8],
    excl: (usize, usize),
) -> Result<(), Reject> {
    match arch {
        Arch::X86_64 | Arch::X86_32 => {
            // Linear full-image scan excluding pairs wholly inside verified
            // KCFI tag bytes (`excl`). Covers both slot windows and 0-slot
            // stencils uniformly.
            for abs in 0..img.len().saturating_sub(1) {
                if excl.1 > excl.0 && abs >= excl.0 && abs + 2 <= excl.1 {
                    continue;
                }
                let pair = (img[abs], img[abs + 1]);
                if pair == (0x0f, 0x05)
                    || pair == (0x0f, 0x34)
                    || pair == (0xcd, 0x80)
                {
                    return Err(Reject::TrapInWindow);
                }
            }
        }
        Arch::AArch64 => {
            let mut o = 0usize;
            while o + 4 <= img.len() {
                if excl.1 > excl.0 && o >= excl.0 && o + 4 <= excl.1 {
                    o += 4;
                    continue;
                }
                let w = rd_u32(img, o);
                let m = w & 0xffe0_001f;
                if m == 0xd400_0001
                    || m == 0xd400_0002
                    || m == 0xd400_0003
                    || m == 0xd420_0000
                    || m == 0xd440_0000
                {
                    return Err(Reject::TrapInWindow);
                }
                o += 4;
            }
        }
        Arch::Rv64 | Arch::Rv32 => {
            let mut o = 0usize;
            while o + 2 <= img.len() {
                let in_excl_2 = excl.1 > excl.0 && o >= excl.0 && o + 2 <= excl.1;
                if !in_excl_2 && rd_u16(img, o) == 0x9002 {
                    return Err(Reject::TrapInWindow);
                }
                if o + 4 <= img.len() {
                    let in_excl_4 = excl.1 > excl.0 && o >= excl.0 && o + 4 <= excl.1;
                    if !in_excl_4 {
                        let w = rd_u32(img, o);
                        if w == 0x0000_0073 || w == 0x0010_0073 {
                            return Err(Reject::TrapInWindow);
                        }
                    }
                }
                o += 2;
            }
        }
        Arch::Arm32 => {
            let mut o = 0usize;
            while o + 4 <= img.len() {
                let w = rd_u32(img, o);
                // Reject SVC, plus BKPT, HVC, SMC, and ARMv8 HLT for all
                // `cond != 0xf` (including CONSTRAINED UNPREDICTABLE non-AL
                // encodings).
                let cond_ok = (w >> 28) != 0xf;
                let is_svc = (w & 0x0f00_0000) == 0x0f00_0000;
                let is_bkpt = cond_ok && (w & 0x0ff0_00f0) == 0x0120_0070;
                let is_hvc = cond_ok && (w & 0x0ff0_00f0) == 0x0140_0070;
                let is_smc = cond_ok && (w & 0x0ff0_00f0) == 0x0160_0070;
                let is_hlt = cond_ok && (w & 0x0ff0_00f0) == 0x0100_0070;
                if is_svc || is_bkpt || is_hvc || is_smc || is_hlt {
                    return Err(Reject::TrapInWindow);
                }
                o += 4;
            }
        }
        Arch::Thumb2 => {
            let mut o = 0usize;
            while o + 2 <= img.len() {
                let h = rd_u16(img, o);
                // Reject T16 SVC, BKPT, HLT, and T32 HVC / SMC.
                let is_t16_trap =
                    (h & 0xff00) == 0xdf00 || (h & 0xff00) == 0xbe00 || (h & 0xffc0) == 0xba80;
                let is_t32_hvc_smc = o + 4 <= img.len()
                    && (h & 0xffe0) == 0xf7e0
                    && (rd_u16(img, o + 2) & 0xf000) == 0x8000;
                if is_t16_trap || is_t32_hvc_smc {
                    return Err(Reject::TrapInWindow);
                }
                o += 2;
            }
        }
    }
    Ok(())
}
