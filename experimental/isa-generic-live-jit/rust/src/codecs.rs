// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure, total, decode-after-encode verified patch-slot codecs across
//! `x86`/`x86_64`, `AArch64`, `RV32`/`RV64`/`RVC`, `ARM32`, and `Thumb-2`.

use crate::sidecar::{rd_u16, rd_u32, wr_u16, wr_u32, wr_u64, Arch, PatchSlotKind, Reject, Slot};

/// AArch64 logical-immediate encoder (inverse of `DecodeBitMasks`).
/// Returns `(N, immr, imms)`.
pub fn a64_encode_bitmask(v: u64, sf64: bool) -> Option<(u32, u32, u32)> {
    let v = if sf64 {
        v
    } else {
        if v >> 32 != 0 {
            return None;
        }
        v | (v << 32)
    };
    if v == 0 || v == u64::MAX {
        return None;
    }
    let mut e = 64u32;
    while e > 2 {
        let h = e / 2;
        let mask = (1u64 << h) - 1;
        if (v & mask) != ((v >> h) & mask) {
            break;
        }
        e = h;
    }
    if !sf64 && e == 64 {
        return None;
    }
    let emask = if e == 64 { u64::MAX } else { (1u64 << e) - 1 };
    let elt = v & emask;
    let ones = elt.count_ones();
    if ones == 0 || ones == e {
        return None;
    }
    let run = (1u64 << ones) - 1;
    let mut found = None;
    for r in 0..e {
        let rot = if r == 0 {
            run
        } else {
            ((run >> r) | (run << (e - r))) & emask
        };
        if rot == elt {
            found = Some(r);
            break;
        }
    }
    let immr = found?;
    let n = if e == 64 { 1 } else { 0 };
    let size_bits: u32 = match e {
        64 => 0,
        32 => 0b00_0000,
        16 => 0b10_0000,
        8 => 0b11_0000,
        4 => 0b11_1000,
        2 => 0b11_1100,
        _ => return None,
    };
    let imms = size_bits | (ones - 1);
    Some((n, immr, imms))
}

/// AArch64 `DecodeBitMasks` used for decode-after-encode verification.
pub fn a64_decode_bitmask(n: u32, immr: u32, imms: u32, sf64: bool) -> Option<u64> {
    if n > 1 || immr > 63 || imms > 63 || (!sf64 && n != 0) {
        return None;
    }
    let combined = (n << 6) | ((!imms) & 0x3f);
    if combined == 0 {
        return None;
    }
    let len = 31 - combined.leading_zeros();
    if len < 1 {
        return None;
    }
    let e = 1u32 << len;
    let levels = e - 1;
    let s = imms & levels;
    let r = immr & levels;
    if s == levels {
        return None;
    }
    let emask = if e == 64 { u64::MAX } else { (1u64 << e) - 1 };
    let welem = (1u64 << (s + 1)) - 1;
    let rot = if r == 0 {
        welem
    } else {
        ((welem >> r) | (welem << (e - r))) & emask
    };
    let mut out = 0u64;
    let mut i = 0;
    while i < 64 {
        out |= rot << i;
        i += e;
    }
    if !sf64 {
        if n != 0 {
            return None;
        }
        out &= 0xffff_ffff;
    }
    Some(out)
}

/// A32 modified immediate encoder: `value = imm8 ROR (2 * rot)`.
pub fn arm_encode_modimm(v: u32) -> Option<u32> {
    for rot in 0..16u32 {
        let imm8 = v.rotate_left(2 * rot);
        if imm8 <= 0xff {
            return Some((rot << 8) | imm8);
        }
    }
    None
}

/// A32 modified immediate decoder.
pub fn arm_decode_modimm(x: u32) -> u32 {
    (x & 0xff).rotate_right(2 * ((x >> 8) & 0xf))
}

/// T32 `ThumbExpandImm` encoder returning 12-bit `i:imm3:imm8`.
pub fn t2_encode_modimm(v: u32) -> Option<u32> {
    if v <= 0xff {
        return Some(v);
    }
    let b = v & 0xff;
    if v == (b << 16) | b {
        return Some(0x100 | b);
    }
    let b1 = (v >> 8) & 0xff;
    if b1 != 0 && v == (b1 << 24) | (b1 << 8) {
        return Some(0x200 | b1);
    }
    if v == b.wrapping_mul(0x0101_0101) {
        return Some(0x300 | b);
    }
    for n in 8..32u32 {
        let u = v.rotate_left(n);
        if (0x80..=0xff).contains(&u) {
            return Some((n << 7) | (u & 0x7f));
        }
    }
    None
}

/// T32 `ThumbExpandImm` decoder.
pub fn t2_decode_modimm(x: u32) -> u32 {
    let x = x & 0xfff;
    let imm8 = x & 0xff;
    if x >> 10 == 0 {
        match (x >> 8) & 3 {
            0 => imm8,
            1 => (imm8 << 16) | imm8,
            2 => (imm8 << 24) | (imm8 << 8),
            _ => imm8.wrapping_mul(0x0101_0101),
        }
    } else {
        let u = 0x80 | (x & 0x7f);
        u.rotate_right(x >> 7)
    }
}

fn t2_get_imm12(hw1: u16, hw2: u16) -> u32 {
    (((hw1 as u32 >> 10) & 1) << 11) | (((hw2 as u32 >> 12) & 7) << 8) | (hw2 as u32 & 0xff)
}

fn t2_put_imm12(hw1: u16, hw2: u16, x: u32) -> (u16, u16) {
    let h1 = (hw1 & !(1 << 10)) | ((((x >> 11) & 1) as u16) << 10);
    let h2 = (hw2 & !0x70ff) | ((((x >> 8) & 7) as u16) << 12) | ((x & 0xff) as u16);
    (h1, h2)
}

fn t2_put_imm16(hw1: u16, hw2: u16, v: u32) -> (u16, u16) {
    let imm4 = (v >> 12) & 0xf;
    let i = (v >> 11) & 1;
    let imm3 = (v >> 8) & 7;
    let imm8 = v & 0xff;
    (
        (hw1 & !0x040f) | ((i as u16) << 10) | imm4 as u16,
        (hw2 & !0x70ff) | ((imm3 as u16) << 12) | imm8 as u16,
    )
}

fn t2_get_imm16(hw1: u16, hw2: u16) -> u32 {
    ((hw1 as u32 & 0xf) << 12)
        | (((hw1 as u32 >> 10) & 1) << 11)
        | (((hw2 as u32 >> 12) & 7) << 8)
        | (hw2 as u32 & 0xff)
}

fn sext(v: u32, bits: u32) -> i64 {
    ((v as i64) << (64 - bits)) >> (64 - bits)
}

/// Exact RV64 semantics of `lui rd, hi20; addiw rd, rd, lo12`.
pub fn rv64_lui_addiw_value(lui: u32, addiw: u32) -> i64 {
    let hi = (lui & 0xffff_f000) as i32 as i64;
    let lo = sext(addiw >> 20, 12);
    ((hi.wrapping_add(lo)) as i32) as i64
}

/// Atomic RISC-V `hi20`/`lo12` split compensating for sign-extension of bit 11
/// in `addi`/`addiw`.
pub fn rv_hi_lo_atomic(v: i64) -> (u32, u32) {
    let u = v as u32;
    ((u.wrapping_add(0x800) >> 12) & 0xfffff, u & 0xfff)
}

fn check_domain(v: i64, s: &Slot, lo: i64, hi: i64) -> Result<(), Reject> {
    if v < lo || v > hi || v < s.min as i64 || v > s.max as i64 {
        Err(Reject::Domain)
    } else {
        Ok(())
    }
}

/// Check domain bounds for 64-bit slots whose full width exceeds
/// `Slot.{min,max}` (`i32`): enforce `[s.min..s.max]` when narrowed below the
/// full `i32` sentinel.
fn check_domain_wide64(v: i64, s: &Slot) -> Result<(), Reject> {
    if s.min > i32::MIN && v < s.min as i64 {
        return Err(Reject::Domain);
    }
    if s.max < i32::MAX && v > s.max as i64 {
        return Err(Reject::Domain);
    }
    Ok(())
}

/// Check domain bounds for unsigned 32-bit slots (`0..=u32::MAX`): enforces
/// narrowed `Slot.{min,max}` bounds without capping full-width `u32` values at
/// `i32::MAX`.
fn check_domain_u32(v: i64, s: &Slot) -> Result<(), Reject> {
    if v < 0 || v > u32::MAX as i64 {
        return Err(Reject::Domain);
    }
    check_domain_wide64(v, s)
}

/// Encode a single validated slot into `img` using template `t` for shape
/// checks and decode-after-encode verification.
pub(crate) fn encode_slot(
    arch: Arch,
    s: &Slot,
    v: i64,
    blind_key: Option<u64>,
    t: &[u8],
    img: &mut [u8],
) -> Result<(), Reject> {
    use PatchSlotKind::*;
    let o = s.off as usize;
    match s.kind {
        X86Imm32 | X86Disp32 => {
            check_domain(v, s, i32::MIN as i64, i32::MAX as i64)?;
            wr_u32(img, o, v as i32 as u32);
        }
        X86Imm64 => {
            check_domain_wide64(v, s)?;
            wr_u64(img, o, v as u64);
        }
        X86BlindedImm64Pair => {
            check_domain_wide64(v, s)?;
            let k = blind_key.filter(|&k| k != 0).ok_or(Reject::ZeroBlindingKey)?;
            let a = s.aux as usize;
            // Verify both immediates belong to disjoint `movabs r64, imm64`
            // instructions (`48/49 b8..bf`) on both template and patched image.
            if o < 2
                || a < o.saturating_add(10)
                || (t[o - 2] & 0xfe) != 0x48
                || (t[o - 1] & 0xf8) != 0xb8
                || (t[a - 2] & 0xfe) != 0x48
                || (t[a - 1] & 0xf8) != 0xb8
                || img[o - 2..o] != t[o - 2..o]
                || img[a - 2..a] != t[a - 2..a]
            {
                return Err(Reject::TemplateShape);
            }
            let blinded = (v as u64) ^ k;
            wr_u64(img, o, blinded);
            wr_u64(img, a, k);
            let got = u64::from_le_bytes(img[o..o + 8].try_into().unwrap())
                ^ u64::from_le_bytes(img[a..a + 8].try_into().unwrap());
            if got != v as u64 {
                return Err(Reject::DecodeMismatch);
            }
        }
        X86Imm8Sx => {
            check_domain(v, s, -128, 127)?;
            img[o] = v as i8 as u8;
        }
        X86Shift8 => {
            let max_sh = if matches!(arch, Arch::X86_64) { 63 } else { 31 };
            check_domain(v, s, 0, max_sh)?;
            img[o] = v as u8;
        }
        AArch64Bitmask13 => {
            let w = rd_u32(t, o);
            if (w >> 23) & 0x3f != 0b10_0100 {
                return Err(Reject::TemplateShape);
            }
            let sf = (w >> 31) & 1 == 1;
            // Reject unallocated `sf == 0 && N == 1` and reserved template
            // bitmask encodings.
            if (!sf && ((w >> 22) & 1) != 0)
                || a64_decode_bitmask((w >> 22) & 1, (w >> 16) & 0x3f, (w >> 10) & 0x3f, sf)
                    .is_none()
            {
                return Err(Reject::TemplateShape);
            }
            if sf {
                check_domain_wide64(v, s)?;
            } else {
                check_domain_u32(v, s)?;
            }
            let (n, immr, imms) = a64_encode_bitmask(v as u64, sf).ok_or(Reject::NotEncodable)?;
            let nw = (w & !(0x1fff << 10)) | (n << 22) | (immr << 16) | (imms << 10);
            if a64_decode_bitmask((nw >> 22) & 1, (nw >> 16) & 0x3f, (nw >> 10) & 0x3f, sf)
                != Some(v as u64)
            {
                return Err(Reject::DecodeMismatch);
            }
            wr_u32(img, o, nw);
        }
        AArch64MoveWide16 => {
            let w = rd_u32(t, o);
            // MOVZ/MOVK/MOVN: bits[28:23] == 100101, opc in {00, 10, 11},
            // and 32-bit encodings (`sf == 0`) forbid `hw >= 2` (bit 22 set).
            let opc = (w >> 29) & 3;
            if ((w >> 23) & 0x3f) != 0b10_0101
                || opc == 1
                || ((w >> 31) == 0 && ((w >> 22) & 1) != 0)
            {
                return Err(Reject::TemplateShape);
            }
            check_domain(v, s, 0, u16::MAX as i64)?;
            let nw = (w & !(0xffff << 5)) | ((v as u32) << 5);
            if ((nw >> 5) & 0xffff) != v as u32 {
                return Err(Reject::DecodeMismatch);
            }
            wr_u32(img, o, nw);
        }
        AArch64MoveWidePair => {
            let a = s.aux as usize;
            let (w0, w1) = (rd_u32(t, o), rd_u32(t, a));
            // MOVZ Wd, #imm16 (hw=0); MOVK Wd, #imm16, LSL #16 (hw=1), same
            // non-WZR Rd.
            let rd = w0 & 0x1f;
            if (w0 & 0xffe0_0000) != 0x5280_0000
                || (w1 & 0xffe0_0000) != 0x72a0_0000
                || rd != (w1 & 0x1f)
                || rd == 31
            {
                return Err(Reject::TemplateShape);
            }
            check_domain_u32(v, s)?;
            let lo = (v as u32) & 0xffff;
            let hi = (v as u32) >> 16;
            let n0 = (w0 & !(0xffff << 5)) | (lo << 5);
            let n1 = (w1 & !(0xffff << 5)) | (hi << 5);
            if (((n0 >> 5) & 0xffff) | (((n1 >> 5) & 0xffff) << 16)) != v as u32 {
                return Err(Reject::DecodeMismatch);
            }
            wr_u32(img, o, n0);
            wr_u32(img, a, n1);
        }
        AArch64Imm12 => {
            let w = rd_u32(t, o);
            // ADD/SUB (immediate): bits[28:24] == 10001, shift bit[22] in
            // {0, 1}.
            if ((w >> 24) & 0x1f) != 0b1_0001 || ((w >> 23) & 1) != 0 {
                return Err(Reject::TemplateShape);
            }
            check_domain(v, s, 0, 4095)?;
            let nw = (w & !(0xfff << 10)) | ((v as u32) << 10);
            if ((nw >> 10) & 0xfff) != v as u32 {
                return Err(Reject::DecodeMismatch);
            }
            wr_u32(img, o, nw);
        }
        AArch64Shift6 => {
            let w = rd_u32(t, o);
            // UBFM LSR alias: sf opc=10 100110 N immr imms with imms == 31/63.
            if (w & 0x7f80_0000) != 0x5300_0000 {
                return Err(Reject::TemplateShape);
            }
            let sf = (w >> 31) & 1 == 1;
            let top = if sf { 63 } else { 31 };
            if ((w >> 10) & 0x3f) != top || ((w >> 22) & 1) != u32::from(sf) {
                return Err(Reject::TemplateShape);
            }
            check_domain(v, s, 0, top as i64)?;
            let nw = (w & !(0x3f << 16)) | ((v as u32) << 16);
            if ((nw >> 16) & 0x3f) != v as u32 {
                return Err(Reject::DecodeMismatch);
            }
            wr_u32(img, o, nw);
        }
        RiscvImm12 => {
            let w = rd_u32(t, o);
            if (w & 0x7f) != 0x13 {
                return Err(Reject::TemplateShape);
            }
            let f3 = (w >> 12) & 7;
            // Disallow shift opcodes (f3=1, f3=5) under Imm12.
            if f3 == 1 || f3 == 5 {
                return Err(Reject::TemplateShape);
            }
            check_domain(v, s, -2048, 2047)?;
            let nw = (w & 0x000f_ffff) | (((v as u32) & 0xfff) << 20);
            if sext(nw >> 20, 12) != v {
                return Err(Reject::DecodeMismatch);
            }
            wr_u32(img, o, nw);
        }
        RiscvShamt => {
            let w = rd_u32(t, o);
            let f3 = (w >> 12) & 7;
            let f6 = w >> 26;
            let f6_ok = (f3 == 1 && f6 == 0) || (f3 == 5 && (f6 == 0 || f6 == 0x10));
            if (w & 0x7f) != 0x13 || !f6_ok {
                return Err(Reject::TemplateShape);
            }
            if arch == Arch::Rv32 && ((w >> 25) & 1) != 0 {
                return Err(Reject::TemplateShape);
            }
            let max = if arch == Arch::Rv64 { 63 } else { 31 };
            check_domain(v, s, 0, max)?;
            let sh_mask = if arch == Arch::Rv64 { 0x3f } else { 0x1f };
            let nw = (w & !(sh_mask << 20)) | ((v as u32) << 20);
            if ((nw >> 20) & sh_mask) != v as u32 {
                return Err(Reject::DecodeMismatch);
            }
            wr_u32(img, o, nw);
        }
        RiscvHi20Lo12Pair => {
            let a = s.aux as usize;
            let (wl, wa) = (rd_u32(t, o), rd_u32(t, a));
            if (wl & 0x7f) != 0x37 {
                return Err(Reject::TemplateShape);
            }
            let addiw = (wa & 0x707f) == 0x001b;
            let addi = (wa & 0x707f) == 0x0013;
            let rd = (wl >> 7) & 0x1f;
            if rd == 0 || !(addiw || addi) || ((wa >> 7) & 0x1f) != rd || ((wa >> 15) & 0x1f) != rd
            {
                return Err(Reject::TemplateShape);
            }
            if addiw && arch == Arch::Rv32 {
                return Err(Reject::TemplateShape);
            }
            check_domain(v, s, i32::MIN as i64, i32::MAX as i64)?;
            let (hi, lo) = rv_hi_lo_atomic(v);
            let nl = (wl & 0xfff) | (hi << 12);
            let na = (wa & 0x000f_ffff) | (lo << 20);
            let got = if addiw {
                rv64_lui_addiw_value(nl, na)
            } else {
                let raw = ((nl & 0xffff_f000) as i32 as i64).wrapping_add(sext(na >> 20, 12));
                if arch == Arch::Rv32 {
                    (raw as i32) as i64
                } else {
                    raw
                }
            };
            if got != v {
                return Err(Reject::DecodeMismatch);
            }
            wr_u32(img, o, nl);
            wr_u32(img, a, na);
        }
        RiscvRvcImm6 => {
            let h = rd_u16(t, o);
            if (h & 0xec03) != 0x8801 {
                return Err(Reject::TemplateShape);
            }
            check_domain(v, s, -32, 31)?;
            let u = (v as u16) & 0x3f;
            let nh = (h & !0x107c) | (((u >> 5) & 1) << 12) | ((u & 0x1f) << 2);
            let dec = (((nh >> 12) & 1) << 5) | ((nh >> 2) & 0x1f);
            if sext(dec as u32, 6) != v {
                return Err(Reject::DecodeMismatch);
            }
            wr_u16(img, o, nh);
        }
        RiscvRvcShamt => {
            let h = rd_u16(t, o);
            if (h & 0xec03) != 0x8001 || (arch == Arch::Rv32 && ((h >> 12) & 1) != 0) {
                return Err(Reject::TemplateShape);
            }
            let max = if arch == Arch::Rv64 { 63 } else { 31 };
            check_domain(v, s, 1, max)?;
            let u = v as u16;
            let nh = (h & !0x107c) | (((u >> 5) & 1) << 12) | ((u & 0x1f) << 2);
            let dec = (((nh >> 12) & 1) << 5) | ((nh >> 2) & 0x1f);
            if dec as i64 != v {
                return Err(Reject::DecodeMismatch);
            }
            wr_u16(img, o, nh);
        }
        Arm32ModImm12 => {
            let w = rd_u32(t, o);
            let op = (w >> 21) & 0xf;
            let rn = (w >> 16) & 0xf;
            let rd = (w >> 12) & 0xf;
            let bad_regs = (matches!(op, 8 | 9 | 10 | 11) && rd != 0)
                || (!matches!(op, 8 | 9 | 10 | 11) && rd == 15)
                || (matches!(op, 13 | 15) && rn != 0);
            if (w >> 28) == 0xf
                || ((w >> 25) & 7) != 0b001
                || (((w >> 23) & 3) == 0b10 && ((w >> 20) & 1) == 0)
                || bad_regs
            {
                return Err(Reject::TemplateShape);
            }
            check_domain_u32(v, s)?;
            let x = arm_encode_modimm(v as u32).ok_or(Reject::NotEncodable)?;
            if arm_decode_modimm(x) != v as u32 {
                return Err(Reject::DecodeMismatch);
            }
            wr_u32(img, o, (w & !0xfff) | x);
        }
        Arm32Shift5 => {
            let w = rd_u32(t, o);
            let rd = (w >> 12) & 0xf;
            let rm = w & 0xf;
            if (w >> 28) == 0xf
                || (w & 0x0fef_0070) != 0x01a0_0020
                || rd == 15
                || rm == 15
            {
                return Err(Reject::TemplateShape);
            }
            // Reject 0 because imm5 == 0 encodes LSR #32 in ARM32.
            check_domain(v, s, 1, 31)?;
            let nw = (w & !(0x1f << 7)) | ((v as u32) << 7);
            if ((nw >> 7) & 0x1f) != v as u32 {
                return Err(Reject::DecodeMismatch);
            }
            wr_u32(img, o, nw);
        }
        Arm32MovWT => {
            let a = s.aux as usize;
            let (w0, w1) = (rd_u32(t, o), rd_u32(t, a));
            let rd = (w0 >> 12) & 0xf;
            if (w0 >> 28) == 0xf
                || (w1 >> 28) == 0xf
                || (w0 >> 28) != (w1 >> 28)
                || (w0 & 0x0ff0_0000) != 0x0300_0000
                || (w1 & 0x0ff0_0000) != 0x0340_0000
                || rd != ((w1 >> 12) & 0xf)
                || rd == 15
            {
                return Err(Reject::TemplateShape);
            }
            check_domain_u32(v, s)?;
            let put = |w: u32, x: u32| (w & !0x000f_0fff) | ((x >> 12) << 16) | (x & 0xfff);
            let get = |w: u32| (((w >> 16) & 0xf) << 12) | (w & 0xfff);
            let n0 = put(w0, (v as u32) & 0xffff);
            let n1 = put(w1, (v as u32) >> 16);
            if (get(n0) | (get(n1) << 16)) != v as u32 {
                return Err(Reject::DecodeMismatch);
            }
            wr_u32(img, o, n0);
            wr_u32(img, a, n1);
        }
        Thumb2ModImm12 => {
            let (h1, h2) = (rd_u16(t, o), rd_u16(t, o + 2));
            let op = (h1 >> 5) & 0xf;
            let s_bit = (h1 >> 4) & 1;
            let rn = h1 & 0xf;
            let rd = (h2 >> 8) & 0xf;
            let regs_ok = match op {
                0 | 4 => rn != 13 && rn != 15 && rd != 13 && (rd != 15 || s_bit == 1),
                1 | 10 | 11 | 14 => rn != 13 && rn != 15 && rd != 13 && rd != 15,
                2 | 3 => rn != 13 && rd != 13 && rd != 15,
                8 | 13 => rn != 15 && (rd != 15 || s_bit == 1) && (rd != 13 || rn == 13),
                _ => false,
            };
            if (h1 & 0xfa00) != 0xf000 || (h2 & 0x8000) != 0 || !regs_ok {
                return Err(Reject::TemplateShape);
            }
            check_domain_u32(v, s)?;
            let x = t2_encode_modimm(v as u32).ok_or(Reject::NotEncodable)?;
            let (n1, n2) = t2_put_imm12(h1, h2, x);
            if t2_decode_modimm(t2_get_imm12(n1, n2)) != v as u32 {
                return Err(Reject::DecodeMismatch);
            }
            wr_u16(img, o, n1);
            wr_u16(img, o + 2, n2);
        }
        Thumb16LsrsImm5 => {
            let h = rd_u16(t, o);
            if (h & 0xf800) != 0x0800 {
                return Err(Reject::TemplateShape);
            }
            // Reject 0 because imm5 == 0 encodes LSR #32 in Thumb-16.
            check_domain(v, s, 1, 31)?;
            let nh = (h & !(0x1f << 6)) | ((v as u16) << 6);
            if ((nh >> 6) & 0x1f) != v as u16 {
                return Err(Reject::DecodeMismatch);
            }
            wr_u16(img, o, nh);
        }
        Thumb2Shamt32Comp => {
            let (h1, h2) = (rd_u16(t, o), rd_u16(t, o + 2));
            let rd = (h2 >> 8) & 0xf;
            let rm = h2 & 0xf;
            if (h1 & 0xffef) != 0xea4f
                || (h2 & 0x8030) != 0
                || rd == 13
                || rd == 15
                || rm == 13
                || rm == 15
            {
                return Err(Reject::TemplateShape);
            }
            check_domain(v, s, 1, 31)?;
            let c = 32 - v as u16;
            let n2 = (h2 & !0x70c0) | (((c >> 2) & 7) << 12) | ((c & 3) << 6);
            let dec = (((n2 >> 12) & 7) << 2) | ((n2 >> 6) & 3);
            if dec != c {
                return Err(Reject::DecodeMismatch);
            }
            wr_u16(img, o + 2, n2);
        }
        Thumb2MovWT => {
            let a = s.aux as usize;
            let (a1, a2, b1, b2) = (rd_u16(t, o), rd_u16(t, o + 2), rd_u16(t, a), rd_u16(t, a + 2));
            let rd = (a2 >> 8) & 0xf;
            if (a1 & 0xfbf0) != 0xf240
                || (b1 & 0xfbf0) != 0xf2c0
                || (a2 & 0x8000) != 0
                || (b2 & 0x8000) != 0
                || rd != ((b2 >> 8) & 0xf)
                || rd == 13
                || rd == 15
            {
                return Err(Reject::TemplateShape);
            }
            check_domain_u32(v, s)?;
            let (n1, n2) = t2_put_imm16(a1, a2, (v as u32) & 0xffff);
            let (m1, m2) = t2_put_imm16(b1, b2, (v as u32) >> 16);
            if (t2_get_imm16(n1, n2) | (t2_get_imm16(m1, m2) << 16)) != v as u32 {
                return Err(Reject::DecodeMismatch);
            }
            wr_u16(img, o, n1);
            wr_u16(img, o + 2, n2);
            wr_u16(img, a, m1);
            wr_u16(img, a + 2, m2);
        }
        SlabRoPoolPtr64 => {
            check_domain_wide64(v, s)?;
            wr_u64(img, o, v as u64);
        }
        SlabRoPoolPtr32 => {
            check_domain_u32(v, s)?;
            wr_u32(img, o, v as u32);
        }
    }
    Ok(())
}
