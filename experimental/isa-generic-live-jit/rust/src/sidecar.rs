// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `ANLJIT02` 160-byte read-only sidecar schema, slot kinds, and rejection
//! taxonomy.

/// Magic bytes identifying `ANLJIT02` sidecar tables.
pub const MAGIC: &[u8; 8] = b"ANLJIT02";

/// Sidecar schema version.
pub const SCHEMA_VERSION: u32 = 2;

/// Fixed 16-byte-aligned header length in bytes.
pub const HDR_LEN: usize = 160;

/// Fixed per-slot descriptor record length in bytes.
pub const SLOT_LEN: usize = 24;

/// Maximum number of patch slots admitted per stencil to bound gate latency.
pub const MAX_SLOTS_PER_STENCIL: u32 = 128;

/// Policy bit enabling compressed RISC-V (`RVC`) slots and 2-byte alignment.
/// When clear (default), RISC-V stencils require 4-byte-aligned 32-bit slots.
pub const POL_RVC: u32 = 1 << 0;

/// CFI profile flag: Intel CET Indirect Branch Tracking (`endbr64`/`endbr32`).
pub const CFI_CET_IBT: u32 = 1 << 0;
/// CFI profile flag: ARMv8.5-A Branch Target Identification (`bti c`).
pub const CFI_BTI: u32 = 1 << 1;
/// CFI profile flag: ARMv8.3-A Pointer Authentication (`paciasp`/`pacibsp`).
pub const CFI_PAC: u32 = 1 << 2;
/// CFI profile flag: Software KCFI type-hash preamble check.
pub const CFI_KCFI: u32 = 1 << 3;
/// CFI profile flag: ShadowCallStack reserved register (`x18` or `gp`).
pub const CFI_SCS: u32 = 1 << 4;

/// Supported native target ISAs for `ANLJIT02` stencils.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u16)]
pub enum Arch {
    X86_64 = 1,
    X86_32 = 2,
    AArch64 = 3,
    Arm32 = 4,
    Thumb2 = 5,
    Rv64 = 6,
    Rv32 = 7,
}

impl Arch {
    pub fn from_u16(raw: u16) -> Result<Self, Reject> {
        match raw {
            1 => Ok(Self::X86_64),
            2 => Ok(Self::X86_32),
            3 => Ok(Self::AArch64),
            4 => Ok(Self::Arm32),
            5 => Ok(Self::Thumb2),
            6 => Ok(Self::Rv64),
            7 => Ok(Self::Rv32),
            _ => Err(Reject::BadArch),
        }
    }

    pub const fn is_x86(self) -> bool {
        matches!(self, Self::X86_64 | Self::X86_32)
    }

    pub const fn is_riscv(self) -> bool {
        matches!(self, Self::Rv64 | Self::Rv32)
    }

    pub const fn is_arm32_family(self) -> bool {
        matches!(self, Self::Arm32 | Self::Thumb2)
    }

    /// Required instruction-width alignment of the stencil template length.
    pub const fn template_alignment(self, pol: u32) -> usize {
        match self {
            Self::X86_64 | Self::X86_32 => 1,
            Self::AArch64 | Self::Arm32 => 4,
            Self::Thumb2 => 2,
            Self::Rv64 | Self::Rv32 => {
                if pol & POL_RVC != 0 {
                    2
                } else {
                    4
                }
            }
        }
    }
}

/// Runtime stack-unwinding registration policy declared in `ANLJIT02`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum UnwindFormat {
    /// Leaf or `-C panic=abort` stencil requiring no runtime unwind table.
    NoneOrAbort = 0,
    /// Runtime DWARF `.eh_frame` (`DW_EH_PE_absptr`) registration.
    DwarfEhFrame = 1,
    /// DWARF `.eh_frame` with mandatory `DW_CFA_AARCH64_negate_ra_state`
    /// (`0x2d`) for non-leaf AArch64 PAC stencils.
    DwarfEhFramePac = 2,
    /// Fail-closed 32-bit ARM leaf-only / abort-only policy (`.ARM.exidx`).
    ArmExidxLeafOnly = 3,
    /// Darwin compact unwind / DWARF registration.
    DarwinCompact = 4,
}

impl UnwindFormat {
    pub fn from_u8(raw: u8) -> Result<Self, Reject> {
        match raw {
            0 => Ok(Self::NoneOrAbort),
            1 => Ok(Self::DwarfEhFrame),
            2 => Ok(Self::DwarfEhFramePac),
            3 => Ok(Self::ArmExidxLeafOnly),
            4 => Ok(Self::DarwinCompact),
            _ => Err(Reject::BadUnwindFormat),
        }
    }
}

/// Typed patch-slot codec tags (`ANLJIT02`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum PatchSlotKind {
    X86Imm32 = 0x01,
    X86Imm64 = 0x02,
    X86Disp32 = 0x03,
    X86BlindedImm64Pair = 0x04,
    X86Imm8Sx = 0x05,
    X86Shift8 = 0x06,
    AArch64Bitmask13 = 0x10,
    AArch64MoveWide16 = 0x11,
    AArch64MoveWidePair = 0x12,
    AArch64Imm12 = 0x13,
    AArch64Shift6 = 0x14,
    RiscvImm12 = 0x20,
    RiscvShamt = 0x21,
    RiscvHi20Lo12Pair = 0x22,
    RiscvRvcImm6 = 0x23,
    RiscvRvcShamt = 0x24,
    Arm32MovWT = 0x30,
    Thumb2Shamt32Comp = 0x31,
    Arm32ModImm12 = 0x32,
    Arm32Shift5 = 0x33,
    Thumb2ModImm12 = 0x34,
    Thumb16LsrsImm5 = 0x35,
    Thumb2MovWT = 0x36,
    SlabRoPoolPtr64 = 0x40,
    SlabRoPoolPtr32 = 0x41,
}

impl PatchSlotKind {
    pub fn from_u8(raw: u8) -> Result<Self, Reject> {
        match raw {
            0x01 => Ok(Self::X86Imm32),
            0x02 => Ok(Self::X86Imm64),
            0x03 => Ok(Self::X86Disp32),
            0x04 => Ok(Self::X86BlindedImm64Pair),
            0x05 => Ok(Self::X86Imm8Sx),
            0x06 => Ok(Self::X86Shift8),
            0x10 => Ok(Self::AArch64Bitmask13),
            0x11 => Ok(Self::AArch64MoveWide16),
            0x12 => Ok(Self::AArch64MoveWidePair),
            0x13 => Ok(Self::AArch64Imm12),
            0x14 => Ok(Self::AArch64Shift6),
            0x20 => Ok(Self::RiscvImm12),
            0x21 => Ok(Self::RiscvShamt),
            0x22 => Ok(Self::RiscvHi20Lo12Pair),
            0x23 => Ok(Self::RiscvRvcImm6),
            0x24 => Ok(Self::RiscvRvcShamt),
            0x30 => Ok(Self::Arm32MovWT),
            0x31 => Ok(Self::Thumb2Shamt32Comp),
            0x32 => Ok(Self::Arm32ModImm12),
            0x33 => Ok(Self::Arm32Shift5),
            0x34 => Ok(Self::Thumb2ModImm12),
            0x35 => Ok(Self::Thumb16LsrsImm5),
            0x36 => Ok(Self::Thumb2MovWT),
            0x40 => Ok(Self::SlabRoPoolPtr64),
            0x41 => Ok(Self::SlabRoPoolPtr32),
            _ => Err(Reject::UnknownKind),
        }
    }

    /// Returns `(primary_width, aux_width, required_alignment)` for this slot.
    /// For RISC-V, fixed-width `-c` mode (`pol & POL_RVC == 0`) requires
    /// 4-byte alignment; opt-in `POL_RVC` allows 2-byte alignment.
    pub const fn span(self, arch: Arch, pol: u32) -> (usize, usize, usize) {
        let rv_align = if arch.is_riscv() && (pol & POL_RVC == 0) {
            4
        } else {
            2
        };
        match self {
            Self::X86Imm32 | Self::X86Disp32 => (4, 0, 1),
            Self::X86Imm64 => (8, 0, 1),
            Self::X86BlindedImm64Pair => (8, 8, 1),
            Self::X86Imm8Sx | Self::X86Shift8 => (1, 0, 1),
            Self::AArch64Bitmask13 | Self::AArch64MoveWide16 | Self::AArch64Imm12
            | Self::AArch64Shift6 => (4, 0, 4),
            Self::AArch64MoveWidePair => (4, 4, 4),
            Self::RiscvImm12 | Self::RiscvShamt => (4, 0, rv_align),
            Self::RiscvHi20Lo12Pair => (4, 4, rv_align),
            Self::RiscvRvcImm6 | Self::RiscvRvcShamt => (2, 0, 2),
            Self::Arm32MovWT => (4, 4, 4),
            Self::Arm32ModImm12 | Self::Arm32Shift5 => (4, 0, 4),
            Self::Thumb2Shamt32Comp | Self::Thumb2ModImm12 => (4, 0, 2),
            Self::Thumb16LsrsImm5 => (2, 0, 2),
            Self::Thumb2MovWT => (4, 4, 2),
            Self::SlabRoPoolPtr64 => (8, 0, 8),
            Self::SlabRoPoolPtr32 => (4, 0, 4),
        }
    }

    /// Returns `true` when this slot patches an executable instruction rather
    /// than a read-only literal-pool pointer word.
    pub const fn is_instruction_slot(self) -> bool {
        !matches!(self, Self::SlabRoPoolPtr64 | Self::SlabRoPoolPtr32)
    }

    /// Checks whether `self` is admissible on `(arch, pol)`.
    pub const fn compatible_with(self, arch: Arch, pol: u32) -> bool {
        match self {
            Self::SlabRoPoolPtr64 => matches!(arch, Arch::X86_64 | Arch::AArch64 | Arch::Rv64),
            Self::SlabRoPoolPtr32 => matches!(arch, Arch::X86_32 | Arch::Arm32 | Arch::Thumb2 | Arch::Rv32),
            Self::X86Imm32 | Self::X86Disp32 | Self::X86Imm8Sx | Self::X86Shift8 => arch.is_x86(),
            Self::X86Imm64 | Self::X86BlindedImm64Pair => matches!(arch, Arch::X86_64),
            Self::AArch64Bitmask13
            | Self::AArch64MoveWide16
            | Self::AArch64MoveWidePair
            | Self::AArch64Imm12
            | Self::AArch64Shift6 => matches!(arch, Arch::AArch64),
            Self::RiscvImm12 | Self::RiscvShamt | Self::RiscvHi20Lo12Pair => arch.is_riscv(),
            Self::RiscvRvcImm6 | Self::RiscvRvcShamt => arch.is_riscv() && (pol & POL_RVC != 0),
            Self::Arm32MovWT | Self::Arm32ModImm12 | Self::Arm32Shift5 => {
                matches!(arch, Arch::Arm32)
            }
            Self::Thumb2Shamt32Comp
            | Self::Thumb2ModImm12
            | Self::Thumb16LsrsImm5
            | Self::Thumb2MovWT => matches!(arch, Arch::Thumb2),
        }
    }
}

/// Fail-closed rejection codes returned by the verification gate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reject {
    BadMagic,
    BadVersion,
    BadArch,
    BadPageLog2,
    BadUnwindFormat,
    BadPolicyFlags,
    BadCfiFlags,
    BadScsReg,
    ReservedNonZero,
    Truncated,
    CountMismatch,
    SlotOob,
    SlotMisaligned,
    SlotOverlap,
    KindArchMismatch,
    UnknownKind,
    TooManySlots,
    CfiPreamble,
    PacMissingUnwindCfa,
    Arm32UnwindDisallowed,
    SideCond,
    Domain,
    NotEncodable,
    ZeroBlindingKey,
    TemplateShape,
    ItBlockViolation,
    TrapInWindow,
    DecodeMismatch,
    LiteralReachExceeded,
    HoleIdx,
    OutTooSmall,
}

/// Parsed 160-byte `ANLJIT02` header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Header {
    pub arch: Arch,
    pub min_page_align_log2: u8,
    pub unwind_format: UnwindFormat,
    pub cfi_profile_flags: u32,
    pub isa_feature_policy: u32,
    pub text_sha256: [u8; 32],
    pub rodata_sha256: [u8; 32],
    pub certs_manifest_sha256: [u8; 32],
    pub site_count: u32,
    pub stencil_count: u32,
    pub slot_count: u32,
    pub pool_len: u32,
    pub fact_count: u32,
    pub safepoint_count: u32,
    pub ro_literal_pool_bytes: u32,
    pub scs_reserved_reg: u8,
}

/// Decoded 24-byte patch-slot descriptor.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Slot {
    pub kind: PatchSlotKind,
    pub hole: u8,
    pub off: u32,
    pub aux: u32,
    pub min: i32,
    pub max: i32,
}

pub(crate) fn rd_u16(b: &[u8], o: usize) -> u16 {
    u16::from_le_bytes([b[o], b[o + 1]])
}

pub(crate) fn rd_u32(b: &[u8], o: usize) -> u32 {
    u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]])
}

pub(crate) fn rd_i32(b: &[u8], o: usize) -> i32 {
    rd_u32(b, o) as i32
}

pub(crate) fn wr_u16(b: &mut [u8], o: usize, v: u16) {
    b[o..o + 2].copy_from_slice(&v.to_le_bytes());
}

pub(crate) fn wr_u32(b: &mut [u8], o: usize, v: u32) {
    b[o..o + 4].copy_from_slice(&v.to_le_bytes());
}

pub(crate) fn wr_u64(b: &mut [u8], o: usize, v: u64) {
    b[o..o + 8].copy_from_slice(&v.to_le_bytes());
}

fn rd_hash32(b: &[u8], o: usize) -> [u8; 32] {
    let mut out = [0u8; 32];
    out.copy_from_slice(&b[o..o + 32]);
    out
}

/// Validate that `cfi_profile_flags` contains only known bits admissible for
/// `arch`.
pub(crate) const fn validate_cfi_flags(arch: Arch, cfi_profile_flags: u32) -> Result<(), Reject> {
    let known_cfi = CFI_CET_IBT | CFI_BTI | CFI_PAC | CFI_KCFI | CFI_SCS;
    if cfi_profile_flags & !known_cfi != 0 {
        return Err(Reject::BadCfiFlags);
    }
    if arch.is_arm32_family() && (cfi_profile_flags & CFI_KCFI != 0) {
        return Err(Reject::BadCfiFlags);
    }
    if (cfi_profile_flags & CFI_PAC != 0) && !matches!(arch, Arch::AArch64) {
        return Err(Reject::BadCfiFlags);
    }
    if (cfi_profile_flags & CFI_BTI != 0) && !matches!(arch, Arch::AArch64) {
        return Err(Reject::BadCfiFlags);
    }
    if (cfi_profile_flags & CFI_CET_IBT != 0) && !arch.is_x86() {
        return Err(Reject::BadCfiFlags);
    }
    if (cfi_profile_flags & CFI_SCS != 0) && !matches!(arch, Arch::AArch64 | Arch::Rv64) {
        return Err(Reject::BadCfiFlags);
    }
    Ok(())
}

/// Validate that `unwind_format` is admissible for `(arch, cfi_profile_flags)`.
pub(crate) const fn validate_unwind_format(
    arch: Arch,
    unwind_format: UnwindFormat,
    cfi_profile_flags: u32,
) -> Result<(), Reject> {
    if !arch.is_arm32_family() && matches!(unwind_format, UnwindFormat::ArmExidxLeafOnly) {
        return Err(Reject::BadUnwindFormat);
    }
    if !matches!(arch, Arch::AArch64) && matches!(unwind_format, UnwindFormat::DwarfEhFramePac) {
        return Err(Reject::BadUnwindFormat);
    }
    if matches!(unwind_format, UnwindFormat::DwarfEhFramePac)
        && (cfi_profile_flags & CFI_PAC == 0)
    {
        return Err(Reject::BadUnwindFormat);
    }
    // Fail-closed ARM32 `.ARM.exidx` policy: allow only leaf/abort formats.
    if arch.is_arm32_family()
        && !matches!(
            unwind_format,
            UnwindFormat::NoneOrAbort | UnwindFormat::ArmExidxLeafOnly
        )
    {
        return Err(Reject::Arm32UnwindDisallowed);
    }
    Ok(())
}

/// Parse and validate the 160-byte `ANLJIT02` header without allocating.
pub fn parse_header(b: &[u8]) -> Result<Header, Reject> {
    if b.len() < HDR_LEN {
        return Err(Reject::Truncated);
    }
    if &b[0..8] != MAGIC {
        return Err(Reject::BadMagic);
    }
    if rd_u32(b, 8) != SCHEMA_VERSION {
        return Err(Reject::BadVersion);
    }
    let arch = Arch::from_u16(rd_u16(b, 12))?;
    let pl = b[14];
    if !(pl == 12 || pl == 14 || pl == 16) {
        return Err(Reject::BadPageLog2);
    }
    let unwind_format = UnwindFormat::from_u8(b[15])?;
    let cfi_profile_flags = rd_u32(b, 16);
    validate_cfi_flags(arch, cfi_profile_flags)?;
    validate_unwind_format(arch, unwind_format, cfi_profile_flags)?;

    let isa_feature_policy = rd_u32(b, 20);
    if isa_feature_policy & !POL_RVC != 0 {
        return Err(Reject::BadPolicyFlags);
    }
    if (isa_feature_policy & POL_RVC != 0) && !arch.is_riscv() {
        return Err(Reject::BadPolicyFlags);
    }

    let scs_reserved_reg = b[148];
    let scs_ok = match scs_reserved_reg {
        0 => cfi_profile_flags & CFI_SCS == 0,
        18 => matches!(arch, Arch::AArch64) && (cfi_profile_flags & CFI_SCS != 0),
        3 => matches!(arch, Arch::Rv64) && (cfi_profile_flags & CFI_SCS != 0),
        _ => false,
    };
    if !scs_ok {
        return Err(Reject::BadScsReg);
    }

    if b[149..160].iter().any(|&x| x != 0) {
        return Err(Reject::ReservedNonZero);
    }

    let slot_count = rd_u32(b, 128);
    let pool_len = rd_u32(b, 132);
    let slots_bytes = (slot_count as u64)
        .checked_mul(SLOT_LEN as u64)
        .ok_or(Reject::CountMismatch)?;
    let need = (HDR_LEN as u64)
        .checked_add(slots_bytes)
        .and_then(|v| v.checked_add(pool_len as u64))
        .ok_or(Reject::CountMismatch)?;
    if (b.len() as u64) != need {
        return Err(Reject::CountMismatch);
    }

    Ok(Header {
        arch,
        min_page_align_log2: pl,
        unwind_format,
        cfi_profile_flags,
        isa_feature_policy,
        text_sha256: rd_hash32(b, 24),
        rodata_sha256: rd_hash32(b, 56),
        certs_manifest_sha256: rd_hash32(b, 88),
        site_count: rd_u32(b, 120),
        stencil_count: rd_u32(b, 124),
        slot_count,
        pool_len,
        fact_count: rd_u32(b, 136),
        safepoint_count: rd_u32(b, 140),
        ro_literal_pool_bytes: rd_u32(b, 144),
        scs_reserved_reg,
    })
}

/// Decode the `i`-th 24-byte slot descriptor from a validated sidecar slice.
pub fn slot_at(b: &[u8], i: usize) -> Result<Slot, Reject> {
    if b.len() < HDR_LEN {
        return Err(Reject::Truncated);
    }
    if i >= rd_u32(b, 128) as usize {
        return Err(Reject::SlotOob);
    }
    let off = i
        .checked_mul(SLOT_LEN)
        .and_then(|v| HDR_LEN.checked_add(v))
        .ok_or(Reject::Truncated)?;
    let end = off.checked_add(SLOT_LEN).ok_or(Reject::Truncated)?;
    if end > b.len() {
        return Err(Reject::Truncated);
    }
    // Reserved bytes inside the 24-byte slot record must be zero.
    if b[off + 2] != 0 || b[off + 3] != 0 || b[off + 20..off + 24] != [0, 0, 0, 0] {
        return Err(Reject::ReservedNonZero);
    }
    Ok(Slot {
        kind: PatchSlotKind::from_u8(b[off])?,
        hole: b[off + 1],
        off: rd_u32(b, off + 4),
        aux: rd_u32(b, off + 8),
        min: rd_i32(b, off + 12),
        max: rd_i32(b, off + 16),
    })
}

/// Return the template byte slice referenced by a validated header.
pub fn template_bytes<'a>(b: &'a [u8], h: &Header) -> Result<&'a [u8], Reject> {
    let start = (h.slot_count as usize)
        .checked_mul(SLOT_LEN)
        .and_then(|v| HDR_LEN.checked_add(v))
        .ok_or(Reject::CountMismatch)?;
    let end = start
        .checked_add(h.pool_len as usize)
        .ok_or(Reject::CountMismatch)?;
    if end > b.len() {
        return Err(Reject::Truncated);
    }
    Ok(&b[start..end])
}
