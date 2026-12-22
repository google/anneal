// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Axis 4: fail-closed runtime unwind metadata builder and policy registrar
//! (`UnwindRegistrar`).

use isa_generic_live_jit::{
    Arch, Reject, UnwindFormat, CFI_BTI, CFI_CET_IBT, CFI_KCFI, CFI_PAC, CFI_SCS,
};

use crate::RuntimeError;

/// DWARF CFA opcode `DW_CFA_advance_loc1` (`0x02`).
pub const DW_CFA_ADVANCE_LOC1: u8 = 0x02;

/// DWARF CFA opcode `DW_CFA_advance_loc2` (`0x03`).
pub const DW_CFA_ADVANCE_LOC2: u8 = 0x03;

/// DWARF CFA opcode `DW_CFA_advance_loc4` (`0x04`).
pub const DW_CFA_ADVANCE_LOC4: u8 = 0x04;

/// DWARF CFA opcode `DW_CFA_def_cfa` (`0x0c`).
pub const DW_CFA_DEF_CFA: u8 = 0x0c;

/// DWARF CFA opcode `DW_CFA_advance_loc 4` (`0x40 | 4 = 0x44`, with
/// `code_alignment_factor = 1`).
pub const DW_CFA_ADVANCE_LOC_4: u8 = 0x44;

/// DWARF CFA opcode `DW_CFA_AARCH64_negate_ra_state` (`0x2d`).
pub const DW_CFA_AARCH64_NEGATE_RA_STATE: u8 = 0x2d;

/// DWARF pointer encoding `DW_EH_PE_absptr` (`0x00`), supporting arbitrary
/// `> +-2 GiB` ASLR slab distances.
pub const DW_EH_PE_ABSPTR: u8 = 0x00;

/// AArch64 Pointer Authentication key selected for `.eh_frame` CIE
/// augmentation when `UnwindFormat::DwarfEhFramePac` is active.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AArch64PacKey {
    /// A-key (`paciasp` / `autiasp` / `retaa`): CIE augmentation `"zR\0"`.
    AKey,
    /// B-key (`pacibsp` / `autibsp` / `retab`): CIE augmentation `"zBR\0"`.
    BKey,
}

/// Per-stencil AArch64 Pointer Authentication CFA layout inside a single
/// stencil FDE `[code_addr .. code_addr + code_len)`.
///
/// Multi-stencil batches must register one [`DwarfAbsptrRecord`] per stencil
/// anchored at that stencil's start (or `signed_entry`) rather than emitting a
/// single slab-wide PAC FDE.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AArch64PacCfa {
    /// Signing key (`AKey` -> CIE `"zR\0"`, `BKey` -> CIE `"zBR\0"`).
    pub key: AArch64PacKey,
    /// Byte offset of `paciasp`/`pacibsp` inside the stencil FDE (`0` for
    /// entry-anchored FDEs; `4` if preceded by a 4-byte KCFI tag inside the
    /// FDE range). Must be 4-byte aligned with `sign_insn_offset + 4 < len`.
    pub sign_insn_offset: u32,
    /// Optional byte offset of `autiasp`/`autibsp` before `ret` (`None` for
    /// `retaa`/`retab` epilogues that authenticate atomically on return). When
    /// `Some(off)`, emits a second `DW_CFA_AARCH64_negate_ra_state` at
    /// `off + 4` to clear `RA_SIGN_STATE` before `ret`.
    pub auth_insn_offset: Option<u32>,
}

impl AArch64PacCfa {
    /// Entry-anchored single-stencil PAC FDE returning via `retaa`/`retab`.
    pub const fn entry_reta(key: AArch64PacKey) -> Self {
        Self {
            key,
            sign_insn_offset: 0,
            auth_insn_offset: None,
        }
    }
}

fn emit_advance_loc(buf: &mut Vec<u8>, delta: u32) {
    if delta <= 63 {
        buf.push(0x40 | (delta as u8));
    } else if delta <= u8::MAX as u32 {
        buf.push(DW_CFA_ADVANCE_LOC1);
        buf.push(delta as u8);
    } else if delta <= u16::MAX as u32 {
        buf.push(DW_CFA_ADVANCE_LOC2);
        buf.extend_from_slice(&(delta as u16).to_le_bytes());
    } else {
        buf.push(DW_CFA_ADVANCE_LOC4);
        buf.extend_from_slice(&delta.to_le_bytes());
    }
}

fn parse_advance_loc(stream: &[u8]) -> Option<(u32, usize)> {
    let &op = stream.first()?;
    if (op & 0xc0) == 0x40 {
        let delta = (op & 0x3f) as u32;
        if delta == 0 {
            return None;
        }
        Some((delta, 1))
    } else if op == DW_CFA_ADVANCE_LOC1 && stream.len() >= 2 {
        Some((stream[1] as u32, 2))
    } else if op == DW_CFA_ADVANCE_LOC2 && stream.len() >= 3 {
        Some((u16::from_le_bytes([stream[1], stream[2]]) as u32, 3))
    } else if op == DW_CFA_ADVANCE_LOC4 && stream.len() >= 5 {
        Some((
            u32::from_le_bytes([stream[1], stream[2], stream[3], stream[4]]),
            5,
        ))
    } else {
        None
    }
}

/// Built single-stencil `[CIE][FDE][0]` `.eh_frame` registration record ready
/// for runtime unwinder registration.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DwarfAbsptrRecord {
    /// Raw little-endian `[CIE][FDE][0]` bytes.
    pub bytes: Vec<u8>,
    /// Target pointer width in bytes (`4` or `8`).
    pub ptr_size: u8,
    /// True iff the FDE CFA program carries `DW_CFA_AARCH64_negate_ra_state`.
    pub has_pac_cfa: bool,
    /// Selected AArch64 PAC CFA layout when `has_pac_cfa` is `true`.
    pub pac_cfa: Option<AArch64PacCfa>,
}

impl DwarfAbsptrRecord {
    /// Build a self-contained single-stencil `[CIE][FDE][0]` `DW_EH_PE_absptr`
    /// record for a frameless leaf range `[code_addr .. code_addr + code_len)`.
    ///
    /// When `unwind == UnwindFormat::DwarfEhFramePac`, `pac_cfa` MUST be
    /// `Some(...)` describing the stencil's signing key (`"zR\0"` for A-key or
    /// `"zBR\0"` for B-key), `paciasp`/`pacibsp` offset, and optional
    /// `autiasp`/`autibsp` epilogue offset (`None` for `retaa`/`retab`).
    /// Otherwise `pac_cfa` MUST be `None`.
    pub fn build(
        arch: Arch,
        unwind: UnwindFormat,
        cfi_flags: u32,
        pac_cfa: Option<AArch64PacCfa>,
        code_addr: u64,
        code_len: u64,
    ) -> Result<Self, RuntimeError> {
        validate_unwind_policy(arch, unwind, cfi_flags)?;
        if !matches!(
            unwind,
            UnwindFormat::DwarfEhFrame | UnwindFormat::DwarfEhFramePac
        ) {
            return Err(RuntimeError::UnwindPolicy(Reject::BadUnwindFormat));
        }
        let pac = unwind == UnwindFormat::DwarfEhFramePac;
        if pac != pac_cfa.is_some() {
            return Err(RuntimeError::UnwindPolicy(Reject::BadUnwindFormat));
        }
        if code_addr == 0 || code_len == 0 {
            return Err(RuntimeError::InvalidLayout);
        }
        match arch {
            Arch::AArch64 => {
                if code_addr % 4 != 0 || code_len % 4 != 0 {
                    return Err(RuntimeError::InvalidLayout);
                }
            }
            Arch::Rv64 | Arch::Rv32 => {
                if code_addr % 2 != 0 || code_len % 2 != 0 {
                    return Err(RuntimeError::InvalidLayout);
                }
            }
            _ => {}
        }
        if let Some(cfg) = pac_cfa {
            let sign_end = (cfg.sign_insn_offset as u64)
                .checked_add(4)
                .ok_or(RuntimeError::InvalidLayout)?;
            if cfg.sign_insn_offset % 4 != 0
                || sign_end >= code_len
                || u32::try_from(sign_end).is_err()
            {
                return Err(RuntimeError::InvalidLayout);
            }
            if let Some(auth_off) = cfg.auth_insn_offset {
                let auth_end = (auth_off as u64)
                    .checked_add(4)
                    .ok_or(RuntimeError::InvalidLayout)?;
                if auth_off % 4 != 0 || (auth_off as u64) < sign_end || auth_end >= code_len {
                    return Err(RuntimeError::InvalidLayout);
                }
            }
        }
        let end_addr = code_addr
            .checked_add(code_len)
            .ok_or(RuntimeError::InvalidLayout)?;
        let is_64 = matches!(arch, Arch::X86_64 | Arch::AArch64 | Arch::Rv64);
        let ptr_size: usize = if is_64 { 8 } else { 4 };
        if !is_64
            && (u32::try_from(code_addr).is_err()
                || u32::try_from(code_len).is_err()
                || u32::try_from(end_addr).is_err())
        {
            return Err(RuntimeError::InvalidLayout);
        }

        // Return-address DWARF register and frameless entry CFA instructions
        // per target ABI.
        let (ra_reg, cie_initial_cfa): (u8, &[u8]) = match arch {
            // SysV AMD64: CFA = rsp(7) + 8; rip(16) saved at CFA - 8 (1 * -8).
            Arch::X86_64 => (16, &[DW_CFA_DEF_CFA, 7, 8, 0x80 | 16, 1]),
            // SysV i386: CFA = esp(4) + 4; eip(8) saved at CFA - 4 (1 * -4).
            Arch::X86_32 => (8, &[DW_CFA_DEF_CFA, 4, 4, 0x80 | 8, 1]),
            // AAPCS64 leaf: CFA = sp(31) + 0; x30(lr) unchanged in register.
            Arch::AArch64 => (30, &[DW_CFA_DEF_CFA, 31, 0]),
            // RISC-V psABI leaf: CFA = sp(2) + 0; x1(ra) unchanged in register.
            Arch::Rv64 | Arch::Rv32 => (1, &[DW_CFA_DEF_CFA, 2, 0]),
            Arch::Arm32 | Arch::Thumb2 => {
                return Err(RuntimeError::UnwindPolicy(Reject::Arm32UnwindDisallowed));
            }
        };

        // Build CIE body (version=1, augmentation="zR"/"zBR", code_align=1,
        // data_align=-8/-4, ra_reg, aug_data=[1, DW_EH_PE_absptr], init CFA).
        let mut cie_body = Vec::with_capacity(32);
        cie_body.extend_from_slice(&0u32.to_le_bytes()); // CIE_id = 0
        cie_body.push(1); // version = 1
        if pac_cfa.map(|c| c.key) == Some(AArch64PacKey::BKey) {
            cie_body.extend_from_slice(b"zBR\0");
        } else {
            cie_body.extend_from_slice(b"zR\0");
        }
        cie_body.push(1); // code_alignment_factor = 1 (ULEB128)
        cie_body.push(if is_64 { 0x78 } else { 0x7c }); // data_align = -8 / -4 (SLEB128)
        cie_body.push(ra_reg);
        cie_body.push(1); // augmentation data length = 1
        cie_body.push(DW_EH_PE_ABSPTR);
        cie_body.extend_from_slice(cie_initial_cfa);
        while (4 + cie_body.len()) % ptr_size != 0 {
            cie_body.push(0x00); // DW_CFA_nop padding
        }
        let cie_len = cie_body.len() as u32;
        let cie_total = 4 + cie_body.len();

        // Build FDE body referencing the CIE immediately preceding it.
        let mut fde_body = Vec::with_capacity(48);
        // CIE_pointer = offset from this field back to start of CIE.
        let cie_pointer = (cie_total + 4) as u32;
        fde_body.extend_from_slice(&cie_pointer.to_le_bytes());
        if is_64 {
            fde_body.extend_from_slice(&code_addr.to_le_bytes());
            fde_body.extend_from_slice(&code_len.to_le_bytes());
        } else {
            fde_body.extend_from_slice(&(code_addr as u32).to_le_bytes());
            fde_body.extend_from_slice(&(code_len as u32).to_le_bytes());
        }
        fde_body.push(0); // FDE augmentation data length = 0
        if let Some(cfg) = pac_cfa {
            // Advance PC past `paciasp`/`pacibsp` at `sign_insn_offset` before
            // toggling `RA_SIGN_STATE` on.
            let sign_end = cfg.sign_insn_offset + 4;
            emit_advance_loc(&mut fde_body, sign_end);
            fde_body.push(DW_CFA_AARCH64_NEGATE_RA_STATE);
            if let Some(auth_off) = cfg.auth_insn_offset {
                // Advance PC past `autiasp`/`autibsp` before `ret` and toggle
                // `RA_SIGN_STATE` back off.
                let auth_delta = auth_off - cfg.sign_insn_offset;
                emit_advance_loc(&mut fde_body, auth_delta);
                fde_body.push(DW_CFA_AARCH64_NEGATE_RA_STATE);
            }
        }
        while (4 + fde_body.len()) % ptr_size != 0 {
            fde_body.push(0x00); // DW_CFA_nop padding
        }
        let fde_len = fde_body.len() as u32;

        let mut bytes = Vec::with_capacity(cie_total + 4 + fde_body.len() + 4);
        bytes.extend_from_slice(&cie_len.to_le_bytes());
        bytes.extend_from_slice(&cie_body);
        bytes.extend_from_slice(&fde_len.to_le_bytes());
        bytes.extend_from_slice(&fde_body);
        bytes.extend_from_slice(&0u32.to_le_bytes()); // Zero terminator

        Ok(Self {
            bytes,
            ptr_size: ptr_size as u8,
            has_pac_cfa: pac,
            pac_cfa,
        })
    }

    /// Verify structural invariants of this `[CIE][FDE][0]` record, including
    /// exact `CIE_pointer`, non-zero initial location/range, CIE augmentation
    /// string (`"zR\0"` vs `"zBR\0"`), CIE initial `DW_CFA_def_cfa`, FDE
    /// augmentation length `0`, terminator `0`, and (for PAC) the exact FDE
    /// `DW_CFA_advance_loc*` + `DW_CFA_AARCH64_negate_ra_state` sequence.
    pub fn verify_structure(&self) -> bool {
        let ptr_size = self.ptr_size as usize;
        if !(ptr_size == 4 || ptr_size == 8) || self.bytes.len() < 16 {
            return false;
        }
        if self.has_pac_cfa != self.pac_cfa.is_some() {
            return false;
        }
        let cie_len = u32::from_le_bytes(self.bytes[0..4].try_into().unwrap()) as usize;
        if cie_len < 12 {
            return false;
        }
        let fde_start = match 4usize.checked_add(cie_len) {
            Some(v) if v.checked_add(8).map_or(false, |e| e <= self.bytes.len()) => v,
            _ => return false,
        };
        let cie_id = u32::from_le_bytes(self.bytes[4..8].try_into().unwrap());
        if cie_id != 0 || self.bytes[8] != 1 {
            return false;
        }
        let want_aug: &[u8] = if self.pac_cfa.map(|c| c.key) == Some(AArch64PacKey::BKey) {
            b"zBR\0"
        } else {
            b"zR\0"
        };
        let aug_end = 9 + want_aug.len();
        if aug_end + 5 > fde_start || &self.bytes[9..aug_end] != want_aug {
            return false;
        }
        // After augmentation string: code_align(1), data_align(1), ra_reg(1),
        // aug_len(1), aug_data(1 == DW_EH_PE_ABSPTR), then initial CFA stream.
        if self.bytes[aug_end + 3] != 1 || self.bytes[aug_end + 4] != DW_EH_PE_ABSPTR {
            return false;
        }
        let cie_cfa = &self.bytes[aug_end + 5..fde_start];
        if cie_cfa.first().copied() != Some(DW_CFA_DEF_CFA) {
            return false;
        }

        let fde_len =
            u32::from_le_bytes(self.bytes[fde_start..fde_start + 4].try_into().unwrap()) as usize;
        let fde_hdr_min = 4 + 2 * ptr_size + 1;
        if fde_len < fde_hdr_min {
            return false;
        }
        let term_start = match fde_start
            .checked_add(4)
            .and_then(|v| v.checked_add(fde_len))
        {
            Some(v) if v.checked_add(4) == Some(self.bytes.len()) => v,
            _ => return false,
        };
        let cie_ptr =
            u32::from_le_bytes(self.bytes[fde_start + 4..fde_start + 8].try_into().unwrap())
                as usize;
        if cie_ptr != fde_start + 4 {
            return false;
        }
        let addr_off = fde_start + 8;
        let len_off = addr_off + ptr_size;
        let (addr, len) = if ptr_size == 8 {
            (
                u64::from_le_bytes(self.bytes[addr_off..addr_off + 8].try_into().unwrap()),
                u64::from_le_bytes(self.bytes[len_off..len_off + 8].try_into().unwrap()),
            )
        } else {
            (
                u32::from_le_bytes(self.bytes[addr_off..addr_off + 4].try_into().unwrap()) as u64,
                u32::from_le_bytes(self.bytes[len_off..len_off + 4].try_into().unwrap()) as u64,
            )
        };
        if addr == 0 || len == 0 {
            return false;
        }
        // FDE augmentation data length must be 0.
        if self.bytes[fde_start + 8 + 2 * ptr_size] != 0 {
            return false;
        }
        let term = u32::from_le_bytes(self.bytes[term_start..term_start + 4].try_into().unwrap());
        if term != 0 {
            return false;
        }
        if let Some(cfg) = self.pac_cfa {
            let fde_cfa_start = fde_start + 4 + fde_hdr_min;
            let mut rem = &self.bytes[fde_cfa_start..term_start];
            let Some((delta1, used1)) = parse_advance_loc(rem) else {
                return false;
            };
            if cfg.sign_insn_offset.checked_add(4) != Some(delta1) {
                return false;
            }
            rem = &rem[used1..];
            if rem.first().copied() != Some(DW_CFA_AARCH64_NEGATE_RA_STATE) {
                return false;
            }
            rem = &rem[1..];
            if let Some(auth_off) = cfg.auth_insn_offset {
                let Some((delta2, used2)) = parse_advance_loc(rem) else {
                    return false;
                };
                if delta2 < 4 || auth_off.checked_sub(cfg.sign_insn_offset) != Some(delta2) {
                    return false;
                }
                rem = &rem[used2..];
                if rem.first().copied() != Some(DW_CFA_AARCH64_NEGATE_RA_STATE) {
                    return false;
                }
                rem = &rem[1..];
            }
            if rem.iter().any(|&b| b != 0x00) {
                return false;
            }
        }
        true
    }
}

/// Fail-closed validation of `(arch, unwind, cfi_flags)` matching the
/// `ANLJIT02` sidecar contract (including CFI flag admissibility, AArch64 PAC
/// unwind CFA enforcement, and `Arm32LeafOrAbortGate`).
pub const fn validate_unwind_policy(
    arch: Arch,
    unwind: UnwindFormat,
    cfi_flags: u32,
) -> Result<(), RuntimeError> {
    let known_cfi = CFI_CET_IBT | CFI_BTI | CFI_PAC | CFI_KCFI | CFI_SCS;
    if cfi_flags & !known_cfi != 0 {
        return Err(RuntimeError::UnwindPolicy(Reject::BadCfiFlags));
    }
    if arch.is_arm32_family() && (cfi_flags & CFI_KCFI != 0) {
        return Err(RuntimeError::UnwindPolicy(Reject::BadCfiFlags));
    }
    if (cfi_flags & CFI_PAC != 0) && !matches!(arch, Arch::AArch64) {
        return Err(RuntimeError::UnwindPolicy(Reject::BadCfiFlags));
    }
    if (cfi_flags & CFI_BTI != 0) && !matches!(arch, Arch::AArch64) {
        return Err(RuntimeError::UnwindPolicy(Reject::BadCfiFlags));
    }
    if (cfi_flags & CFI_CET_IBT != 0) && !arch.is_x86() {
        return Err(RuntimeError::UnwindPolicy(Reject::BadCfiFlags));
    }
    if (cfi_flags & CFI_SCS != 0) && !matches!(arch, Arch::AArch64 | Arch::Rv64) {
        return Err(RuntimeError::UnwindPolicy(Reject::BadCfiFlags));
    }
    if !arch.is_arm32_family() && matches!(unwind, UnwindFormat::ArmExidxLeafOnly) {
        return Err(RuntimeError::UnwindPolicy(Reject::BadUnwindFormat));
    }
    if !matches!(arch, Arch::AArch64) && matches!(unwind, UnwindFormat::DwarfEhFramePac) {
        return Err(RuntimeError::UnwindPolicy(Reject::BadUnwindFormat));
    }
    if matches!(unwind, UnwindFormat::DwarfEhFramePac) && (cfi_flags & CFI_PAC == 0) {
        return Err(RuntimeError::UnwindPolicy(Reject::BadUnwindFormat));
    }
    if (cfi_flags & CFI_PAC != 0) && matches!(unwind, UnwindFormat::DwarfEhFrame) {
        return Err(RuntimeError::UnwindPolicy(Reject::PacMissingUnwindCfa));
    }
    if arch.is_arm32_family()
        && !matches!(
            unwind,
            UnwindFormat::NoneOrAbort | UnwindFormat::ArmExidxLeafOnly
        )
    {
        return Err(RuntimeError::UnwindPolicy(Reject::Arm32UnwindDisallowed));
    }
    Ok(())
}

/// Registration artifact returned by [`UnwindRegistrar::register_stencil`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum UnwindRegistration {
    /// Leaf or `-C panic=abort` stencil requiring no runtime unwind table.
    NoneRequired,
    /// Built single-stencil DWARF `.eh_frame` record ready for platform
    /// unwinder hooks.
    DwarfRecord(DwarfAbsptrRecord),
}

/// Runtime per-stencil unwind-table registration hook executed strictly
/// *before* dispatch publication and deregistered strictly *after* epoch
/// reclamation drains.
pub trait UnwindRegistrar {
    fn register_stencil(
        &mut self,
        arch: Arch,
        unwind: UnwindFormat,
        cfi_flags: u32,
        pac_cfa: Option<AArch64PacCfa>,
        code_addr: u64,
        code_len: u64,
    ) -> Result<UnwindRegistration, RuntimeError>;

    fn deregister_stencil(&mut self, reg: UnwindRegistration);
}

/// Default policy-checked registrar enforcing `Arm32LeafOrAbortGate` and
/// constructing verified per-stencil `DwarfAbsptrRecord`s without calling host
/// `libgcc` symbols directly.
#[derive(Debug, Default)]
pub struct PolicyCheckedRegistrar {
    active_registrations: usize,
}

impl PolicyCheckedRegistrar {
    pub const fn new() -> Self {
        Self {
            active_registrations: 0,
        }
    }

    pub const fn active_count(&self) -> usize {
        self.active_registrations
    }
}

impl UnwindRegistrar for PolicyCheckedRegistrar {
    fn register_stencil(
        &mut self,
        arch: Arch,
        unwind: UnwindFormat,
        cfi_flags: u32,
        pac_cfa: Option<AArch64PacCfa>,
        code_addr: u64,
        code_len: u64,
    ) -> Result<UnwindRegistration, RuntimeError> {
        validate_unwind_policy(arch, unwind, cfi_flags)?;
        match unwind {
            UnwindFormat::NoneOrAbort | UnwindFormat::ArmExidxLeafOnly => {
                if pac_cfa.is_some() {
                    return Err(RuntimeError::UnwindPolicy(Reject::BadUnwindFormat));
                }
                Ok(UnwindRegistration::NoneRequired)
            }
            UnwindFormat::DwarfEhFrame | UnwindFormat::DwarfEhFramePac => {
                let rec = DwarfAbsptrRecord::build(
                    arch, unwind, cfi_flags, pac_cfa, code_addr, code_len,
                )?;
                self.active_registrations = self
                    .active_registrations
                    .checked_add(1)
                    .ok_or(RuntimeError::InvalidLayout)?;
                Ok(UnwindRegistration::DwarfRecord(rec))
            }
            UnwindFormat::DarwinCompact => {
                Err(RuntimeError::UnwindPolicy(Reject::BadUnwindFormat))
            }
        }
    }

    fn deregister_stencil(&mut self, reg: UnwindRegistration) {
        if matches!(reg, UnwindRegistration::DwarfRecord(_)) {
            self.active_registrations = self.active_registrations.saturating_sub(1);
        }
    }
}
