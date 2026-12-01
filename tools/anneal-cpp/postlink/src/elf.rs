// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Safe, zero-dependency ELF64 little-endian parser for `EM_X86_64` and
//! `EM_AARCH64` objects (`ET_REL`) and linked images (`ET_EXEC` / `ET_DYN`).

use std::fmt;

use serde::Serialize;

// ELF identification and header constants.
const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EV_CURRENT: u8 = 1;
const ELF64_EHDR_SIZE: u16 = 64;
const ELF64_PHDR_SIZE: u16 = 56;
const ELF64_SHDR_SIZE: u16 = 64;
const ELF64_SYM_SIZE: usize = 24;
const ELF64_RELA_SIZE: usize = 24;
const PN_XNUM: u16 = 0xffff;
const SHN_XINDEX: u16 = 0xffff;

pub const ET_REL: u16 = 1;
pub const ET_EXEC: u16 = 2;
pub const ET_DYN: u16 = 3;

pub const EM_X86_64: u16 = 62;
pub const EM_AARCH64: u16 = 183;

// Program header types and flags.
pub const PT_LOAD: u32 = 1;
pub const PT_GNU_STACK: u32 = 0x6474_e551;
pub const PT_GNU_RELRO: u32 = 0x6474_e552;
pub const PT_GNU_PROPERTY: u32 = 0x6474_e553;

pub const PF_X: u32 = 1;
pub const PF_W: u32 = 2;
pub const PF_R: u32 = 4;

// Section header types and flags.
pub const SHT_PROGBITS: u32 = 1;
pub const SHT_SYMTAB: u32 = 2;
pub const SHT_STRTAB: u32 = 3;
pub const SHT_RELA: u32 = 4;
pub const SHT_NOTE: u32 = 7;
pub const SHT_REL: u32 = 9;
pub const SHT_SYMTAB_SHNDX: u32 = 18;
pub const SHT_RELR: u32 = 19;

pub const SHF_WRITE: u64 = 0x1;
pub const SHF_ALLOC: u64 = 0x2;
pub const SHF_EXECINSTR: u64 = 0x4;
pub const SHF_MERGE: u64 = 0x10;
pub const SHF_STRINGS: u64 = 0x20;
pub const SHF_COMPRESSED: u64 = 0x800;

// Special section indices and symbol types.
pub const SHN_UNDEF: u32 = 0;
pub const SHN_LORESERVE: u32 = 0xff00;

pub const STT_SECTION: u8 = 3;
pub const STT_FUNC: u8 = 2;
pub const STT_GNU_IFUNC: u8 = 10;

pub const STB_LOCAL: u8 = 0;

// x86-64 relocation types.
pub const R_X86_64_PC32: u32 = 2;
pub const R_X86_64_PLT32: u32 = 4;
pub const R_X86_64_GOTPCREL: u32 = 9;
pub const R_X86_64_GOTTPOFF: u32 = 22;
pub const R_X86_64_GOTPCRELX: u32 = 41;
pub const R_X86_64_REX_GOTPCRELX: u32 = 42;

// AArch64 relocation types.
pub const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;
pub const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277;
pub const R_AARCH64_JUMP26: u32 = 282;
pub const R_AARCH64_CALL26: u32 = 283;

// GNU property note constants (`NT_GNU_PROPERTY_TYPE_0`).
pub const NT_GNU_PROPERTY_TYPE_0: u32 = 5;
pub const GNU_PROPERTY_AARCH64_FEATURE_1_AND: u32 = 0xc000_0000;
pub const GNU_PROPERTY_X86_FEATURE_1_AND: u32 = 0xc000_0002;
pub const GNU_PROPERTY_X86_FEATURE_1_IBT: u32 = 0x1;
pub const GNU_PROPERTY_X86_FEATURE_1_SHSTK: u32 = 0x2;
pub const GNU_PROPERTY_AARCH64_FEATURE_1_BTI: u32 = 0x1;
pub const GNU_PROPERTY_AARCH64_FEATURE_1_PAC: u32 = 0x2;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum Arch {
    X86_64,
    AArch64,
}

impl fmt::Display for Arch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Arch::X86_64 => f.write_str("x86-64"),
            Arch::AArch64 => f.write_str("aarch64"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "UPPERCASE")]
pub enum ElfType {
    Rel,
    Exec,
    Dyn,
}

#[derive(Debug, Clone)]
pub struct Elf64Header {
    pub e_type: ElfType,
    pub arch: Arch,
    pub e_entry: u64,
    pub e_phoff: u64,
    pub e_shoff: u64,
    pub e_phnum: u32,
    pub e_shnum: u32,
    pub e_shstrndx: u32,
}

#[derive(Debug, Clone, Copy)]
pub struct ProgramHeader {
    pub index: usize,
    pub p_type: u32,
    pub p_flags: u32,
    pub p_offset: u64,
    pub p_vaddr: u64,
    pub p_filesz: u64,
    pub p_memsz: u64,
    pub p_align: u64,
}

#[derive(Debug, Clone)]
pub struct SectionHeader {
    pub index: usize,
    pub name: String,
    pub sh_type: u32,
    pub sh_flags: u64,
    pub sh_addr: u64,
    pub sh_offset: u64,
    pub sh_size: u64,
    pub sh_link: u32,
    pub sh_info: u32,
    pub sh_entsize: u64,
}

#[derive(Debug, Clone)]
pub struct Symbol {
    pub index: usize,
    pub name: String,
    pub st_info: u8,
    pub st_shndx: u32,
    pub st_value: u64,
    pub st_size: u64,
}

impl Symbol {
    pub fn bind(&self) -> u8 {
        self.st_info >> 4
    }

    pub fn sym_type(&self) -> u8 {
        self.st_info & 0x0f
    }

    pub fn is_defined(&self) -> bool {
        self.st_shndx != SHN_UNDEF && self.st_shndx < SHN_LORESERVE
    }
}

#[derive(Debug, Clone, Copy)]
pub struct Rela {
    pub r_offset: u64,
    pub r_sym: u32,
    pub r_type: u32,
    pub r_addend: i64,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct GnuProperties {
    pub present: bool,
    pub x86_ibt: bool,
    pub x86_shstk: bool,
    pub aarch64_bti: bool,
    pub aarch64_pac: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct StackSizeEntry {
    pub func_addr: u64,
    pub stack_bytes: u64,
    pub symbol: Option<String>,
}

#[derive(Debug, Clone)]
pub struct Elf64<'a> {
    bytes: &'a [u8],
    pub header: Elf64Header,
    pub phdrs: Vec<ProgramHeader>,
    pub shdrs: Vec<SectionHeader>,
    pub symbols: Vec<Symbol>,
    pub relas: Vec<(usize, Vec<Rela>)>,
}

fn read_u16(bytes: &[u8], off: usize) -> Result<u16, String> {
    let slice = bytes
        .get(off..off.checked_add(2).ok_or("u16 offset overflow")?)
        .ok_or_else(|| format!("truncated u16 at offset 0x{off:x}"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32(bytes: &[u8], off: usize) -> Result<u32, String> {
    let slice = bytes
        .get(off..off.checked_add(4).ok_or("u32 offset overflow")?)
        .ok_or_else(|| format!("truncated u32 at offset 0x{off:x}"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64(bytes: &[u8], off: usize) -> Result<u64, String> {
    let slice = bytes
        .get(off..off.checked_add(8).ok_or("u64 offset overflow")?)
        .ok_or_else(|| format!("truncated u64 at offset 0x{off:x}"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn read_i64(bytes: &[u8], off: usize) -> Result<i64, String> {
    Ok(read_u64(bytes, off)? as i64)
}

fn slice_u64(bytes: &[u8], off: u64, len: u64) -> Result<&[u8], String> {
    let start = usize::try_from(off).map_err(|_| format!("offset 0x{off:x} exceeds usize"))?;
    let size = usize::try_from(len).map_err(|_| format!("size 0x{len:x} exceeds usize"))?;
    let end = start.checked_add(size).ok_or("byte range overflow")?;
    bytes
        .get(start..end)
        .ok_or_else(|| format!("slice [0x{off:x}..+0x{len:x}) exceeds file length"))
}

fn read_cstr(strtab: &[u8], off: u32) -> Result<String, String> {
    let start = usize::try_from(off).map_err(|_| "string offset exceeds usize")?;
    let tail =
        strtab.get(start..).ok_or_else(|| format!("string offset 0x{off:x} out of bounds"))?;
    let nul = tail
        .iter()
        .position(|&b| b == 0)
        .ok_or_else(|| format!("unterminated string at offset 0x{off:x}"))?;
    String::from_utf8(tail[..nul].to_vec())
        .map_err(|_| format!("non-UTF-8 string at offset 0x{off:x}"))
}

fn align_up(val: usize, align: usize) -> Result<usize, String> {
    let rem = val % align;
    if rem == 0 {
        Ok(val)
    } else {
        val.checked_add(align - rem).ok_or_else(|| "alignment overflow".to_owned())
    }
}

impl<'a> Elf64<'a> {
    /// Parse a little-endian ELF64 object or linked binary fail-closed.
    pub fn parse(bytes: &'a [u8]) -> Result<Self, String> {
        if bytes.len() < usize::from(ELF64_EHDR_SIZE) {
            return Err("file shorter than 64-byte ELF64 header".to_owned());
        }
        if bytes[0..4] != ELF_MAGIC {
            return Err("invalid ELF magic".to_owned());
        }
        if bytes[4] != ELFCLASS64 {
            return Err(format!("unsupported ELF class {} (need ELFCLASS64)", bytes[4]));
        }
        if bytes[5] != ELFDATA2LSB {
            return Err(format!("unsupported ELF endianness {} (need LSB)", bytes[5]));
        }
        if bytes[6] != EV_CURRENT {
            return Err(format!("unsupported EI_VERSION {}", bytes[6]));
        }

        let e_type = match read_u16(bytes, 16)? {
            ET_REL => ElfType::Rel,
            ET_EXEC => ElfType::Exec,
            ET_DYN => ElfType::Dyn,
            other => return Err(format!("unsupported e_type {other}")),
        };
        let arch = match read_u16(bytes, 18)? {
            EM_X86_64 => Arch::X86_64,
            EM_AARCH64 => Arch::AArch64,
            other => return Err(format!("unsupported e_machine {other}")),
        };
        let e_version = read_u32(bytes, 20)?;
        if e_version != 1 {
            return Err(format!("unsupported e_version {e_version}"));
        }
        let e_entry = read_u64(bytes, 24)?;
        let e_phoff = read_u64(bytes, 32)?;
        let e_shoff = read_u64(bytes, 40)?;
        let e_ehsize = read_u16(bytes, 52)?;
        if e_ehsize != ELF64_EHDR_SIZE {
            return Err(format!("unexpected e_ehsize {e_ehsize}"));
        }
        let e_phentsize = read_u16(bytes, 54)?;
        let raw_phnum = read_u16(bytes, 56)?;
        let e_shentsize = read_u16(bytes, 58)?;
        let raw_shnum = read_u16(bytes, 60)?;
        let raw_shstrndx = read_u16(bytes, 62)?;

        // Resolve extended section/program header counts from shdr[0] if used.
        let mut e_shnum = u32::from(raw_shnum);
        let mut e_shstrndx = u32::from(raw_shstrndx);
        let mut e_phnum = u32::from(raw_phnum);
        if e_shoff != 0 {
            if e_shentsize != ELF64_SHDR_SIZE {
                return Err(format!("unexpected e_shentsize {e_shentsize}"));
            }
            let sh0 = slice_u64(bytes, e_shoff, u64::from(ELF64_SHDR_SIZE))?;
            if raw_shnum == 0 {
                let sz = read_u64(sh0, 32)?;
                e_shnum = u32::try_from(sz).map_err(|_| "extended e_shnum exceeds u32")?;
            }
            if raw_shstrndx == SHN_XINDEX {
                e_shstrndx = read_u32(sh0, 40)?;
            }
            if raw_phnum == PN_XNUM {
                e_phnum = read_u32(sh0, 44)?;
            }
        } else if raw_shnum != 0 || raw_phnum == PN_XNUM {
            return Err("section headers required for non-zero e_shnum or PN_XNUM".to_owned());
        }

        // Parse program headers.
        let mut phdrs = Vec::with_capacity(usize::try_from(e_phnum).unwrap_or(0));
        if e_phnum > 0 {
            if e_phentsize != ELF64_PHDR_SIZE {
                return Err(format!("unexpected e_phentsize {e_phentsize}"));
            }
            let total = u64::from(e_phnum)
                .checked_mul(u64::from(ELF64_PHDR_SIZE))
                .ok_or("program header table size overflow")?;
            let table = slice_u64(bytes, e_phoff, total)?;
            for i in 0..usize::try_from(e_phnum).map_err(|_| "e_phnum exceeds usize")? {
                let off = i * usize::from(ELF64_PHDR_SIZE);
                let p_type = read_u32(table, off)?;
                let p_flags = read_u32(table, off + 4)?;
                let p_offset = read_u64(table, off + 8)?;
                let p_vaddr = read_u64(table, off + 16)?;
                let p_filesz = read_u64(table, off + 32)?;
                let p_memsz = read_u64(table, off + 40)?;
                let p_align = read_u64(table, off + 48)?;
                phdrs.push(ProgramHeader {
                    index: i,
                    p_type,
                    p_flags,
                    p_offset,
                    p_vaddr,
                    p_filesz,
                    p_memsz,
                    p_align,
                });
            }
        }

        // Parse section headers.
        let mut raw_shdrs = Vec::new();
        if e_shnum > 0 {
            let total = u64::from(e_shnum)
                .checked_mul(u64::from(ELF64_SHDR_SIZE))
                .ok_or("section header table size overflow")?;
            let table = slice_u64(bytes, e_shoff, total)?;
            let count = usize::try_from(e_shnum).map_err(|_| "e_shnum exceeds usize")?;
            raw_shdrs.reserve(count);
            for i in 0..count {
                let off = i * usize::from(ELF64_SHDR_SIZE);
                raw_shdrs.push((
                    read_u32(table, off)?,
                    read_u32(table, off + 4)?,
                    read_u64(table, off + 8)?,
                    read_u64(table, off + 16)?,
                    read_u64(table, off + 24)?,
                    read_u64(table, off + 32)?,
                    read_u32(table, off + 40)?,
                    read_u32(table, off + 44)?,
                    read_u64(table, off + 56)?,
                ));
            }
        }

        let shstrtab: &[u8] = if e_shnum > 0 {
            let idx = usize::try_from(e_shstrndx).map_err(|_| "e_shstrndx exceeds usize")?;
            let sh = raw_shdrs
                .get(idx)
                .ok_or_else(|| format!("e_shstrndx {e_shstrndx} out of bounds"))?;
            if sh.1 != SHT_STRTAB {
                return Err(format!("section {idx} (.shstrtab) is not SHT_STRTAB"));
            }
            if (sh.2 & SHF_COMPRESSED) != 0 {
                return Err(".shstrtab is compressed".to_owned());
            }
            slice_u64(bytes, sh.4, sh.5)?
        } else {
            &[]
        };

        let mut shdrs = Vec::with_capacity(raw_shdrs.len());
        for (i, sh) in raw_shdrs.into_iter().enumerate() {
            let name = read_cstr(shstrtab, sh.0)?;
            shdrs.push(SectionHeader {
                index: i,
                name,
                sh_type: sh.1,
                sh_flags: sh.2,
                sh_addr: sh.3,
                sh_offset: sh.4,
                sh_size: sh.5,
                sh_link: sh.6,
                sh_info: sh.7,
                sh_entsize: sh.8,
            });
        }

        let header =
            Elf64Header { e_type, arch, e_entry, e_phoff, e_shoff, e_phnum, e_shnum, e_shstrndx };

        let symbols = parse_symtab(bytes, &shdrs)?;
        let relas = parse_relas(bytes, &shdrs)?;

        Ok(Self { bytes, header, phdrs, shdrs, symbols, relas })
    }

    pub fn raw_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    pub fn section_bytes(&self, sh: &SectionHeader) -> Result<&'a [u8], String> {
        if (sh.sh_flags & SHF_COMPRESSED) != 0 {
            return Err(format!("section `{}` is compressed", sh.name));
        }
        slice_u64(self.bytes, sh.sh_offset, sh.sh_size)
    }

    pub fn section_by_name(&self, name: &str) -> Option<&SectionHeader> {
        self.shdrs.iter().find(|s| s.name == name)
    }

    pub fn relas_for_section(&self, sec_idx: usize) -> Option<&[Rela]> {
        self.relas
            .iter()
            .find(|(target, _)| *target == sec_idx)
            .map(|(_, entries)| entries.as_slice())
    }

    /// Resolve `[va, va + len)` inside a `PT_LOAD` file-backed range, returning
    /// the slice and the owning `PT_LOAD` program header.
    pub fn va_to_segment_slice(
        &self,
        va: u64,
        len: u64,
    ) -> Result<(&'a [u8], ProgramHeader), String> {
        let va_end = va.checked_add(len).ok_or("VA range overflow")?;
        for ph in &self.phdrs {
            if ph.p_type != PT_LOAD {
                continue;
            }
            let seg_file_end =
                ph.p_vaddr.checked_add(ph.p_filesz).ok_or("PT_LOAD file range overflow")?;
            if va >= ph.p_vaddr && va_end <= seg_file_end {
                let delta = va - ph.p_vaddr;
                let file_off =
                    ph.p_offset.checked_add(delta).ok_or("PT_LOAD file offset overflow")?;
                let slice = slice_u64(self.bytes, file_off, len)?;
                return Ok((slice, *ph));
            }
        }
        Err(format!("VA range [0x{va:x}..0x{va_end:x}) not mapped by any file-backed PT_LOAD"))
    }

    /// Parse `.note.gnu.property` (falling back to `PT_GNU_PROPERTY` phdr).
    pub fn parse_gnu_properties(&self) -> Result<GnuProperties, String> {
        let data = if let Some(sh) =
            self.shdrs.iter().find(|s| s.name == ".note.gnu.property" && s.sh_type == SHT_NOTE)
        {
            self.section_bytes(sh)?
        } else if let Some(ph) = self.phdrs.iter().find(|p| p.p_type == PT_GNU_PROPERTY) {
            slice_u64(self.bytes, ph.p_offset, ph.p_filesz)?
        } else {
            return Ok(GnuProperties::default());
        };

        let mut props = GnuProperties { present: true, ..GnuProperties::default() };
        let mut off = 0usize;
        while off < data.len() {
            if off + 12 > data.len() {
                return Err("truncated .note.gnu.property note header".to_owned());
            }
            let namesz = usize::try_from(read_u32(data, off)?).map_err(|_| "namesz overflow")?;
            let descsz =
                usize::try_from(read_u32(data, off + 4)?).map_err(|_| "descsz overflow")?;
            let ntype = read_u32(data, off + 8)?;
            let name_start = off + 12;
            let name_end = name_start.checked_add(namesz).ok_or("note name overflow")?;
            let name = data
                .get(name_start..name_end)
                .ok_or("truncated note name in .note.gnu.property")?;
            let desc_start = align_up(name_end, 8)?;
            let desc_end = desc_start.checked_add(descsz).ok_or("note desc overflow")?;
            let desc = data
                .get(desc_start..desc_end)
                .ok_or("truncated note desc in .note.gnu.property")?;
            if ntype == NT_GNU_PROPERTY_TYPE_0 && name == b"GNU\0" {
                let mut poff = 0usize;
                while poff < desc.len() {
                    if poff + 8 > desc.len() {
                        return Err("truncated GNU property entry header".to_owned());
                    }
                    let pr_type = read_u32(desc, poff)?;
                    let pr_datasz = usize::try_from(read_u32(desc, poff + 4)?)
                        .map_err(|_| "pr_datasz overflow")?;
                    let pdata_start = poff + 8;
                    let pdata_end =
                        pdata_start.checked_add(pr_datasz).ok_or("property data overflow")?;
                    let pdata =
                        desc.get(pdata_start..pdata_end).ok_or("truncated GNU property data")?;
                    if pr_type == GNU_PROPERTY_X86_FEATURE_1_AND && pr_datasz == 4 {
                        let bits = read_u32(pdata, 0)?;
                        props.x86_ibt |= (bits & GNU_PROPERTY_X86_FEATURE_1_IBT) != 0;
                        props.x86_shstk |= (bits & GNU_PROPERTY_X86_FEATURE_1_SHSTK) != 0;
                    } else if pr_type == GNU_PROPERTY_AARCH64_FEATURE_1_AND && pr_datasz == 4 {
                        let bits = read_u32(pdata, 0)?;
                        props.aarch64_bti |= (bits & GNU_PROPERTY_AARCH64_FEATURE_1_BTI) != 0;
                        props.aarch64_pac |= (bits & GNU_PROPERTY_AARCH64_FEATURE_1_PAC) != 0;
                    }
                    poff = align_up(pdata_end, 8)?;
                }
            }
            off = align_up(desc_end, 8)?;
        }
        Ok(props)
    }

    /// Parse `.stack_sizes` entries `(u64 LE addr, ULEB128 frame_bytes)` if
    /// present.
    pub fn parse_stack_sizes(&self) -> Result<Option<Vec<StackSizeEntry>>, String> {
        let Some(sh) = self.section_by_name(".stack_sizes") else {
            return Ok(None);
        };
        let data = self.section_bytes(sh)?;
        let mut entries = Vec::new();
        let mut off = 0usize;
        while off < data.len() {
            if off + 8 > data.len() {
                return Err("truncated function address in .stack_sizes".to_owned());
            }
            let func_addr = read_u64(data, off)?;
            off += 8;
            let (stack_bytes, consumed) = decode_uleb128(&data[off..])?;
            off += consumed;
            let symbol = self
                .symbols
                .iter()
                .find(|s| s.is_defined() && s.sym_type() == STT_FUNC && s.st_value == func_addr)
                .map(|s| s.name.clone());
            entries.push(StackSizeEntry { func_addr, stack_bytes, symbol });
        }
        Ok(Some(entries))
    }
}

fn parse_symtab(bytes: &[u8], shdrs: &[SectionHeader]) -> Result<Vec<Symbol>, String> {
    let symtabs: Vec<&SectionHeader> = shdrs.iter().filter(|s| s.sh_type == SHT_SYMTAB).collect();
    if symtabs.is_empty() {
        return Ok(Vec::new());
    }
    if symtabs.len() > 1 {
        return Err("multiple SHT_SYMTAB sections".to_owned());
    }
    let sym_sh = symtabs[0];
    if usize::try_from(sym_sh.sh_entsize).unwrap_or(0) != ELF64_SYM_SIZE {
        return Err(format!("unexpected SHT_SYMTAB sh_entsize {}", sym_sh.sh_entsize));
    }
    if !sym_sh.sh_size.is_multiple_of(ELF64_SYM_SIZE as u64) {
        return Err("SHT_SYMTAB size not a multiple of 24".to_owned());
    }
    let str_idx = usize::try_from(sym_sh.sh_link).map_err(|_| "sh_link exceeds usize")?;
    let str_sh =
        shdrs.get(str_idx).ok_or_else(|| format!("SHT_SYMTAB sh_link {str_idx} out of bounds"))?;
    if str_sh.sh_type != SHT_STRTAB {
        return Err("SHT_SYMTAB sh_link is not SHT_STRTAB".to_owned());
    }
    let sym_bytes = slice_u64(bytes, sym_sh.sh_offset, sym_sh.sh_size)?;
    let str_bytes = slice_u64(bytes, str_sh.sh_offset, str_sh.sh_size)?;

    // Optional SHT_SYMTAB_SHNDX table for objects with >= 0xff00 sections.
    let shndx_bytes: Option<&[u8]> = match shdrs
        .iter()
        .find(|s| s.sh_type == SHT_SYMTAB_SHNDX && s.sh_link as usize == sym_sh.index)
    {
        Some(sh) => Some(slice_u64(bytes, sh.sh_offset, sh.sh_size)?),
        None => None,
    };

    let count = sym_bytes.len() / ELF64_SYM_SIZE;
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let off = i * ELF64_SYM_SIZE;
        let st_name = read_u32(sym_bytes, off)?;
        let st_info = sym_bytes[off + 4];
        let raw_shndx = read_u16(sym_bytes, off + 6)?;
        let st_shndx = if raw_shndx == SHN_XINDEX {
            let table =
                shndx_bytes.ok_or("symbol uses SHN_XINDEX without SHT_SYMTAB_SHNDX section")?;
            read_u32(table, i * 4)?
        } else {
            u32::from(raw_shndx)
        };
        let st_value = read_u64(sym_bytes, off + 8)?;
        let st_size = read_u64(sym_bytes, off + 16)?;
        let name = read_cstr(str_bytes, st_name)?;
        out.push(Symbol { index: i, name, st_info, st_shndx, st_value, st_size });
    }
    Ok(out)
}

fn parse_relas(bytes: &[u8], shdrs: &[SectionHeader]) -> Result<Vec<(usize, Vec<Rela>)>, String> {
    let mut out = Vec::new();
    for sh in shdrs {
        if sh.sh_type != SHT_RELA {
            continue;
        }
        if usize::try_from(sh.sh_entsize).unwrap_or(0) != ELF64_RELA_SIZE {
            return Err(format!(
                "section `{}` has unexpected SHT_RELA sh_entsize {}",
                sh.name, sh.sh_entsize
            ));
        }
        if !sh.sh_size.is_multiple_of(ELF64_RELA_SIZE as u64) {
            return Err(format!("section `{}` size not a multiple of 24", sh.name));
        }
        let target = usize::try_from(sh.sh_info).map_err(|_| "sh_info exceeds usize")?;
        if target >= shdrs.len() {
            return Err(format!("SHT_RELA `{}` targets out-of-bounds section {target}", sh.name));
        }
        if out.iter().any(|(t, _)| *t == target) {
            return Err(format!("duplicate SHT_RELA targeting section {target}"));
        }
        let data = slice_u64(bytes, sh.sh_offset, sh.sh_size)?;
        let count = data.len() / ELF64_RELA_SIZE;
        let mut entries = Vec::with_capacity(count);
        for i in 0..count {
            let off = i * ELF64_RELA_SIZE;
            let r_offset = read_u64(data, off)?;
            let r_info = read_u64(data, off + 8)?;
            let r_addend = read_i64(data, off + 16)?;
            entries.push(Rela {
                r_offset,
                r_sym: (r_info >> 32) as u32,
                r_type: (r_info & 0xffff_ffff) as u32,
                r_addend,
            });
        }
        out.push((target, entries));
    }
    Ok(out)
}

fn decode_uleb128(data: &[u8]) -> Result<(u64, usize), String> {
    let mut val = 0u64;
    let mut shift = 0u32;
    for (idx, &byte) in data.iter().enumerate() {
        let low = u64::from(byte & 0x7f);
        if shift >= 64 || (shift == 63 && low > 1) {
            return Err("ULEB128 overflow in .stack_sizes".to_owned());
        }
        val |= low << shift;
        if (byte & 0x80) == 0 {
            return Ok((val, idx + 1));
        }
        shift += 7;
    }
    Err("unterminated ULEB128 in .stack_sizes".to_owned())
}
