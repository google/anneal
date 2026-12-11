#![forbid(unsafe_code)]
//! Zero-dependency, `#![forbid(unsafe_code)]` ELF64 + Unix `ar` / Rust `.rlib`
//! pre-link and post-link reference auditor for Linux `x86_64`.
//!
//! Closes all five ELF64 pre-main / archive-smuggling bypass vectors:
//!   (a) `--entry` `e_entry` redirection
//!   (b) User `#[unsafe(no_mangle)] __libc_start_main` definition
//!   (c) `-Wl,--wrap=__libc_start_main` interposition
//!   (d) `no_std` / user `.init_array` symbol-name spoofing
//!   (e) Byte-copied `libc.a` `STT_GNU_IFUNC` object inside a user `.a`/`.rlib`
//! Plus `.rlib` pre-link enforcement against:
//!   - GNU thin archives (`!<thin>\n`) and linker scripts masquerading as `.a`
//!   - Raw LLVM bitcode CGUs (`BC\xc0\xde`) and embedded `.llvmbc` sections
//!     (which override ELF `.text`/`.init_array` under LTO)
//!   - Foreign non-`.rcgu.o` object members bundled inside `.rlib`s
//!   - `#[unsafe(link_section = ".init_array")]`, `SHT_INIT_ARRAY`/`FINI_ARRAY`/
//!     `PREINIT_ARRAY`, `.init`/`.fini`/`.ctors`/`.dtors`, `STT_GNU_IFUNC`, and
//!     `global_asm!` startup/hook injection.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::Path;
use std::process::ExitCode;

// ELF64 constants
const ELF_MAGIC: &[u8; 4] = b"\x7fELF";
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const ET_REL: u16 = 1;
const ET_EXEC: u16 = 2;
const ET_DYN: u16 = 3;
const EM_X86_64: u16 = 62;

// Program header types
#[allow(dead_code)]
const PT_DYNAMIC: u32 = 2;
const PT_INTERP: u32 = 3;
const PT_GNU_STACK: u32 = 0x6474_e551;

// Section header types
const SHT_SYMTAB: u32 = 2;
const SHT_RELA: u32 = 4;
const SHT_DYNAMIC: u32 = 6;
const SHT_DYNSYM: u32 = 11;
const SHT_INIT_ARRAY: u32 = 14;
const SHT_FINI_ARRAY: u32 = 15;
const SHT_PREINIT_ARRAY: u32 = 16;

// Section flags
const SHF_EXECINSTR: u64 = 0x4;

// Dynamic tags
const DT_NULL: i64 = 0;
const DT_NEEDED: i64 = 1;
const DT_INIT: i64 = 12;
const DT_FINI: i64 = 13;
const DT_RPATH: i64 = 15;
const DT_INIT_ARRAY: i64 = 25;
const DT_FINI_ARRAY: i64 = 26;
const DT_INIT_ARRAYSZ: i64 = 27;
const DT_FINI_ARRAYSZ: i64 = 28;
const DT_RUNPATH: i64 = 29;
const DT_PREINIT_ARRAY: i64 = 32;
const DT_PREINIT_ARRAYSZ: i64 = 33;

// Symbol types / special section indices
const STT_FUNC: u8 = 2;
const STT_GNU_IFUNC: u8 = 10;
const SHN_UNDEF: u16 = 0;

// x86_64 relocation types
const R_X86_64_GLOB_DAT: u32 = 6;
const R_X86_64_JUMP_SLOT: u32 = 7;
const R_X86_64_RELATIVE: u32 = 8;
const R_X86_64_IRELATIVE: u32 = 37;

// Unix ar magics & LLVM bitcode magics
const AR_MAGIC: &[u8; 8] = b"!<arch>\n";
const AR_THIN_MAGIC: &[u8; 8] = b"!<thin>\n";
const LLVM_BC_MAGIC: &[u8; 4] = b"BC\xc0\xde";
const LLVM_BC_WRAPPER_MAGIC: &[u8; 4] = &[0xde, 0xc0, 0x17, 0x0b];

// Symbols that untrusted user crates / static archives must never define.
const FORBIDDEN_DEFINED_SYMS: &[&str] = &[
    "_start",
    "_start_c",
    "__libc_start_main",
    "_init",
    "_fini",
    "frame_dummy",
    "__do_global_dtors_aux",
    "__do_init",
    "__do_fini",
    "_IO_stdfiles_init",
    "release_registered_frames",
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ElfProfile {
    GlibcDynamic,
    GlibcStaticPie,
    MuslStaticPie,
    NostdPie,
}

impl ElfProfile {
    fn parse(s: &str) -> Result<Self, String> {
        match s {
            "glibc-dynamic" => Ok(Self::GlibcDynamic),
            "glibc-static-pie" => Ok(Self::GlibcStaticPie),
            "musl-static-pie" => Ok(Self::MuslStaticPie),
            "nostd-pie" => Ok(Self::NostdPie),
            _ => Err(format!(
                "unknown profile {s:?}; expected glibc-dynamic | glibc-static-pie | musl-static-pie | nostd-pie"
            )),
        }
    }
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
struct SectionHeader {
    name: String,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    sh_offset: u64,
    sh_size: u64,
    sh_link: u32,
    sh_info: u32,
    sh_entsize: u64,
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
struct ProgramHeader {
    p_type: u32,
    p_flags: u32,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
struct ElfSym {
    name: String,
    st_type: u8,
    st_bind: u8,
    st_shndx: u16,
    st_value: u64,
    st_size: u64,
}

#[allow(dead_code)]
#[derive(Debug, Clone)]
struct ElfRela {
    r_offset: u64,
    r_type: u32,
    r_sym: u32,
    r_addend: i64,
    sym_name: String,
}

struct Elf64<'a> {
    data: &'a [u8],
    e_type: u16,
    e_entry: u64,
    phdrs: Vec<ProgramHeader>,
    shdrs: Vec<SectionHeader>,
    symtab: Vec<ElfSym>,
    dynsym: Vec<ElfSym>,
    relas: Vec<ElfRela>,
}

fn rd_u16(b: &[u8], off: usize) -> Result<u16, String> {
    let s = b.get(off..off + 2).ok_or_else(|| format!("EOF reading u16 at 0x{off:x}"))?;
    Ok(u16::from_le_bytes([s[0], s[1]]))
}

fn rd_u32(b: &[u8], off: usize) -> Result<u32, String> {
    let s = b.get(off..off + 4).ok_or_else(|| format!("EOF reading u32 at 0x{off:x}"))?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}

fn rd_u64(b: &[u8], off: usize) -> Result<u64, String> {
    let s = b.get(off..off + 8).ok_or_else(|| format!("EOF reading u64 at 0x{off:x}"))?;
    Ok(u64::from_le_bytes([s[0], s[1], s[2], s[3], s[4], s[5], s[6], s[7]]))
}

fn rd_i64(b: &[u8], off: usize) -> Result<i64, String> {
    Ok(rd_u64(b, off)? as i64)
}

fn rd_i32(b: &[u8], off: usize) -> Result<i32, String> {
    Ok(rd_u32(b, off)? as i32)
}

fn rd_cstr(strtab: &[u8], off: usize) -> String {
    if off >= strtab.len() {
        return String::new();
    }
    let slice = &strtab[off..];
    let end = slice.iter().position(|&c| c == 0).unwrap_or(slice.len());
    String::from_utf8_lossy(&slice[..end]).into_owned()
}

fn slice_checked<'a>(data: &'a [u8], off: u64, sz: u64, what: &str) -> Result<&'a [u8], String> {
    let start = usize::try_from(off).map_err(|_| format!("{what}: offset overflow"))?;
    let len = usize::try_from(sz).map_err(|_| format!("{what}: size overflow"))?;
    let end = start.checked_add(len).ok_or_else(|| format!("{what}: range overflow"))?;
    data.get(start..end).ok_or_else(|| format!("{what}: out of bounds (0x{off:x}+0x{sz:x})"))
}

impl<'a> Elf64<'a> {
    fn parse(data: &'a [u8]) -> Result<Self, String> {
        if data.len() < 64 {
            return Err("file smaller than ELF64 header (64 bytes)".into());
        }
        if &data[0..4] != ELF_MAGIC {
            return Err("not an ELF binary (bad magic)".into());
        }
        if data[4] != ELFCLASS64 || data[5] != ELFDATA2LSB {
            return Err(format!("unsupported ELF class/endianness: class={} data={}", data[4], data[5]));
        }
        let e_type = rd_u16(data, 16)?;
        let e_machine = rd_u16(data, 18)?;
        if e_machine != EM_X86_64 {
            return Err(format!("unsupported e_machine={e_machine} (expected EM_X86_64=62)"));
        }
        let e_entry = rd_u64(data, 24)?;
        let e_phoff = rd_u64(data, 32)?;
        let e_shoff = rd_u64(data, 40)?;
        let e_phentsize = rd_u16(data, 54)? as u64;
        let e_phnum = rd_u16(data, 56)? as u64;
        let e_shentsize = rd_u16(data, 58)? as u64;
        let e_shnum = rd_u16(data, 60)? as u64;
        let e_shstrndx = rd_u16(data, 62)? as usize;

        let mut phdrs = Vec::new();
        if e_phnum > 0 {
            if e_phentsize < 56 {
                return Err(format!("invalid e_phentsize={e_phentsize}"));
            }
            for i in 0..e_phnum {
                let off = usize::try_from(e_phoff + i * e_phentsize).map_err(|_| "phdr off overflow")?;
                phdrs.push(ProgramHeader {
                    p_type: rd_u32(data, off)?,
                    p_flags: rd_u32(data, off + 4)?,
                    p_offset: rd_u64(data, off + 8)?,
                    p_vaddr: rd_u64(data, off + 16)?,
                    p_filesz: rd_u64(data, off + 32)?,
                    p_memsz: rd_u64(data, off + 40)?,
                });
            }
        }

        let mut raw_shdrs = Vec::new();
        if e_shnum > 0 {
            if e_shentsize < 64 {
                return Err(format!("invalid e_shentsize={e_shentsize}"));
            }
            for i in 0..e_shnum {
                let off = usize::try_from(e_shoff + i * e_shentsize).map_err(|_| "shdr off overflow")?;
                raw_shdrs.push((
                    rd_u32(data, off)?,
                    rd_u32(data, off + 4)?,
                    rd_u64(data, off + 8)?,
                    rd_u64(data, off + 16)?,
                    rd_u64(data, off + 24)?,
                    rd_u64(data, off + 32)?,
                    rd_u32(data, off + 40)?,
                    rd_u32(data, off + 44)?,
                    rd_u64(data, off + 56)?,
                ));
            }
        }

        let shstrtab = if e_shstrndx < raw_shdrs.len() {
            let s = &raw_shdrs[e_shstrndx];
            slice_checked(data, s.4, s.5, "shstrtab")?
        } else {
            &[]
        };

        let mut shdrs = Vec::with_capacity(raw_shdrs.len());
        for s in raw_shdrs {
            shdrs.push(SectionHeader {
                name: rd_cstr(shstrtab, s.0 as usize),
                sh_type: s.1,
                sh_flags: s.2,
                sh_addr: s.3,
                sh_offset: s.4,
                sh_size: s.5,
                sh_link: s.6,
                sh_info: s.7,
                sh_entsize: s.8,
            });
        }

        let parse_symtab = |sh_type: u32| -> Result<Vec<ElfSym>, String> {
            let mut out = Vec::new();
            for sh in &shdrs {
                if sh.sh_type != sh_type {
                    continue;
                }
                let es = if sh.sh_entsize == 0 { 24 } else { sh.sh_entsize };
                if es < 24 {
                    return Err(format!("invalid symtab entsize={es}"));
                }
                let strtab = shdrs
                    .get(sh.sh_link as usize)
                    .map(|s| slice_checked(data, s.sh_offset, s.sh_size, "strtab"))
                    .transpose()?
                    .unwrap_or(&[]);
                let bytes = slice_checked(data, sh.sh_offset, sh.sh_size, "symtab")?;
                let count = bytes.len() / (es as usize);
                for idx in 0..count {
                    let o = idx * (es as usize);
                    let st_name = rd_u32(bytes, o)? as usize;
                    let st_info = bytes[o + 4];
                    let st_shndx = rd_u16(bytes, o + 6)?;
                    let st_value = rd_u64(bytes, o + 8)?;
                    let st_size = rd_u64(bytes, o + 16)?;
                    out.push(ElfSym {
                        name: rd_cstr(strtab, st_name),
                        st_type: st_info & 0x0f,
                        st_bind: st_info >> 4,
                        st_shndx,
                        st_value,
                        st_size,
                    });
                }
            }
            Ok(out)
        };

        let symtab = parse_symtab(SHT_SYMTAB)?;
        let dynsym = parse_symtab(SHT_DYNSYM)?;

        let mut relas = Vec::new();
        for sh in &shdrs {
            if sh.sh_type != SHT_RELA {
                continue;
            }
            let es = if sh.sh_entsize == 0 { 24 } else { sh.sh_entsize };
            if es < 24 {
                return Err(format!("invalid rela entsize={es}"));
            }
            let linked_syms = match shdrs.get(sh.sh_link as usize).map(|s| s.sh_type) {
                Some(SHT_DYNSYM) => &dynsym,
                Some(SHT_SYMTAB) => &symtab,
                _ => &dynsym,
            };
            let bytes = slice_checked(data, sh.sh_offset, sh.sh_size, "rela")?;
            let count = bytes.len() / (es as usize);
            for idx in 0..count {
                let o = idx * (es as usize);
                let r_offset = rd_u64(bytes, o)?;
                let r_info = rd_u64(bytes, o + 8)?;
                let r_addend = rd_i64(bytes, o + 16)?;
                let r_type = (r_info & 0xffff_ffff) as u32;
                let r_sym = (r_info >> 32) as u32;
                let sym_name = linked_syms
                    .get(r_sym as usize)
                    .map(|s| s.name.clone())
                    .unwrap_or_default();
                relas.push(ElfRela {
                    r_offset,
                    r_type,
                    r_sym,
                    r_addend,
                    sym_name,
                });
            }
        }

        Ok(Self {
            data,
            e_type,
            e_entry,
            phdrs,
            shdrs,
            symtab,
            dynsym,
            relas,
        })
    }

    fn vaddr_to_offset(&self, vaddr: u64, len: u64) -> Option<usize> {
        for sh in &self.shdrs {
            if sh.sh_addr != 0 && vaddr >= sh.sh_addr && vaddr + len <= sh.sh_addr + sh.sh_size {
                let delta = vaddr - sh.sh_addr;
                return usize::try_from(sh.sh_offset + delta).ok();
            }
        }
        None
    }

    fn resolve_addr(&self, addr: u64) -> Vec<String> {
        let mut names = Vec::new();
        for s in self.symtab.iter().chain(self.dynsym.iter()) {
            if s.st_shndx != SHN_UNDEF && s.st_value == addr && !s.name.is_empty() {
                if !names.contains(&s.name) {
                    names.push(s.name.clone());
                }
            }
        }
        names
    }

    fn section_bytes(&self, sh: &SectionHeader) -> Result<&'a [u8], String> {
        slice_checked(self.data, sh.sh_offset, sh.sh_size, &sh.name)
    }
}

fn is_hook_section_name(name: &str) -> bool {
    name == ".init"
        || name == ".fini"
        || name.starts_with(".init.")
        || name.starts_with(".fini.")
        || name == ".init_array"
        || name.starts_with(".init_array.")
        || name == ".fini_array"
        || name.starts_with(".fini_array.")
        || name == ".preinit_array"
        || name.starts_with(".preinit_array.")
        || name == ".ctors"
        || name.starts_with(".ctors.")
        || name == ".dtors"
        || name.starts_with(".dtors.")
}

fn is_hook_section_type(sh_type: u32) -> bool {
    matches!(sh_type, SHT_INIT_ARRAY | SHT_FINI_ARRAY | SHT_PREINIT_ARRAY)
}

fn is_rust_mangled_or_safe_local(name: &str) -> bool {
    // Rust v0 (`_R...`) or legacy (`_ZN...`) mangled symbols, empty/section syms, or `.L...`
    name.is_empty()
        || name.starts_with("_R")
        || name.starts_with("_ZN")
        || name.starts_with(".L")
        || name == "$x"
        || name == "$d"
}

/// Audit a single relocatable ELF64 object (`ET_REL`) from an untrusted crate or static archive.
fn audit_relocatable_obj(
    label: &str,
    bytes: &[u8],
    is_rust_cgu: bool,
    allow_llvmbc: bool,
    findings: &mut Vec<String>,
) {
    if bytes.starts_with(LLVM_BC_MAGIC) || bytes.starts_with(LLVM_BC_WRAPPER_MAGIC) {
        findings.push(format!(
            "{label}: raw LLVM bitcode member (magic {:02x?}) bypasses ELF object auditing; rebuild with -C embed-bitcode=no / lto=off",
            &bytes[..4.min(bytes.len())]
        ));
        return;
    }
    let elf = match Elf64::parse(bytes) {
        Ok(e) => e,
        Err(e) => {
            findings.push(format!("{label}: invalid ELF64 relocatable object: {e}"));
            return;
        }
    };
    if elf.e_type != ET_REL {
        findings.push(format!("{label}: expected ET_REL (1), found e_type={}", elf.e_type));
    }

    for sh in &elf.shdrs {
        if is_hook_section_name(&sh.name) || is_hook_section_type(sh.sh_type) {
            findings.push(format!(
                "{label}: forbidden pre/post-main hook section {:?} (type={}, size={})",
                sh.name, sh.sh_type, sh.sh_size
            ));
        }
        if !allow_llvmbc && (sh.name == ".llvmbc" || sh.name == ".llvmcmd") {
            findings.push(format!(
                "{label}: embedded LLVM bitcode section {:?} ({} bytes) can override ELF sections under LTO; require -C embed-bitcode=no",
                sh.name, sh.sh_size
            ));
        }
    }

    // Check symbols: ban STT_GNU_IFUNC, forbidden startup symbols, and --wrap/--real symbols.
    for sym in &elf.symtab {
        if sym.st_type == STT_GNU_IFUNC {
            findings.push(format!(
                "{label}: forbidden STT_GNU_IFUNC symbol {:?} in non-pinned input",
                sym.name
            ));
        }
        if sym.st_shndx != SHN_UNDEF {
            if FORBIDDEN_DEFINED_SYMS.contains(&sym.name.as_str()) {
                findings.push(format!(
                    "{label}: forbidden startup/CRT symbol definition {:?}",
                    sym.name
                ));
            }
            if sym.name.starts_with("__wrap_") || sym.name.starts_with("__real_") {
                findings.push(format!(
                    "{label}: forbidden linker --wrap interposition symbol {:?}",
                    sym.name
                ));
            }
            // In Rust CGUs, flag unexpected non-mangled global/local executable functions
            // (commonly emitted by `global_asm!` or `#[unsafe(no_mangle)]` shims).
            if is_rust_cgu
                && (sym.st_type == STT_FUNC || sym.st_type == 0)
                && !is_rust_mangled_or_safe_local(&sym.name)
            {
                if let Some(sh) = elf.shdrs.get(sym.st_shndx as usize) {
                    if (sh.sh_flags & SHF_EXECINSTR) != 0 {
                        findings.push(format!(
                            "{label}: unmangled executable symbol {:?} in section {:?} (global_asm! or #[no_mangle] surface)",
                            sym.name, sh.name
                        ));
                    }
                }
            }
        }
    }

    // Check relocations for R_X86_64_IRELATIVE
    for rel in &elf.relas {
        if rel.r_type == R_X86_64_IRELATIVE {
            findings.push(format!(
                "{label}: forbidden R_X86_64_IRELATIVE relocation at 0x{:x}",
                rel.r_offset
            ));
        }
    }
}

/// Strictly parse a standard Unix `!<arch>\n` archive (rejecting `!<thin>\n` and GNU ld scripts).
fn parse_ar_archive(data: &[u8]) -> Result<Vec<(String, &[u8])>, String> {
    if data.starts_with(AR_THIN_MAGIC) {
        return Err("GNU thin archive (!<thin>) is forbidden (rust-lld omits thin-archive members from --dependency-file)".into());
    }
    if !data.starts_with(AR_MAGIC) {
        let preview = String::from_utf8_lossy(&data[..data.len().min(48)]);
        return Err(format!("not a regular Unix archive (!<arch>): starts with {preview:?}"));
    }
    let mut pos = 8usize;
    let mut raw_entries: Vec<(String, &[u8])> = Vec::new();
    let mut long_names: Option<&[u8]> = None;

    while pos < data.len() {
        if pos + 60 > data.len() {
            return Err(format!("truncated ar member header at offset 0x{pos:x}"));
        }
        let hdr = &data[pos..pos + 60];
        if &hdr[58..60] != b"`\n" {
            return Err(format!("invalid ar header trailer at offset 0x{pos:x}"));
        }
        let name_field = std::str::from_utf8(&hdr[0..16])
            .map_err(|_| format!("non-UTF-8 ar member name at 0x{pos:x}"))?
            .trim_end();
        let size_field = std::str::from_utf8(&hdr[48..58])
            .map_err(|_| format!("non-UTF-8 ar member size at 0x{pos:x}"))?
            .trim();
        let size: usize = size_field
            .parse()
            .map_err(|_| format!("invalid ar member size {size_field:?} at 0x{pos:x}"))?;

        let body_start = pos + 60;
        let body_end = body_start
            .checked_add(size)
            .ok_or("ar member size overflow")?;
        if body_end > data.len() {
            return Err(format!("ar member {name_field:?} truncated (0x{body_start:x}+0x{size:x} > 0x{:x})", data.len()));
        }
        let body = &data[body_start..body_end];
        if name_field == "//" {
            long_names = Some(body);
        } else if name_field == "/" || name_field == "/SYM64/" {
            // Archive symbol index; skip
        } else {
            raw_entries.push((name_field.to_string(), body));
        }
        pos = body_end + (body_end & 1);
    }

    let mut out = Vec::with_capacity(raw_entries.len());
    for (name_raw, body) in raw_entries {
        let resolved = if let Some(rest) = name_raw.strip_prefix('/') {
            let off: usize = rest
                .parse()
                .map_err(|_| format!("invalid SysV long name reference {name_raw:?}"))?;
            let tbl = long_names.ok_or("SysV long name reference without // table")?;
            if off >= tbl.len() {
                return Err(format!("SysV long name offset {off} out of bounds"));
            }
            let slice = &tbl[off..];
            let end = slice
                .iter()
                .position(|&c| c == b'\n' || c == 0)
                .unwrap_or(slice.len());
            let s = String::from_utf8_lossy(&slice[..end]).into_owned();
            s.trim_end_matches('/').to_string()
        } else {
            name_raw.trim_end_matches('/').to_string()
        };
        out.push((resolved, body));
    }
    Ok(out)
}

fn audit_rmeta_member(label: &str, bytes: &[u8], findings: &mut Vec<String>) {
    let elf = match Elf64::parse(bytes) {
        Ok(e) => e,
        Err(e) => {
            findings.push(format!("{label}: invalid ELF64 metadata member: {e}"));
            return;
        }
    };
    if elf.e_type != ET_REL {
        findings.push(format!("{label}: metadata member expected ET_REL, got {}", elf.e_type));
    }
    for sh in &elf.shdrs {
        if (sh.sh_flags & SHF_EXECINSTR) != 0 {
            findings.push(format!("{label}: executable section {:?} inside metadata member", sh.name));
        }
        if is_hook_section_name(&sh.name) || is_hook_section_type(sh.sh_type) {
            findings.push(format!("{label}: hook section {:?} inside metadata member", sh.name));
        }
        if sh.name == ".llvmbc" || sh.name == ".llvmcmd" {
            findings.push(format!("{label}: unexpected LLVM bitcode section {:?} inside metadata member", sh.name));
        }
    }
    for sym in &elf.symtab {
        if sym.st_type == STT_GNU_IFUNC {
            findings.push(format!("{label}: STT_GNU_IFUNC inside metadata member"));
        }
    }
}

fn audit_rlib_file(path: &Path, allow_llvmbc: bool, allow_foreign_obj: bool) -> Vec<String> {
    let mut findings = Vec::new();
    let data = match fs::read(path) {
        Ok(d) => d,
        Err(e) => return vec![format!("read {}: {e}", path.display())],
    };
    let members = match parse_ar_archive(&data) {
        Ok(m) => m,
        Err(e) => return vec![format!("{}: {e}", path.display())],
    };
    if members.is_empty() {
        findings.push(format!("{}: empty .rlib archive", path.display()));
    }
    for (name, body) in members {
        let label = format!("{}({})", path.display(), name);
        if name == "lib.rmeta" || name == "lib.rmeta-link" {
            audit_rmeta_member(&label, body, &mut findings);
        } else if name.ends_with(".rcgu.o") {
            audit_relocatable_obj(&label, body, true, allow_llvmbc, &mut findings);
        } else {
            if !allow_foreign_obj {
                findings.push(format!(
                    "{label}: unexpected foreign non-CGU member inside .rlib (bundled C/asm static library or injected object)"
                ));
            }
            audit_relocatable_obj(&label, body, false, allow_llvmbc, &mut findings);
        }
    }
    findings
}

fn audit_ar_file(path: &Path, allow_llvmbc: bool) -> Vec<String> {
    let mut findings = Vec::new();
    let data = match fs::read(path) {
        Ok(d) => d,
        Err(e) => return vec![format!("read {}: {e}", path.display())],
    };
    let members = match parse_ar_archive(&data) {
        Ok(m) => m,
        Err(e) => return vec![format!("{}: {e}", path.display())],
    };
    for (name, body) in members {
        let label = format!("{}({})", path.display(), name);
        audit_relocatable_obj(&label, body, false, allow_llvmbc, &mut findings);
    }
    findings
}

/// Check exact CRT `.init` / `.fini` machine-code templates for glibc and musl.
fn verify_crt_init_fini(profile: ElfProfile, elf: &Elf64<'_>, findings: &mut Vec<String>) {
    let init_sh = elf.shdrs.iter().find(|s| s.name == ".init");
    let fini_sh = elf.shdrs.iter().find(|s| s.name == ".fini");

    match profile {
        ElfProfile::NostdPie => {
            if let Some(s) = init_sh {
                findings.push(format!("nostd-pie forbids .init section (size={})", s.sh_size));
            }
            if let Some(s) = fini_sh {
                findings.push(format!("nostd-pie forbids .fini section (size={})", s.sh_size));
            }
        }
        ElfProfile::MuslStaticPie => {
            // Exact musl crti.o + crtn.o stub: `push %rax; pop %rax; ret` (50 58 c3)
            const MUSL_STUB: &[u8] = &[0x50, 0x58, 0xc3];
            if let Some(s) = init_sh {
                if let Ok(b) = elf.section_bytes(s) {
                    if b != MUSL_STUB {
                        findings.push(format!(
                            "musl .init bytes mismatch pinned stub (got {:02x?}, expected {:02x?})",
                            b, MUSL_STUB
                        ));
                    }
                }
            }
            if let Some(s) = fini_sh {
                if let Ok(b) = elf.section_bytes(s) {
                    if b != MUSL_STUB {
                        findings.push(format!(
                            "musl .fini bytes mismatch pinned stub (got {:02x?}, expected {:02x?})",
                            b, MUSL_STUB
                        ));
                    }
                }
            }
        }
        ElfProfile::GlibcDynamic | ElfProfile::GlibcStaticPie => {
            // Exact glibc x86_64 crti.o + crtn.o `.init` (23 bytes):
            //   48 83 ec 08              sub $0x8, %rsp
            //   48 8b 05 <disp32>        mov __gmon_start__(%rip), %rax
            //   48 85 c0                 test %rax, %rax
            //   74 02                    je +2
            //   ff d0                    call *%rax
            //   48 83 c4 08              add $0x8, %rsp
            //   c3                       ret
            if let Some(s) = init_sh {
                if let Ok(b) = elf.section_bytes(s) {
                    let ok = b.len() == 23
                        && b[0..7] == [0x48, 0x83, 0xec, 0x08, 0x48, 0x8b, 0x05]
                        && b[11..23] == [0x48, 0x85, 0xc0, 0x74, 0x02, 0xff, 0xd0, 0x48, 0x83, 0xc4, 0x08, 0xc3];
                    if !ok {
                        findings.push(format!(
                            "glibc .init does not match pinned 23-byte __gmon_start__ stub (len={}, bytes={:02x?})",
                            b.len(),
                            &b[..b.len().min(32)]
                        ));
                    }
                }
            }
            // Exact glibc `.fini` (9 bytes): `sub $8,%rsp; add $8,%rsp; ret`
            const GLIBC_FINI: &[u8] = &[0x48, 0x83, 0xec, 0x08, 0x48, 0x83, 0xc4, 0x08, 0xc3];
            if let Some(s) = fini_sh {
                if let Ok(b) = elf.section_bytes(s) {
                    if b != GLIBC_FINI {
                        findings.push(format!(
                            "glibc .fini does not match pinned 9-byte stub (got {:02x?})",
                            b
                        ));
                    }
                }
            }
        }
    }
}

/// Verify `e_entry` == `_start` and validate `_start`'s call chain to `__libc_start_main`
/// (closing Bypass (a) `--entry`, Bypass (b) user `__libc_start_main`, and Bypass (c) `--wrap`).
fn verify_entry_and_start_chain(profile: ElfProfile, elf: &Elf64<'_>, findings: &mut Vec<String>) {
    if elf.e_entry == 0 {
        findings.push("e_entry is 0 (not an executable)".into());
        return;
    }

    // 1. e_entry MUST match `_start` in .symtab (catches `--entry <attacker>` immediately!)
    let entry_names = elf.resolve_addr(elf.e_entry);
    if !entry_names.iter().any(|n| n == "_start") {
        findings.push(format!(
            "e_entry (0x{:x}) does not point to `_start` (resolved symbols: {:?}) — possible `--entry` redirect",
            elf.e_entry, entry_names
        ));
    }

    // 2. Ban any `__wrap_*` or `__real_*` symbol anywhere in symtab/dynsym (Bypass c)
    for sym in elf.symtab.iter().chain(elf.dynsym.iter()) {
        if sym.name.starts_with("__wrap_") || sym.name.starts_with("__real_") {
            findings.push(format!(
                "forbidden linker --wrap/--real interposition symbol {:?} at 0x{:x}",
                sym.name, sym.st_value
            ));
        }
    }

    // 3. Profile-specific `_start` instruction and `__libc_start_main` provenance checks
    if profile == ElfProfile::NostdPie {
        // Ensure no __libc_start_main exists at all
        if elf.symtab.iter().any(|s| s.name == "__libc_start_main") {
            findings.push("nostd-pie unexpectedly contains __libc_start_main".into());
        }
        return;
    }

    let Some(start_off) = elf.vaddr_to_offset(elf.e_entry, 48) else {
        findings.push(format!("cannot locate _start bytes at vaddr 0x{:x}", elf.e_entry));
        return;
    };
    let code = &elf.data[start_off..start_off + 48];

    match profile {
        ElfProfile::GlibcDynamic => {
            // On glibc dynamic, `__libc_start_main` MUST be UNDEFINED in .dynsym (imported from libc.so.6)
            // and MUST NOT be defined (SHN != 0) in .symtab! (Closes Bypass b)
            for s in elf.symtab.iter().chain(elf.dynsym.iter()) {
                if s.name == "__libc_start_main" && s.st_shndx != SHN_UNDEF {
                    findings.push(format!(
                        "glibc-dynamic defines `__libc_start_main` internally at 0x{:x} (shndx={}) — user override detected",
                        s.st_value, s.st_shndx
                    ));
                }
            }
            // Scan `_start` (Scrt1.o) for `ff 15 <disp32>` (`call *disp32(%rip)`) targeting GOT slot
            // relocated to `__libc_start_main` (NOT `__wrap___libc_start_main`!).
            let mut found_call = false;
            for i in 0..code.len().saturating_sub(6) {
                if code[i] == 0xff && code[i + 1] == 0x15 {
                    if let Ok(disp) = rd_i32(code, i + 2) {
                        let rip_next = elf.e_entry + (i as u64) + 6;
                        let got_vaddr = rip_next.wrapping_add(disp as i64 as u64);
                        if let Some(rel) = elf.relas.iter().find(|r| r.r_offset == got_vaddr) {
                            found_call = true;
                            if rel.sym_name != "__libc_start_main"
                                || !matches!(rel.r_type, R_X86_64_GLOB_DAT | R_X86_64_JUMP_SLOT)
                            {
                                findings.push(format!(
                                    "_start indirect call targets {:?} (reloc type={}) instead of imported `__libc_start_main`",
                                    rel.sym_name, rel.r_type
                                ));
                            }
                            break;
                        }
                    }
                }
            }
            if !found_call {
                findings.push("_start does not perform expected GOT indirect call to `__libc_start_main` (possible `--wrap` direct call or custom `_start`)".into());
            }
        }
        ElfProfile::GlibcStaticPie => {
            // In glibc static-PIE (rcrt1.o), `_start` executes `67 e8 <disp32>` (`addr32 call __libc_start_main`)
            // or `e8 <disp32>` (`call __libc_start_main`). Verify the direct target IS `__libc_start_main`
            // (and NOT `__wrap___libc_start_main` or an attacker function).
            let mut found_call = false;
            for i in 0..code.len().saturating_sub(6) {
                let (is_call, insn_len, disp_off) = if code[i] == 0x67 && code[i + 1] == 0xe8 {
                    (true, 6usize, i + 2)
                } else if code[i] == 0xe8 {
                    (true, 5usize, i + 1)
                } else {
                    (false, 0, 0)
                };
                if is_call {
                    if let Ok(disp) = rd_i32(code, disp_off) {
                        let target = (elf.e_entry + (i + insn_len) as u64).wrapping_add(disp as i64 as u64);
                        let tnames = elf.resolve_addr(target);
                        found_call = true;
                        if !tnames.iter().any(|n| n == "__libc_start_main") {
                            findings.push(format!(
                                "_start calls 0x{target:x} ({tnames:?}) instead of `__libc_start_main`"
                            ));
                        }
                        break;
                    }
                }
            }
            if !found_call {
                findings.push("_start does not perform direct call to `__libc_start_main`".into());
            }
        }
        ElfProfile::MuslStaticPie => {
            // In musl static-PIE (rcrt1.o), `_start` passes `%rsp` and `_DYNAMIC` and calls `_start_c`.
            let mut found_call = false;
            for i in 0..code.len().saturating_sub(5) {
                if code[i] == 0xe8 {
                    if let Ok(disp) = rd_i32(code, i + 1) {
                        let target = (elf.e_entry + (i + 5) as u64).wrapping_add(disp as i64 as u64);
                        let tnames = elf.resolve_addr(target);
                        found_call = true;
                        if !tnames.iter().any(|n| n == "_start_c") {
                            findings.push(format!(
                                "musl _start calls 0x{target:x} ({tnames:?}) instead of `_start_c`"
                            ));
                        }
                        break;
                    }
                }
            }
            if !found_call {
                findings.push("musl _start does not call `_start_c`".into());
            }
        }
        ElfProfile::NostdPie => unreachable!(),
    }
}

/// Decode `.init_array` / `.fini_array` / `.preinit_array` entries (following `R_X86_64_RELATIVE`
/// relocations in PIEs) and enforce profile-specific allowlists.
fn verify_init_fini_arrays(profile: ElfProfile, elf: &Elf64<'_>, findings: &mut Vec<String>) {
    let mut rel_map: BTreeMap<u64, u64> = BTreeMap::new();
    for r in &elf.relas {
        if r.r_type == R_X86_64_RELATIVE {
            rel_map.insert(r.r_offset, r.r_addend as u64);
        }
    }

    let decode_array = |sh: &SectionHeader| -> Result<Vec<(u64, Vec<String>)>, String> {
        let bytes = elf.section_bytes(sh)?;
        if bytes.len() % 8 != 0 {
            return Err(format!("{} size {} not multiple of 8", sh.name, bytes.len()));
        }
        let mut out = Vec::new();
        for i in (0..bytes.len()).step_by(8) {
            let slot_vaddr = sh.sh_addr + i as u64;
            let raw = rd_u64(bytes, i)?;
            let target = rel_map.get(&slot_vaddr).copied().unwrap_or(raw);
            out.push((target, elf.resolve_addr(target)));
        }
        Ok(out)
    };

    // Ban any `.preinit_array`, `.ctors`, `.dtors`, or stealth `SHT_INIT_ARRAY`/`FINI_ARRAY` sections.
    for sh in &elf.shdrs {
        if sh.sh_type == SHT_PREINIT_ARRAY || sh.name.starts_with(".preinit_array") {
            findings.push(format!("forbidden preinit section {:?} (size={})", sh.name, sh.sh_size));
        }
        if sh.name.starts_with(".ctors") || sh.name.starts_with(".dtors") {
            findings.push(format!("forbidden legacy ctor/dtor section {:?}", sh.name));
        }
        if sh.sh_type == SHT_INIT_ARRAY && sh.name != ".init_array" {
            findings.push(format!("stealth SHT_INIT_ARRAY section {:?}", sh.name));
        }
        if sh.sh_type == SHT_FINI_ARRAY && sh.name != ".fini_array" {
            findings.push(format!("stealth SHT_FINI_ARRAY section {:?}", sh.name));
        }
    }

    let is_allowed_init = |names: &[String]| -> bool {
        match profile {
            ElfProfile::NostdPie => false,
            ElfProfile::MuslStaticPie => names.iter().any(|n| n == "__do_init"),
            ElfProfile::GlibcDynamic => names.iter().any(|n| {
                n == "frame_dummy"
                    || (n.contains("ARGV_INIT_ARRAY") && n.contains("init_wrapper") && n.starts_with("_RN"))
            }),
            ElfProfile::GlibcStaticPie => names.iter().any(|n| {
                n == "frame_dummy"
                    || n == "_IO_stdfiles_init"
                    || (n.contains("ARGV_INIT_ARRAY") && n.contains("init_wrapper") && n.starts_with("_RN"))
            }),
        }
    };

    let is_allowed_fini = |names: &[String]| -> bool {
        match profile {
            ElfProfile::NostdPie => false,
            ElfProfile::MuslStaticPie => names.iter().any(|n| n == "__do_fini"),
            ElfProfile::GlibcDynamic => names.iter().any(|n| n == "__do_global_dtors_aux"),
            ElfProfile::GlibcStaticPie => names
                .iter()
                .any(|n| n == "__do_global_dtors_aux" || n == "release_registered_frames"),
        }
    };

    if let Some(sh) = elf.shdrs.iter().find(|s| s.name == ".init_array") {
        match decode_array(sh) {
            Ok(entries) => {
                let max_slots = match profile {
                    ElfProfile::NostdPie => 0,
                    ElfProfile::MuslStaticPie => 1,
                    ElfProfile::GlibcDynamic => 2,
                    ElfProfile::GlibcStaticPie => 3,
                };
                if entries.len() > max_slots {
                    findings.push(format!(
                        ".init_array has {} entries (profile allows at most {}): {:?}",
                        entries.len(),
                        max_slots,
                        entries
                    ));
                }
                for (target, names) in &entries {
                    if !is_allowed_init(names) {
                        findings.push(format!(
                            "disallowed .init_array target 0x{target:x} ({names:?}) for profile {profile:?}"
                        ));
                    }
                }
            }
            Err(e) => findings.push(e),
        }
    }

    if let Some(sh) = elf.shdrs.iter().find(|s| s.name == ".fini_array") {
        match decode_array(sh) {
            Ok(entries) => {
                let max_slots = match profile {
                    ElfProfile::NostdPie => 0,
                    ElfProfile::MuslStaticPie => 1,
                    ElfProfile::GlibcDynamic => 1,
                    ElfProfile::GlibcStaticPie => 2,
                };
                if entries.len() > max_slots {
                    findings.push(format!(
                        ".fini_array has {} entries (profile allows at most {}): {:?}",
                        entries.len(),
                        max_slots,
                        entries
                    ));
                }
                for (target, names) in &entries {
                    if !is_allowed_fini(names) {
                        findings.push(format!(
                            "disallowed .fini_array target 0x{target:x} ({names:?}) for profile {profile:?}"
                        ));
                    }
                }
            }
            Err(e) => findings.push(e),
        }
    }
}

fn audit_linked_elf(path: &Path, profile: ElfProfile) -> Vec<String> {
    let mut findings = Vec::new();
    let data = match fs::read(path) {
        Ok(d) => d,
        Err(e) => return vec![format!("read {}: {e}", path.display())],
    };
    let elf = match Elf64::parse(&data) {
        Ok(e) => e,
        Err(e) => return vec![format!("{}: {e}", path.display())],
    };
    if elf.e_type != ET_DYN && elf.e_type != ET_EXEC {
        findings.push(format!("expected ET_DYN or ET_EXEC, found e_type={}", elf.e_type));
    }

    // 1. Check PT_INTERP and PT_GNU_STACK (non-executable stack)
    let has_interp = elf.phdrs.iter().any(|p| p.p_type == PT_INTERP);
    match profile {
        ElfProfile::GlibcDynamic => {
            if !has_interp {
                findings.push("glibc-dynamic expected PT_INTERP".into());
            }
        }
        ElfProfile::GlibcStaticPie | ElfProfile::MuslStaticPie | ElfProfile::NostdPie => {
            if has_interp {
                findings.push(format!("{profile:?} forbids PT_INTERP"));
            }
        }
    }
    for p in &elf.phdrs {
        if p.p_type == PT_GNU_STACK && (p.p_flags & 1) != 0 {
            findings.push("executable stack (PT_GNU_STACK PF_X) is forbidden".into());
        }
    }

    // 2. Parse PT_DYNAMIC / .dynamic tags
    let dyn_sh = elf.shdrs.iter().find(|s| s.sh_type == SHT_DYNAMIC);
    let mut dt_needed = Vec::new();
    let mut dt_tags: BTreeMap<i64, u64> = BTreeMap::new();
    if let Some(dsh) = dyn_sh {
        let dynstr = elf
            .shdrs
            .get(dsh.sh_link as usize)
            .and_then(|s| elf.section_bytes(s).ok())
            .unwrap_or(&[]);
        if let Ok(bytes) = elf.section_bytes(dsh) {
            for i in (0..bytes.len()).step_by(16) {
                if i + 16 > bytes.len() {
                    break;
                }
                let tag = rd_i64(bytes, i).unwrap_or(0);
                let val = rd_u64(bytes, i + 8).unwrap_or(0);
                if tag == DT_NULL {
                    break;
                }
                if tag == DT_NEEDED {
                    dt_needed.push(rd_cstr(dynstr, val as usize));
                } else {
                    dt_tags.insert(tag, val);
                }
            }
        }
    }

    if dt_tags.contains_key(&DT_RPATH) || dt_tags.contains_key(&DT_RUNPATH) {
        findings.push("DT_RPATH / DT_RUNPATH is forbidden in audited binaries".into());
    }
    if dt_tags.contains_key(&DT_PREINIT_ARRAY) || dt_tags.get(&DT_PREINIT_ARRAYSZ).copied().unwrap_or(0) != 0 {
        findings.push("DT_PREINIT_ARRAY is forbidden".into());
    }
    if profile == ElfProfile::NostdPie {
        for &tag in &[DT_INIT, DT_FINI, DT_INIT_ARRAY, DT_FINI_ARRAY] {
            if dt_tags.contains_key(&tag) {
                findings.push(format!("nostd-pie forbids dynamic tag {tag}"));
            }
        }
    }
    if profile != ElfProfile::GlibcDynamic && !dt_needed.is_empty() {
        findings.push(format!("{profile:?} forbids DT_NEEDED entries: {dt_needed:?}"));
    }

    // Cross-check DT_INIT_ARRAYSZ and DT_FINI_ARRAYSZ against section sizes (catches section-table spoofing).
    if let Some(&sz) = dt_tags.get(&DT_INIT_ARRAYSZ) {
        let sec_sz = elf.shdrs.iter().find(|s| s.name == ".init_array").map(|s| s.sh_size).unwrap_or(0);
        if sz != sec_sz {
            findings.push(format!("DT_INIT_ARRAYSZ ({sz}) != .init_array sh_size ({sec_sz})"));
        }
    }
    if let Some(&sz) = dt_tags.get(&DT_FINI_ARRAYSZ) {
        let sec_sz = elf.shdrs.iter().find(|s| s.name == ".fini_array").map(|s| s.sh_size).unwrap_or(0);
        if sz != sec_sz {
            findings.push(format!("DT_FINI_ARRAYSZ ({sz}) != .fini_array sh_size ({sec_sz})"));
        }
    }

    // 3. Verify `.init` / `.fini`, `_start` entry chain, and `.init_array` / `.fini_array`
    verify_crt_init_fini(profile, &elf, &mut findings);
    verify_entry_and_start_chain(profile, &elf, &mut findings);
    verify_init_fini_arrays(profile, &elf, &mut findings);

    // 4. Verify `STT_GNU_IFUNC` and `R_X86_64_IRELATIVE`
    let ifunc_syms: Vec<&ElfSym> = elf
        .symtab
        .iter()
        .chain(elf.dynsym.iter())
        .filter(|s| s.st_type == STT_GNU_IFUNC)
        .collect();
    let irelatives: Vec<(u64, Vec<String>)> = elf
        .relas
        .iter()
        .filter(|r| r.r_type == R_X86_64_IRELATIVE)
        .map(|r| {
            let addr = r.r_addend as u64;
            (addr, elf.resolve_addr(addr))
        })
        .collect();

    match profile {
        ElfProfile::MuslStaticPie | ElfProfile::GlibcDynamic | ElfProfile::NostdPie => {
            for sym in &ifunc_syms {
                findings.push(format!(
                    "{profile:?} forbids STT_GNU_IFUNC symbol {:?} at 0x{:x}",
                    sym.name, sym.st_value
                ));
            }
            if !irelatives.is_empty() {
                findings.push(format!(
                    "{profile:?} requires 0 R_X86_64_IRELATIVE relocations, found {}: {:?}",
                    irelatives.len(),
                    irelatives
                ));
            }
        }
        ElfProfile::GlibcStaticPie => {
            // Post-link glibc static-PIE allowlists ONLY known libc.a / libm.a IFUNC resolvers
            // and their ELF symbol aliases; pre-link input-archive auditing MUST accompany this
            // to defeat byte-copied `libc.a(strlen.o)` inside a user `.a` archive!
            let allowed_resolvers: BTreeSet<&str> = [
                "__new_memcpy_ifunc", "memcmp_ifunc", "__libc_memmove_ifunc", "memset_ifunc",
                "strlen_ifunc", "__mempcpy_ifunc", "strcpy_ifunc", "strncmp_ifunc",
                "strcmp_ifunc", "strchr_ifunc", "__strchrnul_ifunc", "__libc_strstr_ifunc",
                "strcspn_ifunc", "__stpcpy_ifunc", "__strnlen_ifunc", "memchr_ifunc",
                "__strcasecmp_l_ifunc", "strrchr_ifunc", "__strncasecmp_l_ifunc", "strspn_ifunc",
                "__wcslen_ifunc", "__wcsnlen_ifunc", "__wmemchr_ifunc", "__rawmemchr_ifunc",
                "__memrchr_ifunc", "__sin_ifunc", "__cos_ifunc", "__sincos_ifunc",
                "__powf_ifunc", "__pow_ifunc", "__ieee754_exp_ifunc", "__expf_ifunc",
                "__log_ifunc", "__logf_ifunc", "__tan_ifunc", "__atan_ifunc",
            ]
            .iter()
            .copied()
            .collect();
            for (addr, names) in &irelatives {
                if !names.iter().any(|n| allowed_resolvers.contains(n.as_str())) {
                    findings.push(format!(
                        "disallowed R_X86_64_IRELATIVE resolver at 0x{addr:x} ({names:?})"
                    ));
                }
            }
            // Every STT_GNU_IFUNC symbol in glibc static-PIE must share its st_value with an
            // allowlisted glibc resolver (or match a known glibc math/string alias whose resolver
            // symbol is allowlisted).
            for sym in &ifunc_syms {
                let aliases = elf.resolve_addr(sym.st_value);
                if !aliases.iter().any(|n| allowed_resolvers.contains(n.as_str())) {
                    findings.push(format!(
                        "disallowed STT_GNU_IFUNC symbol {:?} at 0x{:x} (aliases: {aliases:?})",
                        sym.name, sym.st_value
                    ));
                }
            }
        }
    }

    // 5. On static musl & nostd-pie, assert ZERO _dl_open / dlopen / NSS / gconv symbols!
    if matches!(profile, ElfProfile::MuslStaticPie | ElfProfile::NostdPie) {
        for sym in &elf.symtab {
            let n = sym.name.as_str();
            if n == "_dl_open"
                || n == "__libc_dlopen_mode"
                || n == "dlopen"
                || n.starts_with("__nss_")
                || n.starts_with("__gconv")
            {
                findings.push(format!(
                    "{profile:?} forbids dynamic-loader/NSS/gconv symbol {:?}",
                    sym.name
                ));
            }
        }
    }

    findings
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage:");
        eprintln!("  elf_rlib_auditor audit-rlib [--allow-llvmbc] [--allow-foreign-obj] <file.rlib>");
        eprintln!("  elf_rlib_auditor audit-ar   [--allow-llvmbc] <file.a>");
        eprintln!("  elf_rlib_auditor audit-obj  [--allow-llvmbc] <file.o>");
        eprintln!("  elf_rlib_auditor audit-elf  --profile <glibc-dynamic|glibc-static-pie|musl-static-pie|nostd-pie> <binary>");
        return ExitCode::from(2);
    }

    let mode = args[1].as_str();
    let mut allow_llvmbc = false;
    let mut allow_foreign_obj = false;
    let mut profile: Option<ElfProfile> = None;
    let mut target: Option<String> = None;

    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--allow-llvmbc" => allow_llvmbc = true,
            "--allow-foreign-obj" => allow_foreign_obj = true,
            "--profile" => {
                i += 1;
                if i >= args.len() {
                    eprintln!("missing value for --profile");
                    return ExitCode::from(2);
                }
                match ElfProfile::parse(&args[i]) {
                    Ok(p) => profile = Some(p),
                    Err(e) => {
                        eprintln!("{e}");
                        return ExitCode::from(2);
                    }
                }
            }
            s if s.starts_with("--") => {
                eprintln!("unknown option: {s}");
                return ExitCode::from(2);
            }
            s => target = Some(s.to_string()),
        }
        i += 1;
    }

    let Some(target_path) = target else {
        eprintln!("missing target path");
        return ExitCode::from(2);
    };
    let path = Path::new(&target_path);

    let findings = match mode {
        "audit-rlib" => audit_rlib_file(path, allow_llvmbc, allow_foreign_obj),
        "audit-ar" => audit_ar_file(path, allow_llvmbc),
        "audit-obj" => {
            let mut f = Vec::new();
            match fs::read(path) {
                Ok(b) => audit_relocatable_obj(&target_path, &b, false, allow_llvmbc, &mut f),
                Err(e) => f.push(format!("read {target_path}: {e}")),
            }
            f
        }
        "audit-elf" => {
            let Some(p) = profile else {
                eprintln!("audit-elf requires --profile");
                return ExitCode::from(2);
            };
            audit_linked_elf(path, p)
        }
        _ => {
            eprintln!("unknown mode: {mode}");
            return ExitCode::from(2);
        }
    };

    if findings.is_empty() {
        println!("PASS: {}", path.display());
        ExitCode::SUCCESS
    } else {
        println!("FAIL ({} findings): {}", findings.len(), path.display());
        for f in &findings {
            println!("  - {f}");
        }
        ExitCode::from(1)
    }
}
