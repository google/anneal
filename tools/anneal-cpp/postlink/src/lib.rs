// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Post-link mixed-ELF64 (`EM_X86_64` and `EM_AARCH64`) auditor.
//!
//! Compares verified pre-link `.o` symbol `.text` and referenced `.rodata`
//! bytes against a final linked `ET_EXEC`/`ET_DYN` binary, permitting only
//! exact architecture-allowlisted relocation patches while enforcing image
//! hardening invariants (`W^X`, non-executable `PT_GNU_STACK`, `PT_GNU_RELRO`,
//! optional `.note.gnu.property` CET/BTI/PAC, `.stack_sizes`, and forbidden
//! syscall-instruction absence).

#![forbid(unsafe_code)]

pub mod audit;
pub mod elf;

use std::{fmt::Write as _, path::Path};

pub use crate::{
    audit::{
        audit_elf, AuditConfig, AuditReport, Finding, Manifest, ManifestSymbol, ObjectInput,
        RelroReport, RodataCheck, StackSizesReport, SymbolAudit, SCHEMA_VERSION,
    },
    elf::{Arch, Elf64, ElfType, GnuProperties, StackSizeEntry},
};

/// Convenience entry point reading the linked ELF and pre-link `.o` files from
/// disk and running [`audit_elf`].
pub fn audit_files(
    linked_path: &Path,
    object_paths: &[&Path],
    manifest: &Manifest,
    config: &AuditConfig,
) -> Result<AuditReport, String> {
    let linked_bytes = std::fs::read(linked_path)
        .map_err(|e| format!("cannot read linked ELF `{}`: {e}", linked_path.display()))?;
    let mut loaded_objects = Vec::with_capacity(object_paths.len());
    for path in object_paths {
        let bytes = std::fs::read(path)
            .map_err(|e| format!("cannot read object `{}`: {e}", path.display()))?;
        loaded_objects.push((path.display().to_string(), bytes));
    }
    let inputs: Vec<ObjectInput<'_>> = loaded_objects
        .iter()
        .map(|(label, bytes)| ObjectInput { label: label.clone(), bytes: bytes.as_slice() })
        .collect();
    audit_elf(&linked_bytes, &inputs, manifest, config)
}

/// Format a concise human-readable summary of an [`AuditReport`].
pub fn format_human_report(report: &AuditReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "anneal-postlink: {} ({}, {:?})",
        report.verdict, report.arch, report.elf_type
    );
    let _ = writeln!(
        out,
        "  hardening: W^X={} PT_GNU_STACK={} PT_GNU_RELRO={}",
        yes_no(report.wx_ok),
        yes_no(report.gnu_stack_ok),
        if report.relro.present { "present" } else { "absent" }
    );
    if report.gnu_properties.present {
        let _ = writeln!(
            out,
            "  gnu.property: x86_ibt={} x86_shstk={} aarch64_bti={} aarch64_pac={}",
            report.gnu_properties.x86_ibt,
            report.gnu_properties.x86_shstk,
            report.gnu_properties.aarch64_bti,
            report.gnu_properties.aarch64_pac
        );
    }
    if report.stack_sizes.present {
        let _ = writeln!(
            out,
            "  stack_sizes: entries={} max_verified={:?} max_image={:?}",
            report.stack_sizes.entry_count,
            report.stack_sizes.max_verified_stack_bytes,
            report.stack_sizes.max_image_stack_bytes
        );
    }
    for sym in &report.symbols {
        let va = sym.linked_va.map_or_else(|| "none".to_owned(), |v| format!("0x{v:x}"));
        let _ = writeln!(
            out,
            "  symbol `{}` [{}]: va={va} size={} relocs={} status={}",
            sym.name,
            sym.object,
            sym.size,
            sym.relocations_checked,
            if sym.ok { "OK" } else { "FAIL" }
        );
    }
    for ro in &report.rodata_checks {
        let _ = writeln!(
            out,
            "  rodata `{}` -> `{}`: va=0x{:x} len={} sha256={} status={}",
            ro.symbol,
            ro.target,
            ro.linked_va,
            ro.len,
            &ro.sha256[..16],
            if ro.ok { "OK" } else { "FAIL" }
        );
    }
    for finding in &report.findings {
        if let Some(sym) = &finding.symbol {
            let _ = writeln!(out, "  FINDING [{}] ({sym}): {}", finding.code, finding.message);
        } else {
            let _ = writeln!(out, "  FINDING [{}]: {}", finding.code, finding.message);
        }
    }
    out
}

fn yes_no(b: bool) -> &'static str {
    if b {
        "OK"
    } else {
        "FAIL"
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elf::{
        EM_AARCH64, EM_X86_64, ET_DYN, ET_REL, GNU_PROPERTY_AARCH64_FEATURE_1_AND,
        GNU_PROPERTY_AARCH64_FEATURE_1_BTI, GNU_PROPERTY_AARCH64_FEATURE_1_PAC,
        GNU_PROPERTY_X86_FEATURE_1_AND, GNU_PROPERTY_X86_FEATURE_1_IBT, NT_GNU_PROPERTY_TYPE_0,
        PF_R, PF_W, PF_X, PT_GNU_RELRO, PT_GNU_STACK, PT_LOAD, R_AARCH64_ADD_ABS_LO12_NC,
        R_AARCH64_ADR_PREL_PG_HI21, R_AARCH64_CALL26, R_AARCH64_JUMP26, R_X86_64_GOTTPOFF,
        R_X86_64_PC32, R_X86_64_PLT32, R_X86_64_REX_GOTPCRELX, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE,
        SHT_NOTE, SHT_PROGBITS, SHT_RELA, SHT_STRTAB, SHT_SYMTAB, STT_FUNC, STT_SECTION,
    };

    const STB_GLOBAL: u8 = 1;
    const STT_OBJECT: u8 = 1;

    struct StrTab {
        buf: Vec<u8>,
    }

    impl StrTab {
        fn new() -> Self {
            Self { buf: vec![0] }
        }

        fn add(&mut self, s: &str) -> u32 {
            let off = self.buf.len() as u32;
            self.buf.extend_from_slice(s.as_bytes());
            self.buf.push(0);
            off
        }
    }

    struct SymSpec {
        name: String,
        bind: u8,
        sym_type: u8,
        shndx: u16,
        value: u64,
        size: u64,
    }

    struct SecSpec {
        name: String,
        sh_type: u32,
        sh_flags: u64,
        sh_addr: u64,
        sh_link: u32,
        sh_info: u32,
        sh_entsize: u64,
        data: Vec<u8>,
    }

    struct PhdrSpec {
        p_type: u32,
        p_flags: u32,
        p_offset: u64,
        p_vaddr: u64,
        p_filesz: u64,
        p_memsz: u64,
        p_align: u64,
    }

    fn encode_symtab(syms: &[SymSpec]) -> (Vec<u8>, Vec<u8>) {
        let mut strtab = StrTab::new();
        let mut sym_bytes = vec![0u8; 24]; // STN_UNDEF
        for s in syms {
            let name_off = if s.name.is_empty() { 0 } else { strtab.add(&s.name) };
            sym_bytes.extend_from_slice(&name_off.to_le_bytes());
            sym_bytes.push((s.bind << 4) | (s.sym_type & 0x0f));
            sym_bytes.push(0); // st_other
            sym_bytes.extend_from_slice(&s.shndx.to_le_bytes());
            sym_bytes.extend_from_slice(&s.value.to_le_bytes());
            sym_bytes.extend_from_slice(&s.size.to_le_bytes());
        }
        (sym_bytes, strtab.buf)
    }

    fn encode_rela(entries: &[(u64, u32, u32, i64)]) -> Vec<u8> {
        let mut out = Vec::with_capacity(entries.len() * 24);
        for &(r_offset, r_sym, r_type, r_addend) in entries {
            let r_info = (u64::from(r_sym) << 32) | u64::from(r_type);
            out.extend_from_slice(&r_offset.to_le_bytes());
            out.extend_from_slice(&r_info.to_le_bytes());
            out.extend_from_slice(&(r_addend as u64).to_le_bytes());
        }
        out
    }

    fn encode_gnu_property_note(pr_type: u32, bits: u32) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&4u32.to_le_bytes()); // n_namesz ("GNU\0")
        out.extend_from_slice(&16u32.to_le_bytes()); // n_descsz (8 hdr + 4 data + 4 pad)
        out.extend_from_slice(&NT_GNU_PROPERTY_TYPE_0.to_le_bytes());
        out.extend_from_slice(b"GNU\0");
        out.extend_from_slice(&pr_type.to_le_bytes());
        out.extend_from_slice(&4u32.to_le_bytes());
        out.extend_from_slice(&bits.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out
    }

    fn encode_stack_sizes(entries: &[(u64, u64)]) -> Vec<u8> {
        let mut out = Vec::new();
        for &(addr, mut sz) in entries {
            out.extend_from_slice(&addr.to_le_bytes());
            loop {
                let mut byte = (sz & 0x7f) as u8;
                sz >>= 7;
                if sz != 0 {
                    byte |= 0x80;
                }
                out.push(byte);
                if sz == 0 {
                    break;
                }
            }
        }
        out
    }

    fn build_elf(
        e_type: u16,
        e_machine: u16,
        phdrs: &[PhdrSpec],
        mut sections: Vec<SecSpec>,
        fixed_offsets: &[(usize, usize)],
    ) -> Vec<u8> {
        // Reserve section 0 (SHT_NULL) and trailing `.shstrtab`.
        let mut shstrtab = StrTab::new();
        let mut name_offs = vec![0u32];
        for s in &sections {
            name_offs.push(shstrtab.add(&s.name));
        }
        let shstrtab_name_off = shstrtab.add(".shstrtab");
        sections.push(SecSpec {
            name: ".shstrtab".to_owned(),
            sh_type: SHT_STRTAB,
            sh_flags: 0,
            sh_addr: 0,
            sh_link: 0,
            sh_info: 0,
            sh_entsize: 0,
            data: shstrtab.buf,
        });
        name_offs.push(shstrtab_name_off);

        let phoff = if phdrs.is_empty() { 0u64 } else { 64u64 };
        let after_phdrs = 64 + phdrs.len() * 56;
        let mut buf = vec![0u8; after_phdrs];

        // Place fixed-offset sections first, then pack remaining sections.
        let mut sec_offsets = vec![0u64; sections.len()];
        for &(sec_idx_1based, off) in fixed_offsets {
            let s = &sections[sec_idx_1based - 1];
            let end = off + s.data.len();
            if buf.len() < end {
                buf.resize(end, 0);
            }
            buf[off..end].copy_from_slice(&s.data);
            sec_offsets[sec_idx_1based - 1] = off as u64;
        }
        for (i, s) in sections.iter().enumerate() {
            if fixed_offsets.iter().any(|&(idx, _)| idx == i + 1) {
                continue;
            }
            while !buf.len().is_multiple_of(8) {
                buf.push(0);
            }
            sec_offsets[i] = buf.len() as u64;
            buf.extend_from_slice(&s.data);
        }

        // Write section header table.
        while !buf.len().is_multiple_of(8) {
            buf.push(0);
        }
        let shoff = buf.len() as u64;
        let shnum = (sections.len() + 1) as u16;
        let shstrndx = sections.len() as u16;

        // SHT_NULL entry.
        buf.extend_from_slice(&[0u8; 64]);
        for (i, s) in sections.iter().enumerate() {
            buf.extend_from_slice(&name_offs[i + 1].to_le_bytes());
            buf.extend_from_slice(&s.sh_type.to_le_bytes());
            buf.extend_from_slice(&s.sh_flags.to_le_bytes());
            buf.extend_from_slice(&s.sh_addr.to_le_bytes());
            buf.extend_from_slice(&sec_offsets[i].to_le_bytes());
            buf.extend_from_slice(&(s.data.len() as u64).to_le_bytes());
            buf.extend_from_slice(&s.sh_link.to_le_bytes());
            buf.extend_from_slice(&s.sh_info.to_le_bytes());
            buf.extend_from_slice(&8u64.to_le_bytes()); // sh_addralign
            buf.extend_from_slice(&s.sh_entsize.to_le_bytes());
        }

        // Write program header table at offset 64.
        for (i, p) in phdrs.iter().enumerate() {
            let off = 64 + i * 56;
            buf[off..off + 4].copy_from_slice(&p.p_type.to_le_bytes());
            buf[off + 4..off + 8].copy_from_slice(&p.p_flags.to_le_bytes());
            buf[off + 8..off + 16].copy_from_slice(&p.p_offset.to_le_bytes());
            buf[off + 16..off + 24].copy_from_slice(&p.p_vaddr.to_le_bytes());
            buf[off + 24..off + 32].copy_from_slice(&p.p_vaddr.to_le_bytes());
            buf[off + 32..off + 40].copy_from_slice(&p.p_filesz.to_le_bytes());
            buf[off + 40..off + 48].copy_from_slice(&p.p_memsz.to_le_bytes());
            buf[off + 48..off + 56].copy_from_slice(&p.p_align.to_le_bytes());
        }

        // Write 64-byte ELF header.
        buf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&e_type.to_le_bytes());
        buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[24..32].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[32..40].copy_from_slice(&phoff.to_le_bytes());
        buf[40..48].copy_from_slice(&shoff.to_le_bytes());
        buf[52..54].copy_from_slice(&64u16.to_le_bytes());
        buf[54..56].copy_from_slice(&(if phdrs.is_empty() { 0u16 } else { 56u16 }).to_le_bytes());
        buf[56..58].copy_from_slice(&(phdrs.len() as u16).to_le_bytes());
        buf[58..60].copy_from_slice(&64u16.to_le_bytes());
        buf[60..62].copy_from_slice(&shnum.to_le_bytes());
        buf[62..64].copy_from_slice(&shstrndx.to_le_bytes());
        buf
    }

    struct X86FixtureOpts {
        wx_violation: bool,
        gnu_stack_flags: Option<u32>,
        relro_covers_got: bool,
        include_cet_ibt: bool,
        stack_size_foo: Option<u64>,
        tamper_rodata: bool,
        tamper_opcode: bool,
        use_gottpoff: bool,
        icf_alias_bar: bool,
        inject_syscall: Option<[u8; 2]>,
        fat_lto_section: bool,
    }

    impl Default for X86FixtureOpts {
        fn default() -> Self {
            Self {
                wx_violation: false,
                gnu_stack_flags: Some(PF_R | PF_W),
                relro_covers_got: true,
                include_cet_ibt: true,
                stack_size_foo: Some(32),
                tamper_rodata: false,
                tamper_opcode: false,
                use_gottpoff: false,
                icf_alias_bar: false,
                inject_syscall: None,
                fat_lto_section: false,
            }
        }
    }

    fn build_x86_fixture(opts: &X86FixtureOpts) -> (Vec<u8>, Vec<u8>, Manifest) {
        // Layout in linked ELF:
        //   .text   at file 0x1000, va 0x1000 (RX)
        //   .rodata at file 0x2000, va 0x2000 (R)
        //   .got    at file 0x3000, va 0x3000 (RW, covered by PT_GNU_RELRO)
        //
        // `foo` at +0x00 (24 bytes):
        //   +0x00: 48 8d 05 ..  lea k_table(%rip), %rax [PC32 @ +3, A=-4]
        //   +0x07: e8 ..        call bar                [PLT32 @ +8, A=-4]
        //   +0x0c: 48 8b 0d ..  mov g_sym@GOTPCREL      [REX_GOTPCRELX @ +15]
        //   +0x13: 90 90 90 90 c3   nop; nop; nop; nop; ret
        // `bar` at +0x20 (4 bytes):
        //   +0x20: 31 c0 90 c3      xor %eax, %eax; nop; ret
        let mut obj_text = vec![
            0x48, 0x8d, 0x05, 0x00, 0x00, 0x00, 0x00, // lea
            0xe8, 0x00, 0x00, 0x00, 0x00, // call
            0x48, 0x8b, 0x0d, 0x00, 0x00, 0x00, 0x00, // mov GOT
            0x90, 0x90, 0x90, 0x90, 0xc3, // nops + ret
        ];
        if let Some(pair) = opts.inject_syscall {
            obj_text[19] = pair[0];
            obj_text[20] = pair[1];
        }
        obj_text.resize(0x20, 0x90);
        obj_text.extend_from_slice(&[0x31, 0xc0, 0x90, 0xc3]);

        let rodata = b"ANNEAL_RODATA_V1".to_vec();
        let mut linked_text = obj_text.clone();
        // Patch PC32 at +3 -> va 0x2000: disp = 0x2000 - 4 - 0x1003 = 0x0ff9.
        let pc32_disp = (0x2000i64 - 4 - 0x1003) as i32;
        linked_text[3..7].copy_from_slice(&pc32_disp.to_le_bytes());
        // Patch PLT32 at +8 -> bar (0x1020): disp = 0x1020 - 4 - 0x1008 = 0x14.
        let plt32_disp = (0x1020i64 - 4 - 0x1008) as i32;
        linked_text[8..12].copy_from_slice(&plt32_disp.to_le_bytes());
        // Patch GOT slot at +15 -> .got (0x3000): disp = 0x3000 - 4 - 0x100f.
        let got_disp = (0x3000i64 - 4 - 0x100f) as i32;
        linked_text[15..19].copy_from_slice(&got_disp.to_le_bytes());
        if opts.tamper_opcode {
            // Simulate GOTPCRELX `movq` -> `leaq` or GOTTPOFF `addq`.
            linked_text[13] = if opts.use_gottpoff { 0x81 } else { 0x8d };
        }

        let mut linked_rodata = rodata.clone();
        if opts.tamper_rodata {
            linked_rodata[0] ^= 0x01;
        }

        // Build pre-link object (.o):
        // secs 1..5: .text, .rodata, .symtab, .strtab, .rela.text.
        let obj_syms = vec![
            SymSpec {
                name: "foo".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_FUNC,
                shndx: 1,
                value: 0,
                size: 24,
            },
            SymSpec {
                name: "bar".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_FUNC,
                shndx: 1,
                value: 0x20,
                size: 4,
            },
            SymSpec {
                name: "k_table".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_OBJECT,
                shndx: 2,
                value: 0,
                size: rodata.len() as u64,
            },
            SymSpec {
                name: "g_sym".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_OBJECT,
                shndx: 0,
                value: 0,
                size: 0,
            },
        ];
        let (obj_sym_bytes, obj_str_bytes) = encode_symtab(&obj_syms);
        let third_reloc =
            if opts.use_gottpoff { R_X86_64_GOTTPOFF } else { R_X86_64_REX_GOTPCRELX };
        let obj_relas = encode_rela(&[
            (3, 3, R_X86_64_PC32, -4),
            (8, 2, R_X86_64_PLT32, -4),
            (15, 4, third_reloc, -4),
        ]);
        let mut obj_secs = vec![
            SecSpec {
                name: ".text".to_owned(),
                sh_type: SHT_PROGBITS,
                sh_flags: SHF_ALLOC | SHF_EXECINSTR,
                sh_addr: 0,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: obj_text,
            },
            SecSpec {
                name: ".rodata".to_owned(),
                sh_type: SHT_PROGBITS,
                sh_flags: SHF_ALLOC,
                sh_addr: 0,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: rodata,
            },
            SecSpec {
                name: ".symtab".to_owned(),
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_link: 4,
                sh_info: 1,
                sh_entsize: 24,
                data: obj_sym_bytes,
            },
            SecSpec {
                name: ".strtab".to_owned(),
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: obj_str_bytes,
            },
            SecSpec {
                name: ".rela.text".to_owned(),
                sh_type: SHT_RELA,
                sh_flags: 0,
                sh_addr: 0,
                sh_link: 3,
                sh_info: 1,
                sh_entsize: 24,
                data: obj_relas,
            },
        ];
        if opts.fat_lto_section {
            obj_secs.push(SecSpec {
                name: ".gnu.lto_.inline".to_owned(),
                sh_type: SHT_PROGBITS,
                sh_flags: 0,
                sh_addr: 0,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: vec![1, 2, 3, 4],
            });
        }
        let obj_bytes = build_elf(ET_REL, EM_X86_64, &[], obj_secs, &[]);

        // Build linked ELF:
        // secs 1..3: .text @ 0x1000, .rodata @ 0x2000, .got @ 0x3000.
        // secs 4..5: .symtab, .strtab, plus optional property & stack notes.
        let bar_va = if opts.icf_alias_bar { 0x1000 } else { 0x1020 };
        let bar_sz = if opts.icf_alias_bar { 24 } else { 4 };
        let linked_syms = vec![
            SymSpec {
                name: "foo".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_FUNC,
                shndx: 1,
                value: 0x1000,
                size: 24,
            },
            SymSpec {
                name: "bar".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_FUNC,
                shndx: 1,
                value: bar_va,
                size: bar_sz,
            },
            SymSpec {
                name: "k_table".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_OBJECT,
                shndx: 2,
                value: 0x2000,
                size: linked_rodata.len() as u64,
            },
        ];
        let (l_sym_bytes, l_str_bytes) = encode_symtab(&linked_syms);
        let mut linked_secs = vec![
            SecSpec {
                name: ".text".to_owned(),
                sh_type: SHT_PROGBITS,
                sh_flags: SHF_ALLOC | SHF_EXECINSTR,
                sh_addr: 0x1000,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: linked_text.clone(),
            },
            SecSpec {
                name: ".rodata".to_owned(),
                sh_type: SHT_PROGBITS,
                sh_flags: SHF_ALLOC,
                sh_addr: 0x2000,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: linked_rodata.clone(),
            },
            SecSpec {
                name: ".got".to_owned(),
                sh_type: SHT_PROGBITS,
                sh_flags: SHF_ALLOC | SHF_WRITE,
                sh_addr: 0x3000,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: vec![0u8; 16],
            },
            SecSpec {
                name: ".symtab".to_owned(),
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_link: 5,
                sh_info: 1,
                sh_entsize: 24,
                data: l_sym_bytes,
            },
            SecSpec {
                name: ".strtab".to_owned(),
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: l_str_bytes,
            },
        ];
        if opts.include_cet_ibt {
            linked_secs.push(SecSpec {
                name: ".note.gnu.property".to_owned(),
                sh_type: SHT_NOTE,
                sh_flags: SHF_ALLOC,
                sh_addr: 0x2100,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: encode_gnu_property_note(
                    GNU_PROPERTY_X86_FEATURE_1_AND,
                    GNU_PROPERTY_X86_FEATURE_1_IBT,
                ),
            });
        }
        if let Some(sz) = opts.stack_size_foo {
            linked_secs.push(SecSpec {
                name: ".stack_sizes".to_owned(),
                sh_type: SHT_PROGBITS,
                sh_flags: 0,
                sh_addr: 0,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: encode_stack_sizes(&[(0x1000, sz), (0x1020, 0)]),
            });
        }

        let text_flags = if opts.wx_violation { PF_R | PF_W | PF_X } else { PF_R | PF_X };
        let mut phdrs = vec![
            PhdrSpec {
                p_type: PT_LOAD,
                p_flags: text_flags,
                p_offset: 0x1000,
                p_vaddr: 0x1000,
                p_filesz: linked_text.len() as u64,
                p_memsz: linked_text.len() as u64,
                p_align: 0x1000,
            },
            PhdrSpec {
                p_type: PT_LOAD,
                p_flags: PF_R,
                p_offset: 0x2000,
                p_vaddr: 0x2000,
                p_filesz: linked_rodata.len() as u64,
                p_memsz: linked_rodata.len() as u64,
                p_align: 0x1000,
            },
            PhdrSpec {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_W,
                p_offset: 0x3000,
                p_vaddr: 0x3000,
                p_filesz: 0x20,
                p_memsz: 0x20,
                p_align: 0x1000,
            },
            PhdrSpec {
                p_type: PT_GNU_RELRO,
                p_flags: PF_R,
                p_offset: 0x3000,
                p_vaddr: if opts.relro_covers_got { 0x3000 } else { 0x3010 },
                p_filesz: 0x10,
                p_memsz: 0x10,
                p_align: 1,
            },
        ];
        if let Some(flags) = opts.gnu_stack_flags {
            phdrs.push(PhdrSpec {
                p_type: PT_GNU_STACK,
                p_flags: flags,
                p_offset: 0,
                p_vaddr: 0,
                p_filesz: 0,
                p_memsz: 0,
                p_align: 16,
            });
        }
        let linked_bytes = build_elf(
            ET_DYN,
            EM_X86_64,
            &phdrs,
            linked_secs,
            &[(1, 0x1000), (2, 0x2000), (3, 0x3000)],
        );

        let manifest = Manifest {
            schema_version: 1,
            symbols: vec![
                ManifestSymbol {
                    name: "foo".to_owned(),
                    object: Some("unit.o".to_owned()),
                    allow_syscalls: false,
                },
                ManifestSymbol {
                    name: "bar".to_owned(),
                    object: Some("unit.o".to_owned()),
                    allow_syscalls: false,
                },
            ],
        };
        (linked_bytes, obj_bytes, manifest)
    }

    fn encode_adrp(rd: u32, page_delta: i64) -> u32 {
        let imm21 = ((page_delta >> 12) as u32) & 0x1f_ffff;
        let immlo = imm21 & 0x3;
        let immhi = (imm21 >> 2) & 0x7ffff;
        0x9000_0000 | (immlo << 29) | (immhi << 5) | (rd & 0x1f)
    }

    fn encode_add_imm12(rd: u32, rn: u32, imm12: u32) -> u32 {
        0x9100_0000 | ((imm12 & 0xfff) << 10) | ((rn & 0x1f) << 5) | (rd & 0x1f)
    }

    fn encode_branch26(is_call: bool, byte_delta: i64) -> u32 {
        let op = if is_call { 0x9400_0000 } else { 0x1400_0000 };
        op | (((byte_delta >> 2) as u32) & 0x03ff_ffff)
    }

    struct AArch64FixtureOpts {
        thunk_redirect: bool,
        tamper_rodata: bool,
        inject_svc: bool,
        include_bti_pac: bool,
        modify_adrp_to_adr: bool,
    }

    impl Default for AArch64FixtureOpts {
        fn default() -> Self {
            Self {
                thunk_redirect: false,
                tamper_rodata: false,
                inject_svc: false,
                include_bti_pac: true,
                modify_adrp_to_adr: false,
            }
        }
    }

    fn build_aarch64_fixture(opts: &AArch64FixtureOpts) -> (Vec<u8>, Vec<u8>, Manifest) {
        // `entry_a64` @ 0x1000 (20 bytes = 5 insns):
        //   +0x00: adrp x0, .rodata+0x10 (va 0x2010 -> page 0x2000)
        //   +0x04: add  x0, x0, #0x10
        //   +0x08: bl   callee_a64       (va 0x1020; thunk @ 0x1030 if set)
        //   +0x0c: b    tail_a64         (va 0x1024 -> delta +0x18)
        //   +0x10: ret  (0xd65f03c0) or svc #0 (0xd4000001)
        let ret_insn = if opts.inject_svc { 0xd400_0001u32 } else { 0xd65f_03c0u32 };
        let obj_insns = [
            encode_adrp(0, 0),
            encode_add_imm12(0, 0, 0),
            encode_branch26(true, 0),
            encode_branch26(false, 0),
            ret_insn,
        ];
        let mut obj_text = Vec::new();
        for w in obj_insns {
            obj_text.extend_from_slice(&w.to_le_bytes());
        }
        // Pad to 0x20, add `callee_a64` (4B) and `tail_a64` (4B).
        while obj_text.len() < 0x20 {
            obj_text.extend_from_slice(&0xd503_201fu32.to_le_bytes()); // nop
        }
        obj_text.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // callee_a64 @ 0x20
        obj_text.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // tail_a64   @ 0x24

        let call_target = if opts.thunk_redirect { 0x1030 } else { 0x1020 };
        let mut adrp_linked = encode_adrp(0, 0x2000 - 0x1000);
        if opts.modify_adrp_to_adr {
            // Clear bit 31: turns ADRP into ADR.
            adrp_linked &= 0x7fff_ffff;
        }
        let linked_insns = [
            adrp_linked,
            encode_add_imm12(0, 0, 0x10),
            encode_branch26(true, call_target - 0x1008),
            encode_branch26(false, 0x1024 - 0x100c),
            ret_insn,
        ];
        let mut linked_text = Vec::new();
        for w in linked_insns {
            linked_text.extend_from_slice(&w.to_le_bytes());
        }
        while linked_text.len() < 0x20 {
            linked_text.extend_from_slice(&0xd503_201fu32.to_le_bytes());
        }
        linked_text.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // callee_a64 @ 0x1020
        linked_text.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // tail_a64   @ 0x1024
        while linked_text.len() < 0x30 {
            linked_text.extend_from_slice(&0xd503_201fu32.to_le_bytes());
        }
        linked_text.extend_from_slice(&0xd65f_03c0u32.to_le_bytes()); // thunk slot @ 0x1030

        let mut rodata = vec![0xaa; 0x10];
        rodata.extend_from_slice(b"A64_CONST_DATA!!");
        let mut linked_rodata = rodata.clone();
        if opts.tamper_rodata {
            linked_rodata[0x12] ^= 0xff;
        }

        let obj_syms = vec![
            SymSpec {
                name: "entry_a64".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_FUNC,
                shndx: 1,
                value: 0,
                size: 20,
            },
            SymSpec {
                name: "callee_a64".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_FUNC,
                shndx: 1,
                value: 0x20,
                size: 4,
            },
            SymSpec {
                name: "tail_a64".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_FUNC,
                shndx: 1,
                value: 0x24,
                size: 4,
            },
            SymSpec {
                name: String::new(),
                bind: 0,
                sym_type: STT_SECTION,
                shndx: 2,
                value: 0,
                size: 0,
            },
        ];
        let (o_sym, o_str) = encode_symtab(&obj_syms);
        let o_relas = encode_rela(&[
            (0, 4, R_AARCH64_ADR_PREL_PG_HI21, 0x10),
            (4, 4, R_AARCH64_ADD_ABS_LO12_NC, 0x10),
            (8, 2, R_AARCH64_CALL26, 0),
            (12, 3, R_AARCH64_JUMP26, 0),
        ]);
        let obj_bytes = build_elf(
            ET_REL,
            EM_AARCH64,
            &[],
            vec![
                SecSpec {
                    name: ".text".to_owned(),
                    sh_type: SHT_PROGBITS,
                    sh_flags: SHF_ALLOC | SHF_EXECINSTR,
                    sh_addr: 0,
                    sh_link: 0,
                    sh_info: 0,
                    sh_entsize: 0,
                    data: obj_text,
                },
                SecSpec {
                    name: ".rodata".to_owned(),
                    sh_type: SHT_PROGBITS,
                    sh_flags: SHF_ALLOC,
                    sh_addr: 0,
                    sh_link: 0,
                    sh_info: 0,
                    sh_entsize: 0,
                    data: rodata,
                },
                SecSpec {
                    name: ".symtab".to_owned(),
                    sh_type: SHT_SYMTAB,
                    sh_flags: 0,
                    sh_addr: 0,
                    sh_link: 4,
                    sh_info: 1,
                    sh_entsize: 24,
                    data: o_sym,
                },
                SecSpec {
                    name: ".strtab".to_owned(),
                    sh_type: SHT_STRTAB,
                    sh_flags: 0,
                    sh_addr: 0,
                    sh_link: 0,
                    sh_info: 0,
                    sh_entsize: 0,
                    data: o_str,
                },
                SecSpec {
                    name: ".rela.text".to_owned(),
                    sh_type: SHT_RELA,
                    sh_flags: 0,
                    sh_addr: 0,
                    sh_link: 3,
                    sh_info: 1,
                    sh_entsize: 24,
                    data: o_relas,
                },
            ],
            &[],
        );

        let linked_syms = vec![
            SymSpec {
                name: "entry_a64".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_FUNC,
                shndx: 1,
                value: 0x1000,
                size: 20,
            },
            SymSpec {
                name: "callee_a64".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_FUNC,
                shndx: 1,
                value: 0x1020,
                size: 4,
            },
            SymSpec {
                name: "tail_a64".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_FUNC,
                shndx: 1,
                value: 0x1024,
                size: 4,
            },
            SymSpec {
                name: "__AArch64AbsLongThunk_callee_a64".to_owned(),
                bind: STB_GLOBAL,
                sym_type: STT_FUNC,
                shndx: 1,
                value: 0x1030,
                size: 4,
            },
        ];
        let (l_sym, l_str) = encode_symtab(&linked_syms);
        let mut l_secs = vec![
            SecSpec {
                name: ".text".to_owned(),
                sh_type: SHT_PROGBITS,
                sh_flags: SHF_ALLOC | SHF_EXECINSTR,
                sh_addr: 0x1000,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: linked_text.clone(),
            },
            SecSpec {
                name: ".rodata".to_owned(),
                sh_type: SHT_PROGBITS,
                sh_flags: SHF_ALLOC,
                sh_addr: 0x2000,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: linked_rodata.clone(),
            },
            SecSpec {
                name: ".symtab".to_owned(),
                sh_type: SHT_SYMTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_link: 4,
                sh_info: 1,
                sh_entsize: 24,
                data: l_sym,
            },
            SecSpec {
                name: ".strtab".to_owned(),
                sh_type: SHT_STRTAB,
                sh_flags: 0,
                sh_addr: 0,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: l_str,
            },
        ];
        if opts.include_bti_pac {
            l_secs.push(SecSpec {
                name: ".note.gnu.property".to_owned(),
                sh_type: SHT_NOTE,
                sh_flags: SHF_ALLOC,
                sh_addr: 0x2100,
                sh_link: 0,
                sh_info: 0,
                sh_entsize: 0,
                data: encode_gnu_property_note(
                    GNU_PROPERTY_AARCH64_FEATURE_1_AND,
                    GNU_PROPERTY_AARCH64_FEATURE_1_BTI | GNU_PROPERTY_AARCH64_FEATURE_1_PAC,
                ),
            });
        }
        let phdrs = vec![
            PhdrSpec {
                p_type: PT_LOAD,
                p_flags: PF_R | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x1000,
                p_filesz: linked_text.len() as u64,
                p_memsz: linked_text.len() as u64,
                p_align: 0x1000,
            },
            PhdrSpec {
                p_type: PT_LOAD,
                p_flags: PF_R,
                p_offset: 0x2000,
                p_vaddr: 0x2000,
                p_filesz: linked_rodata.len() as u64,
                p_memsz: linked_rodata.len() as u64,
                p_align: 0x1000,
            },
            PhdrSpec {
                p_type: PT_GNU_STACK,
                p_flags: PF_R | PF_W,
                p_offset: 0,
                p_vaddr: 0,
                p_filesz: 0,
                p_memsz: 0,
                p_align: 16,
            },
        ];
        let linked_bytes =
            build_elf(ET_DYN, EM_AARCH64, &phdrs, l_secs, &[(1, 0x1000), (2, 0x2000)]);
        let manifest = Manifest {
            schema_version: 1,
            symbols: vec![ManifestSymbol {
                name: "entry_a64".to_owned(),
                object: Some("a64.o".to_owned()),
                allow_syscalls: false,
            }],
        };
        (linked_bytes, obj_bytes, manifest)
    }

    fn run_single(
        linked: &[u8],
        obj_name: &str,
        obj: &[u8],
        manifest: &Manifest,
        cfg: &AuditConfig,
    ) -> AuditReport {
        audit_elf(linked, &[ObjectInput { label: obj_name.to_owned(), bytes: obj }], manifest, cfg)
            .expect("audit_elf should parse fixture")
    }

    #[test]
    fn x86_64_clean_image_passes_all_gates() {
        let (linked, obj, manifest) = build_x86_fixture(&X86FixtureOpts::default());
        let cfg = AuditConfig {
            require_relro: true,
            require_cet_ibt: true,
            max_stack_bytes: Some(64),
            ..AuditConfig::default()
        };
        let report = run_single(&linked, "unit.o", &obj, &manifest, &cfg);
        assert!(report.passed(), "findings: {:?}", report.findings);
        assert_eq!(report.verdict, "PASS");
        assert!(report.wx_ok);
        assert!(report.gnu_stack_ok);
        assert_eq!(report.relro.covers_got, Some(true));
        assert!(report.gnu_properties.x86_ibt);
        assert_eq!(report.stack_sizes.max_verified_stack_bytes, Some(32));
        assert_eq!(report.rodata_checks.len(), 1);
        assert!(report.rodata_checks[0].ok);
    }

    #[test]
    fn aarch64_clean_image_passes_all_gates() {
        let (linked, obj, manifest) = build_aarch64_fixture(&AArch64FixtureOpts::default());
        let cfg = AuditConfig { require_bti: true, require_pac: true, ..AuditConfig::default() };
        let report = run_single(&linked, "a64.o", &obj, &manifest, &cfg);
        assert!(report.passed(), "findings: {:?}", report.findings);
        assert_eq!(report.arch, Arch::AArch64);
        assert!(report.gnu_properties.aarch64_bti);
        assert!(report.gnu_properties.aarch64_pac);
        assert_eq!(report.rodata_checks.len(), 1);
        assert!(report.rodata_checks[0].ok);
    }

    #[test]
    fn rejects_wx_violation() {
        let (linked, obj, manifest) =
            build_x86_fixture(&X86FixtureOpts { wx_violation: true, ..X86FixtureOpts::default() });
        let report = run_single(&linked, "unit.o", &obj, &manifest, &AuditConfig::default());
        assert!(!report.passed());
        assert!(report.findings.iter().any(|f| f.code == "WX_VIOLATION"));
    }

    #[test]
    fn rejects_executable_and_missing_gnu_stack() {
        let (linked, obj, manifest) = build_x86_fixture(&X86FixtureOpts {
            gnu_stack_flags: Some(PF_R | PF_W | PF_X),
            ..X86FixtureOpts::default()
        });
        let report = run_single(&linked, "unit.o", &obj, &manifest, &AuditConfig::default());
        assert!(report.findings.iter().any(|f| f.code == "GNU_STACK_EXECUTABLE"));

        let (linked2, obj2, manifest2) = build_x86_fixture(&X86FixtureOpts {
            gnu_stack_flags: None,
            ..X86FixtureOpts::default()
        });
        let report2 = run_single(&linked2, "unit.o", &obj2, &manifest2, &AuditConfig::default());
        assert!(report2.findings.iter().any(|f| f.code == "GNU_STACK_MISSING"));

        let opt_out = AuditConfig { allow_missing_gnu_stack: true, ..AuditConfig::default() };
        let report3 = run_single(&linked2, "unit.o", &obj2, &manifest2, &opt_out);
        assert!(report3.passed(), "findings: {:?}", report3.findings);
    }

    #[test]
    fn rejects_gottpoff_and_gotpcrelx_opcode_rewrites() {
        let (linked, obj, manifest) = build_x86_fixture(&X86FixtureOpts {
            use_gottpoff: true,
            tamper_opcode: true,
            ..X86FixtureOpts::default()
        });
        let report = run_single(&linked, "unit.o", &obj, &manifest, &AuditConfig::default());
        assert!(report.findings.iter().any(|f| f.code == "GOTTPOFF_FORBIDDEN"));
        assert!(report.findings.iter().any(|f| f.code == "TEXT_BYTE_MISMATCH"));

        let (linked2, obj2, manifest2) =
            build_x86_fixture(&X86FixtureOpts { tamper_opcode: true, ..X86FixtureOpts::default() });
        let report2 = run_single(&linked2, "unit.o", &obj2, &manifest2, &AuditConfig::default());
        assert!(report2.findings.iter().any(|f| f.code == "TEXT_BYTE_MISMATCH"));
    }

    #[test]
    fn rejects_aarch64_thunk_indirection_and_adrp_rewrite() {
        let (linked, obj, manifest) = build_aarch64_fixture(&AArch64FixtureOpts {
            thunk_redirect: true,
            ..AArch64FixtureOpts::default()
        });
        let report = run_single(&linked, "a64.o", &obj, &manifest, &AuditConfig::default());
        assert!(report.findings.iter().any(|f| f.code == "AARCH64_THUNK_INDIRECTION"));

        let (linked2, obj2, manifest2) = build_aarch64_fixture(&AArch64FixtureOpts {
            modify_adrp_to_adr: true,
            ..AArch64FixtureOpts::default()
        });
        let report2 = run_single(&linked2, "a64.o", &obj2, &manifest2, &AuditConfig::default());
        assert!(report2.findings.iter().any(|f| f.code == "AARCH64_OPCODE_MODIFIED"));
    }

    #[test]
    fn rejects_icf_aliasing() {
        let (linked, obj, manifest) =
            build_x86_fixture(&X86FixtureOpts { icf_alias_bar: true, ..X86FixtureOpts::default() });
        let report = run_single(&linked, "unit.o", &obj, &manifest, &AuditConfig::default());
        assert!(report.findings.iter().any(|f| f.code == "ICF_ALIASING"));
    }

    #[test]
    fn rejects_x86_syscalls_and_aarch64_svc() {
        for bytes in [[0x0f, 0x05], [0x0f, 0x34], [0xcd, 0x80]] {
            let (linked, obj, manifest) = build_x86_fixture(&X86FixtureOpts {
                inject_syscall: Some(bytes),
                ..X86FixtureOpts::default()
            });
            let report = run_single(&linked, "unit.o", &obj, &manifest, &AuditConfig::default());
            assert!(
                report.findings.iter().any(|f| f.code == "FORBIDDEN_SYSCALL_INSN"),
                "expected syscall finding for {bytes:02x?}"
            );

            // Explicit per-symbol allowlist permits the instruction.
            let mut allow_manifest = manifest.clone();
            allow_manifest.symbols[0].allow_syscalls = true;
            let report_ok =
                run_single(&linked, "unit.o", &obj, &allow_manifest, &AuditConfig::default());
            assert!(report_ok.passed(), "findings: {:?}", report_ok.findings);
        }

        let (linked_a64, obj_a64, manifest_a64) = build_aarch64_fixture(&AArch64FixtureOpts {
            inject_svc: true,
            ..AArch64FixtureOpts::default()
        });
        let report_a64 =
            run_single(&linked_a64, "a64.o", &obj_a64, &manifest_a64, &AuditConfig::default());
        assert!(report_a64.findings.iter().any(|f| f.code == "FORBIDDEN_SYSCALL_INSN"));
    }

    #[test]
    fn rejects_rodata_tamper_on_both_arches() {
        let (linked, obj, manifest) =
            build_x86_fixture(&X86FixtureOpts { tamper_rodata: true, ..X86FixtureOpts::default() });
        let report = run_single(&linked, "unit.o", &obj, &manifest, &AuditConfig::default());
        assert!(report.findings.iter().any(|f| f.code == "RODATA_MISMATCH"));

        let (linked_a64, obj_a64, manifest_a64) = build_aarch64_fixture(&AArch64FixtureOpts {
            tamper_rodata: true,
            ..AArch64FixtureOpts::default()
        });
        let report_a64 =
            run_single(&linked_a64, "a64.o", &obj_a64, &manifest_a64, &AuditConfig::default());
        assert!(report_a64.findings.iter().any(|f| f.code == "RODATA_MISMATCH"));
    }

    #[test]
    fn rejects_stack_bound_relro_cet_bti_and_fat_lto() {
        // Stack bound exceeded.
        let (linked, obj, manifest) = build_x86_fixture(&X86FixtureOpts {
            stack_size_foo: Some(128),
            ..X86FixtureOpts::default()
        });
        let report = run_single(
            &linked,
            "unit.o",
            &obj,
            &manifest,
            &AuditConfig { max_stack_bytes: Some(64), ..AuditConfig::default() },
        );
        assert!(report.findings.iter().any(|f| f.code == "STACK_SIZE_EXCEEDED"));

        // Missing `.stack_sizes` when bound requested.
        let (linked_nostack, obj_ns, manifest_ns) = build_x86_fixture(&X86FixtureOpts {
            stack_size_foo: None,
            ..X86FixtureOpts::default()
        });
        let report_ns = run_single(
            &linked_nostack,
            "unit.o",
            &obj_ns,
            &manifest_ns,
            &AuditConfig { max_stack_bytes: Some(64), ..AuditConfig::default() },
        );
        assert!(report_ns.findings.iter().any(|f| f.code == "STACK_SIZES_MISSING"));

        // Missing CET IBT & uncovered RELRO & FatLTO object.
        let (linked_bad, obj_bad, manifest_bad) = build_x86_fixture(&X86FixtureOpts {
            include_cet_ibt: false,
            relro_covers_got: false,
            fat_lto_section: true,
            ..X86FixtureOpts::default()
        });
        let report_bad = run_single(
            &linked_bad,
            "unit.o",
            &obj_bad,
            &manifest_bad,
            &AuditConfig { require_cet_ibt: true, require_relro: true, ..AuditConfig::default() },
        );
        assert!(report_bad.findings.iter().any(|f| f.code == "CET_IBT_MISSING"));
        assert!(report_bad.findings.iter().any(|f| f.code == "RELRO_GOT_UNCOVERED"));
        assert!(report_bad.findings.iter().any(|f| f.code == "FAT_LTO_OBJECT"));

        // Missing AArch64 BTI / PAC.
        let (linked_a64, obj_a64, manifest_a64) = build_aarch64_fixture(&AArch64FixtureOpts {
            include_bti_pac: false,
            ..AArch64FixtureOpts::default()
        });
        let report_a64 = run_single(
            &linked_a64,
            "a64.o",
            &obj_a64,
            &manifest_a64,
            &AuditConfig { require_bti: true, require_pac: true, ..AuditConfig::default() },
        );
        assert!(report_a64.findings.iter().any(|f| f.code == "AARCH64_BTI_MISSING"));
        assert!(report_a64.findings.iter().any(|f| f.code == "AARCH64_PAC_MISSING"));
    }
}
