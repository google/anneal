// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use anneal_postlink::{
    audit_elf,
    elf::{
        Arch, Elf64, ElfType, EM_AARCH64, EM_X86_64, ET_DYN, ET_EXEC, ET_REL,
        GNU_PROPERTY_AARCH64_FEATURE_1_AND, GNU_PROPERTY_AARCH64_FEATURE_1_BTI,
        GNU_PROPERTY_AARCH64_FEATURE_1_PAC, GNU_PROPERTY_X86_FEATURE_1_AND,
        GNU_PROPERTY_X86_FEATURE_1_IBT, GNU_PROPERTY_X86_FEATURE_1_SHSTK, NT_GNU_PROPERTY_TYPE_0,
        PF_R, PF_W, PT_GNU_PROPERTY, PT_LOAD, SHT_NOTE, SHT_PROGBITS, SHT_RELA, SHT_STRTAB,
    },
    format_human_report,
    x86_len::{pc_rel_disp32_bias, rip_rel_pc_bias},
    AuditConfig, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

type PhdrSpec = (u32, u32, u64, u64, u64, u64, u64);
type SectionSpec<'a> = (&'a str, u32, u64, u64, &'a [u8], u32, u32, u64);

fn build_elf64(
    e_type: u16,
    e_machine: u16,
    phdrs: &[PhdrSpec],
    sections: &[SectionSpec<'_>],
) -> Vec<u8> {
    let mut shstrtab = vec![0u8];
    let mut name_offs = Vec::with_capacity(sections.len());
    for (name, ..) in sections {
        name_offs.push(shstrtab.len() as u32);
        shstrtab.extend_from_slice(name.as_bytes());
        shstrtab.push(0);
    }
    let shstr_name_off = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab\0");

    let phoff: usize = if phdrs.is_empty() { 0 } else { 64 };
    let mut cur = 64 + phdrs.len() * 56;
    let mut sec_offs = Vec::with_capacity(sections.len());
    for (_, _, _, _, data, ..) in sections {
        cur = (cur + 7) & !7;
        sec_offs.push(cur);
        cur += data.len();
    }
    cur = (cur + 7) & !7;
    let shstr_off = cur;
    cur += shstrtab.len();
    cur = (cur + 7) & !7;
    let shoff = cur;
    let shnum = 2 + sections.len();

    let mut out = vec![0u8; shoff + shnum * 64];
    out[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    out[4] = 2;
    out[5] = 1;
    out[6] = 1;
    out[16..18].copy_from_slice(&e_type.to_le_bytes());
    out[18..20].copy_from_slice(&e_machine.to_le_bytes());
    out[20..24].copy_from_slice(&1u32.to_le_bytes());
    out[32..40].copy_from_slice(&(phoff as u64).to_le_bytes());
    out[40..48].copy_from_slice(&(shoff as u64).to_le_bytes());
    out[52..54].copy_from_slice(&64u16.to_le_bytes());
    out[54..56].copy_from_slice(&(if phdrs.is_empty() { 0u16 } else { 56 }).to_le_bytes());
    out[56..58].copy_from_slice(&(phdrs.len() as u16).to_le_bytes());
    out[58..60].copy_from_slice(&64u16.to_le_bytes());
    out[60..62].copy_from_slice(&(shnum as u16).to_le_bytes());
    out[62..64].copy_from_slice(&((1 + sections.len()) as u16).to_le_bytes());

    for (idx, (p_type, p_flags, p_offset, p_vaddr, p_filesz, p_memsz, p_align)) in
        phdrs.iter().enumerate()
    {
        let base = 64 + idx * 56;
        out[base..base + 4].copy_from_slice(&p_type.to_le_bytes());
        out[base + 4..base + 8].copy_from_slice(&p_flags.to_le_bytes());
        out[base + 8..base + 16].copy_from_slice(&p_offset.to_le_bytes());
        out[base + 16..base + 24].copy_from_slice(&p_vaddr.to_le_bytes());
        out[base + 32..base + 40].copy_from_slice(&p_filesz.to_le_bytes());
        out[base + 40..base + 48].copy_from_slice(&p_memsz.to_le_bytes());
        out[base + 48..base + 56].copy_from_slice(&p_align.to_le_bytes());
    }

    for (idx, (_, sh_type, sh_flags, sh_addr, data, sh_link, sh_info, entsize)) in
        sections.iter().enumerate()
    {
        let off = sec_offs[idx];
        out[off..off + data.len()].copy_from_slice(data);
        let hdr = shoff + (idx + 1) * 64;
        out[hdr..hdr + 4].copy_from_slice(&name_offs[idx].to_le_bytes());
        out[hdr + 4..hdr + 8].copy_from_slice(&sh_type.to_le_bytes());
        out[hdr + 8..hdr + 16].copy_from_slice(&sh_flags.to_le_bytes());
        out[hdr + 16..hdr + 24].copy_from_slice(&sh_addr.to_le_bytes());
        out[hdr + 24..hdr + 32].copy_from_slice(&(off as u64).to_le_bytes());
        out[hdr + 32..hdr + 40].copy_from_slice(&(data.len() as u64).to_le_bytes());
        out[hdr + 40..hdr + 44].copy_from_slice(&sh_link.to_le_bytes());
        out[hdr + 44..hdr + 48].copy_from_slice(&sh_info.to_le_bytes());
        out[hdr + 56..hdr + 64].copy_from_slice(&entsize.to_le_bytes());
    }

    out[shstr_off..shstr_off + shstrtab.len()].copy_from_slice(&shstrtab);
    let shstr_hdr = shoff + (1 + sections.len()) * 64;
    out[shstr_hdr..shstr_hdr + 4].copy_from_slice(&shstr_name_off.to_le_bytes());
    out[shstr_hdr + 4..shstr_hdr + 8].copy_from_slice(&SHT_STRTAB.to_le_bytes());
    out[shstr_hdr + 24..shstr_hdr + 32].copy_from_slice(&(shstr_off as u64).to_le_bytes());
    out[shstr_hdr + 32..shstr_hdr + 40].copy_from_slice(&(shstrtab.len() as u64).to_le_bytes());
    out
}

fn gnu_prop_note(pr_type: u32, bits: u32, datasz: u32) -> Vec<u8> {
    let mut note = Vec::new();
    let padded_desc = (8 + datasz + 7) & !7;
    note.extend_from_slice(&4u32.to_le_bytes());
    note.extend_from_slice(&padded_desc.to_le_bytes());
    note.extend_from_slice(&NT_GNU_PROPERTY_TYPE_0.to_le_bytes());
    note.extend_from_slice(b"GNU\0");
    note.extend_from_slice(&pr_type.to_le_bytes());
    note.extend_from_slice(&datasz.to_le_bytes());
    note.extend_from_slice(&bits.to_le_bytes());
    if datasz == 4 {
        note.extend_from_slice(&0u32.to_le_bytes());
    }
    note
}

fn build_prop_elf(machine: u16, pr_type: u32, bits: u32) -> (Vec<u8>, u64, u64) {
    let note = gnu_prop_note(pr_type, bits, 4);
    let mut elf = build_elf64(
        ET_DYN,
        machine,
        &[(PT_LOAD, PF_R, 0, 0x1000, 0, 0, 0x1000), (PT_GNU_PROPERTY, PF_R, 0, 0x1000, 0, 0, 8)],
        &[(".note.gnu.property", SHT_NOTE, 2, 0x1000, &note, 0, 0, 0)],
    );
    let (note_off, note_sz) = {
        let parsed = Elf64::parse(&elf).unwrap();
        let sh = parsed.section_by_name(".note.gnu.property").unwrap();
        (sh.sh_offset, sh.sh_size)
    };
    let total_sz = elf.len() as u64;
    elf[64 + 16..64 + 24].copy_from_slice(&0x1000u64.to_le_bytes());
    elf[64 + 32..64 + 40].copy_from_slice(&total_sz.to_le_bytes());
    elf[64 + 40..64 + 48].copy_from_slice(&total_sz.to_le_bytes());
    let p_va = 0x1000 + note_off;
    elf[64 + 56 + 8..64 + 56 + 16].copy_from_slice(&note_off.to_le_bytes());
    elf[64 + 56 + 16..64 + 56 + 24].copy_from_slice(&p_va.to_le_bytes());
    elf[64 + 56 + 32..64 + 56 + 40].copy_from_slice(&note_sz.to_le_bytes());
    elf[64 + 56 + 40..64 + 56 + 48].copy_from_slice(&note_sz.to_le_bytes());
    (elf, p_va, note_sz)
}

#[test]
fn x86_len_prefixes_vex_modrm_sib_and_group3_edges() {
    // VEX 2-byte (`0xc5`) and VEX 3-byte (`0xc4`) maps 1, 2, 3 vs invalid map.
    assert_eq!(rip_rel_pc_bias(&[0xc5, 0xf8, 0x58, 0x05, 0, 0, 0, 0, 0xc3], 4), Some(-4));
    assert_eq!(rip_rel_pc_bias(&[0xc4, 0xe1, 0x78, 0x58, 0x05, 0, 0, 0, 0, 0xc3], 5), Some(-4));
    assert_eq!(rip_rel_pc_bias(&[0xc4, 0xe2, 0x7d, 0x90, 0x05, 0, 0, 0, 0, 0xc3], 5), Some(-4));
    let vex_imm = [0xc4, 0xe3, 0x7d, 0x00, 0x05, 0, 0, 0, 0, 0x1b, 0xc3];
    assert_eq!(rip_rel_pc_bias(&vex_imm, 5), Some(-5));
    assert_eq!(rip_rel_pc_bias(&[0xc4, 0xe4, 0x7d, 0x58, 0x05, 0, 0, 0, 0], 5), None);
    // REX/legacy prefix before `0xc4` cannot use VEX encoding; fails closed.
    assert_eq!(rip_rel_pc_bias(&[0x48, 0xc4, 0xe2, 0x7d, 0x90, 0x05, 0, 0, 0, 0], 6), None);

    // Non-VEX 0x0f 0x38 and 0x0f 0x3a 3-byte opcodes.
    assert_eq!(rip_rel_pc_bias(&[0x0f, 0x38, 0xf0, 0x05, 0, 0, 0, 0, 0xc3], 4), Some(-4));
    assert_eq!(rip_rel_pc_bias(&[0x0f, 0x3a, 0x0f, 0x05, 0, 0, 0, 0, 0x01, 0xc3], 4), Some(-5));

    // Group 3 `0xf6`/`0xf7`: /0,/1 TEST has imm, /2../7 NOT/NEG has none.
    assert_eq!(rip_rel_pc_bias(&[0xf6, 0x05, 0, 0, 0, 0, 0x01, 0xc3], 2), Some(-5));
    assert_eq!(rip_rel_pc_bias(&[0xf6, 0x0d, 0, 0, 0, 0, 0x01, 0xc3], 2), Some(-5));
    assert_eq!(rip_rel_pc_bias(&[0xf6, 0x15, 0, 0, 0, 0, 0xc3], 2), Some(-4));
    assert_eq!(rip_rel_pc_bias(&[0xf7, 0x05, 0, 0, 0, 0, 1, 2, 3, 4, 0xc3], 2), Some(-8));
    assert_eq!(rip_rel_pc_bias(&[0x66, 0xf7, 0x05, 0, 0, 0, 0, 1, 2, 0xc3], 3), Some(-6));
    assert_eq!(rip_rel_pc_bias(&[0x66, 0x48, 0xf7, 0x05, 0, 0, 0, 0, 1, 2, 3, 4], 4), Some(-8));
    assert_eq!(rip_rel_pc_bias(&[0xf7, 0x15, 0, 0, 0, 0, 0xc3], 2), Some(-4));
    assert_eq!(rip_rel_pc_bias(&[0xf7, 0x1d, 0, 0, 0, 0, 0xc3], 2), Some(-4));

    // Preceding SIB (`sib_base=5` disp32, disp8), mod=10 disp32, `ret imm16`,
    // `mov r, imm64`, `0x0f 0xba`, and `endbr64` advance PC cleanly.
    let sib_disp32 = [0x8b, 0x04, 0x25, 0x67, 0x67, 0x67, 0x67, 0x48, 0x8d, 0x05, 0, 0, 0, 0];
    assert_eq!(rip_rel_pc_bias(&sib_disp32, 3), None);
    assert_eq!(rip_rel_pc_bias(&sib_disp32, 10), Some(-4));
    let sib_disp8 = [0x8b, 0x44, 0x20, 0x67, 0x48, 0x8d, 0x05, 0, 0, 0, 0];
    assert_eq!(rip_rel_pc_bias(&sib_disp8, 7), Some(-4));
    assert_eq!(rip_rel_pc_bias(&[0x8b, 0x44, 0x20, 0x8d, 0x05, 0, 0, 0, 0], 5), None);
    let mod2_bt = [0x0f, 0xba, 0xa0, 0x67, 0x67, 0x67, 0x67, 0x07, 0x48, 0x8d, 0x05, 0, 0, 0, 0];
    assert_eq!(rip_rel_pc_bias(&mod2_bt, 11), Some(-4));
    let endbr_mov64 = [
        0xf3, 0x0f, 0x1e, 0xfa, 0x48, 0xb8, 1, 2, 3, 4, 5, 6, 7, 8, 0xc2, 0x67, 0, 0x48, 0x8d,
        0x05, 0, 0, 0, 0,
    ];
    assert_eq!(pc_rel_disp32_bias(&endbr_mov64, 20), Some(-4));

    // Exact 15-byte max length succeeds; 16 bytes, 15 prefixes, and trunc fail.
    let mut exact15 = vec![0x2e; 8];
    exact15.extend_from_slice(&[0x48, 0x8d, 0x05, 0, 0, 0, 0]);
    assert_eq!(rip_rel_pc_bias(&exact15, 11), Some(-4));
    let mut over15 = vec![0x2e; 9];
    over15.extend_from_slice(&[0x48, 0x8d, 0x05, 0, 0, 0, 0]);
    assert_eq!(rip_rel_pc_bias(&over15, 12), None);
    let pref15: Vec<u8> =
        [0x2e; 15].into_iter().chain([0x90, 0x48, 0x8d, 0x05, 0, 0, 0, 0]).collect();
    assert_eq!(rip_rel_pc_bias(&pref15, 19), None);
    assert_eq!(rip_rel_pc_bias(&[0x48, 0x8d, 0x05, 0, 0, 0], 3), None);
    assert_eq!(pc_rel_disp32_bias(&[0xe9, 0, 0, 0, 0], 1), Some(-4));
}

#[test]
fn elf64_header_and_section_table_fail_closed_edges() {
    assert_eq!(Arch::X86_64.to_string(), "x86-64");
    assert_eq!(Arch::AArch64.to_string(), "aarch64");

    let valid =
        build_elf64(ET_REL, EM_X86_64, &[], &[(".text", SHT_PROGBITS, 6, 0, &[0xc3], 0, 0, 0)]);
    let parsed = Elf64::parse(&valid).unwrap();
    assert_eq!(parsed.header.e_type, ElfType::Rel);
    assert_eq!(parsed.header.arch, Arch::X86_64);
    assert_eq!(parsed.raw_bytes().len(), valid.len());
    assert!(parsed.section_by_name(".text").is_some());
    assert!(parsed.relas_for_section(1).is_none());
    assert!(parsed.parse_stack_sizes().unwrap().is_none());
    assert!(!parsed.parse_gnu_properties().unwrap().present);
    assert!(!parsed.parse_dynamic_info().unwrap().has_pt_dynamic);

    assert!(Elf64::parse(&[0u8; 63]).unwrap_err().contains("64-byte ELF64 header"));

    let shoff = u64::from_le_bytes(valid[40..48].try_into().unwrap()) as usize;
    let corrupt_cases: &[(usize, &[u8], &str)] = &[
        (0, &[0], "invalid ELF magic"),
        (4, &[1], "ELFCLASS64"),
        (5, &[2], "need LSB"),
        (6, &[2], "EI_VERSION"),
        (16, &4u16.to_le_bytes(), "unsupported e_type"),
        (18, &40u16.to_le_bytes(), "unsupported e_machine"),
        (20, &2u32.to_le_bytes(), "unsupported e_version"),
        (52, &63u16.to_le_bytes(), "unexpected e_ehsize"),
        (40, &0u64.to_le_bytes(), "section headers required"),
        (58, &60u16.to_le_bytes(), "unexpected e_shentsize"),
        (62, &9u16.to_le_bytes(), "out of bounds"),
        (shoff + 2 * 64 + 4, &SHT_PROGBITS.to_le_bytes(), "not SHT_STRTAB"),
    ];
    for (off, patch, needle) in corrupt_cases {
        let mut buf = valid.clone();
        buf[*off..*off + patch.len()].copy_from_slice(patch);
        assert!(Elf64::parse(&buf).unwrap_err().contains(needle), "{needle}");
    }

    // Corrupt SHT_RELA sh_info out of bounds -> fails closed.
    let bad_rela = build_elf64(
        ET_REL,
        EM_X86_64,
        &[],
        &[(".rela.text", SHT_RELA, 0, 0, &[0u8; 24], 0, 99, 24)],
    );
    assert!(Elf64::parse(&bad_rela).unwrap_err().contains("out-of-bounds section"));
}

#[test]
fn elf64_gnu_property_stack_sizes_and_va_segment_edges() {
    for (bits, exp_ibt, exp_shstk) in [
        (GNU_PROPERTY_X86_FEATURE_1_IBT, true, false),
        (GNU_PROPERTY_X86_FEATURE_1_SHSTK, false, true),
    ] {
        let (elf, _, _) = build_prop_elf(EM_X86_64, GNU_PROPERTY_X86_FEATURE_1_AND, bits);
        let p = Elf64::parse(&elf).unwrap().parse_gnu_properties().unwrap();
        assert_eq!((p.present, p.x86_ibt, p.x86_shstk), (true, exp_ibt, exp_shstk));
    }

    let (a64_elf, p_va, note_sz) = build_prop_elf(
        EM_AARCH64,
        GNU_PROPERTY_AARCH64_FEATURE_1_AND,
        GNU_PROPERTY_AARCH64_FEATURE_1_BTI,
    );
    let parsed_a64 = Elf64::parse(&a64_elf).unwrap();
    let props = parsed_a64.parse_gnu_properties().unwrap();
    assert!(props.pt_gnu_property_present && props.aarch64_bti && !props.aarch64_pac);
    let (pac_elf, _, _) = build_prop_elf(
        EM_AARCH64,
        GNU_PROPERTY_AARCH64_FEATURE_1_AND,
        GNU_PROPERTY_AARCH64_FEATURE_1_PAC,
    );
    let pac = Elf64::parse(&pac_elf).unwrap().parse_gnu_properties().unwrap();
    assert!(pac.pt_gnu_property_present && !pac.aarch64_bti && pac.aarch64_pac);

    let total_sz = parsed_a64.raw_bytes().len() as u64;
    assert!(parsed_a64.va_to_segment_slice(p_va, note_sz).is_ok());
    assert!(parsed_a64.va_to_segment_slice(p_va, total_sz + 1).unwrap_err().contains("not mapped"));
    assert!(parsed_a64.va_to_segment_slice(0x9999_0000, 4).unwrap_err().contains("not mapped"));

    // Non-8-byte aligned or writable-segment PT_GNU_PROPERTY fails closed.
    let mut bad_align = a64_elf.clone();
    bad_align[64 + 56 + 48..64 + 56 + 56].copy_from_slice(&4u64.to_le_bytes());
    let err = Elf64::parse(&bad_align).unwrap().parse_gnu_properties().unwrap_err();
    assert!(err.contains("p_align"));

    let mut writable_load = a64_elf;
    writable_load[64 + 4..64 + 8].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
    let err = Elf64::parse(&writable_load).unwrap().parse_gnu_properties().unwrap_err();
    assert!(err.contains("non-RO"));

    // `.stack_sizes` multi-byte ULEB128 (128) plus truncated/overflow errors.
    let ss_ok = [&0x1000u64.to_le_bytes()[..], &[0x80, 0x01]].concat();
    let ss_elf = build_elf64(
        ET_REL,
        EM_X86_64,
        &[],
        &[(".stack_sizes", SHT_PROGBITS, 0, 0, &ss_ok, 0, 0, 0)],
    );
    let entries = Elf64::parse(&ss_elf).unwrap().parse_stack_sizes().unwrap().unwrap();
    assert_eq!(entries.len(), 1);
    assert_eq!(entries[0].stack_bytes, 128);

    let ss_trunc = build_elf64(
        ET_REL,
        EM_X86_64,
        &[],
        &[(".stack_sizes", SHT_PROGBITS, 0, 0, &[1, 2, 3], 0, 0, 0)],
    );
    let err = Elf64::parse(&ss_trunc).unwrap().parse_stack_sizes().unwrap_err();
    assert!(err.contains("truncated"));

    let ss_over = [&0x1000u64.to_le_bytes()[..], &[0x80; 9], &[0x02]].concat();
    let ss_over_elf = build_elf64(
        ET_REL,
        EM_X86_64,
        &[],
        &[(".stack_sizes", SHT_PROGBITS, 0, 0, &ss_over, 0, 0, 0)],
    );
    let err = Elf64::parse(&ss_over_elf).unwrap().parse_stack_sizes().unwrap_err();
    assert!(err.contains("ULEB128 overflow"));
}

#[test]
fn audit_elf_manifest_arch_and_type_gate_edges() {
    let linked_x86 = build_elf64(ET_EXEC, EM_X86_64, &[], &[]);
    let rel_x86 = build_elf64(ET_REL, EM_X86_64, &[], &[]);
    let rel_a64 = build_elf64(ET_REL, EM_AARCH64, &[], &[]);
    let cfg = AuditConfig::default();

    let empty_manifest = Manifest { schema_version: SCHEMA_VERSION, symbols: vec![] };
    assert!(audit_elf(&rel_x86, &[], &empty_manifest, &cfg)
        .unwrap_err()
        .contains("linked input is ET_REL"));
    assert!(audit_elf(
        &linked_x86,
        &[ObjectInput { label: "exec.o".into(), bytes: &linked_x86 }],
        &empty_manifest,
        &cfg,
    )
    .unwrap_err()
    .contains("expected ET_REL"));

    let bad_ver = Manifest {
        schema_version: 99,
        symbols: vec![ManifestSymbol { name: "ok".into(), object: None, allow_syscalls: false }],
    };
    let ver_report = audit_elf(&linked_x86, &[], &bad_ver, &cfg).unwrap();
    assert!(ver_report
        .findings
        .iter()
        .any(|f| f.code == "MANIFEST_INVALID" && f.message.contains("schema_version")));

    let bad_manifest = Manifest {
        schema_version: SCHEMA_VERSION,
        symbols: vec![
            ManifestSymbol { name: String::new(), object: None, allow_syscalls: false },
            ManifestSymbol { name: "dup".into(), object: None, allow_syscalls: false },
            ManifestSymbol { name: "dup".into(), object: None, allow_syscalls: false },
        ],
    };
    let report = audit_elf(
        &linked_x86,
        &[ObjectInput { label: "a64.o".into(), bytes: &rel_a64 }],
        &bad_manifest,
        &cfg,
    )
    .unwrap();
    assert!(!report.passed());
    let has_invalid = |msg: &str| {
        report.findings.iter().any(|f| f.code == "MANIFEST_INVALID" && f.message.contains(msg))
    };
    assert!(has_invalid("empty symbol name"));
    assert!(has_invalid("duplicate verified symbol `dup`"));
    assert!(report.findings.iter().any(|f| f.code == "OBJECT_ARCH_MISMATCH"));
    let rendered = format_human_report(&report);
    assert!(rendered.contains("OBJECT_ARCH_MISMATCH"));
    assert!(rendered.contains("arch aarch64 does not match linked ELF arch x86-64"));
}
