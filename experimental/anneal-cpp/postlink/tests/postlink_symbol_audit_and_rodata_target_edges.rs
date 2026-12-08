// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `anneal_postlink::audit_elf`: object filtering,
//! section/binding/`.dynsym`/ICF checks, and x86/AArch64 `.rodata` targets.

use anneal_postlink::{
    audit_elf,
    elf::{
        EM_AARCH64, EM_X86_64, ET_DYN, ET_REL, PF_R, PF_W, PF_X, PT_LOAD,
        R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_PREL_PG_HI21, R_X86_64_PC32, SHF_ALLOC,
        SHF_COMPRESSED, SHF_EXECINSTR, SHF_MERGE, SHF_STRINGS, SHF_WRITE, SHN_UNDEF, SHT_DYNSYM,
        SHT_PROGBITS, SHT_RELA, SHT_STRTAB, SHT_SYMTAB, STB_LOCAL, STT_FUNC, STT_GNU_IFUNC,
        STT_SECTION, STV_HIDDEN, STV_INTERNAL,
    },
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const STB_GLOBAL: u8 = 1;
const STT_OBJECT: u8 = 1;
const SHT_NOBITS: u32 = 8;

type ExtraSec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type PhdrSpec = (u32, u32, u64, u64, u64, u64, u64);
type SymSpec = (&'static str, u8, u8, u8, u16, u64, u64);

fn sym_global(name: &'static str, sym_type: u8, shndx: u16, value: u64, size: u64) -> SymSpec {
    (name, STB_GLOBAL, sym_type, 0, shndx, value, size)
}

fn sym_vis(name: &'static str, other: u8, shndx: u16, value: u64, size: u64) -> SymSpec {
    (name, STB_GLOBAL, STT_FUNC, other, shndx, value, size)
}

fn push_u32(out: &mut Vec<u8>, words: &[u32]) {
    words.iter().for_each(|word| out.extend_from_slice(&word.to_le_bytes()));
}

fn push_u64(out: &mut Vec<u8>, words: &[u64]) {
    words.iter().for_each(|word| out.extend_from_slice(&word.to_le_bytes()));
}

fn encode_symtab(syms: &[SymSpec]) -> (Vec<u8>, Vec<u8>) {
    let mut strings = vec![0u8];
    let mut table = vec![0u8; 24];
    for &(name, bind, sym_type, other, shndx, value, size) in syms {
        let off = if name.is_empty() { 0 } else { strings.len() as u32 };
        if !name.is_empty() {
            strings.extend(name.as_bytes().iter().copied().chain(std::iter::once(0)));
        }
        push_u32(&mut table, &[off]);
        table.extend_from_slice(&[(bind << 4) | (sym_type & 0x0f), other]);
        table.extend_from_slice(&shndx.to_le_bytes());
        push_u64(&mut table, &[value, size]);
    }
    (table, strings)
}

fn encode_rela(rows: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(rows.len() * 24);
    for &(off, sym_idx, rtype, addend) in rows {
        push_u64(&mut out, &[off, (u64::from(sym_idx) << 32) | u64::from(rtype), addend as u64]);
    }
    out
}

fn build_elf(
    arch_type: (u16, u16),
    phdrs: &[PhdrSpec],
    text: Vec<u8>,
    syms: &[SymSpec],
    extra: Vec<ExtraSec>,
    patch_ph: &[(usize, usize)],
) -> Vec<u8> {
    let text_vaddr = phdrs.first().map_or(0, |first| first.3);
    let encoded_syms = encode_symtab(syms);
    let first_global = 1 + syms.iter().take_while(|item| item.1 == STB_LOCAL).count() as u32;
    let mut sections = vec![
        (".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, text_vaddr, 0, 0, 0, text),
        (".symtab", SHT_SYMTAB, 0, 0, 3, first_global, 24, encoded_syms.0),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, encoded_syms.1),
    ];
    sections.extend(extra);
    sections.push((".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 0, Vec::new()));
    let mut shstrtab = vec![0u8];
    let mut name_offs = Vec::with_capacity(sections.len());
    for sec in &sections {
        name_offs.push(shstrtab.len() as u32);
        shstrtab.extend_from_slice(sec.0.as_bytes());
        shstrtab.push(0);
    }
    let shstrndx = sections.len() as u16;
    sections[shstrndx as usize - 1].7 = shstrtab;
    let phoff = if phdrs.is_empty() { 0u64 } else { 64 };
    let mut bytes = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    bytes.extend([arch_type.1, arch_type.0].into_iter().flat_map(u16::to_le_bytes));
    push_u32(&mut bytes, &[1]);
    let shoff_pos = bytes.len() + 16;
    push_u64(&mut bytes, &[0, phoff, 0]);
    push_u32(&mut bytes, &[0]);
    let hdr_u16 = [64u16, 56, phdrs.len() as u16, 64, shstrndx + 1, shstrndx];
    bytes.extend(hdr_u16.into_iter().flat_map(u16::to_le_bytes));
    let ph_start = bytes.len();
    for &(ptype, pflags, file_off, vaddr, filesz, memsz, align) in phdrs {
        push_u32(&mut bytes, &[ptype, pflags]);
        push_u64(&mut bytes, &[file_off, vaddr, vaddr, filesz, memsz, align]);
    }
    bytes.resize(bytes.len().max(0x1000 + (text_vaddr as usize & 0xfff)), 0);
    let mut offsets = Vec::with_capacity(sections.len());
    for (idx, sec) in sections.iter().enumerate() {
        if patch_ph.iter().any(|&(_, target_idx)| target_idx == idx) {
            bytes.resize((bytes.len() + 0xfff) & !0xfff, 0);
        }
        offsets.push((bytes.len() as u64, sec.7.len() as u64));
        if sec.1 != SHT_NOBITS {
            bytes.extend_from_slice(&sec.7);
        }
    }
    for &(ph_idx, sec_idx) in patch_ph {
        let base = ph_start + ph_idx * 56;
        bytes[base + 8..base + 16].copy_from_slice(&offsets[sec_idx].0.to_le_bytes());
    }
    let shoff = bytes.len() as u64;
    bytes[shoff_pos..shoff_pos + 8].copy_from_slice(&shoff.to_le_bytes());
    bytes.resize(bytes.len() + 64, 0);
    for (idx, sec) in sections.iter().enumerate() {
        push_u32(&mut bytes, &[name_offs[idx], sec.1]);
        push_u64(&mut bytes, &[sec.2, sec.3, offsets[idx].0, offsets[idx].1]);
        push_u32(&mut bytes, &[sec.4, sec.5]);
        push_u64(&mut bytes, &[1, sec.6]);
    }
    bytes
}

fn rel_elf(arch: u16, text: &[u8], syms: &[SymSpec], extra: Vec<ExtraSec>) -> Vec<u8> {
    build_elf((arch, ET_REL), &[], text.to_vec(), syms, extra, &[])
}

fn dyn_text_elf(pflags: u32, syms: &[SymSpec], extra: Vec<ExtraSec>, text: &[u8]) -> Vec<u8> {
    let phdrs = [(PT_LOAD, pflags, 0x1000, 0x1000, 0x40, 0x40, 0x1000)];
    build_elf((EM_X86_64, ET_DYN), &phdrs, text.to_vec(), syms, extra, &[])
}

fn dyn_ro_elf_at(arch: u16, text_va: u64, text: &[u8], syms: &[SymSpec], ro: &[u8]) -> Vec<u8> {
    let ro_sz = ro.len().max(0x40) as u64;
    let text_off = 0x1000 + (text_va & 0xfff);
    let text_sz = text.len() as u64;
    let phdrs = [
        (PT_LOAD, PF_R | PF_X, text_off, text_va, text_sz, text_sz, 0x1000),
        (PT_LOAD, PF_R, 0, 0x2000, ro_sz, ro_sz, 0x1000),
    ];
    let ro_sec = (".rodata", SHT_PROGBITS, SHF_ALLOC, 0x2000, 0, 0, 0, ro.to_vec());
    build_elf((arch, ET_DYN), &phdrs, text.to_vec(), syms, vec![ro_sec], &[(1, 3)])
}

fn audit_with(
    linked: &[u8],
    objects: Vec<(&str, Vec<u8>)>,
    names: &[(&str, Option<&str>)],
) -> AuditReport {
    let inputs: Vec<ObjectInput<'_>> = objects
        .iter()
        .map(|(label, bytes)| ObjectInput { label: (*label).into(), bytes })
        .collect();
    let symbols = names
        .iter()
        .map(|&(name, object)| ManifestSymbol {
            name: name.into(),
            object: object.map(str::to_owned),
            allow_syscalls: false,
        })
        .collect();
    let cfg = AuditConfig { allow_missing_gnu_stack: true, ..AuditConfig::default() };
    audit_elf(linked, &inputs, &Manifest { schema_version: SCHEMA_VERSION, symbols }, &cfg)
        .expect("audit_elf ok")
}

fn assert_finding(report: &AuditReport, code: &str, needle: &str) {
    let matched = report
        .findings
        .iter()
        .any(|finding| finding.code == code && finding.message.contains(needle));
    assert!(matched, "expected {code} containing {needle:?}; got {:#?}", report.findings);
}

#[test]
fn object_filter_ambiguity_and_section_validation_edges() {
    let code = [0xc3u8; 16];
    let rx = PF_R | PF_X;
    let linked = dyn_text_elf(rx, &[sym_global("foo", STT_FUNC, 1, 0x1000, 16)], vec![], &code);
    let obj_foo = rel_elf(EM_X86_64, &code, &[sym_global("foo", STT_FUNC, 1, 0, 16)], vec![]);

    // Filtered basename match/miss; duplicate defs are ambiguous.
    let base_ok =
        audit_with(&linked, vec![("dir/unit.o", obj_foo.clone())], &[("foo", Some("unit.o"))]);
    assert!(base_ok.passed(), "expected basename filter pass; got {:#?}", base_ok.findings);
    let miss_rep =
        audit_with(&linked, vec![("other.o", obj_foo.clone())], &[("foo", Some("want.o"))]);
    assert_finding(&miss_rep, "SYMBOL_MISSING_IN_OBJECT", "not defined in pre-link");
    let ambig =
        audit_with(&linked, vec![("a.o", obj_foo.clone()), ("b.o", obj_foo)], &[("foo", None)]);
    assert_finding(&ambig, "SYMBOL_AMBIGUOUS_IN_OBJECT", "matched 2 pre-link definitions");

    let check_obj = |syms: &[SymSpec], extra: Vec<ExtraSec>, needle: &str| {
        let obj = rel_elf(EM_X86_64, &code, syms, extra);
        let rep = audit_with(&linked, vec![("u.o", obj)], &[("foo", None)]);
        assert_finding(&rep, "SYMBOL_INVALID_IN_OBJECT", needle);
    };
    for (sym, needle) in [
        (sym_global("foo", STT_FUNC, 99, 0, 16), "out-of-bounds section 99"),
        (sym_global("foo", STT_FUNC, 1, 0, 0), "non-empty non-IFUNC"),
        (sym_global("foo", STT_GNU_IFUNC, 1, 0, 16), "non-empty non-IFUNC"),
        (sym_global("foo", STT_FUNC, 1, 8, 16), "exceeds `.text`"),
    ] {
        check_obj(&[sym], vec![], needle);
    }
    for (sec_type, sec_flags) in [
        (SHT_NOBITS, SHF_ALLOC | SHF_EXECINSTR),
        (SHT_PROGBITS, SHF_ALLOC),
        (SHT_PROGBITS, SHF_EXECINSTR),
        (SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR | SHF_WRITE),
        (SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR | SHF_COMPRESSED),
    ] {
        let extra = vec![(".alt_text", sec_type, sec_flags, 0, 0, 0, 0, code.to_vec())];
        check_obj(&[sym_global("foo", STT_FUNC, 4, 0, 16)], extra, "RX");
    }
}

#[test]
fn linked_sym_dynsym_icf_and_overflow_edges() {
    let code = [0xc3u8; 32];
    let rx = PF_R | PF_X;
    let obj_exp = rel_elf(EM_X86_64, &code, &[sym_global("foo", STT_FUNC, 1, 0, 16)], vec![]);

    let loc_foo = ("foo", STB_LOCAL, STT_FUNC, 0, 1, 0x1000, 16);
    let ifunc_foo = sym_global("foo", STT_GNU_IFUNC, 1, 0x1000, 16);
    for (pflags, linked_sym, expect_code, needle) in [
        (rx, loc_foo, "SYMBOL_MISSING_IN_LINKED", "expected 1"),
        (rx, ifunc_foo, "SYMBOL_IFUNC_FORBIDDEN", "STT_GNU_IFUNC"),
        (rx, sym_global("foo", STT_FUNC, 1, 0x1000, 8), "SYMBOL_SIZE_MISMATCH", "linked size 8"),
        (rx, sym_global("foo", STT_FUNC, 1, 0x1000, 24), "SYMBOL_SIZE_MISMATCH", "linked size 24"),
        (rx, sym_global("foo", STT_FUNC, 1, u64::MAX - 4, 16), "SYMBOL_NOT_RX", "overflows u64"),
        (rx | PF_W, sym_global("foo", STT_FUNC, 1, 0x1000, 16), "SYMBOL_NOT_RX", "non-RX flags"),
    ] {
        let linked = dyn_text_elf(pflags, &[linked_sym], vec![], &code);
        let rep = audit_with(&linked, vec![("u.o", obj_exp.clone())], &[("foo", None)]);
        assert_finding(&rep, expect_code, needle);
    }

    let check_dyn = |vis: u8, dyn_syms: &[SymSpec], expect_code: &str, needle: &str| {
        let obj = rel_elf(EM_X86_64, &code, &[sym_vis("foo", vis, 1, 0, 16)], vec![]);
        let dyn_pair = encode_symtab(dyn_syms);
        let extra = vec![
            (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2000, 5, 1, 24, dyn_pair.0),
            (".dynstr", SHT_STRTAB, SHF_ALLOC, 0x2100, 0, 0, 0, dyn_pair.1),
        ];
        let linked = dyn_text_elf(rx, &[sym_vis("foo", vis, 1, 0x1000, 16)], extra, &code);
        let rep = audit_with(&linked, vec![("u.o", obj)], &[("foo", None)]);
        assert_finding(&rep, expect_code, needle);
    };
    let dyn_func = sym_global("foo", STT_FUNC, 1, 0x1000, 16);
    let dyn_ifunc = sym_global("foo", STT_GNU_IFUNC, 1, 0x1000, 16);
    let dyn_undef = sym_global("foo", STT_FUNC, SHN_UNDEF as u16, 0x1000, 16);
    let dyn_shift = sym_global("foo", STT_FUNC, 1, 0x1004, 16);
    let dyn_small = sym_global("foo", STT_FUNC, 1, 0x1000, 8);
    let dyn_large = sym_global("foo", STT_FUNC, 1, 0x1000, 24);
    for (vis, dyn_syms, expect_code, needle) in [
        (STV_HIDDEN, &[dyn_ifunc][..], "SYMBOL_IFUNC_FORBIDDEN", "hidden/internal"),
        (STV_INTERNAL, &[dyn_func][..], "DYNSYM_MISMATCH", "must not appear"),
        (0, &[dyn_func, dyn_func][..], "DYNSYM_MISMATCH", "2 duplicate entries"),
        (0, &[dyn_ifunc][..], "SYMBOL_IFUNC_FORBIDDEN", "dynamic symbol `foo` is STT_GNU_IFUNC"),
        (0, &[dyn_undef][..], "DYNSYM_MISMATCH", "defined=false"),
        (0, &[dyn_shift][..], "DYNSYM_MISMATCH", "disagrees with audited"),
        (0, &[dyn_small][..], "DYNSYM_MISMATCH", "size=8"),
        (0, &[dyn_large][..], "DYNSYM_MISMATCH", "size=24"),
    ] {
        check_dyn(vis, dyn_syms, expect_code, needle);
    }

    // Verified-to-verified `--icf` overlap between two manifest functions.
    let two = [sym_global("alpha", STT_FUNC, 1, 0, 16), sym_global("beta", STT_FUNC, 1, 16, 16)];
    let over =
        [sym_global("alpha", STT_FUNC, 1, 0x1000, 16), sym_global("beta", STT_FUNC, 1, 0x1008, 16)];
    let icf_bin = dyn_text_elf(rx, &over, vec![], &code);
    let u_two = vec![("u.o", rel_elf(EM_X86_64, &code, &two, vec![]))];
    let icf_rep = audit_with(&icf_bin, u_two, &[("alpha", None), ("beta", None)]);
    assert_finding(&icf_rep, "ICF_ALIASING", "aliases verified symbol `alpha`");
}

#[test]
fn x86_rodata_target_section_merge_and_named_edges() {
    let ro_bytes = b"hi\0\0\0\0\0\0";
    let lea_stub = [0x48u8, 0x8d, 0x05, 0x00, 0x00, 0x00, 0x00, 0xc3];
    let nop_stub = [0x90u8; 8];
    let mut linked_lea = lea_stub;
    linked_lea[3..7].copy_from_slice(&0x0ff9i32.to_le_bytes());
    let mut linked_nop_bytes = nop_stub;
    linked_nop_bytes[3..7].copy_from_slice(&0x0ff9i32.to_le_bytes());
    let fn_sym = [sym_global("fn_x", STT_FUNC, 1, 0x1000, 8)];
    let linked_ok = dyn_ro_elf_at(EM_X86_64, 0x1000, &linked_lea, &fn_sym, ro_bytes);
    let linked_nop = dyn_ro_elf_at(EM_X86_64, 0x1000, &linked_nop_bytes, &fn_sym, ro_bytes);
    let merge_flags = SHF_ALLOC | SHF_MERGE | SHF_STRINGS;

    let run_x86 = |linked: &[u8], text: &[u8], flags: u64, ro_sym: SymSpec, addend: i64| {
        let extra = vec![
            (".rodata", SHT_PROGBITS, flags, 0, 0, 0, 1, ro_bytes.to_vec()),
            (".rela.text", SHT_RELA, 0, 0, 2, 1, 24, encode_rela(&[(3, 1, R_X86_64_PC32, addend)])),
        ];
        let undef_fn = sym_global("fn_x", STT_FUNC, SHN_UNDEF as u16, 0, 0);
        let syms = [ro_sym, undef_fn, sym_global("fn_x", STT_FUNC, 1, 0, 8)];
        audit_with(linked, vec![("u.o", rel_elf(EM_X86_64, text, &syms, extra))], &[("fn_x", None)])
    };

    let sec_sym = ("", STB_LOCAL, STT_SECTION, 0, 4, 0, 0);
    let named_sym = ("RO", STB_LOCAL, STT_OBJECT, 0, 4, 0, 8);
    for (flags, ro_sym) in [(merge_flags, sec_sym), (SHF_ALLOC, named_sym)] {
        let rep = run_x86(&linked_ok, &lea_stub, flags, ro_sym, -4);
        assert!(rep.passed(), "expected .rodata pass; got {:#?}", rep.findings);
    }

    let hi_va = (i64::MAX as u64) + 0x1001;
    let max_fn = [sym_global("fn_x", STT_FUNC, 1, hi_va, 8)];
    let linked_max = dyn_ro_elf_at(EM_X86_64, hi_va, &linked_lea, &max_fn, ro_bytes);
    // Merged VA overflow (`patch_va + disp32 - pc_bias > u64::MAX`).
    let top_va = u64::MAX - 8;
    let mut linked_top = lea_stub;
    linked_top[3..7].copy_from_slice(&4i32.to_le_bytes());
    let top_fn = [sym_global("fn_x", STT_FUNC, 1, top_va, 8)];
    let linked_under = dyn_ro_elf_at(EM_X86_64, top_va, &linked_top, &top_fn, ro_bytes);
    let comp_flags = SHF_ALLOC | SHF_COMPRESSED;
    for (linked, text, flags, ro_sym, addend, expect_code, needle) in [
        (&linked_nop, &nop_stub, merge_flags, sec_sym, -4, "RODATA_UNRESOLVABLE", "decode"),
        (&linked_nop, &nop_stub, SHF_ALLOC, sec_sym, -4, "X86_DISP32_MISMATCH", "decode"),
        (&linked_ok, &lea_stub, comp_flags, sec_sym, -4, "RODATA_UNRESOLVABLE", "cannot read"),
        (&linked_max, &lea_stub, SHF_ALLOC, sec_sym, i64::MAX, "X86_DISP32_MISMATCH", "overflow"),
        (&linked_max, &lea_stub, SHF_ALLOC, named_sym, i64::MAX, "X86_DISP32_MISMATCH", "overflow"),
        (&linked_ok, &lea_stub, SHF_ALLOC, sec_sym, 92, "X86_DISP32_MISMATCH", "out of bounds"),
        (&linked_ok, &lea_stub, merge_flags, sec_sym, -6, "RODATA_UNRESOLVABLE", "is invalid"),
        (&linked_under, &lea_stub, merge_flags, sec_sym, 0, "RODATA_UNRESOLVABLE", "underflow"),
    ] {
        assert_finding(&run_x86(linked, text, flags, ro_sym, addend), expect_code, needle);
    }
}

#[test]
fn aarch64_rodata_target_section_merge_and_underflow_edges() {
    let ro_bytes = b"ab\0\0\0\0\0\0";
    let mut a64_code = Vec::new();
    push_u32(&mut a64_code, &[0x9000_0000, 0x9100_0000, 0xd65f_03c0]);
    let fn_sym = [sym_global("fn_a", STT_FUNC, 1, 0x1000, 12)];
    let linked = dyn_ro_elf_at(EM_AARCH64, 0x1000, &a64_code, &fn_sym, ro_bytes);
    let merge_flags = SHF_ALLOC | SHF_MERGE | SHF_STRINGS;

    let run_a64 = |linked_in: &[u8], flags: u64, ro_sym: SymSpec, addend: i64, ro: &[u8]| {
        let relas =
            [(0, 1, R_AARCH64_ADR_PREL_PG_HI21, addend), (4, 1, R_AARCH64_ADD_ABS_LO12_NC, addend)];
        let extra = vec![
            (".rodata", SHT_PROGBITS, flags, 0, 0, 0, 1, ro.to_vec()),
            (".rela.text", SHT_RELA, 0, 0, 2, 1, 24, encode_rela(&relas)),
        ];
        let obj_syms = [ro_sym, sym_global("fn_a", STT_FUNC, 1, 0, 12)];
        let obj = rel_elf(EM_AARCH64, &a64_code, &obj_syms, extra);
        audit_with(linked_in, vec![("u.o", obj)], &[("fn_a", None)])
    };

    let sec_sym = ("", STB_LOCAL, STT_SECTION, 0, 4, 0, 0);
    let named_sym = ("RO_SYM", STB_LOCAL, STT_OBJECT, 0, 4, 0, 8);
    let big_ro = [0x11u8; 0x200];
    let mut a64_zero = Vec::new();
    push_u32(&mut a64_zero, &[0xf0ff_ffe0, 0x9100_0000, 0xd65f_03c0]);
    let linked_zero = dyn_ro_elf_at(EM_AARCH64, 0x1000, &a64_zero, &fn_sym, &big_ro);
    let comp_flags = SHF_ALLOC | SHF_COMPRESSED;

    // Non-merge bounds, compressed, merge negative/OOB, and VA underflow.
    for (linked_in, flags, ro_sym, addend, ro, expect_code, needle) in [
        (&linked, comp_flags, sec_sym, 0, &ro_bytes[..], "RODATA_UNRESOLVABLE", "cannot read"),
        (&linked, SHF_ALLOC, sec_sym, 64, ro_bytes, "AARCH64_RELOC_TARGET_MISMATCH", "bounds"),
        (&linked, merge_flags, sec_sym, -1, ro_bytes, "RODATA_UNRESOLVABLE", "negative"),
        (&linked, merge_flags, sec_sym, 64, ro_bytes, "RODATA_UNRESOLVABLE", "cannot slice"),
        (&linked_zero, SHF_ALLOC, sec_sym, 0x100, &big_ro, "RODATA_UNRESOLVABLE", "base VA under"),
        (&linked_zero, SHF_ALLOC, named_sym, 0x100, &big_ro, "RODATA_UNRESOLVABLE", "VA underflow"),
    ] {
        assert_finding(&run_a64(linked_in, flags, ro_sym, addend, ro), expect_code, needle);
    }
}
