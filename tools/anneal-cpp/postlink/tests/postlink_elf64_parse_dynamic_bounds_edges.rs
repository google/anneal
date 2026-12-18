// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge and fail-closed bounds tests for `anneal_postlink::elf`: ELF64
//! headers, `PT_GNU_PROPERTY`, `.stack_sizes`/ULEB128, `PT_DYNAMIC`, and
//! `ET_REL` tables.

#![forbid(unsafe_code)]

use anneal_postlink::elf::{
    Elf64, EM_X86_64, ET_DYN, ET_REL, GNU_PROPERTY_AARCH64_FEATURE_1_AND,
    GNU_PROPERTY_AARCH64_FEATURE_1_BTI, GNU_PROPERTY_X86_FEATURE_1_AND,
    GNU_PROPERTY_X86_FEATURE_1_IBT, NT_GNU_PROPERTY_TYPE_0, PF_R, PF_W, PT_DYNAMIC,
    PT_GNU_PROPERTY, PT_LOAD, R_X86_64_COPY, R_X86_64_GLOB_DAT, R_X86_64_JUMP_SLOT, SHF_ALLOC,
    SHF_COMPRESSED, SHN_XINDEX, SHT_DYNSYM, SHT_NOTE, SHT_PROGBITS, SHT_RELA, SHT_STRTAB,
    SHT_SYMTAB, SHT_SYMTAB_SHNDX, STT_FUNC,
};

const EHDR_SIZE: usize = 64;
const PHDR_SIZE: usize = 56;
const SHDR_SIZE: usize = 64;
const DT_BIND_NOW: u64 = 24;

struct SecSpan {
    idx: u32,
    off: u64,
    sz: u64,
}

fn patch(base: &[u8], edits: &[(usize, &[u8])]) -> Vec<u8> {
    let mut out = base.to_vec();
    for &(off, bytes) in edits {
        out[off..off + bytes.len()].copy_from_slice(bytes);
    }
    out
}
fn pad8(buf: &mut Vec<u8>) {
    while !buf.len().is_multiple_of(8) {
        buf.push(0);
    }
}
fn push_u32s(buf: &mut Vec<u8>, vals: &[u32]) {
    vals.iter().for_each(|v| buf.extend_from_slice(&v.to_le_bytes()));
}
fn push_u64s(buf: &mut Vec<u8>, vals: &[u64]) {
    vals.iter().for_each(|v| buf.extend_from_slice(&v.to_le_bytes()));
}
fn two_syms(shndx: u16, val: u64, size: u64) -> Vec<u8> {
    let mut out = vec![0u8; 24];
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&[(1 << 4) | STT_FUNC, 0]);
    out.extend_from_slice(&shndx.to_le_bytes());
    push_u64s(&mut out, &[val, size]);
    out
}
fn rela_bytes(r_offset: u64, r_sym: u32, r_type: u32) -> Vec<u8> {
    let mut out = Vec::with_capacity(24);
    push_u64s(&mut out, &[r_offset, (u64::from(r_sym) << 32) | u64::from(r_type), 0]);
    out
}
fn err_sub<T: core::fmt::Debug>(res: Result<T, String>, needle: &str) {
    let msg = res.unwrap_err();
    assert!(msg.contains(needle), "expected {needle:?} in {msg:?}");
}

#[derive(Clone)]
struct ImageBuilder {
    e_type: u16,
    buf: Vec<u8>,
    shstrtab: Vec<u8>,
    shdr_bytes: Vec<u8>,
    phdr_bytes: Vec<u8>,
    shoff: usize,
}
impl ImageBuilder {
    fn new(e_type: u16) -> Self {
        let mut buf = vec![0u8; 0x200];
        buf[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
        buf[16..24].copy_from_slice(
            &[e_type.to_le_bytes(), EM_X86_64.to_le_bytes(), [1, 0], [0, 0]].concat(),
        );
        let szs = [EHDR_SIZE as u16, PHDR_SIZE as u16, 0, SHDR_SIZE as u16].map(u16::to_le_bytes);
        buf[52..60].copy_from_slice(&szs.concat());
        Self {
            e_type,
            buf,
            shstrtab: vec![0],
            shdr_bytes: vec![0u8; SHDR_SIZE],
            phdr_bytes: Vec::new(),
            shoff: 0,
        }
    }
    fn append(&mut self, data: &[u8]) -> (u64, u64) {
        pad8(&mut self.buf);
        let off = self.buf.len() as u64;
        self.buf.extend_from_slice(data);
        (off, data.len() as u64)
    }
    fn add_phdr(&mut self, p_type: u32, p_flags: u32, off: u64, sz: u64, align: u64) {
        push_u32s(&mut self.phdr_bytes, &[p_type, p_flags]);
        push_u64s(&mut self.phdr_bytes, &[off, off, off, sz, sz, align]);
    }
    fn add_sec_ex(
        &mut self,
        name: &str,
        kind: u32,
        flags: u64,
        data: &[u8],
        meta: [u64; 3],
    ) -> SecSpan {
        let idx = (self.shdr_bytes.len() / SHDR_SIZE) as u32;
        let name_off = self.shstrtab.len() as u32;
        self.shstrtab.extend_from_slice(name.as_bytes());
        self.shstrtab.push(0);
        let (off, sz) = self.append(data);
        let addr = if (flags & SHF_ALLOC) != 0 { off } else { 0 };
        push_u32s(&mut self.shdr_bytes, &[name_off, kind]);
        push_u64s(&mut self.shdr_bytes, &[flags, addr, off, sz]);
        push_u32s(&mut self.shdr_bytes, &[meta[0] as u32, meta[1] as u32]);
        push_u64s(&mut self.shdr_bytes, &[8, meta[2]]);
        SecSpan { idx, off, sz }
    }
    fn add_sec(&mut self, name: &str, kind: u32, flags: u64, data: &[u8]) -> SecSpan {
        self.add_sec_ex(name, kind, flags, data, [0, 0, 0])
    }
    fn finish(mut self, map_ro_load: bool) -> Self {
        let mapped_end = self.buf.len() as u64;
        let str_idx = (self.shdr_bytes.len() / SHDR_SIZE) as u16;
        let shstr_data = [self.shstrtab.as_slice(), b".shstrtab\0"].concat();
        self.add_sec(".shstrtab", SHT_STRTAB, 0, &shstr_data);
        pad8(&mut self.buf);
        self.shoff = self.buf.len();
        self.buf.extend_from_slice(&self.shdr_bytes);
        if map_ro_load && self.e_type == ET_DYN {
            let mut ro = Vec::new();
            push_u32s(&mut ro, &[PT_LOAD, PF_R]);
            push_u64s(&mut ro, &[0, 0, 0, mapped_end, mapped_end, 0x1000]);
            ro.extend_from_slice(&self.phdr_bytes);
            self.phdr_bytes = ro;
        }
        let phnum = self.phdr_bytes.len() / PHDR_SIZE;
        let phoff = if phnum == 0 { 0 } else { EHDR_SIZE };
        assert!(phoff + self.phdr_bytes.len() <= 0x200);
        self.buf[phoff..phoff + self.phdr_bytes.len()].copy_from_slice(&self.phdr_bytes);
        self.buf[32..48]
            .copy_from_slice(&[phoff as u64, self.shoff as u64].map(u64::to_le_bytes).concat());
        let shnum = (self.shdr_bytes.len() / SHDR_SIZE) as u16;
        self.buf[56..64].copy_from_slice(
            &[phnum as u16, SHDR_SIZE as u16, shnum, str_idx].map(u16::to_le_bytes).concat(),
        );
        self
    }
    fn shdr(&self, idx: usize) -> usize {
        self.shoff + idx * SHDR_SIZE
    }
}

fn build_note(pr_entries: &[(u32, &[u8])]) -> Vec<u8> {
    let mut desc = Vec::new();
    for &(pr_type, data) in pr_entries {
        push_u32s(&mut desc, &[pr_type, data.len() as u32]);
        desc.extend_from_slice(data);
        pad8(&mut desc);
    }
    let mut note = Vec::new();
    push_u32s(&mut note, &[4, desc.len() as u32, NT_GNU_PROPERTY_TYPE_0]);
    note.extend_from_slice(b"GNU\0");
    pad8(&mut note);
    note.extend_from_slice(&desc);
    pad8(&mut note);
    note
}

#[test]
fn header_and_shstrtab_bounds_edges() {
    let mut b = ImageBuilder::new(ET_DYN);
    b.add_sec(".text", SHT_PROGBITS, SHF_ALLOC, &[0xc3]);
    let img = b.finish(true);
    let shstr_idx = (img.shdr_bytes.len() / SHDR_SIZE) - 1;
    assert_eq!(Elf64::parse(&img.buf).unwrap().shdrs[shstr_idx].name, ".shstrtab");

    for (phnum, shnum) in [(0u16, 1u16), (0xffff, 0)] {
        let raw = patch(
            &img.buf,
            &[(40, &[0u8; 8]), (56, &phnum.to_le_bytes()), (60, &shnum.to_le_bytes())],
        );
        err_sub(Elf64::parse(&raw), "section headers required");
    }
    let ext_v = (u64::from(u32::MAX) + 1).to_le_bytes();
    let ovf_raw = patch(&img.buf, &[(60, &0u16.to_le_bytes()), (img.shdr(0) + 32, &ext_v)]);
    err_sub(Elf64::parse(&ovf_raw), "extended e_shnum exceeds u32");

    let sh_off = img.shdr(shstr_idx);
    for (off, bytes, needle) in [
        (54, 55u16.to_le_bytes().as_slice(), "unexpected e_phentsize 55"),
        (58, &63u16.to_le_bytes(), "unexpected e_shentsize 63"),
        (62, &99u16.to_le_bytes(), "out of bounds"),
        (sh_off + 4, &SHT_PROGBITS.to_le_bytes(), "is not SHT_STRTAB"),
        (sh_off + 8, &SHF_COMPRESSED.to_le_bytes(), ".shstrtab is compressed"),
    ] {
        err_sub(Elf64::parse(&patch(&img.buf, &[(off, bytes)])), needle);
    }
}

#[test]
fn gnu_property_phdr_and_notes_bounds_edges() {
    let ibt = GNU_PROPERTY_X86_FEATURE_1_IBT.to_le_bytes();
    let note_ok = build_note(&[(GNU_PROPERTY_X86_FEATURE_1_AND, &ibt)]);
    let mut b = ImageBuilder::new(ET_DYN);
    let note_s = b.add_sec(".note.gnu.property", SHT_NOTE, SHF_ALLOC, &note_ok);
    let (alt_off, _) = b.append(&vec![0xff; note_ok.len()]);
    b.add_phdr(PT_GNU_PROPERTY, PF_R, note_s.off, note_s.sz, 8);
    let img = b.finish(true);
    let props = Elf64::parse(&img.buf).unwrap().parse_gnu_properties().unwrap();
    assert!(props.present && props.pt_gnu_property_present && props.x86_ibt);

    let alt = alt_off.to_le_bytes();
    let sec_edits = [(img.shdr(1) + 16, alt.as_slice()), (img.shdr(1) + 24, alt.as_slice())];
    for (edits, needle) in [
        (vec![(EHDR_SIZE + 4, (PF_R | PF_W).to_le_bytes().as_slice())], "non-RO flags"),
        (vec![(EHDR_SIZE + PHDR_SIZE + 8, alt.as_slice())], "p_offset bytes conflict"),
        (sec_edits.to_vec(), "payload conflicts"),
    ] {
        err_sub(Elf64::parse(&patch(&img.buf, &edits)).unwrap().parse_gnu_properties(), needle);
    }

    let with_note = |bytes: &[u8]| {
        let mut nb = ImageBuilder::new(ET_DYN);
        let ns = nb.add_sec(".note.gnu.property", SHT_NOTE, SHF_ALLOC, bytes);
        nb.add_phdr(PT_GNU_PROPERTY, PF_R, ns.off, ns.sz, 8);
        Elf64::parse(&nb.finish(true).buf).unwrap().parse_gnu_properties()
    };
    let bti = GNU_PROPERTY_AARCH64_FEATURE_1_BTI.to_le_bytes();
    assert!(
        with_note(&build_note(&[(GNU_PROPERTY_AARCH64_FEATURE_1_AND, &bti)])).unwrap().aarch64_bti
    );

    let x86_and = GNU_PROPERTY_X86_FEATURE_1_AND;
    let dup_note = [note_ok.as_slice(), &note_ok].concat();
    let dup_pr = build_note(&[(x86_and, &ibt), (x86_and, &ibt)]);
    let bad_x86 = build_note(&[(x86_and, &[1; 8])]);
    let bad_arm = build_note(&[(GNU_PROPERTY_AARCH64_FEATURE_1_AND, &[1, 0])]);
    let mut unpad_note = Vec::new();
    push_u32s(&mut unpad_note, &[4, 4, 99]);
    unpad_note.extend_from_slice(b"GNU\0\x01\0\0\0");
    let mut unpad_prop = note_ok;
    unpad_prop.truncate(unpad_prop.len() - 4);
    unpad_prop[4..8].copy_from_slice(&12u32.to_le_bytes());
    for (bytes, needle) in [
        (dup_note, "duplicate NT_GNU_PROPERTY_TYPE_0"),
        (dup_pr, "unsorted or duplicate GNU"),
        (bad_x86, "X86_FEATURE_1_AND"),
        (bad_arm, "AARCH64_FEATURE_1_AND"),
        (unpad_note, "truncated padding after note"),
        (unpad_prop, "truncated padding in GNU"),
    ] {
        err_sub(with_note(&bytes), needle);
    }
}

#[test]
fn stack_sizes_and_uleb128_bounds_edges() {
    let parse_ss = |payload: &[u8]| {
        let mut b = ImageBuilder::new(ET_DYN);
        b.add_sec(".stack_sizes", SHT_PROGBITS, 0, payload);
        Elf64::parse(&b.finish(false).buf).unwrap().parse_stack_sizes()
    };
    let addr = 0x1000u64.to_le_bytes();
    let ok = [addr.as_slice(), &[0x80, 0x01]].concat();
    assert_eq!(parse_ss(&ok).unwrap().unwrap()[0].stack_bytes, 128);
    err_sub(parse_ss(&[1; 7]), "truncated function address");
    err_sub(parse_ss(&[addr.as_slice(), &[0x80; 9], &[0x02]].concat()), "ULEB128 overflow");
    err_sub(parse_ss(&[addr.as_slice(), &[0x80, 0x80]].concat()), "unterminated ULEB128");
}

#[test]
fn dynamic_info_table_symtab_strtab_and_reloc_edges() {
    let dynstr = b"\0foo\0\0\0";
    let dynsym = two_syms(1, 0x1000, 8);
    let mut gnu_hash = Vec::new();
    push_u32s(&mut gnu_hash, &[1, 1, 1, 0, 0, 0, 1, 1]);
    let r_dat = rela_bytes(0x2000, 1, R_X86_64_GLOB_DAT);
    let j_dat = rela_bytes(0x2008, 1, R_X86_64_JUMP_SLOT);
    let lr_dat = 0x2010u64.to_le_bytes();

    let mut b = ImageBuilder::new(ET_DYN);
    let str_s = b.add_sec(".dynstr", SHT_STRTAB, SHF_ALLOC, dynstr);
    let sym_s =
        b.add_sec_ex(".dynsym", SHT_DYNSYM, SHF_ALLOC, &dynsym, [u64::from(str_s.idx), 1, 24]);
    let (alt_str_off, _) = b.append(dynstr);
    let (alt_sym_off, _) = b.append(&dynsym);
    let sym_i = u64::from(sym_s.idx);
    let gh_s = b.add_sec_ex(".gnu.hash", SHT_PROGBITS, SHF_ALLOC, &gnu_hash, [sym_i, 0, 0]);
    let r_s = b.add_sec_ex(".rela.dyn", SHT_RELA, SHF_ALLOC, &r_dat, [sym_i, 0, 24]);
    let j_s = b.add_sec_ex(".rela.plt", SHT_RELA, SHF_ALLOC, &j_dat, [sym_i, 0, 24]);
    let lr_s = b.add_sec_ex(".relr.dyn", SHT_PROGBITS, SHF_ALLOC, &lr_dat, [0, 0, 8]);

    let dyn_tags: [i64; 17] =
        [5, 10, 6, 11, 0x6fff_fef5, 7, 8, 9, 23, 2, 20, 36, 35, 37, 3, 0x6fff_fef7, 0];
    let dyn_vals: [u64; 17] = [
        str_s.off, str_s.sz, sym_s.off, 24, gh_s.off, r_s.off, r_s.sz, 24, j_s.off, j_s.sz, 7,
        lr_s.off, lr_s.sz, 8, 0x2000, 0x2020, 0,
    ];
    let mut dyn_bytes = Vec::new();
    dyn_tags.iter().zip(dyn_vals).for_each(|(&t, v)| push_u64s(&mut dyn_bytes, &[t as u64, v]));
    let dyn_s = b.add_sec_ex(".dynamic", SHT_PROGBITS, SHF_ALLOC, &dyn_bytes, [0, 0, 16]);
    b.add_phdr(PT_DYNAMIC, PF_R, dyn_s.off, dyn_s.sz, 8);
    let img = b.finish(true);
    let parsed_dyn = Elf64::parse(&img.buf).unwrap().parse_dynamic_info().unwrap();
    assert_eq!(parsed_dyn.runtime_relocs.len(), 3);

    let tag_off =
        |tag: i64| dyn_s.off as usize + dyn_tags.iter().position(|&t| t == tag).unwrap() * 16;
    let sym_sh = img.shdr(sym_s.idx as usize);
    let str_sh = img.shdr(str_s.idx as usize);
    let tls_off = tag_off(0x6fff_fef7) + 8;
    let dyn_fail = |edits: &[(usize, &[u8])], needle| {
        err_sub(Elf64::parse(&patch(&img.buf, edits)).unwrap().parse_dynamic_info(), needle);
    };
    for (edit_off, bytes, needle) in [
        (tag_off(0), DT_BIND_NOW.to_le_bytes().as_slice(), "lacks DT_NULL"),
        (tag_off(3) + 8, &(u64::MAX - 8).to_le_bytes(), "DT_PLTGOT address overflow"),
        (tls_off, &(u64::MAX - 4).to_le_bytes(), "DT_TLSDESC_GOT address overflow"),
        (sym_sh + 16, &(sym_s.off + 8).to_le_bytes(), "SHT_DYNSYM sh_addr"),
        (sym_sh + 24, &alt_sym_off.to_le_bytes(), "SHT_DYNSYM sh_offset"),
        (sym_sh + 32, &24u64.to_le_bytes(), "truncated below DT_GNU_HASH"),
        (tag_off(5), &DT_BIND_NOW.to_le_bytes(), "DT_SYMTAB without DT_STRTAB"),
        (tag_off(10), &DT_BIND_NOW.to_le_bytes(), "DT_STRTAB without DT_STRSZ"),
        (str_sh + 16, &(str_s.off + 1).to_le_bytes(), "strtab sh_addr"),
        (str_sh + 24, &alt_str_off.to_le_bytes(), "strtab sh_offset"),
        (str_sh + 32, &(str_s.sz - 1).to_le_bytes(), "strtab sh_size"),
        (tag_off(6), &DT_BIND_NOW.to_le_bytes(), "without DT_SYMTAB"),
        (tag_off(11) + 8, &16u64.to_le_bytes(), "unexpected DT_SYMENT 16"),
        (tag_off(8), &DT_BIND_NOW.to_le_bytes(), "DT_RELA without DT_RELASZ"),
        (tag_off(9) + 8, &16u64.to_le_bytes(), "invalid DT_RELAENT or DT_RELASZ"),
        (tag_off(20), &DT_BIND_NOW.to_le_bytes(), "DT_JMPREL without DT_PLTREL"),
        (tag_off(20) + 8, &17u64.to_le_bytes(), "unsupported DT_PLTREL kind"),
        (tag_off(2) + 8, &12u64.to_le_bytes(), "invalid DT_PLTRELSZ"),
        (tag_off(35), &DT_BIND_NOW.to_le_bytes(), "DT_RELR without DT_RELRSZ"),
        (tag_off(37) + 8, &16u64.to_le_bytes(), "invalid DT_RELRENT or DT_RELRSZ"),
        (EHDR_SIZE, &PT_DYNAMIC.to_le_bytes(), "found 2 PT_DYNAMIC"),
        (sym_sh + 4, &SHT_PROGBITS.to_le_bytes(), "without a matching SHT_DYNSYM"),
        (r_s.off as usize + 12, &2u32.to_le_bytes(), "exceeds SHT_DYNSYM size"),
    ] {
        dyn_fail(&[(edit_off, bytes)], needle);
    }
    let bad_link = patch(&img.buf, &[(sym_sh + 40, &99u32.to_le_bytes())]);
    err_sub(Elf64::parse(&bad_link), "sh_link 99 out of bounds");
    let cp = R_X86_64_COPY.to_le_bytes();
    dyn_fail(
        &[(r_s.off as usize + 8, &cp), (sym_s.off as usize + 40, &[0u8; 8])],
        "zero symbol st_size",
    );
}

#[test]
fn symtab_shndx_and_et_rel_rela_edges() {
    let mut b = ImageBuilder::new(ET_REL);
    let txt_s = b.add_sec(".text", SHT_PROGBITS, SHF_ALLOC, &[0xc3]);
    let str_s = b.add_sec(".strtab", SHT_STRTAB, 0, b"\0fn1\0");
    let sym_dat = two_syms(SHN_XINDEX, 0, 1);
    let sym_s = b.add_sec_ex(".symtab", SHT_SYMTAB, 0, &sym_dat, [u64::from(str_s.idx), 1, 24]);
    let sym_i = u64::from(sym_s.idx);
    let shndx = [0u32, txt_s.idx].into_iter().flat_map(u32::to_le_bytes).collect::<Vec<u8>>();
    let shx_s = b.add_sec_ex(".symtab_shndx", SHT_SYMTAB_SHNDX, 0, &shndx, [sym_i, 0, 4]);
    let rela = rela_bytes(0, 1, R_X86_64_GLOB_DAT);
    let rel_s = b.add_sec_ex(".rela.text", SHT_RELA, 0, &rela, [sym_i, u64::from(txt_s.idx), 24]);
    let mut dup_b = b.clone();
    dup_b.add_sec_ex(".rela.text2", SHT_RELA, 0, &rela, [sym_i, u64::from(txt_s.idx), 24]);
    err_sub(Elf64::parse(&dup_b.finish(false).buf), "duplicate SHT_RELA targeting section");

    let img = b.finish(false);
    assert_eq!(Elf64::parse(&img.buf).unwrap().symbols[1].st_shndx, txt_s.idx);
    let shx_sh = img.shdr(shx_s.idx as usize);
    let rel_sh = img.shdr(rel_s.idx as usize);
    for (off, bytes, needle) in [
        (shx_sh + 4, SHT_PROGBITS.to_le_bytes().as_slice(), "without SHT_SYMTAB_SHNDX"),
        (rel_sh + 44, &99u32.to_le_bytes(), "out-of-bounds section 99"),
        (rel_sh + 56, &16u64.to_le_bytes(), "sh_entsize 16"),
        (rel_sh + 32, &12u64.to_le_bytes(), "multiple of 24"),
    ] {
        err_sub(Elf64::parse(&patch(&img.buf, &[(off, bytes)])), needle);
    }
}
