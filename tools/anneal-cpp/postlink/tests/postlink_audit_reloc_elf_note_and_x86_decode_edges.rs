// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_postlink` ELF parsing, `audit_elf` relocation
//! and PLT/GOT guards, `PT_GNU_PROPERTY` note bounds, `PT_DYNAMIC` hash/relr
//! validation, and x86-64 two-byte opcode length decoding.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        Elf64, EM_X86_64, ET_DYN, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_PROPERTY,
        PT_GNU_STACK, PT_LOAD, R_X86_64_GLOB_DAT, R_X86_64_PLT32, SHF_ALLOC, SHF_EXECINSTR,
        SHN_XINDEX, SHT_DYNSYM, SHT_PROGBITS, SHT_RELA, SHT_RELR, SHT_STRTAB, SHT_SYMTAB, STT_FUNC,
    },
    x86_len::rip_rel_pc_bias,
    AuditConfig, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const STB_GLOBAL: u8 = 1;
const SHF_INFO_LINK: u64 = 0x40;
const DT_NULL: i64 = 0;
const DT_HASH: i64 = 4;
const DT_STRTAB: i64 = 5;
const DT_SYMTAB: i64 = 6;
const DT_RELA: i64 = 7;
const DT_RELASZ: i64 = 8;
const DT_RELAENT: i64 = 9;
const DT_STRSZ: i64 = 10;
const DT_SYMENT: i64 = 11;
const DT_GNU_HASH: i64 = 0x6fff_fef5;
const R_X86_64_64: u32 = 1;

type SymSpec<'a> = (&'a str, u8, u8, u16, u64, u64);
type SecSpec<'a> = (&'a str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type PhdrSpec = (u32, u32, u64, u64, u64, u64, u64);

fn p32(out: &mut Vec<u8>, words: &[u32]) {
    words.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn p64(out: &mut Vec<u8>, words: &[u64]) {
    words.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn symtab(syms: &[SymSpec<'_>]) -> (Vec<u8>, Vec<u8>) {
    let (mut strs, mut raw) = (vec![0u8], vec![0u8; 24]);
    for &(name, bind, ty, shndx, val, sz) in syms {
        let noff = if name.is_empty() { 0 } else { strs.len() as u32 };
        if !name.is_empty() {
            strs.extend_from_slice(name.as_bytes());
            strs.push(0);
        }
        p32(&mut raw, &[noff]);
        raw.extend_from_slice(&[(bind << 4) | (ty & 0xf), 0]);
        raw.extend_from_slice(&shndx.to_le_bytes());
        p64(&mut raw, &[val, sz]);
    }
    (raw, strs)
}

fn rela(rows: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(rows.len() * 24);
    for &(off, sym, rty, add) in rows {
        p64(&mut out, &[off, (u64::from(sym) << 32) | u64::from(rty), add as u64]);
    }
    out
}

fn dyn_tbl(pairs: &[(i64, u64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(pairs.len() * 16);
    pairs.iter().for_each(|&(t, v)| p64(&mut out, &[t as u64, v]));
    out
}

fn build_elf(
    e_type: u16,
    phs: &[PhdrSpec],
    mut secs: Vec<SecSpec<'_>>,
    placed: &[(usize, usize)],
    xindex: bool,
) -> Vec<u8> {
    let (mut shstr, mut noffs) = (vec![0u8], Vec::with_capacity(secs.len() + 1));
    for s in &secs {
        noffs.push(shstr.len() as u32);
        shstr.extend_from_slice(s.0.as_bytes());
        shstr.push(0);
    }
    noffs.push(shstr.len() as u32);
    shstr.extend_from_slice(b".shstrtab\0");
    secs.push((".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 1, shstr));
    let mut buf = vec![0u8; 64];
    phs.iter().for_each(|&(pt, pf, off, va, fsz, msz, al)| {
        p32(&mut buf, &[pt, pf]);
        p64(&mut buf, &[off, va, va, fsz, msz, al]);
    });
    let mut offs = vec![0u64; secs.len()];
    for &(idx1, off) in placed {
        let data = &secs[idx1 - 1].7;
        buf.resize(buf.len().max(off + data.len()), 0);
        buf[off..off + data.len()].copy_from_slice(data);
        offs[idx1 - 1] = off as u64;
    }
    for (i, s) in secs.iter().enumerate() {
        if !placed.iter().any(|&(idx1, _)| idx1 == i + 1) {
            buf.resize((buf.len() + 7) & !7, 0);
            offs[i] = buf.len() as u64;
            buf.extend_from_slice(&s.7);
        }
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    let strtab_idx = secs.len() as u32;
    buf.extend_from_slice(&[0u8; 40]);
    p32(&mut buf, &[if xindex { strtab_idx } else { 0 }, 0]);
    buf.extend_from_slice(&[0u8; 16]);
    for (i, s) in secs.iter().enumerate() {
        let esz = match s.1 {
            SHT_SYMTAB | SHT_DYNSYM | SHT_RELA => 24,
            SHT_RELR => 8,
            _ => 0,
        };
        p32(&mut buf, &[noffs[i], s.1]);
        p64(&mut buf, &[s.2, s.3, offs[i], s.7.len() as u64]);
        p32(&mut buf, &[s.4, s.5]);
        p64(&mut buf, &[s.6.max(1), esz]);
    }
    let (phoff, phent) = if phs.is_empty() { (0, 0u32) } else { (64, 56) };
    let shstr_hdr = if xindex { u32::from(SHN_XINDEX) } else { strtab_idx };
    let mut hdr = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    p32(&mut hdr, &[u32::from(e_type) | (u32::from(EM_X86_64) << 16), 1]);
    p64(&mut hdr, &[0x1_0000, phoff, shoff]);
    let w3 = (strtab_idx + 1) | (shstr_hdr << 16);
    p32(&mut hdr, &[0, 64 | (phent << 16), (phs.len() as u32) | (64 << 16), w3]);
    buf[..64].copy_from_slice(&hdr);
    buf
}

fn simple_rel(
    text: Vec<u8>,
    syms: &[SymSpec<'_>],
    relas: &[(u64, u32, u32, i64)],
    sh_i: u32,
) -> Vec<u8> {
    let (sb, st) = symtab(syms);
    let mut secs = vec![
        (".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0, 0, 0, 1, text),
        (".symtab", SHT_SYMTAB, 0, 0, 3, 1, 8, sb),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 1, st),
    ];
    if !relas.is_empty() {
        secs.push((".rela.text", SHT_RELA, SHF_INFO_LINK, 0, 2, sh_i, 8, rela(relas)));
    }
    build_elf(ET_REL, &[], secs, &[], false)
}

fn exec_x86(text: Vec<u8>, sb: Vec<u8>, st: Vec<u8>) -> Vec<u8> {
    let len = text.len() as u64;
    let phs = [
        (PT_LOAD, PF_R | PF_X, 0x1_0000, 0x1_0000, len, len, 0x1000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let secs = vec![
        (".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0x1_0000, 0, 0, 1, text),
        (".symtab", SHT_SYMTAB, 0, 0, 3, 1, 8, sb),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 1, st),
    ];
    build_elf(ET_EXEC, &phs, secs, &[(1, 0x1_0000)], false)
}

#[test]
fn audit_elf_object_type_reloc_bounds_and_plt_reloc_edges() {
    let mf = Manifest {
        schema_version: SCHEMA_VERSION,
        symbols: vec![ManifestSymbol { name: "foo".into(), object: None, allow_syscalls: false }],
    };
    let cfg = AuditConfig::default();
    let (sym_b, str_b) = symtab(&[("foo", STB_GLOBAL, STT_FUNC, 1, 0x1_0000, 1)]);
    let linked = exec_x86(vec![0xc3], sym_b.clone(), str_b.clone());
    let obj_ok = simple_rel(vec![0xc3], &[("foo", STB_GLOBAL, STT_FUNC, 1, 0, 1)], &[], 1);
    let ok_in = [ObjectInput { label: "ok.o".into(), bytes: &obj_ok }];
    assert!(audit_elf(&linked, &ok_in, &mf, &cfg).unwrap().passed());
    let bad_in = [ObjectInput { label: "l.o".into(), bytes: &linked }];
    assert!(audit_elf(&linked, &bad_in, &mf, &cfg).unwrap_err().contains("expected ET_REL"));
    let no_load = build_elf(ET_EXEC, &[], Vec::new(), &[], false);
    let no_load_rep = audit_elf(&no_load, &ok_in, &mf, &cfg).unwrap();
    assert!(no_load_rep.findings.iter().any(|f| f.message.contains("no PT_LOAD")));

    // Out-of-bounds `r_sym` in `.rela.text` emits `RELOC_OUT_OF_BOUNDS`.
    let rel_text = vec![0xe8, 0, 0, 0, 0, 0xc3];
    let r_oob = [(1, 99, R_X86_64_PLT32, -4)];
    let obj_oob =
        simple_rel(rel_text.clone(), &[("foo", STB_GLOBAL, STT_FUNC, 1, 0, 6)], &r_oob, 1);
    let (sym6, str6) = symtab(&[("foo", STB_GLOBAL, STT_FUNC, 1, 0x1_0000, 6)]);
    let linked_call = exec_x86(rel_text.clone(), sym6, str6);
    let oob_in = [ObjectInput { label: "oob.o".into(), bytes: &obj_oob }];
    let oob_rep = audit_elf(&linked_call, &oob_in, &mf, &cfg).unwrap();
    assert!(oob_rep.findings.iter().any(|f| f.code == "RELOC_OUT_OF_BOUNDS"));

    // PLT stub GOT relocation requires `GLOB_DAT`/`JUMP_SLOT`, not `_64`.
    let (plt_va, slot_va) = (0x1_0010u64, 0x2_0100u64);
    let mut linked_foo = vec![0xe8];
    linked_foo.extend_from_slice(&(((plt_va as i64) - 0x1_0005) as i32).to_le_bytes());
    linked_foo.push(0xc3);
    let mut plt_b = vec![0xff, 0x25];
    plt_b.extend_from_slice(&(((slot_va as i64) - ((plt_va + 6) as i64)) as i32).to_le_bytes());
    let (dyn_sym, dyn_str) = symtab(&[("ext_fn", STB_GLOBAL, STT_FUNC, 0, 0, 0)]);
    let osyms = [("foo", STB_GLOBAL, STT_FUNC, 1, 0, 6), ("ext_fn", STB_GLOBAL, STT_FUNC, 0, 0, 0)];
    let obj_ext = simple_rel(rel_text, &osyms, &[(1, 2, R_X86_64_PLT32, -4)], 1);
    let make_dyn_img = |r_type: u32| {
        let rdyn = rela(&[(slot_va, 1, r_type, 0)]);
        let db = dyn_tbl(&[
            (DT_SYMTAB, 0x2_0000),
            (DT_STRTAB, 0x2_0040),
            (DT_STRSZ, dyn_str.len() as u64),
            (DT_SYMENT, 24),
            (DT_RELA, 0x2_0080),
            (DT_RELASZ, rdyn.len() as u64),
            (DT_RELAENT, 24),
            (DT_NULL, 0),
        ]);
        let (lsym, lstr) = symtab(&[("foo", STB_GLOBAL, STT_FUNC, 1, 0x1_0000, 6)]);
        let phs = [
            (PT_LOAD, PF_R | PF_X, 0x1_0000, 0x1_0000, 0x20, 0x20, 0x1000),
            (PT_LOAD, PF_R, 0x2_0000, 0x2_0000, 0x200, 0x200, 0x1000),
            (PT_DYNAMIC, PF_R, 0x2_0120, 0x2_0120, db.len() as u64, db.len() as u64, 8),
            (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
        ];
        let secs = vec![
            (
                ".text",
                SHT_PROGBITS,
                SHF_ALLOC | SHF_EXECINSTR,
                0x1_0000,
                0,
                0,
                1,
                linked_foo.clone(),
            ),
            (".symtab", SHT_SYMTAB, 0, 0, 3, 1, 8, lsym),
            (".strtab", SHT_STRTAB, 0, 0, 0, 0, 1, lstr),
            (".plt", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, plt_va, 0, 0, 16, plt_b.clone()),
            (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2_0000, 6, 1, 8, dyn_sym.clone()),
            (".dynstr", SHT_STRTAB, SHF_ALLOC, 0x2_0040, 0, 0, 1, dyn_str.clone()),
            (".rela.dyn", SHT_RELA, SHF_ALLOC, 0x2_0080, 5, 0, 8, rdyn),
            (".got.plt", SHT_PROGBITS, SHF_ALLOC, slot_va, 0, 0, 8, vec![0u8; 8]),
            (".dynamic", SHT_PROGBITS, SHF_ALLOC, 0x2_0120, 0, 0, 8, db),
        ];
        let fix = [
            (1, 0x1_0000),
            (4, plt_va as usize),
            (5, 0x2_0000),
            (6, 0x2_0040),
            (7, 0x2_0080),
            (8, slot_va as usize),
            (9, 0x2_0120),
        ];
        build_elf(ET_DYN, &phs, secs, &fix, false)
    };
    let ext_in = [ObjectInput { label: "e.o".into(), bytes: &obj_ext }];
    assert!(audit_elf(&make_dyn_img(R_X86_64_GLOB_DAT), &ext_in, &mf, &cfg).unwrap().passed());
    let bad_plt = audit_elf(&make_dyn_img(R_X86_64_64), &ext_in, &mf, &cfg).unwrap();
    assert!(bad_plt
        .findings
        .iter()
        .any(|f| f.code == "X86_DISP32_MISMATCH" && f.message.contains("external PLT32")));
}

#[test]
fn elf_shn_xindex_gnu_properties_and_symtab_edges() {
    let x_sec = vec![(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0, 0, 0, 1, vec![0xc3])];
    let x_elf = build_elf(ET_REL, &[], x_sec, &[], true);
    assert!(Elf64::parse(&x_elf).expect("SHN_XINDEX").section_by_name(".text").is_some());

    // Reject duplicate `PT_GNU_PROPERTY`, `p_filesz != p_memsz`, `p_offset`
    // conflict, and `< 12`-byte note headers.
    let prop = |phs: &[PhdrSpec], ro: Vec<u8>| {
        let s = vec![(".rodata", SHT_PROGBITS, SHF_ALLOC, 0x2_0000, 0, 0, 8, ro)];
        build_elf(ET_EXEC, phs, s, &[(1, 0x2_0000)], false)
    };
    let ro16 = (PT_LOAD, PF_R, 0x2_0000, 0x2_0000, 16, 16, 0x1000);
    let gp16 = (PT_GNU_PROPERTY, PF_R, 0x2_0000, 0x2_0000, 16, 16, 8);
    let multi = prop(&[ro16, gp16, gp16], vec![0u8; 16]);
    assert!(Elf64::parse(&multi)
        .unwrap()
        .parse_gnu_properties()
        .unwrap_err()
        .contains("at most 1"));
    let ro32 = (PT_LOAD, PF_R, 0x2_0000, 0x2_0000, 32, 32, 0x1000);
    let gp_bad = (PT_GNU_PROPERTY, PF_R, 0x2_0000, 0x2_0000, 16, 32, 8);
    let memsz = prop(&[ro32, gp_bad], vec![0u8; 32]);
    assert!(Elf64::parse(&memsz)
        .unwrap()
        .parse_gnu_properties()
        .unwrap_err()
        .contains("p_filesz != p_memsz"));
    let mut off_c =
        prop(&[ro16, (PT_GNU_PROPERTY, PF_R, 0x2_0020, 0x2_0000, 16, 16, 8)], vec![1u8; 0x30]);
    off_c[0x2_0020] = 9;
    assert!(Elf64::parse(&off_c).unwrap().parse_gnu_properties().unwrap_err().contains("conflict"));
    let ro8 = (PT_LOAD, PF_R, 0x2_0000, 0x2_0000, 8, 8, 0x1000);
    let gp8 = (PT_GNU_PROPERTY, PF_R, 0x2_0000, 0x2_0000, 8, 8, 8);
    let short_n = prop(&[ro8, gp8], vec![0u8; 8]);
    assert!(Elf64::parse(&short_n)
        .unwrap()
        .parse_gnu_properties()
        .unwrap_err()
        .contains("truncated .note.gnu.property"));

    // Duplicate `SHT_SYMTAB` sections fail `Elf64::parse`.
    let dup_secs = vec![
        (".symtab", SHT_SYMTAB, 0, 0, 3, 1, 8, vec![0u8; 24]),
        (".symtab2", SHT_SYMTAB, 0, 0, 3, 1, 8, vec![0u8; 24]),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 1, vec![0u8]),
    ];
    let dup_sym = build_elf(ET_REL, &[], dup_secs, &[], false);
    assert!(Elf64::parse(&dup_sym).unwrap_err().contains("multiple symbol tables"));
}

#[test]
fn elf_dynamic_info_hash_relr_and_x86_decode_edges() {
    let bad_relr = build_elf(
        ET_DYN,
        &[],
        vec![(".relr.bad", SHT_RELR, SHF_ALLOC, 0, 0, 0, 8, vec![0u8; 4])],
        &[],
        false,
    );
    assert!(Elf64::parse(&bad_relr)
        .unwrap()
        .parse_dynamic_info()
        .unwrap_err()
        .contains("multiple of 8"));

    let (dyn_sym, dyn_str) = symtab(&[]);
    let make_hash_elf = |hash_words: &[u32], extra: Option<(i64, u64)>| {
        let mut pairs =
            vec![(DT_SYMTAB, 0x2_0000), (DT_STRTAB, 0x2_0040), (DT_STRSZ, 1), (DT_HASH, 0x2_0080)];
        if let Some(p) = extra {
            pairs.push(p);
        }
        pairs.push((DT_NULL, 0));
        let (db, mut hb) = (dyn_tbl(&pairs), Vec::new());
        p32(&mut hb, hash_words);
        let phs = [
            (PT_LOAD, PF_R, 0x2_0000, 0x2_0000, 0x200, 0x200, 0x1000),
            (PT_DYNAMIC, PF_R, 0x2_0100, 0x2_0100, db.len() as u64, db.len() as u64, 8),
        ];
        let secs = vec![
            (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2_0000, 2, 1, 8, dyn_sym.clone()),
            (".dynstr", SHT_STRTAB, SHF_ALLOC, 0x2_0040, 0, 0, 1, dyn_str.clone()),
            (".hash", SHT_PROGBITS, SHF_ALLOC, 0x2_0080, 0, 0, 4, hb),
            (".dynamic", SHT_PROGBITS, SHF_ALLOC, 0x2_0100, 0, 0, 8, db),
        ];
        build_elf(
            ET_DYN,
            &phs,
            secs,
            &[(1, 0x2_0000), (2, 0x2_0040), (3, 0x2_0080), (4, 0x2_0100)],
            false,
        )
    };
    assert!(Elf64::parse(&make_hash_elf(&[0, 1, 0], None))
        .unwrap()
        .parse_dynamic_info()
        .unwrap_err()
        .contains("nbuckets"));
    assert!(Elf64::parse(&make_hash_elf(&[1, 4, 0], None))
        .unwrap()
        .parse_dynamic_info()
        .unwrap_err()
        .contains("nchain"));
    let ghash_elf = make_hash_elf(&[1, 1, 0, 0], Some((DT_GNU_HASH, 0x2_01f8)));
    assert!(Elf64::parse(&ghash_elf)
        .unwrap()
        .parse_dynamic_info()
        .unwrap_err()
        .contains("truncated DT_GNU_HASH"));

    // `decode_0f_opcode`: zero-op `0x0f 0x31` (`rdtsc`, len 2) and ModRM+imm8
    // `0x0f 0xc6 0xc0 0x01` (`shufps`, len 4) before `lea (%rip), %eax`.
    let code = [0x0f, 0x31, 0x0f, 0xc6, 0xc0, 0x01, 0x8d, 0x05, 0, 0, 0, 0];
    assert_eq!(rip_rel_pc_bias(&code, 8), Some(-4));
}
