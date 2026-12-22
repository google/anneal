// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for AArch64 relocations and `.rodata` targets, x86-64 PLT
//! stubs and GOT slots, and `.rodata` origin overlap / ICF aliasing audits.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        EM_AARCH64, EM_X86_64, ET_DYN, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_RELRO,
        PT_GNU_STACK, PT_LOAD, R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_PREL_PG_HI21,
        R_AARCH64_CALL26, R_AARCH64_JUMP26, R_X86_64_GLOB_DAT, R_X86_64_JUMP_SLOT, R_X86_64_PC32,
        R_X86_64_PLT32, R_X86_64_RELATIVE, R_X86_64_REX_GOTPCRELX, SHF_ALLOC, SHF_EXECINSTR,
        SHF_MERGE, SHF_STRINGS, SHF_WRITE, SHT_DYNSYM, SHT_PROGBITS, SHT_RELA, SHT_STRTAB,
        SHT_SYMTAB, STB_LOCAL, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE, STT_SECTION, STV_HIDDEN,
    },
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput,
};

const STB_GLOBAL: u8 = 1;
const STT_OBJECT: u8 = 1;
const PAGE_4K: u64 = 0x1000;
const PAGE_64K: u64 = 0x1_0000;
const TEXT_VA: u64 = 0x1_0000;
const RODATA_VA: u64 = 0x2_0000;
const DATA_VA: u64 = 0x3_0000;
const EXEC_F: u64 = SHF_ALLOC | SHF_EXECINSTR;
const MERGE_F: u64 = SHF_ALLOC | SHF_MERGE | SHF_STRINGS;

type Sym<'a> = (&'a str, u8, u8, u8, u16, u64, u64);
type Sec<'a> = (&'a str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64);
type Rela = (u64, u32, u32, i64);

fn sym(n: &str, bind: u8, stype: u8, shndx: u16, val: u64, sz: u64) -> Sym<'_> {
    (n, bind, stype, 0, shndx, val, sz)
}
fn cstr(buf: &mut Vec<u8>, text: &str) -> u32 {
    let off = buf.len() as u32;
    buf.extend_from_slice(text.as_bytes());
    buf.push(0);
    off
}
fn put32(buf: &mut Vec<u8>, vals: &[u32]) {
    vals.iter().for_each(|v| buf.extend_from_slice(&v.to_le_bytes()));
}
fn put64(buf: &mut Vec<u8>, vals: &[u64]) {
    vals.iter().for_each(|v| buf.extend_from_slice(&v.to_le_bytes()));
}
fn symtab(syms: &[Sym<'_>]) -> (Vec<u8>, Vec<u8>, u32) {
    let (mut strtab, mut bytes, mut non_local, mut locals) = (vec![0], vec![0; 24], false, 1u32);
    for &(name, bind, stype, other, shndx, value, size) in syms {
        assert!(bind != STB_LOCAL || !non_local, "local `{name}` after non-local");
        if bind == STB_LOCAL {
            locals += 1;
        } else {
            non_local = true;
        }
        put32(&mut bytes, &[if name.is_empty() { 0 } else { cstr(&mut strtab, name) }]);
        bytes.extend_from_slice(&[(bind << 4) | (stype & 0x0f), other]);
        bytes.extend_from_slice(&shndx.to_le_bytes());
        put64(&mut bytes, &[value, size]);
    }
    (bytes, strtab, locals)
}
fn rela(entries: &[Rela]) -> Vec<u8> {
    let mut out = Vec::with_capacity(entries.len() * 24);
    entries.iter().for_each(|&(o, s, r, a)| {
        put64(&mut out, &[o, (u64::from(s) << 32) | u64::from(r), a as u64])
    });
    out
}

fn build_elf(e_ty: u16, mach: u16, phs: &[Phdr], mut secs: Vec<Sec<'_>>) -> Vec<u8> {
    let (mut shstr, mut names) = (vec![0u8], vec![0u32]);
    secs.iter().for_each(|s| names.push(cstr(&mut shstr, s.0)));
    names.push(cstr(&mut shstr, ".shstrtab"));
    secs.push((".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 0, shstr));
    let min_len = phs.iter().fold(64 + phs.len() * 56, |m, p| m.max((p.2 + p.3) as usize));
    let (mut buf, mut offs) = (vec![0u8; min_len], vec![0u64; secs.len()]);
    for (i, s) in secs.iter().enumerate() {
        let off = if s.3 == 0 { buf.len().next_multiple_of(8) } else { s.3 as usize };
        buf.resize(buf.len().max(off + s.7.len()), 0);
        buf[off..off + s.7.len()].copy_from_slice(&s.7);
        offs[i] = off as u64;
    }
    buf.resize(buf.len().next_multiple_of(8), 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        put32(&mut buf, &[names[i + 1], s.1]);
        put64(&mut buf, &[s.2, s.3, offs[i], s.7.len() as u64]);
        put32(&mut buf, &[s.4, s.5]);
        put64(&mut buf, &[8, s.6]);
    }
    for (i, &(pt, pf, va, sz, align)) in phs.iter().enumerate() {
        let mut p = Vec::with_capacity(56);
        put32(&mut p, &[pt, pf]);
        put64(&mut p, &[va, va, va, sz, sz, align]);
        buf[64 + i * 56..64 + (i + 1) * 56].copy_from_slice(&p);
    }
    let (phoff, phsz) = if phs.is_empty() { (0, 0) } else { (64, 56) };
    let mut hdr = vec![0x7f, b'E', b'L', b'F', 2, 1, 1];
    hdr.resize(16, 0);
    [e_ty, mach].iter().for_each(|v| hdr.extend_from_slice(&v.to_le_bytes()));
    put32(&mut hdr, &[1]);
    put64(&mut hdr, &[TEXT_VA, phoff, shoff]);
    put32(&mut hdr, &[0]);
    for v in [64, phsz, phs.len() as u16, 64, (secs.len() + 1) as u16, secs.len() as u16] {
        hdr.extend_from_slice(&v.to_le_bytes());
    }
    buf[..64].copy_from_slice(&hdr);
    buf
}

fn rel_obj(m: u16, tr: (&[u8], &str, u64, &[u8]), s: &[Sym<'_>], x: (&[Rela], &[Rela])) -> Vec<u8> {
    let (osym, ostr, oinfo) = symtab(s);
    let mut sc = vec![
        (".text", SHT_PROGBITS, EXEC_F, 0, 0, 0, 0, tr.0.to_vec()),
        (tr.1, SHT_PROGBITS, tr.2, 0, 0, 0, u64::from(tr.2 & SHF_MERGE != 0), tr.3.to_vec()),
        (".symtab", SHT_SYMTAB, 0, 0, 4, oinfo, 24, osym),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, ostr),
        (".rela.text", SHT_RELA, 0, 0, 3, 1, 24, rela(x.0)),
    ];
    if !x.1.is_empty() {
        sc.push((".rela.rodata", SHT_RELA, 0, 0, 3, 2, 24, rela(x.1)));
    }
    build_elf(ET_REL, m, &[], sc)
}

fn exec_img(m: u16, al: u64, txt: &[u8], ro: &[u8], sy: &[Sym<'_>], d_nm: Option<&str>) -> Vec<u8> {
    let (lsym, lstr, linfo) = symtab(sy);
    let mut s = vec![
        (".text", SHT_PROGBITS, EXEC_F, TEXT_VA, 0, 0, 0, txt.to_vec()),
        (".rodata", SHT_PROGBITS, SHF_ALLOC, RODATA_VA, 0, 0, 0, ro.to_vec()),
        (".symtab", SHT_SYMTAB, 0, 0, 4, linfo, 24, lsym),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, lstr),
    ];
    if let Some(nm) = d_nm {
        let (dsym, dstr, dinfo) = symtab(&[sym(nm, STB_GLOBAL, STT_OBJECT, 2, RODATA_VA, 8)]);
        s.push((".dynsym", SHT_DYNSYM, SHF_ALLOC, RODATA_VA + 0x100, 6, dinfo, 24, dsym));
        s.push((".dynstr", SHT_STRTAB, SHF_ALLOC, RODATA_VA + 0x200, 0, 0, 0, dstr));
    }
    let phs = [
        (PT_LOAD, PF_R | PF_X, TEXT_VA, 0x100, al),
        (PT_LOAD, PF_R, RODATA_VA, 0x300, al),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 16),
    ];
    build_elf(ET_EXEC, m, &phs, s)
}

fn a64_br(op: u32, imm26: i32) -> [u8; 4] {
    (op | ((imm26 as u32) & 0x03ff_ffff)).to_le_bytes()
}
fn a64_adrp(rd: u32, pg: i32) -> [u8; 4] {
    let i = (pg as u32) & 0x001f_ffff;
    (0x9000_0000 | ((i & 3) << 29) | (((i >> 2) & 0x7_ffff) << 5) | rd).to_le_bytes()
}
fn a64_add12(rd: u32, rn: u32, i12: u32) -> [u8; 4] {
    (0x9100_0000 | ((i12 & 0xfff) << 10) | (rn << 5) | rd).to_le_bytes()
}

fn audit(linked: &[u8], objs: &[(&str, &[u8])], names: &[&str], relro: bool) -> AuditReport {
    let mk = |n: &&str| ManifestSymbol { name: (*n).into(), object: None, allow_syscalls: false };
    let syms = names.iter().map(mk).collect();
    let inp: Vec<_> =
        objs.iter().map(|(l, b)| ObjectInput { label: (*l).into(), bytes: b }).collect();
    let cfg = AuditConfig { require_relro: relro, ..AuditConfig::default() };
    audit_elf(linked, &inp, &Manifest { schema_version: 1, symbols: syms }, &cfg).unwrap()
}

fn has(rep: &AuditReport, code: &str, needle: &str) {
    let ok = rep.findings.iter().any(|f| f.code == code && f.message.contains(needle));
    assert!(ok, "expected {code} `{needle}` in {:?}", rep.findings);
}

#[test]
fn aarch64_relocs_branches_and_rodata_edges() {
    const CALL26: u32 = 0x9400_0000;
    const JUMP26: u32 = 0x1400_0000;
    const PG: u32 = R_AARCH64_ADR_PREL_PG_HI21;
    const LO: u32 = R_AARCH64_ADD_ABS_LO12_NC;
    const RET: [u8; 4] = 0xd65f_03c0u32.to_le_bytes();
    let ro = b"ok\0hi\0";
    let txt = |b, p, l| [a64_br(CALL26, b), a64_adrp(0, p), a64_add12(0, 0, l), RET].concat();
    let r_def = [(0, 3, R_AARCH64_CALL26, 0), (4, 1, PG, 3), (8, 1, LO, 3)];
    let eval = |r: &[Rela],
                rf: u64,
                sz: u64,
                op: Option<(usize, [u8; 4])>,
                lp: Option<(usize, [u8; 4])>,
                ex: Option<(&str, u64)>| {
        let (mut ot, mut lt) = (txt(0, 0, 0), txt(4, 16, 3));
        if let Some((o, w)) = op {
            ot[o..o + 4].copy_from_slice(&w);
        }
        if let Some((o, w)) = lp {
            lt[o..o + 4].copy_from_slice(&w);
        }
        let s2 = sym("", STB_LOCAL, STT_SECTION, 2, 0, 0);
        let os = [
            s2,
            sym("caller", STB_GLOBAL, STT_FUNC, 1, 0, sz),
            sym("callee", STB_GLOBAL, STT_FUNC, 1, 12, 4),
        ];
        let obj = rel_obj(EM_AARCH64, (&ot, ".rodata.str1.1", rf, ro), &os, (r, &[]));
        let mut ls = vec![
            sym("caller", STB_GLOBAL, STT_FUNC, 1, TEXT_VA, sz),
            sym("callee", STB_GLOBAL, STT_FUNC, 1, TEXT_VA + 16, 4),
        ];
        if let Some((nm, va)) = ex {
            ls.insert(1, sym(nm, STB_GLOBAL, STT_FUNC, 1, va, 4));
        }
        audit(
            &exec_img(EM_AARCH64, PAGE_64K, &lt, ro, &ls, None),
            &[("a.o", &obj)],
            &["caller"],
            false,
        )
    };
    let ok = eval(&r_def, MERGE_F, 12, None, None, None);
    assert!(ok.passed() && ok.rodata_checks[0].ok, "{:?}", ok.findings);
    let chk = |r, lp, cd, ms| has(&eval(r, MERGE_F, 12, None, lp, None), cd, ms);
    let tm = |r, op, lp, ms| {
        has(&eval(r, MERGE_F, 12, op, lp, None), "AARCH64_RELOC_TARGET_MISMATCH", ms)
    };
    let un = |r, ms| has(&eval(r, MERGE_F, 12, None, None, None), "RODATA_UNRESOLVABLE", ms);

    has(&eval(&[], MERGE_F, 10, None, None, None), "SYMBOL_INVALID_IN_OBJECT", "4-byte aligned");
    chk(&[(2, 3, R_AARCH64_CALL26, 0)], None, "RELOC_OUT_OF_BOUNDS", "unaligned");
    chk(&r_def, Some((0, a64_br(JUMP26, 4))), "AARCH64_OPCODE_MODIFIED", "CALL26/JUMP26");
    chk(&r_def, Some((0, a64_br(CALL26, 3))), "AARCH64_THUNK_INDIRECTION", "targets 0x1000c");
    let tr = [(0, 3, R_AARCH64_JUMP26, 0)];
    let (op0, lp0) = (Some((0, a64_br(JUMP26, 0))), Some((0, a64_br(JUMP26, 4))));
    let thk =
        eval(&tr, MERGE_F, 12, op0, lp0, Some(("__AArch64AbsLongThunk_callee", TEXT_VA + 16)));
    has(&thk, "AARCH64_THUNK_INDIRECTION", "veneer/thunk");
    chk(&r_def, Some((4, a64_adrp(1, 16))), "AARCH64_OPCODE_MODIFIED", "ADRP opcode/register");
    chk(&r_def, Some((4, a64_adrp(0, 17))), "RODATA_MISMATCH", "unmapped");
    chk(&r_def, Some((8, a64_add12(1, 0, 3))), "AARCH64_OPCODE_MODIFIED", "ADD_ABS_LO12_NC");
    let fn_r = [(0, 3, R_AARCH64_CALL26, 0), (4, 3, PG, 0), (8, 3, LO, 0)];
    let adrp_ok = eval(&fn_r, MERGE_F, 12, None, Some((4, a64_adrp(0, 0))), None);
    assert!(adrp_ok.findings.len() == 1 && adrp_ok.findings[0].message.contains("has imm12"));
    tm(&fn_r, None, Some((4, a64_adrp(0, 1))), "targets page 0x11000");
    tm(&fn_r, None, Some((8, a64_add12(0, 0, 1))), "has imm12");
    let two_a = [(0, 3, R_AARCH64_CALL26, 0), (4, 1, PG, 3), (8, 1, PG, 3)];
    tm(&two_a, Some((8, a64_adrp(0, 0))), Some((8, a64_adrp(0, 3))), "conflicting ADRP");
    un(&[(4, 1, PG, 3)], "no paired ADD_ABS_LO12_NC");
    un(&[(8, 1, LO, 3)], "lacks paired ADRP page");
    un(&[(4, 1, PG, -1), (8, 1, LO, -1)], "negative addend");
    un(&[(4, 1, PG, 99), (8, 1, LO, 99)], "cannot slice merged");
    let oob = [(4, 1, PG, 6), (8, 1, LO, 6)];
    has(&eval(&oob, SHF_ALLOC, 12, None, None, None), "AARCH64_RELOC_TARGET_MISMATCH", "bounds");
    chk(&[(0, 3, 278, 0)], None, "RELOC_UNALLOWLISTED", "relocation type 278");
}

#[test]
fn x86_plt_stub_and_got_slot_edges() {
    const RW_F: u64 = SHF_ALLOC | SHF_WRITE;
    let ro = b"got_ok\0\0";
    let (got_va, got_plt_va, plt_va, rva) =
        (DATA_VA + 0x200, DATA_VA + 0x220, TEXT_VA + 0x100, RODATA_VA);
    let disp = |from: u64, to: u64| (((to as i64) - (from as i64)) as i32).to_le_bytes();
    let oc = [0xe8u8, 0, 0, 0, 0, 0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3];
    let mut plt_base = vec![0xf3, 0x0f, 0x1e, 0xfa, 0xf2, 0xff, 0x25, 0, 0, 0, 0];
    plt_base[7..11].copy_from_slice(&disp(plt_va + 11, got_plt_va));
    // (bind_now, relro, plt_r, got_r, dyn_ty, got_add, pltgot, bad_plt, go)
    let eval = |cfg: (bool, bool, u32, u32, u8, i64, bool, bool, u64)| {
        let (bind, relro, pr, gr, dt, ga, pg, bp, go) = cfg;
        let g = got_va + go;
        let mut lc = oc;
        lc[1..5].copy_from_slice(&disp(TEXT_VA + 5, plt_va));
        lc[8..12].copy_from_slice(&disp(TEXT_VA + 12, g));
        let os = [
            sym("ro_sym", STB_GLOBAL, STT_OBJECT, 2, 0, 8),
            sym("caller", STB_GLOBAL, STT_FUNC, 1, 0, 13),
            sym("ext_fn", STB_GLOBAL, STT_NOTYPE, 0, 0, 0),
        ];
        let tr = [(1, 3, R_X86_64_PLT32, -4), (8, 1, R_X86_64_REX_GOTPCRELX, ga)];
        let obj = rel_obj(EM_X86_64, (&oc, ".rodata", SHF_ALLOC, ro), &os, (&tr, &[]));
        let (dsym, dstr, dinfo) = symtab(&[
            sym("ext_fn", STB_GLOBAL, dt, 0, 0, 0),
            sym("ro_sym", STB_GLOBAL, STT_OBJECT, 0, 0, 0),
        ]);
        let (gs, gadd) = if gr == R_X86_64_GLOB_DAT { (2, 0) } else { (0, rva as i64) };
        let (rdyn, rplt) = (rela(&[(g, gs, gr, gadd)]), rela(&[(got_plt_va, 1, pr, 0)]));
        // Dynamic tags: SYMTAB=6, SYMENT=11, STRTAB=5, STRSZ=10, RELA=7,
        // RELASZ=8, RELAENT=9, JMPREL=23, PLTRELSZ=2, PLTREL=20, BIND_NOW=24.
        let mut db = Vec::new();
        put64(&mut db, &[6, rva + 0x100, 11, 24, 5, rva + 0x200, 10, dstr.len() as u64]);
        put64(&mut db, &[7, rva + 0x300, 8, rdyn.len() as u64, 9, 24]);
        put64(&mut db, &[23, rva + 0x400, 2, rplt.len() as u64, 20, 7]);
        db.extend(bind.then_some([24u64, 0]).into_iter().flatten().flat_map(|v| v.to_le_bytes()));
        db.extend(pg.then_some([3u64, g]).into_iter().flatten().flat_map(|v| v.to_le_bytes()));
        put64(&mut db, &[0, 0]);
        let (ls, lstr, linfo) = symtab(&[
            sym("ro_sym", STB_GLOBAL, STT_OBJECT, 3, rva, 8),
            sym("caller", STB_GLOBAL, STT_FUNC, 1, TEXT_VA, 13),
        ]);
        let mut phs = vec![
            (PT_LOAD, PF_R | PF_X, TEXT_VA, PAGE_4K, PAGE_4K),
            (PT_LOAD, PF_R, rva, PAGE_4K, PAGE_4K),
            (PT_LOAD, PF_R | PF_W, DATA_VA, PAGE_4K, PAGE_4K),
            (PT_DYNAMIC, PF_R | PF_W, DATA_VA, db.len() as u64, 8),
            (PT_GNU_STACK, PF_R | PF_W, 0, 0, 16),
        ];
        phs.extend(relro.then_some((PT_GNU_RELRO, PF_R, DATA_VA, PAGE_4K, 1)));
        let mut ps = plt_base.clone();
        ps[5] = if bp { 0x90 } else { ps[5] };
        let rs = |nm, ty, off, lk, es, d| (nm, ty, SHF_ALLOC, rva + off, lk, 0, es, d);
        let secs = vec![
            (".text", SHT_PROGBITS, EXEC_F, TEXT_VA, 0, 0, 0, lc.to_vec()),
            (".plt", SHT_PROGBITS, EXEC_F, plt_va, 0, 0, 0, ps),
            rs(".rodata", SHT_PROGBITS, 0, 0, 0, ro.to_vec()),
            (".dynsym", SHT_DYNSYM, SHF_ALLOC, rva + 0x100, 5, dinfo, 24, dsym),
            rs(".dynstr", SHT_STRTAB, 0x200, 0, 0, dstr),
            rs(".rela.dyn", SHT_RELA, 0x300, 4, 24, rdyn),
            rs(".rela.plt", SHT_RELA, 0x400, 4, 24, rplt),
            (".dynamic", SHT_PROGBITS, RW_F, DATA_VA, 0, 0, 16, db),
            (".got", SHT_PROGBITS, RW_F, got_va, 0, 0, 8, vec![0; 16]),
            (".got.plt", SHT_PROGBITS, RW_F, got_plt_va, 0, 0, 8, vec![0; 8]),
            (".symtab", SHT_SYMTAB, 0, 0, 12, linfo, 24, ls),
            (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, lstr),
        ];
        audit(&build_elf(ET_DYN, EM_X86_64, &phs, secs), &[("x.o", &obj)], &["caller"], true)
    };
    let (js, rl, gd) = (R_X86_64_JUMP_SLOT, R_X86_64_RELATIVE, R_X86_64_GLOB_DAT);
    let ok = eval((true, true, js, rl, STT_FUNC, -4, false, false, 0));
    assert!(ok.passed(), "{:?}", ok.findings);
    let dp = |cfg, ms: &str| has(&eval(cfg), "X86_DISP32_MISMATCH", ms);
    let gt = |cfg, ms: &str| has(&eval(cfg), "X86_GOT_SLOT_INVALID", ms);

    dp((false, true, js, rl, STT_FUNC, -4, false, false, 0), "eagerly-bound");
    dp((true, false, js, rl, STT_FUNC, -4, false, false, 0), "RELRO-protected");
    dp((true, true, gd, rl, STT_GNU_IFUNC, -4, false, false, 0), "eagerly-bound");
    dp((true, true, js, rl, STT_FUNC, -4, false, true, 0), "eagerly-bound");
    gt((true, true, js, gd, STT_FUNC, -4, false, false, 0), "in-image symbol");
    gt((true, true, js, rl, STT_FUNC, -4, true, false, 0), "DT_PLTGOT");
    gt((true, true, js, rl, STT_FUNC, 0, false, false, 0), "pc_bias=-4");
    gt((true, true, js, rl, STT_FUNC, -4, false, false, 4), "8-byte-aligned");
    gt((true, true, js, rl, STT_FUNC, -4, false, false, 0x20), "8-byte-aligned");
}

#[test]
fn rodata_origin_icf_aliasing_and_prelink_reloc_edges() {
    let (ro, lea) = (b"ICF_SAME", [0x48u8, 0x8d, 0x05, 0, 0, 0, 0, 0xc3]);
    let patch = |va: u64| {
        let mut c = lea;
        c[3..7].copy_from_slice(&(((RODATA_VA as i64) - ((va + 7) as i64)) as i32).to_le_bytes());
        c
    };
    let lt = [patch(TEXT_VA), patch(TEXT_VA + 8)].concat();
    let ro_obj = |sy: &[Sym<'_>], tr: &[Rela], rr: &[Rela]| {
        rel_obj(EM_X86_64, (&lea, ".rodata", SHF_ALLOC, ro), sy, (tr, rr))
    };
    let fs = |n, v| sym(n, STB_GLOBAL, STT_FUNC, 1, v, 8);
    let (s2, f1, f2) = (sym("", STB_LOCAL, STT_SECTION, 2, 0, 0), fs("fn_a", 0), fs("fn_b", 0));
    let r32 = [(3, 1, R_X86_64_PC32, -4)];
    let (obj_a, obj_b) = (ro_obj(&[s2, f1], &r32, &[]), ro_obj(&[s2, f2], &r32, &[]));
    let b_sy = [fs("fn_a", TEXT_VA), fs("fn_b", TEXT_VA + 8)];
    let img = |sy: &[Sym<'_>], d| exec_img(EM_X86_64, PAGE_4K, &lt, ro, sy, d);
    let lnk = img(&b_sy, None);
    let chk =
        |l: &[u8], o: &[(&str, &[u8])], n: &[&str], cd, ms| has(&audit(l, o, n, false), cd, ms);
    let chk1 = |o: &[(&str, &[u8])], cd, ms| chk(&lnk, o, &["fn_a"], cd, ms);

    chk(&lnk, &[("a.o", &obj_a), ("b.o", &obj_b)], &["fn_a", "fn_b"], "ICF_ALIASING", "aliases");
    let unowned = [b_sy[0], b_sy[1], sym("unowned_ro", STB_GLOBAL, STT_OBJECT, 2, RODATA_VA, 4)];
    chk(&img(&unowned, None), &[("a.o", &obj_a)], &["fn_a"], "ICF_ALIASING", "unowned");
    let hid = [s2, f1, ("hid_ro", STB_GLOBAL, STT_OBJECT, STV_HIDDEN, 2, 0, 8)];
    chk(
        &img(&b_sy, Some("hid_ro")),
        &[("h.o", &ro_obj(&hid, &r32, &[]))],
        &["fn_a"],
        "DYNSYM_MISMATCH",
        "hidden",
    );
    let ro_r = ro_obj(&[s2, f1], &r32, &[(0, 1, R_X86_64_PC32, 0)]);
    chk1(&[("r.o", &ro_r)], "RODATA_RELOC_UNSUPPORTED", "1 pre-link");
    let sh_u = sym("shared_ro", STB_GLOBAL, STT_OBJECT, 0, 0, 0);
    let sh_d = sym("shared_ro", STB_GLOBAL, STT_OBJECT, 2, 0, 8);
    let obj_u = ro_obj(&[f1, sh_u], &[(3, 2, R_X86_64_PC32, -4)], &[]);
    let obj_d = rel_obj(EM_X86_64, (&[], ".rodata", SHF_ALLOC, ro), &[sh_d], (&[], &[]));
    chk1(
        &[("u.o", &obj_u), ("d1.o", &obj_d), ("d2.o", &obj_d)],
        "RODATA_UNRESOLVABLE",
        "`shared_ro` defined in 2 pre-link objects",
    );
}
