// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_postlink` ELF segment bounds, dynamic reloc
//! and loader-write half-open intervals, RELRO alignment, GOT/PLT boundaries,
//! `.rodata` visibility, `DT_FLAGS` / `SHT_SYMTAB` parsing, and `x86_len`.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        EM_AARCH64, EM_X86_64, ET_DYN, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_RELRO,
        PT_GNU_STACK, PT_LOAD, R_X86_64_GLOB_DAT, R_X86_64_JUMP_SLOT, R_X86_64_PC32,
        R_X86_64_PLT32, R_X86_64_RELATIVE, R_X86_64_REX_GOTPCRELX, SHF_ALLOC, SHF_EXECINSTR,
        SHF_WRITE, SHT_DYNSYM, SHT_NOTE, SHT_PROGBITS, SHT_RELA, SHT_STRTAB, SHT_SYMTAB, STB_LOCAL,
        STT_FUNC, STV_HIDDEN,
    },
    x86_len::pc_rel_disp32_bias,
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const RX: u64 = SHF_ALLOC | SHF_EXECINSTR;
const RW: u64 = SHF_ALLOC | SHF_WRITE;
const REL: u32 = R_X86_64_RELATIVE;
const GDAT: u32 = R_X86_64_GLOB_DAT;
const JSLOT: u32 = R_X86_64_JUMP_SLOT;
const PC32: u32 = R_X86_64_PC32;
const PLT32: u32 = R_X86_64_PLT32;
const GPCREL: u32 = R_X86_64_REX_GOTPCRELX;
const STT_OBJECT: u8 = 1;
const DT_PLTGOT: i64 = 3;
const DT_STRTAB: i64 = 5;
const DT_SYMTAB: i64 = 6;
const DT_RELA: i64 = 7;
const DT_RELASZ: i64 = 8;
const DT_RELAENT: i64 = 9;
const DT_STRSZ: i64 = 10;
const DT_SYMENT: i64 = 11;
const DT_BIND_NOW: i64 = 24;
const DT_FLAGS: i64 = 30;
const DT_TLSDESC_GOT: i64 = 0x6fff_fef7;
const DT_FLAGS_1: i64 = 0x6fff_fffb;

type Cfg = AuditConfig;
type Phdr = (u32, u32, u64, u64, u64, u64, u64);
type RelaRow = (u64, u32, u32, i64);
/// Symbol `(name, bind, sym_type, visibility, shndx, st_value, st_size)`.
type Sym = (&'static str, u8, u8, u8, u16, u64, u64);
/// Section `(name, sh_type, sh_flags, sh_addr, fixed_off, link, info, data)`.
type Sec = (&'static str, u32, u64, u64, Option<usize>, u32, u32, Vec<u8>);

fn fn_s(name: &'static str, bind: u8, shndx: u16, value: u64, size: u64) -> Sym {
    (name, bind, STT_FUNC, 0, shndx, value, size)
}
fn obj_s(name: &'static str, bind: u8, vis: u8, shndx: u16, value: u64, size: u64) -> Sym {
    (name, bind, STT_OBJECT, vis, shndx, value, size)
}
fn sec(name: &'static str, sh_type: u32, flags: u64, addr: u64, data: Vec<u8>) -> Sec {
    (name, sh_type, flags, addr, None, 0, 0, data)
}
fn sec_at(n: &'static str, ty: u32, fl: u64, va: u64, off: usize, data: Vec<u8>) -> Sec {
    (n, ty, fl, va, Some(off), 0, 0, data)
}

fn le32(out: &mut Vec<u8>, words: &[u32]) {
    words.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}
fn le64(out: &mut Vec<u8>, words: &[u64]) {
    words.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}
fn le64_at(dst: &mut [u8], off: usize, vals: &[u64]) {
    for (i, v) in vals.iter().enumerate() {
        dst[off + i * 8..off + (i + 1) * 8].copy_from_slice(&v.to_le_bytes());
    }
}

fn symtab(syms: &[Sym]) -> (Vec<u8>, Vec<u8>, u32) {
    let (mut strs, mut tbl) = (vec![0u8], vec![0u8; 24]);
    for s in syms {
        let off = if s.0.is_empty() { 0 } else { strs.len() as u32 };
        if !s.0.is_empty() {
            strs.extend_from_slice(s.0.as_bytes());
            strs.push(0);
        }
        le32(&mut tbl, &[off]);
        tbl.extend_from_slice(&[(s.1 << 4) | (s.2 & 0x0f), s.3, s.4 as u8, (s.4 >> 8) as u8]);
        le64(&mut tbl, &[s.5, s.6]);
    }
    (tbl, strs, 1 + syms.iter().take_while(|s| s.1 == STB_LOCAL).count() as u32)
}

fn rela(rows: &[RelaRow]) -> Vec<u8> {
    let mut out = Vec::with_capacity(rows.len() * 24);
    for &(off, sym, rtype, add) in rows {
        le64(&mut out, &[off, (u64::from(sym) << 32) | u64::from(rtype), add as u64]);
    }
    out
}

fn dyn_tbl(entries: &[(i64, u64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity((entries.len() + 1) * 16);
    for &(tag, val) in entries.iter().chain([(0i64, 0u64)].iter()) {
        le64(&mut out, &[tag as u64, val]);
    }
    out
}

/// Build an ELF64 image with explicit program headers and trailing `shdrs`.
fn build_elf(m: u16, etype: u16, phs: &[Phdr], mut secs: Vec<Sec>, min_end: usize) -> Vec<u8> {
    let (mut shstr, mut names) = (vec![0u8], Vec::with_capacity(secs.len() + 1));
    for s in &secs {
        names.push(shstr.len() as u32);
        shstr.extend_from_slice(s.0.as_bytes());
        shstr.push(0);
    }
    names.push(shstr.len() as u32);
    shstr.extend_from_slice(b".shstrtab\0");
    secs.push(sec(".shstrtab", SHT_STRTAB, 0, 0, shstr));
    let mut buf = vec![0u8; 64];
    for &(pt, pf, off, va, fsz, msz, al) in phs {
        le32(&mut buf, &[pt, pf]);
        le64(&mut buf, &[off, va, va, fsz, msz, al]);
    }
    buf.resize(buf.len().max(min_end), 0);
    let mut offs = vec![0u64; secs.len()];
    for (i, s) in secs.iter().enumerate() {
        let off = s.4.unwrap_or_else(|| (buf.len() + 7) & !7);
        buf.resize(buf.len().max(off + s.7.len()), 0);
        buf[off..off + s.7.len()].copy_from_slice(&s.7);
        offs[i] = off as u64;
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        let ent = if matches!(s.1, SHT_SYMTAB | SHT_DYNSYM | SHT_RELA) { 24 } else { 0 };
        le32(&mut buf, &[names[i], s.1]);
        le64(&mut buf, &[s.2, s.3, offs[i], s.7.len() as u64]);
        le32(&mut buf, &[s.5, s.6]);
        le64(&mut buf, &[1, ent]);
    }
    let h = &mut buf[..64];
    h[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    h[16..20].copy_from_slice(&u32::to_le_bytes(u32::from(etype) | (u32::from(m) << 16)));
    h[20] = 1;
    le64_at(h, 32, &[if phs.is_empty() { 0 } else { 64 }, shoff]);
    let nsec = secs.len() as u16;
    for (i, w) in [64u16, 56, phs.len() as u16, 64, nsec + 1, nsec].iter().enumerate() {
        h[52 + i * 2..54 + i * 2].copy_from_slice(&w.to_le_bytes());
    }
    buf
}

fn obj_elf(machine: u16, text: &[u8], ro: &[u8], syms: &[Sym], relas: &[RelaRow]) -> Vec<u8> {
    let mut secs = vec![sec(".text", SHT_PROGBITS, RX, 0, text.to_vec())];
    if !ro.is_empty() {
        secs.push(sec(".rodata", SHT_PROGBITS, SHF_ALLOC, 0, ro.to_vec()));
    }
    let si = (secs.len() + 1) as u32;
    let (sb, stb, first) = symtab(syms);
    secs.extend([
        (".symtab", SHT_SYMTAB, 0, 0, None, si + 1, first, sb),
        sec(".strtab", SHT_STRTAB, 0, 0, stb),
    ]);
    if !relas.is_empty() {
        secs.push((".rela.text", SHT_RELA, 0, 0, None, si, 1, rela(relas)));
    }
    build_elf(machine, ET_REL, &[], secs, 0)
}

fn exec_elf(m: u16, tx: Vec<u8>, l: &[Sym], va: u64, f: u64, al: u64, min: usize) -> Vec<u8> {
    let (ls, lst, lf) = symtab(l);
    let phs = [(PT_LOAD, PF_R | PF_X, 0x1000, va, f, f, al), (PT_GNU_STACK, 6, 0, 0, 0, 0, 16)];
    let secs = vec![
        sec_at(".text", SHT_PROGBITS, RX, va, 0x1000, tx),
        (".symtab", SHT_SYMTAB, 0, 0, None, 3, lf, ls),
        sec(".strtab", SHT_STRTAB, 0, 0, lst),
    ];
    build_elf(m, ET_EXEC, &phs, secs, min)
}

/// `ET_DYN` fixture: RX `0x10000` (`.text` `0x10020`), RO `0x20000`
/// (`.rodata` `0x20050`), RW `0x30000` (`PT_DYNAMIC` `0x30200`).
#[derive(Default)]
struct DynCfg {
    text: Vec<u8>,
    ro: Vec<u8>,
    dyn_ent: Vec<(i64, u64)>,
    relas: Vec<RelaRow>,
    dsyms: Vec<Sym>,
    lsyms: Vec<Sym>,
    rw_align: u64,
    rw_sz: u64,
    relro: bool,
    ex_sec: Vec<Sec>,
    ex_phs: Vec<Phdr>,
}

impl DynCfg {
    fn new(text: &[u8], ro: &[u8], lsyms: &[Sym]) -> Self {
        let (rw_align, rw_sz) = (0x1000, 0x1000);
        Self {
            text: text.into(),
            ro: ro.into(),
            lsyms: lsyms.into(),
            rw_align,
            rw_sz,
            ..Self::default()
        }
    }
    fn audit(&self, obj: &[u8], syms: &[&str], cfg: &Cfg) -> AuditReport {
        let (rb, (ds, dst, df)) = (rela(&self.relas), symtab(&self.dsyms));
        let mut dv = vec![
            (DT_STRTAB, 0x20400),
            (DT_STRSZ, dst.len() as u64),
            (DT_SYMTAB, 0x20500),
            (DT_SYMENT, 24),
        ];
        if !rb.is_empty() {
            dv.extend([(DT_RELA, 0x20600), (DT_RELASZ, rb.len() as u64), (DT_RELAENT, 24)]);
        }
        dv.extend_from_slice(&self.dyn_ent);
        let db = dyn_tbl(&dv);
        let mut phs = vec![
            (PT_LOAD, PF_R | PF_X, 0x1000, 0x10000, 0x1000, 0x1000, 0x1000),
            (PT_LOAD, PF_R, 0x2000, 0x20000, 0x1000, 0x1000, 0x1000),
            (PT_LOAD, PF_R | PF_W, 0x3000, 0x30000, self.rw_sz, self.rw_sz, self.rw_align),
            (PT_DYNAMIC, PF_R | PF_W, 0x3200, 0x30200, db.len() as u64, db.len() as u64, 8),
            (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
        ];
        if self.relro {
            phs.push((PT_GNU_RELRO, PF_R, 0x3000, 0x30000, self.rw_sz, self.rw_sz, 1));
        }
        phs.extend(self.ex_phs.iter().copied());
        let (ls, lst, lf) = symtab(&self.lsyms);
        let mut secs = vec![
            sec_at(".text", SHT_PROGBITS, RX, 0x10020, 0x1020, self.text.clone()),
            sec_at(".rodata", SHT_PROGBITS, SHF_ALLOC, 0x20050, 0x2050, self.ro.clone()),
            sec_at(".dynamic", SHT_PROGBITS, RW, 0x30200, 0x3200, db),
            sec_at(".dynstr", SHT_STRTAB, SHF_ALLOC, 0x20400, 0x2400, dst),
            (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x20500, Some(0x2500), 4, df, ds),
            (".rela.dyn", SHT_RELA, SHF_ALLOC, 0x20600, Some(0x2600), 5, 0, rb),
            (".symtab", SHT_SYMTAB, 0, 0, None, 8, lf, ls),
            sec(".strtab", SHT_STRTAB, 0, 0, lst),
        ];
        secs.extend(self.ex_sec.iter().cloned());
        let ph_end = self.ex_phs.iter().map(|p| (p.2 + p.4) as usize).max().unwrap_or(0);
        let min_end = (0x3000 + self.rw_sz as usize).max(ph_end);
        audit_one(&build_elf(EM_X86_64, ET_DYN, &phs, secs, min_end), obj, syms, cfg)
    }
    fn ok(
        &mut self,
        obj: &[u8],
        cfg: &Cfg,
        ent: &[(i64, u64)],
        rel: &[RelaRow],
        ex: Vec<Sec>,
        n: usize,
    ) {
        (self.dyn_ent, self.relas, self.ex_sec) = (ent.to_vec(), rel.to_vec(), ex);
        let rep = self.audit(obj, &["f"], cfg);
        assert!(rep.passed(), "{:?}", rep.findings);
        assert_eq!(rep.symbols[0].relocations_checked, n);
    }
}

fn audit_one(linked: &[u8], obj: &[u8], syms: &[&str], cfg: &Cfg) -> AuditReport {
    let sym = |&n: &&str| ManifestSymbol { name: n.into(), object: None, allow_syscalls: false };
    let mf = Manifest { schema_version: SCHEMA_VERSION, symbols: syms.iter().map(sym).collect() };
    audit_elf(linked, &[ObjectInput { label: "in.o".into(), bytes: obj }], &mf, cfg).unwrap()
}

/// Exact EOF `PT_LOAD`, adjacent verified `.text` symbols without ICF,
/// unnamed `STT_FUNC` filtering, and abutting object `.rela.text` entries.
#[test]
fn eof_pt_load_and_adjacent_text_reloc_icf_edges() {
    let text = vec![0x90u8; 0x18];
    let mut os = vec![fn_s("a", 1, 1, 4, 4), fn_s("b", 1, 1, 8, 4), fn_s("c", 1, 1, 12, 8)];
    os.push(fn_s("d", 1, 1, 20, 4));
    let obj = obj_elf(EM_X86_64, &text, &[], &os, &[(0, 4, PC32, -4), (20, 4, PC32, -4)]);
    let mut ls = vec![fn_s("", 0, 1, 0x10004, 4), fn_s("a", 1, 1, 0x10004, 4)];
    ls.extend([fn_s("b", 1, 1, 0x10008, 4), fn_s("c", 1, 1, 0x1000c, 8)]);
    let mut linked = exec_elf(EM_X86_64, text, &ls, 0x10000, 1, 0x1000, 0);
    let eof_sz = (linked.len() - 0x1000) as u64;
    le64_at(&mut linked, 64 + 32, &[eof_sz, eof_sz]);
    let rep = audit_one(&linked, &obj, &["a", "c", "b"], &Cfg::default());
    assert!(rep.passed(), "eof: {:?}", rep.findings);
}

/// Dynamic relocations and loader writes abutting `.text`, `.rodata`, and
/// `PT_DYNAMIC`; non-pow2 RW `PT_LOAD` `p_align`; empty `.got` outside RELRO.
#[test]
fn adjacent_dyn_relocs_loader_writes_and_relro_alignment_edges() {
    let ro = b"RODATA_8".to_vec();
    let mut otext = vec![0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    otext.resize(0x10, 0x90);
    let os = [fn_s("f", 1, 1, 0, 0x10), obj_s("r", 1, 0, 2, 0, 8)];
    let obj = obj_elf(EM_X86_64, &otext, &ro, &os, &[(3, 2, PC32, -4)]);
    otext[3..7].copy_from_slice(&(0x20050i32 - 0x10027).to_le_bytes());
    let cfg_r = Cfg { require_relro: true, ..Cfg::default() };
    let ls = [fn_s("f", 1, 1, 0x10020, 0x10), obj_s("r", 1, 0, 2, 0x20050, 8)];
    let mut d = DynCfg::new(&otext, &ro, &ls);

    let r1 = [0x10018, 0x10030, 0x20048, 0x20058, 0x301f8, 0x30280].map(|a| (a, 0, REL, 1));
    d.ok(&obj, &Cfg::default(), &[], &r1, vec![], 1);
    d.ok(&obj, &Cfg::default(), &[(DT_PLTGOT, 0x10008), (DT_TLSDESC_GOT, 0x20058)], &[], vec![], 1);
    d.ok(&obj, &Cfg::default(), &[(DT_TLSDESC_GOT, 0x10030), (DT_PLTGOT, 0x20038)], &[], vec![], 1);

    let dyn_end = 0x30200 + dyn_tbl(&[(DT_STRTAB, 0); 6]).len() as u64;
    d.relro = true;
    let ex = vec![
        sec_at(".got", SHT_PROGBITS, RW, 0x30400, 0x3400, vec![0; 16]),
        sec(".got", SHT_PROGBITS, RW, 0x39000, vec![]),
    ];
    d.ok(&obj, &cfg_r, &[(DT_PLTGOT, 0x301e8), (DT_TLSDESC_GOT, dyn_end)], &[], ex, 1);

    (d.dyn_ent, d.ex_sec, d.rw_align, d.rw_sz) = (vec![], vec![], 0x3000, 0x2000);
    let r4 = d.audit(&obj, &["f"], &cfg_r);
    assert!(r4.relro.present);
    assert_eq!(r4.relro.effective_end, Some(0x32000));
    assert!(!r4.findings.iter().any(|f| f.code == "RELRO_INVALID"), "got {:?}", r4.findings);
}

/// Verified x86 GOT slot and PLT stub boundaries, RO `.got.plt` vs RW RELRO
/// `.got`, duplicate `.symtab`-linked `SHT_RELA`, and `DT_FLAGS(0)` failure.
#[test]
fn x86_got_slot_plt_stub_and_bind_now_boundaries() {
    let mut otext = vec![0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0, 0xc3];
    otext.resize(0x10, 0x90);
    let (es, ef) = (obj_s("es", 1, 0, 0, 0, 0), fn_s("ef", 1, 0, 0, 0));
    let os = [fn_s("f", 1, 1, 0, 0x10), es, ef];
    let obj = obj_elf(EM_X86_64, &otext, &[], &os, &[(3, 2, GPCREL, -4), (8, 3, PLT32, -4)]);
    otext[3..7].copy_from_slice(&(0x30408i32 - 0x10027).to_le_bytes());
    otext[8..12].copy_from_slice(&(0x10100i32 - 0x1002c).to_le_bytes());
    let mk_plt = |va: i32| {
        let mut b = vec![0xff, 0x25, 0, 0, 0, 0];
        b[2..6].copy_from_slice(&(va - 0x10106).to_le_bytes());
        b
    };
    let wrap = |va: u64, s: u32, t: u32| [(va - 8, 0, REL, 1), (va, s, t, 0), (va + 8, 0, REL, 1)];
    let mut rel_got = wrap(0x30408, 1, GDAT).to_vec();
    rel_got.extend(wrap(0x30508, 2, JSLOT));
    let mut rel_ro = vec![(0x30408, 1, GDAT, 0)];
    rel_ro.extend(wrap(0x20808, 2, GDAT));
    let dup = rela(&[(0x30408, 2, GDAT, 0)]);
    let mk_ex = |plt: Vec<u8>, ro_gp: bool, with_dup: bool| {
        let (fl, va, off) =
            if ro_gp { (SHF_ALLOC, 0x207e0, 0x27e0) } else { (RW, 0x304e0, 0x34e0) };
        let mut s = vec![
            sec_at(".plt", SHT_PROGBITS, RX, 0x10100, 0x1100, plt),
            sec_at(".got", SHT_PROGBITS, RW, 0x303e0, 0x33e0, vec![0; 0x60]),
            sec_at(".got.plt", SHT_PROGBITS, fl, va, off, vec![0; 0x60]),
        ];
        if with_dup {
            s.push((".rela.dup", SHT_RELA, SHF_ALLOC, 0x20900, Some(0x2900), 7, 0, dup.clone()));
        }
        s
    };
    let cfg = Cfg { require_relro: true, ..Cfg::default() };
    let mut d = DynCfg::new(&otext, &[], &[fn_s("f", 1, 1, 0x10020, 0x10), es, ef]);
    (d.dsyms, d.relro) = (vec![es, ef], true);

    let e1 = [(DT_BIND_NOW, 0), (DT_PLTGOT, 0x303f0), (DT_TLSDESC_GOT, 0x30410)];
    let base_got = [(0x30408, 1, GDAT, 0), (0x30508, 2, JSLOT, 0)];
    d.ok(&obj, &cfg, &[(DT_BIND_NOW, 0)], &rel_got, mk_ex(mk_plt(0x30508), false, true), 2);
    d.ok(&obj, &cfg, &e1, &base_got, mk_ex(mk_plt(0x30508), false, false), 2);
    let e2 = [(DT_PLTGOT, 0x207f0), (DT_TLSDESC_GOT, 0x20810)];
    let base_ro = [(0x30408, 1, GDAT, 0), (0x20808, 2, GDAT, 0)];
    d.ok(&obj, &cfg, &[], &rel_ro, mk_ex(mk_plt(0x20808), true, false), 2);
    d.ok(&obj, &cfg, &e2, &base_ro, mk_ex(mk_plt(0x20808), true, false), 2);

    (d.dyn_ent, d.relas, d.ex_sec) =
        (vec![(DT_FLAGS, 0), (DT_FLAGS_1, 0)], rel_got, mk_ex(mk_plt(0x30508), false, false));
    let rl = d.audit(&obj, &["f"], &cfg);
    assert!(rl.findings.iter().any(|f| f.message.contains("eagerly-bound")), "{:?}", rl.findings);
}

/// Hidden/local `.rodata` symbol checks, non-property `SHT_NOTE`, straddling
/// `0f 05` relocation mask, and AArch64 `svc` byte offset `idx * 4`.
#[test]
fn rodata_visibility_note_and_syscall_scan_edges() {
    let ro = b"HID_DATALOC_DATA".to_vec();
    let mut otext =
        vec![0x48, 0x8d, 0x05, 0, 0, 0, 0, 0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xe8, 0, 0, 0, 0, 0x05];
    let h = STV_HIDDEN;
    let mut osyms =
        vec![obj_s("lr", 0, 0, 2, 8, 8), fn_s("f", 1, 1, 0, 20), obj_s("hr", 1, h, 2, 0, 8)];
    osyms.push(fn_s("tf", 1, 0, 0, 0));
    let orel = [(3, 3, PC32, -4), (10, 1, PC32, -4), (15, 4, PLT32, -4)];
    let obj = obj_elf(EM_X86_64, &otext, &ro, &osyms, &orel);
    otext[3..7].copy_from_slice(&(0x20050i32 - 0x10027).to_le_bytes());
    otext[10..14].copy_from_slice(&(0x20058i32 - 0x1002e).to_le_bytes());
    let disp_hi_0f: i32 = 0x0f00_0000;
    otext[15..19].copy_from_slice(&disp_hi_0f.to_le_bytes());
    let t_va = 0x10033u64.wrapping_add(disp_hi_0f as u64);
    let mut lsyms = vec![fn_s("f", 1, 1, 0x10020, 20), obj_s("hr", 1, h, 2, 0x20050, 8)];
    lsyms.extend([obj_s("og", 1, 0, 2, 0x200f0, 4), fn_s("tf", 1, 10, t_va, 4)]);
    lsyms.push(fn_s("lr", 1, 0, 0, 0));
    let note = vec![4, 0, 0, 0, 4, 0, 0, 0, 1, 0, 0, 0, b'G', b'N', b'U', 0, 0, 0, 0, 0];
    let mut d = DynCfg::new(&otext, &ro, &lsyms);
    d.dsyms = vec![fn_s("od", 1, 1, 0x10100, 4)];
    d.ex_phs = vec![(PT_LOAD, PF_R | PF_X, 0x4000, t_va & !0xfff, 0x1000, 0x1000, 0x1000)];
    d.ex_sec = vec![
        sec_at(".note.abi", SHT_NOTE, SHF_ALLOC, 0x20200, 0x2200, note),
        sec_at(".text.tf", SHT_PROGBITS, RX, t_va, 0x4000 + (t_va as usize & 0xfff), vec![0xc3; 4]),
    ];
    let rep = d.audit(&obj, &["f"], &Cfg::default());
    assert!(rep.passed() && !rep.gnu_properties.present, "vis: {:?}", rep.findings);
    let vas: Vec<u64> = rep.rodata_checks.iter().filter(|c| c.ok).map(|c| c.linked_va).collect();
    assert_eq!((rep.symbols[0].relocations_checked, rep.rodata_checks.len()), (3, 2));
    assert!(vas == [0x20050, 0x20058] || vas == [0x20058, 0x20050], "{:?}", rep.rodata_checks);

    let mut aa = Vec::new();
    le32(&mut aa, &[0xd503_201f, 0xd400_0001]);
    let aobj = obj_elf(EM_AARCH64, &aa, &[], &[fn_s("aa", 1, 1, 0, 8)], &[]);
    let aelf =
        exec_elf(EM_AARCH64, aa, &[fn_s("aa", 1, 1, 0x11000, 8)], 0x11000, 0x1000, 0x10000, 0x2000);
    let af = audit_one(&aelf, &aobj, &["aa"], &Cfg::default()).findings;
    assert_eq!(af.len(), 1, "{af:?}");
    assert!(
        af[0].code == "FORBIDDEN_SYSCALL_INSN" && af[0].message.contains("+0x4 (va 0x11004)"),
        "{af:?}"
    );
}

/// Reject `0x67` address-size override and preserve 32-bit `mov` imm width
/// under non-`REX.W` prefixes (`0x40`) in `pc_rel_disp32_bias`.
#[test]
fn x86_len_rejects_addr_override_and_preserves_rex_imm32() {
    assert_eq!(pc_rel_disp32_bias(&[0x67, 0x48, 0x8b, 0x05, 0, 0, 0, 0], 4), None);
    assert_eq!(pc_rel_disp32_bias(&[0x40, 0xb8, 1, 2, 3, 4, 0x8b, 0x05, 0, 0, 0, 0], 8), Some(-4));
}
