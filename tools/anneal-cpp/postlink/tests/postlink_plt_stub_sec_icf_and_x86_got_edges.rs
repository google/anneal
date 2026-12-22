// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_postlink::audit_elf`: x86 GOT slot bounds/overlaps,
//! `.plt.got`/`.plt.sec` stubs, `is_section_rodata`, cross-object `.rodata`,
//! and `audit_section_rodata_icf`.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        EM_AARCH64, EM_X86_64, ET_DYN, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_RELRO,
        PT_GNU_STACK, PT_LOAD, R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_PREL_PG_HI21,
        R_X86_64_GLOB_DAT, R_X86_64_GOTPCREL, R_X86_64_JUMP_SLOT, R_X86_64_PC32, R_X86_64_PLT32,
        R_X86_64_RELATIVE, R_X86_64_REX_GOTPCRELX, R_X86_64_TLSDESC, SHF_ALLOC, SHF_COMPRESSED,
        SHF_EXECINSTR, SHF_WRITE, SHT_DYNSYM, SHT_PROGBITS, SHT_RELA, SHT_STRTAB, SHT_SYMTAB,
        STB_LOCAL, STT_FUNC, STT_NOTYPE, STT_SECTION, STV_HIDDEN, STV_INTERNAL,
    },
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const A: u64 = SHF_ALLOC;
const AW: u64 = A | SHF_WRITE;
const RX: u32 = PF_R | PF_X;
const RW: u32 = PF_R | PF_W;
const GD: u32 = R_X86_64_GLOB_DAT;
const JS: u32 = R_X86_64_JUMP_SLOT;
const HI: u64 = 0xffff_ffff_8000_1000;
// Tuple fields: Sym(name, bind, type, other, shndx, va, size),
// Sec(name, type, flags, addr, off, link, info, data),
// Phdr(type, flags, off, va, filesz, memsz, align), R(off, sym, rtype, addend),
// Dyn(rela.dyn, rela.plt, rela.ex, df_bind_now, extra_dt_tags).
type Sym = (&'static str, u8, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, usize, u32, u32, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);
type R = (u64, u32, u32, i64);
type Dyn<'a> = (&'a [R], &'a [R], &'a [R], bool, &'a [(i64, u64)]);
macro_rules! p {
    ($b:expr; $($v:expr),+) => {{
        let b: &mut Vec<u8> = &mut $b;
        $(b.extend_from_slice(&$v.to_le_bytes());)+
    }};
}
fn gfn(n: &'static str, v: u64, z: u64) -> Sym {
    (n, 1, STT_FUNC, 0, 1, v, z)
}
fn gob(n: &'static str, sh: u16, v: u64, z: u64) -> Sym {
    (n, 1, 1, 0, sh, v, z)
}
fn pb(n: &'static str, f: u64, a: u64, o: usize, d: Vec<u8>) -> Sec {
    (n, SHT_PROGBITS, f, a, o, 0, 0, d)
}
fn rela(rows: &[R]) -> Vec<u8> {
    let mut d = Vec::with_capacity(rows.len() * 24);
    rows.iter().for_each(|&(o, s, t, a)| p!(d; o, (u64::from(s) << 32) | u64::from(t), a as u64));
    d
}
fn rt(rows: &[R]) -> Sec {
    (".rela.text", SHT_RELA, 0, 0, 0, 2, 1, rela(rows))
}
fn symtab(syms: &[Sym]) -> [Vec<u8>; 2] {
    let (mut st, mut out) = (vec![0u8], vec![0u8; 24]);
    for &(nm, b, t, o, sh, v, z) in syms {
        let off = if nm.is_empty() { 0 } else { st.len() as u32 };
        (!nm.is_empty()).then(|| st.extend([nm.as_bytes(), &[0]].concat()));
        p!(out; off, (b << 4) | (t & 0xf), o, sh, v, z);
    }
    [out, st]
}
fn mk(em: (u16, u16), phs: &[Phdr], t: &[u8], tva: u64, sy: &[Sym], ex: Vec<Sec>) -> Vec<u8> {
    let ([sb, stb], toff) = (symtab(sy), if phs.is_empty() { 0 } else { 0x1000 });
    let si = 1 + sy.iter().take_while(|s| s.1 == STB_LOCAL).count() as u32;
    let mut secs = vec![
        pb(".text", A | SHF_EXECINSTR, tva, toff, t.to_vec()),
        (".symtab", SHT_SYMTAB, 0, 0, 0, 3, si, sb),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, stb),
    ];
    secs.extend(ex);
    let (mut shs, mut nof, mut offs) = (vec![0u8], vec![], vec![]);
    for s in &secs {
        nof.push(shs.len() as u32);
        shs.extend(s.0.as_bytes());
        shs.push(0);
    }
    nof.push(shs.len() as u32);
    shs.extend(b".shstrtab\0");
    secs.push((".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 0, shs));
    let mut buf = vec![0u8; 64];
    phs.iter().for_each(|&(pt, pf, o, va, f, m, a)| p!(buf; pt, pf, o, va, va, f, m, a));
    for s in &secs {
        let o = if s.4 > 0 { s.4 } else { (buf.len() + 7) & !7 };
        offs.push(o as u64);
        buf.resize((o + s.7.len()).max(buf.len()), 0);
        buf[o..o + s.7.len()].copy_from_slice(&s.7);
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend([0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        let m = matches!(s.1, SHT_SYMTAB | SHT_DYNSYM | SHT_RELA);
        let e = (u64::from(m) * 24).max(u64::from(s.0 == ".dynamic") * 16);
        p!(buf; nof[i], s.1, s.2, s.3, offs[i], s.7.len() as u64, s.5, s.6, 8u64, e);
    }
    let ((pe, po), n) = (if phs.is_empty() { (0u16, 0u64) } else { (56, 64) }, secs.len() as u16);
    let mut h = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    p!(h; em.0, em.1, 1u32, tva, po, shoff, 0u32, 64u16, pe, phs.len() as u16, 64u16, n + 1, n);
    buf[..64].copy_from_slice(&h);
    buf
}
fn o86(t: &[u8], s: &[Sym], ex: Vec<Sec>) -> Vec<u8> {
    mk((ET_REL, EM_X86_64), &[], t, 0, s, ex)
}
fn e86(va: u64, t: &[u8], ls: &[Sym], rs: Option<(u32, Sec)>) -> Vec<u8> {
    let s0 = (PT_LOAD, RX, 0x1000, va, t.len() as u64, t.len() as u64, 0x1000);
    let (mut p, mut lx) = (vec![s0, (PT_GNU_STACK, RW, 0, 0, 0, 0, 16)], vec![]);
    if let Some((f, s)) = rs {
        let z = 8.max(s.7.len() as u64);
        p.push((PT_LOAD, f, 0x2000, s.3, z, z, 0x1000));
        lx.push(s);
    }
    mk((ET_EXEC, EM_X86_64), &p, t, va, ls, lx)
}
fn go(lnk: &[u8], objs: &[&[u8]], rr: bool) -> AuditReport {
    let ins: Vec<_> = objs.iter().map(|b| ObjectInput { label: "o".into(), bytes: b }).collect();
    let sym = ManifestSymbol { name: "foo".into(), object: None, allow_syscalls: false };
    let mf = Manifest { schema_version: SCHEMA_VERSION, symbols: vec![sym] };
    audit_elf(lnk, &ins, &mf, &AuditConfig { require_relro: rr, ..Default::default() }).unwrap()
}
fn gd(
    (em, tva): (u16, u64),
    t: (&[u8], &[Sym], &[Sym]),
    d: Dyn<'_>,
    p: (&[Phdr], Vec<Sec>, &[u8], bool),
) -> AuditReport {
    let (rb, db, al): (u64, u64, u64) =
        if em == EM_AARCH64 { (0x2_2000, 0x3_3000, 0x1_0000) } else { (0x2000, 0x3000, 0x1000) };
    let ([dsb, dstr], rdb, jmb, mut dy) = (symtab(t.2), rela(d.0), rela(d.1), vec![]);
    p!(dy; 5u64, rb + 0x160, 6u64, rb + 0x100, 10u64, dstr.len() as u64, 11u64, 24u64);
    (!rdb.is_empty()).then(|| p!(dy; 7u64, rb + 0x200, 8u64, rdb.len() as u64, 9u64, 24u64));
    (!jmb.is_empty()).then(|| p!(dy; 23u64, rb + 0x300, 2u64, jmb.len() as u64, 20u64, 7u64));
    d.3.then(|| p!(dy; 24u64, 0u64));
    d.4.iter().for_each(|&(k, v)| p!(dy; k as u64, v));
    p!(dy; 0u64, 0u64);
    let mut phs = vec![
        (PT_LOAD, RX, 0x1000, tva, 16, 16, al),
        (PT_LOAD, PF_R, 0x2000, rb, 0x400, 0x400, al),
        (PT_DYNAMIC, RW, 0x3100, db + 0x100, dy.len() as u64, dy.len() as u64, 8),
        (PT_GNU_STACK, RW, 0, 0, 0, 0, 16),
    ];
    phs.extend_from_slice(p.0);
    let (di, mut pre) = ((4 + p.1.len()) as u32, p.1);
    pre.extend([
        (".dynsym", SHT_DYNSYM, A, rb + 0x100, 0x2100, di + 1, 1, dsb),
        (".dynstr", SHT_STRTAB, A, rb + 0x160, 0x2160, 0, 0, dstr),
        (".rela.dyn", SHT_RELA, A, rb + 0x200, 0x2200, di, 0, rdb),
        (".rela.plt", SHT_RELA, A, rb + 0x300, 0x2300, di, 0, jmb),
        pb(".dynamic", AW, db + 0x100, 0x3100, dy),
    ]);
    (!d.2.is_empty())
        .then(|| pre.push((".rela.ex", SHT_RELA, A, rb + 0x380, 0x2380, di, 0, rela(d.2))));
    go(&mk((ET_DYN, em), &phs, t.0, tva, t.1, pre), &[p.2], p.3)
}
fn fail(r: &AuditReport, c: &str, s: &str) {
    let m = r.findings.iter().find(|f| f.code == c && f.message.contains(s));
    assert!(m.is_some_and(|f| f.symbol.as_deref() == Some("foo")), "{c}/{s}: {:?}", r.findings);
}

#[test]
fn x86_got_slot_decode_bounds_segment_and_overlap_edges() {
    let (mov, ext) = ([0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3], ("ext", 1, STT_FUNC, 0, 0, 0, 0));
    let (call, gp, gl) =
        ([0xe8, 0, 0, 0, 0, 0xc3, 0xc3, 0xc3], R_X86_64_REX_GOTPCRELX, R_X86_64_GOTPCREL);
    let run_c = |case: usize| {
        let (mut ot, mut gt, mut ra, mut ro, mut lva, mut d) =
            (&mov[..], gp, -4, 3, 0x1000, 0x1ff9i32);
        let (mut gn, mut gf, mut gsz, mut gpf) = (".got", A, 8usize, PF_R);
        match case {
            0 => {}
            1 => (ot, gt, ro, d) = (&call, gl, 1, 0x1ffb),
            2 => ra = -5,
            3 => d = -0x2000,
            4 => (lva, d) = (HI, 0x7fff_eff7),
            5 => gn = ".got.plt",
            6 => gf = 0,
            7 => gsz = 4,
            8 => (gsz, d) = (16, 0x1ffd),
            9 => gpf = RX,
            _ => gpf = PF_W,
        }
        let o = o86(ot, &[gfn("foo", 0, 8), ext], vec![rt(&[(ro as u64, 2, gt, ra)])]);
        let mut lt = ot.to_vec();
        lt[ro..ro + 4].copy_from_slice(&d.to_le_bytes());
        lt.resize(0x40, 0xc3);
        let mut gb = vec![0u8; gsz];
        (gsz >= 8).then(|| gb[..8].copy_from_slice(&(lva + 0x20).to_le_bytes()));
        let ls = [gfn("foo", lva, 8), gfn("ext", lva + 0x20, 1)];
        go(&e86(lva, &lt, &ls, Some((gpf, pb(gn, gf, 0x3000, 0x2000, gb)))), &[&o], false)
    };
    let ok = run_c(0);
    assert!(ok.passed() && ok.symbols[0].relocations_checked == 1);
    let subs = ["decodable RIP", "!= RIP-relative pc_bias=-4", "VA underflow", "VA overflow"];
    let (dflt, g) = ("outside an 8-byte-aligned readable .got slot", "X86_GOT_SLOT_INVALID");
    (1..=10).for_each(|i| fail(&run_c(i), g, subs.get(i - 1).copied().unwrap_or(dflt)));
    let o = o86(&mov, &[gfn("foo", 0, 8), ext], vec![rt(&[(3, 2, gp, -4)])]);
    let rdyn = |off: i32, er: &[R], tags: &[(i64, u64)]| {
        let mut lt = mov.to_vec();
        lt[3..7].copy_from_slice(&off.to_le_bytes());
        let rd = [(0x3000 + (off - 0x1ff9) as u64, 1, GD, 0)];
        let ph = [
            (PT_LOAD, RW, 0x3000, 0x3000, 0x200, 0x1000, 0x1000),
            (PT_GNU_RELRO, PF_R, 0x3000, 0x3000, 0x1000, 0x1000, 1),
        ];
        let (ls, pre) =
            ([gfn("foo", 0x1000, 8)], vec![pb(".got", AW, 0x3000, 0x3000, vec![0; 0x30])]);
        let (d, p) = ((&rd[..], &[][..], er, false, tags), (&ph[..], pre, &o[..], false));
        gd((EM_X86_64, 0x1000), (&lt, &ls, &[ext]), d, p)
    };
    assert!(rdyn(0x2019, &[], &[(3, 0x3000)]).passed());
    fail(&rdyn(0x1ff9, &[(0x3000, 1, GD, 8)], &[]), g, "non-PT_DYNAMIC section relocation");
    fail(&rdyn(0x2009, &[], &[(3, 0x3000)]), g, "DT_PLTGOT[0..3]");
    fail(&rdyn(0x2019, &[], &[(0x6fff_fef7, 0x3020)]), g, "DT_TLSDESC_GOT");
}

#[test]
fn x86_plt_stub_got_relro_loader_and_binding_edges() {
    let (call, ext) = ([0xe8, 0, 0, 0, 0, 0xc3], ("ext", 1, STT_FUNC, 0, 0, 0, 0));
    let o = o86(&call, &[gfn("foo", 0, 6), ext], vec![rt(&[(1, 2, R_X86_64_PLT32, -4)])]);
    let rp = |c: usize| {
        let (mut lva, mut sva, mut sn, mut sf, mut ppf, mut sm, mut sd) =
            (0x1000u64, 0x4000u64, ".plt.got", A | SHF_EXECINSTR, RX, 0u8, -0xfe6i32);
        let (mut gn, mut gf, mut gpf, mut rr, mut rq) = (".got", A, PF_R, false, false);
        let (gr, sr, g3) = ([(0x3020, 1, GD, 0)], [(0x3020, 1, JS, 0)], Some(0x3000));
        let sec = (".plt.sec", ".got.plt", AW, RW, &[][..], &sr[..]);
        let (mut rd, mut jm, mut er, mut now, mut pg): (&[R], &[R], &[R], _, _) =
            (&gr, &[], &[], false, None);
        match c {
            0 => (sm, sd, gf, gpf, rr, rq, pg) = (1, -0xfea, AW, RW, true, true, g3),
            1 => ((sn, gn, gf, gpf, rd, jm), (sm, sd, now)) = (sec, (8, -0xfe7, true)),
            2 => ppf = PF_R,
            3 => ppf = RW | PF_X,
            4 => sm = 3,
            5 => sm = 5,
            6 => sn = ".plt.bad",
            7 => sf = 0,
            8 => (sva, sd) = (0x100, -0x200),
            9 => (lva, sva, sd) = (HI - 0x1000, HI + 0x3000, 0x7fff_bff8),
            10 => (lva, sva, sd) = (HI - 0x1000, HI + 0x3000, 0x7fff_c000),
            11 => (sd, rd) = (-0xfe2, &[(0x3024, 1, GD, 0)]),
            12 => gn = ".data",
            13 => gf = 0,
            14 => gpf = RX,
            15 => (sd, rd, gpf) = (0xffa, &[(0x5000, 1, GD, 0)], PF_W),
            16 => (gn, gf, gpf, rq) = (".got.plt", AW, RW, true),
            17 => (sd, rd, pg) = (-0xff6, &[(0x3010, 1, GD, 0)], g3),
            18 => er = &[(0x3020, 1, GD, 4)],
            19 => (jm, now) = (&sr, true),
            20 => (sn, gn, gf, gpf, rd, jm) = sec,
            21 => (rd, jm, now) = (&[], &[(0x3020, 1, JS, 8)], true),
            22 => rd = &[(0x3018, 1, R_X86_64_TLSDESC, 0)],
            23 => rd = &[(0x3020, 0, R_X86_64_RELATIVE, 0x1020)],
            _ => {}
        }
        let mut lt = call.to_vec();
        lt[1..5].copy_from_slice(&(sva.wrapping_sub(lva + 5) as i32).to_le_bytes());
        let i = usize::from(sm == 1) * 2 + usize::from(sm == 8);
        let mut stub = [&[][..], &[0xf2], &[0xf3, 0x0f, 0x1e, 0xfa]][i].to_vec();
        let b = sd.to_le_bytes();
        let op = [if sm == 3 { 0x90 } else { 0xff }, if sm == 3 { 0x90 } else { 0x25 }];
        let full = [op[0], op[1], b[0], b[1], b[2], b[3]];
        stub.extend(&full[..if sm == 5 { 3 } else { 6 }]);
        let (sl, poff) = (stub.len() as u64, 0x4000 | (sva as usize & 0xfff));
        let ga = if c == 15 { 0x5000 } else { 0x3000 };
        let g = (PT_LOAD, gpf, ga as u64, ga as u64, 0x200, 0x1000, 0x1000);
        let mut ph = vec![(PT_LOAD, ppf, poff as u64, sva, sl, sl, 0x1000), g];
        ph.extend((c == 15).then_some((PT_LOAD, RW, 0x3000, 0x3000, 0x200, 0x200, 0x1000)));
        ph.extend(rr.then_some((PT_GNU_RELRO, PF_R, 0x3000, 0x3000, 0x1000, 0x1000, 1)));
        let tags: Vec<_> = pg.into_iter().map(|v| (3, v)).collect();
        let pre = vec![pb(sn, sf, sva, poff, stub), pb(gn, gf, ga as u64, ga, vec![0; 0x30])];
        let (d, p) = ((rd, jm, er, now, &tags[..]), (&ph[..], pre, &o[..], rq));
        gd((EM_X86_64, lva), (&lt, &[gfn("foo", lva, 6)], &[ext]), d, p)
    };
    // Verify RELRO+endbr (0), .plt.sec (1), and unmutated default base (24).
    assert!(rp(0).passed() && rp(1).passed() && rp(24).passed());
    (2..=23).for_each(|c| fail(&rp(c), "X86_DISP32_MISMATCH", "PT_DYNAMIC PLT stub"));
}

#[test]
fn rodata_flags_cross_object_origin_and_non_rigid_overlap_edges() {
    let (lea1, pc, ru) =
        ([0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3], R_X86_64_PC32, "RODATA_UNRESOLVABLE");
    let mut lt = lea1.to_vec();
    lt[3..7].copy_from_slice(&0x0ff9i32.to_le_bytes());
    let run = |objs: &[&[u8]], ls: &[Sym], ro: Vec<u8>| {
        go(&e86(0x1000, &lt, ls, Some((PF_R, pb(".rodata", A, 0x2000, 0x2000, ro)))), objs, false)
    };
    let rsec = |st: u32, sf: u64, lb: Vec<u8>| {
        let ex = vec![(".ro.x", st, sf, 0, 0, 0, 0, vec![1; 4]), rt(&[(3, 2, pc, -4)])];
        let o = o86(&lea1, &[gfn("foo", 0, 8), gob("r", 4, 0, 4)], ex);
        run(&[&o], &[gfn("foo", 0x1000, 8), gob("r", 4, 0x2000, 4)], lb)
    };
    assert!(rsec(SHT_PROGBITS, A, vec![1; 4]).rodata_checks.len() == 1);
    let p = SHT_PROGBITS;
    for (st, sf) in [(8, A), (p, AW), (p, A | SHF_EXECINSTR), (p, 0)] {
        let r = rsec(st, sf, vec![9; 4]);
        assert!(r.passed() && r.rodata_checks.is_empty());
    }
    fail(&rsec(SHT_PROGBITS, A | SHF_COMPRESSED, vec![1; 4]), ru, "cannot read object .rodata");
    let uo = o86(&lea1, &[gfn("foo", 0, 8), gob("xr", 0, 0, 0)], vec![rt(&[(3, 2, pc, -4)])]);
    let mk_d = |sf: u64| o86(&[0xc3], &[gob("xr", 4, 0, 4)], vec![pb(".ro", sf, 0, 0, vec![7; 4])]);
    let (bro, brw, ls) = (mk_d(A), mk_d(AW), [gfn("foo", 0x1000, 8), gob("xr", 4, 0x2000, 4)]);
    assert_eq!(run(&[&uo, &bro], &ls, vec![7; 4]).rodata_checks.len(), 1);
    fail(&run(&[&uo, &bro], &ls, vec![8; 4]), "RODATA_MISMATCH", "SHA-256 mismatch");
    let rrw = run(&[&uo, &brw], &ls, vec![8; 4]);
    assert!(rrw.passed() && rrw.rodata_checks.is_empty());
    fail(&run(&[&uo, &bro, &bro], &ls, vec![7; 4]), ru, "defined in 2 pre-link");
    let lea2 = [lea1.as_slice(), lea1.as_slice()].concat();
    let rpair = |same: bool, d2: i32| {
        let mut os = vec![("", 0, STT_SECTION, 0, 4, 0, 0), gfn("foo", 0, 16)];
        let mut ox = vec![pb(".ro.a", A, 0, 0, vec![0; 8])];
        if !same {
            os.insert(1, ("", 0, 3, 0, 5, 0, 0));
            ox.push(pb(".ro.b", A, 0, 0, vec![0; 8]));
        }
        ox.push(rt(&[(3, 1, pc, -4), (11, if same { 1 } else { 2 }, pc, -4)]));
        let (o, mut t2) = (o86(&lea2, &os, ox), lea2.clone());
        t2[3..7].copy_from_slice(&0x0ff9i32.to_le_bytes());
        t2[11..15].copy_from_slice(&d2.to_le_bytes());
        let ro = Some((PF_R, pb(".rodata", A, 0x2000, 0x2000, vec![0; 16])));
        go(&e86(0x1000, &t2, &[gfn("foo", 0x1000, 16)], ro), &[&o], false)
    };
    let a = "aliases distinct pre-link .rodata";
    assert!(rpair(true, 0x0ff1).passed());
    fail(&rpair(true, 0x0ff2), "ICF_ALIASING", a);
    fail(&rpair(false, 0x0ff1), "ICF_ALIASING", a);
    let ex = vec![pb(".ro", A, 0, 0, vec![1; 8]), rt(&[(3, 1, pc, -4)])];
    let ov_o = o86(&lea1, &[("", 0, STT_SECTION, 0, 4, 0, 0), gfn("foo", 0, 8)], ex);
    let mut ov_lt = lea1.to_vec();
    ov_lt[3..7].copy_from_slice(&0x7fff_eff7i32.to_le_bytes());
    fail(&go(&e86(HI, &ov_lt, &[gfn("foo", HI, 8)], None), &[&ov_o], false), ru, "overflow");
}

#[test]
fn section_rodata_icf_budget_dynsym_and_aarch64_mapping_edges() {
    let o_t = [0, 0, 0, 0x90, 0, 0, 0, 0x91, 0xc0, 0x03, 0x5f, 0xd6];
    let l_t = [0x80, 0, 0, 0xb0, 0, 0, 0, 0x91, 0xc0, 0x03, 0x5f, 0xd6];
    let os = [
        ("", 0, STT_SECTION, 0, 4, 0, 0),
        ("l_loc", 0, 1, 0, 4, 0, 0),
        gfn("foo", 0, 12),
        gob("g_pub", 4, 0, 4),
        ("g_hid", 1, 1, STV_HIDDEN, 4, 4, 4),
    ];
    let rels = rt(&[(0, 1, R_AARCH64_ADR_PREL_PG_HI21, 0), (4, 1, R_AARCH64_ADD_ABS_LO12_NC, 0)]);
    let o =
        mk((ET_REL, EM_AARCH64), &[], &o_t, 0, &os, vec![pb(".rodata", A, 0, 0, vec![5; 8]), rels]);
    let (va, l) = (0x2_2000u64, |n, t, sh, v, z| (n, 0u8, t, 0u8, sh, v, z));
    let run_arm = |lsyms: &[Sym], ds: &[Sym]| {
        let b0 = [l("$x", 0, 1, va, 0), l("$d.0", 0, 4, va, 0), l("s", 3, 4, va, 4)];
        let b1 = [l("f", 4, 0, va, 4), gob("u", 0, va, 4), gob("lo", 4, va - 4, 0)];
        let b2 = [gob("at_end", 4, va + 8, 0), gfn("foo", 0x1_1000, 12)];
        let mut ls = [b0.as_slice(), &b1, &b2, lsyms].concat();
        ls.sort_by_key(|s| if s.1 == STB_LOCAL { 0 } else { 1 });
        let ph = [(PT_LOAD, RW, 0x3000, 0x3_3000, 0x200, 0x200, 0x1_0000)];
        let pre = vec![pb(".rodata", A, va, 0x2000, vec![5; 8])];
        let d = (&[][..], &[][..], &[][..], false, &[][..]);
        gd((EM_AARCH64, 0x1_1000), (&l_t, &ls, ds), d, (&ph, pre, &o, false))
    };
    let ok_ls = [l("l_loc", 1, 4, va, 0), l("g_hid", 1, 4, va + 4, 4), gob("g_pub", 4, va, 0)];
    let ok_ds = [gob("g_pub", 4, va, 4)];
    assert!(run_arm(&ok_ls, &ok_ds).passed());
    let bd = [("g_hid", 1, 1, STV_INTERNAL, 4, va + 4, 4)];
    fail(&run_arm(&ok_ls, &bd), "DYNSYM_MISMATCH", "must not appear in .dynsym");
    let cases: &[(&[Sym], &[Sym])] = &[
        (&ok_ls, &[("$d", 0, STT_NOTYPE, 0, 4, va, 0)]),
        (&[gob("z_in", 4, va + 4, 0)], &ok_ds),
        (&[gob("part", 4, va - 4, 6)], &ok_ds),
        (&ok_ls, &[("g_pub", 0, 1, 0, 4, va, 4)]),
        (&[gob("l_loc", 4, va, 0)], &ok_ds),
        (&[gob("g_pub", 4, va, 8)], &ok_ds),
        (&[gob("g_pub", 4, va, 4), gob("g_pub", 4, va, 4)], &ok_ds),
    ];
    let msg = "overlaps unowned linked symbol";
    cases.iter().for_each(|&(ls, ds)| fail(&run_arm(ls, ds), "ICF_ALIASING", msg));
}
