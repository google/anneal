// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge coverage for `anneal_postlink`: `Elf64::parse` headers/`PN_XNUM`/
//! `.shstrtab`, `PT_GNU_PROPERTY` alignment/RO/padding, `PT_DYNAMIC` table
//! and symbol/reloc parity, and `PT_LOAD`/GOT/PLT alignment and overlap checks.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        Elf64, EM_AARCH64, EM_X86_64, ET_DYN, ET_EXEC, ET_REL, GNU_PROPERTY_AARCH64_FEATURE_1_AND,
        NT_GNU_PROPERTY_TYPE_0, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_PROPERTY, PT_GNU_STACK,
        PT_LOAD, R_X86_64_GLOB_DAT, R_X86_64_PLT32, R_X86_64_RELATIVE, R_X86_64_REX_GOTPCRELX,
        SHF_ALLOC, SHF_EXECINSTR, SHT_DYNSYM, SHT_NOTE, SHT_PROGBITS, SHT_RELA, SHT_STRTAB,
        SHT_SYMTAB, STB_LOCAL, STT_FUNC,
    },
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

macro_rules! dt { ($($n:ident = $v:expr);* $(;)?) => { $(const $n: i64 = $v;)* }; }
dt!(
    DT_PLTRELSZ = 2; DT_PLTGOT = 3; DT_STRTAB = 5; DT_SYMTAB = 6; DT_RELA = 7; DT_RELASZ = 8;
    DT_RELAENT = 9; DT_STRSZ = 10; DT_SYMENT = 11; DT_PLTREL = 20; DT_JMPREL = 23;
    DT_RELRSZ = 35; DT_RELR = 36; DT_RELRENT = 37; DT_GNU_HASH = 0x6fff_fef5
);
const STB_G: u8 = 1;

type Sym = (&'static str, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);

fn ph(t: u32, f: u32, va: u64, sz: u64, al: u64) -> Phdr {
    (t, f, va, va, sz, sz, al)
}
fn sec(n: &'static str, ty: u32, fl: u64, va: u64, lk: u32, es: u64, d: Vec<u8>) -> Sec {
    (n, ty, fl, va, lk, if lk > 0 { 1 } else { 0 }, es, d)
}
fn p32(o: &mut Vec<u8>, ws: &[u32]) {
    ws.iter().for_each(|w| o.extend_from_slice(&w.to_le_bytes()));
}
fn p64(o: &mut Vec<u8>, ws: &[u64]) {
    ws.iter().for_each(|w| o.extend_from_slice(&w.to_le_bytes()));
}
fn w32(b: &mut [u8], off: usize, v: u32) {
    b[off..off + 4].copy_from_slice(&v.to_le_bytes());
}
fn w64(b: &mut [u8], off: usize, v: u64) {
    b[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn symtab(syms: &[Sym]) -> [Vec<u8>; 2] {
    let (mut strs, mut out) = (vec![0u8], vec![0u8; 24]);
    for &(name, bind, ty, sh, val, sz) in syms {
        let off = (!name.is_empty()).then(|| {
            let p = strs.len() as u32;
            strs.extend_from_slice(name.as_bytes());
            strs.push(0);
            p
        });
        p32(&mut out, &[off.unwrap_or(0)]);
        out.extend_from_slice(&[(bind << 4) | (ty & 0xf), 0]);
        out.extend_from_slice(&sh.to_le_bytes());
        p64(&mut out, &[val, sz]);
    }
    [out, strs]
}

fn rela(rows: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut o = Vec::with_capacity(rows.len() * 24);
    for &(off, s, t, a) in rows {
        p64(&mut o, &[off, (u64::from(s) << 32) | u64::from(t), a as u64]);
    }
    o
}

fn dyn_b(pairs: &[(i64, u64)]) -> Vec<u8> {
    let mut o = Vec::with_capacity((pairs.len() + 1) * 16);
    for &(t, v) in pairs {
        p64(&mut o, &[t as u64, v]);
    }
    p64(&mut o, &[0, 0]);
    o
}

fn build(
    e: (u16, u16),
    p: &[Phdr],
    tx: Vec<u8>,
    sm: &[Sym],
    ex: Vec<Sec>,
) -> (Vec<u8>, u64, usize) {
    let tva = p.first().map_or(0, |q| q.3);
    let [sb, st] = symtab(sm);
    let si = 1 + sm.iter().take_while(|s| s.1 == STB_LOCAL).count() as u32;
    let mut secs = vec![
        sec(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, tva, 0, 0, tx),
        (".symtab", SHT_SYMTAB, 0, 0, 3, si, 24, sb),
        sec(".strtab", SHT_STRTAB, 0, 0, 0, 0, st),
    ];
    secs.extend(ex);
    let (mut ss, mut noffs) = (vec![0u8], Vec::with_capacity(secs.len() + 1));
    for s in &secs {
        noffs.push(ss.len() as u32);
        ss.extend_from_slice(s.0.as_bytes());
        ss.push(0);
    }
    noffs.push(ss.len() as u32);
    ss.extend_from_slice(b".shstrtab\0");
    secs.push(sec(".shstrtab", SHT_STRTAB, 0, 0, 0, 0, ss));
    let mut buf = vec![0u8; 64];
    for &(pt, pf, off, va, fsz, msz, al) in p {
        p32(&mut buf, &[pt, pf]);
        p64(&mut buf, &[off, va, va, fsz, msz, al]);
    }
    let mut offs = vec![0u64; secs.len()];
    for (i, s) in secs.iter().enumerate() {
        if !p.is_empty() && s.3 != 0 {
            let off = s.3 as usize;
            buf.resize(buf.len().max(off + s.7.len()), 0);
            buf[off..off + s.7.len()].copy_from_slice(&s.7);
            offs[i] = s.3;
        } else {
            buf.resize((buf.len() + 7) & !7, 0);
            offs[i] = buf.len() as u64;
            buf.extend_from_slice(&s.7);
        }
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        p32(&mut buf, &[noffs[i], s.1]);
        p64(&mut buf, &[s.2, s.3, offs[i], s.7.len() as u64]);
        p32(&mut buf, &[s.4, s.5]);
        p64(&mut buf, &[8, s.6]);
    }
    let (pe, po) = if p.is_empty() { (0u32, 0u64) } else { (56, 64) };
    let (n, mut hdr) =
        (secs.len() as u32, vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    p32(&mut hdr, &[u32::from(e.0) | (u32::from(e.1) << 16), 1]);
    p64(&mut hdr, &[0x1000, po, shoff]);
    p32(&mut hdr, &[0, 64 | (pe << 16), (p.len() as u32) | (64 << 16), (n + 1) | (n << 16)]);
    buf[..64].copy_from_slice(&hdr);
    (buf, shoff, secs.len())
}

fn rel_obj(mach: u16, txt: Vec<u8>, syms: &[Sym], rows: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let ex = (!rows.is_empty()).then(|| sec(".rela.text", SHT_RELA, 0, 0, 2, 24, rela(rows)));
    build((ET_REL, mach), &[], txt, syms, ex.into_iter().collect()).0
}

fn run_a(linked: &[u8], obj: &[u8], n: &str) -> AuditReport {
    let m = Manifest {
        schema_version: SCHEMA_VERSION,
        symbols: vec![ManifestSymbol { name: n.into(), object: None, allow_syscalls: false }],
    };
    let ins = [ObjectInput { label: "a.o".into(), bytes: obj }];
    audit_elf(linked, &ins, &m, &AuditConfig::default()).expect("audit_elf")
}

fn chk(r: &AuditReport, code: &str, needle: &str) {
    let hit = r.findings.iter().any(|f| f.code == code && f.message.contains(needle));
    assert!(!r.passed() && hit, "missing {code} ({needle}) in {:?}", r.findings);
}

#[test]
fn elf64_header_ei_version_ehsize_pn_xnum_shstrtab_and_load_align_edges() {
    let (code, va) = (vec![0xc3u8], 0x1_0000u64);
    let obj = rel_obj(EM_X86_64, code.clone(), &[("f", STB_G, STT_FUNC, 1, 0, 1)], &[]);
    let phs = [ph(PT_LOAD, PF_R | PF_X, va, 1, 0x1000), ph(PT_GNU_STACK, PF_R | PF_W, 0, 0, 16)];
    let (base, shoff, n_secs) =
        build((ET_EXEC, EM_X86_64), &phs, code, &[("f", STB_G, STT_FUNC, 1, va, 1)], vec![]);
    assert!(run_a(&base, &obj, "f").passed());

    let patch = |f: &dyn Fn(&mut [u8])| {
        let mut c = base.clone();
        f(&mut c);
        c
    };
    let e_err =
        |f: &dyn Fn(&mut [u8]), m: &str| assert!(Elf64::parse(&patch(f)).unwrap_err().contains(m));
    e_err(&|b| b[6] = 2, "unsupported EI_VERSION 2");
    e_err(&|b| b[52..54].copy_from_slice(&60u16.to_le_bytes()), "unexpected e_ehsize 60");
    let pn = patch(&|b| {
        b[56..58].copy_from_slice(&0xffffu16.to_le_bytes());
        w32(b, shoff as usize + 44, 2);
    });
    assert_eq!(Elf64::parse(&pn).expect("PN_XNUM").phdrs.len(), 2);
    e_err(&|b| w32(b, shoff as usize + n_secs * 64 + 4, SHT_PROGBITS), "is not SHT_STRTAB");
    chk(&run_a(&patch(&|b| w64(b, 64 + 48, 0x3000)), &obj, "f"), "LOAD_SEGMENT_INVALID", "power");
}

#[test]
fn gnu_property_alignment_writable_segment_aarch64_datasz_and_padding_edges() {
    let (va, p_va) = (0x1_0000u64, 0x2_0000u64);
    let x86_obj = rel_obj(EM_X86_64, vec![0xc3], &[("f", STB_G, STT_FUNC, 1, 0, 1)], &[]);
    let gp_err = |b: &[u8]| Elf64::parse(b).unwrap().parse_gnu_properties().unwrap_err();
    let mk_note = |dsz: u32, ntype: u32, name: &[u8], body: &[u32]| {
        let mut out = Vec::new();
        p32(&mut out, &[name.len() as u32, dsz, ntype]);
        out.extend_from_slice(name);
        p32(&mut out, body);
        out
    };
    let mk_prop = |mach: u16, code: Vec<u8>, fl: u32, off: u64, sz: u64, st: u32, d: Vec<u8>| {
        let al = if mach == EM_AARCH64 { 0x1_0000 } else { 0x1000 };
        let (cl, dl) = (code.len() as u64, d.len() as u64);
        let phs = [
            ph(PT_LOAD, PF_R | PF_X, va, cl, al),
            ph(PT_GNU_STACK, PF_R | PF_W, 0, 0, 16),
            ph(PT_LOAD, fl, p_va, dl, al),
            ph(PT_GNU_PROPERTY, PF_R, p_va + off, sz, 8),
        ];
        let sn = if st == SHT_NOTE { ".note.gnu.property" } else { ".data" };
        let syms = [("f", STB_G, STT_FUNC, 1, va, cl)];
        build((ET_EXEC, mach), &phs, code, &syms, vec![sec(sn, st, SHF_ALLOC, p_va, 0, 0, d)]).0
    };

    let note = mk_note(0, NT_GNU_PROPERTY_TYPE_0, b"GNU\0", &[]);
    let u_elf = mk_prop(
        EM_X86_64,
        vec![0xc3],
        PF_R,
        4,
        16,
        SHT_PROGBITS,
        [vec![0u8; 4], note.clone()].concat(),
    );
    assert!(gp_err(&u_elf).contains("8-byte aligned"));
    chk(&run_a(&u_elf, &x86_obj, "f"), "GNU_PROPERTY_PARSE_ERROR", "8-byte");

    let w_elf = mk_prop(EM_X86_64, vec![0xc3], PF_R | PF_W, 0, 16, SHT_NOTE, note);
    assert!(gp_err(&w_elf).contains("non-RO flags"));
    chk(&run_a(&w_elf, &x86_obj, "f"), "GNU_PROPERTY_PARSE_ERROR", "non-RO");

    let a64 = vec![0xc0, 0x03, 0x5f, 0xd6];
    let a64_obj = rel_obj(EM_AARCH64, a64.clone(), &[("f", STB_G, STT_FUNC, 1, 0, 4)], &[]);
    let body = [GNU_PROPERTY_AARCH64_FEATURE_1_AND, 8, 1, 0];
    let a64_n = mk_note(16, NT_GNU_PROPERTY_TYPE_0, b"GNU\0", &body);
    let a64_elf = mk_prop(EM_AARCH64, a64, PF_R, 0, a64_n.len() as u64, SHT_NOTE, a64_n);
    assert!(gp_err(&a64_elf).contains("AARCH64_FEATURE_1_AND pr_datasz 8"));
    chk(&run_a(&a64_elf, &a64_obj, "f"), "GNU_PROPERTY_PARSE_ERROR", "AARCH64_FEATURE_1_AND");

    let trunc = mk_note(4, 1, b"XYZ\0", &[0x0403_0201]);
    let t_elf = mk_prop(EM_X86_64, vec![0xc3], PF_R, 0, trunc.len() as u64, SHT_NOTE, trunc);
    assert!(gp_err(&t_elf).contains("truncated padding after note"));
}

#[test]
fn dynamic_table_bounds_dynsym_dynstr_reloc_strides_and_gnu_hash_edges() {
    let (va, ro_va) = (0x1_0000u64, 0x2_0000u64);
    let (ds_va, str_va, dva) = (ro_va + 0x200, ro_va + 0x300, ro_va + 0x400);
    let [ds_b, dstr_b] = symtab(&[("ext", STB_G, STT_FUNC, 0, 0, 0)]);
    let dyn_res = |pairs: &[(i64, u64)], blob: &[u8], patch: &dyn Fn(&mut Vec<u8>, u64)| {
        let (mut ro, db) = (vec![0u8; 0x600], dyn_b(pairs));
        for (o, s) in [(0, &db[..]), (0x200, &ds_b), (0x300, &dstr_b), (0x400, blob)] {
            ro[o..o + s.len()].copy_from_slice(s);
        }
        let phs = [
            ph(PT_LOAD, PF_R | PF_X, va, 1, 0x1000),
            ph(PT_LOAD, PF_R, ro_va, 0x600, 0x1000),
            ph(PT_GNU_STACK, PF_R | PF_W, 0, 0, 16),
            ph(PT_DYNAMIC, PF_R, ro_va, db.len() as u64, 8),
        ];
        let ex = vec![
            sec(".dynamic", SHT_PROGBITS, SHF_ALLOC, ro_va, 0, 16, db),
            sec(".dynsym", SHT_DYNSYM, SHF_ALLOC, ds_va, 6, 24, ds_b.clone()),
            sec(".dynstr", SHT_STRTAB, SHF_ALLOC, str_va, 0, 0, dstr_b.clone()),
            sec(".roblob", SHT_PROGBITS, SHF_ALLOC, ro_va, 0, 0, ro),
        ];
        let (mut elf, shoff, _) =
            build((ET_DYN, EM_X86_64), &phs, vec![0xc3], &[("f", STB_G, STT_FUNC, 1, va, 1)], ex);
        patch(&mut elf, shoff);
        Elf64::parse(&elf).unwrap().parse_dynamic_info()
    };
    let sl = dstr_b.len() as u64;
    let bp = [(DT_SYMTAB, ds_va), (DT_STRTAB, str_va), (DT_STRSZ, sl)];
    assert!(dyn_res(&bp, &[], &|_, _| {}).is_ok());
    let chk_d = |p: &[(i64, u64)], b: &[u8], f: &dyn Fn(&mut Vec<u8>, u64), s: &str| {
        assert!(dyn_res(p, b, f).unwrap_err().contains(s), "expected {s}");
    };
    chk_d(&bp, &[], &|b, _| w64(b, 64 + 3 * 56 + 8, ro_va + 8), "PT_DYNAMIC p_offset");
    chk_d(&bp, &[], &|b, _| w64(b, 64 + 3 * 56 + 40, 8), "p_filesz/p_memsz invalid");
    chk_d(&bp, &[], &|b, s| w64(b, s as usize + 5 * 64 + 16, ds_va + 8), "SHT_DYNSYM sh_addr");
    chk_d(&bp, &[], &|b, s| w64(b, s as usize + 6 * 64 + 16, str_va + 8), "strtab sh_addr");
    chk_d(&bp, &[], &|b, s| w64(b, s as usize + 6 * 64 + 24, str_va + 8), "strtab sh_offset");
    let noop = |_: &mut Vec<u8>, _: u64| {};
    let bad_strsz = [(DT_SYMTAB, ds_va), (DT_STRTAB, str_va), (DT_STRSZ, sl - 1)];
    chk_d(&bad_strsz, &[], &noop, "strtab sh_size");

    let r1 = rela(&[(ro_va + 0x500, 1, R_X86_64_GLOB_DAT, 0)]);
    let (c0, z8, mut gh) =
        ([(DT_SYMENT, 32), (DT_RELA, dva), (DT_RELASZ, 24), (DT_RELAENT, 24)], [0u8; 8], [0u8; 16]);
    gh[0] = 1;
    let cases = [
        (&c0[..], &r1[..], "DT_SYMENT 32"),
        (&[(DT_RELA, dva), (DT_RELASZ, 24), (DT_RELAENT, 16)][..], &r1[..], "invalid DT_RELAENT"),
        (&[(DT_JMPREL, dva), (DT_PLTRELSZ, 24), (DT_PLTREL, 17)][..], &r1[..], "DT_PLTREL kind 17"),
        (&[(DT_RELR, dva), (DT_RELRSZ, 8), (DT_RELRENT, 16)][..], &z8[..], "invalid DT_RELRENT"),
        (&[(DT_GNU_HASH, dva)][..], &gh[..], "bloom_size"),
    ];
    for (ext, blob, msg) in cases {
        let mut p = bp.to_vec();
        p.extend_from_slice(ext);
        chk_d(&p, blob, &noop, msg);
    }
}

#[test]
fn got_slot_section_reloc_conflict_alignment_and_plt_got_header_overlap() {
    let (va, ro_va, rw_va, helper_va) = (0x1_0000u64, 0x2_0000u64, 0x3_0000u64, 0x1_0100u64);
    let std_phs = |tx_sz: u64, ro_sz: u64, rw_sz: u64, dyn_va: u64, dyn_sz: u64| {
        [
            ph(PT_LOAD, PF_R | PF_X, va, tx_sz, 0x1000),
            ph(PT_LOAD, PF_R, ro_va, ro_sz, 0x1000),
            ph(PT_LOAD, PF_R, rw_va, rw_sz, 0x1000),
            ph(PT_GNU_STACK, PF_R | PF_W, 0, 0, 16),
            ph(PT_DYNAMIC, PF_R, dyn_va, dyn_sz, 8),
        ]
    };
    let make_got = |off: u64, extra: bool| {
        let mut oc = vec![0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3];
        oc.resize(0x101, 0xc3);
        let os =
            [("helper", STB_LOCAL, STT_FUNC, 1, 0x100, 1), ("caller", STB_G, STT_FUNC, 1, 0, 8)];
        let obj = rel_obj(EM_X86_64, oc.clone(), &os, &[(3, 1, R_X86_64_REX_GOTPCRELX, -4)]);
        let got_va = rw_va + off;
        w32(&mut oc, 3, (got_va as i64 - (va as i64 + 7)) as i32 as u32);
        let mut gb = vec![0u8; 32];
        w64(&mut gb, off as usize, helper_va);
        let db = dyn_b(&[(DT_RELA, ro_va), (DT_RELASZ, 24), (DT_RELAENT, 24)]);
        let r_dyn = rela(&[(got_va, 0, R_X86_64_RELATIVE, helper_va as i64)]);
        let mut ex = vec![
            sec(".rela.dyn", SHT_RELA, SHF_ALLOC, ro_va, 0, 24, r_dyn),
            sec(".dynamic", SHT_PROGBITS, SHF_ALLOC, ro_va + 0x100, 0, 16, db.clone()),
            sec(".got", SHT_PROGBITS, SHF_ALLOC, rw_va, 0, 8, gb),
        ];
        if extra {
            let r_c = rela(&[(got_va, 0, R_X86_64_RELATIVE, helper_va as i64 + 4)]);
            ex.push(sec(".rela.extra", SHT_RELA, SHF_ALLOC, ro_va + 0x200, 0, 24, r_c));
        }
        let phs = std_phs(0x101, 0x300, 32, ro_va + 0x100, db.len() as u64);
        let hf = ("helper", STB_LOCAL, STT_FUNC, 1, helper_va, 1);
        let ls = [hf, ("caller", STB_G, STT_FUNC, 1, va, 8)];
        (build((ET_DYN, EM_X86_64), &phs, oc, &ls, ex).0, obj)
    };
    let (ok_g, ok_o) = make_got(0, false);
    assert!(run_a(&ok_g, &ok_o, "caller").passed());
    for (off, extra, msg) in [(0, true, "section relocation"), (4, false, "8-byte-aligned")] {
        let (b, o) = make_got(off, extra);
        chk(&run_a(&b, &o, "caller"), "X86_GOT_SLOT_INVALID", msg);
    }

    let make_plt = |off: u64| {
        let mut oc = vec![0xe8, 0, 0, 0, 0, 0xc3];
        let os = [("ext", STB_G, STT_FUNC, 0, 0, 0), ("caller", STB_G, STT_FUNC, 1, 0, 6)];
        let obj = rel_obj(EM_X86_64, oc.clone(), &os, &[(1, 1, R_X86_64_PLT32, -4)]);
        let (stub_va, slot_va) = (va + 0x200, rw_va + off);
        w32(&mut oc, 1, (stub_va as i64 - (va as i64 + 5)) as i32 as u32);
        let mut plt = vec![0xff, 0x25, 0, 0, 0, 0];
        w32(&mut plt, 2, (slot_va as i64 - (stub_va as i64 + 6)) as i32 as u32);
        let [ds, dstr] = symtab(&[("ext", STB_G, STT_FUNC, 0, 0, 0)]);
        let (r1, r2, r3) = (ro_va + 0x100, ro_va + 0x200, ro_va + 0x300);
        let mut dp = vec![(DT_SYMTAB, r1), (DT_STRTAB, r2), (DT_STRSZ, dstr.len() as u64)];
        dp.extend([(DT_RELA, ro_va), (DT_RELASZ, 24), (DT_RELAENT, 24), (DT_PLTGOT, rw_va)]);
        let db = dyn_b(&dp);
        let phs = std_phs(0x300, 0x400, 64, r3, db.len() as u64);
        let r_dyn = rela(&[(slot_va, 1, R_X86_64_GLOB_DAT, 0)]);
        let ex = vec![
            sec(".plt", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, stub_va, 0, 0, plt),
            sec(".rela.dyn", SHT_RELA, SHF_ALLOC, ro_va, 6, 24, r_dyn),
            sec(".dynsym", SHT_DYNSYM, SHF_ALLOC, r1, 7, 24, ds),
            sec(".dynstr", SHT_STRTAB, SHF_ALLOC, r2, 0, 0, dstr),
            sec(".dynamic", SHT_PROGBITS, SHF_ALLOC, r3, 0, 16, db),
            sec(".got.plt", SHT_PROGBITS, SHF_ALLOC, rw_va, 0, 8, vec![0u8; 64]),
        ];
        (build((ET_DYN, EM_X86_64), &phs, oc, &[("caller", STB_G, STT_FUNC, 1, va, 6)], ex).0, obj)
    };
    let (ok_p, ok_po) = make_plt(24);
    assert!(run_a(&ok_p, &ok_po, "caller").passed());
    for off in [28, 8] {
        let (b, o) = make_plt(off);
        chk(&run_a(&b, &o, "caller"), "X86_DISP32_MISMATCH", "PLT stub");
    }
}
