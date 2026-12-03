// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case coverage for `anneal_postlink::audit_elf`: `PT_GNU_PROPERTY`
//! arch/flag guards, `.stack_sizes` bounds, object/symtab visibility filters,
//! external/static GOT bindings, and `.rodata` pre-link section guards.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        EM_AARCH64, EM_X86_64, ET_DYN, ET_EXEC, ET_REL, GNU_PROPERTY_AARCH64_FEATURE_1_AND,
        GNU_PROPERTY_AARCH64_FEATURE_1_BTI, GNU_PROPERTY_AARCH64_FEATURE_1_PAC,
        GNU_PROPERTY_X86_FEATURE_1_AND, GNU_PROPERTY_X86_FEATURE_1_IBT,
        GNU_PROPERTY_X86_FEATURE_1_SHSTK, NT_GNU_PROPERTY_TYPE_0, PF_R, PF_W, PF_X, PT_DYNAMIC,
        PT_GNU_PROPERTY, PT_GNU_RELRO, PT_GNU_STACK, PT_LOAD, R_X86_64_GLOB_DAT, R_X86_64_PC32,
        R_X86_64_RELATIVE, R_X86_64_REX_GOTPCRELX, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_CREL,
        SHT_DYNSYM, SHT_NOTE, SHT_PROGBITS, SHT_RELA, SHT_STRTAB, SHT_SYMTAB, STB_LOCAL, STT_FUNC,
        STT_GNU_IFUNC, STV_HIDDEN, STV_INTERNAL,
    },
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const STB_GLOBAL: u8 = 1;
const STT_OBJECT: u8 = 1;
const X_AND: u32 = GNU_PROPERTY_X86_FEATURE_1_AND;
const X_IBT: u32 = GNU_PROPERTY_X86_FEATURE_1_IBT;
const X_SHSTK: u32 = GNU_PROPERTY_X86_FEATURE_1_SHSTK;
const A_AND: u32 = GNU_PROPERTY_AARCH64_FEATURE_1_AND;
const A_BTI: u32 = GNU_PROPERTY_AARCH64_FEATURE_1_BTI;
const A_PAC: u32 = GNU_PROPERTY_AARCH64_FEATURE_1_PAC;
const GLOB: u32 = R_X86_64_GLOB_DAT;
const REL: u32 = R_X86_64_RELATIVE;

type Sym = (&'static str, u8, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);
type Ds = (&'static str, u8, u8, u16);

fn p32(out: &mut Vec<u8>, ws: &[u32]) {
    ws.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn p64(out: &mut Vec<u8>, ws: &[u64]) {
    ws.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn symtab(syms: &[Sym]) -> [Vec<u8>; 2] {
    let mut strs = vec![0u8];
    let mut out = vec![0u8; 24];
    for &(name, bind, ty, other, shndx, val, sz) in syms {
        let off = if name.is_empty() {
            0
        } else {
            let p = strs.len() as u32;
            strs.extend_from_slice(name.as_bytes());
            strs.push(0);
            p
        };
        p32(&mut out, &[off]);
        out.extend_from_slice(&[(bind << 4) | (ty & 0x0f), other]);
        out.extend_from_slice(&shndx.to_le_bytes());
        p64(&mut out, &[val, sz]);
    }
    [out, strs]
}

fn rela(rows: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(rows.len() * 24);
    rows.iter().for_each(|&(o, s, t, a)| {
        p64(&mut out, &[o, (u64::from(s) << 32) | u64::from(t), a as u64])
    });
    out
}

fn stack_sizes(entries: &[(u64, u64)]) -> Vec<u8> {
    let mut out = Vec::new();
    for &(va, mut sz) in entries {
        p64(&mut out, &[va]);
        while sz >= 0x80 {
            out.push((sz as u8 & 0x7f) | 0x80);
            sz >>= 7;
        }
        out.push(sz as u8);
    }
    out
}

fn build_elf(
    em: (u16, u16),
    phs: &[Phdr],
    text: Vec<u8>,
    syms: &[Sym],
    ex: Vec<Sec>,
    fix: &[(usize, usize)],
) -> Vec<u8> {
    let tva = phs.first().map_or(0, |p| p.3);
    let [sym_b, str_b] = symtab(syms);
    let si = 1 + syms.iter().take_while(|s| s.1 == STB_LOCAL).count() as u32;
    let mut secs = vec![
        (".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, tva, 0, 0, 0, text),
        (".symtab", SHT_SYMTAB, 0, 0, 3, si, 24, sym_b),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, str_b),
    ];
    secs.extend(ex);
    let mut shstr = vec![0u8];
    let mut noffs = Vec::with_capacity(secs.len() + 1);
    for s in &secs {
        noffs.push(shstr.len() as u32);
        shstr.extend_from_slice(s.0.as_bytes());
        shstr.push(0);
    }
    noffs.push(shstr.len() as u32);
    shstr.extend_from_slice(b".shstrtab\0");
    secs.push((".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 0, shstr));
    let mut buf = vec![0u8; 64];
    phs.iter().for_each(|&(pt, pf, off, va, fsz, msz, al)| {
        p32(&mut buf, &[pt, pf]);
        p64(&mut buf, &[off, va, va, fsz, msz, al]);
    });
    let mut offs = vec![0u64; secs.len()];
    for &(idx1, off) in fix {
        let d = &secs[idx1 - 1].7;
        buf.resize(buf.len().max(off + d.len()), 0);
        buf[off..off + d.len()].copy_from_slice(d);
        offs[idx1 - 1] = off as u64;
    }
    for (i, s) in secs.iter().enumerate() {
        if !fix.iter().any(|&(idx, _)| idx == i + 1) {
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
    let pe = if phs.is_empty() { 0u32 } else { 56 };
    let po = if phs.is_empty() { 0u64 } else { 64 };
    let n = secs.len() as u32;
    let mut hdr = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    p32(&mut hdr, &[u32::from(em.0) | (u32::from(em.1) << 16), 1]);
    p64(&mut hdr, &[0x1000, po, shoff]);
    p32(&mut hdr, &[0, 64 | (pe << 16), (phs.len() as u32) | (64 << 16), (n + 1) | (n << 16)]);
    buf[..64].copy_from_slice(&hdr);
    buf
}

fn make_pair(
    mach: u16,
    text: Vec<u8>,
    os: &[Sym],
    ls: &[Sym],
    prs: &[(u32, u32)],
    ss: Option<Vec<u8>>,
) -> [Vec<u8>; 2] {
    let va = 0x1_0000u64;
    let obj = build_elf((ET_REL, mach), &[], text.clone(), os, vec![], &[]);
    let l = text.len() as u64;
    let mut phs =
        vec![(PT_LOAD, PF_R | PF_X, va, va, l, l, va), (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16)];
    let mut ex = Vec::new();
    let mut fix = vec![(1, va as usize)];
    if !prs.is_empty() {
        let mut note = Vec::with_capacity(16 + prs.len() * 16);
        p32(&mut note, &[4, (prs.len() * 16) as u32, NT_GNU_PROPERTY_TYPE_0]);
        note.extend_from_slice(b"GNU\0");
        prs.iter().for_each(|&(pt, bits)| p32(&mut note, &[pt, 4, bits, 0]));
        let nl = note.len() as u64;
        phs.push((PT_GNU_PROPERTY, PF_R, 0x2_0000, 0x2_0000, nl, nl, 8));
        phs.push((PT_LOAD, PF_R, 0x2_0000, 0x2_0000, nl, nl, va));
        ex.push((".note.gnu.property", SHT_NOTE, SHF_ALLOC, 0x2_0000, 0, 0, 0, note));
        fix.push((4, 0x2_0000));
    }
    if let Some(sb) = ss {
        ex.push((".stack_sizes", SHT_PROGBITS, 0, 0, 0, 0, 0, sb));
    }
    [build_elf((ET_EXEC, mach), &phs, text, ls, ex, &fix), obj]
}

fn mf(names: &[(&str, Option<&str>)]) -> Manifest {
    let syms = names.iter().map(|&(n, o)| ManifestSymbol {
        name: n.into(),
        object: o.map(str::to_owned),
        allow_syscalls: false,
    });
    Manifest { schema_version: SCHEMA_VERSION, symbols: syms.collect() }
}

fn run_a(p: &[Vec<u8>; 2], lbl: &str, m: &Manifest, c: &AuditConfig) -> AuditReport {
    audit_elf(&p[0], &[ObjectInput { label: lbl.into(), bytes: &p[1] }], m, c).unwrap()
}

fn chk_fail(r: &AuditReport, code: &str, sym: Option<&str>, sub: &str) {
    assert!(!r.passed(), "expected {code}, got PASS");
    let f = r.findings.iter().find(|f| f.code == code && f.message.contains(sub));
    let f = f.unwrap_or_else(|| panic!("missing {code} ({sub}) in {:?}", r.findings));
    assert!(sym.is_none() || f.symbol.as_deref() == sym);
}

fn gfn(name: &'static str, val: u64, sz: u64) -> Sym {
    (name, STB_GLOBAL, STT_FUNC, 0, 1, val, sz)
}

#[test]
fn gnu_properties_cross_arch_and_individual_flag_guards() {
    let cb = AuditConfig { require_bti: true, ..Default::default() };
    let cp = AuditConfig { require_pac: true, ..Default::default() };
    let ci = AuditConfig { require_cet_ibt: true, ..Default::default() };
    let cbp = AuditConfig { require_bti: true, require_pac: true, ..Default::default() };
    let both: &[(u32, u32)] = &[(A_AND, A_BTI | A_PAC), (X_AND, X_IBT)];
    let cases = [
        (EM_X86_64, &[(X_AND, X_IBT)][..], &ci, None),
        (EM_X86_64, both, &cb, Some(("AARCH64_BTI_MISSING", "BTI"))),
        (EM_X86_64, both, &cp, Some(("AARCH64_PAC_MISSING", "PAC"))),
        (EM_X86_64, &[(X_AND, X_SHSTK)][..], &ci, Some(("CET_IBT_MISSING", "IBT"))),
        (EM_AARCH64, &[(A_AND, A_BTI | A_PAC)][..], &cbp, None),
        (EM_AARCH64, both, &ci, Some(("CET_IBT_MISSING", "IBT"))),
        (EM_AARCH64, &[(A_AND, A_PAC)][..], &cp, None),
        (EM_AARCH64, &[(A_AND, A_PAC)][..], &cb, Some(("AARCH64_BTI_MISSING", "BTI"))),
        (EM_AARCH64, &[(A_AND, A_BTI)][..], &cb, None),
        (EM_AARCH64, &[(A_AND, A_BTI)][..], &cp, Some(("AARCH64_PAC_MISSING", "PAC"))),
    ];
    let m = mf(&[("foo", None)]);
    for (mach, prs, cfg, err) in cases {
        let code = if mach == EM_X86_64 { vec![0xc3] } else { vec![0xc0, 0x03, 0x5f, 0xd6] };
        let sz = code.len() as u64;
        let os = [gfn("foo", 0, sz)];
        let ls = [gfn("foo", 0x1_0000, sz)];
        let p = make_pair(mach, code, &os, &ls, prs, None);
        let r = run_a(&p, "u.o", &m, cfg);
        match err {
            None => assert!(r.passed(), "{:?}", r.findings),
            Some((ec, sub)) => chk_fail(&r, ec, None, sub),
        }
        if mach == EM_X86_64 && prs == [(X_AND, X_SHSTK)] {
            let g = &r.gnu_properties;
            assert!(g.pt_gnu_property_present && g.x86_shstk && !g.x86_ibt);
        }
    }
}

#[test]
fn stack_sizes_boundary_uncovered_va_and_max_reporting() {
    let os1 = [gfn("foo", 0, 1)];
    let ls1 = [gfn("foo", 0x1_0000, 1)];
    let m1 = mf(&[("foo", None)]);
    let p0 = make_pair(EM_X86_64, vec![0xc3], &os1, &ls1, &[], None);
    let r0 = run_a(&p0, "u.o", &m1, &AuditConfig::default());
    assert!(r0.passed() && !r0.stack_sizes.present);

    // Verified functions (foo=32 B, bar=64 B) plus unverified helper (256 B).
    let os2 = [os1[0], gfn("bar", 1, 1)];
    let ls3 = [ls1[0], gfn("bar", 0x1_0001, 1), gfn("unv", 0x1_0020, 1)];
    let ss = stack_sizes(&[(0x1_0000, 32), (0x1_0001, 64), (0x1_0020, 256)]);
    let p = make_pair(EM_X86_64, vec![0xc3; 0x30], &os2, &ls3, &[], Some(ss));
    let m2 = mf(&[("foo", None), ("bar", None)]);
    let mut cfg = AuditConfig::default();
    assert!(run_a(&p, "u.o", &m2, &cfg).stack_sizes.present);
    cfg.max_stack_bytes = Some(64);
    let r64 = run_a(&p, "u.o", &m2, &cfg);
    let st = &r64.stack_sizes;
    assert!(r64.passed() && st.present && st.entry_count == 3 && st.verified_entries.len() == 2);
    assert_eq!([st.max_image_stack_bytes, st.max_verified_stack_bytes], [Some(256), Some(64)]);

    // Present .stack_sizes covering foo + unv leaves bar (0x10001) uncovered.
    let ssu = Some(stack_sizes(&[(0x1_0000, 16), (0x1_0020, 16)]));
    let pu = make_pair(EM_X86_64, vec![0xc3, 0xc3], &os2, &ls3[..2], &[], ssu);
    chk_fail(&run_a(&pu, "u.o", &m2, &cfg), "STACK_SIZES_MISSING", None, "0x10001 has no");

    cfg.max_stack_bytes = Some(63);
    chk_fail(&run_a(&p, "u.o", &m2, &cfg), "STACK_SIZE_EXCEEDED", Some("bar"), "64 B at 0x10001");
}

#[test]
fn object_basename_filter_and_visibility_binding_rules() {
    fn vp(ob: u8, oo: u8, lb: u8) -> [Vec<u8>; 2] {
        let os = [("foo", ob, STT_FUNC, oo, 1, 0, 1)];
        let ls = [("foo", lb, STT_FUNC, 0, 1, 0x1_0000, 1)];
        make_pair(EM_X86_64, vec![0xc3], &os, &ls, &[], None)
    }
    let pi = vp(STB_GLOBAL, STV_INTERNAL, STB_LOCAL);
    let po = vp(STB_GLOBAL, STV_HIDDEN, STB_LOCAL);
    let ins = [
        ObjectInput { label: "out/bad_unit.o".into(), bytes: &po[1] },
        ObjectInput { label: "out/sub/unit.o".into(), bytes: &pi[1] },
    ];
    let cfg = AuditConfig::default();
    let rb = audit_elf(&pi[0], &ins, &mf(&[("foo", Some("unit.o"))]), &cfg).unwrap();
    assert!(rb.passed() && rb.symbols[0].object == "out/sub/unit.o");
    assert!(run_a(&pi, "sub/unit.o", &mf(&[("foo", Some("sub/unit.o"))]), &cfg).passed());

    let m = mf(&[("foo", None)]);
    assert!(run_a(&vp(STB_GLOBAL, STV_HIDDEN, STB_LOCAL), "u.o", &m, &cfg).passed());
    for (ob, lb) in [(STB_GLOBAL, STB_LOCAL), (STB_LOCAL, STB_GLOBAL)] {
        let rep = run_a(&vp(ob, 0, lb), "u.o", &m, &cfg);
        chk_fail(&rep, "SYMBOL_MISSING_IN_LINKED", Some("foo"), "foo");
    }
}

fn run_got(et: u16, ob: u8, dty: u32, add: i64, ds: Ds, opt: (bool, u32), gv: u64) -> AuditReport {
    let mut o_text = vec![0x48u8, 0x8b, 0x05, 0, 0, 0, 0, 0xc3, 0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    o_text.resize(0x30, 0xc3);
    let ro = ("ro_c", STB_GLOBAL, STT_OBJECT, 0, 5, 0, 4);
    let os = [("ext_fn", ob, STT_FUNC, 0, 0, 0, 0), gfn("caller", 0, 16), ro];
    let r_o = rela(&[(3, 1, R_X86_64_REX_GOTPCRELX, -4), (11, 3, R_X86_64_PC32, -4)]);
    let c_name = if opt.1 == 5 { ".crel.rodata" } else { ".crel.data" };
    let ox = vec![
        (".rela.text", SHT_RELA, 0, 0, 2, 1, 24, r_o),
        (".rodata", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 0, vec![1, 2, 3, 4]),
        (".data", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 0, 0, 0, 0, vec![0; 8]),
        (c_name, SHT_CREL, 0, 0, 2, opt.1, 0, vec![0]),
    ];
    let obj = build_elf((ET_REL, EM_X86_64), &[], o_text.clone(), &os, ox, &[]);
    let mut l_text = o_text;
    l_text[3..7].copy_from_slice(&0x1ff9i32.to_le_bytes());
    l_text[11..15].copy_from_slice(&0x0ff1i32.to_le_bytes());
    let mut ls = vec![gfn("caller", 0x1000, 16), ("ro_c", STB_GLOBAL, STT_OBJECT, 0, 5, 0x2000, 4)];
    if opt.0 {
        ls.push(gfn("ext_fn", 0x1020, 1));
    }
    let dv = if ds.3 == 0 { 0 } else { 0x1020 };
    let [dsym, dstr] = symtab(&[(ds.0, ds.1, ds.2, 0, ds.3, dv, 1)]);
    let rdyn = if dty == 0 { Vec::new() } else { rela(&[(0x3000, 1, dty, add)]) };
    let mut dynb = Vec::new();
    p64(&mut dynb, &[5, 0x2160, 6, 0x2100, 10, dstr.len() as u64, 11, 24]);
    p64(&mut dynb, &[7, 0x2200, 8, rdyn.len() as u64, 9, 24, 0, 0]);
    let mut phs = vec![
        (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 0x30, 0x30, 0x1000),
        (PT_LOAD, PF_R, 0x2000, 0x2000, 0x300, 0x300, 0x1000),
        (PT_LOAD, PF_R | PF_W, 0x3000, 0x3000, 0x200, 0x1000, 0x1000),
        (PT_GNU_RELRO, PF_R, 0x3000, 0x3000, 0x1000, 0x1000, 1),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let got = gv.to_le_bytes().to_vec();
    let mut lx = vec![
        (".got", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 0x3000, 0, 0, 0, got),
        (".rodata", SHT_PROGBITS, SHF_ALLOC, 0x2000, 0, 0, 0, vec![1, 2, 3, 4]),
    ];
    let mut fix = vec![(1, 0x1000), (4, 0x3000), (5, 0x2000)];
    if et == ET_DYN {
        phs.push((PT_DYNAMIC, PF_R | PF_W, 0x3100, 0x3100, 128, 128, 8));
        lx.extend([
            (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2100, 7, 1, 24, dsym),
            (".dynstr", SHT_STRTAB, SHF_ALLOC, 0x2160, 0, 0, 0, dstr),
            (".rela.dyn", SHT_RELA, SHF_ALLOC, 0x2200, 6, 0, 24, rdyn),
            (".dynamic", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 0x3100, 0, 0, 16, dynb),
        ]);
        fix.extend([(6, 0x2100), (7, 0x2160), (8, 0x2200), (9, 0x3100)]);
    }
    let linked = build_elf((et, EM_X86_64), &phs, l_text, &ls, lx, &fix);
    run_a(&[linked, obj], "u.o", &mf(&[("caller", None)]), &AuditConfig::default())
}

#[test]
fn x86_external_glob_dat_static_exec_got_and_crel_data_edges() {
    let gd = ("ext_fn", STB_GLOBAL, STT_FUNC, 0);
    let rp = run_got(ET_DYN, STB_GLOBAL, GLOB, 0, gd, (false, 6), 0);
    assert!(rp.passed() && rp.symbols[0].relocations_checked == 2, "{:?}", rp.findings);

    let gd1 = ("ext_fn", STB_GLOBAL, STT_FUNC, 1);
    let d_nm = ("other", STB_GLOBAL, STT_FUNC, 0);
    let d_loc = ("ext_fn", STB_LOCAL, STT_FUNC, 0);
    let d_if = ("ext_fn", STB_GLOBAL, STT_GNU_IFUNC, 0);
    let nb = "not uniquely bound";
    for (r, sub) in [
        (run_got(ET_DYN, STB_GLOBAL, GLOB, 4, gd, (false, 6), 0), nb),
        (run_got(ET_DYN, STB_LOCAL, GLOB, 0, gd, (false, 6), 0), nb),
        (run_got(ET_DYN, STB_GLOBAL, GLOB, 0, d_nm, (false, 6), 0), nb),
        (run_got(ET_DYN, STB_GLOBAL, GLOB, 0, d_loc, (false, 6), 0), nb),
        (run_got(ET_DYN, STB_GLOBAL, GLOB, 0, d_if, (false, 6), 0), nb),
        (run_got(ET_DYN, STB_GLOBAL, GLOB, 0, gd1, (false, 6), 0), "uses R_X86_64_GLOB_DAT"),
        (run_got(ET_DYN, STB_GLOBAL, GLOB, 0, gd, (true, 6), 0), "uses R_X86_64_GLOB_DAT"),
        (run_got(ET_DYN, STB_GLOBAL, REL, 0x1020, gd, (false, 6), 0), nb),
        (run_got(ET_DYN, STB_GLOBAL, REL, -1, gd, (false, 6), 0), nb),
        (run_got(ET_DYN, STB_GLOBAL, REL, -1, gd1, (true, 6), 0), nb),
        (run_got(ET_DYN, STB_GLOBAL, REL, 0x1028, gd1, (true, 6), 0), nb),
        (run_got(ET_DYN, STB_GLOBAL, 0, 0, gd, (false, 6), 0), "lacks required PT_DYNAMIC"),
        (run_got(ET_EXEC, STB_GLOBAL, GLOB, 0, gd, (true, 6), 0x1028), "static GOT slot 0x3000"),
    ] {
        chk_fail(&r, "X86_GOT_SLOT_INVALID", Some("caller"), sub);
    }
    let r_cro = run_got(ET_DYN, STB_GLOBAL, GLOB, 0, gd, (false, 5), 0);
    chk_fail(&r_cro, "UNSUPPORTED_RELOC_SECTION", Some("caller"), ".crel.rodata");
    assert!(run_got(ET_EXEC, STB_GLOBAL, GLOB, 0, gd, (true, 6), 0x1020).passed());
    assert!(run_got(ET_DYN, STB_GLOBAL, REL, 0x1020, gd1, (true, 6), 0).passed());
}
