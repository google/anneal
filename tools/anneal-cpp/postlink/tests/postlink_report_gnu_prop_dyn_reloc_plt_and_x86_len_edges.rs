// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration coverage for `anneal_postlink`: `format_human_report`,
//! `.note.gnu.property` / `PT_GNU_PROPERTY` alignment, `DT_GNU_HASH` perms,
//! `R_AARCH64_TLSDESC` width, `PT_LOAD` overlap, `SHT_RELR`, `GOTPCRELX`,
//! `DT_PLTGOT[0..3]` PLT overlap, and x86-64 length decoding.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        EM_AARCH64 as A64, EM_X86_64 as X64, ET_DYN, ET_EXEC, ET_REL,
        GNU_PROPERTY_X86_FEATURE_1_AND as X_AND, GNU_PROPERTY_X86_FEATURE_1_IBT as X_IBT,
        GNU_PROPERTY_X86_FEATURE_1_SHSTK as X_SH, NT_GNU_PROPERTY_TYPE_0 as NT_PROP, PF_R as R,
        PF_W as W, PF_X as X, PT_DYNAMIC, PT_GNU_PROPERTY, PT_GNU_RELRO, PT_GNU_STACK, PT_LOAD,
        R_AARCH64_TLSDESC, R_X86_64_GLOB_DAT, R_X86_64_GOTPCRELX, R_X86_64_JUMP_SLOT,
        R_X86_64_PC32, R_X86_64_PLT32, SHF_ALLOC as SA, SHF_EXECINSTR as SE, SHF_WRITE as SW,
        SHT_DYNSYM, SHT_NOTE, SHT_PROGBITS, SHT_RELA, SHT_RELR, SHT_STRTAB, SHT_SYMTAB, STB_LOCAL,
        STT_FUNC,
    },
    format_human_report,
    x86_len::rip_rel_pc_bias,
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

type Sym = (&'static str, u8, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);
type DynSpec<'a> = (&'a [(u64, u32, u32, i64)], &'a [u64], Vec<Sec>);

fn p32(o: &mut Vec<u8>, w: &[u32]) {
    w.iter().for_each(|v| o.extend(v.to_le_bytes()));
}
fn p64(o: &mut Vec<u8>, w: &[u64]) {
    w.iter().for_each(|v| o.extend(v.to_le_bytes()));
}

fn symtab(syms: &[Sym]) -> [Vec<u8>; 2] {
    let (mut st, mut out) = (vec![0u8], vec![0u8; 24]);
    for &(nm, b, t, ot, sh, va, sz) in syms {
        let off = if nm.is_empty() {
            0
        } else {
            let p = st.len() as u32;
            st.extend(nm.as_bytes());
            st.push(0);
            p
        };
        p32(&mut out, &[off]);
        out.extend([(b << 4) | (t & 0xf), ot]);
        out.extend(sh.to_le_bytes());
        p64(&mut out, &[va, sz]);
    }
    [out, st]
}

fn rela(rows: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut o = Vec::with_capacity(rows.len() * 24);
    rows.iter()
        .for_each(|&(r, s, t, a)| p64(&mut o, &[r, (u64::from(s) << 32) | u64::from(t), a as u64]));
    o
}

fn build_elf(em: (u16, u16), phs: &[Phdr], text: Vec<u8>, syms: &[Sym], ex: Vec<Sec>) -> Vec<u8> {
    let [sb, stb] = symtab(syms);
    let si = 1 + syms.iter().take_while(|s| s.1 == STB_LOCAL).count() as u32;
    let mut secs = vec![
        (".text", SHT_PROGBITS, SA | SE, phs.first().map_or(0, |p| p.3), 0, 0, 0, text),
        (".symtab", SHT_SYMTAB, 0, 0, 3, si, 24, sb),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, stb),
    ];
    secs.extend(ex);
    let (mut shstr, mut noffs) = (vec![0u8], Vec::with_capacity(secs.len() + 1));
    for s in &secs {
        noffs.push(shstr.len() as u32);
        shstr.extend(s.0.as_bytes());
        shstr.push(0);
    }
    noffs.push(shstr.len() as u32);
    shstr.extend(b".shstrtab\0");
    secs.push((".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 0, shstr));
    let mut buf = vec![0u8; 64];
    phs.iter().for_each(|&(pt, pf, off, va, fsz, msz, al)| {
        p32(&mut buf, &[pt, pf]);
        p64(&mut buf, &[off, va, va, fsz, msz, al]);
    });
    let mut offs = vec![0u64; secs.len()];
    for fixed in [true, false] {
        for (i, s) in secs.iter().enumerate() {
            if (s.3 != 0) == fixed {
                let pos = if fixed { s.3 as usize } else { (buf.len() + 7) & !7 };
                buf.resize(buf.len().max(pos + s.7.len()), 0);
                buf[pos..pos + s.7.len()].copy_from_slice(&s.7);
                offs[i] = pos as u64;
            }
        }
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend([0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        p32(&mut buf, &[noffs[i], s.1]);
        p64(&mut buf, &[s.2, s.3, offs[i], s.7.len() as u64]);
        p32(&mut buf, &[s.4, s.5]);
        p64(&mut buf, &[8, s.6]);
    }
    let (pe, po, n) = (
        if phs.is_empty() { 0 } else { 56 },
        if phs.is_empty() { 0 } else { 64 },
        secs.len() as u32,
    );
    let mut hdr = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    p32(&mut hdr, &[u32::from(em.0) | (u32::from(em.1) << 16), 1]);
    p64(&mut hdr, &[0x1000, po, shoff]);
    p32(&mut hdr, &[0, 64 | (pe << 16), (phs.len() as u32) | (64 << 16), (n + 1) | (n << 16)]);
    buf[..64].copy_from_slice(&hdr);
    buf
}

/// Builds an `ET_DYN` image with explicit `.text`/RO/RW segment base vaddrs
/// (`seg_vas = (text_va, ro_va, rw_va)`) and runs `audit_elf` against `obj`.
///
/// `verified_sym = (name, vaddr, size)` defines the audited function inside
/// `.text`, `text_bytes` populates `.text`, and `dyn_spec` supplies
/// `(dyn_relocs, dyn_entries, extra_secs)` for `.rela.dyn`
/// `(r_offset, sym_idx, r_type, r_addend)`, raw `.dynamic` `(d_tag, d_val)`
/// entries, and additional sections.
fn audit_dyn_elf(
    machine: u16,
    obj: &[u8],
    seg_vas: (u64, u64, u64),
    verified_sym: (&'static str, u64, u64),
    text_bytes: Vec<u8>,
    dyn_spec: DynSpec<'_>,
) -> AuditReport {
    let (txt, ro, rw) = seg_vas;
    let (dyn_relocs, dyn_entries, extra_secs) = dyn_spec;
    let ([ds, dst], rd_b, pg) =
        (symtab(&[("ext", 1, STT_FUNC, 0, 0, 0, 0)]), rela(dyn_relocs), 0x1_0000u64);
    let mut tg = Vec::new();
    p64(&mut tg, &[5, ro + 0x160, 6, ro + 0x100, 10, dst.len() as u64, 11, 24]);
    if !rd_b.is_empty() {
        p64(&mut tg, &[7, ro + 0x200, 8, rd_b.len() as u64, 9, 24]);
    }
    p64(&mut tg, dyn_entries);
    p64(&mut tg, &[0, 0]);
    let mut ex = vec![
        (".dynsym", SHT_DYNSYM, SA, ro + 0x100, 5, 1, 24, ds),
        (".dynstr", SHT_STRTAB, SA, ro + 0x160, 0, 0, 0, dst),
        (".rela.dyn", SHT_RELA, SA, ro + 0x200, 4, 0, 24, rd_b),
        (".dynamic", SHT_PROGBITS, SA | SW, rw + 0x100, 0, 0, 16, tg.clone()),
    ];
    ex.extend(extra_secs);
    let tsz = tg.len() as u64;
    let phs = [
        (PT_LOAD, R | X, txt, txt, 0x40, 0x40, pg),
        (PT_LOAD, R, ro, ro, 0x400, 0x400, pg),
        (PT_LOAD, R | W, rw, rw, 0x400, pg, pg),
        (PT_GNU_RELRO, R, rw, rw, pg, pg, 1),
        (PT_DYNAMIC, R | W, rw + 0x100, rw + 0x100, tsz, tsz, 8),
        (PT_GNU_STACK, R | W, 0, 0, 0, 0, 16),
    ];
    let sym = [gfn(verified_sym.0, verified_sym.1, verified_sym.2)];
    aud(&build_elf((ET_DYN, machine), &phs, text_bytes, &sym, ex), obj, verified_sym.0, false)
}

fn gfn(nm: &'static str, va: u64, sz: u64) -> Sym {
    (nm, 1, STT_FUNC, 0, 1, va, sz)
}
fn obj1(m: u16, c: &[u8]) -> Vec<u8> {
    build_elf((ET_REL, m), &[], c.to_vec(), &[gfn("foo", 0, c.len() as u64)], vec![])
}
fn ext_obj(c: &[u8], off: u64, rt: u32, add: i64) -> Vec<u8> {
    let syms = [("ext", 1, STT_FUNC, 0, 0, 0, 0), gfn("caller", 0, c.len() as u64)];
    let ex = vec![(".rela.text", SHT_RELA, 0, 0, 2, 1, 24, rela(&[(off, 1, rt, add)]))];
    build_elf((ET_REL, X64), &[], c.to_vec(), &syms, ex)
}
fn aud(l: &[u8], o: &[u8], s: &str, sys: bool) -> AuditReport {
    let m = Manifest {
        schema_version: SCHEMA_VERSION,
        symbols: vec![ManifestSymbol { name: s.into(), object: None, allow_syscalls: sys }],
    };
    audit_elf(l, &[ObjectInput { label: "unit.o".into(), bytes: o }], &m, &AuditConfig::default())
        .unwrap()
}
fn chk(r: &AuditReport, code: &str, sym: Option<&str>, sub: &str) {
    assert!(!r.passed(), "expected {code}, got PASS");
    let f = r
        .findings
        .iter()
        .find(|f| f.code == code && f.message.contains(sub))
        .unwrap_or_else(|| panic!("missing {code} in {:?}", r.findings));
    assert!(sym.is_none() || f.symbol.as_deref() == sym);
}

#[test]
fn report_format_and_gnu_property_alignment_and_presence_edges() {
    let obj = obj1(X64, &[0xc3]);
    let ss =
        [0x1000u64.to_le_bytes().as_slice(), &[32], &0x1040u64.to_le_bytes(), &[0x80, 1]].concat();
    let mk = |bits: u32, ph: bool, va: u64, off: u64, lc: u8| {
        let mut n = Vec::with_capacity(32);
        p32(&mut n, &[4, 16, NT_PROP]);
        n.extend(b"GNU\0");
        p32(&mut n, &[X_AND, 4, bits, 0]);
        let mut phs = vec![
            (PT_LOAD, R | X, 0x1000, 0x1000, 1, 1, 0x1000),
            (PT_LOAD, R, 0x2000, 0x2000, 0x40, 0x40, 0x1000),
            (PT_GNU_STACK, R | W, 0, 0, 0, 0, 16),
        ];
        if ph {
            let sz = if va == off { n.len() as u64 } else { 0 };
            phs.push((PT_GNU_PROPERTY, R, off, va, sz, sz, 8));
        }
        let ex = vec![
            (".note.gnu.property", SHT_NOTE, SA, 0x2000, 0, 0, 0, n),
            (".stack_sizes", SHT_PROGBITS, 0, 0, 0, 0, 0, ss.clone()),
        ];
        let l = build_elf((ET_EXEC, X64), &phs, vec![lc], &[gfn("foo", 0x1000, 1)], ex);
        aud(&l, &obj, "foo", false)
    };
    let (h, r_sh) = (format_human_report, mk(X_IBT | X_SH, true, 0x2000, 0x2000, 0xc3));
    assert!(r_sh.passed(), "{:?}", r_sh.findings);
    let txt = h(&r_sh);
    assert!(
        txt.contains("x86_shstk=true") && txt.contains("max_verified=Some(32) max_image=Some(128)")
    );
    assert!(txt.contains("symbol `foo`") && txt.contains("status=OK"));
    assert!(h(&mk(X_IBT, true, 0x2000, 0x2000, 0xc3)).contains("x86_shstk=false"));
    let r_bad = mk(X_IBT | X_SH, true, 0x2000, 0x2000, 0x90);
    chk(&r_bad, "TEXT_BYTE_MISMATCH", Some("foo"), "");
    let btxt = h(&r_bad);
    assert!(btxt.contains("symbol `foo`") && btxt.contains("status=FAIL"));
    let r_sec = mk(X_IBT, false, 0x2000, 0x2000, 0xc3);
    assert!(r_sec.passed() && r_sec.gnu_properties.present);
    assert!(
        !r_sec.gnu_properties.pt_gnu_property_present
            && h(&r_sec).contains("gnu.property (phdr=false):")
    );
    for (va, off) in [(0x2004u64, 0x2000u64), (0x2000, 0x2004)] {
        chk(&mk(X_IBT, true, va, off, 0xc3), "GNU_PROPERTY_PARSE_ERROR", None, "8-byte aligned");
    }
}

#[test]
fn dynamic_gnu_hash_segment_and_aarch64_tlsdesc_width_edges() {
    let x_obj = obj1(X64, &[0xc3]);
    let mut gh = Vec::with_capacity(28);
    p32(&mut gh, &[1, 1, 1, 0]);
    p64(&mut gh, &[0]);
    p32(&mut gh, &[0]);
    for ro in [false, true] {
        let gva = if ro { 0x2_0300 } else { 0x3_0200 };
        let gs = vec![(".gnu.hash", SHT_PROGBITS, SA, gva, 0, 0, 0, gh.clone())];
        let vas = (0x1_0000, 0x2_0000, 0x3_0000);
        let rep = audit_dyn_elf(
            X64,
            &x_obj,
            vas,
            ("foo", 0x1_0000, 1),
            vec![0xc3],
            (&[], &[0x6fff_fef5, gva], gs),
        );
        if ro {
            assert!(rep.passed(), "{:?}", rep.findings);
        } else {
            chk(&rep, "DYNAMIC_TABLE_INVALID", None, "non-RO PT_LOAD");
        }
    }
    // Place RW (`0x1_0000`) directly below verified `.text` (`0x2_0000`) so
    // `0x1_fff8` overlaps `[0x2_0000, 0x2_0004)` via its 16 B width while
    // `0x1_fff0` ends cleanly at `0x2_0000` (testing 16 B vs 8 B boundary).
    let a64 = [0xc0u8, 0x03, 0x5f, 0xd6];
    let a_obj = obj1(A64, &a64);
    for (ro, fail) in [(0x1_fff8u64, true), (0x1_fff0u64, false)] {
        let rd = &[(ro, 1, R_AARCH64_TLSDESC, 0)];
        let vas = (0x2_0000, 0x3_0000, 0x1_0000);
        let rep =
            audit_dyn_elf(A64, &a_obj, vas, ("foo", 0x2_0000, 4), a64.to_vec(), (rd, &[], vec![]));
        if fail {
            chk(&rep, "DYNAMIC_RELOC_MUTATES_VERIFIED", Some("foo"), "width 16 B");
        } else {
            assert!(rep.passed(), "{:?}", rep.findings);
        }
    }
}

#[test]
fn load_overlap_relr_gotpcrelx_and_plt_got_reserved_edges() {
    let x_obj = obj1(X64, &[0xc3]);
    for al in [0x1_0000u64, 0x1000u64] {
        let phs = [
            (PT_LOAD, R | X, 0x1000, 0x1000, 0x1000, 0x1000, 0x1000),
            (PT_LOAD, R, 0x2000, 0x2000, 0x100, 0x100, al),
            (PT_GNU_STACK, R | W, 0, 0, 0, 0, 16),
        ];
        let ro = vec![(".rodata", SHT_PROGBITS, SA, 0x2000, 0, 0, 0, vec![0u8; 0x100])];
        let l = build_elf((ET_EXEC, X64), &phs, vec![0xc3], &[gfn("foo", 0x1000, 1)], ro);
        let rep = aud(&l, &x_obj, "foo", false);
        if al == 0x1_0000 {
            chk(&rep, "LOAD_SEGMENT_OVERLAP", None, "0x10000");
        } else {
            assert!(rep.passed(), "{:?}", rep.findings);
        }
    }
    let relr_s = vec![(".relr.text", SHT_RELR, 0, 0, 0, 1, 8, vec![0u8; 8])];
    let relr_obj = build_elf((ET_REL, X64), &[], vec![0xc3], &[gfn("foo", 0, 1)], relr_s);
    let ph1 =
        [(PT_LOAD, R | X, 0x1000, 0x1000, 1, 1, 0x1000), (PT_GNU_STACK, R | W, 0, 0, 0, 0, 16)];
    let l1 = build_elf((ET_EXEC, X64), &ph1, vec![0xc3], &[gfn("foo", 0x1000, 1)], vec![]);
    chk(&aud(&l1, &relr_obj, "foo", false), "UNSUPPORTED_RELOC_SECTION", Some("foo"), ".relr.text");

    let mut gc = vec![0x8bu8, 0x05, 0, 0, 0, 0, 0xc3];
    let got_obj = ext_obj(&gc, 2, R_X86_64_GOTPCRELX, -4);
    gc[2..6].copy_from_slice(&0x1_fffa_u32.to_le_bytes());
    let gs = vec![(".got", SHT_PROGBITS, SA | SW, 0x3_0000, 0, 0, 0, vec![0u8; 8])];
    let std_vas = (0x1_0000, 0x2_0000, 0x3_0000);
    let got_rd = &[(0x3_0000, 1, R_X86_64_GLOB_DAT, 0)];
    let rg = audit_dyn_elf(X64, &got_obj, std_vas, ("caller", 0x1_0000, 7), gc, (got_rd, &[], gs));
    assert!(rg.passed(), "{:?}", rg.findings);

    let plt_obj = ext_obj(&[0xe8, 0, 0, 0, 0, 0xc3], 1, R_X86_64_PLT32, -4);
    for (slot, ok) in [(0x3_0010u64, false), (0x3_0018u64, true)] {
        let mut lt = vec![0xe8u8, 0x1b, 0, 0, 0, 0xc3];
        lt.resize(0x20, 0x90);
        let mut plt = vec![0xffu8, 0x25];
        plt.extend(((slot as i64 - 0x1_0026) as i32).to_le_bytes());
        let ps = vec![
            (".plt", SHT_PROGBITS, SA | SE, 0x1_0020, 0, 0, 0, plt),
            (".got.plt", SHT_PROGBITS, SA | SW, 0x3_0000, 0, 0, 0, vec![0u8; 0x20]),
        ];
        let rd = &[(slot, 1, R_X86_64_JUMP_SLOT, 0)];
        let rep = audit_dyn_elf(
            X64,
            &plt_obj,
            std_vas,
            ("caller", 0x1_0000, 6),
            lt,
            (rd, &[3, 0x3_0000, 24, 0], ps),
        );
        if ok {
            assert!(rep.passed(), "{:?}", rep.findings);
        } else {
            chk(&rep, "X86_DISP32_MISMATCH", Some("caller"), "PLT stub");
        }
    }
}

#[test]
fn x86_len_prefix_imm_z_modrm_and_opcode_decode_edges() {
    let cases: &[(&[u8], usize, i64)] = &[
        (&[0x66, 0xc7, 0x05, 0, 0, 0, 0, 0x34, 0x12], 3, -6),
        (&[0x0f, 0x05, 0x48, 0x8b, 0x05, 0, 0, 0, 0], 5, -4),
        (&[0x64, 0x48, 0x8b, 0x05, 0, 0, 0, 0], 4, -4),
        (&[0x65, 0x48, 0x8b, 0x05, 0, 0, 0, 0], 4, -4),
        (&[0xcd, 0x29, 0x48, 0x8b, 0x05, 0, 0, 0, 0], 5, -4),
        (&[0x8f, 0x05, 0, 0, 0, 0], 2, -4),
        (&[0x0f, 0xff, 0x05, 0, 0, 0, 0], 3, -4),
        (&[0x0f, 0xa3, 0x05, 0, 0, 0, 0], 3, -4),
        (&[0xc9, 0x48, 0x8b, 0x05, 0, 0, 0, 0], 4, -4),
        (&[0xcc, 0x48, 0x8b, 0x05, 0, 0, 0, 0], 4, -4),
        (&[0x48, 0x63, 0x05, 0, 0, 0, 0], 3, -4),
        (&[0xf4, 0x48, 0x8b, 0x05, 0, 0, 0, 0], 4, -4),
        (&[0x04, 0x01, 0x48, 0x8b, 0x05, 0, 0, 0, 0], 5, -4),
        (&[0x0f, 0xa5, 0x05, 0, 0, 0, 0], 3, -4),
        (&[0x0f, 0xa4, 0x05, 0, 0, 0, 0, 1], 3, -5),
    ];
    for &(code, off, bias) in cases {
        assert_eq!(rip_rel_pc_bias(code, off), Some(bias), "code={code:02x?}");
        assert_eq!(rip_rel_pc_bias(code, off + 1), None, "off+1 {code:02x?}");
    }
    for &(bytes, roff, add, sys) in &[
        (&[0x66u8, 0xc7, 0x05, 0, 0, 0, 0, 0x34, 0x12, 0xc3][..], 3usize, -6i64, false),
        (&[0x0f, 0x05, 0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3], 5, -4, true),
    ] {
        let (mut code, len, ro) = (bytes.to_vec(), bytes.len() as u64, vec![1u8, 2, 3, 4]);
        let r_sec =
            (".rela.text", SHT_RELA, 0, 0, 2, 1, 24, rela(&[(roff as u64, 2, R_X86_64_PC32, add)]));
        let (ox, os) = (
            vec![(".rodata", SHT_PROGBITS, SA, 0, 0, 0, 0, ro.clone()), r_sec],
            [gfn("foo", 0, len), ("ro_v", 1, 1, 0, 4, 0, 4)],
        );
        let obj = build_elf((ET_REL, X64), &[], code.clone(), &os, ox);
        code[roff..roff + 4]
            .copy_from_slice(&(((0x2000i64 - (0x1000 + roff as i64)) + add) as i32).to_le_bytes());
        let phs = [
            (PT_LOAD, R | X, 0x1000, 0x1000, len, len, 0x1000),
            (PT_LOAD, R, 0x2000, 0x2000, 4, 4, 0x1000),
            (PT_GNU_STACK, R | W, 0, 0, 0, 0, 16),
        ];
        let (ls, lx) = (
            [gfn("foo", 0x1000, len), ("ro_v", 1, 1, 0, 4, 0x2000, 4)],
            vec![(".rodata", SHT_PROGBITS, SA, 0x2000, 0, 0, 0, ro)],
        );
        let rep = aud(&build_elf((ET_EXEC, X64), &phs, code, &ls, lx), &obj, "foo", sys);
        assert!(rep.passed(), "unexpected findings: {:?}", rep.findings);
    }
}
