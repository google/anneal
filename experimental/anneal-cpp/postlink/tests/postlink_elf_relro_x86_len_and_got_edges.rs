// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case coverage for `anneal_postlink::elf`, `anneal_postlink::audit_elf`,
//! and `anneal_postlink::x86_len`: ELF header/section/dynamic guards, RELRO
//! overflow and `.got.plt` coverage, x86-64 PC-relative/GOT slot bounds, and
//! VEX/Group-3/3-byte instruction length decoding.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        Elf64, EM_X86_64, ET_DYN, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_RELRO, PT_GNU_STACK,
        PT_LOAD, R_X86_64_PC32, R_X86_64_REX_GOTPCRELX, SHF_ALLOC, SHF_COMPRESSED, SHF_EXECINSTR,
        SHF_WRITE, SHT_DYNSYM, SHT_PROGBITS, SHT_RELA, SHT_STRTAB, SHT_SYMTAB, STB_LOCAL, STT_FUNC,
    },
    x86_len::{pc_rel_disp32_bias, rip_rel_pc_bias},
    AuditConfig, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const STB_GLOBAL: u8 = 1;

type Sym = (&'static str, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);

fn p32(out: &mut Vec<u8>, ws: &[u32]) {
    ws.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn p64(out: &mut Vec<u8>, ws: &[u64]) {
    ws.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn symtab(syms: &[Sym]) -> [Vec<u8>; 2] {
    let mut strs = vec![0u8];
    let mut out = vec![0u8; 24];
    for &(name, bind, ty, shndx, val, sz) in syms {
        let off = if name.is_empty() {
            0
        } else {
            let p = strs.len() as u32;
            strs.extend_from_slice(name.as_bytes());
            strs.push(0);
            p
        };
        p32(&mut out, &[off]);
        out.extend_from_slice(&[(bind << 4) | (ty & 0x0f), 0]);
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

fn build_elf(
    et: u16,
    phs: &[Phdr],
    text: Vec<u8>,
    syms: &[Sym],
    ex: Vec<Sec>,
    fix: &[(usize, usize)],
) -> (Vec<u8>, u64) {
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
    let entry = phs.first().map_or(0x1000, |p| p.3);
    let mut hdr = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    p32(&mut hdr, &[u32::from(et) | (u32::from(EM_X86_64) << 16), 1]);
    p64(&mut hdr, &[entry, po, shoff]);
    p32(&mut hdr, &[0, 64 | (pe << 16), (phs.len() as u32) | (64 << 16), (n + 1) | (n << 16)]);
    buf[..64].copy_from_slice(&hdr);
    (buf, shoff)
}

fn rel(text: Vec<u8>, syms: &[Sym], ex: Vec<Sec>) -> (Vec<u8>, u64) {
    build_elf(ET_REL, &[], text, syms, ex, &[])
}

fn chk(img: &[u8], obj: &[u8], cfg: &AuditConfig, code: &str, sym: Option<&str>, sub: &str) {
    let m = Manifest {
        schema_version: SCHEMA_VERSION,
        symbols: vec![ManifestSymbol { name: "foo".into(), object: None, allow_syscalls: false }],
    };
    let r = audit_elf(img, &[ObjectInput { label: "u.o".into(), bytes: obj }], &m, cfg).unwrap();
    assert!(!r.passed(), "expected {code}, got PASS");
    let f = r.findings.iter().find(|f| f.code == code && f.message.contains(sub));
    let f = f.unwrap_or_else(|| panic!("missing {code} ({sub}) in {:?}", r.findings));
    assert!(sym.is_none() || f.symbol.as_deref() == sym);
}

#[test]
fn elf_header_shstrtab_symtab_rela_and_stack_sizes_parse_edges() {
    let r_ok = rela(&[(0, 1, R_X86_64_PC32, -4)]);
    let os = [("foo", STB_GLOBAL, STT_FUNC, 1, 0, 1)];
    let (base, shoff) =
        rel(vec![0xc3], &os, vec![(".rela.text", SHT_RELA, 0, 0, 2, 1, 24, r_ok.clone())]);
    let n_shdrs = Elf64::parse(&base).unwrap().shdrs.len();
    assert_eq!(n_shdrs, 6);

    // Extended e_shnum resolution reads shdr[0].sh_size when e_shnum == 0.
    let mut ext = base.clone();
    ext[60..62].copy_from_slice(&0u16.to_le_bytes());
    let s0 = shoff as usize;
    ext[s0 + 32..s0 + 40].copy_from_slice(&(n_shdrs as u64).to_le_bytes());
    assert_eq!(Elf64::parse(&ext).unwrap().shdrs.len(), n_shdrs);

    // Header e_version, e_shentsize, compressed .shstrtab, and entsize guards.
    for (off, val, sub) in [
        (20, &2u32.to_le_bytes()[..], "unsupported e_version"),
        (58, &32u16.to_le_bytes()[..], "unexpected e_shentsize"),
        (s0 + 5 * 64 + 8, &SHF_COMPRESSED.to_le_bytes()[..], ".shstrtab is compressed"),
        (s0 + 2 * 64 + 56, &16u64.to_le_bytes()[..], "unexpected symtab"),
        (s0 + 4 * 64 + 56, &16u64.to_le_bytes()[..], "unexpected SHT_RELA sh_entsize"),
    ] {
        let mut bad = base.clone();
        bad[off..off + val.len()].copy_from_slice(val);
        let err = Elf64::parse(&bad).unwrap_err();
        assert!(err.contains(sub), "expected `{sub}`, got `{err}`");
    }

    // Duplicate SHT_RELA targeting section 1 in ET_REL must fail closed.
    let (dup_rela, _) = rel(
        vec![0xc3],
        &os,
        vec![
            (".rela.text", SHT_RELA, 0, 0, 2, 1, 24, r_ok.clone()),
            (".rela.text.dup", SHT_RELA, 0, 0, 2, 1, 24, r_ok),
        ],
    );
    let err_dup = Elf64::parse(&dup_rela).unwrap_err();
    assert!(err_dup.contains("duplicate SHT_RELA"), "{err_dup}");

    // Overflowing and unterminated ULEB128 frame sizes in .stack_sizes.
    let mut ovf = 0x1000u64.to_le_bytes().to_vec();
    ovf.extend_from_slice(&[0x80; 9]);
    ovf.push(0x02);
    let mut unterm = 0x1000u64.to_le_bytes().to_vec();
    unterm.push(0x80);
    for (data, sub) in [(ovf, "ULEB128 overflow"), (unterm, "unterminated ULEB128")] {
        let (b, _) =
            rel(vec![0xc3], &os, vec![(".stack_sizes", SHT_PROGBITS, 0, 0, 0, 0, 0, data)]);
        let err = Elf64::parse(&b).unwrap().parse_stack_sizes().unwrap_err();
        assert!(err.contains(sub), "expected `{sub}`, got `{err}`");
    }
}

#[test]
fn elf_dynamic_phdr_count_readability_and_null_terminator_edges() {
    let syms = [("foo", STB_GLOBAL, STT_FUNC, 1, 0x1000, 1)];
    let mut dyn_no_null = Vec::new();
    p64(&mut dyn_no_null, &[24, 0]);
    let mut dyn_ok = dyn_no_null.clone();
    p64(&mut dyn_ok, &[0, 0]);

    let make_dyn = |phs: &[Phdr], data: Vec<u8>| {
        build_elf(
            ET_DYN,
            phs,
            vec![0xc3],
            &syms,
            vec![(".dynamic", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 0x2000, 0, 0, 16, data)],
            &[(1, 0x1000), (4, 0x2000)],
        )
        .0
    };

    let ok_phs = [
        (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 1, 1, 0x1000),
        (PT_LOAD, PF_R | PF_W, 0x2000, 0x2000, 32, 32, 0x1000),
        (PT_DYNAMIC, PF_R | PF_W, 0x2000, 0x2000, 32, 32, 8),
    ];
    assert!(Elf64::parse(&make_dyn(&ok_phs, dyn_ok.clone())).unwrap().parse_dynamic_info().is_ok());

    let dup_phs =
        [ok_phs[0], ok_phs[1], ok_phs[2], (PT_DYNAMIC, PF_R | PF_W, 0x2000, 0x2000, 32, 32, 8)];
    let non_r_phs = [
        ok_phs[0],
        (PT_LOAD, PF_W, 0x2000, 0x2000, 32, 32, 0x1000),
        (PT_DYNAMIC, PF_W, 0x2000, 0x2000, 32, 32, 8),
    ];
    let no_null_phs = [
        ok_phs[0],
        (PT_LOAD, PF_R | PF_W, 0x2000, 0x2000, 16, 16, 0x1000),
        (PT_DYNAMIC, PF_R | PF_W, 0x2000, 0x2000, 16, 16, 8),
    ];

    for (phs, data, sub) in [
        (&dup_phs[..], dyn_ok.clone(), "PT_DYNAMIC program headers"),
        (&non_r_phs[..], dyn_ok, "non-readable PT_LOAD"),
        (&no_null_phs[..], dyn_no_null, "lacks DT_NULL"),
    ] {
        let err = Elf64::parse(&make_dyn(phs, data)).unwrap().parse_dynamic_info().unwrap_err();
        assert!(err.contains(sub), "expected `{sub}`, got `{err}`");
    }
}

#[test]
fn audit_relro_u64_overflow_and_bind_now_got_plt_coverage() {
    let os = [("foo", STB_GLOBAL, STT_FUNC, 1, 0, 1)];
    let (obj, _) = rel(vec![0xc3], &os, vec![]);

    // PT_GNU_RELRO p_vaddr + p_memsz overflowing u64 must emit RELRO_INVALID.
    let ovf_phs = [
        (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 1, 1, 0x1000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
        (PT_GNU_RELRO, PF_R, 0x2000, u64::MAX - 8, 64, 64, 1),
    ];
    let ls = [("foo", STB_GLOBAL, STT_FUNC, 1, 0x1000, 1)];
    let (ovf_img, _) = build_elf(ET_DYN, &ovf_phs, vec![0xc3], &ls, vec![], &[(1, 0x1000)]);
    chk(&ovf_img, &obj, &AuditConfig::default(), "RELRO_INVALID", None, "overflows u64");

    // BIND_NOW + require_relro with .got.plt outside page-rounded RELRO.
    let [dsym, dstr] = symtab(&[]);
    let mut dynb = Vec::new();
    p64(&mut dynb, &[5, 0x2060, 6, 0x2000, 10, dstr.len() as u64, 11, 24, 24, 0, 0, 0]);
    let dyn_len = dynb.len() as u64;
    let rw_secs = |got_plt_va: u64| {
        let rw_filesz = got_plt_va - 0x3000 + 8;
        let rw_memsz = rw_filesz.max(0x1000);
        let phs = [
            (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 1, 1, 0x1000),
            (PT_LOAD, PF_R, 0x2000, 0x2000, 0x100, 0x100, 0x1000),
            (PT_LOAD, PF_R | PF_W, 0x3000, 0x3000, rw_filesz, rw_memsz, 0x1000),
            (PT_GNU_RELRO, PF_R, 0x3000, 0x3000, 0x1000, 0x1000, 1),
            (PT_DYNAMIC, PF_R | PF_W, 0x3100, 0x3100, dyn_len, dyn_len, 8),
            (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
        ];
        let ex = vec![
            (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2000, 5, 1, 24, dsym.clone()),
            (".dynstr", SHT_STRTAB, SHF_ALLOC, 0x2060, 0, 0, 0, dstr.clone()),
            (".got", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 0x3000, 0, 0, 0, vec![0; 8]),
            (".dynamic", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 0x3100, 0, 0, 16, dynb.clone()),
            (".got.plt", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, got_plt_va, 0, 0, 0, vec![0; 8]),
        ];
        let fix = [
            (1, 0x1000),
            (4, 0x2000),
            (5, 0x2060),
            (6, 0x3000),
            (7, 0x3100),
            (8, got_plt_va as usize),
        ];
        build_elf(ET_DYN, &phs, vec![0xc3], &ls, ex, &fix).0
    };

    let cfg = AuditConfig { require_relro: true, ..Default::default() };
    chk(&rw_secs(0x4000), &obj, &cfg, "RELRO_GOT_UNCOVERED", None, ".got.plt is not covered");
    let m = Manifest {
        schema_version: SCHEMA_VERSION,
        symbols: vec![ManifestSymbol { name: "foo".into(), object: None, allow_syscalls: false }],
    };
    let cov =
        audit_elf(&rw_secs(0x3200), &[ObjectInput { label: "u.o".into(), bytes: &obj }], &m, &cfg)
            .unwrap();
    assert!(cov.passed(), "{:?}", cov.findings);
}

#[test]
fn audit_x86_pc32_underflow_and_got_slot_va_bounds() {
    let cfg = AuditConfig::default();

    // R_X86_64_PC32 target VA underflow.
    let lea_code = vec![0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    let os_pc = [("foo", STB_GLOBAL, STT_FUNC, 1, 0, 8), ("bar", STB_GLOBAL, STT_FUNC, 1, 8, 1)];
    let (obj_pc, _) = rel(
        [lea_code.clone(), vec![0xc3]].concat(),
        &os_pc,
        vec![(".rela.text", SHT_RELA, 0, 0, 2, 1, 24, rela(&[(3, 2, R_X86_64_PC32, 0x1000)]))],
    );
    let mut l_pc = [lea_code, vec![0xc3]].concat();
    l_pc[3..7].copy_from_slice(&(-0x2000i32).to_le_bytes());
    let phs_lo = [
        (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 9, 9, 0x1000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let ls_pc =
        [("foo", STB_GLOBAL, STT_FUNC, 1, 0x1000, 8), ("bar", STB_GLOBAL, STT_FUNC, 1, 0x1008, 1)];
    let (img_pc, _) = build_elf(ET_DYN, &phs_lo, l_pc, &ls_pc, vec![], &[(1, 0x1000)]);
    chk(&img_pc, &obj_pc, &cfg, "X86_DISP32_MISMATCH", Some("foo"), "target VA underflow");

    // R_X86_64_REX_GOTPCRELX underflow and u64 overflow.
    let mov_got = vec![0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3];
    let os_got = [("foo", STB_GLOBAL, STT_FUNC, 1, 0, 8), ("g_sym", STB_GLOBAL, 0, 0, 0, 0)];
    let (obj_got, _) = rel(
        mov_got.clone(),
        &os_got,
        vec![(".rela.text", SHT_RELA, 0, 0, 2, 1, 24, rela(&[(3, 2, R_X86_64_REX_GOTPCRELX, -4)]))],
    );

    let mut l_under = mov_got.clone();
    l_under[3..7].copy_from_slice(&(-0x2000i32).to_le_bytes());
    let ls_lo = [("foo", STB_GLOBAL, STT_FUNC, 1, 0x1000, 8)];
    let (img_under, _) = build_elf(ET_DYN, &phs_lo, l_under, &ls_lo, vec![], &[(1, 0x1000)]);
    chk(&img_under, &obj_got, &cfg, "X86_GOT_SLOT_INVALID", Some("foo"), "GOT slot VA underflow");

    let hi_va = 0xffff_ffff_ffff_0000u64;
    let phs_hi = [
        (PT_LOAD, PF_R | PF_X, 0x1000, hi_va, 8, 8, 0x1000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let mut l_over = mov_got;
    l_over[3..7].copy_from_slice(&(0xfff4i32).to_le_bytes());
    let ls_hi = [("foo", STB_GLOBAL, STT_FUNC, 1, hi_va, 8)];
    let (img_over, _) = build_elf(ET_DYN, &phs_hi, l_over, &ls_hi, vec![], &[(1, 0x1000)]);
    chk(&img_over, &obj_got, &cfg, "X86_GOT_SLOT_INVALID", Some("foo"), "GOT slot VA overflow");
}

#[test]
fn x86_len_decodes_vex_group3_and_three_byte_opcodes() {
    // 3-byte VEX (0xc4) maps 2/3, Group 3 (0xf6/0xf7), and 0x0f 0x38/0x3a.
    let cases: &[(&[u8], usize, Option<i64>)] = &[
        (&[0xc4, 0xe2, 0x7d, 0x58, 0x05, 0, 0, 0, 0, 0xc3], 5, Some(-4)),
        (&[0xc4, 0xe3, 0x7d, 0x02, 0x05, 0, 0, 0, 0, 0x01, 0xc3], 5, Some(-5)),
        (&[0xc4, 0xe3, 0x7d, 0x02, 0x05, 0, 0, 0, 0], 5, None),
        (&[0xc4, 0xe4, 0x7d, 0x58, 0x05, 0, 0, 0, 0, 0xc3], 5, None),
        (&[0xf6, 0x05, 0, 0, 0, 0, 0x7f, 0xc3], 2, Some(-5)),
        (&[0xf6, 0x15, 0, 0, 0, 0, 0xc3], 2, Some(-4)),
        (&[0xf7, 0x05, 0, 0, 0, 0, 1, 2, 3, 4, 0xc3], 2, Some(-8)),
        (&[0x66, 0xf7, 0x05, 0, 0, 0, 0, 1, 2, 0xc3], 3, Some(-6)),
        (&[0xf7, 0x15, 0, 0, 0, 0, 0xc3], 2, Some(-4)),
        (&[0x66, 0x0f, 0x38, 0x00, 0x05, 0, 0, 0, 0, 0xc3], 5, Some(-4)),
        (&[0x66, 0x0f, 0x3a, 0x0f, 0x05, 0, 0, 0, 0, 0x03, 0xc3], 5, Some(-5)),
        (&[0x66, 0x0f, 0x3a, 0x0f, 0x05, 0, 0, 0, 0], 5, None),
    ];
    for &(code, off, want) in cases {
        assert_eq!(rip_rel_pc_bias(code, off), want, "{code:02x?}");
        assert_eq!(pc_rel_disp32_bias(code, off), want, "{code:02x?}");
    }
}
