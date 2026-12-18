// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case integration tests for `anneal_postlink`: `x86_len` decoder cases,
//! `Elf64` section/dynamic/GNU-property validation, and `audit_elf` symbol,
//! PLT, rodata, and AArch64 relocation edge cases.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        Elf64, EM_AARCH64, EM_X86_64, ET_DYN, ET_EXEC, ET_REL, NT_GNU_PROPERTY_TYPE_0, PF_R, PF_W,
        PF_X, PT_DYNAMIC, PT_GNU_PROPERTY, PT_GNU_STACK, PT_LOAD, R_AARCH64_ADD_ABS_LO12_NC,
        R_AARCH64_CALL26, R_X86_64_GOTPCREL, R_X86_64_PC32, R_X86_64_PLT32, R_X86_64_RELATIVE,
        SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_NOTE, SHT_PROGBITS, SHT_REL, SHT_RELA, SHT_STRTAB,
        SHT_SYMTAB, STB_LOCAL, STT_FUNC, STT_SECTION,
    },
    x86_len::{pc_rel_disp32_bias, rip_rel_pc_bias},
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const STB_GLOBAL: u8 = 1;
const STT_OBJECT: u8 = 1;
type Sym = (&'static str, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);

fn p32(out: &mut Vec<u8>, words: &[u32]) {
    words.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn p64(out: &mut Vec<u8>, words: &[u64]) {
    words.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn encode_rela(rows: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(rows.len() * 24);
    for &(off, sym, ty, add) in rows {
        p64(&mut out, &[off, (u64::from(sym) << 32) | u64::from(ty), add as u64]);
    }
    out
}

fn build_elf(
    em: (u16, u16),
    phs: &[Phdr],
    text: Vec<u8>,
    syms: &[Sym],
    extra: Vec<Sec>,
    fix: &[(usize, usize)],
) -> Vec<u8> {
    let tva = phs.first().map_or(0, |p| p.3);
    let (mut strs, mut sym_b) = (vec![0u8], vec![0u8; 24]);
    for &(name, bind, ty, shndx, val, sz) in syms {
        let off = if name.is_empty() { 0 } else { strs.len() as u32 };
        if !name.is_empty() {
            strs.extend_from_slice(name.as_bytes());
            strs.push(0);
        }
        p32(&mut sym_b, &[off]);
        sym_b.extend_from_slice(&[(bind << 4) | (ty & 0x0f), 0]);
        sym_b.extend_from_slice(&shndx.to_le_bytes());
        p64(&mut sym_b, &[val, sz]);
    }
    let si = 1 + syms.iter().take_while(|s| s.1 == STB_LOCAL).count() as u32;
    let mut secs = vec![
        (".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, tva, 0, 0, 0, text),
        (".symtab", SHT_SYMTAB, 0, 0, 3, si, 24, sym_b),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, strs),
    ];
    secs.extend(extra);
    let (mut shstr, mut noffs) = (vec![0u8], Vec::with_capacity(secs.len() + 1));
    for s in &secs {
        noffs.push(shstr.len() as u32);
        shstr.extend_from_slice(s.0.as_bytes());
        shstr.push(0);
    }
    noffs.push(shstr.len() as u32);
    shstr.extend_from_slice(b".shstrtab\0");
    secs.push((".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 0, shstr));
    let mut buf = vec![0u8; 64];
    for &(pt, pf, off, va, fsz, msz, al) in phs {
        p32(&mut buf, &[pt, pf]);
        p64(&mut buf, &[off, va, va, fsz, msz, al]);
    }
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
    let (pe, po) = if phs.is_empty() { (0u32, 0u64) } else { (56, 64) };
    let n = secs.len() as u32;
    let mut hdr = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    p32(&mut hdr, &[u32::from(em.0) | (u32::from(em.1) << 16), 1]);
    p64(&mut hdr, &[tva, po, shoff]);
    p32(&mut hdr, &[0, 64 | (pe << 16), (phs.len() as u32) | (64 << 16), (n + 1) | (n << 16)]);
    buf[..64].copy_from_slice(&hdr);
    buf
}

fn obj(arch: u16, text: Vec<u8>, syms: &[Sym], extra: Vec<Sec>) -> Vec<u8> {
    build_elf((ET_REL, arch), &[], text, syms, extra, &[])
}

fn rela_s(rows: &[(u64, u32, u32, i64)]) -> Sec {
    (".rela.text", SHT_RELA, 0, 0, 2, 1, 24, encode_rela(rows))
}

fn audit_one(linked: &[u8], objs: &[(&str, &[u8])], syms: &[&str]) -> AuditReport {
    let inputs: Vec<ObjectInput<'_>> =
        objs.iter().map(|&(l, b)| ObjectInput { label: l.into(), bytes: b }).collect();
    let msyms = syms
        .iter()
        .map(|&n| ManifestSymbol { name: n.into(), object: None, allow_syscalls: false })
        .collect();
    let cfg = AuditConfig { allow_missing_gnu_stack: true, ..AuditConfig::default() };
    let mf = Manifest { schema_version: SCHEMA_VERSION, symbols: msyms };
    audit_elf(linked, &inputs, &mf, &cfg).expect("audit_elf ok")
}

fn has_f(rep: &AuditReport, code: &str, needle: &str) -> bool {
    rep.findings.iter().any(|f| f.code == code && f.message.contains(needle))
}

#[test]
fn x86_len_prefixes_vex_and_immediate_widths() {
    // Short `jmp rel8` (`0xeb`), VEX map 3, `testb imm8`, and `0f 3a` imm8.
    let v3 = [0xc4, 0x03, 0x00, 0x0f, 0x05, 0, 0, 0, 0, 1, 0x8b, 0x05, 0, 0, 0, 0];
    let p3a = [0x66, 0x0f, 0x3a, 0x0f, 0x05, 0, 0, 0, 0, 1, 0x8b, 0x05, 0, 0, 0, 0];
    assert_eq!(rip_rel_pc_bias(&[0xeb, 0, 0x48, 0x8b, 0x05, 0, 0, 0, 0], 5), Some(-4));
    assert_eq!(rip_rel_pc_bias(&v3, 12), Some(-4));
    assert_eq!(rip_rel_pc_bias(&[0xf6, 0x05, 0, 0, 0, 0, 1, 0x8b, 0x05, 0, 0, 0, 0], 9), Some(-4));
    assert_eq!(rip_rel_pc_bias(&p3a, 12), Some(-4));
    // Reject `0x67`, unsupported VEX `map_select == 4`, and `0x66` branches.
    assert_eq!(rip_rel_pc_bias(&[0x67, 0x8b, 0x05, 0, 0, 0, 0], 3), None);
    assert_eq!(rip_rel_pc_bias(&[0xc4, 0x04, 0x00, 0x0f, 0x05, 0, 0, 0, 0, 1], 5), None);
    assert_eq!(pc_rel_disp32_bias(&[0x66, 0xe8, 0, 0, 0, 0], 2), None);
    assert_eq!(pc_rel_disp32_bias(&[0x66, 0x0f, 0x84, 0, 0, 0, 0], 3), None);
}

#[test]
fn elf_parse_section_tables_rel_relr_and_gnu_property_guards() {
    let r_bad = vec![(".rela.text", SHT_RELA, 0, 0, 2, 1, 24, vec![0u8; 25])];
    let bad_rela = obj(EM_X86_64, vec![0xc3], &[], r_bad);
    assert!(Elf64::parse(&bad_rela).unwrap_err().contains("not a multiple of 24"));

    // Allocatable `SHT_REL` skips `r_type == 0` and accepts `r_sym == 0`.
    let mut rel_b = Vec::new();
    p64(&mut rel_b, &[0x1000, 0, 0x1008, u64::from(R_X86_64_RELATIVE)]);
    let fsym = [("foo", STB_GLOBAL, STT_FUNC, 1, 0, 1)];
    let rel_s = vec![(".rel.text", SHT_REL, SHF_ALLOC, 0, 2, 1, 16, rel_b)];
    let rel_ok = obj(EM_X86_64, vec![0xc3], &fsym, rel_s);
    let dyn_rel = Elf64::parse(&rel_ok).unwrap().parse_dynamic_info().expect("SHT_REL ok");
    assert_eq!(dyn_rel.section_relocs.len(), 1);
    assert!(dyn_rel.section_relocs[0].sym_info.is_none());

    // Malformed `.symtab` size and non-`SHT_STRTAB` `sh_link` fail closed.
    let base_o = obj(EM_X86_64, vec![0xc3], &[], vec![]);
    let sh0 = u64::from_le_bytes(base_o[40..48].try_into().unwrap()) as usize;
    let mut bad_sym = base_o.clone();
    bad_sym[sh0 + 160..sh0 + 168].copy_from_slice(&25u64.to_le_bytes());
    assert!(Elf64::parse(&bad_sym).unwrap_err().contains("not a multiple of 24"));
    let mut bad_lnk = base_o;
    bad_lnk[sh0 + 168..sh0 + 172].copy_from_slice(&1u32.to_le_bytes());
    assert!(Elf64::parse(&bad_lnk).unwrap_err().contains("sh_link is not SHT_STRTAB"));

    // Truncated and conflicting `PT_GNU_PROPERTY` checks fail closed.
    let mut note = Vec::new();
    p32(&mut note, &[4, 4, NT_GNU_PROPERTY_TYPE_0]);
    note.extend_from_slice(b"GNU\0\x01\x02\x03\x04");
    let nl = note.len() as u64;
    let mk_prop = |poff: u64, sec_b: Vec<u8>, load_b: Vec<u8>, fix_n: bool| {
        let phs = [
            (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 0x10, 0x10, 0x1000),
            (PT_LOAD, PF_R, 0x2000, 0x2000, 0x40, 0x40, 0x1000),
            (PT_GNU_PROPERTY, PF_R, poff, 0x2000, nl, nl, 8),
        ];
        let fix: &[(usize, usize)] =
            if fix_n { &[(1, 0x1000), (4, 0x2000)] } else { &[(1, 0x1000)] };
        let secs = vec![(".note.gnu.property", SHT_NOTE, SHF_ALLOC, 0x2000, 0, 0, 0, sec_b)];
        let mut elf = build_elf((ET_DYN, EM_X86_64), &phs, vec![0xc3; 16], &[], secs, fix);
        elf.resize(elf.len().max(0x2040), 0);
        elf[0x2000..0x2000 + load_b.len()].copy_from_slice(&load_b);
        elf
    };
    let e_t = Elf64::parse(&mk_prop(0x2000, note.clone(), note.clone(), true))
        .unwrap()
        .parse_gnu_properties()
        .unwrap_err();
    assert!(e_t.contains("truncated GNU property entry header"), "{e_t}");
    let e_p = Elf64::parse(&mk_prop(0x2020, note.clone(), note.clone(), true))
        .unwrap()
        .parse_gnu_properties()
        .unwrap_err();
    assert!(e_p.contains("p_offset bytes conflict"), "{e_p}");
    let mut alt = note.clone();
    alt[16] ^= 0xff;
    let e_s = Elf64::parse(&mk_prop(0x2000, alt, note, false))
        .unwrap()
        .parse_gnu_properties()
        .unwrap_err();
    assert!(e_s.contains("payload conflicts"), "{e_s}");

    // `DT_RELR` bitmap without preceding base address fails closed.
    let mut dyn_b = Vec::new();
    p64(&mut dyn_b, &[36, 0x2000, 35, 8, 37, 8, 0, 0]);
    let phs_relr = [
        (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 0x10, 0x10, 0x1000),
        (PT_LOAD, PF_R, 0x2000, 0x2000, 0x200, 0x200, 0x1000),
        (PT_DYNAMIC, PF_R | PF_W, 0x2100, 0x2100, dyn_b.len() as u64, dyn_b.len() as u64, 8),
    ];
    let dyn_s = vec![(".dynamic", 6, SHF_ALLOC | SHF_WRITE, 0x2100, 0, 0, 16, dyn_b)];
    let mut relr_elf = build_elf(
        (ET_DYN, EM_X86_64),
        &phs_relr,
        vec![0xc3; 16],
        &[],
        dyn_s,
        &[(1, 0x1000), (4, 0x2100)],
    );
    relr_elf[0x2000..0x2008].copy_from_slice(&3u64.to_le_bytes());
    let e_r = Elf64::parse(&relr_elf).unwrap().parse_dynamic_info().unwrap_err();
    assert!(e_r.contains("before any base"), "{e_r}");
}

#[test]
fn audit_elf_catches_oob_text_plt_oob_and_rodata_edges() {
    let code = vec![0xc3u8; 16];
    let rx = PF_R | PF_X;
    let phs_rx = [
        (PT_LOAD, rx, 0x1000, 0x1000, 0x20, 0x20, 0x1000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let obj_ok = obj(EM_X86_64, code.clone(), &[("foo", STB_GLOBAL, STT_FUNC, 1, 0, 16)], vec![]);
    let clean = build_elf(
        (ET_DYN, EM_X86_64),
        &phs_rx,
        code,
        &[("foo", STB_GLOBAL, STT_FUNC, 1, 0x1000, 16)],
        vec![],
        &[(1, 0x1000)],
    );
    assert!(audit_one(&clean, &[("a.o", &obj_ok)], &["foo"]).findings.is_empty());

    // Truncated object `.text` triggers `SYMBOL_INVALID_IN_OBJECT`.
    let mut oob_obj = obj_ok;
    let obj_sh = u64::from_le_bytes(oob_obj[40..48].try_into().unwrap()) as usize;
    oob_obj[obj_sh + 96..obj_sh + 104].copy_from_slice(&0x1000u64.to_le_bytes());
    assert!(has_f(
        &audit_one(&clean, &[("o.o", &oob_obj)], &["foo"]),
        "SYMBOL_INVALID_IN_OBJECT",
        "exceeds file length"
    ));

    // Ambiguous global `.rodata` (`GOTPCREL`) & zero-len `.rodata` (`PC32`).
    let got_t = vec![0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3];
    let syms_ga =
        [("foo", STB_GLOBAL, STT_FUNC, 1, 0, 8), ("shared_ro", STB_GLOBAL, STT_OBJECT, 0, 0, 0)];
    let obj_ga = obj(EM_X86_64, got_t, &syms_ga, vec![rela_s(&[(3, 2, R_X86_64_GOTPCREL, -4)])]);
    let ro4 = vec![(".rodata", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 0, vec![1, 2, 3, 4])];
    let obj_gb = obj(EM_X86_64, vec![0xc3], &[("shared_ro", STB_GLOBAL, STT_OBJECT, 4, 0, 4)], ro4);
    let mut lnk_gt = vec![0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3];
    lnk_gt[3..7].copy_from_slice(&(0x1ff9i32).to_le_bytes());
    let phs_got = [
        (PT_LOAD, rx, 0x1000, 0x1000, 0x10, 0x10, 0x1000),
        (PT_LOAD, PF_R, 0x3000, 0x3000, 0x10, 0x10, 0x1000),
    ];
    let g_sec =
        vec![(".got", SHT_PROGBITS, SHF_ALLOC, 0x3000, 0, 0, 0, 0x3000u64.to_le_bytes().to_vec())];
    let lnk_got = build_elf(
        (ET_EXEC, EM_X86_64),
        &phs_got,
        lnk_gt,
        &[
            ("foo", STB_GLOBAL, STT_FUNC, 1, 0x1000, 8),
            ("shared_ro", STB_GLOBAL, STT_OBJECT, 4, 0x3000, 4),
        ],
        g_sec,
        &[(1, 0x1000), (4, 0x3000)],
    );
    let rep_amb =
        audit_one(&lnk_got, &[("a.o", &obj_ga), ("b.o", &obj_gb), ("c.o", &obj_gb)], &["foo"]);
    assert!(has_f(&rep_amb, "RODATA_UNRESOLVABLE", "defined in 2"));

    let pc_extra = vec![
        rela_s(&[(2, 2, R_X86_64_PC32, -4)]),
        (".rodata", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 0, vec![]),
    ];
    let pc_syms = [("foo", STB_GLOBAL, STT_FUNC, 1, 0, 7), ("", STB_LOCAL, STT_SECTION, 5, 0, 0)];
    let pc_obj = obj(EM_X86_64, vec![0x8b, 0x05, 0, 0, 0, 0, 0xc3], &pc_syms, pc_extra);
    let mut pc_lt = vec![0x8b, 0x05, 0, 0, 0, 0, 0xc3];
    pc_lt[2..6].copy_from_slice(&(0x1ffau32).to_le_bytes());
    let ro16 = vec![(".rodata", SHT_PROGBITS, SHF_ALLOC, 0x3000, 0, 0, 0, vec![0; 16])];
    let f_sym = [("foo", STB_GLOBAL, STT_FUNC, 1, 0x1000, 7)];
    let pc_lnk =
        build_elf((ET_DYN, EM_X86_64), &phs_got, pc_lt, &f_sym, ro16, &[(1, 0x1000), (4, 0x3000)]);
    let rep_z = audit_one(&pc_lnk, &[("z.o", &pc_obj)], &["foo"]);
    assert!(has_f(&rep_z, "X86_DISP32_MISMATCH", "out of bounds (len=0)"));

    // `R_X86_64_PLT32` landing outside `PT_LOAD` fails `verify_x86_plt_stub`.
    let plt_syms =
        [("foo", STB_GLOBAL, STT_FUNC, 1, 0, 6), ("ext_fn", STB_GLOBAL, STT_FUNC, 0, 0, 0)];
    let plt_obj = obj(
        EM_X86_64,
        vec![0xe8, 0, 0, 0, 0, 0xc3],
        &plt_syms,
        vec![rela_s(&[(1, 2, R_X86_64_PLT32, -4)])],
    );
    let mut plt_lt = vec![0xe8, 0, 0, 0, 0, 0xc3];
    plt_lt[1..5].copy_from_slice(&(0x4000i32).to_le_bytes());
    let p_sym = [("foo", STB_GLOBAL, STT_FUNC, 1, 0x1000, 6)];
    let plt_lnk = build_elf((ET_DYN, EM_X86_64), &phs_rx, plt_lt, &p_sym, vec![], &[(1, 0x1000)]);
    let rep_plt = audit_one(&plt_lnk, &[("p.o", &plt_obj)], &["foo"]);
    assert!(rep_plt.findings.iter().any(|f| {
        f.code == "X86_DISP32_MISMATCH"
            && f.message.contains("external PLT32 call to `ext_fn`")
            && f.message.contains("not an eagerly-bound PT_DYNAMIC PLT stub")
    }));
}

#[test]
fn audit_elf_aarch64_call_mismatch_and_unaligned_lo12_skip() {
    let bl_obj = 0x9400_0000u32.to_le_bytes().to_vec();
    let mut bl_lnk = bl_obj.clone();
    bl_lnk.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
    let phs = [(PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 0x20, 0x20, 0x1000)];
    let c_sym =
        [("foo", STB_GLOBAL, STT_FUNC, 1, 0, 4), ("missing", STB_GLOBAL, STT_FUNC, 0, 0, 0)];
    let obj_call = obj(EM_AARCH64, bl_obj, &c_sym, vec![rela_s(&[(0, 2, R_AARCH64_CALL26, 0)])]);
    let lnk_call = build_elf(
        (ET_DYN, EM_AARCH64),
        &phs,
        bl_lnk,
        &[("foo", STB_GLOBAL, STT_FUNC, 1, 0x1000, 4)],
        vec![],
        &[(1, 0x1000)],
    );
    assert!(has_f(
        &audit_one(&lnk_call, &[("a.o", &obj_call)], &["foo"]),
        "AARCH64_RELOC_TARGET_MISMATCH",
        "missing"
    ));

    // Unaligned `ADD_ABS_LO12_NC` at +2 reports one `RELOC_OUT_OF_BOUNDS` only.
    let mut code8 = 0xd503_201fu32.to_le_bytes().to_vec();
    code8.extend_from_slice(&0xd65f_03c0u32.to_le_bytes());
    let u_sym = [("foo", STB_GLOBAL, STT_FUNC, 1, 0, 8), ("", STB_LOCAL, STT_SECTION, 5, 0, 0)];
    let u_ex = vec![
        rela_s(&[(2, 2, R_AARCH64_ADD_ABS_LO12_NC, 0)]),
        (".rodata", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 0, vec![1, 2, 3, 4]),
    ];
    let obj_un = obj(EM_AARCH64, code8.clone(), &u_sym, u_ex);
    let lnk_un = build_elf(
        (ET_DYN, EM_AARCH64),
        &phs,
        code8,
        &[("foo", STB_GLOBAL, STT_FUNC, 1, 0x1000, 8)],
        vec![],
        &[(1, 0x1000)],
    );
    let rep_un = audit_one(&lnk_un, &[("u.o", &obj_un)], &["foo"]);
    assert_eq!(rep_un.findings.len(), 1, "{:?}", rep_un.findings);
    assert_eq!(rep_un.findings[0].code, "RELOC_OUT_OF_BOUNDS");
}
