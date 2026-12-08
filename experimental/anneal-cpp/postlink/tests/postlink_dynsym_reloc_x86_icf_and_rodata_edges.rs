// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case integration tests for `anneal_postlink`: `PT_DYNAMIC` `DT_JMPREL`
//! and `SHF_ALLOC` relocation parsing errors, x86 instruction-length SIB and
//! opcode decoding, AArch64 `ADD_ABS_LO12_NC` and `$d` mapping symbols,
//! out-of-bounds `st_shndx`, `.rodata` VA overflow, and zero-entsize
//! `SHF_MERGE` rejection.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        Elf64, EM_AARCH64, EM_X86_64, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_STACK,
        PT_LOAD, R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_PREL_PG_HI21, R_X86_64_COPY,
        R_X86_64_PC32, R_X86_64_REX_GOTPCRELX, SHF_ALLOC, SHF_EXECINSTR, SHF_MERGE, SHT_PROGBITS,
        SHT_REL, SHT_RELA, SHT_RELR, SHT_STRTAB, SHT_SYMTAB, STB_LOCAL, STT_FUNC, STT_NOTYPE,
    },
    x86_len::{pc_rel_disp32_bias, rip_rel_pc_bias},
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const STB_GLOBAL: u8 = 1;
const STT_OBJECT: u8 = 1;
const DT_PLTRELSZ: i64 = 2;
const DT_PLTREL: i64 = 20;
const DT_JMPREL: i64 = 23;
const DT_RELA_TAG: u64 = 7;

type Sym = (&'static str, u8, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);

fn p32(out: &mut Vec<u8>, ws: &[u32]) {
    ws.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn p64(out: &mut Vec<u8>, ws: &[u64]) {
    ws.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn symtab(syms: &[Sym]) -> [Vec<u8>; 2] {
    let (mut strs, mut out) = (vec![0u8], vec![0u8; 24]);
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

fn obj_elf(mach: u16, text: Vec<u8>, syms: &[Sym], ex: Vec<Sec>) -> Vec<u8> {
    build_elf((ET_REL, mach), &[], text, syms, ex, &[])
}

fn rela_sec(rows: &[(u64, u32, u32, i64)]) -> Sec {
    (".rela.text", SHT_RELA, 0, 0, 2, 1, 24, rela(rows))
}

fn phs_text_ro(va: u64, tlen: u64, ro: Option<(u64, u64)>) -> Vec<Phdr> {
    let mut out = vec![(PT_LOAD, PF_R | PF_X, va, va, tlen, tlen, 0x1000)];
    if let Some((rva, rlen)) = ro {
        out.push((PT_LOAD, PF_R, rva, rva, rlen, rlen, 0x1000));
    }
    out.push((PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16));
    out
}

fn run_audit(linked: &[u8], obj: &[u8], name: &str) -> AuditReport {
    let objs = [ObjectInput { label: "obj.o".to_owned(), bytes: obj }];
    let mf = Manifest {
        schema_version: SCHEMA_VERSION,
        symbols: vec![ManifestSymbol { name: name.into(), object: None, allow_syscalls: false }],
    };
    audit_elf(linked, &objs, &mf, &AuditConfig::default()).expect("audit_elf ok")
}

fn assert_finding(rep: &AuditReport, code: &str, needle: &str) {
    assert!(!rep.passed(), "expected failure {code} ({needle}), got clean pass");
    assert!(
        rep.findings.iter().any(|f| f.code == code && f.message.contains(needle)),
        "expected {code} containing {needle:?}; got {:#?}",
        rep.findings
    );
}

#[test]
fn elf_dynamic_jmprel_and_alloc_reloc_section_errors() {
    let (base_va, ro_va, dyn_va) = (0x1_0000u64, 0x2_0000u64, 0x2_0100u64);

    // 1. `DT_JMPREL` holding a zero-sized `R_X86_64_COPY` fails closed.
    let jmprel = rela(&[(ro_va, 0, R_X86_64_COPY, 0)]);
    let mut dyns = Vec::new();
    p64(
        &mut dyns,
        &[DT_JMPREL as u64, ro_va, DT_PLTRELSZ as u64, 24, DT_PLTREL as u64, DT_RELA_TAG, 0, 0],
    );
    let mut ro_sec = jmprel;
    ro_sec.resize(0x100, 0);
    ro_sec.extend_from_slice(&dyns);
    let mut phs = phs_text_ro(base_va, 4, Some((ro_va, ro_sec.len() as u64)));
    phs.push((PT_DYNAMIC, PF_R, dyn_va, dyn_va, 64, 64, 8));
    let ro_entry = (".rodata", SHT_PROGBITS, SHF_ALLOC, ro_va, 0, 0, 0, ro_sec);
    let elf_jmp = build_elf(
        (ET_EXEC, EM_X86_64),
        &phs,
        vec![0xc3; 4],
        &[],
        vec![ro_entry],
        &[(1, base_va as usize), (4, ro_va as usize)],
    );
    let dyn_err = |bytes: Vec<u8>| {
        Elf64::parse(&bytes).expect("ELF parses").parse_dynamic_info().expect_err("must fail")
    };
    assert!(dyn_err(elf_jmp).contains("COPY"));

    // 2. Allocatable `SHT_RELA`, `SHT_REL`, and `SHT_RELR` parse errors fail.
    let mk = |sec: &'static str, stype: u32, esz: u64, data: Vec<u8>| {
        let phs = phs_text_ro(base_va, 4, Some((ro_va, data.len() as u64)));
        let entry = (sec, stype, SHF_ALLOC, ro_va, 0, 0, esz, data);
        build_elf(
            (ET_EXEC, EM_X86_64),
            &phs,
            vec![0xc3; 4],
            &[],
            vec![entry],
            &[(1, base_va as usize), (4, ro_va as usize)],
        )
    };
    let mut rel_b = Vec::new();
    p64(&mut rel_b, &[ro_va, u64::from(R_X86_64_COPY)]);
    let bad_rela = mk(".rela.bad", SHT_RELA, 24, rela(&[(ro_va, 0, R_X86_64_COPY, 0)]));
    assert!(dyn_err(bad_rela).contains("COPY"));
    let bad_rel = mk(".rel.bad", SHT_REL, 16, rel_b);
    assert!(dyn_err(bad_rel).contains("COPY"));
    let bad_relr = mk(".relr.bad", SHT_RELR, 8, 1u64.to_le_bytes().to_vec());
    assert!(dyn_err(bad_relr).contains("DT_RELR"));
}

#[test]
fn x86_len_end_of_buffer_sib_and_opcode_decode_edges() {
    // End-of-buffer loop termination without reaching `rel_off`.
    assert_eq!(rip_rel_pc_bias(&[0x90, 0xc3], 4), None);
    assert_eq!(pc_rel_disp32_bias(&[0x90, 0xc3], 2), None);

    // Shift ModRM (`0xd1`), `ud2` (`0f 0b`), SIMD (`0f ef`), and SIB base=5.
    let cases: &[(&[u8], usize)] = &[
        (&[0xd1, 0xe0, 0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3], 5),
        (&[0x0f, 0x0b, 0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3], 5),
        (&[0x66, 0x0f, 0xef, 0xc0, 0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3], 7),
        (&[0x48, 0x8b, 0x04, 0x25, 0x67, 0x67, 0x67, 0x67, 0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3], 11),
    ];
    for &(code, rel_off) in cases {
        assert_eq!(rip_rel_pc_bias(code, rel_off), Some(-4), "failed for {code:02x?}");
    }
}

#[test]
fn audit_oob_shndx_aarch64_lo12_and_mapping_symbols() {
    let (va, ro_va) = (0x1_0000u64, 0x2_0000u64);
    let fix1 = [(1, va as usize)];

    // 1. Out-of-bounds `st_shndx` (< SHN_LORESERVE) does not misclassify as RO.
    let obj_text = vec![0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    let mut linked_oob = obj_text.clone();
    linked_oob[3..7].copy_from_slice(&((0x1_0100i64 - (va as i64 + 3) - 4) as i32).to_le_bytes());
    let obj_ghost = obj_elf(
        EM_X86_64,
        obj_text,
        &[
            ("foo", STB_GLOBAL, STT_FUNC, 0, 1, 0, 8),
            ("ghost", STB_GLOBAL, STT_NOTYPE, 0, 99, 0, 0),
        ],
        vec![rela_sec(&[(3, 2, R_X86_64_PC32, -4)])],
    );
    let linked_ghost = build_elf(
        (ET_EXEC, EM_X86_64),
        &phs_text_ro(va, 0x110, None),
        linked_oob,
        &[
            ("foo", STB_GLOBAL, STT_FUNC, 0, 1, va, 8),
            ("ghost", STB_GLOBAL, STT_FUNC, 0, 1, 0x1_0100, 4),
        ],
        vec![],
        &fix1,
    );
    assert!(run_audit(&linked_ghost, &obj_ghost, "foo").passed());

    // 2. AArch64 out-of-bounds `r_sym` on `ADD_ABS_LO12_NC`: pass 1 fails
    // closed (`RELOC_OUT_OF_BOUNDS`) and pass 2 skips without panicking.
    let mut a64_code = Vec::new();
    p32(&mut a64_code, &[0x9100_0000, 0xd65f_03c0]);
    let obj_a64_oob = obj_elf(
        EM_AARCH64,
        a64_code.clone(),
        &[("a64_fn", STB_GLOBAL, STT_FUNC, 0, 1, 0, 8)],
        vec![rela_sec(&[(0, 99, R_AARCH64_ADD_ABS_LO12_NC, 0)])],
    );
    let linked_a64_oob = build_elf(
        (ET_EXEC, EM_AARCH64),
        &phs_text_ro(va, 8, None),
        a64_code,
        &[("a64_fn", STB_GLOBAL, STT_FUNC, 0, 1, va, 8)],
        vec![],
        &fix1,
    );
    let rep = run_audit(&linked_a64_oob, &obj_a64_oob, "a64_fn");
    assert_finding(&rep, "RELOC_OUT_OF_BOUNDS", "symbol index 99 out of bounds");
    assert_eq!(rep.findings.len(), 1);

    // 3. AArch64 `$d` mapping symbol at verified `.rodata` VA does not alias.
    let mut a64_ro = Vec::new();
    p32(&mut a64_ro, &[0x9000_0000, 0x9100_0000, 0xd65f_03c0]);
    let obj_a64_map = obj_elf(
        EM_AARCH64,
        a64_ro.clone(),
        &[
            ("ro_val", STB_LOCAL, STT_OBJECT, 0, 4, 0, 4),
            ("a64_ro", STB_GLOBAL, STT_FUNC, 0, 1, 0, 12),
        ],
        vec![
            (".rodata", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 0, b"DATA".to_vec()),
            rela_sec(&[
                (0, 1, R_AARCH64_ADR_PREL_PG_HI21, 0),
                (4, 1, R_AARCH64_ADD_ABS_LO12_NC, 0),
            ]),
        ],
    );
    let mut linked_a64_code = a64_ro;
    let imm = ((ro_va as i64 - va as i64) >> 12) as u32;
    let enc = 0x9000_0000u32 | ((imm & 3) << 29) | (((imm >> 2) & 0x7ffff) << 5);
    linked_a64_code[0..4].copy_from_slice(&enc.to_le_bytes());
    let linked_a64_map = build_elf(
        (ET_EXEC, EM_AARCH64),
        &phs_text_ro(va, 12, Some((ro_va, 4))),
        linked_a64_code,
        &[
            ("$d", STB_LOCAL, STT_NOTYPE, 0, 4, ro_va, 0),
            ("a64_ro", STB_GLOBAL, STT_FUNC, 0, 1, va, 12),
        ],
        vec![(".rodata", SHT_PROGBITS, SHF_ALLOC, ro_va, 0, 0, 0, b"DATA".to_vec())],
        &[(1, va as usize), (4, ro_va as usize)],
    );
    assert!(run_audit(&linked_a64_map, &obj_a64_map, "a64_ro").passed());
}

#[test]
fn audit_rodata_va_overflow_and_merge_zero_entsize_edges() {
    let (va, ro_va, hi_va) = (0x1_0000u64, 0x2_0000u64, u64::MAX - 3);
    let phs_hi = phs_text_ro(va, 8, Some((ro_va, 8)));
    let fix = [(1, va as usize), (4, ro_va as usize)];
    let disp = ((ro_va as i64 - (va as i64 + 3) - 4) as i32).to_le_bytes();

    // 1. Named `.rodata` symbol linked near `u64::MAX` overflows `VA + len`.
    let mut got_code = vec![0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3];
    got_code[3..7].copy_from_slice(&disp);
    let obj_hi = obj_elf(
        EM_X86_64,
        vec![0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3],
        &[
            ("hi_ro", STB_LOCAL, STT_OBJECT, 0, 4, 0, 8),
            ("read_hi", STB_GLOBAL, STT_FUNC, 0, 1, 0, 8),
        ],
        vec![
            (".rodata", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 0, vec![0xaa; 8]),
            rela_sec(&[(3, 1, R_X86_64_REX_GOTPCRELX, -4)]),
        ],
    );
    let ro = |n: &'static str, v: u64, d: Vec<u8>| (n, SHT_PROGBITS, SHF_ALLOC, v, 0, 0, 0, d);
    let linked_hi = build_elf(
        (ET_EXEC, EM_X86_64),
        &phs_hi,
        got_code,
        &[
            ("hi_ro", STB_LOCAL, STT_OBJECT, 0, 4, hi_va, 8),
            ("read_hi", STB_GLOBAL, STT_FUNC, 0, 1, va, 8),
        ],
        vec![ro(".got", ro_va, hi_va.to_le_bytes().to_vec())],
        &fix,
    );
    assert_finding(&run_audit(&linked_hi, &obj_hi, "read_hi"), "RODATA_UNRESOLVABLE", "VA range");

    // 2. Non-string `SHF_MERGE` section with `sh_entsize == 0` fails closed.
    let mut cst_code = vec![0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    cst_code[3..7].copy_from_slice(&disp);
    let obj_cst = obj_elf(
        EM_X86_64,
        vec![0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3],
        &[
            (".Lbad", STB_LOCAL, STT_NOTYPE, 0, 4, 0, 0),
            ("read_cst", STB_GLOBAL, STT_FUNC, 0, 1, 0, 8),
        ],
        vec![
            (".rodata.cst", SHT_PROGBITS, SHF_ALLOC | SHF_MERGE, 0, 0, 0, 0, vec![1, 2, 3, 4]),
            rela_sec(&[(3, 1, R_X86_64_PC32, -4)]),
        ],
    );
    let linked_cst = build_elf(
        (ET_EXEC, EM_X86_64),
        &phs_hi,
        cst_code,
        &[("read_cst", STB_GLOBAL, STT_FUNC, 0, 1, va, 8)],
        vec![ro(".rodata", ro_va, vec![1, 2, 3, 4, 0, 0, 0, 0])],
        &fix,
    );
    assert_finding(&run_audit(&linked_cst, &obj_cst, "read_cst"), "RODATA_UNRESOLVABLE", "slice");
}
