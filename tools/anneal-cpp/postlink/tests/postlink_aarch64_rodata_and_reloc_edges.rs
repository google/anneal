// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! AArch64 relocation semantics, `.rodata` bounds/merged slicing, and x86-64
//! PC32/PLT32 fallback coverage for `tools/anneal-cpp/postlink/src/audit.rs`.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit::{audit_elf, AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput},
    elf::{
        EM_AARCH64, EM_X86_64, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
        R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_PREL_PG_HI21, R_AARCH64_CALL26, R_AARCH64_JUMP26,
        R_X86_64_PC32, R_X86_64_PLT32, SHF_ALLOC, SHF_COMPRESSED, SHF_EXECINSTR, SHF_MERGE,
        SHF_STRINGS, SHT_PROGBITS, SHT_RELA, SHT_STRTAB, SHT_SYMTAB, STT_SECTION,
    },
};

#[derive(Clone, Default)]
struct SecSpec {
    name: &'static str,
    sh_type: u32,
    sh_flags: u64,
    sh_addr: u64,
    file_off: u64,
    sh_link: u32,
    sh_info: u32,
    sh_entsize: u64,
    data: Vec<u8>,
}
type Sym = (&'static str, u8, u16, u64, u64);
type Rela = (u64, u32, u32, i64);

const VA: u64 = 0x10_1000;
const RO_VA: u64 = 0x11_2000;
const RET64: [u8; 4] = [0xc0, 0x03, 0x5f, 0xd6];
const NOP64: [u8; 4] = [0x1f, 0x20, 0x03, 0xd5];
const ADRP_HI21: u32 = R_AARCH64_ADR_PREL_PG_HI21;
const ADD_LO12: u32 = R_AARCH64_ADD_ABS_LO12_NC;
const LEA: [u8; 8] = [0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
const RODATA_MERGE: u64 = SHF_ALLOC | SHF_MERGE;
const RODATA_STRINGS: u64 = RODATA_MERGE | SHF_STRINGS;
const RODATA_UNRESOLVABLE: &str = "RODATA_UNRESOLVABLE";
const X86_DISP32_MISMATCH: &str = "X86_DISP32_MISMATCH";
const AARCH64_TARGET_ERR: &str = "AARCH64_RELOC_TARGET_MISMATCH";
const NULL_SYM: Sym = ("", 0, 0, 0, 0);
const fn global_func(name: &'static str, value: u64, size: u64) -> Sym {
    (name, 0x12, 1, value, size)
}
const fn global_object(name: &'static str, shndx: u16, value: u64, size: u64) -> Sym {
    (name, 0x11, shndx, value, size)
}
const fn undef_sym(name: &'static str) -> Sym {
    (name, 0x10, 0, 0, 0)
}
const fn section_sym(shndx: u16) -> Sym {
    ("", STT_SECTION, shndx, 0, 0)
}
fn sec(name: &'static str, sh_type: u32, sh_flags: u64, sh_addr: u64, data: Vec<u8>) -> SecSpec {
    SecSpec { name, sh_type, sh_flags, sh_addr, data, ..Default::default() }
}
fn put_le<const N: usize>(out: &mut Vec<u8>, xs: &[[u8; N]]) {
    xs.iter().for_each(|v| out.extend_from_slice(v));
}

fn syms_pair(syms: &[Sym]) -> [SecSpec; 2] {
    // Keep LOCAL symbols (including STT_SECTION) before GLOBALs per ELF symtab.
    let first_global = syms.iter().position(|s| (s.1 >> 4) != 0).unwrap_or(syms.len());
    assert!(syms[first_global..].iter().all(|s| (s.1 >> 4) != 0), "local after global");
    assert!(syms.iter().all(|s| (s.1 & 0xf) != STT_SECTION || s.0.is_empty()), "named section");
    let (mut strs, mut tab) = (vec![0u8], Vec::with_capacity(syms.len() * 24));
    for &(nm, info, shndx, val, sz) in syms {
        let noff = if nm.is_empty() { 0 } else { u32::try_from(strs.len()).expect("str") };
        if !nm.is_empty() {
            strs.extend_from_slice(nm.as_bytes());
            strs.push(0);
        }
        put_le(&mut tab, &[noff.to_le_bytes()]);
        tab.extend_from_slice(&[info, 0]);
        put_le(&mut tab, &[shndx.to_le_bytes()]);
        put_le(&mut tab, &[val, sz].map(u64::to_le_bytes));
    }
    let mut symtab = sec(".symtab", SHT_SYMTAB, 0, 0, tab);
    symtab.sh_info = u32::try_from(first_global).expect("sh_info");
    symtab.sh_entsize = 24;
    [symtab, sec(".strtab", SHT_STRTAB, 0, 0, strs)]
}

fn phdr(k: u32, fl: u32, off: u64, va: u64, sz: u64, align: u64) -> [u8; 56] {
    let mut b = Vec::with_capacity(56);
    put_le(&mut b, &[k, fl].map(u32::to_le_bytes));
    put_le(&mut b, &[off, va, va, sz, sz, align].map(u64::to_le_bytes));
    b.try_into().expect("phdr")
}

fn build_elf(et: u16, mach: u16, phs: &[[u8; 56]], mut secs: Vec<SecSpec>) -> Vec<u8> {
    let (mut shstr, mut names) = (vec![0u8], vec![0u32]);
    for name in secs.iter().map(|s| s.name).chain([".shstrtab"]) {
        names.push(u32::try_from(shstr.len()).expect("shstr"));
        shstr.extend_from_slice(name.as_bytes());
        shstr.push(0);
    }
    secs.push(sec(".shstrtab", SHT_STRTAB, 0, 0, shstr));
    let (phoff, mut cur, mut offs) =
        (if phs.is_empty() { 0 } else { 64u64 }, 64u64 + (phs.len() as u64) * 56, vec![0u64]);
    for s in &secs {
        cur = if s.file_off != 0 { s.file_off.max(cur) } else { (cur + 7) & !7 };
        offs.push(cur);
        cur += s.data.len() as u64;
    }
    let (shoff, shnum) = ((cur + 7) & !7, u16::try_from(secs.len() + 1).expect("shnum"));
    let mut out = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    put_le(&mut out, &[et, mach].map(u16::to_le_bytes));
    put_le(&mut out, &[1u32.to_le_bytes()]);
    put_le(&mut out, &[0, phoff, shoff].map(u64::to_le_bytes));
    put_le(&mut out, &[0u32.to_le_bytes()]);
    put_le(&mut out, &[64, 56, phs.len() as u16, 64, shnum, shnum - 1].map(u16::to_le_bytes));
    phs.iter().for_each(|p| out.extend_from_slice(p));
    for (i, s) in secs.iter().enumerate() {
        out.resize(usize::try_from(offs[i + 1]).expect("off"), 0);
        out.extend_from_slice(&s.data);
    }
    out.resize(usize::try_from(shoff).expect("shoff"), 0);
    out.extend_from_slice(&[0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        put_le(&mut out, &[names[i + 1], s.sh_type].map(u32::to_le_bytes));
        let hdr = [s.sh_flags, s.sh_addr, offs[i + 1], s.data.len() as u64];
        put_le(&mut out, &hdr.map(u64::to_le_bytes));
        put_le(&mut out, &[s.sh_link, s.sh_info].map(u32::to_le_bytes));
        put_le(&mut out, &[8, s.sh_entsize].map(u64::to_le_bytes));
    }
    out
}

fn obj(arch: u16, code: &[u8], syms: &[Sym], extra: Vec<SecSpec>, relas: &[Rela]) -> Vec<u8> {
    let mut secs = vec![sec(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0, code.to_vec())];
    secs.extend(extra);
    let sym_idx = u32::try_from(secs.len() + if relas.is_empty() { 1 } else { 2 }).expect("sym");
    if !relas.is_empty() {
        let mut d = Vec::with_capacity(relas.len() * 24);
        for &(off, sx, rty, add) in relas {
            let ent = [off, (u64::from(sx) << 32) | u64::from(rty), add as u64];
            put_le(&mut d, &ent.map(u64::to_le_bytes));
        }
        let mut rela = sec(".rela.text", SHT_RELA, 0, 0, d);
        (rela.sh_link, rela.sh_info, rela.sh_entsize) = (sym_idx, 1, 24);
        secs.push(rela);
    }
    let [mut symtab, strtab] = syms_pair(syms);
    symtab.sh_link = sym_idx + 1;
    secs.extend([symtab, strtab]);
    build_elf(ET_REL, arch, &[], secs)
}

fn exec(arch: u16, t_va: u64, code: &[u8], ro_va: u64, ro: &[u8], syms: &[Sym]) -> Vec<u8> {
    let align = if arch == EM_AARCH64 { 0x1_0000 } else { 0x1000 };
    let mut text = sec(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, t_va, code.to_vec());
    text.file_off = 0x1000;
    let ro_d = if ro.is_empty() { vec![0u8; 8] } else { ro.to_vec() };
    let mut rodata = sec(".rodata", SHT_PROGBITS, SHF_ALLOC, ro_va, ro_d.clone());
    rodata.file_off = 0x2000;
    let [mut symtab, strtab] = syms_pair(syms);
    symtab.sh_link = 4;
    let phs = [
        phdr(PT_LOAD, PF_R | PF_X, 0x1000, t_va, code.len() as u64, align),
        phdr(PT_LOAD, PF_R, 0x2000, ro_va, ro_d.len() as u64, align),
        phdr(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 16),
    ];
    build_elf(ET_EXEC, arch, &phs, vec![text, rodata, symtab, strtab])
}

fn audit(linked: &[u8], objs: &[(&str, &[u8])]) -> AuditReport {
    let syms = vec![ManifestSymbol { name: "f".into(), object: None, allow_syscalls: false }];
    let m = Manifest { schema_version: 1, symbols: syms };
    let ins: Vec<_> =
        objs.iter().map(|&(l, b)| ObjectInput { label: l.into(), bytes: b }).collect();
    audit_elf(linked, &ins, &m, &AuditConfig::default()).expect("audit_elf")
}

fn has(rep: &AuditReport, code: &str, needle: &str) {
    assert!(!rep.passed(), "expected {code} ({needle})");
    let ok = rep.findings.iter().any(|f| f.code == code && f.message.contains(needle));
    assert!(ok, "missing {code} ({needle:?}); got {:?}", rep.findings);
}

fn fail1(linked: &[u8], o: &[u8], code: &str, needle: &str) {
    has(&audit(linked, &[("a.o", o)]), code, needle);
}
fn aarch64_obj(c: &[u8], s: &[Sym], ex: Vec<SecSpec>, r: &[Rela]) -> Vec<u8> {
    obj(EM_AARCH64, c, s, ex, r)
}
fn aarch64_exec(tv: u64, c: &[u8], rv: u64, ro: &[u8], s: &[Sym]) -> Vec<u8> {
    exec(EM_AARCH64, tv, c, rv, ro, s)
}
fn x86_obj(c: &[u8], s: &[Sym], ex: Vec<SecSpec>, r: &[Rela]) -> Vec<u8> {
    obj(EM_X86_64, c, s, ex, r)
}
fn x86_exec(tv: u64, c: &[u8], ro: &[u8], s: &[Sym]) -> Vec<u8> {
    exec(EM_X86_64, tv, c, 0x10_2000, ro, s)
}
fn rodata_sec(sh_flags: u64, data: &[u8], sh_entsize: u64) -> Vec<SecSpec> {
    vec![SecSpec { sh_entsize, ..sec(".rodata", SHT_PROGBITS, sh_flags, 0, data.to_vec()) }]
}

fn adrp(rd: u32, imm21: i32) -> [u8; 4] {
    let raw = u32::from_ne_bytes(imm21.to_ne_bytes());
    (0x9000_0000 | ((raw & 3) << 29) | (((raw >> 2) & 0x7_ffff) << 5) | (rd & 0x1f)).to_le_bytes()
}

fn add12(rd: u32, rn: u32, imm12: u32) -> [u8; 4] {
    (0x9100_0000 | ((imm12 & 0xfff) << 10) | ((rn & 0x1f) << 5) | (rd & 0x1f)).to_le_bytes()
}

fn br(op: u32, imm26: i32) -> [u8; 4] {
    (op | (u32::from_ne_bytes(imm26.to_ne_bytes()) & 0x03ff_ffff)).to_le_bytes()
}

#[test]
fn aarch64_alignment_call26_jump26_and_thunk_indirection_edges() {
    // Reject non-4-byte symbol sizes and unaligned symbol addresses.
    let bad_sz = [NOP64[0], NOP64[1], NOP64[2], NOP64[3], 0];
    let o_b = aarch64_obj(&bad_sz, &[NULL_SYM, global_func("f", 0, 5)], vec![], &[]);
    let e_b = aarch64_exec(VA, &bad_sz, RO_VA, &[], &[NULL_SYM, global_func("f", VA, 5)]);
    fail1(&e_b, &o_b, "SYMBOL_INVALID_IN_OBJECT", "4-byte aligned");
    let code = [NOP64, RET64].concat();
    let o_ok8 = aarch64_obj(&code, &[NULL_SYM, global_func("f", 0, 8)], vec![], &[]);
    let e_ua = aarch64_exec(VA + 2, &code, RO_VA, &[], &[NULL_SYM, global_func("f", VA + 2, 8)]);
    fail1(&e_ua, &o_ok8, "SYMBOL_INVALID_IN_OBJECT", "4-byte aligned");
    let (so, se) = ([NULL_SYM, global_func("f", 0, 8)], [NULL_SYM, global_func("f", VA, 8)]);
    let e_u = aarch64_exec(VA, &code, RO_VA, &[], &se);
    for (off, rs, rt, fc, msg) in [
        (2, 1, R_AARCH64_CALL26, "RELOC_OUT_OF_BOUNDS", "unaligned offset"),
        (0, 99, R_AARCH64_CALL26, "RELOC_OUT_OF_BOUNDS", "index 99 out of bounds"),
        (0, 1, 999, "RELOC_UNALLOWLISTED", "type 999"),
    ] {
        fail1(&e_u, &aarch64_obj(&code, &so, vec![], &[(off, rs, rt, 0)]), fc, msg);
    }
    // Negative imm26 deltas (-1, -2) branch back to `cal` at start of `.text`.
    let c_o = [RET64, br(0x9400_0000, 0), br(0x1400_0000, 0)].concat();
    let c_e = [RET64, br(0x9400_0000, -1), br(0x1400_0000, -2)].concat();
    let so2 = [NULL_SYM, global_func("cal", 0, 4), global_func("f", 4, 8)];
    let rels = [(4, 1, R_AARCH64_CALL26, 0), (8, 1, R_AARCH64_JUMP26, 0)];
    let o_ok = aarch64_obj(&c_o, &so2, vec![], &rels);
    let se2 = [NULL_SYM, global_func("cal", VA, 4), global_func("f", VA + 4, 8)];
    let e_ok = aarch64_exec(VA, &c_e, RO_VA, &[], &se2);
    let rep_ok = audit(&e_ok, &[("a.o", &o_ok)]);
    assert!(rep_ok.passed(), "{:?}", rep_ok.findings);
    // Reject opcode swaps and linker-inserted thunks/veneers on direct calls.
    let c_sw = [RET64, br(0x1400_0000, -1), br(0x1400_0000, -2)].concat();
    let e_sw = aarch64_exec(VA, &c_sw, RO_VA, &[], &se2);
    fail1(&e_sw, &o_ok, "AARCH64_OPCODE_MODIFIED", "CALL26/JUMP26");
    let o_nop = aarch64_obj(&[RET64, NOP64, NOP64].concat(), &so2, vec![], &rels);
    fail1(&e_ok, &o_nop, "AARCH64_OPCODE_MODIFIED", "CALL26/JUMP26");
    let thk = [NULL_SYM, global_func("__AArch64AbsLongThunk_cal", VA, 4), se2[1], se2[2]];
    fail1(&aarch64_exec(VA, &c_e, RO_VA, &[], &thk), &o_ok, "AARCH64_THUNK_INDIRECTION", "veneer");
    let ven = [NULL_SYM, global_func("veneer_cal", VA, 4), se2[2]];
    let e_ven = aarch64_exec(VA, &c_e, RO_VA, &[], &ven);
    fail1(&e_ven, &o_ok, "AARCH64_THUNK_INDIRECTION", "without direct");
}

#[test]
fn aarch64_adrp_and_add_lo12_pairing_mask_and_target_edges() {
    // VA 0x10_1000 (page 0x101) -> ro_va 0x02_2000 (page 0x022): delta = -0xdf.
    let (ro_va, ro) = (0x02_2000u64, b"hello\0\0\0");
    let c_o = [adrp(0, 0), add12(0, 0, 0), RET64].concat();
    let c_e = [adrp(0, -0xdf), add12(0, 0, 0x200), RET64].concat();
    let rels = [(0, 2, ADRP_HI21, 0), (4, 2, ADD_LO12, 0)];
    let o = aarch64_obj(&c_o, &[NULL_SYM, global_func("f", 0, 12), undef_sym("g")], vec![], &rels);
    let syms = [NULL_SYM, global_func("f", VA, 12), global_object("g", 2, ro_va + 0x200, 4)];
    let rep_ok = audit(&aarch64_exec(VA, &c_e, ro_va, ro, &syms), &[("a.o", &o)]);
    assert!(rep_ok.passed(), "{:?}", rep_ok.findings);
    // Reject mismatched ADRP/ADD registers, target pages, and low-12 offsets.
    for (patch, fc, msg) in [
        ([adrp(1, -0xdf), add12(0, 0, 0x200), RET64], "AARCH64_OPCODE_MODIFIED", "ADRP"),
        ([adrp(0, -0xde), add12(0, 0, 0x200), RET64], AARCH64_TARGET_ERR, "0x22000"),
        ([adrp(0, -0xdf), add12(1, 0, 0x200), RET64], "AARCH64_OPCODE_MODIFIED", "ADD_ABS_LO12"),
        ([adrp(0, -0xdf), add12(0, 0, 0x204), RET64], AARCH64_TARGET_ERR, "0x204"),
    ] {
        fail1(&aarch64_exec(VA, &patch.concat(), ro_va, ro, &syms), &o, fc, msg);
    }
    let rep_u = audit(&aarch64_exec(VA, &c_e, ro_va, ro, &syms[..2]), &[("a.o", &o)]);
    has(&rep_u, AARCH64_TARGET_ERR, "non-rodata ADRP");
    has(&rep_u, AARCH64_TARGET_ERR, "non-rodata ADD_ABS_LO12_NC");
    // Page 0x101 -> RO_VA 0x11_2000 (page 0x112): delta = 0x11; 0x12 conflicts.
    let c2_o = [adrp(0, 0), adrp(1, 0), RET64].concat();
    let c2_e = [adrp(0, 0x11), adrp(1, 0x12), RET64].concat();
    let rs = rodata_sec(SHF_ALLOC, ro, 0);
    let s2 = [NULL_SYM, section_sym(2), global_func("f", 0, 12)];
    let o2 = aarch64_obj(&c2_o, &s2, rs.clone(), &[(0, 1, ADRP_HI21, 0), (4, 1, ADRP_HI21, 0)]);
    let rep2 = audit(&aarch64_exec(VA, &c2_e, RO_VA, ro, &syms[..2]), &[("a.o", &o2)]);
    has(&rep2, AARCH64_TARGET_ERR, "conflicting ADRP target pages");
    has(&rep2, RODATA_UNRESOLVABLE, "has no paired ADD_ABS_LO12_NC");
    let c_solo = [add12(0, 0, 0), RET64].concat();
    let s_solo = [NULL_SYM, section_sym(2), global_func("f", 0, 8)];
    let o_solo = aarch64_obj(&c_solo, &s_solo, rs, &[(0, 1, ADD_LO12, 0)]);
    let e_solo = aarch64_exec(VA, &c_solo, RO_VA, ro, &[NULL_SYM, global_func("f", VA, 8)]);
    fail1(&e_solo, &o_solo, RODATA_UNRESOLVABLE, "lacks paired ADRP");
}

#[test]
fn aarch64_and_x86_rodata_bounds_compressed_merged_and_icf_edges() {
    // VA page 0x101 -> RO_VA 0x11_2000 (delta = 0x11).
    let a64_o = [adrp(0, 0), add12(0, 0, 0), RET64].concat();
    let a64_e = [adrp(0, 0x11), add12(0, 0, 0), RET64].concat();
    let f_e = [NULL_SYM, global_func("f", VA, 12)];
    let e_a64 = aarch64_exec(VA, &a64_e, RO_VA, b"ABCD\0\0\0\0", &f_e);
    let p_r = [(0, 2, ADRP_HI21, 0), (4, 2, ADD_LO12, 0)];
    let rs_sec = [NULL_SYM, section_sym(2), global_func("f", 0, 12)];
    let rs_nam = [NULL_SYM, global_func("f", 0, 12), global_object("r", 2, 0, 4)];
    // Reject compressed or duplicate cross-object `.rodata` definitions.
    let sc = rodata_sec(SHF_ALLOC | SHF_COMPRESSED, &[1; 4], 0);
    let o_comp = aarch64_obj(&a64_o, &rs_nam, sc, &p_r);
    fail1(&e_a64, &o_comp, RODATA_UNRESOLVABLE, "cannot read object .rodata");
    let s_ext = [NULL_SYM, global_func("f", 0, 12), undef_sym("ero")];
    let o_ext = aarch64_obj(&a64_o, &s_ext, vec![], &p_r);
    let s_b = [NULL_SYM, global_func("h", 0, 4), global_object("ero", 2, 0, 4)];
    let o_b = aarch64_obj(&RET64, &s_b, rodata_sec(SHF_ALLOC, &[7; 4], 0), &[]);
    let rep_x = audit(&e_a64, &[("a.o", &o_ext), ("b.o", &o_b), ("c.o", &o_b)]);
    has(&rep_x, RODATA_UNRESOLVABLE, "cross-object");
    let mk_ro = |fl, esz, data: &[u8], add| {
        let r = [(0, 1, ADRP_HI21, add), (4, 1, ADD_LO12, add)];
        aarch64_obj(&a64_o, &rs_sec, rodata_sec(fl, data, esz), &r)
    };
    fail1(&e_a64, &mk_ro(SHF_ALLOC, 0, &[0xaa; 4], 4), AARCH64_TARGET_ERR, "out of bounds (len=4)");
    // VA page 0x101 -> ro_va 0x2000 (page 2): delta = -0xff triggers underflow.
    let cu = [adrp(0, -0xff), add12(0, 0, 0), RET64].concat();
    let e_u = aarch64_exec(VA, &cu, 0x2000, &[0xaa; 0x3100], &f_e);
    let o_ov_sec = mk_ro(SHF_ALLOC, 0, &vec![0xaa; 0x3100], 0x3000);
    fail1(&e_u, &o_ov_sec, RODATA_UNRESOLVABLE, "base VA underflow");
    let r_nu = [(0, 2, ADRP_HI21, 0x3000), (4, 2, ADD_LO12, 0x3000)];
    let o_nu = aarch64_obj(&a64_o, &rs_nam, rodata_sec(SHF_ALLOC, &[1; 4], 0), &r_nu);
    fail1(&e_u, &o_nu, RODATA_UNRESOLVABLE, "VA underflow");
    for (esz, d, a, n) in [
        (1, b"abc".as_slice(), 0, "cannot slice"),
        (2, b"a\0\0\0", 1, "cannot slice"),
        (1, b"a\0", -1, "negative addend"),
    ] {
        fail1(&e_a64, &mk_ro(RODATA_STRINGS, esz, d, a), RODATA_UNRESOLVABLE, n);
    }
    let rep_m4 = audit(&e_a64, &[("a.o", &mk_ro(RODATA_MERGE, 4, b"ABCD", 0))]);
    assert!(rep_m4.passed(), "{:?}", rep_m4.findings);
    // Reject distinct object .rodata symbols folded onto one linked VA (ICF).
    let (c2, c2e) = ([&a64_o[..8], &a64_o].concat(), [&a64_e[..8], &a64_e].concat());
    let (r1, r2) = (global_object("r1", 2, RO_VA, 4), global_object("r2", 2, RO_VA, 4));
    let s_icf = [NULL_SYM, global_func("f", VA, 20), r1, r2];
    let e_two = aarch64_exec(VA, &c2e, RO_VA, &[7; 8], &s_icf);
    let r_icf = [p_r[0], p_r[1], (8, 3, ADRP_HI21, 0), (12, 3, ADD_LO12, 0)];
    let s7 = rodata_sec(SHF_ALLOC, &[7; 4], 0);
    let s_i1 = [NULL_SYM, global_func("f", 0, 20), global_object("r1", 2, 0, 4), undef_sym("r2")];
    let o_i1 = aarch64_obj(&c2, &s_i1, s7.clone(), &r_icf);
    let s_i2 = [NULL_SYM, global_func("h", 0, 4), global_object("r2", 2, 0, 4)];
    let o_i2 = aarch64_obj(&RET64, &s_i2, s7, &[]);
    has(&audit(&e_two, &[("a.o", &o_i1), ("b.o", &o_i2)]), "ICF_ALIASING", "aliases distinct");
    // Exercise x86-64 RIP-relative .rodata decode, addend overflow, and bounds.
    let bad_rip = [0x90u8, 0x90, 0x90, 0, 0, 0, 0, 0xc3];
    let sx = [NULL_SYM, section_sym(2), global_func("f", 0, 8)];
    let ex_bad = x86_exec(VA, &bad_rip, b"a\0", &[NULL_SYM, global_func("f", VA, 8)]);
    for (fl, fc) in [(RODATA_STRINGS, RODATA_UNRESOLVABLE), (SHF_ALLOC, X86_DISP32_MISMATCH)] {
        let o_x = x86_obj(&bad_rip, &sx, rodata_sec(fl, b"a\0", 0), &[(3, 1, R_X86_64_PC32, -4)]);
        fail1(&ex_bad, &o_x, fc, "cannot decode RIP");
    }
    let (r4, hi_va) = (rodata_sec(SHF_ALLOC, &[1; 4], 0), 0x8000_0000_0000_1000u64);
    let e_hi = x86_exec(hi_va, &LEA, &[1; 4], &[NULL_SYM, global_func("f", hi_va, 8)]);
    let x_lea = |s, add| x86_obj(&LEA, &sx, s, &[(3, 1, R_X86_64_PC32, add)]);
    fail1(&e_hi, &x_lea(r4.clone(), i64::MAX), X86_DISP32_MISMATCH, "addend overflow");
    let e_x2 = x86_exec(VA, &LEA, &[1; 4], &[NULL_SYM, global_func("f", VA, 8)]);
    fail1(&e_x2, &x_lea(r4, 0), X86_DISP32_MISMATCH, "out of bounds (len=4)");
    let xm = rodata_sec(RODATA_STRINGS, b"abc", 1);
    for (add, msg) in [(-8, "is invalid"), (-4, "cannot slice merged")] {
        fail1(&e_x2, &x_lea(xm.clone(), add), RODATA_UNRESOLVABLE, msg);
    }
}

#[test]
fn x86_64_disp32_underflow_decode_and_plt32_fallback_edges() {
    // Cover disp32 underflow, un-decodable opcode prefix, and PLT32 resolution.
    let call_c = [0xe8u8, 0, 0, 0, 0, 0xc3];
    let so = [NULL_SYM, global_func("f", 0, 6), undef_sym("ext")];
    let e_und = x86_exec(VA, &call_c, &[], &[NULL_SYM, global_func("f", VA, 6)]);
    let o_und = x86_obj(&call_c, &so, vec![], &[(1, 2, R_X86_64_PC32, 0x20_0000)]);
    fail1(&e_und, &o_und, X86_DISP32_MISMATCH, "VA underflow");
    let pfx = [0x67u8, 0xe8, 0, 0, 0, 0, 0xc3];
    let s_pfx = [NULL_SYM, global_func("f", 0, 7), undef_sym("ext")];
    let o_pfx = x86_obj(&pfx, &s_pfx, vec![], &[(2, 2, R_X86_64_PLT32, -4)]);
    let e_pfx = x86_exec(VA, &pfx, &[], &[NULL_SYM, global_func("f", VA, 7)]);
    fail1(&e_pfx, &o_pfx, X86_DISP32_MISMATCH, "cannot decode PC-relative");
    let o_dir = x86_obj(&call_c, &so, vec![], &[(1, 2, R_X86_64_PLT32, -4)]);
    let sm = [NULL_SYM, global_func("f", VA, 6), global_func("ext", VA + 0x20, 4)];
    let e_dir = x86_exec(VA, &[0xe8, 1, 0, 0, 0, 0xc3], &[], &sm);
    fail1(&e_dir, &o_dir, X86_DISP32_MISMATCH, "patched disp32=");
    for (rt, add, msg) in [
        (R_X86_64_PLT32, -4, "external PLT32 call to"),
        (R_X86_64_PLT32, 0, "cannot resolve"),
        (R_X86_64_PC32, -4, "cannot resolve"),
    ] {
        fail1(&e_und, &x86_obj(&call_c, &so, vec![], &[(1, 2, rt, add)]), X86_DISP32_MISMATCH, msg);
    }
}
