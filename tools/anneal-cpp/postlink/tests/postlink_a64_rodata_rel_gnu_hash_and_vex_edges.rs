// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration coverage for `anneal_postlink` AArch64 relocation bounds,
//! `.rodata` origin/ICF checks, ELF64 segment/dynamic/`DT_REL`/ULEB128
//! boundaries, and x86-64 prefix/VEX decoding invariants.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        Elf64, EM_AARCH64, EM_X86_64, ET_DYN, ET_EXEC, ET_REL, NT_GNU_PROPERTY_TYPE_0, PF_R, PF_W,
        PF_X, PT_DYNAMIC, PT_GNU_PROPERTY, PT_GNU_STACK, PT_LOAD, R_AARCH64_ADD_ABS_LO12_NC,
        R_AARCH64_ADR_PREL_PG_HI21, R_AARCH64_CALL26, R_X86_64_COPY, R_X86_64_GLOB_DAT,
        R_X86_64_PC32, R_X86_64_REX_GOTPCRELX, SHF_ALLOC, SHF_EXECINSTR, SHF_MERGE, SHF_STRINGS,
        SHF_WRITE, SHT_DYNSYM, SHT_NOTE, SHT_PROGBITS, SHT_REL, SHT_RELA, SHT_STRTAB, SHT_SYMTAB,
        STB_LOCAL, STT_FUNC, STT_NOTYPE, STT_SECTION, STV_HIDDEN,
    },
    x86_len::{pc_rel_disp32_bias, rip_rel_pc_bias},
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const RX_FLAGS: u64 = SHF_ALLOC | SHF_EXECINSTR;
const MERGE_FLAGS: u64 = SHF_ALLOC | SHF_MERGE | SHF_STRINGS;
const STT_OBJECT: u8 = 1;

type SymSpec = (&'static str, u8, u8, u8, u16, u64, u64);
type SecSpec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type PhdrSpec = (u32, u32, u64, u64, u64, u64, u64);

const STACK_PHDR: PhdrSpec = (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16);

/// Appends little-endian 32-bit words to `out`.
fn push_u32(out: &mut Vec<u8>, words: &[u32]) {
    words.iter().for_each(|word| out.extend_from_slice(&word.to_le_bytes()));
}

/// Appends little-endian 64-bit words to `out`.
fn push_u64(out: &mut Vec<u8>, words: &[u64]) {
    words.iter().for_each(|word| out.extend_from_slice(&word.to_le_bytes()));
}

/// Builds a 4 KiB-aligned `PT_LOAD` program header spec.
fn load_phdr(flags: u32, vaddr: u64, size: u64) -> PhdrSpec {
    (PT_LOAD, flags, vaddr, vaddr, size, size, 0x1000)
}

/// Encodes `.symtab`, `.strtab`, and the gABI `sh_info` first-global index.
fn encode_symtab(symbols: &[SymSpec]) -> (Vec<u8>, Vec<u8>, u32) {
    let (mut strtab, mut symtab) = (vec![0u8], vec![0u8; 24]);
    for &(name, binding, stype, vis, shndx, value, size) in symbols {
        let name_off = if name.is_empty() { 0 } else { strtab.len() as u32 };
        if !name.is_empty() {
            strtab.extend(name.bytes().chain([0]));
        }
        let info = u32::from((binding << 4) | (stype & 0xf));
        let meta = info | (u32::from(vis) << 8) | (u32::from(shndx) << 16);
        push_u32(&mut symtab, &[name_off, meta]);
        push_u64(&mut symtab, &[value, size]);
    }
    (symtab, strtab, 1 + symbols.iter().take_while(|sym| sym.1 == STB_LOCAL).count() as u32)
}

/// Encodes a `.rela.text` section linking `.symtab` (`2`) to `.text` (`1`).
fn rela_sec(entries: &[(u64, u32, u32, i64)]) -> SecSpec {
    let mut bytes = Vec::with_capacity(entries.len() * 24);
    for &(offset, sym_idx, rtype, addend) in entries {
        push_u64(
            &mut bytes,
            &[offset, (u64::from(sym_idx) << 32) | u64::from(rtype), addend as u64],
        );
    }
    (".rela.text", SHT_RELA, 0, 0, 2, 1, 24, bytes)
}

/// Builds a `SHF_ALLOC` `SHT_PROGBITS` read-only section spec.
fn ro_sec(name: &'static str, vaddr: u64, data: Vec<u8>) -> SecSpec {
    (name, SHT_PROGBITS, SHF_ALLOC, vaddr, 0, 0, 0, data)
}

/// Builds a global `STT_FUNC` symbol tuple with default visibility.
fn gfn(name: &'static str, shndx: u16, value: u64, size: u64) -> SymSpec {
    (name, 1, STT_FUNC, 0, shndx, value, size)
}

/// Builds an ELF64 binary with explicit headers, sections, and placements.
fn build_elf(
    elf_type: u16,
    machine: u16,
    phdrs: &[PhdrSpec],
    mut sections: Vec<SecSpec>,
    placed: &[(usize, usize)],
) -> Vec<u8> {
    sections.push((".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 1, vec![]));
    let (mut shstr, mut no) = (vec![0u8], Vec::with_capacity(sections.len()));
    for s in &sections {
        no.push(shstr.len() as u32);
        shstr.extend(s.0.bytes().chain([0]));
    }
    sections.last_mut().unwrap().7 = shstr;
    let mut buf = vec![0u8; 64];
    for &(pt, pf, off, va, fs, ms, al) in phdrs {
        push_u32(&mut buf, &[pt, pf]);
        push_u64(&mut buf, &[off, va, va, fs, ms, al]);
    }
    let p_end = placed.iter().map(|&(i, o)| o + sections[i - 1].7.len()).max().unwrap_or(0);
    let (mut end, mut shdrs) = (buf.len().max(p_end), vec![0u8; 64]);
    for (idx, sec) in sections.iter().enumerate() {
        let hit = placed.iter().find(|p| p.0 == idx + 1).map(|p| p.1);
        let off = hit.unwrap_or((end + 7) & !7);
        if hit.is_none() {
            end = off + sec.7.len();
        }
        buf.resize(buf.len().max(off + sec.7.len()), 0);
        buf[off..off + sec.7.len()].copy_from_slice(&sec.7);
        push_u32(&mut shdrs, &[no[idx], sec.1]);
        push_u64(&mut shdrs, &[sec.2, sec.3, off as u64, sec.7.len() as u64]);
        push_u32(&mut shdrs, &[sec.4, sec.5]);
        push_u64(&mut shdrs, &[8, sec.6]);
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let (shoff, si) = (buf.len() as u64, sections.len() as u32);
    buf.extend_from_slice(&shdrs);
    let (po, pe) = if phdrs.is_empty() { (0, 0u32) } else { (64, 56) };
    let (pn, w3) = (phdrs.len() as u32, (si + 1) | (si << 16));
    let mut eh = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    push_u32(&mut eh, &[u32::from(elf_type) | (u32::from(machine) << 16), 1]);
    push_u64(&mut eh, &[0x1_0000, po, shoff]);
    push_u32(&mut eh, &[0, 64 | (pe << 16), pn | (64 << 16), w3]);
    buf[..64].copy_from_slice(&eh);
    buf
}

/// Builds an ELF64 with `.text`, `.symtab`, `.strtab`, and `extra` sections.
fn text_elf(
    elf_kind: (u16, u16),
    phdrs: &[PhdrSpec],
    text_spec: (u64, u64, Vec<u8>),
    symbols: &[SymSpec],
    mut extra: Vec<SecSpec>,
    placed: &[(usize, usize)],
) -> Vec<u8> {
    let (symtab, strtab, sh_info) = encode_symtab(symbols);
    let mut sections = vec![
        (".text", SHT_PROGBITS, text_spec.0, text_spec.1, 0, 0, 0, text_spec.2),
        (".symtab", SHT_SYMTAB, 0, 0, 3, sh_info, 24, symtab),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, strtab),
    ];
    sections.append(&mut extra);
    build_elf(elf_kind.0, elf_kind.1, phdrs, sections, placed)
}

/// Builds an x86-64 `ET_REL` object with standard executable `.text`.
fn x86_rel(text: Vec<u8>, symbols: &[SymSpec], extra: Vec<SecSpec>) -> Vec<u8> {
    text_elf((ET_REL, EM_X86_64), &[], (RX_FLAGS, 0, text), symbols, extra, &[])
}

/// Builds an x86-64 `ET_EXEC` binary with executable `.text` at `text_vaddr`.
fn x86_exec(
    phdrs: &[PhdrSpec],
    text_vaddr: u64,
    text: Vec<u8>,
    symbols: &[SymSpec],
    extra: Vec<SecSpec>,
    placed: &[(usize, usize)],
) -> Vec<u8> {
    text_elf((ET_EXEC, EM_X86_64), phdrs, (RX_FLAGS, text_vaddr, text), symbols, extra, placed)
}

/// Runs `audit_elf` against a manifest listing `names`.
fn run_audit(linked: &[u8], objs: &[(&str, &[u8])], names: &[&str]) -> AuditReport {
    let mk = |&n: &&str| ManifestSymbol { name: n.into(), object: None, allow_syscalls: false };
    let ins: Vec<_> =
        objs.iter().map(|&(l, b)| ObjectInput { label: l.into(), bytes: b }).collect();
    let m = Manifest { schema_version: SCHEMA_VERSION, symbols: names.iter().map(mk).collect() };
    audit_elf(linked, &ins, &m, &AuditConfig::default()).unwrap()
}

/// Asserts that `report` failed with finding `code` containing `needle`.
fn assert_finding(report: &AuditReport, code: &str, needle: &str) {
    let hit = report.findings.iter().any(|f| f.code == code && f.message.contains(needle));
    assert!(!report.passed() && hit, "{code} ({needle}): {:?}", report.findings);
}

#[test]
fn a64_nonzero_sym_lo_rd_mismatch_zero_size_callee_and_obj_flags() {
    let mut o_txt = vec![0x1f, 0x20, 0x03, 0xd5];
    push_u32(&mut o_txt, &[0x9000_0001, 0x9100_0062, 0x9400_0000]);
    let ro: Vec<u8> = [0u8; 0x18].into_iter().chain([1, 2, 3, 4]).collect();
    let o_syms = [("ro", 0, STT_OBJECT, 0, 4, 0x14, 4), gfn("foo", 1, 4, 12), gfn("cal", 0, 0, 0)];
    let o_rel = [
        (4, 1, R_AARCH64_ADR_PREL_PG_HI21, 0),
        (8, 1, R_AARCH64_ADD_ABS_LO12_NC, 0),
        (12, 3, R_AARCH64_CALL26, 0),
    ];
    let o_ex = vec![ro_sec(".rodata", 0, ro.clone()), rela_sec(&o_rel)];
    let obj = text_elf((ET_REL, EM_AARCH64), &[], (RX_FLAGS, 0, o_txt), &o_syms, o_ex, &[]);

    let i21 = (((0x2_0000u64 - (0x1_0004u64 & !0xfff)) >> 12) & 0x1f_ffff) as u32;
    let coff = ((0x1_0020i64 - 0x1_000c) >> 2) as u32 & 0x03ff_ffff;
    let mut l_txt = vec![0x1f, 0x20, 0x03, 0xd5];
    let w0 = 0x9000_0001 | ((i21 & 3) << 29) | ((i21 >> 2) << 5);
    push_u32(&mut l_txt, &[w0, 0x9100_0062 | (0x014 << 10), 0x9400_0000 | coff]);
    l_txt.resize(0x30, 0xd5);
    let p_a0 = (PT_LOAD, PF_R | PF_X, 0x1_0000, 0x1_0000, 0x30, 0x30, 0x1_0000);
    let p_a1 = (PT_LOAD, PF_R, 0x2_0000, 0x2_0000, 0x18, 0x18, 0x1_0000);
    let (l_phs, l_t) = ([p_a0, p_a1, STACK_PHDR], (RX_FLAGS, 0x1_0000, l_txt));
    let l_syms = [gfn("foo", 1, 0x1_0004, 12), gfn("cal", 1, 0x1_0020, 0)];
    let (l_ex, l_pl) = (vec![ro_sec(".rodata", 0x2_0000, ro)], [(1, 0x1_0000), (4, 0x2_0000)]);
    let lnk = text_elf((ET_EXEC, EM_AARCH64), &l_phs, l_t, &l_syms, l_ex, &l_pl);
    let rep = run_audit(&lnk, &[("a64.o", &obj)], &["foo"]);
    assert!(rep.passed() && rep.rodata_checks.len() == 1, "{:?}", rep.findings);

    let (bs, bl_s) = ([gfn("bad", 1, 0, 1)], [gfn("bad", 1, 0x1000, 1)]);
    let bo = text_elf((ET_REL, EM_X86_64), &[], (0, 0, vec![0xc3]), &bs, vec![], &[]);
    let bl_phs = [load_phdr(PF_R | PF_X, 0x1000, 1), STACK_PHDR];
    let bl = x86_exec(&bl_phs, 0x1000, vec![0xc3], &bl_s, vec![], &[(1, 0x1000)]);
    let rb = run_audit(&bl, &[("b.o", &bo)], &["bad"]);
    assert_finding(&rb, "SYMBOL_INVALID_IN_OBJECT", "uncompressed RX");
}

#[test]
fn x86_got_stripped_rodata_and_rodata_icf_section_dedup_merge_edges() {
    let ro4 = vec![1, 2, 3, 4];
    let og = vec![0x48, 0x8b, 0x05, 0, 0, 0, 0, 0xc3];
    let og_s = [("lro", 0, STT_OBJECT, 0, 4, 0, 4), gfn("gfn", 1, 0, 8)];
    let og_r = rela_sec(&[(3, 1, R_X86_64_REX_GOTPCRELX, -4)]);
    let o_got = x86_rel(og.clone(), &og_s, vec![ro_sec(".rodata", 0, ro4.clone()), og_r]);
    let mut lg = og;
    lg[3..7].copy_from_slice(&0x1ff9i32.to_le_bytes());
    let (ds, dt, dsi) = encode_symtab(&[("lro", 1, STT_OBJECT, 0, 0, 0, 0)]);
    let (mut db, dlen, sw) = (Vec::new(), dt.len() as u64, SHF_ALLOC | SHF_WRITE);
    push_u64(&mut db, &[5, 0x2160, 6, 0x2100, 10, dlen, 11, 24, 7, 0x2200, 8, 24, 9, 24, 0, 0]);
    let px = load_phdr(PF_R | PF_X, 0x1000, 8);
    let (pr, pw) = (load_phdr(PF_R, 0x2000, 0x300), load_phdr(PF_R | PF_W, 0x3000, 0x200));
    let phg = [px, pr, pw, STACK_PHDR, (PT_DYNAMIC, PF_R | PF_W, 0x3100, 0x3100, 128, 128, 8)];
    let rd = rela_sec(&[(0x3000, 1, R_X86_64_GLOB_DAT, 0)]).7;
    let s_got = (".got", SHT_PROGBITS, sw, 0x3000, 0, 0, 0, vec![0; 8]);
    let s_ds = (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2100, 6, dsi, 24, ds);
    let s_dt = (".dynstr", SHT_STRTAB, SHF_ALLOC, 0x2160, 0, 0, 0, dt);
    let s_rd = (".rela.dyn", SHT_RELA, SHF_ALLOC, 0x2200, 5, 0, 24, rd);
    let lxg = vec![s_got, s_ds, s_dt, s_rd, (".dynamic", SHT_PROGBITS, sw, 0x3100, 0, 0, 16, db)];
    let lg_pl = [(1, 0x1000), (4, 0x3000), (5, 0x2100), (6, 0x2160), (7, 0x2200), (8, 0x3100)];
    let lg_s = [gfn("gfn", 1, 0x1000, 8)];
    let lg_e = text_elf((ET_DYN, EM_X86_64), &phg, (RX_FLAGS, 0x1000, lg), &lg_s, lxg, &lg_pl);
    let rg = run_audit(&lg_e, &[("g.o", &o_got)], &["gfn"]);
    assert_finding(&rg, "X86_GOT_SLOT_INVALID", "uses R_X86_64_GLOB_DAT");

    // Reverse abutting (`0x2004` before `0x2000`), `STT_SECTION` ICF,
    // `SHF_MERGE`, and `p_flags == 0`.
    let o = |n, sh, v, sz| (n, 0, STT_OBJECT, 0, sh, v, sz);
    let hid = |n, sh| (n, 1, STT_FUNC, STV_HIDDEN, sh, 0, u64::from(sh));
    let rs = |n, d| ro_sec(n, 0, d);
    let pc32 = |rows: &[(u64, u32)]| {
        rela_sec(&rows.iter().map(|&(off, s)| (off, s, R_X86_64_PC32, -4)).collect::<Vec<_>>())
    };
    let cm = [0x48u8, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    let (r18, r78) = (vec![1, 2, 3, 4, 5, 6, 7, 8], vec![7, 7, 7, 7, 8, 8, 8, 8]);
    let hi = b"hi\0".to_vec();
    let mstr = (".rodata.str", SHT_PROGBITS, MERGE_FLAGS, 0, 0, 0, 1, hi.clone());
    let fns = ["f1", "f2", "f3", "f4", "f5", "f6"];
    let mut os0 = vec![o("ra", 4, 0, 4), o("rb", 4, 4, 4), o("m1", 5, 0, 3)];
    os0.push((".rodata.sec", 0, STT_SECTION, 0, 6, 0, 0));
    (0..4).for_each(|i| os0.push(gfn(fns[i], 1, i as u64 * 8, 8)));
    os0.extend([hid("hid_t", 1), hid("hid_u", 0)]);
    let r0 = pc32(&[(3, 2), (11, 1), (19, 3), (27, 4)]);
    let o0_ex = vec![rs(".rodata", r18.clone()), mstr.clone(), rs(".rodata.sec", r78.clone()), r0];
    let obj0 = x86_rel(cm.repeat(4), &os0, o0_ex);
    let os1 = [o("m2", 5, 0, 3), o("ricf", 4, 0, 4), gfn("f5", 1, 0, 8), gfn("f6", 1, 8, 8)];
    let o1_ex = vec![rs(".rodata", ro4.clone()), mstr, pc32(&[(3, 1), (11, 2)])];
    let obj1 = x86_rel(cm.repeat(2), &os1, o1_ex);
    let mut lt = cm.repeat(6);
    for (i, &t) in [0x2004u64, 0x2000, 0x2018, 0x2010, 0x2018, 0x2000].iter().enumerate() {
        let p = i * 8;
        lt[p + 3..p + 7].copy_from_slice(&((t as i64 - 0x1007 - p as i64) as i32).to_le_bytes());
    }
    let (dsh, dth, dsih) = encode_symtab(&[gfn("hid_t", 1, 0x1030, 1), gfn("hid_u", 0, 0, 0)]);
    let (ls0, ls1) =
        ((".rodata", 0, STT_SECTION, 0, 4, 0x2000, 8), ("", 0, STT_NOTYPE, 0, 4, 0x2000, 8));
    let mut lms = vec![ls0, ls1, o("alo", 4, 0x2008, 8), o("ahi", 4, 0x2018, 4)];
    (0..6).for_each(|i| lms.push(gfn(fns[i], 1, 0x1000 + i as u64 * 8, 8)));
    let lds = (".dynsym", SHT_DYNSYM, 0, 0, 8, dsih, 24, dsh);
    let ldt = (".dynstr", SHT_STRTAB, 0, 0, 0, 0, 0, dth);
    let (lr0, lr1) = (ro_sec(".rodata", 0x2000, r18), ro_sec(".rodata.sec", 0x2010, r78));
    let lmx = vec![lr0, lr1, ro_sec(".rodata.str", 0x2018, hi), lds, ldt];
    let lm_phs = [load_phdr(PF_R | PF_X, 0x1000, 0x40), load_phdr(PF_R, 0x2000, 0x30), STACK_PHDR];
    let lm_pl = [(1, 0x1000), (4, 0x2000), (5, 0x2010), (6, 0x2018)];
    let lnk_m = x86_exec(&lm_phs, 0x1000, lt, &lms, lmx, &lm_pl);
    let objs = [("a.o", obj0.as_slice()), ("b.o", obj1.as_slice())];
    let rm = run_audit(&lnk_m, &objs, &["f1", "f2", "f3", "f4", "f5"]);
    assert!(rm.passed(), "rodata matrix failed: {:?}", rm.findings);
    assert_finding(&run_audit(&lnk_m, &objs, &["f1", "f2", "f6"]), "ICF_ALIASING", "ricf");

    let mut cp0 = cm.to_vec();
    cp0[3..7].copy_from_slice(&0x0ff9i32.to_le_bytes());
    let (op0_s, op0_ex) =
        ([o("ro", 4, 0, 4), gfn("fp0", 1, 0, 8)], vec![rs(".rodata", ro4), pc32(&[(3, 1)])]);
    let op0 = x86_rel(cm.to_vec(), &op0_s, op0_ex);
    let lp0_p = [load_phdr(PF_R | PF_X, 0x1000, 8), load_phdr(0, 0x2000, 4), STACK_PHDR];
    let (lp0_s, lp0_pl) = ([gfn("fp0", 1, 0x1000, 8)], [(1, 0x1000), (2, 0x2000)]);
    let lp0 = x86_exec(&lp0_p, 0x1000, cp0, &lp0_s, vec![], &lp0_pl);
    let rp0 = run_audit(&lp0, &[("p0.o", &op0)], &["fp0"]);
    assert_finding(&rp0, "RODATA_NOT_READONLY", "p_flags=0x0");
}

#[test]
fn elf64_dyn_segment_gnu_hash_notes_stack_uleb_and_x86_vex_edges() {
    let dyn_err = |b: &[u8]| Elf64::parse(b).unwrap().parse_dynamic_info().unwrap_err();
    let prop_err = |b: &[u8]| Elf64::parse(b).unwrap().parse_gnu_properties().unwrap_err();
    let mut xd = Vec::new();
    push_u64(&mut xd, &[7, 0x1000, 8, 24, 9, 24, 0, 0]);
    let ph_rw = load_phdr(PF_R | PF_W, 0x2000, 0x100);
    let ph_d0 = (PT_DYNAMIC, PF_R | PF_W, 0x2000, 0x2000, 64, 64, 8);
    let ph_x = [load_phdr(PF_X, 0x1000, 0x40), ph_rw, ph_d0];
    let x_secs = vec![ro_sec(".rela.dyn", 0x1000, vec![0; 24]), ro_sec(".dynamic", 0x2000, xd)];
    let xr = build_elf(ET_DYN, EM_X86_64, &ph_x, x_secs, &[(1, 0x1000), (2, 0x2000)]);
    assert!(dyn_err(&xr).contains("non-RO PT_LOAD"));

    let (ds, dt, dsi) = encode_symtab(&[("cobj", 1, STT_OBJECT, 0, 0, 0, 8)]);
    let (mut g16, ph_r2, dl) = (Vec::new(), load_phdr(PF_R, 0x1020, 0x60), dt.len() as u64);
    push_u32(&mut g16, &[1, 1, 1, 0]);
    let ph_d = (PT_DYNAMIC, PF_R | PF_W, 0x2000, 0x2000, 96, 96, 8);
    let g_pl = [(1, 0x1020), (2, 0x1060), (3, 0x2000), (4, 0x1000)];
    let gh_cases = [
        (PF_X, 0x1000u64, "non-RO PT_LOAD"),
        (PF_R, 0x1010, "not mapped"),
        (PF_R, 0x1000, "truncated DT_GNU_HASH buckets"),
    ];
    let s_ds = (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x1020, 2, dsi, 24, ds.clone());
    let s_dt = (".dynstr", SHT_STRTAB, SHF_ALLOC, 0x1060, 0, 0, 0, dt.clone());
    for (g_fl, g_va, needle) in gh_cases {
        let mut db = Vec::new();
        push_u64(&mut db, &[6, 0x1020, 11, 24, 5, 0x1060, 10, dl, 0x6fff_fef5, g_va, 0, 0]);
        let (dy, gh) = (ro_sec(".dynamic", 0x2000, db), ro_sec(".gnu.hash", 0x1000, g16.clone()));
        let secs = vec![s_ds.clone(), s_dt.clone(), dy, gh];
        let g_phs = [load_phdr(g_fl, 0x1000, 16), ph_r2, ph_rw, ph_d];
        let err = dyn_err(&build_elf(ET_DYN, EM_X86_64, &g_phs, secs, &g_pl));
        assert!(err.contains(needle), "{needle}: {err}");
    }

    let gp_p = [load_phdr(PF_X, 0x1000, 0x20), (PT_GNU_PROPERTY, PF_R, 0x1000, 0x1000, 16, 16, 8)];
    let gp_s = vec![ro_sec(".note.pad", 0x1000, vec![0; 16])];
    let gp_x = build_elf(ET_EXEC, EM_X86_64, &gp_p, gp_s, &[(1, 0x1000)]);
    assert!(prop_err(&gp_x).contains("non-RO flags"));

    let mut rel_sec = Vec::new();
    push_u64(&mut rel_sec, &[0x3000, (1u64 << 32) | u64::from(R_X86_64_COPY)]);
    let (r_ds, r_dt) =
        ((".dynsym", SHT_DYNSYM, 0, 0, 2, dsi, 24, ds), (".dynstr", SHT_STRTAB, 0, 0, 0, 0, 0, dt));
    let rel_s = vec![r_ds, r_dt, (".rel.dyn", SHT_REL, SHF_ALLOC, 0x1080, 1, 0, 16, rel_sec)];
    let rph = [load_phdr(PF_R, 0x1000, 0x100)];
    let rel_e = build_elf(ET_EXEC, EM_X86_64, &rph, rel_s, &[(1, 0x1000)]);
    assert_eq!(Elf64::parse(&rel_e).unwrap().parse_dynamic_info().unwrap().section_relocs.len(), 1);

    let (mut n12, mut n24, gnu) = (Vec::new(), Vec::new(), u32::from_le_bytes(*b"GNU\0"));
    push_u32(&mut n12, &[4, 0, NT_GNU_PROPERTY_TYPE_0]);
    push_u32(&mut n24, &[4, 8, NT_GNU_PROPERTY_TYPE_0, gnu, 0xc000_0002, 4]);
    for (note, needle) in [(n12, "truncated note name"), (n24, "truncated GNU property data")] {
        let ln = note.len() as u64;
        let phs = [load_phdr(PF_R, 0x1000, ln), (PT_GNU_PROPERTY, PF_R, 0x1000, 0x1000, ln, ln, 8)];
        let secs = vec![(".note.gnu.property", SHT_NOTE, SHF_ALLOC, 0x1000, 0, 0, 0, note)];
        let ge = build_elf(ET_EXEC, EM_X86_64, &phs, secs, &[(1, 0x1000)]);
        assert!(prop_err(&ge).contains(needle));
    }

    let ss_elf = |d: Vec<u8>| {
        let secs = vec![(".stack_sizes", SHT_PROGBITS, 0, 0, 0, 0, 0, d)];
        Elf64::parse(&build_elf(ET_REL, EM_X86_64, &[], secs, &[])).unwrap().parse_stack_sizes()
    };
    assert!(ss_elf(vec![0; 8]).unwrap_err().contains("unterminated ULEB128"));
    let ss63: Vec<u8> = [0; 8].into_iter().chain([0x80; 9]).chain([1]).collect();
    assert_eq!(ss_elf(ss63).unwrap().unwrap()[0].stack_bytes, 1u64 << 63);

    let lc15: Vec<u8> =
        [0x90; 8].into_iter().chain([0x66; 8]).chain([0x48, 0x8b, 0x05, 0, 0, 0, 0]).collect();
    let lc16: Vec<u8> = [0x66; 9].into_iter().chain([0x48, 0x8b, 0x05, 0, 0, 0, 0]).collect();
    assert_eq!(rip_rel_pc_bias(&lc15, 19), Some(-4));
    assert_eq!(rip_rel_pc_bias(&lc16, 12), None);
    assert_eq!(rip_rel_pc_bias(&[0xc5, 0xf8, 0x05, 0x48, 0x8d, 0x05, 0, 0, 0, 0], 6), None);
    assert_eq!(pc_rel_disp32_bias(&[0xc5, 0xf8, 0x80, 0, 0, 0, 0], 3), None);
}
