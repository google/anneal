// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `anneal-postlink` image hardening (`audit_wx`,
//! `audit_gnu_stack`, `audit_relro`, `audit_dynamic_relocs_vs_verified`) and
//! symbol auditing (`.dynsym` visibility/IFUNC/mismatch, ICF aliasing, VA
//! overflow, RX segment permissions, and forbidden syscall scanning).

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        EM_AARCH64, EM_X86_64, ET_DYN, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_RELRO,
        PT_GNU_STACK, PT_LOAD, R_X86_64_PC32, R_X86_64_RELATIVE, SHF_ALLOC, SHF_EXECINSTR,
        SHF_WRITE, SHT_DYNSYM, SHT_PROGBITS, SHT_RELA, SHT_STRTAB, SHT_SYMTAB, STB_LOCAL, STT_FUNC,
        STT_GNU_IFUNC, STT_NOTYPE, STV_HIDDEN, STV_INTERNAL,
    },
    AuditConfig, AuditReport, Finding, Manifest, ManifestSymbol, ObjectInput,
};

const STB_GLOBAL: u8 = 1;
const STT_OBJECT: u8 = 1;
const DT_PLTGOT: i64 = 3;
const DT_RELA: i64 = 7;
const DT_RELASZ: i64 = 8;
const DT_RELAENT: i64 = 9;
const DT_TLSDESC_GOT: i64 = 0x6fff_fef7;
const X86_RET4: [u8; 4] = [0xc3, 0x90, 0x90, 0x90];
const ARM_RET4: [u8; 4] = [0xc0, 0x03, 0x5f, 0xd6];

type SymTuple<'a> = (&'a str, u8, u8, u8, u16, u64, u64);
type SecSpec<'a> = (&'a str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type PhdrSpec = (u32, u32, u64, u64, u64, u64, u64);

const STK_RW: PhdrSpec = (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 8);
fn fn_sym(name: &str, bind: u8, va: u64, sz: u64) -> SymTuple<'_> {
    (name, bind, STT_FUNC, 0, 1, va, sz)
}
fn load_phdr(flags: u32, off: u64, va: u64, fsz: u64, msz: u64, align: u64) -> PhdrSpec {
    (PT_LOAD, flags, off, va, fsz, msz, align)
}
fn relro_phdr(off: u64, va: u64, fsz: u64, msz: u64) -> PhdrSpec {
    (PT_GNU_RELRO, PF_R, off, va, fsz, msz, 1)
}
fn sec<'a>(name: &'a str, ty: u32, flags: u64, addr: u64, data: Vec<u8>) -> SecSpec<'a> {
    (name, ty, flags, addr, 0, 0, 0, data)
}
fn text_sec(va: u64, bytes: &[u8]) -> SecSpec<'static> {
    sec(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, va, bytes.to_vec())
}
fn push_u32s(buf: &mut Vec<u8>, vals: &[u32]) {
    vals.iter().for_each(|v| buf.extend_from_slice(&v.to_le_bytes()));
}
fn push_u64s(buf: &mut Vec<u8>, vals: &[u64]) {
    vals.iter().for_each(|v| buf.extend_from_slice(&v.to_le_bytes()));
}
fn push_syms(secs: &mut Vec<SecSpec<'_>>, is_dyn: bool, syms: &[SymTuple<'_>]) {
    let (mut stab, mut strtab) = (vec![0u8; 24], vec![0u8]);
    for &(name, bind, stype, other, shndx, va, sz) in syms {
        push_u32s(&mut stab, &[strtab.len() as u32]);
        strtab.extend_from_slice(name.as_bytes());
        strtab.push(0);
        stab.extend_from_slice(&[(bind << 4) | (stype & 0x0f), other]);
        stab.extend_from_slice(&shndx.to_le_bytes());
        push_u64s(&mut stab, &[va, sz]);
    }
    let (sn, srn) = if is_dyn { (".dynsym", ".dynstr") } else { (".symtab", ".strtab") };
    let ty = if is_dyn { SHT_DYNSYM } else { SHT_SYMTAB };
    let link = (secs.len() + 2) as u32;
    secs.push((sn, ty, 0, 0, link, 1, 24, stab));
    secs.push(sec(srn, SHT_STRTAB, 0, 0, strtab));
}
fn encode_rela(entries: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(entries.len() * 24);
    for &(off, sym_idx, rtype, add) in entries {
        push_u64s(&mut out, &[off, (u64::from(sym_idx) << 32) | u64::from(rtype), add as u64]);
    }
    out
}
fn encode_dyn(entries: &[(i64, u64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity((entries.len() + 1) * 16);
    for &(tag, val) in entries {
        push_u64s(&mut out, &[tag as u64, val]);
    }
    out.extend_from_slice(&[0u8; 16]);
    out
}
fn build_elf(
    e_type: u16,
    arch: u16,
    phdrs: &[PhdrSpec],
    mut secs: Vec<SecSpec<'_>>,
    fixed: &[(usize, usize)],
    syms: &[SymTuple<'_>],
    dynsyms: &[SymTuple<'_>],
) -> Vec<u8> {
    if !syms.is_empty() {
        push_syms(&mut secs, false, syms);
    }
    if !dynsyms.is_empty() {
        push_syms(&mut secs, true, dynsyms);
    }
    let (mut shstr, mut offs) = (vec![0u8], vec![0u32]);
    for name in secs.iter().map(|s| s.0).chain([".shstrtab"]) {
        offs.push(shstr.len() as u32);
        shstr.extend_from_slice(name.as_bytes());
        shstr.push(0);
    }
    secs.push(sec(".shstrtab", SHT_STRTAB, 0, 0, shstr));
    let mut buf = vec![0u8; 64];
    for &(ty, flags, off, va, fsz, msz, align) in phdrs {
        push_u32s(&mut buf, &[ty, flags]);
        push_u64s(&mut buf, &[off, va, va, fsz, msz, align]);
    }
    let mut sec_offs = vec![0u64; secs.len()];
    for (i, s) in secs.iter().enumerate() {
        let def = (buf.len() + 7) & !7;
        let off = fixed.iter().find(|&&(idx, _)| idx == i + 1).map_or(def, |&(_, o)| o);
        buf.resize(buf.len().max(off + s.7.len()), 0);
        sec_offs[i] = off as u64;
        buf[off..off + s.7.len()].copy_from_slice(&s.7);
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        push_u32s(&mut buf, &[offs[i + 1], s.1]);
        push_u64s(&mut buf, &[s.2, s.3, sec_offs[i], s.7.len() as u64]);
        push_u32s(&mut buf, &[s.4, s.5]);
        push_u64s(&mut buf, &[8, s.6]);
    }
    buf[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    let (ph_sz, ph_n, sh_n) =
        (if phdrs.is_empty() { 0 } else { 56 }, phdrs.len() as u16, secs.len() as u16);
    let h1 = [(16, e_type), (18, arch), (52, 64), (54, ph_sz)];
    let h2 = [(56, ph_n), (58, 64), (60, sh_n + 1), (62, sh_n)];
    for (o, v) in h1.into_iter().chain(h2) {
        buf[o..o + 2].copy_from_slice(&v.to_le_bytes());
    }
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    let phoff = if phdrs.is_empty() { 0u64 } else { 64 };
    for (o, v) in [(24, 0x1000u64), (32, phoff), (40, shoff)] {
        buf[o..o + 8].copy_from_slice(&v.to_le_bytes());
    }
    buf
}
fn obj_elf(arch: u16, code: &[u8], syms: &[SymTuple<'_>]) -> Vec<u8> {
    build_elf(ET_REL, arch, &[], vec![text_sec(0, code)], &[], syms, &[])
}
fn foo_obj(arch: u16) -> Vec<u8> {
    let code: &[u8] = if arch == EM_AARCH64 { &ARM_RET4 } else { &X86_RET4 };
    obj_elf(arch, code, &[fn_sym("foo", STB_GLOBAL, 0, 4)])
}
fn simple_img(et: u16, arch: u16, va: u64, off: usize, phs: &[PhdrSpec]) -> Vec<u8> {
    let code: &[u8] = if arch == EM_AARCH64 { &ARM_RET4 } else { &X86_RET4 };
    let sym = [fn_sym("foo", STB_GLOBAL, va, 4)];
    build_elf(et, arch, phs, vec![text_sec(va, code)], &[(1, off)], &sym, &[])
}
fn run_audit(linked: &[u8], obj: &[u8], allow_syscalls: bool, cfg: &AuditConfig) -> AuditReport {
    let sym = ManifestSymbol { name: "foo".into(), object: None, allow_syscalls };
    let manifest = Manifest { schema_version: 1, symbols: vec![sym] };
    audit_elf(linked, &[ObjectInput { label: "a.o".into(), bytes: obj }], &manifest, cfg).unwrap()
}
fn assert_finding(rep: &AuditReport, code: &str, sym: Option<&str>, sub: &str) {
    assert!(!rep.passed(), "expected `{code}` failure, got PASS");
    let has = |f: &Finding| f.code == code && f.symbol.as_deref() == sym && f.message.contains(sub);
    assert!(rep.findings.iter().any(has), "missing {code}/{sym:?}/{sub:?} in {:?}", rep.findings);
}

#[test]
fn wx_load_alignment_congruence_overflow_and_empty_edges() {
    let (def, xobj, aobj) = (AuditConfig::default(), foo_obj(EM_X86_64), foo_obj(EM_AARCH64));
    let (rx, inv) = (load_phdr(PF_R | PF_X, 0x1000, 0x1000, 4, 4, 0x1000), "LOAD_SEGMENT_INVALID");
    let x_img = |phs: &[PhdrSpec], off| simple_img(ET_EXEC, EM_X86_64, 0x1000, off, phs);
    let fail = |i: &[u8], o: &[u8], s| assert_finding(&run_audit(i, o, false, &def), inv, None, s);
    let chk_wx = |img: &[u8], s| {
        let r = run_audit(img, &xobj, false, &def);
        assert!(!r.wx_ok);
        assert_finding(&r, inv, None, s);
    };

    // Pass baseline + zero-memsz; reject bad bounds/align/congruence/0-LOAD.
    let z_ld = load_phdr(PF_R, 0x1002, 0x1002, 0, 0, 0x1000);
    assert!(run_audit(&x_img(&[rx, z_ld, STK_RW], 0x1000), &xobj, false, &def).passed());
    chk_wx(&x_img(&[load_phdr(PF_R | PF_X, 0x1000, 0x1000, 4, 4, 3), STK_RW], 0x1000), "power");
    for (o, v, f, m) in [(0x1000, 0x2000, 8, 4), (0x9000, 0x2000, 4096, 4096), (0x1000, !4, 0, 16)]
    {
        fail(&x_img(&[rx, load_phdr(PF_R, o, v, f, m, 0x1000), STK_RW], 0x1000), &xobj, "bounds");
    }
    let bad_cg = x_img(&[load_phdr(PF_R | PF_X, 0x1200, 0x1000, 4, 4, 0x1000), STK_RW], 0x1200);
    fail(&bad_cg, &xobj, "not congruent mod 0x1000");
    let al8 = load_phdr(PF_R, 0x1000, 0x2000, 0, 4, 0x2000);
    fail(&x_img(&[rx, al8, STK_RW], 0x1000), &xobj, "not congruent mod 0x2000");
    let a_ld = load_phdr(PF_R | PF_X, 0x2000, 0x1_0000, 4, 4, 0x1000);
    let a_img = simple_img(ET_EXEC, EM_AARCH64, 0x1_0000, 0x2000, &[a_ld, STK_RW]);
    fail(&a_img, &aobj, "not congruent mod 0x10000");
    let ovf_ld = load_phdr(PF_R, 0xf00, u64::MAX - 0xff, 0, 0xff, 0x1000);
    fail(&x_img(&[rx, ovf_ld, STK_RW], 0x1000), &xobj, "overflows u64");
    chk_wx(&x_img(&[STK_RW], 0x1000), "contains no PT_LOAD segments");
}

#[test]
fn gnu_stack_and_relro_rounding_and_coverage_edges() {
    let (xobj, aobj, def) = (foo_obj(EM_X86_64), foo_obj(EM_AARCH64), AuditConfig::default());
    let req = AuditConfig { require_relro: true, ..def.clone() };
    let got = |va| sec(".got", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, va, vec![0; 8]);
    let dyn_s = |va| sec(".dynamic", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, va, encode_dyn(&[]));
    let rx = load_phdr(PF_R | PF_X, 0x1000, 0x1000, 4, 4, 0x1000);
    let rw = load_phdr(PF_R | PF_W, 0x3000, 0x3000, 0x200, 0x2000, 0x1000);
    let rel = relro_phdr(0x3000, 0x3000, 0x100, 0x1000);
    let x_img = |phs: &[PhdrSpec]| simple_img(ET_DYN, EM_X86_64, 0x1000, 0x1000, phs);
    let fail = |img: &[u8], c, s| assert_finding(&run_audit(img, &xobj, false, &req), c, None, s);
    let relro_img = |phs: &[PhdrSpec], mut secs: Vec<SecSpec<'_>>, fix: &[(usize, usize)]| {
        secs.insert(0, text_sec(0x1000, &X86_RET4));
        build_elf(ET_DYN, EM_X86_64, phs, secs, fix, &[fn_sym("foo", STB_GLOBAL, 0x1000, 4)], &[])
    };

    // Duplicate/executable PT_GNU_STACK.
    let chk_stk = |phs: &[PhdrSpec], code, sub| {
        let r = run_audit(&x_img(phs), &xobj, false, &def);
        assert!(!r.gnu_stack_ok);
        assert_finding(&r, code, None, sub);
    };
    chk_stk(&[rx, STK_RW, STK_RW], "GNU_STACK_DUPLICATE", "found 2 PT_GNU_STACK");
    let ex_stk = (PT_GNU_STACK, PF_R | PF_W | PF_X, 0, 0, 0, 0, 8);
    chk_stk(&[rx, ex_stk], "GNU_STACK_EXECUTABLE", "has PF_X set");

    // RELRO dup, overflow, 64KiB/load_align rounding, and vaddr/end bounds.
    let (inv, g64) = ("RELRO_INVALID", "granularity 0x10000");
    fail(&x_img(&[rx, rw, STK_RW, rel, rel]), "RELRO_DUPLICATE", "found 2 PT_GNU_RELRO");
    let r_ov = relro_phdr(0x3000, 0x3000, 0, u64::MAX);
    fail(&x_img(&[rx, STK_RW, r_ov]), inv, "range overflows u64");

    let a_rx = load_phdr(PF_R | PF_X, 0x1_0000, 0x1_0000, 4, 4, 0x1_0000);
    let a_rw = load_phdr(PF_R | PF_W, 0x2_0000, 0x3_0000, 0x100, 0x1_0000, 0x1000);
    let a_rel = relro_phdr(0x2_0000, 0x3_0000, 0x100, 0x2000);
    let a64 = simple_img(ET_DYN, EM_AARCH64, 0x1_0000, 0x1_0000, &[a_rx, a_rw, STK_RW, a_rel]);
    assert_finding(&run_audit(&a64, &aobj, false, &req), inv, None, g64);

    let rw_64k = load_phdr(PF_R | PF_W, 0x1_0000, 0x1_0000, 0x100, 0x1_0000, 0x1_0000);
    fail(&x_img(&[rx, rw_64k, STK_RW, relro_phdr(0x1_0000, 0x1_0000, 0x100, 0x2000)]), inv, g64);

    let rw_sm = load_phdr(PF_R | PF_W, 0x3000, 0x3000, 0x200, 0x1000, 0x1000);
    fail(&x_img(&[rx, rw_sm, STK_RW, relro_phdr(0x3000, 0x3000, 0x100, 0x2000)]), inv, "outside");
    fail(&x_img(&[rx, rw, STK_RW, relro_phdr(0x2000, 0x2000, 0x100, 0x2000)]), inv, "outside");

    // Uncovered 2nd .got, missing .got under PT_DYNAMIC, uncovered dynamic.
    let f3 = [(1, 0x1000), (2, 0x3000), (3, 0x3100)];
    let two = relro_img(&[rx, rw, STK_RW, rel], vec![got(0x3000), got(0x4000)], &f3);
    fail(&two, "RELRO_GOT_UNCOVERED", ".got section is missing");
    let d_in = (PT_DYNAMIC, PF_R | PF_W, 0x3100, 0x3100, 16, 16, 8);
    let f2 = [(1, 0x1000), (2, 0x3100)];
    let no_got = relro_img(&[rx, rw, STK_RW, rel, d_in], vec![dyn_s(0x3100)], &f2);
    fail(&no_got, "RELRO_GOT_UNCOVERED", ".got section is missing");
    let rw_big = load_phdr(PF_R | PF_W, 0x3000, 0x3000, 0x1200, 0x2000, 0x1000);
    let d_out = (PT_DYNAMIC, PF_R | PF_W, 0x4000, 0x4000, 16, 16, 8);
    let fix_d = [(1, 0x1000), (2, 0x3000), (3, 0x4000)];
    let sec_only = relro_img(&[rx, rw_big, STK_RW, rel], vec![got(0x3000), dyn_s(0x4000)], &fix_d);
    fail(&sec_only, "RELRO_DYNAMIC_UNCOVERED", "PT_DYNAMIC / .dynamic is not covered");
    let dyn_blob = sec(".dyn_blob", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 0x4000, encode_dyn(&[]));
    let ph_only = relro_img(&[rx, rw_big, STK_RW, rel, d_out], vec![got(0x3000), dyn_blob], &fix_d);
    let ph_rep = run_audit(&ph_only, &xobj, false, &req);
    assert!(
        !ph_rep.findings.iter().any(|f| f.code == "DYNAMIC_TABLE_INVALID"),
        "{:?}",
        ph_rep.findings
    );
    assert_eq!(ph_rep.relro.covers_dynamic, Some(false));
    assert_finding(
        &ph_rep,
        "RELRO_DYNAMIC_UNCOVERED",
        None,
        "PT_DYNAMIC / .dynamic is not covered",
    );
}

#[test]
fn dynamic_relocs_and_loader_writes_overlap_edges() {
    let rodata = b"ANNEAL_RODATA_V1";
    let obj_text = [0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    let mut l_text = obj_text;
    l_text[3..7].copy_from_slice(&((0x2000i64 - 4 - 0x1003) as i32).to_le_bytes());

    let k_sym = |sh, va| ("k_table", STB_GLOBAL, STT_OBJECT, 0, sh, va, 16);
    let o_syms = [fn_sym("foo", STB_GLOBAL, 0, 8), k_sym(2, 0)];
    let o_rela =
        (".rela.text", SHT_RELA, 0, 0, 4, 1, 24, encode_rela(&[(3, 2, R_X86_64_PC32, -4)]));
    let o_ro = sec(".rodata", SHT_PROGBITS, SHF_ALLOC, 0, rodata.to_vec());
    let o_secs = vec![text_sec(0, &obj_text), o_ro, o_rela];
    let obj = build_elf(ET_REL, EM_X86_64, &[], o_secs, &[], &o_syms, &[]);

    let cfg = AuditConfig { require_relro: true, ..AuditConfig::default() };
    let rx = load_phdr(PF_R | PF_X, 0x1000, 0x1000, 8, 8, 0x1000);
    let ro = load_phdr(PF_R, 0x2000, 0x2000, 0x200, 0x200, 0x1000);
    let rw = load_phdr(PF_R | PF_W, 0x3000, 0x3000, 0x200, 0x1000, 0x1000);
    let rel = relro_phdr(0x3000, 0x3000, 0x200, 0x1000);
    let ls = [fn_sym("foo", STB_GLOBAL, 0x1000, 8), k_sym(2, 0x2000)];
    let fix = [(1, 0x1000), (2, 0x2000), (3, 0x2100), (4, 0x3000), (5, 0x3100)];
    let build_dyn = |dyn_e: &[(i64, u64)], rela_e: &[(u64, u32, u32, i64)]| {
        let dyn_b = encode_dyn(dyn_e);
        let d_len = dyn_b.len() as u64;
        let d_ph = (PT_DYNAMIC, PF_R | PF_W, 0x3100, 0x3100, d_len, d_len, 8);
        let secs = vec![
            text_sec(0x1000, &l_text),
            sec(".rodata", SHT_PROGBITS, SHF_ALLOC, 0x2000, rodata.to_vec()),
            (".rela.dyn", SHT_RELA, SHF_ALLOC, 0x2100, 6, 0, 24, encode_rela(rela_e)),
            sec(".got", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 0x3000, vec![0; 8]),
            sec(".dynamic", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 0x3100, dyn_b),
        ];
        build_elf(ET_DYN, EM_X86_64, &[rx, ro, rw, d_ph, STK_RW, rel], secs, &fix, &ls, &[])
    };

    let ok_rep = run_audit(&build_dyn(&[], &[]), &obj, false, &cfg);
    assert!(ok_rep.passed() && ok_rep.rodata_checks.len() == 1);

    let dt_rela = [(DT_RELA, 0x2100), (DT_RELASZ, 24), (DT_RELAENT, 24)];
    let dc = "DYNAMIC_RELOC_MUTATES_VERIFIED";
    let chk = |img: &[u8], s, sub| assert_finding(&run_audit(img, &obj, false, &cfg), dc, s, sub);
    chk(
        &build_dyn(&dt_rela, &[(0x2000, 0, R_X86_64_RELATIVE, 0)]),
        Some("foo"),
        "verified .rodata",
    );
    chk(&build_dyn(&dt_rela, &[(0x3100, 0, R_X86_64_RELATIVE, 0)]), None, "overlaps PT_DYNAMIC");
    chk(&build_dyn(&[(DT_PLTGOT, 0x1000)], &[]), Some("foo"), "overlaps verified .text");
    chk(&build_dyn(&[(DT_PLTGOT, 0x2000)], &[]), Some("foo"), "DT_PLTGOT[0..3]");
    chk(&build_dyn(&[(DT_TLSDESC_GOT, 0x3108)], &[]), None, "DT_TLSDESC_GOT");
}

#[test]
fn dynsym_visibility_binding_ifunc_and_va_overflow_edges() {
    let def = AuditConfig::default();
    let phs = [load_phdr(PF_R | PF_X, 0x1000, 0x1000, 4, 4, 0x1000), STK_RW];
    let mk_o = |oth| obj_elf(EM_X86_64, &X86_RET4, &[("foo", STB_GLOBAL, STT_FUNC, oth, 1, 0, 4)]);
    let (o_glob, o_hid, o_int) = (mk_o(0), mk_o(STV_HIDDEN), mk_o(STV_INTERNAL));
    let chk = |ls: &[SymTuple<'_>], ds: &[SymTuple<'_>], obj: &[u8], code, sub| {
        let secs = vec![text_sec(0x1000, &X86_RET4)];
        let img = build_elf(ET_DYN, EM_X86_64, &phs, secs, &[(1, 0x1000)], ls, ds);
        assert_finding(&run_audit(&img, obj, false, &def), code, Some("foo"), sub);
    };
    let s = |b, t, va| ("foo", b, t, 0, 1, va, 4);
    let (loc_s, glob_s) = ([s(STB_LOCAL, STT_FUNC, 0x1000)], [s(STB_GLOBAL, STT_FUNC, 0x1000)]);
    let (ifu, mis) = ("SYMBOL_IFUNC_FORBIDDEN", "DYNSYM_MISMATCH");
    let diag = "disagrees with audited .symtab";

    chk(&[s(STB_GLOBAL, STT_GNU_IFUNC, 0x1000)], &[], &o_glob, ifu, "is STT_GNU_IFUNC");
    let hid_if = [s(STB_GLOBAL, STT_GNU_IFUNC, 0x2000)];
    chk(&loc_s, &hid_if, &o_hid, ifu, "hidden/internal symbol");
    chk(&loc_s, &[s(STB_GLOBAL, STT_FUNC, 0x2000)], &o_int, mis, "must not appear in .dynsym");
    let dup_d = [s(STB_GLOBAL, STT_FUNC, 0x1000), s(STB_GLOBAL, STT_FUNC, 0x1000)];
    chk(&glob_s, &dup_d, &o_glob, mis, "2 duplicate entries");
    chk(&glob_s, &[s(STB_GLOBAL, STT_GNU_IFUNC, 0x1000)], &o_glob, ifu, "dynamic symbol");
    chk(&glob_s, &[s(STB_LOCAL, STT_FUNC, 0x1000)], &o_glob, mis, diag);
    chk(&glob_s, &[s(STB_GLOBAL, STT_FUNC, 0x1004)], &o_glob, mis, diag);
    chk(&glob_s, &[("foo", STB_GLOBAL, STT_FUNC, 0, 0, 0x1000, 4)], &o_glob, mis, diag);
    chk(&glob_s, &[("foo", STB_GLOBAL, STT_FUNC, 0, 1, 0x1000, 8)], &o_glob, mis, diag);
    chk(&[s(STB_GLOBAL, STT_FUNC, u64::MAX - 2)], &[], &o_glob, "SYMBOL_NOT_RX", "overflows u64");
}

#[test]
fn icf_mapping_symbols_zero_size_rx_and_syscall_edges() {
    let (def, rx_fl) = (AuditConfig::default(), PF_R | PF_X);
    let mk = |arch: u16, flags: u32, code: &[u8], ls: &[SymTuple<'_>], ds: &[SymTuple<'_>]| {
        let (va, sz) = (if arch == EM_AARCH64 { 0x1_0000 } else { 0x1000 }, code.len() as u64);
        let phs = [load_phdr(flags, va, va, sz, sz, va), STK_RW];
        build_elf(ET_DYN, arch, &phs, vec![text_sec(va, code)], &[(1, va as usize)], ls, ds)
    };
    let chk = |img: &[u8], obj: &[u8], c, s| {
        assert_finding(&run_audit(img, obj, false, &def), c, Some("foo"), s);
    };
    let (f_x, f_a) = (fn_sym("foo", STB_GLOBAL, 0x1000, 4), fn_sym("foo", STB_GLOBAL, 0x1_0000, 4));
    let (aobj, xobj) = (foo_obj(EM_AARCH64), foo_obj(EM_X86_64));

    // AArch64 mapping symbols `$x`/`$d`/`$x.0` exempt; aliases rejected.
    let m = |n| (n, STB_LOCAL, STT_NOTYPE, 0, 1, 0x1_0000, 0);
    let map_ok = mk(EM_AARCH64, rx_fl, &ARM_RET4, &[f_a, m("$x"), m("$d"), m("$x.0")], &[]);
    assert!(run_audit(&map_ok, &aobj, false, &def).passed());

    let xobj_loc = obj_elf(EM_X86_64, &X86_RET4, &[fn_sym("foo", STB_LOCAL, 0, 4)]);
    let loc_s = [fn_sym("foo", STB_LOCAL, 0x1000, 4)];
    chk(&mk(EM_X86_64, rx_fl, &X86_RET4, &loc_s, &loc_s), &xobj_loc, "ICF_ALIASING", "overlaps");
    chk(&mk(EM_X86_64, rx_fl, &X86_RET4, &[f_x, loc_s[0]], &[]), &xobj, "ICF_ALIASING", "overlaps");

    let mark = ("mark", STB_LOCAL, STT_NOTYPE, 0, 1, 0x1002, 0);
    chk(&mk(EM_X86_64, rx_fl, &X86_RET4, &[f_x, mark], &[]), &xobj, "ICF_ALIASING", "size=0");

    // Non-RX segment flags (`PF_R` only, and `PF_R | PF_W | PF_X`).
    for bad in [PF_R, PF_R | PF_W | PF_X] {
        let img = mk(EM_X86_64, bad, &X86_RET4, &[f_x], &[]);
        chk(&img, &xobj, "SYMBOL_NOT_RX", "with non-RX flags");
    }

    // Forbidden syscalls: x86 `int 0x80` (`cd 80`) and AArch64 `svc`.
    let chk_sys = |arch, bytes: &[u8], f_s, sub| {
        let o = obj_elf(arch, bytes, &[fn_sym("foo", STB_GLOBAL, 0, 4)]);
        let l = mk(arch, rx_fl, bytes, &[f_s], &[]);
        chk(&l, &o, "FORBIDDEN_SYSCALL_INSN", sub);
        assert!(run_audit(&l, &o, true, &def).passed());
    };
    chk_sys(EM_X86_64, &[0xcd, 0x80, 0xc3, 0x90], f_x, "int 0x80 (cd 80)");
    chk_sys(EM_AARCH64, &0xd400_0001u32.to_le_bytes(), f_a, "AArch64 svc (0xd4000001)");
}
