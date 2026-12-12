// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_postlink`: x86 prefixes and opcodes, `DT_HASH`
//! `nchain` bounds, `PT_DYNAMIC`/`.dynamic` RELRO coverage, x86 PLT tail and
//! local `.dynsym` checks, hidden `.rodata` ICF aliasing, and AArch64 unpaired
//! `ADD_ABS_LO12_NC` `.rodata` fallback resolution.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        Elf64, EM_AARCH64, EM_X86_64, ET_DYN, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_RELRO,
        PT_GNU_STACK, PT_LOAD, R_AARCH64_ADD_ABS_LO12_NC, R_X86_64_GLOB_DAT, R_X86_64_PC32,
        R_X86_64_PLT32, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHN_UNDEF, SHT_DYNSYM, SHT_PROGBITS,
        SHT_RELA, SHT_STRTAB, SHT_SYMTAB, STB_LOCAL, STT_FUNC, STT_SECTION, STV_HIDDEN,
    },
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const STB_GLOBAL: u8 = 1;
const STT_OBJECT: u8 = 1;

type Sym = (&'static str, u8, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);

fn p32(out: &mut Vec<u8>, words: &[u32]) {
    words.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn p64(out: &mut Vec<u8>, words: &[u64]) {
    words.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn sym_g(name: &'static str, kind: u8, vis: u8, shndx: u16, va: u64, sz: u64) -> Sym {
    (name, STB_GLOBAL, kind, vis, shndx, va, sz)
}

fn symtab(syms: &[Sym]) -> [Vec<u8>; 2] {
    let mut strs = vec![0u8];
    let mut tab = vec![0u8; 24];
    for &(name, bind, kind, other, shndx, va, sz) in syms {
        let off = if name.is_empty() { 0 } else { strs.len() as u32 };
        if !name.is_empty() {
            strs.extend(name.as_bytes().iter().copied().chain(std::iter::once(0)));
        }
        p32(&mut tab, &[off]);
        tab.extend_from_slice(&[(bind << 4) | (kind & 0x0f), other]);
        tab.extend_from_slice(&shndx.to_le_bytes());
        p64(&mut tab, &[va, sz]);
    }
    [tab, strs]
}

fn rela(rows: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(rows.len() * 24);
    for &(off, sym, rtype, add) in rows {
        p64(&mut out, &[off, (u64::from(sym) << 32) | u64::from(rtype), add as u64]);
    }
    out
}

fn build_elf(
    em: (u16, u16),
    phs: &[Phdr],
    text: Vec<u8>,
    syms: &[Sym],
    ex: Vec<Sec>,
    fix: &[(usize, u64)],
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
        let off = off as usize;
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

fn mf(names: &[(&str, bool)]) -> Manifest {
    let symbols = names
        .iter()
        .map(|&(name, allow_syscalls)| ManifestSymbol {
            name: name.to_owned(),
            object: None,
            allow_syscalls,
        })
        .collect();
    Manifest { schema_version: SCHEMA_VERSION, symbols }
}

fn p32_vec(words: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(words.len() * 4);
    p32(&mut out, words);
    out
}

fn run_audit(linked: &[u8], obj: &[u8], names: &[(&str, bool)], cfg: &AuditConfig) -> AuditReport {
    let ins = [ObjectInput { label: "u.o".to_owned(), bytes: obj }];
    audit_elf(linked, &ins, &mf(names), cfg).expect("audit_elf ok")
}

fn run_x86_with_plt32_tail(prefix: &[u8], allow_syscalls: bool) -> AuditReport {
    let call_off = prefix.len();
    let f_len = (call_off + 6) as u64;
    let mut o_text = prefix.to_vec();
    o_text.extend_from_slice(&[0xe8, 0, 0, 0, 0, 0xc3, 0xc3]);
    let mut l_text = o_text.clone();
    // `callee` sits immediately after `f` at offset `f_len`, so `rel32 = 1`.
    l_text[call_off + 1..call_off + 5].copy_from_slice(&1i32.to_le_bytes());

    let o_syms = [sym_g("f", STT_FUNC, 0, 1, 0, f_len), sym_g("callee", STT_FUNC, 0, 1, f_len, 1)];
    let rel_b = rela(&[(call_off as u64 + 1, 2, R_X86_64_PLT32, -4)]);
    let rels = vec![(".rela.text", SHT_RELA, 0, 0, 2, 1, 24, rel_b)];
    let obj = build_elf((ET_REL, EM_X86_64), &[], o_text, &o_syms, rels, &[]);
    let l_syms = [
        sym_g("f", STT_FUNC, 0, 1, 0x1000, f_len),
        sym_g("callee", STT_FUNC, 0, 1, 0x1000 + f_len, 1),
    ];
    let phs = [
        (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 0x60, 0x60, 0x1000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let linked = build_elf((ET_DYN, EM_X86_64), &phs, l_text, &l_syms, vec![], &[(1, 0x1000)]);
    let cfg = AuditConfig { require_relro: false, ..AuditConfig::default() };
    run_audit(&linked, &obj, &[("f", allow_syscalls)], &cfg)
}

#[test]
fn x86_prefixes_opcodes_and_invalid_three_byte_vex() {
    let valid_seqs: [&[u8]; 9] = [
        &[0x26, 0x90],
        &[0x36, 0x90],
        &[0x9e, 0x9f],
        &[0xa6, 0xa7],
        &[0xae, 0xaf],
        &[0x7f, 0x00],
        &[0x0f, 0xa0, 0x0f, 0xa1, 0x0f, 0xa8, 0x0f, 0xa9],
        &[0x0f, 0xb6, 0xc0, 0x0f, 0xb7, 0xc0],
        &[0x0f, 0xac, 0xd8, 0x04],
    ];
    for seq in valid_seqs {
        let rep = run_x86_with_plt32_tail(seq, false);
        assert!(rep.passed(), "expected opcode {seq:02x?} pass; got {:#?}", rep.findings);
    }
    // `sysenter` (`0f 34`) before a call decodes cleanly when syscalls allowed.
    let rep_sys = run_x86_with_plt32_tail(&[0x90, 0x0f, 0x34], true);
    assert!(rep_sys.passed(), "expected allowed sysenter pass; got {:#?}", rep_sys.findings);
    // 3-byte VEX `0xc4` map_select=1 + ModRM passes; map_select=0 fails.
    let rep_vex_ok = run_x86_with_plt32_tail(&[0xc4, 0x01, 0x00, 0x90, 0xc0], false);
    assert!(rep_vex_ok.passed(), "expected VEX map 1 pass; got {:#?}", rep_vex_ok.findings);
    let rep_vex = run_x86_with_plt32_tail(&[0xc4, 0x00, 0x00, 0x90, 0xc0], false);
    assert!(!rep_vex.passed() && rep_vex.findings.iter().any(|f| f.code == "X86_DISP32_MISMATCH"));
}

#[test]
fn elf64_parse_dt_hash_nchain_bounds() {
    let build_hash_elf = |nchain: u32| -> Vec<u8> {
        let [dsym, dstr] = symtab(&[sym_g("g", STT_FUNC, 0, 1, 0x1000, 1)]);
        let mut hash = p32_vec(&[1, nchain, 1]);
        hash.extend(std::iter::repeat_n(0u32, nchain as usize).flat_map(u32::to_le_bytes));
        let mut dynb = Vec::new();
        p64(&mut dynb, &[4, 0x2200, 5, 0x2160, 6, 0x2100, 10, dstr.len() as u64, 11, 24, 0, 0]);
        let phs = [
            (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 0x10, 0x10, 0x1000),
            (PT_LOAD, PF_R, 0x2000, 0x2000, 0x300, 0x300, 0x1000),
            (PT_DYNAMIC, PF_R, 0x2240, 0x2240, dynb.len() as u64, dynb.len() as u64, 8),
        ];
        let lx = vec![
            (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2100, 5, 1, 24, dsym),
            (".dynstr", SHT_STRTAB, SHF_ALLOC, 0x2160, 0, 0, 0, dstr),
            (".hash", SHT_PROGBITS, SHF_ALLOC, 0x2200, 0, 0, 4, hash),
            (".dynamic", SHT_PROGBITS, SHF_ALLOC, 0x2240, 0, 0, 8, dynb),
        ];
        let fix = [(1, 0x1000), (4, 0x2100), (5, 0x2160), (6, 0x2200), (7, 0x2240)];
        let l_syms = [sym_g("f", STT_FUNC, 0, 1, 0x1000, 1)];
        build_elf((ET_DYN, EM_X86_64), &phs, vec![0xc3], &l_syms, lx, &fix)
    };
    assert!(Elf64::parse(&build_hash_elf(2)).unwrap().parse_dynamic_info().is_ok());
    let err = Elf64::parse(&build_hash_elf(1)).unwrap().parse_dynamic_info().unwrap_err();
    assert!(err.contains("nchain"), "expected nchain diagnostic, got: {err}");
}

fn build_dyn_got_elf(
    code: Vec<u8>,
    lsyms: &[Sym],
    plt: Option<Vec<u8>>,
    dsym_bind: u8,
    dyn_shdr_va: u64,
) -> Vec<u8> {
    let [dsym, dstr] = symtab(&[("ext_fn", dsym_bind, STT_FUNC, 0, SHN_UNDEF as u16, 0, 0)]);
    let rdyn = rela(&[(0x3080, 1, R_X86_64_GLOB_DAT, 0)]);
    let mut dynb = Vec::new();
    p64(&mut dynb, &[5, 0x2160, 6, 0x2100, 10, dstr.len() as u64, 11, 24]);
    p64(&mut dynb, &[7, 0x2200, 8, rdyn.len() as u64, 9, 24, 0, 0]);
    let dyn_len = dynb.len() as u64;
    let fsz2 = if dyn_shdr_va == 0x3000 { 0x90 } else { 0x1080 };
    let phs = [
        (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 0x40, 0x40, 0x1000),
        (PT_LOAD, PF_R, 0x2000, 0x2000, 0x300, 0x300, 0x1000),
        (PT_LOAD, PF_R | PF_W, 0x3000, 0x3000, fsz2, 0x1100, 0x1000),
        (PT_GNU_RELRO, PF_R, 0x3000, 0x3000, 0x1000, 0x1000, 1),
        (PT_DYNAMIC, PF_R | PF_W, 0x3000, 0x3000, dyn_len, dyn_len, 8),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let mut lx = vec![
        (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2100, 5, 1, 24, dsym),
        (".dynstr", SHT_STRTAB, SHF_ALLOC, 0x2160, 0, 0, 0, dstr),
        (".rela.dyn", SHT_RELA, SHF_ALLOC, 0x2200, 4, 0, 24, rdyn),
        (".got", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, 0x3080, 0, 0, 8, vec![0; 8]),
        (".dynamic", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, dyn_shdr_va, 0, 0, 8, dynb.clone()),
    ];
    let mut fix =
        vec![(1, 0x1000), (4, 0x2100), (5, 0x2160), (6, 0x2200), (7, 0x3080), (8, dyn_shdr_va)];
    if let Some(p) = plt {
        fix.push((9, 0x1020));
        lx.push((".plt", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0x1020, 0, 0, 16, p));
    }
    let mut linked = build_elf((ET_DYN, EM_X86_64), &phs, code, lsyms, lx, &fix);
    if dyn_shdr_va != 0x3000 {
        linked[0x3000..0x3000 + dynb.len()].copy_from_slice(&dynb);
    }
    linked
}

#[test]
fn relro_pt_dynamic_inside_but_dynamic_section_outside_fails() {
    let code = [0xc3u8; 8];
    let o_syms = [sym_g("f", STT_FUNC, 0, 1, 0, 8)];
    let obj = build_elf((ET_REL, EM_X86_64), &[], code.to_vec(), &o_syms, vec![], &[]);
    let l_syms = [sym_g("f", STT_FUNC, 0, 1, 0x1000, 8)];
    // PT_DYNAMIC sits at 0x3000 (covered), `.dynamic` at 0x4000 (outside).
    let linked = build_dyn_got_elf(code.to_vec(), &l_syms, None, STB_GLOBAL, 0x4000);
    let relro_cfg = AuditConfig { require_relro: true, ..AuditConfig::default() };
    let rep = run_audit(&linked, &obj, &[("f", false)], &relro_cfg);
    assert_eq!(rep.relro.covers_dynamic, Some(false));
    assert!(rep.findings.iter().any(|f| f.code == "RELRO_DYNAMIC_UNCOVERED"));
    assert!(!rep.findings.iter().any(|f| f.code == "DYNAMIC_TABLE_INVALID"));
}

#[test]
fn x86_plt_stub_tail_opcode_and_dynsym_local_bind_edges() {
    let mut o_text = vec![0xe8u8, 0x00, 0x00, 0x00, 0x00, 0xc3];
    o_text.resize(0x20, 0xc3);
    let os = [sym_g("ext_fn", STT_FUNC, 0, 0, 0, 0), sym_g("caller", STT_FUNC, 0, 1, 0, 6)];
    let ox = vec![(".rela.text", SHT_RELA, 0, 0, 2, 1, 24, rela(&[(1, 1, R_X86_64_PLT32, -4)]))];
    let obj = build_elf((ET_REL, EM_X86_64), &[], o_text.clone(), &os, ox, &[]);

    let run_plt = |jmp_op2: u8, dsym_bind: u8| -> AuditReport {
        let mut l_text = o_text.clone();
        l_text[1..5].copy_from_slice(&0x1bi32.to_le_bytes());
        let mut plt = vec![0xffu8, jmp_op2, 0, 0, 0, 0];
        plt[2..6].copy_from_slice(&(0x3080i32 - 0x1026).to_le_bytes());
        let ls = [sym_g("caller", STT_FUNC, 0, 1, 0x1000, 6)];
        let linked = build_dyn_got_elf(l_text, &ls, Some(plt), dsym_bind, 0x3000);
        run_audit(&linked, &obj, &[("caller", false)], &AuditConfig::default())
    };

    let rep_ok = run_plt(0x25, STB_GLOBAL);
    assert!(rep_ok.passed(), "expected valid PLT pass; got {:#?}", rep_ok.findings);
    let rep_call = run_plt(0x15, STB_GLOBAL);
    assert!(
        !rep_call.passed() && rep_call.findings.iter().any(|f| f.code == "X86_DISP32_MISMATCH")
    );
    let rep_loc = run_plt(0x25, STB_LOCAL);
    assert!(!rep_loc.passed() && rep_loc.findings.iter().any(|f| f.code == "X86_DISP32_MISMATCH"));
}

#[test]
fn hidden_rodata_dynsym_icf_and_aarch64_unpaired_lo12_edges() {
    let lea_obj = [0x48u8, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    let mut lea_lnk = lea_obj;
    lea_lnk[3..7].copy_from_slice(&0x0ff9i32.to_le_bytes());
    let ro = vec![1u8, 2, 3, 4, 5, 6, 7, 8];
    let o_syms = [
        ("", STB_LOCAL, STT_SECTION, 0, 4, 0, 0),
        sym_g("ro_hid", STT_OBJECT, STV_HIDDEN, 4, 0, 8),
        sym_g("fn_r", STT_FUNC, 0, 1, 0, 8),
    ];
    let o_ex = vec![
        (".rodata", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 1, ro.clone()),
        (".rela.text", SHT_RELA, 0, 0, 2, 1, 24, rela(&[(3, 1, R_X86_64_PC32, -4)])),
    ];
    let obj_ro = build_elf((ET_REL, EM_X86_64), &[], lea_obj.to_vec(), &o_syms, o_ex, &[]);
    let [dsym, dstr] = symtab(&[sym_g("ro_hid", STT_OBJECT, 0, 4, 0x2000, 8)]);
    let l_syms = [
        ("ro_hid", STB_LOCAL, STT_OBJECT, 0, 4, 0x2000, 8),
        sym_g("fn_r", STT_FUNC, 0, 1, 0x1000, 8),
    ];
    let l_phs = [
        (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 0x10, 0x10, 0x1000),
        (PT_LOAD, PF_R, 0x2000, 0x2000, 0x200, 0x200, 0x1000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let l_ex = vec![
        (".rodata", SHT_PROGBITS, SHF_ALLOC, 0x2000, 0, 0, 1, ro.clone()),
        (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2100, 6, 1, 24, dsym),
        (".dynstr", SHT_STRTAB, SHF_ALLOC, 0x2160, 0, 0, 0, dstr),
    ];
    let l_fix = [(1, 0x1000), (4, 0x2000), (5, 0x2100), (6, 0x2160)];
    let lnk_ro = build_elf((ET_DYN, EM_X86_64), &l_phs, lea_lnk.to_vec(), &l_syms, l_ex, &l_fix);
    let cfg = AuditConfig { require_relro: false, ..AuditConfig::default() };
    let rep_icf = run_audit(&lnk_ro, &obj_ro, &[("fn_r", false)], &cfg);
    assert!(rep_icf.findings.iter().any(|f| f.code == "DYNSYM_MISMATCH"));
    assert!(rep_icf.findings.iter().any(|f| f.code == "ICF_ALIASING"), "{:#?}", rep_icf.findings);

    // AArch64 unpaired `ADD_ABS_LO12_NC` to global `.rodata` uses VA fallback.
    let a_os = [sym_g("g_ro", STT_OBJECT, 0, 4, 4, 4), sym_g("fn_a", STT_FUNC, 0, 1, 0, 8)];
    let a_rel = rela(&[(0, 1, R_AARCH64_ADD_ABS_LO12_NC, 0)]);
    let a_ox = vec![
        (".rodata", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 4, ro.clone()),
        (".rela.text", SHT_RELA, 0, 0, 2, 1, 24, a_rel),
    ];
    let a_code = p32_vec(&[0x9100_0000, 0xd65f_03c0]);
    let obj_a = build_elf((ET_REL, EM_AARCH64), &[], a_code, &a_os, a_ox, &[]);
    let a_ls =
        [sym_g("g_ro", STT_OBJECT, 0, 4, 0x2_0004, 4), sym_g("fn_a", STT_FUNC, 0, 1, 0x1_0000, 8)];
    let a_phs = [
        (PT_LOAD, PF_R | PF_X, 0x1_0000, 0x1_0000, 0x10, 0x10, 0x1_0000),
        (PT_LOAD, PF_R, 0x2_0000, 0x2_0000, 0x40, 0x40, 0x1_0000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let a_lx = vec![(".rodata", SHT_PROGBITS, SHF_ALLOC, 0x2_0000, 0, 0, 4, ro)];
    let l_code = p32_vec(&[0x9100_1000, 0xd65f_03c0]);
    let lnk_a = build_elf(
        (ET_DYN, EM_AARCH64),
        &a_phs,
        l_code,
        &a_ls,
        a_lx,
        &[(1, 0x1_0000), (4, 0x2_0000)],
    );
    let rep_a = run_audit(&lnk_a, &obj_a, &[("fn_a", false)], &cfg);
    assert!(rep_a.passed(), "expected unpaired ADD_ABS_LO12_NC pass; got {:#?}", rep_a.findings);
}
