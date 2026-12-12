// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use anneal_postlink::{
    audit::{audit_elf, AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput},
    elf::{
        EM_X86_64, ET_DYN, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_STACK, PT_LOAD,
        R_X86_64_GOTTPOFF, R_X86_64_PC32, R_X86_64_PLT32, R_X86_64_RELATIVE, SHF_ALLOC,
        SHF_EXECINSTR, SHF_WRITE, SHT_DYNSYM, SHT_PROGBITS, SHT_REL, SHT_RELA, SHT_STRTAB,
        SHT_SYMTAB, STB_LOCAL, STT_FUNC, STT_GNU_IFUNC, STV_HIDDEN,
    },
    SCHEMA_VERSION,
};

const STB_GLOBAL: u8 = 1;
const SHT_DYNAMIC: u32 = 6;
const STT_OBJECT: u8 = 1;
const DT_NULL: i64 = 0;
const DT_STRTAB: i64 = 5;
const DT_SYMTAB: i64 = 6;
const DT_RELA: i64 = 7;
const DT_RELASZ: i64 = 8;
const DT_RELAENT: i64 = 9;
const DT_STRSZ: i64 = 10;
const DT_SYMENT: i64 = 11;
const DT_FLAGS: i64 = 30;
const DF_TEXTREL: u64 = 0x4;
const R_X86_64_64: u32 = 1;

struct Sec(&'static str, u32, u64, u64, Option<usize>, u32, Vec<u8>);

fn s_text(va: u64, off: Option<usize>, data: &[u8]) -> Sec {
    Sec(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, va, off, 0, data.to_vec())
}

fn s_ro(name: &'static str, va: u64, off: Option<usize>, data: &[u8]) -> Sec {
    Sec(name, SHT_PROGBITS, SHF_ALLOC, va, off, 0, data.to_vec())
}

fn s_str(name: &'static str, va: u64, off: Option<usize>, data: &[u8]) -> Sec {
    Sec(name, SHT_STRTAB, if va > 0 { SHF_ALLOC } else { 0 }, va, off, 0, data.to_vec())
}

fn sym_sec(info: u32, syms: &[(u32, u8, u8, u8, u16, u64, u64)]) -> Sec {
    let mut out = vec![0u8; 24];
    for &(name_off, bind, sym_type, other, shndx, val, sz) in syms {
        out.extend_from_slice(&name_off.to_le_bytes());
        out.extend_from_slice(&[(bind << 4) | (sym_type & 0x0f), other]);
        out.extend_from_slice(&shndx.to_le_bytes());
        out.extend_from_slice(&val.to_le_bytes());
        out.extend_from_slice(&sz.to_le_bytes());
    }
    Sec(".symtab", SHT_SYMTAB, 0, 0, None, info, out)
}

fn fn_sym(name_off: u32, shndx: u16, val: u64, sz: u64) -> (u32, u8, u8, u8, u16, u64, u64) {
    (name_off, STB_GLOBAL, STT_FUNC, 0, shndx, val, sz)
}

fn rela_bytes(entries: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(entries.len() * 24);
    for &(offset, sym_idx, rel_type, addend) in entries {
        out.extend_from_slice(&offset.to_le_bytes());
        out.extend_from_slice(&(((sym_idx as u64) << 32) | (rel_type as u64)).to_le_bytes());
        out.extend_from_slice(&addend.to_le_bytes());
    }
    out
}

fn phdr(kind: u32, flags: u32, off: u64, va: u64, size: u64) -> [u8; 56] {
    let align = match kind {
        PT_LOAD => 0x1000,
        PT_GNU_STACK => 16,
        _ => 8,
    };
    let mut out = [0u8; 56];
    out[0..4].copy_from_slice(&kind.to_le_bytes());
    out[4..8].copy_from_slice(&flags.to_le_bytes());
    for (idx, qw) in [off, va, va, size, size, align].iter().enumerate() {
        out[8 + idx * 8..16 + idx * 8].copy_from_slice(&qw.to_le_bytes());
    }
    out
}

fn load_ph(flags: u32, va: u64, sz: u64) -> [u8; 56] {
    phdr(PT_LOAD, flags, va, va, sz)
}

fn build_elf(e_type: u16, phdrs: &[[u8; 56]], mut secs: Vec<Sec>) -> Vec<u8> {
    let (mut shstr, mut names) = (vec![0u8], Vec::with_capacity(secs.len() + 1));
    for item in &secs {
        names.push(shstr.len() as u32);
        shstr.extend_from_slice(item.0.as_bytes());
        shstr.push(0);
    }
    names.push(shstr.len() as u32);
    shstr.extend_from_slice(b".shstrtab\0");
    secs.push(s_str(".shstrtab", 0, None, &shstr));
    let find_sec = |name: &str| secs.iter().position(|s| s.0 == name).map_or(0, |i| i as u32 + 1);
    let (str_i, dynstr_i, sym_i) = (find_sec(".strtab"), find_sec(".dynstr"), find_sec(".symtab"));
    let (phoff, phent) = if phdrs.is_empty() { (0u64, 0u16) } else { (64u64, 56u16) };
    let mut buf = vec![0u8; 64];
    for raw in phdrs {
        buf.extend_from_slice(raw);
    }
    let mut offs = vec![0u64; secs.len()];
    for (idx, item) in secs.iter().enumerate() {
        let off = item.4.unwrap_or_else(|| {
            buf.resize((buf.len() + 7) & !7, 0);
            buf.len()
        });
        buf.resize(buf.len().max(off + item.6.len()), 0);
        buf[off..off + item.6.len()].copy_from_slice(&item.6);
        offs[idx] = off as u64;
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (idx, item) in secs.iter().enumerate() {
        let (link, ent) = match item.1 {
            SHT_SYMTAB => (str_i, 24),
            SHT_DYNSYM => (dynstr_i, 24),
            SHT_RELA => (sym_i, 24),
            SHT_REL => (sym_i, 16),
            SHT_DYNAMIC => (dynstr_i, 16),
            _ => (0, 0),
        };
        let link_info = ((item.5 as u64) << 32) | (link as u64);
        for word in [names[idx], item.1] {
            buf.extend_from_slice(&word.to_le_bytes());
        }
        for qw in [item.2, item.3, offs[idx], item.6.len() as u64, link_info, 8, ent] {
            buf.extend_from_slice(&qw.to_le_bytes());
        }
    }
    buf[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    for (idx, val) in [e_type, EM_X86_64, 1, 0].iter().enumerate() {
        buf[16 + idx * 2..18 + idx * 2].copy_from_slice(&val.to_le_bytes());
    }
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    for (idx, val) in [0x1000u64, phoff, shoff].iter().enumerate() {
        buf[24 + idx * 8..32 + idx * 8].copy_from_slice(&val.to_le_bytes());
    }
    let words = [64u16, phent, phdrs.len() as u16, 64, (secs.len() + 1) as u16, secs.len() as u16];
    for (idx, val) in words.iter().enumerate() {
        buf[52 + idx * 2..54 + idx * 2].copy_from_slice(&val.to_le_bytes());
    }
    buf
}

fn manifest_for(names: &[&str], object: Option<&str>) -> Manifest {
    let syms = names.iter().map(|name| ManifestSymbol {
        name: (*name).to_owned(),
        object: object.map(str::to_owned),
        allow_syscalls: false,
    });
    Manifest { schema_version: SCHEMA_VERSION, symbols: syms.collect() }
}

fn audit_one(linked: &[u8], obj: &[u8], sym_name: &str) -> AuditReport {
    let inputs = [ObjectInput { label: "unit.o".into(), bytes: obj }];
    audit_elf(linked, &inputs, &manifest_for(&[sym_name], Some("unit.o")), &AuditConfig::default())
        .unwrap()
}

fn assert_finding(report: &AuditReport, code: &str, needle: &str) {
    assert!(!report.passed(), "expected {code}");
    assert!(
        report.findings.iter().any(|f| f.code == code && f.message.contains(needle)),
        "missing {code}/{needle} in {:?}",
        report.findings
    );
    let bad_extra = report.findings.iter().find(|f| {
        f.code.starts_with("LOAD_SEGMENT_")
            || f.code.starts_with("RELRO_")
            || matches!(
                f.code.as_str(),
                "MANIFEST_INVALID" | "WX_VIOLATION" | "GNU_STACK_MISSING" | "DYNAMIC_TABLE_INVALID"
            )
    });
    assert!(bad_extra.is_none(), "unexpected structural finding for {code}: {:?}", bad_extra);
}

fn check_fail(linked: &[u8], obj: &[u8], code: &str, needle: &str) {
    assert_finding(&audit_one(linked, obj, "target_fn"), code, needle);
}

fn dyn_elf(code: &[u8], ro_secs: Vec<Sec>, tags: &[(i64, u64)], sym_other: u8) -> Vec<u8> {
    let mut dyns = Vec::with_capacity(tags.len() * 16);
    for &(tag, val) in tags {
        dyns.extend_from_slice(&tag.to_le_bytes());
        dyns.extend_from_slice(&val.to_le_bytes());
    }
    let dyn_len = dyns.len() as u64;
    let mut secs = vec![s_text(0x1000, Some(0x1000), code)];
    secs.extend(ro_secs);
    secs.extend([
        Sec(".dynamic", SHT_DYNAMIC, SHF_ALLOC | SHF_WRITE, 0x3000, Some(0x3000), 0, dyns),
        sym_sec(1, &[(1, STB_GLOBAL, STT_FUNC, sym_other, 1, 0x1000, code.len() as u64)]),
        s_str(".strtab", 0, None, b"\0target_fn\0"),
    ]);
    let phs = [
        load_ph(PF_R | PF_X, 0x1000, 0x40),
        load_ph(PF_R, 0x2000, 0x200),
        load_ph(PF_R | PF_W, 0x3000, 0x100),
        phdr(PT_DYNAMIC, PF_R | PF_W, 0x3000, 0x3000, dyn_len),
        phdr(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0),
    ];
    build_elf(ET_DYN, &phs, secs)
}

fn basic_obj(code: &[u8], strtab: &[u8], syms: &[(u32, u8, u8, u8, u16, u64, u64)]) -> Vec<u8> {
    let secs = vec![s_text(0, None, code), sym_sec(1, syms), s_str(".strtab", 0, None, strtab)];
    build_elf(ET_REL, &[], secs)
}

fn basic_exec(code: &[u8], va: u64, size: u64, stype: u8, name: &[u8]) -> Vec<u8> {
    let strtab = [&[0u8], name, &[0u8]].concat();
    let phs = [
        load_ph(PF_R | PF_X, 0x1000, code.len().max(0x40) as u64),
        phdr(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0),
    ];
    let secs = vec![
        s_text(0x1000, Some(0x1000), code),
        sym_sec(1, &[(1, STB_GLOBAL, stype, 0, 1, va, size)]),
        s_str(".strtab", 0, None, &strtab),
    ];
    build_elf(ET_EXEC, &phs, secs)
}

#[test]
fn symbol_identity_permissions_bytes_and_dynsym_edges() {
    let code = [0x90u8, 0xC3];
    let obj = basic_obj(&code, b"\0target_fn\0", &[fn_sym(1, 1, 0, 2)]);
    let exec = basic_exec(&code, 0x1000, 2, STT_FUNC, b"target_fn");
    assert!(audit_one(&exec, &obj, "target_fn").passed());

    assert_finding(&audit_one(&exec, &obj, "absent_fn"), "SYMBOL_MISSING_IN_OBJECT", "not defined");
    let ambig_in = [
        ObjectInput { label: "u1.o".into(), bytes: &obj },
        ObjectInput { label: "u2.o".into(), bytes: &obj },
    ];
    let ambig =
        audit_elf(&exec, &ambig_in, &manifest_for(&["target_fn"], None), &AuditConfig::default())
            .unwrap();
    assert_finding(&ambig, "SYMBOL_AMBIGUOUS_IN_OBJECT", "matched 2 pre-link definitions");

    let zero_obj = basic_obj(&code, b"\0target_fn\0", &[fn_sym(1, 1, 0, 0)]);
    check_fail(&exec, &zero_obj, "SYMBOL_INVALID_IN_OBJECT", "non-empty");
    let big_code = [0x90, 0xC3, 0x90, 0xC3];
    for (bytes, size, stype, name, want, needle) in [
        (&code[..], 2, STT_FUNC, &b"other_fn"[..], "SYMBOL_MISSING_IN_LINKED", "expected 1"),
        (&big_code[..], 4, STT_FUNC, b"target_fn", "SYMBOL_SIZE_MISMATCH", "!= pre-link size 2"),
        (&code[..], 2, STT_GNU_IFUNC, b"target_fn", "SYMBOL_IFUNC_FORBIDDEN", "STT_GNU_IFUNC"),
        (&[0xCC, 0xC3][..], 2, STT_FUNC, b"target_fn", "TEXT_BYTE_MISMATCH", "0x90 != linked 0xcc"),
    ] {
        check_fail(&basic_exec(bytes, 0x1000, size, stype, name), &obj, want, needle);
    }

    let stk = phdr(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0);
    let ro_phs = [load_ph(PF_R | PF_X, 0x1000, 0x40), load_ph(PF_R, 0x2000, 0x40), stk];
    let ro_secs = vec![
        s_text(0x1000, Some(0x1000), &code),
        s_ro(".rodata", 0x2000, Some(0x2000), &code),
        sym_sec(1, &[fn_sym(1, 2, 0x2000, 2)]),
        s_str(".strtab", 0, None, b"\0target_fn\0"),
    ];
    check_fail(&build_elf(ET_EXEC, &ro_phs, ro_secs), &obj, "SYMBOL_NOT_RX", "non-RX flags");

    // Hidden object symbol in verified .dynsym triggers DYNSYM_MISMATCH.
    let hid_obj =
        basic_obj(&code, b"\0target_fn\0", &[(1, STB_GLOBAL, STT_FUNC, STV_HIDDEN, 1, 0, 2)]);
    let dynstr = b"\0target_fn\0";
    let dynsym = sym_sec(1, &[fn_sym(1, 1, 0x1000, 2)]).6;
    let dyn_ro = vec![
        Sec(".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2000, Some(0x2000), 1, dynsym),
        s_str(".dynstr", 0x2060, Some(0x2060), dynstr),
    ];
    let tags =
        [(DT_SYMTAB, 0x2000), (DT_STRTAB, 0x2060), (DT_STRSZ, 11), (DT_SYMENT, 24), (DT_NULL, 0)];
    let dyn_img = dyn_elf(&code, dyn_ro, &tags, STV_HIDDEN);
    check_fail(&dyn_img, &hid_obj, "DYNSYM_MISMATCH", "must not appear in .dynsym");
}

#[test]
fn relocation_bounds_types_textrel_and_dynamic_mutation_edges() {
    let strtab = b"\0target_fn\0callee\0";
    let obj_with_rela = |rel_kind: u32, raw_relocs: Vec<u8>| {
        let secs = vec![
            s_text(0, None, &[0xE8, 0, 0, 0, 0, 0xC3, 0xC3]),
            sym_sec(1, &[fn_sym(1, 1, 0, 6), fn_sym(11, 1, 6, 1)]),
            s_str(".strtab", 0, None, strtab),
            Sec(".rela.text", rel_kind, 0, 0, None, 1, raw_relocs),
        ];
        build_elf(ET_REL, &[], secs)
    };
    let clean_obj = obj_with_rela(SHT_RELA, rela_bytes(&[(1, 2, R_X86_64_PLT32, -4)]));
    let phs = [load_ph(PF_R | PF_X, 0x1000, 0x40), phdr(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0)];
    let clean_secs = vec![
        s_text(0x1000, Some(0x1000), &[0xE8, 1, 0, 0, 0, 0xC3, 0xC3]),
        sym_sec(1, &[fn_sym(1, 1, 0x1000, 6), fn_sym(11, 1, 0x1006, 1)]),
        s_str(".strtab", 0, None, strtab),
    ];
    let clean_exec = build_elf(ET_EXEC, &phs, clean_secs);
    let ok_rep = audit_one(&clean_exec, &clean_obj, "target_fn");
    assert!(ok_rep.passed(), "findings={:?}", ok_rep.findings);
    assert_eq!(ok_rep.symbols[0].relocations_checked, 1);

    let s_rel = obj_with_rela(SHT_REL, vec![0u8; 16]);
    check_fail(&clean_exec, &s_rel, "UNSUPPORTED_RELOC_SECTION", "only SHT_RELA");
    let oob = [(4, 2, R_X86_64_PLT32, -4)];
    let ovl = [(1, 2, R_X86_64_PLT32, -4), (2, 2, R_X86_64_PLT32, -4)];
    let got = [(1, 2, R_X86_64_GOTTPOFF, -4)];
    let unl = [(1, 2, R_X86_64_64, 0)];
    for (relocs, code, needle) in [
        (&oob[..], "RELOC_OUT_OF_BOUNDS", "straddles symbol boundary"),
        (&ovl[..], "RELOC_OVERLAP", "overlapping relocations"),
        (&got[..], "GOTTPOFF_FORBIDDEN", "GOTTPOFF at +0x1 is forbidden"),
        (&unl[..], "RELOC_UNALLOWLISTED", "unallowlisted x86-64 relocation type 1"),
    ] {
        check_fail(&clean_exec, &obj_with_rela(SHT_RELA, rela_bytes(relocs)), code, needle);
    }

    let simple_code = [0x90u8, 0xC3];
    let simple_obj = basic_obj(&simple_code, b"\0target_fn\0", &[fn_sym(1, 1, 0, 2)]);
    let textrel_dyn = dyn_elf(&simple_code, vec![], &[(DT_FLAGS, DF_TEXTREL), (DT_NULL, 0)], 0);
    check_fail(&textrel_dyn, &simple_obj, "DYNAMIC_TEXTREL_FORBIDDEN", "DF_TEXTREL");

    let mut_rela =
        rela_bytes(&[(0x1000, 0, R_X86_64_RELATIVE, 0), (0x3000, 0, R_X86_64_RELATIVE, 0)]);
    let mut_tbl =
        [(DT_RELA, 0x2000), (DT_RELASZ, mut_rela.len() as u64), (DT_RELAENT, 24), (DT_NULL, 0)];
    let rela_sec = Sec(".rela.dyn", SHT_RELA, SHF_ALLOC, 0x2000, Some(0x2000), 0, mut_rela);
    let mut_dyn = dyn_elf(&simple_code, vec![rela_sec], &mut_tbl, 0);
    check_fail(&mut_dyn, &simple_obj, "DYNAMIC_RELOC_MUTATES_VERIFIED", "overlaps verified .text");
    check_fail(&mut_dyn, &simple_obj, "DYNAMIC_RELOC_MUTATES_VERIFIED", "overlaps PT_DYNAMIC");
}

#[test]
fn rodata_hash_permissions_and_relocation_edges() {
    let (ro_bytes, strtab) = (b"ANNEAL_RO!", b"\0target_fn\0ro_val\0");
    let build_ro_obj = |ro_size: u64, ro_relas: Option<Vec<u8>>| {
        let mut secs = vec![
            s_text(0, None, &[0x48, 0x8D, 0x05, 0, 0, 0, 0, 0xC3]),
            s_ro(".rodata", 0, None, ro_bytes),
            sym_sec(2, &[(11, STB_LOCAL, STT_OBJECT, 0, 2, 0, ro_size), fn_sym(1, 1, 0, 8)]),
            s_str(".strtab", 0, None, strtab),
            Sec(".rela.text", SHT_RELA, 0, 0, None, 1, rela_bytes(&[(3, 1, R_X86_64_PC32, -4)])),
        ];
        if let Some(rr) = ro_relas {
            secs.push(Sec(".rela.rodata", SHT_RELA, 0, 0, None, 2, rr));
        }
        build_elf(ET_REL, &[], secs)
    };
    let stk = phdr(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0);
    let build_ro_exec = |linked_ro: &[u8], ro_flags: u32| {
        let code = [0x48, 0x8D, 0x05, 0xF9, 0x0F, 0x00, 0x00, 0xC3];
        build_elf(
            ET_EXEC,
            &[load_ph(PF_R | PF_X, 0x1000, 0x40), load_ph(ro_flags, 0x2000, 0x40), stk],
            vec![
                s_text(0x1000, Some(0x1000), &code),
                s_ro(".rodata", 0x2000, Some(0x2000), linked_ro),
                sym_sec(
                    2,
                    &[(11, STB_LOCAL, STT_OBJECT, 0, 2, 0x2000, 10), fn_sym(1, 1, 0x1000, 8)],
                ),
                s_str(".strtab", 0, None, strtab),
            ],
        )
    };

    let (clean_obj, clean_exec) = (build_ro_obj(10, None), build_ro_exec(ro_bytes, PF_R));
    let ok_rep = audit_one(&clean_exec, &clean_obj, "target_fn");
    assert!(ok_rep.passed() && ok_rep.rodata_checks.len() == 1 && ok_rep.rodata_checks[0].ok);

    let bad_ro = build_ro_exec(b"ANNEAL_RO?", PF_R);
    let rw_ro = build_ro_exec(ro_bytes, PF_R | PF_W);
    let reloc_ro = build_ro_obj(10, Some(rela_bytes(&[(0, 1, R_X86_64_PC32, 0)])));
    let zero_ro = build_ro_obj(0, None);
    for (linked, obj, code, needle) in [
        (&bad_ro, &clean_obj, "RODATA_MISMATCH", "SHA-256 mismatch"),
        (&rw_ro, &clean_obj, "RODATA_NOT_READONLY", "non-RO PT_LOAD"),
        (&clean_exec, &reloc_ro, "RODATA_RELOC_UNSUPPORTED", "contains 1 pre-link relocation"),
        (&clean_exec, &zero_ro, "RODATA_UNRESOLVABLE", "cannot slice .rodata symbol"),
    ] {
        check_fail(linked, obj, code, needle);
    }
}
