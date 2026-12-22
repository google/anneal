// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge coverage for `anneal_postlink`: `x86_len` VEX/immediate decoding,
//! `Elf64::parse` header/`e_phentsize`/`.shstrtab` checks, `section_by_name`,
//! `DynSymInfo::is_defined`, `audit_wx` segment validation, and loader-write
//! overlap checks against verified `.text` ranges.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        DynSymInfo, Elf64, EM_X86_64, ET_DYN, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC,
        PT_GNU_STACK, PT_LOAD, SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS, SHT_STRTAB, SHT_SYMTAB,
        STB_LOCAL, STT_FUNC,
    },
    x86_len::{pc_rel_disp32_bias, rip_rel_pc_bias},
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const STB_GLOBAL: u8 = 1;
const DT_NULL: i64 = 0;
const DT_PLTGOT: i64 = 3;

type Sym = (&'static str, u8, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);

fn push_u32(out: &mut Vec<u8>, words: &[u32]) {
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
}

fn push_u64(out: &mut Vec<u8>, words: &[u64]) {
    for &w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
}

fn encode_symtab(syms: &[Sym]) -> [Vec<u8>; 2] {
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
        push_u32(&mut out, &[off]);
        out.extend_from_slice(&[(bind << 4) | (ty & 0x0f), other]);
        out.extend_from_slice(&shndx.to_le_bytes());
        push_u64(&mut out, &[val, sz]);
    }
    [out, strs]
}

fn build_elf(
    em: (u16, u16),
    phs: &[Phdr],
    text: Vec<u8>,
    syms: &[Sym],
    extra: Vec<Sec>,
    fixed: &[(usize, usize)],
) -> Vec<u8> {
    let tva = phs.first().map_or(0, |p| p.3);
    let [sym_b, str_b] = encode_symtab(syms);
    let sym_info = 1 + syms.iter().take_while(|s| s.1 == STB_LOCAL).count() as u32;
    let mut secs = vec![
        (".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, tva, 0, 0, 0, text),
        (".symtab", SHT_SYMTAB, 0, 0, 3, sym_info, 24, sym_b),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, str_b),
    ];
    secs.extend(extra);

    let mut shstr = vec![0u8];
    let mut name_offs = Vec::with_capacity(secs.len() + 1);
    for s in &secs {
        name_offs.push(shstr.len() as u32);
        shstr.extend_from_slice(s.0.as_bytes());
        shstr.push(0);
    }
    name_offs.push(shstr.len() as u32);
    shstr.extend_from_slice(b".shstrtab\0");
    secs.push((".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 0, shstr));

    let mut buf = vec![0u8; 64];
    for &(pt, pf, off, va, fsz, msz, al) in phs {
        push_u32(&mut buf, &[pt, pf]);
        push_u64(&mut buf, &[off, va, va, fsz, msz, al]);
    }

    let mut offs = vec![0u64; secs.len()];
    for &(idx1, off) in fixed {
        let data = &secs[idx1 - 1].7;
        buf.resize(buf.len().max(off + data.len()), 0);
        buf[off..off + data.len()].copy_from_slice(data);
        offs[idx1 - 1] = off as u64;
    }
    for (i, s) in secs.iter().enumerate() {
        if !fixed.iter().any(|&(idx1, _)| idx1 == i + 1) {
            buf.resize((buf.len() + 7) & !7, 0);
            offs[i] = buf.len() as u64;
            buf.extend_from_slice(&s.7);
        }
    }

    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        push_u32(&mut buf, &[name_offs[i], s.1]);
        push_u64(&mut buf, &[s.2, s.3, offs[i], s.7.len() as u64]);
        push_u32(&mut buf, &[s.4, s.5]);
        push_u64(&mut buf, &[8, s.6]);
    }

    let phent = if phs.is_empty() { 0u32 } else { 56 };
    let phoff = if phs.is_empty() { 0u64 } else { 64 };
    let shstrndx = secs.len() as u32;
    let mut hdr = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    push_u32(&mut hdr, &[u32::from(em.0) | (u32::from(em.1) << 16), 1]);
    push_u64(&mut hdr, &[0x1000, phoff, shoff]);
    push_u32(
        &mut hdr,
        &[
            0,
            64 | (phent << 16),
            (phs.len() as u32) | (64 << 16),
            (shstrndx + 1) | (shstrndx << 16),
        ],
    );
    buf[..64].copy_from_slice(&hdr);
    buf
}

fn manifest(name: &str) -> Manifest {
    Manifest {
        schema_version: SCHEMA_VERSION,
        symbols: vec![ManifestSymbol { name: name.into(), object: None, allow_syscalls: false }],
    }
}

fn run_audit(linked: &[u8], obj: &[u8], name: &str, cfg: &AuditConfig) -> AuditReport {
    audit_elf(linked, &[ObjectInput { label: "obj.o".into(), bytes: obj }], &manifest(name), cfg)
        .expect("ELF parsing should succeed")
}

#[test]
fn x86_len_vex_ret_imm16_and_imm_z_edges() {
    // 2-byte VEX (`0xc5`): `vmovups ymm0, [rip+disp32]; ret` (disp32 at +4).
    let vex2 = [0xc5, 0xfc, 0x10, 0x05, 0, 0, 0, 0, 0xc3];
    assert_eq!(rip_rel_pc_bias(&vex2, 4), Some(-4));
    assert_eq!(pc_rel_disp32_bias(&vex2, 4), Some(-4));
    assert_eq!(rip_rel_pc_bias(&vex2, 3), None);

    // 3-byte VEX (`0xc4`) map 1 (`v1 & 0x1f == 1`): `vmovups` + `[rip+disp32]`.
    let vex3_map1 = [0xc4, 0xe1, 0x7c, 0x10, 0x05, 0, 0, 0, 0, 0xc3];
    assert_eq!(rip_rel_pc_bias(&vex3_map1, 5), Some(-4));
    // Unsupported VEX map 4 must fail closed.
    let vex3_bad_map = [0xc4, 0xe4, 0x7c, 0x10, 0x05, 0, 0, 0, 0, 0xc3];
    assert_eq!(rip_rel_pc_bias(&vex3_bad_map, 5), None);

    // `ret imm16` (`0xc2`): 3-byte op preceding `lea eax, [rip+disp32]`.
    let ret_imm16 = [0xc2, 0x08, 0x00, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    assert_eq!(rip_rel_pc_bias(&ret_imm16, 5), Some(-4));
    assert_eq!(rip_rel_pc_bias(&ret_imm16, 4), None);

    // `add eax, imm32` (`0x05`, 4B imm_z) then `lea rax, [rip+disp32]`.
    let add_imm32 = [0x05, 1, 2, 3, 4, 0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    assert_eq!(rip_rel_pc_bias(&add_imm32, 8), Some(-4));
    // `add ax, imm16` (`0x66 0x05`, 2B imm_z) then `lea rax, [rip+disp32]`.
    let add_imm16 = [0x66, 0x05, 1, 2, 0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    assert_eq!(rip_rel_pc_bias(&add_imm16, 7), Some(-4));
}

#[test]
fn elf_parse_header_bounds_and_section_by_name_edges() {
    let base_obj = build_elf((ET_REL, EM_X86_64), &[], vec![0xc3], &[], vec![], &[]);
    let parsed = Elf64::parse(&base_obj).expect("valid ET_REL should parse");
    assert!(parsed.section_by_name(".text").is_some());
    assert!(parsed.section_by_name(".nonexistent").is_none());

    let mut bad_magic = base_obj.clone();
    bad_magic[0] = 0;
    let err = Elf64::parse(&bad_magic).unwrap_err();
    assert!(err.contains("invalid ELF magic"), "got: {err}");

    let mut bad_type = base_obj.clone();
    bad_type[16..18].copy_from_slice(&4u16.to_le_bytes());
    let err = Elf64::parse(&bad_type).unwrap_err();
    assert!(err.contains("unsupported e_type"), "got: {err}");

    let mut bad_mach = base_obj.clone();
    bad_mach[18..20].copy_from_slice(&3u16.to_le_bytes());
    let err = Elf64::parse(&bad_mach).unwrap_err();
    assert!(err.contains("unsupported e_machine"), "got: {err}");

    let mut bad_ehsize = base_obj.clone();
    bad_ehsize[52..54].copy_from_slice(&63u16.to_le_bytes());
    let err = Elf64::parse(&bad_ehsize).unwrap_err();
    assert!(err.contains("unexpected e_ehsize"), "got: {err}");

    let linked = build_elf(
        (ET_EXEC, EM_X86_64),
        &[(PT_LOAD, PF_R | PF_X, 0x1000, 0x1_0000, 1, 1, 0x1000)],
        vec![0xc3],
        &[],
        vec![],
        &[(1, 0x1000)],
    );
    assert!(Elf64::parse(&linked).is_ok());

    let mut bad_phent = linked.clone();
    bad_phent[54..56].copy_from_slice(&48u16.to_le_bytes());
    let err = Elf64::parse(&bad_phent).unwrap_err();
    assert!(err.contains("unexpected e_phentsize"), "got: {err}");

    // Patch .shstrtab section header sh_type from SHT_STRTAB to SHT_PROGBITS.
    let e_shoff = u64::from_le_bytes(base_obj[40..48].try_into().unwrap()) as usize;
    let e_shstrndx = u16::from_le_bytes(base_obj[62..64].try_into().unwrap()) as usize;
    let mut bad_shstr = base_obj;
    let sh_type_off = e_shoff + e_shstrndx * 64 + 4;
    bad_shstr[sh_type_off..sh_type_off + 4].copy_from_slice(&SHT_PROGBITS.to_le_bytes());
    let err = Elf64::parse(&bad_shstr).unwrap_err();
    assert!(err.contains("not SHT_STRTAB"), "got: {err}");
}

#[test]
fn dyn_sym_info_is_defined_rejects_undef_and_loreserves() {
    let mk = |st_shndx| DynSymInfo {
        name: Some("sym".into()),
        st_info: 0x12,
        st_other: 0,
        st_shndx,
        st_value: 0x1000,
        st_size: 4,
    };
    assert!(mk(1).is_defined());
    assert!(!mk(0).is_defined());
    assert!(!mk(0xff00).is_defined());
    assert!(!mk(0xfff1).is_defined());
    assert!(!mk(0xfff2).is_defined());
}

#[test]
fn audit_wx_rejects_bad_pt_load_bounds_and_non_power_of_two_align() {
    let code = vec![0x90, 0x90, 0x90, 0xc3];
    let sym = ("foo", STB_GLOBAL, STT_FUNC, 0, 1, 0, code.len() as u64);
    let lsym = ("foo", STB_GLOBAL, STT_FUNC, 0, 1, 0x1_0000, code.len() as u64);
    let obj = build_elf((ET_REL, EM_X86_64), &[], code.clone(), &[sym], vec![], &[]);
    let cfg = AuditConfig::default();

    let good_phs = [
        (PT_LOAD, PF_R | PF_X, 0x1_0000, 0x1_0000, 4, 4, 0x1_0000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let good_linked =
        build_elf((ET_EXEC, EM_X86_64), &good_phs, code.clone(), &[lsym], vec![], &[(1, 0x1_0000)]);
    let good = run_audit(&good_linked, &obj, "foo", &cfg);
    assert!(good.passed() && good.wx_ok, "expected clean baseline: {:?}", good.findings);

    // Extra PT_LOAD with p_filesz > p_memsz triggers bounds error in audit_wx.
    let mut bad_bounds_phs = good_phs.to_vec();
    bad_bounds_phs.push((PT_LOAD, PF_R, 0x1_0000, 0x2_0000, 8, 4, 0x1_0000));
    let bad_bounds = build_elf(
        (ET_EXEC, EM_X86_64),
        &bad_bounds_phs,
        code.clone(),
        &[lsym],
        vec![],
        &[(1, 0x1_0000)],
    );
    let rep_bounds = run_audit(&bad_bounds, &obj, "foo", &cfg);
    assert!(!rep_bounds.passed() && !rep_bounds.wx_ok);
    assert!(
        rep_bounds
            .findings
            .iter()
            .any(|f| f.code == "LOAD_SEGMENT_INVALID" && f.message.contains("invalid file")),
        "missing LOAD_SEGMENT_INVALID bounds finding: {:?}",
        rep_bounds.findings
    );

    // Extra PT_LOAD with non-power-of-two p_align triggers alignment finding.
    let mut bad_align_phs = good_phs.to_vec();
    bad_align_phs.push((PT_LOAD, PF_R, 0x1_0000, 0x2_0000, 4, 4, 0x3000));
    let bad_align =
        build_elf((ET_EXEC, EM_X86_64), &bad_align_phs, code, &[lsym], vec![], &[(1, 0x1_0000)]);
    let rep_align = run_audit(&bad_align, &obj, "foo", &cfg);
    assert!(!rep_align.passed() && !rep_align.wx_ok);
    assert!(
        rep_align
            .findings
            .iter()
            .any(|f| f.code == "LOAD_SEGMENT_INVALID" && f.message.contains("power of two")),
        "missing LOAD_SEGMENT_INVALID p_align finding: {:?}",
        rep_align.findings
    );
}

#[test]
fn audit_dynamic_relocs_rejects_loader_write_overlapping_verified_text() {
    let code = vec![0x90, 0x90, 0x90, 0xc3];
    let sym = ("foo", STB_GLOBAL, STT_FUNC, 0, 1, 0, code.len() as u64);
    let lsym = ("foo", STB_GLOBAL, STT_FUNC, 0, 1, 0x1_0000, code.len() as u64);
    let obj = build_elf((ET_REL, EM_X86_64), &[], code.clone(), &[sym], vec![], &[]);
    let cfg = AuditConfig::default();

    let make_dyn_linked = |pltgot_va: u64| {
        let mut dyn_bytes = Vec::new();
        for (tag, val) in [(DT_PLTGOT, pltgot_va), (DT_NULL, 0)] {
            dyn_bytes.extend_from_slice(&tag.to_le_bytes());
            dyn_bytes.extend_from_slice(&val.to_le_bytes());
        }
        let dlen = dyn_bytes.len() as u64;
        let phs = [
            (PT_LOAD, PF_R | PF_X, 0x1_0000, 0x1_0000, 4, 4, 0x1_0000),
            (PT_LOAD, PF_R, 0x2_0000, 0x2_0000, dlen, dlen, 0x1_0000),
            (PT_DYNAMIC, PF_R, 0x2_0000, 0x2_0000, dlen, dlen, 8),
            (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
        ];
        build_elf(
            (ET_DYN, EM_X86_64),
            &phs,
            code.clone(),
            &[lsym],
            vec![(".dynamic", SHT_PROGBITS, SHF_ALLOC, 0x2_0000, 0, 0, 0, dyn_bytes)],
            &[(1, 0x1_0000), (4, 0x2_0000)],
        )
    };

    // Disjoint DT_PLTGOT passes cleanly.
    let ok_linked = make_dyn_linked(0x4_0000);
    let ok_rep = run_audit(&ok_linked, &obj, "foo", &cfg);
    assert!(ok_rep.passed(), "expected disjoint DT_PLTGOT to pass: {:?}", ok_rep.findings);

    // DT_PLTGOT overlapping verified .text VA triggers loader-write overlap.
    let bad_linked = make_dyn_linked(0x1_0000);
    let bad_rep = run_audit(&bad_linked, &obj, "foo", &cfg);
    assert!(!bad_rep.passed());
    assert!(
        bad_rep.findings.iter().any(|f| {
            f.code == "DYNAMIC_RELOC_MUTATES_VERIFIED"
                && f.symbol.as_deref() == Some("foo")
                && f.message.contains("loader-written DT_PLTGOT[0..3]")
        }),
        "missing loader-write .text overlap finding: {:?}",
        bad_rep.findings
    );
}
