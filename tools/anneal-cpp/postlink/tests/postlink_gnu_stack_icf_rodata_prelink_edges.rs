// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration coverage for `anneal_postlink::audit_elf`: `PT_GNU_STACK`
//! hardening, pre-link `.rodata` relocation exclusions, `.rodata` ICF aliasing
//! checks, and x86-64 / AArch64 forbidden syscall scanning.

#![forbid(unsafe_code)]

use anneal_postlink::{
    audit_elf,
    elf::{
        EM_AARCH64, EM_X86_64, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
        R_X86_64_PC32, SHF_ALLOC, SHF_EXECINSTR, SHT_CREL, SHT_PROGBITS, SHT_REL, SHT_RELA,
        SHT_STRTAB, SHT_SYMTAB, STB_LOCAL, STT_FUNC, STT_SECTION,
    },
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const STB_GLOBAL: u8 = 1;
const STT_OBJECT: u8 = 1;
const TEXT_VA: u64 = 0x1_0000;
const RO_VA: u64 = 0x2_0000;

type Sym = (&'static str, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);

fn push_u32s(out: &mut Vec<u8>, words: &[u32]) {
    words.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn push_u64s(out: &mut Vec<u8>, words: &[u64]) {
    words.iter().for_each(|w| out.extend_from_slice(&w.to_le_bytes()));
}

fn encode_symtab(syms: &[Sym]) -> [Vec<u8>; 2] {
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
        push_u32s(&mut out, &[off]);
        out.extend_from_slice(&[(bind << 4) | (ty & 0x0f), 0]);
        out.extend_from_slice(&shndx.to_le_bytes());
        push_u64s(&mut out, &[val, sz]);
    }
    [out, strs]
}

fn encode_rela(rows: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut out = Vec::with_capacity(rows.len() * 24);
    for &(off, sym, rtype, addend) in rows {
        push_u64s(&mut out, &[off, (u64::from(sym) << 32) | u64::from(rtype), addend as u64]);
    }
    out
}

fn build_elf(
    em: (u16, u16),
    phs: &[Phdr],
    text: Vec<u8>,
    syms: &[Sym],
    extra: Vec<Sec>,
    fixed: &[(usize, usize)],
) -> Vec<u8> {
    let [sym_b, str_b] = encode_symtab(syms);
    let si = 1 + syms.iter().take_while(|s| s.1 == STB_LOCAL).count() as u32;
    let mut secs = vec![
        (".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, TEXT_VA, 0, 0, 0, text),
        (".symtab", SHT_SYMTAB, 0, 0, 3, si, 24, sym_b),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, str_b),
    ];
    secs.extend(extra);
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
    for &(pt, pf, off, va, fsz, msz, al) in phs {
        push_u32s(&mut buf, &[pt, pf]);
        push_u64s(&mut buf, &[off, va, va, fsz, msz, al]);
    }
    let mut offs = vec![0u64; secs.len()];
    for &(idx1, off) in fixed {
        let d = &secs[idx1 - 1].7;
        buf.resize(buf.len().max(off + d.len()), 0);
        buf[off..off + d.len()].copy_from_slice(d);
        offs[idx1 - 1] = off as u64;
    }
    for (i, s) in secs.iter().enumerate() {
        if !fixed.iter().any(|&(idx, _)| idx == i + 1) {
            buf.resize((buf.len() + 7) & !7, 0);
            offs[i] = buf.len() as u64;
            buf.extend_from_slice(&s.7);
        }
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        push_u32s(&mut buf, &[noffs[i], s.1]);
        push_u64s(&mut buf, &[s.2, s.3, offs[i], s.7.len() as u64]);
        push_u32s(&mut buf, &[s.4, s.5]);
        push_u64s(&mut buf, &[8, s.6]);
    }
    let pe = if phs.is_empty() { 0u32 } else { 56 };
    let po = if phs.is_empty() { 0u64 } else { 64 };
    let n = secs.len() as u32;
    let mut hdr = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    push_u32s(&mut hdr, &[u32::from(em.0) | (u32::from(em.1) << 16), 1]);
    push_u64s(&mut hdr, &[TEXT_VA, po, shoff]);
    push_u32s(
        &mut hdr,
        &[0, 64 | (pe << 16), (phs.len() as u32) | (64 << 16), (n + 1) | (n << 16)],
    );
    buf[..64].copy_from_slice(&hdr);
    buf
}

fn manifest(entries: &[(&str, Option<&str>, bool)]) -> Manifest {
    let symbols = entries
        .iter()
        .map(|&(name, object, allow_syscalls)| ManifestSymbol {
            name: name.to_owned(),
            object: object.map(str::to_owned),
            allow_syscalls,
        })
        .collect();
    Manifest { schema_version: SCHEMA_VERSION, symbols }
}

fn obj_in<'a>(label: &str, bytes: &'a [u8]) -> ObjectInput<'a> {
    ObjectInput { label: label.to_owned(), bytes }
}

fn ro_insn(target_va: Option<u64>, text_off: u64) -> Vec<u8> {
    // `lea rax, [rip + disp32]` (`48 8d 05 disp32`) followed by `ret` (`c3`).
    let mut code = vec![0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    if let Some(va) = target_va {
        let disp = (va as i64 - ((TEXT_VA + text_off + 3) as i64 + 4)) as i32;
        code[3..7].copy_from_slice(&disp.to_le_bytes());
    }
    code
}

fn ro_obj(fn_name: &'static str, ro: Vec<u8>, extra: Vec<Sec>) -> Vec<u8> {
    // `.rodata` (`shndx = 4`) is sym index 1 after `STN_UNDEF` in `.symtab`.
    let mut secs = vec![
        (".rodata", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 0, ro),
        (".rela.text", SHT_RELA, 0, 0, 2, 1, 24, encode_rela(&[(3, 1, R_X86_64_PC32, -4)])),
    ];
    secs.extend(extra);
    let syms = [("", STB_LOCAL, STT_SECTION, 4, 0, 0), (fn_name, STB_GLOBAL, STT_FUNC, 1, 0, 8)];
    build_elf((ET_REL, EM_X86_64), &[], ro_insn(None, 0), &syms, secs, &[])
}

fn linked_ro(text: Vec<u8>, syms: &[Sym], ro: Vec<u8>) -> Vec<u8> {
    let (tlen, rlen) = (text.len() as u64, ro.len() as u64);
    let phs = [
        (PT_LOAD, PF_R | PF_X, TEXT_VA, TEXT_VA, tlen, tlen, TEXT_VA),
        (PT_LOAD, PF_R, RO_VA, RO_VA, rlen, rlen, 0x1000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let ro_sec = (".rodata", SHT_PROGBITS, SHF_ALLOC, RO_VA, 0, 0, 0, ro);
    let fixed = [(1, TEXT_VA as usize), (4, RO_VA as usize)];
    build_elf((ET_EXEC, EM_X86_64), &phs, text, syms, vec![ro_sec], &fixed)
}

fn run_audit(linked: &[u8], objs: &[ObjectInput<'_>], mf: &Manifest) -> AuditReport {
    audit_elf(linked, objs, mf, &Default::default()).unwrap()
}

fn assert_finding(rep: &AuditReport, code: &str, needle: &str) {
    assert!(!rep.passed(), "expected failure {code} ({needle})");
    let found = rep.findings.iter().any(|f| f.code == code && f.message.contains(needle));
    assert!(found, "missing finding {code} containing {needle:?}: {:?}", rep.findings);
}

#[test]
fn audit_gnu_stack_rejects_missing_duplicate_and_exec_and_honors_allow_flag() {
    let text = vec![0xc3];
    let sym = ("verified_fn", STB_GLOBAL, STT_FUNC, 1, 0, 1);
    let obj = build_elf((ET_REL, EM_X86_64), &[], text.clone(), &[sym], vec![], &[]);
    let mf = manifest(&[("verified_fn", None, false)]);
    let objs = [obj_in("a.o", &obj)];
    let run_with = |stack_phs: &[Phdr], allow_missing: bool| {
        let mut phs = vec![(PT_LOAD, PF_R | PF_X, TEXT_VA, TEXT_VA, 1, 1, TEXT_VA)];
        phs.extend_from_slice(stack_phs);
        let lsym = ("verified_fn", STB_GLOBAL, STT_FUNC, 1, TEXT_VA, 1);
        let linked = build_elf(
            (ET_EXEC, EM_X86_64),
            &phs,
            text.clone(),
            &[lsym],
            vec![],
            &[(1, TEXT_VA as usize)],
        );
        let cfg = AuditConfig { allow_missing_gnu_stack: allow_missing, ..Default::default() };
        audit_elf(&linked, &objs, &mf, &cfg).unwrap()
    };

    let missing_strict = run_with(&[], false);
    assert!(!missing_strict.gnu_stack_ok);
    assert_finding(&missing_strict, "GNU_STACK_MISSING", "PT_GNU_STACK");

    let missing_allowed = run_with(&[], true);
    assert!(missing_allowed.gnu_stack_ok && missing_allowed.passed());

    let rw_stack = (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16);
    let duplicate = run_with(&[rw_stack, rw_stack], false);
    assert!(!duplicate.gnu_stack_ok);
    assert_finding(&duplicate, "GNU_STACK_DUPLICATE", "found 2 PT_GNU_STACK");

    let exec_stack = (PT_GNU_STACK, PF_R | PF_W | PF_X, 0, 0, 0, 0, 16);
    let executable = run_with(&[exec_stack], false);
    assert!(!executable.gnu_stack_ok);
    assert_finding(&executable, "GNU_STACK_EXECUTABLE", "PF_X set");

    let valid = run_with(&[rw_stack], false);
    assert!(valid.gnu_stack_ok && valid.passed(), "{:?}", valid.findings);
}

#[test]
fn reject_rodata_prelink_relocs_blocks_relocated_rodata_and_ignores_unrelated() {
    let ro = b"verified-rodata!".to_vec();
    let lsym = ("foo", STB_GLOBAL, STT_FUNC, 1, TEXT_VA, 8);
    let linked = linked_ro(ro_insn(Some(RO_VA), 0), &[lsym], ro.clone());
    let mf = manifest(&[("foo", None, false)]);

    // `.rodata` is `shndx = 4`, `.rela.text` is `shndx = 5`, unrelated
    // `.rodata.other` is `shndx = 6`.
    let other_ro = (".rodata.other", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 0, b"unrelated".to_vec());
    let rela_ro =
        (".rela.rodata", SHT_RELA, 0, 0, 2, 4, 24, encode_rela(&[(0, 1, R_X86_64_PC32, 0)]));
    let obj_rela = ro_obj("foo", ro.clone(), vec![other_ro.clone(), rela_ro]);
    assert_finding(
        &run_audit(&linked, &[obj_in("a.o", &obj_rela)], &mf),
        "RODATA_RELOC_UNSUPPORTED",
        "relocated .rodata",
    );

    for (sec_name, sh_type) in [(".rel.rodata", SHT_REL), (".crel.rodata", SHT_CREL)] {
        let sec = (sec_name, sh_type, 0, 0, 2, 4, 16, vec![0u8; 16]);
        let obj_rel = ro_obj("foo", ro.clone(), vec![other_ro.clone(), sec]);
        assert_finding(
            &run_audit(&linked, &[obj_in("a.o", &obj_rel)], &mf),
            "UNSUPPORTED_RELOC_SECTION",
            sec_name,
        );
    }

    // Relocations on unrelated `.rodata.other` (`shndx = 6`) do not fail `foo`.
    let rela_other =
        (".rela.rodata.other", SHT_RELA, 0, 0, 2, 6, 24, encode_rela(&[(0, 1, R_X86_64_PC32, 0)]));
    let obj_ok = ro_obj("foo", ro, vec![other_ro, rela_other]);
    let rep_ok = run_audit(&linked, &[obj_in("a.o", &obj_ok)], &mf);
    assert!(rep_ok.passed(), "{:?}", rep_ok.findings);
}

#[test]
fn audit_section_rodata_icf_detects_unowned_symbols_and_distinct_origin_aliasing() {
    let ro = b"shared-rodata-16".to_vec();
    let obj_a = ro_obj("fn_a", ro.clone(), vec![]);
    let obj_b = ro_obj("fn_b", ro.clone(), vec![]);

    // 1. Linked `.symtab` symbol overlapping `.rodata` without ownership.
    let linked_unowned = linked_ro(
        ro_insn(Some(RO_VA), 0),
        &[
            ("fn_a", STB_GLOBAL, STT_FUNC, 1, TEXT_VA, 8),
            ("unowned_alias", STB_GLOBAL, STT_OBJECT, 4, RO_VA + 4, 4),
        ],
        ro.clone(),
    );
    let rep_unowned = run_audit(
        &linked_unowned,
        &[obj_in("a.o", &obj_a)],
        &manifest(&[("fn_a", Some("a.o"), false)]),
    );
    assert_finding(&rep_unowned, "ICF_ALIASING", "overlaps unowned linked symbol");

    // 2. Two objects' distinct `.rodata` sections folded to identical `RO_VA`.
    let two_text = [ro_insn(Some(RO_VA), 0), ro_insn(Some(RO_VA), 8)].concat();
    let two_syms = [
        ("fn_a", STB_GLOBAL, STT_FUNC, 1, TEXT_VA, 8),
        ("fn_b", STB_GLOBAL, STT_FUNC, 1, TEXT_VA + 8, 8),
    ];
    let linked_two = linked_ro(two_text, &two_syms, ro.clone());
    let mf_two = manifest(&[("fn_a", Some("a.o"), false), ("fn_b", Some("b.o"), false)]);
    let rep_folded =
        run_audit(&linked_two, &[obj_in("a.o", &obj_a), obj_in("b.o", &obj_b)], &mf_two);
    assert_finding(&rep_folded, "ICF_ALIASING", "aliases distinct pre-link .rodata");

    // 3. Same `(obj_idx, shndx)` shared by `fn_a` and `fn_b` passes cleanly.
    let shared_syms = [
        ("", STB_LOCAL, STT_SECTION, 4, 0, 0),
        ("fn_a", STB_GLOBAL, STT_FUNC, 1, 0, 8),
        ("fn_b", STB_GLOBAL, STT_FUNC, 1, 8, 8),
    ];
    let shared_secs = vec![
        (".rodata", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 0, ro),
        (
            ".rela.text",
            SHT_RELA,
            0,
            0,
            2,
            1,
            24,
            encode_rela(&[(3, 1, R_X86_64_PC32, -4), (11, 1, R_X86_64_PC32, -4)]),
        ),
    ];
    let shared_obj = build_elf(
        (ET_REL, EM_X86_64),
        &[],
        [ro_insn(None, 0), ro_insn(None, 0)].concat(),
        &shared_syms,
        shared_secs,
        &[],
    );
    let mf_shared =
        manifest(&[("fn_a", Some("shared.o"), false), ("fn_b", Some("shared.o"), false)]);
    let rep_shared = run_audit(&linked_two, &[obj_in("shared.o", &shared_obj)], &mf_shared);
    assert!(rep_shared.passed(), "{:?}", rep_shared.findings);
    assert_eq!(rep_shared.rodata_checks.len(), 2);
}

#[test]
fn scan_forbidden_syscalls_blocks_x86_and_aarch64_inside_verified_ranges_only() {
    let run_arch = |mach: u16, fn_code: &[u8], trailing: &[u8], allow_syscalls: bool| {
        let all_text = [fn_code, trailing].concat();
        let sym = ("target_fn", STB_GLOBAL, STT_FUNC, 1, 0, fn_code.len() as u64);
        let obj = build_elf((ET_REL, mach), &[], all_text.clone(), &[sym], vec![], &[]);
        let len = all_text.len() as u64;
        let phs = [
            (PT_LOAD, PF_R | PF_X, TEXT_VA, TEXT_VA, len, len, TEXT_VA),
            (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
        ];
        let lsym = ("target_fn", STB_GLOBAL, STT_FUNC, 1, TEXT_VA, fn_code.len() as u64);
        let linked =
            build_elf((ET_EXEC, mach), &phs, all_text, &[lsym], vec![], &[(1, TEXT_VA as usize)]);
        run_audit(
            &linked,
            &[obj_in("a.o", &obj)],
            &manifest(&[("target_fn", None, allow_syscalls)]),
        )
    };

    for (code, needle) in [
        ([0x0f, 0x05, 0xc3].as_slice(), "syscall (0f 05)"),
        ([0x0f, 0x34, 0xc3].as_slice(), "sysenter (0f 34)"),
        ([0xcd, 0x80, 0xc3].as_slice(), "int 0x80 (cd 80)"),
    ] {
        assert_finding(&run_arch(EM_X86_64, code, &[], false), "FORBIDDEN_SYSCALL_INSN", needle);
        let allowed = run_arch(EM_X86_64, code, &[], true);
        assert!(allowed.passed(), "{needle}: {:?}", allowed.findings);
    }

    // Outside verified symbol bytes, x86-64 `syscall` bytes are ignored.
    let x86_outside = run_arch(EM_X86_64, &[0xc3], &[0x0f, 0x05], false);
    assert!(x86_outside.passed(), "{:?}", x86_outside.findings);

    // AArch64 `svc #0` and `svc #1` fail unless `allow_syscalls` is enabled.
    let aarch64_ret = 0xd65f_03c0u32.to_le_bytes();
    for imm in [0xd400_0001u32, 0xd400_0021u32] {
        let code = [imm.to_le_bytes().as_slice(), &aarch64_ret].concat();
        assert_finding(
            &run_arch(EM_AARCH64, &code, &[], false),
            "FORBIDDEN_SYSCALL_INSN",
            "AArch64 svc",
        );
        let allowed = run_arch(EM_AARCH64, &code, &[], true);
        assert!(allowed.passed(), "{:?}", allowed.findings);
    }

    // Outside verified symbol bytes, AArch64 `svc #0` is ignored.
    let aarch64_outside = run_arch(EM_AARCH64, &aarch64_ret, &0xd400_0001u32.to_le_bytes(), false);
    assert!(aarch64_outside.passed(), "{:?}", aarch64_outside.findings);
}
