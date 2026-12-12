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
        EM_AARCH64, EM_X86_64, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_RELRO,
        PT_GNU_STACK, PT_LOAD, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_LLVM_LTO, SHT_PROGBITS,
        SHT_STRTAB, SHT_SYMTAB, STT_FUNC,
    },
    SCHEMA_VERSION,
};

const DT_NULL: i64 = 0;
const DT_BIND_NOW: i64 = 24;
const SHT_DYNAMIC: u32 = 6;
const STB_GLOBAL: u8 = 1;

struct Sec(&'static str, u32, u64, u64, Option<usize>, Vec<u8>);

fn rw_sec(name: &'static str, kind: u32, addr: u64, data: Vec<u8>) -> Sec {
    Sec(name, kind, SHF_ALLOC | SHF_WRITE, addr, Some(addr as usize), data)
}

fn phdr(kind: u32, flags: u32, off: u64, va: u64, fsz: u64, msz: u64, align: u64) -> [u8; 56] {
    let mut out = Vec::with_capacity(56);
    for word in [kind, flags] {
        out.extend_from_slice(&word.to_le_bytes());
    }
    for qword in [off, va, va, fsz, msz, align] {
        out.extend_from_slice(&qword.to_le_bytes());
    }
    out.try_into().unwrap()
}

fn encode_symtab(value: u64, size: u64) -> Vec<u8> {
    let mut sym = vec![0u8; 24];
    sym.extend_from_slice(&1u32.to_le_bytes());
    sym.push((STB_GLOBAL << 4) | (STT_FUNC & 0x0f));
    sym.push(0);
    sym.extend_from_slice(&1u16.to_le_bytes());
    sym.extend_from_slice(&value.to_le_bytes());
    sym.extend_from_slice(&size.to_le_bytes());
    sym
}

fn build_elf(e_type: u16, machine: u16, phdrs: &[[u8; 56]], mut secs: Vec<Sec>) -> Vec<u8> {
    let mut shstr = vec![0u8];
    let mut names = vec![0u32];
    for item in &secs {
        names.push(shstr.len() as u32);
        shstr.extend_from_slice(item.0.as_bytes());
        shstr.push(0);
    }
    names.push(shstr.len() as u32);
    shstr.extend_from_slice(b".shstrtab\0");
    secs.push(Sec(".shstrtab", SHT_STRTAB, 0, 0, None, shstr));

    let phoff = if phdrs.is_empty() { 0u64 } else { 64u64 };
    let mut buf = vec![0u8; 64 + phdrs.len() * 56];
    for (idx, raw) in phdrs.iter().enumerate() {
        buf[64 + idx * 56..64 + (idx + 1) * 56].copy_from_slice(raw);
    }
    let mut offs = vec![0u64; secs.len()];
    for (idx, item) in secs.iter().enumerate() {
        let off = item.4.unwrap_or_else(|| {
            buf.resize((buf.len() + 7) & !7, 0);
            buf.len()
        });
        if buf.len() < off + item.5.len() {
            buf.resize(off + item.5.len(), 0);
        }
        buf[off..off + item.5.len()].copy_from_slice(&item.5);
        offs[idx] = off as u64;
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (idx, item) in secs.iter().enumerate() {
        let (link_info, ent) = match item.1 {
            SHT_SYMTAB => ((1u64 << 32) | 3, 24),
            SHT_DYNAMIC => (0, 16),
            _ => (0, 0),
        };
        for word in [names[idx + 1], item.1] {
            buf.extend_from_slice(&word.to_le_bytes());
        }
        for qword in [item.2, item.3, offs[idx], item.5.len() as u64, link_info, 8, ent] {
            buf.extend_from_slice(&qword.to_le_bytes());
        }
    }
    buf[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    for (idx, val) in [e_type, machine, 1, 0].iter().enumerate() {
        buf[16 + idx * 2..18 + idx * 2].copy_from_slice(&val.to_le_bytes());
    }
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    for (idx, val) in [0x1000u64, phoff, shoff].iter().enumerate() {
        buf[24 + idx * 8..32 + idx * 8].copy_from_slice(&val.to_le_bytes());
    }
    let phent = if phdrs.is_empty() { 0u16 } else { 56u16 };
    let words = [64u16, phent, phdrs.len() as u16, 64, (secs.len() + 1) as u16, secs.len() as u16];
    for (idx, val) in words.iter().enumerate() {
        buf[52 + idx * 2..54 + idx * 2].copy_from_slice(&val.to_le_bytes());
    }
    buf
}

fn elf_img(e_type: u16, arch: u16, code: &[u8], phdrs: &[[u8; 56]], extra: Vec<Sec>) -> Vec<u8> {
    let (va, off) = if e_type == ET_REL { (0, None) } else { (0x1000, Some(0x1000)) };
    let mut secs = vec![
        Sec(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, va, off, code.to_vec()),
        Sec(".symtab", SHT_SYMTAB, 0, 0, None, encode_symtab(va, code.len() as u64)),
        Sec(".strtab", SHT_STRTAB, 0, 0, None, b"\0target_fn\0".to_vec()),
    ];
    secs.extend(extra);
    build_elf(e_type, arch, phdrs, secs)
}

fn x86_exec(code: &[u8], phdrs: &[[u8; 56]]) -> Vec<u8> {
    elf_img(ET_EXEC, EM_X86_64, code, phdrs, vec![])
}

fn run_audit(linked: &[u8], obj: &[u8], cfg: &AuditConfig, allow_syscalls: bool) -> AuditReport {
    let manifest = Manifest {
        schema_version: SCHEMA_VERSION,
        symbols: vec![ManifestSymbol {
            name: "target_fn".to_owned(),
            object: Some("unit.o".to_owned()),
            allow_syscalls,
        }],
    };
    let inputs = [ObjectInput { label: "unit.o".to_owned(), bytes: obj }];
    audit_elf(linked, &inputs, &manifest, cfg).unwrap()
}

fn expect_finding(
    linked: &[u8],
    obj: &[u8],
    cfg: &AuditConfig,
    code: &str,
    needle: &str,
) -> AuditReport {
    let report = run_audit(linked, obj, cfg, false);
    assert!(
        report.findings.iter().any(|item| item.code == code && item.message.contains(needle)),
        "expected {code} containing {needle:?}, got: {:?}",
        report.findings
    );
    report
}

#[test]
fn wx_and_load_segment_validation_edges() {
    let cfg = AuditConfig { allow_missing_gnu_stack: true, ..AuditConfig::default() };
    let code = [0xc3u8];
    let obj_x86 = elf_img(ET_REL, EM_X86_64, &code, &[], vec![]);

    let empty_bin = x86_exec(&code, &[]);
    assert!(
        !expect_finding(&empty_bin, &obj_x86, &cfg, "LOAD_SEGMENT_INVALID", "no PT_LOAD").wx_ok
    );

    let wx_bin =
        x86_exec(&code, &[phdr(PT_LOAD, PF_R | PF_W | PF_X, 0x1000, 0x1000, 1, 1, 0x1000)]);
    assert!(!expect_finding(&wx_bin, &obj_x86, &cfg, "WX_VIOLATION", "both PF_W and PF_X").wx_ok);

    let rx_ok = phdr(PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 1, 1, 0x1000);
    for (needle, bad_seg) in [
        ("invalid file or memory", phdr(PT_LOAD, PF_R, 0x1000, 0x2000, 0x9000, 0x9000, 0x1000)),
        ("invalid file or memory", phdr(PT_LOAD, PF_R, 0x1000, 0x2000, 0x10, 0x8, 0x1000)),
        ("invalid file or memory", phdr(PT_LOAD, PF_R, 0x1000, u64::MAX - 4, 0, 16, 0x1000)),
        ("not a power of two", phdr(PT_LOAD, PF_R, 0x1000, 0x2000, 1, 1, 3)),
        ("not congruent", phdr(PT_LOAD, PF_R, 0x1000, 0x2001, 1, 1, 0x1000)),
        ("overflows u64", phdr(PT_LOAD, PF_R, 0x800, u64::MAX - 0x7ff, 0, 0x7ff, 0x1000)),
    ] {
        let bin = x86_exec(&code, &[rx_ok, bad_seg]);
        assert!(!expect_finding(&bin, &obj_x86, &cfg, "LOAD_SEGMENT_INVALID", needle).wx_ok);
    }

    let ov_bin = x86_exec(&code, &[rx_ok, phdr(PT_LOAD, PF_R, 0x800, 0x1800, 1, 1, 0x1000)]);
    let ov_rep =
        expect_finding(&ov_bin, &obj_x86, &cfg, "LOAD_SEGMENT_OVERLAP", "overlap PT_LOAD[0]");
    assert!(ov_rep.findings.iter().all(|item| item.code != "LOAD_SEGMENT_INVALID"));

    // 0x2000 spacing passes on x86-64 (4 KiB) but overlaps on AArch64 (64 KiB).
    let arm_nop = 0xd503_201fu32.to_le_bytes();
    let segs_2k = [
        phdr(PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 4, 4, 0x1000),
        phdr(PT_LOAD, PF_R | PF_W, 0x3000, 0x3000, 4, 4, 0x1000),
    ];
    for (arch, should_overlap) in [(EM_X86_64, false), (EM_AARCH64, true)] {
        let data = vec![rw_sec(".data", SHT_PROGBITS, 0x3000, vec![1; 4])];
        let bin = elf_img(ET_EXEC, arch, &arm_nop, &segs_2k, data);
        let obj = elf_img(ET_REL, arch, &arm_nop, &[], vec![]);
        if should_overlap {
            let rep =
                expect_finding(&bin, &obj, &cfg, "LOAD_SEGMENT_OVERLAP", "granularity 0x10000");
            assert!(!rep.wx_ok);
        } else {
            let rep = run_audit(&bin, &obj, &cfg, false);
            assert!(rep.wx_ok && rep.passed(), "{:?}", rep.findings);
        }
    }
}

#[test]
fn gnu_stack_and_relro_validation_edges() {
    let code = [0xc3u8];
    let obj = elf_img(ET_REL, EM_X86_64, &code, &[], vec![]);
    let rx_load = phdr(PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 1, 1, 0x1000);
    let rw_stack = phdr(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16);
    let strict = AuditConfig::default();

    let no_stack = x86_exec(&code, &[rx_load]);
    assert!(
        !expect_finding(&no_stack, &obj, &strict, "GNU_STACK_MISSING", "--allow-missing-gnu-stack")
            .gnu_stack_ok
    );
    let opt_out = AuditConfig { allow_missing_gnu_stack: true, ..AuditConfig::default() };
    assert!(run_audit(&no_stack, &obj, &opt_out, false).gnu_stack_ok);

    let dup_stack = x86_exec(&code, &[rx_load, rw_stack, rw_stack]);
    assert!(
        !expect_finding(&dup_stack, &obj, &strict, "GNU_STACK_DUPLICATE", "2 PT_GNU_STACK")
            .gnu_stack_ok
    );

    let x_stack = phdr(PT_GNU_STACK, PF_R | PF_W | PF_X, 0, 0, 0, 0, 16);
    let exec_bin = x86_exec(&code, &[rx_load, x_stack]);
    assert!(!expect_finding(&exec_bin, &obj, &strict, "GNU_STACK_EXECUTABLE", "PF_X").gnu_stack_ok);

    let relro_cfg = AuditConfig { require_relro: true, ..AuditConfig::default() };
    let clean_stack = x86_exec(&code, &[rx_load, rw_stack]);
    let rep_no_relro = run_audit(&clean_stack, &obj, &strict, false);
    assert!(rep_no_relro.gnu_stack_ok && !rep_no_relro.relro.present && rep_no_relro.passed());
    expect_finding(&clean_stack, &obj, &relro_cfg, "RELRO_MISSING", "--require-relro");

    let relro_ph = phdr(PT_GNU_RELRO, PF_R, 0x2000, 0x2000, 0x1000, 0x1000, 1);
    let rw_load = phdr(PT_LOAD, PF_R | PF_W, 0x2000, 0x2000, 0x1050, 0x2000, 0x1000);
    let pad = vec![rw_sec(".pad", SHT_PROGBITS, 0x3000, vec![0; 0x50])];
    let dup_phs = [rx_load, rw_load, rw_stack, relro_ph, relro_ph];
    let dup_bin = elf_img(ET_EXEC, EM_X86_64, &code, &dup_phs, pad);
    expect_finding(&dup_bin, &obj, &relro_cfg, "RELRO_DUPLICATE", "2 PT_GNU_RELRO");

    let outside = phdr(PT_GNU_RELRO, PF_R, 0, 0x9000_0000, 0x1000, 0x1000, 1);
    let arm_relro = phdr(PT_GNU_RELRO, PF_R, 0x20000, 0x20000, 0x2000, 0x2000, 1);
    for (needle, arch, bad_relro) in [
        ("overflows u64", EM_X86_64, phdr(PT_GNU_RELRO, PF_R, 0, u64::MAX - 4, 0, 16, 1)),
        ("protects 0 bytes", EM_X86_64, phdr(PT_GNU_RELRO, PF_R, 0x2000, 0x2000, 0, 0, 1)),
        ("lies outside PT_LOAD", EM_X86_64, outside),
        ("granularity 0x10000", EM_AARCH64, arm_relro),
    ] {
        let insn =
            if arch == EM_AARCH64 { 0xd503_201fu32.to_le_bytes().to_vec() } else { vec![0xc3] };
        let (n, va) = (insn.len() as u64, if arch == EM_AARCH64 { 0x20000 } else { 0x2000 });
        let phs = [
            phdr(PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, n, n, 0x1000),
            phdr(PT_LOAD, PF_R | PF_W, va, va, 0x2000, 0x4000, 0x1000),
            rw_stack,
            bad_relro,
        ];
        let rw_s = vec![rw_sec(".rw", SHT_PROGBITS, va, vec![0; 0x2000])];
        let bin = elf_img(ET_EXEC, arch, &insn, &phs, rw_s);
        let rel = elf_img(ET_REL, arch, &insn, &[], vec![]);
        let rep = expect_finding(&bin, &rel, &relro_cfg, "RELRO_INVALID", needle);
        assert!(
            rep.findings.iter().all(|item| !item.code.starts_with("LOAD_SEGMENT_")),
            "{:?}",
            rep.findings
        );
        assert!(rep.findings.iter().all(|item| item.code == "RELRO_INVALID"), "{:?}", rep.findings);
    }

    // Check full RELRO vs uncovered .got, missing .got, .got.plt, and .dynamic.
    let dyn_raw: Vec<u8> =
        [DT_BIND_NOW as u64, 0, DT_NULL as u64, 0].iter().flat_map(|w| w.to_le_bytes()).collect();
    let mk_dyn = |dyn_va: u64, got_va: u64, gotplt_va: u64, has_got: bool| {
        let mut secs = vec![rw_sec(".dynamic", SHT_DYNAMIC, dyn_va, dyn_raw.clone())];
        if has_got {
            secs.push(rw_sec(".got", SHT_PROGBITS, got_va, vec![0; 8]));
        }
        secs.push(rw_sec(".got.plt", SHT_PROGBITS, gotplt_va, vec![0; 8]));
        let end =
            (dyn_va as usize + dyn_raw.len()).max(got_va as usize + 8).max(gotplt_va as usize + 8);
        let (sz, rw_fsz) = (dyn_raw.len() as u64, end as u64 - 0x2000);
        let dyn_ph = phdr(PT_DYNAMIC, PF_R | PF_W, dyn_va, dyn_va, sz, sz, 8);
        let rw_seg = phdr(PT_LOAD, PF_R | PF_W, 0x2000, 0x2000, rw_fsz, 0x2000, 0x1000);
        elf_img(ET_EXEC, EM_X86_64, &code, &[rx_load, rw_seg, rw_stack, dyn_ph, relro_ph], secs)
    };
    let clean_relro = run_audit(&mk_dyn(0x2000, 0x2020, 0x2030, true), &obj, &relro_cfg, false);
    assert!(clean_relro.passed() && clean_relro.relro.present, "{:?}", clean_relro.findings);
    assert_eq!(clean_relro.relro.effective_end, Some(0x3000));
    let (cov_got, cov_dyn) = (clean_relro.relro.covers_got, clean_relro.relro.covers_dynamic);
    assert_eq!((cov_got, cov_dyn), (Some(true), Some(true)));
    for (dyn_va, got_va, gotplt_va, has_got, finding, needle) in [
        (0x2000, 0x3000, 0x2030, true, "RELRO_GOT_UNCOVERED", ".got section is missing"),
        (0x2000, 0x2020, 0x2030, false, "RELRO_GOT_UNCOVERED", ".got section is missing"),
        (0x2000, 0x2020, 0x3000, true, "RELRO_GOT_UNCOVERED", ".got.plt is not covered"),
        (0x3000, 0x2020, 0x2030, true, "RELRO_DYNAMIC_UNCOVERED", "PT_DYNAMIC / .dynamic"),
    ] {
        let bin = mk_dyn(dyn_va, got_va, gotplt_va, has_got);
        expect_finding(&bin, &obj, &relro_cfg, finding, needle);
    }
}

#[test]
fn forbidden_syscall_scanning_edges() {
    let cfg = AuditConfig { allow_missing_gnu_stack: true, ..AuditConfig::default() };
    for (bytes, needle) in [
        (&[0x0fu8, 0x05, 0xc3][..], "syscall (0f 05)"),
        (&[0x0fu8, 0x34, 0xc3][..], "sysenter (0f 34)"),
        (&[0xcdu8, 0x80, 0xc3][..], "int 0x80 (cd 80)"),
    ] {
        let obj = elf_img(ET_REL, EM_X86_64, bytes, &[], vec![]);
        let len = bytes.len() as u64;
        let bin = x86_exec(bytes, &[phdr(PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, len, len, 0x1000)]);
        expect_finding(&bin, &obj, &cfg, "FORBIDDEN_SYSCALL_INSN", needle);
        assert!(run_audit(&bin, &obj, &cfg, true).passed());
    }

    let svc0 = 0xd400_0001u32.to_le_bytes();
    let svc80 = 0xd400_1001u32.to_le_bytes();
    let brk0 = 0xd420_0000u32.to_le_bytes();
    let arm_rx = phdr(PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 4, 4, 0x1000);
    for (insn, needle) in [
        (&svc0[..], Some("AArch64 svc (0xd4000001)")),
        (&svc80[..], Some("AArch64 svc (0xd4001001)")),
        (&brk0[..], None),
    ] {
        let obj = elf_img(ET_REL, EM_AARCH64, insn, &[], vec![]);
        let bin = elf_img(ET_EXEC, EM_AARCH64, insn, &[arm_rx], vec![]);
        if let Some(expected) = needle {
            expect_finding(&bin, &obj, &cfg, "FORBIDDEN_SYSCALL_INSN", expected);
        } else {
            let rep = run_audit(&bin, &obj, &cfg, false);
            assert!(rep.passed(), "{:?}", rep.findings);
        }
    }
}

#[test]
fn fat_lto_section_rejection_edges() {
    let cfg = AuditConfig { allow_missing_gnu_stack: true, ..AuditConfig::default() };
    let code = [0xc3u8];
    let bin = x86_exec(&code, &[phdr(PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 1, 1, 0x1000)]);
    let obj_with = |sec_name, sh_type| {
        elf_img(ET_REL, EM_X86_64, &code, &[], vec![Sec(sec_name, sh_type, 0, 0, None, vec![1, 2])])
    };
    for (sec_name, sh_type) in [
        (".custom_lto_type", SHT_LLVM_LTO),
        (".llvm.lto", SHT_PROGBITS),
        (".llvm.lto.foo", SHT_PROGBITS),
        (".gnu.lto_main", SHT_PROGBITS),
        (".gnu.debuglto_x", SHT_PROGBITS),
        (".llvmbc", SHT_PROGBITS),
        (".llvmcmd", SHT_PROGBITS),
    ] {
        let obj = obj_with(sec_name, sh_type);
        expect_finding(&bin, &obj, &cfg, "FAT_LTO_OBJECT", sec_name);
        expect_finding(&bin, &obj, &cfg, "FAT_LTO_OBJECT", "FatLTO/bitcode section");
    }
    assert!(run_audit(&bin, &obj_with(".note.custom", SHT_PROGBITS), &cfg, false).passed());
}
