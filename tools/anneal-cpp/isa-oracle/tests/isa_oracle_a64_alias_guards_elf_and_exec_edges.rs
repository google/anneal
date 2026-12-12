// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_isa_oracle` covering AArch64 alias encoding masks
//! and operand guards, x86-64 canonical mnemonics, AArch64 `cmn`/`negs`/`mvn`
//! zero/SP parity, ELF64 section header guards, cross-vendor stepped audits,
//! and CLI `--section` forwarding.

#![forbid(unsafe_code)]

use std::{
    fs::{self, DirBuilder},
    io::ErrorKind,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_isa_oracle::{
    assemble_batch_report, canonicalize_x86_mnemonic, compare_against_lean, compare_disassemblers,
    exec::{audit_cross_vendor, default_exec_corpus, LeanExecOutcome},
    lean::parse_lean_batch_output,
    mnemonics_equivalent,
    objdump::{build_minimal_elf64, extract_elf64_section},
    Arch, BatchReport, CaseExpectation, CaseReport, DisasmAgreement, DisasmInsn, DisasmLeg,
    InsnVerdictKind, LeanDecodeStatus, LeanInsn, LegComparison, X86DecoderLane,
};

static NEXT_DIR_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let mut builder = DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        for _ in 0..64 {
            let id = NEXT_DIR_ID.fetch_add(1, Ordering::Relaxed);
            let name = format!("anneal-isa-oracle-{tag}-{}-{id}", std::process::id());
            let path = std::env::temp_dir().join(name);
            match builder.create(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("create exclusive temp dir {}: {e}", path.display()),
            }
        }
        panic!("exhausted 64 attempts creating exclusive temp dir");
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(unix)]
fn write_executable_atomic(dir: &Path, name: &str, body: &str) -> PathBuf {
    use std::os::unix::fs::PermissionsExt;
    let tmp = dir.join(format!(".{name}.tmp"));
    let final_path = dir.join(name);
    fs::write(&tmp, body).expect("write temp script");
    fs::set_permissions(&tmp, fs::Permissions::from_mode(0o755)).expect("chmod script");
    fs::rename(&tmp, &final_path).expect("rename script");
    final_path
}

fn le(word: u32) -> Vec<u8> {
    word.to_le_bytes().to_vec()
}

fn disasm_insn(offset: u64, bytes: Vec<u8>, mnemonic: &str, operands: &str) -> DisasmInsn {
    DisasmInsn {
        offset,
        bytes,
        mnemonic: mnemonic.to_string(),
        operands: operands.to_string(),
        is_bad: false,
        locked: false,
    }
}

fn lean_ok(mnemonic: &str, detail: &str) -> LeanDecodeStatus {
    LeanDecodeStatus::Ok(vec![LeanInsn {
        offset: 0,
        len: 4,
        mnemonic: mnemonic.to_string(),
        detail: detail.to_string(),
    }])
}

fn leg_summary(leg: DisasmLeg, available: bool, count: usize) -> LegComparison {
    LegComparison {
        leg,
        available,
        error: (!available).then(|| "unavailable".to_string()),
        disasm_insn_count: count,
        lean_stream_ok: available,
        stream_boundary_agree: available,
        stream_all_match: available,
        matched_insns: count,
        fail_closed_gaps: 0,
        mismatches: 0,
        verdicts: Vec::new(),
    }
}

#[test]
fn a64_alias_encoding_masks_and_x86_canonical_edges() {
    let eq_a64 = |lm, dm, ops, w: u32| mnemonics_equivalent(Arch::AArch64, lm, "", dm, ops, &le(w));

    // `msub`/`mneg` requires both `o0 = 1` and `Ra = WZR/XZR`.
    assert!(eq_a64("msub", "mneg", "w0, w1, w2", 0x1B02_FC20));
    assert!(!eq_a64("msub", "mneg", "w0, w1, w2", 0x1B02_8C20));
    assert!(!eq_a64("msub", "mneg", "w0, w1, w2", 0x1B02_7C20));

    // `trap`/`brk` and `trap`/`hlt` require matching word and one `#imm` op.
    assert!(eq_a64("trap", "brk", "#1", 0xD420_0020));
    assert!(!eq_a64("trap", "brk", "x0", 0xD420_0020));
    assert!(!eq_a64("trap", "brk", "#1, #2", 0xD420_0020));

    assert!(eq_a64("trap", "hlt", "#0", 0xD440_0000));
    assert!(!eq_a64("trap", "hlt", "x0", 0xD440_0000));
    assert!(!eq_a64("trap", "hlt", "#0, #1", 0xD440_0000));

    // `csinv` (`cinv`/`csetm`), `csneg` (`cneg`), and `orn` (`mvn`) masks.
    assert!(eq_a64("csinv", "csetm", "w0, eq", 0x5A81_0020));
    assert!(!eq_a64("csinv", "cinv", "w0, eq", 0x1A82_0020));
    assert!(!eq_a64("csinv", "csetm", "w0, eq", 0x1A82_0020));
    assert!(eq_a64("csneg", "cneg", "w0, w1, ne", 0x5A81_0420));
    assert!(!eq_a64("csneg", "cneg", "w0, w1, eq", 0x5A82_0020));
    assert!(eq_a64("orn", "mvn", "w0, w2", 0x2A22_03E0));
    assert!(!eq_a64("orn", "mvn", "w0, w2", 0x2A22_0020));

    // `orr`/`mov` immediate form requires 2 operands with immediate `op1`.
    assert!(eq_a64("orr", "mov", "w0, #1", 0x3200_03E0));
    assert!(!eq_a64("orr", "mov", "w0, w1", 0x3200_03E0));
    assert!(!eq_a64("orr", "mov", "w0, #1, #2", 0x3200_03E0));

    // `add`/`mov` SP alias requires SP in disassembler operands as well.
    assert!(eq_a64("add", "mov", "x0, sp", 0x9100_03E0));
    assert!(!eq_a64("add", "mov", "x0, x1", 0x9100_03E0));

    // Conditional branch carry aliases require `B.cond` (`0x5400_0000`).
    assert!(eq_a64("b.cs", "b.hs", "0x10", 0x5400_0002));
    assert!(eq_a64("b.cc", "b.lo", "0x10", 0x5400_0003));
    assert!(!eq_a64("b.cs", "b.hs", "0x10", 0x0B02_0020));
    assert!(!eq_a64("b.cc", "b.lo", "0x10", 0x0B02_0020));

    // x86-64 canonical aliases (`sal`, `movslq`, `jnc`, `jnae`, `cmovpo`).
    assert_eq!(canonicalize_x86_mnemonic("SAL"), "shl");
    assert_eq!(canonicalize_x86_mnemonic("movslq"), "movsxd");
    assert_eq!(canonicalize_x86_mnemonic("jnc"), "jae");
    assert_eq!(canonicalize_x86_mnemonic("jnae"), "jb");
    assert_eq!(canonicalize_x86_mnemonic("cmovpo"), "cmovnp");
    assert!(mnemonics_equivalent(Arch::X86_64, "shl", "", "sal", "eax, 1", &[0xD1, 0xE0]));
    assert!(mnemonics_equivalent(
        Arch::X86_64,
        "movsxd",
        "",
        "movslq",
        "%eax, %rax",
        &[0x48, 0x63, 0xC0]
    ));
    assert!(mnemonics_equivalent(Arch::X86_64, "int3", "", "int", " 3 ", &[0xCC]));
    assert!(!mnemonics_equivalent(Arch::X86_64, "int3", "", "int", "0x80", &[0xCD, 0x80]));
}

#[test]
fn a64_detail_parity_cmn_negs_mvn_and_report_edges() {
    let cmp_a64 = |disasm: &[DisasmInsn], status: &LeanDecodeStatus| {
        compare_against_lean(Arch::AArch64, DisasmLeg::LlvmObjdump, disasm, Some(status), &[])
    };

    // `cmn sp, #0` must enforce `rn=sp` in addition to `rd=zr`.
    let cmn_disasm = [disasm_insn(0, le(0xB100_03FF), "cmn", "sp, #0")];
    assert_eq!(cmp_a64(&cmn_disasm, &lean_ok("adds", "rd=zr,rn=sp")).mismatches, 0);
    let cmn_cmp = cmp_a64(&cmn_disasm, &lean_ok("adds", "rd=zr"));
    assert_eq!(cmn_cmp.mismatches, 1);
    assert_eq!(cmn_cmp.verdicts[0].kind, InsnVerdictKind::DetailMismatch);
    assert!(cmn_cmp.verdicts[0].note.contains("rn=sp"), "note={}", cmn_cmp.verdicts[0].note);

    // `negs xzr, x0` (`subs`) and `mvn xzr, x0` (`orn`) must enforce `rd=zr`.
    for (lean_mn, dis_mn, word) in
        [("subs", "negs", 0xEB00_03FFu32), ("orn", "mvn", 0xAA20_03FFu32)]
    {
        let insns = [disasm_insn(0, le(word), dis_mn, "xzr, x0")];
        assert_eq!(cmp_a64(&insns, &lean_ok(lean_mn, "rd=zr")).mismatches, 0);
        let cmp = cmp_a64(&insns, &lean_ok(lean_mn, ""));
        assert_eq!(cmp.mismatches, 1);
        assert_eq!(cmp.verdicts[0].kind, InsnVerdictKind::DetailMismatch);
        assert!(cmp.verdicts[0].note.contains("rd=zr"), "note={}", cmp.verdicts[0].note);
    }

    // Symmetric `xchg ax,ax` (LLVM) vs `nop` (GNU) on `66 90`.
    let x86_nop = compare_disassemblers(
        Arch::X86_64,
        Some(&[disasm_insn(0, vec![0x66, 0x90], "xchg", "ax, ax")]),
        Some(&[disasm_insn(0, vec![0x66, 0x90], "nop", "")]),
    );
    assert!(x86_nop.compared && x86_nop.boundaries_agree && x86_nop.mnemonics_agree);

    // `assemble_batch_report` counts GNU leg when LLVM is unavailable.
    let batch = assemble_batch_report(
        vec![CaseReport {
            id: "gnu_fallback".to_string(),
            description: "gnu only".to_string(),
            arch: Arch::X86_64,
            x86_lane: X86DecoderLane::WordSimd,
            byte_len: 1,
            bytes_hex: "90".to_string(),
            expectation: CaseExpectation::ReportGaps,
            expectation_ok: true,
            expectation_error: None,
            lean_stream_status: None,
            disasm_agreement: DisasmAgreement {
                compared: false,
                boundaries_agree: false,
                mnemonics_agree: false,
                differences: Vec::new(),
            },
            legs: vec![
                leg_summary(DisasmLeg::LlvmObjdump, false, 0),
                leg_summary(DisasmLeg::GnuObjdump, true, 1),
            ],
        }],
        0,
    );
    assert!(batch.passed);
    assert_eq!(batch.total_insns_checked, 1);
    assert_eq!(batch.total_matched_insns, 1);
}

#[test]
fn lean_batch_trailing_space_and_elf64_header_guards() {
    let parsed = parse_lean_batch_output("ORACLE|c0_stream|OK \n").expect("trailing space OK");
    assert_eq!(parsed.get("c0_stream"), Some(&LeanDecodeStatus::Ok(Vec::new())));

    let base_elf = build_minimal_elf64(Arch::X86_64, &[0x90]);

    // Reject ELF32 (`EI_CLASS = 1`) even when `EI_DATA = 1`.
    let mut elf32 = base_elf.clone();
    elf32[4] = 1;
    let err_cls = extract_elf64_section(&elf32, ".text").unwrap_err();
    assert!(err_cls.contains("only 64-bit little-endian"), "err={err_cls}");

    // Reject `e_shstrndx >= e_shnum`.
    let mut bad_shstrndx = base_elf.clone();
    let shnum_bytes = [bad_shstrndx[60], bad_shstrndx[61]];
    bad_shstrndx[62..64].copy_from_slice(&shnum_bytes);
    let err_idx = extract_elf64_section(&bad_shstrndx, ".text").unwrap_err();
    assert!(err_idx.contains("missing valid section header table"), "err={err_idx}");

    // Reject `.shstrtab` marked `SHT_NOBITS` (`sh_type = 8`).
    let mut nobits_shstr = base_elf;
    let e_shoff = u64::from_le_bytes(nobits_shstr[40..48].try_into().unwrap()) as usize;
    let e_shentsize = usize::from(u16::from_le_bytes(nobits_shstr[58..60].try_into().unwrap()));
    let e_shstrndx = usize::from(u16::from_le_bytes(nobits_shstr[62..64].try_into().unwrap()));
    let shstr_type_off = e_shoff + e_shstrndx * e_shentsize + 4;
    nobits_shstr[shstr_type_off..shstr_type_off + 4].copy_from_slice(&8u32.to_le_bytes());
    let err_nobits = extract_elf64_section(&nobits_shstr, ".text").unwrap_err();
    assert!(err_nobits.contains(".shstrtab is SHT_NOBITS"), "err={err_nobits}");
}

#[test]
fn exec_cross_vendor_audits_stepped_multi_vendor_defects() {
    let base_rec = default_exec_corpus().into_iter().next().expect("corpus[0]");
    let mut intel_rec = base_rec.clone();
    intel_rec.vendor = "intel".to_string();
    let mut amd_rec = base_rec;
    amd_rec.vendor = "amd".to_string();
    amd_rec.observed.as_mut().expect("observed").regs[0] = 999;

    let stepped = LeanExecOutcome::Stepped {
        rip_rel: 3,
        halted: false,
        flags: 0,
        undef_flags: 0,
        regs: intel_rec.observed.as_ref().expect("observed").regs,
        mem: Vec::new(),
        oob_access: false,
    };
    let summary = audit_cross_vendor(&[intel_rec, amd_rec], &[stepped.clone(), stepped])
        .expect("audit_cross_vendor");
    assert_eq!(summary.shared_cases, 1);
    assert_eq!(summary.shared_cases_unaudited, 0);
    assert_eq!(summary.defined_defects.len(), 1);
    assert!(summary.defined_defects[0].detail.contains("GPR post-state differs"));
}

#[cfg(unix)]
#[test]
fn cli_elf_section_flag_selects_custom_section() {
    let dir = TempDir::new("cli-section");
    let fake_objdump = write_executable_atomic(
        &dir.0,
        "fake-objdump",
        "#!/bin/sh\nprintf '  0:\\t90\\tnop\\n'\nexit 0\n",
    );
    let mut elf = build_minimal_elf64(Arch::X86_64, &[0x90]);
    let pos = elf.windows(6).position(|w| w == b".text\0").expect(".text entry in .shstrtab");
    elf[pos..pos + 6].copy_from_slice(b".cust\0");
    let elf_path = dir.0.join("custom.elf");
    fs::write(&elf_path, &elf).expect("write elf");

    let bin = env!("CARGO_BIN_EXE_anneal-isa-oracle");
    let ok_out = Command::new(bin)
        .args([
            "--elf",
            elf_path.to_str().unwrap(),
            "--section",
            ".cust",
            "--disasm-only",
            "--llvm-objdump",
            fake_objdump.to_str().unwrap(),
            "--gnu-objdump",
            fake_objdump.to_str().unwrap(),
        ])
        .output()
        .expect("run anneal-isa-oracle --section .cust");
    assert_eq!(ok_out.status.code(), Some(0), "stderr={}", String::from_utf8_lossy(&ok_out.stderr));
    let report: BatchReport = serde_json::from_slice(&ok_out.stdout).expect("parse BatchReport");
    assert!(report.passed);
    assert!(report.cases[0].id.ends_with(":.cust"));

    let missing_out = Command::new(bin)
        .args([
            "--elf",
            elf_path.to_str().unwrap(),
            "--disasm-only",
            "--llvm-objdump",
            fake_objdump.to_str().unwrap(),
            "--gnu-objdump",
            fake_objdump.to_str().unwrap(),
        ])
        .output()
        .expect("run default .text on custom elf");
    assert_eq!(missing_out.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&missing_out.stderr).contains("section `.text` not found"));
}
