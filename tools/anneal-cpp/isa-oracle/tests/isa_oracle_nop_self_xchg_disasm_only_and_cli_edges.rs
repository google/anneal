// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-isa-oracle`: x86-64 `0x90`
//! accumulator self-exchange detection, `--disasm-only` leg/batch reporting,
//! and `exec` / top-level CLI validation exits.

#![forbid(unsafe_code)]

use std::{
    fs::{self, DirBuilder},
    io::ErrorKind,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_isa_oracle::{
    assemble_batch_report, evaluate_case_expectation, is_x86_nop_90_encoding, is_x86_nop_self_xchg,
    record_disasm_only_leg, Arch, BatchReport, CaseExpectation, CaseReport, CaseSpec,
    DisasmAgreement, DisasmInsn, DisasmLeg, InsnVerdictKind, LegComparison, OracleGatePolicy,
    X86DecoderLane,
};

static NEXT_TEMP_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let seq = NEXT_TEMP_ID.fetch_add(1, Ordering::Relaxed);
            let candidate = base.join(format!("isa-oracle-{tag}-{}-{seq}", std::process::id()));
            match DirBuilder::new().create(&candidate) {
                Ok(()) => return Self(candidate),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("cannot create {}: {e}", candidate.display()),
            }
        }
        panic!("exhausted temporary directory names");
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn disasm(offset: u64, bytes: &[u8], mnemonic: &str, operands: &str) -> DisasmInsn {
    DisasmInsn {
        offset,
        bytes: bytes.to_vec(),
        mnemonic: mnemonic.to_string(),
        operands: operands.to_string(),
        locked: false,
        is_bad: false,
    }
}

fn run_oracle(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_anneal-isa-oracle")).args(args).output().unwrap()
}

fn assert_cli_err(args: &[&str], needle: &str) {
    let out = run_oracle(args);
    assert_eq!(out.status.code(), Some(2), "{args:?}: {out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains(needle), "{args:?}: expected {needle:?} in {stderr}");
}

#[test]
fn x86_nop_self_xchg_and_90_encoding_reject_modrm_and_rex_b() {
    for nop_bytes in [
        &[0x90][..],
        &[0x66, 0x90],
        &[0x48, 0x90],
        &[0x66, 0x48, 0x90],
        &[0xF3, 0x90],
        &[0x40, 0x90],
        &[0x67, 0x4C, 0x90],
    ] {
        assert!(is_x86_nop_90_encoding(nop_bytes), "expected 0x90 nop: {nop_bytes:02x?}");
    }

    for non_nop in [
        &[][..],
        &[0x48],
        &[0x90, 0x90],
        &[0x87, 0xC0],
        &[0x48, 0x87, 0xC0],
        &[0x66, 0x87, 0xC0],
        &[0x41, 0x90],
        &[0x49, 0x90],
        &[0x4F, 0x90],
        &[0x66, 0x41, 0x90],
    ] {
        assert!(!is_x86_nop_90_encoding(non_nop), "unexpected 0x90 nop: {non_nop:02x?}");
    }

    for (mnemonic, operands, bytes) in [
        ("xchg", "ax,ax", &[0x66, 0x90][..]),
        ("XCHG", "eax, eax", &[0x90]),
        (" xchg ", " rax , rax ", &[0x48, 0x90]),
        ("xchg", "ax, ax", &[0x66, 0x48, 0x90]),
    ] {
        assert!(
            is_x86_nop_self_xchg(mnemonic, operands, bytes),
            "expected nop self-xchg: {mnemonic} {operands} {bytes:02x?}"
        );
    }

    // Reject ModR/M `87 c0` (32-bit zero-extends rax), `REX.B`, and others.
    for (mnemonic, operands, bytes) in [
        ("xchg", "eax, eax", &[0x87, 0xC0][..]),
        ("xchg", "rax, rax", &[0x48, 0x87, 0xC0]),
        ("xchg", "ax, ax", &[0x66, 0x87, 0xC0]),
        ("xchg", "eax, eax", &[0x41, 0x90]),
        ("xchg", "rax, rax", &[0x49, 0x90]),
        ("xchg", "ecx, eax", &[0x90]),
        ("xchg", "rax, rcx", &[0x48, 0x90]),
        ("xchg", "eax", &[0x90]),
        ("xchg", "", &[0x90]),
        ("nop", "eax, eax", &[0x90]),
    ] {
        assert!(
            !is_x86_nop_self_xchg(mnemonic, operands, bytes),
            "unexpected nop self-xchg: {mnemonic} {operands} {bytes:02x?}"
        );
    }
}

#[test]
fn disasm_only_leg_evaluation_and_batch_aggregation_edges() {
    let insns = [disasm(0, &[0x90], "nop", ""), disasm(1, &[0x48, 0x89, 0xE5], "mov", "rbp, rsp")];
    let llvm_leg = record_disasm_only_leg(DisasmLeg::LlvmObjdump, &insns);
    assert!(llvm_leg.available);
    assert_eq!(llvm_leg.disasm_insn_count, 2);
    assert_eq!((llvm_leg.matched_insns, llvm_leg.fail_closed_gaps, llvm_leg.mismatches), (0, 0, 0));
    assert_eq!(llvm_leg.verdicts.len(), 2);
    assert_eq!(llvm_leg.verdicts[0].kind, InsnVerdictKind::DisasmOnly);
    assert_eq!(llvm_leg.verdicts[0].bytes_hex, "90");
    assert_eq!(llvm_leg.verdicts[1].offset, 1);
    assert_eq!(llvm_leg.verdicts[1].bytes_hex, "48 89 e5");
    assert!(llvm_leg.verdicts[0].lean_len.is_none());
    assert!(llvm_leg.verdicts[0].note.contains("--disasm-only"));

    let gnu_leg = record_disasm_only_leg(DisasmLeg::GnuObjdump, &insns);
    let case = CaseSpec {
        id: "disasm_case".to_string(),
        description: "synthetic dual-leg bytes".to_string(),
        arch: Arch::X86_64,
        x86_lane: X86DecoderLane::WordSimd,
        bytes: vec![0x90, 0x48, 0x89, 0xE5],
        expectation: CaseExpectation::FullMatch,
    };
    let disasm_policy = OracleGatePolicy { require_lean: false, require_gnu_x86: true };
    let clean_agree = DisasmAgreement {
        compared: true,
        boundaries_agree: true,
        mnemonics_agree: true,
        differences: Vec::new(),
    };

    let (ok, err_msg, leg_errs) = evaluate_case_expectation(
        &case,
        None,
        &clean_agree,
        &[llvm_leg.clone(), gnu_leg.clone()],
        disasm_policy,
    );
    assert!((ok, leg_errs) == (true, 0) && err_msg.is_none(), "{err_msg:?}");

    let uncompared = DisasmAgreement { compared: false, ..clean_agree.clone() };
    let (ok_uncomp, msg_uncomp, errs_uncomp) = evaluate_case_expectation(
        &case,
        None,
        &uncompared,
        std::slice::from_ref(&llvm_leg),
        OracleGatePolicy { require_lean: false, require_gnu_x86: false },
    );
    assert!(!ok_uncomp && errs_uncomp == 0);
    assert!(msg_uncomp.unwrap().contains("no differential comparison ran in --disasm-only mode"));

    let diverged = DisasmAgreement {
        compared: true,
        boundaries_agree: false,
        mnemonics_agree: false,
        differences: vec!["offset 0 boundary differs".to_string()],
    };
    let (ok_div, msg_div, errs_div) = evaluate_case_expectation(
        &case,
        None,
        &diverged,
        &[llvm_leg.clone(), gnu_leg.clone()],
        disasm_policy,
    );
    assert!(!ok_div && errs_div == 0);
    assert!(msg_div.unwrap().contains("disassembler divergence in --disasm-only mode"));

    // Empty batch and zero decoded instructions fail closed.
    let empty_report: BatchReport = assemble_batch_report(Vec::new(), 0);
    assert!(!empty_report.passed);
    assert_eq!((empty_report.total_cases, empty_report.total_insns_checked), (0, 0));

    let zero_leg = record_disasm_only_leg(DisasmLeg::LlvmObjdump, &[]);
    let zero_case = CaseReport {
        id: "zero".to_string(),
        description: "empty".to_string(),
        arch: Arch::X86_64,
        x86_lane: X86DecoderLane::Base,
        byte_len: 0,
        bytes_hex: String::new(),
        expectation: CaseExpectation::FullMatch,
        expectation_ok: true,
        expectation_error: None,
        lean_stream_status: None,
        disasm_agreement: clean_agree.clone(),
        legs: vec![zero_leg],
    };
    let zero_report = assemble_batch_report(vec![zero_case], 0);
    assert!(!zero_report.passed);
    assert_eq!(zero_report.total_insns_checked, 0);

    // Dual-leg report counts instructions once but sums mismatches across legs.
    let mut gnu_mismatch = gnu_leg;
    gnu_mismatch.mismatches = 1;
    let mixed_case = CaseReport {
        id: "dual".to_string(),
        description: "gnu mismatch".to_string(),
        arch: Arch::X86_64,
        x86_lane: X86DecoderLane::WordSimd,
        byte_len: 4,
        bytes_hex: "90 48 89 e5".to_string(),
        expectation: CaseExpectation::FullMatch,
        expectation_ok: true,
        expectation_error: None,
        lean_stream_status: None,
        disasm_agreement: clean_agree.clone(),
        legs: vec![llvm_leg, gnu_mismatch],
    };
    let mixed_report = assemble_batch_report(vec![mixed_case], 0);
    assert!(!mixed_report.passed);
    assert_eq!(mixed_report.total_insns_checked, 2);
    assert_eq!(mixed_report.total_mismatches, 1);

    // Unavailable primary leg falls back to GNU insn count and tracks failures.
    let unavail_llvm = LegComparison {
        leg: DisasmLeg::LlvmObjdump,
        available: false,
        error: Some("missing".to_string()),
        disasm_insn_count: 99,
        lean_stream_ok: false,
        stream_boundary_agree: false,
        stream_all_match: false,
        matched_insns: 0,
        fail_closed_gaps: 0,
        mismatches: 5,
        verdicts: Vec::new(),
    };
    let gnu_three = record_disasm_only_leg(
        DisasmLeg::GnuObjdump,
        &[
            disasm(0, &[0x90], "nop", ""),
            disasm(1, &[0x90], "nop", ""),
            disasm(2, &[0x90], "nop", ""),
        ],
    );
    let fallback_case = CaseReport {
        id: "fallback".to_string(),
        description: "gnu fallback".to_string(),
        arch: Arch::X86_64,
        x86_lane: X86DecoderLane::WordSimd,
        byte_len: 3,
        bytes_hex: "90 90 90".to_string(),
        expectation: CaseExpectation::FullMatch,
        expectation_ok: false,
        expectation_error: Some("llvm unavailable".to_string()),
        lean_stream_status: None,
        disasm_agreement: clean_agree,
        legs: vec![unavail_llvm, gnu_three],
    };
    let fallback_report = assemble_batch_report(vec![fallback_case], 1);
    assert!(!fallback_report.passed);
    assert_eq!(fallback_report.total_insns_checked, 3);
    assert_eq!(fallback_report.total_mismatches, 0);
    assert_eq!(fallback_report.total_expectation_failures, 1);
    assert_eq!(fallback_report.total_leg_errors, 1);
}

#[test]
fn cli_exec_and_top_level_flag_validation_exits() {
    for help_args in [&["-h"][..], &["--help"], &["exec", "-h"], &["exec", "--help"]] {
        let out = run_oracle(help_args);
        assert_eq!(out.status.code(), Some(0), "{help_args:?}: {out:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("Usage: anneal-isa-oracle"), "{help_args:?}: {stdout}");
    }

    for (args, needle) in [
        (&["exec", "--corpus"][..], "--corpus requires a path"),
        (&["exec", "--band"], "--band requires a value"),
        (&["exec", "--fuel"], "--fuel requires a positive integer"),
        (&["exec", "--batch-size"], "--batch-size requires a positive integer"),
        (&["exec", "--lean-bin"], "--lean-bin requires a path"),
        (&["exec", "--olean-dir"], "--olean-dir requires a directory"),
        (&["exec", "--fuel", "0", "--self-test", "--lean-bin", "/bin/true"], "--fuel must be > 0"),
        (&["exec", "--fuel", "nope", "--self-test", "--lean-bin", "/bin/true"], "invalid --fuel"),
        (
            &["exec", "--batch-size", "0", "--self-test", "--lean-bin", "/bin/true"],
            "--batch-size must be > 0",
        ),
        (
            &["exec", "--batch-size", "bad", "--self-test", "--lean-bin", "/bin/true"],
            "invalid --batch-size",
        ),
        (&["exec", "--band", "bogus", "--self-test", "--lean-bin", "/bin/true"], "bogus"),
        (&["exec", "--lean-bin", "/bin/true"], "specify --self-test"),
        (&["exec", "--self-test"], "--lean-bin <PATH> is required"),
        (&["exec", "--unknown-exec-flag"], "unknown exec argument"),
    ] {
        assert_cli_err(args, needle);
    }

    // Empty band-filter result exits 2 before spawning `--lean-bin`.
    let dir = TempDir::new("exec-band-empty");
    let corpus_path = dir.path().join("scalar_only.jsonl");
    let regs = [0u64; 16];
    let rec = serde_json::json!({
        "record_kind": "Normal",
        "case_id": "scalar_1",
        "body_hex": "90",
        "base_address": 4096,
        "arena_address": 8192,
        "initial": { "regs": regs, "rip": 4096, "arithmetic_flags": 0 },
        "observed": { "regs": regs, "rip": 4097, "arithmetic_flags": 0 },
    })
    .to_string();
    fs::write(&corpus_path, format!("{rec}\n")).unwrap();
    let corpus_str = corpus_path.to_str().unwrap();
    assert_cli_err(
        &["exec", "--corpus", corpus_str, "--band", "sandbox", "--lean-bin", "/nonexistent/lean"],
        "no execution records matched",
    );

    for (args, needle) in [
        (&["--arch"][..], "--arch requires a value"),
        (&["--lane"], "--lane requires a value"),
        (&["--hex"], "--hex requires a value"),
        (&["--elf"], "--elf requires a path"),
        (&["--section"], "--section requires a name"),
        (&["--lean-bin"], "--lean-bin requires a path"),
        (&["--olean-dir"], "--olean-dir requires a directory"),
        (&["--llvm-objdump"], "--llvm-objdump requires a path"),
        (&["--gnu-objdump"], "--gnu-objdump requires a path"),
        (&["--arch", "mips", "--disasm-only", "--hex", "90"], "unsupported --arch"),
        (&["--lane", "avx512", "--disasm-only", "--adversarial"], "unsupported --lane"),
        (&["--unknown-top"], "unknown argument"),
        (&["--adversarial"], "--lean-bin <PATH> is required"),
        (&["--disasm-only"], "specify one of --adversarial, --elf, or --hex"),
        (&["--hex", "90", "--disasm-only"], "--hex requires --arch"),
    ] {
        assert_cli_err(args, needle);
    }
}
