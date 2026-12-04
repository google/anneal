// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-isa-oracle exec`: JSONL replay parsing,
//! three-band classification, defined-flag-only comparison, trap prediction,
//! cross-vendor consistency auditing, Lean wire parsing, and CLI behavior.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_isa_oracle::exec::{
    assemble_exec_report, audit_cross_vendor, classify_record_band, default_exec_corpus,
    evaluate_exec_record, parse_exec_jsonl, parse_lean_exec_output, render_lean_exec_script,
    ExecBand, ExecBatchReport, ExecRecord, ExecRecordKind, ExecVerdictKind, LeanExecOutcome,
    MemPatch, EXEC_REPORT_SCHEMA,
};

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-isa-oracle")
}

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("isa-oracle-exec-{tag}-{}-{id}", std::process::id()));
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[cfg(unix)]
fn write_executable(path: &Path, body: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, body).expect("write script");
    let mut perms = fs::metadata(path).expect("metadata").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(path, perms).expect("chmod");
}

#[test]
fn parse_exec_jsonl_supports_header_normal_trap_and_rejects_malformed() {
    let jsonl = concat!(
        r#"{"record_kind":"Header","vendor":"vendor_a","cpuid_vendor":"GenuineIntel","arena_size":4096}"#,
        "\n",
        r#"{"record_kind":"Normal","case_id":"c1","body_hex":"4801d8","base_address":4096,"arena_address":8192,"default_byte":0,"program":[{"kind":"Add"}],"initial":{"regs":[1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4096,"arithmetic_flags":0},"observed":{"regs":[3,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4099,"arithmetic_flags":4},"initial_memory":[{"offset":0,"value":7}],"observed_memory_diffs":[{"offset":0,"value":7}]}"#,
        "\n",
        r#"{"record_kind":"Trap","case_id":"c2","body_hex":"f3a4","base_address":4096,"arena_address":8192,"default_byte":0,"signal":"SIGSEGV","initial":{"regs":[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4096,"arithmetic_flags":0}}"#,
        "\n"
    );

    let parsed = parse_exec_jsonl("trace_a", jsonl).expect("parse valid jsonl");
    assert_eq!(parsed.header.vendor.as_deref(), Some("vendor_a"));
    assert_eq!(parsed.header.arena_size, Some(4096));
    assert_eq!(parsed.records.len(), 2);

    assert_eq!(parsed.records[0].kind, ExecRecordKind::Normal);
    assert_eq!(parsed.records[0].band, ExecBand::ScalarGpr);
    assert_eq!(parsed.records[0].vendor, "vendor_a");
    assert_eq!(parsed.records[0].arena_size, 4096);

    assert_eq!(parsed.records[1].kind, ExecRecordKind::Trap);
    assert_eq!(parsed.records[1].band, ExecBand::RepString);
    assert_eq!(parsed.records[1].trap_signal.as_deref(), Some("SIGSEGV"));

    // Malformed / fail-closed edge cases.
    let bad_cases = [
        r#"{"record_kind":"Unknown"}"#,
        r#"{"record_kind":"Header","arena_size":0}"#,
        r#"{"record_kind":"Normal","case_id":"","body_hex":"90","arena_address":8192,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":1,"arithmetic_flags":0}}"#,
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"","arena_address":8192,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0}}"#,
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"90","base_address":100,"arena_address":8192,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":50,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":51,"arithmetic_flags":0}}"#,
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"90","base_address":100,"arena_address":8192,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":105,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":106,"arithmetic_flags":0}}"#,
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"90","arena_address":8192,"arena_size":4,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":1,"arithmetic_flags":0},"initial_memory":[{"offset":4,"value":1}]}"#,
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"90","arena_address":8192,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0}}"#,
        // Missing arena_address and zero arena_address on Trap fail closed.
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"90","initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":1,"arithmetic_flags":0}}"#,
        r#"{"record_kind":"Trap","case_id":"c","body_hex":"8907","initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0}}"#,
        r#"{"record_kind":"Trap","case_id":"c","body_hex":"8907","arena_address":0,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0}}"#,
        // Duplicate memory patch offsets must fail closed.
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"90","arena_address":8192,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":1,"arithmetic_flags":0},"initial_memory":[{"offset":1,"value":2},{"offset":1,"value":3}]}"#,
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"90","arena_address":8192,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":1,"arithmetic_flags":0},"observed_memory_diffs":[{"offset":2,"value":4},{"offset":2,"value":5}]}"#,
        // capture_boundary > body length or < initial RIP offset must fail.
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"90","arena_address":8192,"capture_boundary":2,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":1,"arithmetic_flags":0}}"#,
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"909090","arena_address":8192,"capture_boundary":1,"base_address":100,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":102,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":103,"arithmetic_flags":0}}"#,
        // Conflicting trap signal aliases must fail closed.
        r#"{"record_kind":"Trap","case_id":"c","body_hex":"8907","arena_address":8192,"signal":"SIGSEGV","trap_signal":"SIGFPE","initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0}}"#,
        // Conflicting fault_rip and observed.rip must fail closed.
        r#"{"record_kind":"Trap","case_id":"c","body_hex":"8907","base_address":4096,"arena_address":8192,"signal":"SIGSEGV","fault_rip":4096,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4096,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4098,"arithmetic_flags":0}}"#,
        // Arena range wrapping past 2^64 must fail closed.
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"90","arena_address":18446744073709551600,"arena_size":64,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":0,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":1,"arithmetic_flags":0}}"#,
        // Zero-step records (init_rip_rel == body length or capture_boundary)
        // must fail closed so they cannot vacuously pass verified > 0.
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"90","base_address":100,"arena_address":8192,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":101,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":101,"arithmetic_flags":0}}"#,
        r#"{"record_kind":"Normal","case_id":"c","body_hex":"9090","base_address":100,"arena_address":8192,"capture_boundary":1,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":101,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":101,"arithmetic_flags":0}}"#,
    ];
    for bad in bad_cases {
        assert!(parse_exec_jsonl("bad", bad).is_err(), "expected error for: {bad}");
    }

    // `trap_signal` JSONL key must parse identically to `signal` so
    // `ExecRecord` round-trips cleanly and never silently drops to `None`.
    let trap_fpe_jsonl = r#"{"record_kind":"Trap","case_id":"fpe_oob","body_hex":"8907","base_address":4096,"arena_address":8192,"trap_signal":"SIGFPE","initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4096,"arithmetic_flags":0}}"#;
    let parsed_fpe = parse_exec_jsonl("fpe", trap_fpe_jsonl).expect("parse trap_signal");
    assert_eq!(parsed_fpe.records[0].trap_signal.as_deref(), Some("SIGFPE"));
    let oob_outcome = LeanExecOutcome::Stepped {
        rip_rel: 0,
        halted: false,
        flags: 0,
        undef_flags: 0,
        regs: [0; 16],
        mem: Vec::new(),
        oob_access: true,
    };
    assert_eq!(
        evaluate_exec_record(&parsed_fpe.records[0], &oob_outcome).verdict,
        ExecVerdictKind::TrapMismatch
    );
}

#[test]
fn three_band_classifier_routes_scalar_rep_and_sandbox_records() {
    assert_eq!(classify_record_band(Some(ExecBand::RepString), &[], &[0x90]), ExecBand::RepString);
    assert_eq!(classify_record_band(None, &["RepStosb".to_owned()], &[0x90]), ExecBand::RepString);
    assert_eq!(classify_record_band(None, &[], &[0xF3, 0xAA]), ExecBand::RepString);
    assert_eq!(
        classify_record_band(None, &["VmovdquLoad".to_owned()], &[0x90]),
        ExecBand::ExtendedSandbox
    );
    assert_eq!(
        classify_record_band(None, &[], &[0xC5, 0xFA, 0x6F, 0x07]),
        ExecBand::ExtendedSandbox
    );
    assert_eq!(classify_record_band(None, &[], &[0x8A, 0x07]), ExecBand::ExtendedSandbox);
    assert_eq!(classify_record_band(None, &[], &[0x66, 0x8B, 0x07]), ExecBand::ExtendedSandbox);
    assert_eq!(
        classify_record_band(None, &["Add".to_owned()], &[0x48, 0x01, 0xD8]),
        ExecBand::ScalarGpr
    );
    // When `program_kinds` is non-empty, raw bytes containing `F3 A4`/`F3 AA`
    // as immediate/displacement bytes must NOT trigger the raw fallback.
    assert_eq!(
        classify_record_band(
            None,
            &["MovImm".to_owned()],
            &[0x48, 0xB8, 0xF3, 0xA4, 0xF3, 0xAA, 0, 0, 0, 0]
        ),
        ExecBand::ScalarGpr
    );
    assert_eq!(classify_record_band(None, &["Add".to_owned()], &[0x8A, 0x07]), ExecBand::ScalarGpr);

    assert_eq!(ExecBand::parse_cli("scalar").unwrap(), ExecBand::ScalarGpr);
    assert_eq!(ExecBand::parse_cli("rep").unwrap(), ExecBand::RepString);
    assert_eq!(ExecBand::parse_cli("sandbox").unwrap(), ExecBand::ExtendedSandbox);
    assert!(ExecBand::parse_cli("unknown").is_err());
}

#[test]
fn evaluate_record_enforces_defined_flags_memory_traps_and_halted_ret() {
    let corpus = default_exec_corpus();
    let shl_rec = &corpus[1]; // self_b1_shl_eax_2_undef_of (OF & AF flipped in observed)
    let store_rec = &corpus[2]; // self_b1_mov_store_u32
    let trap_rec = &corpus[3]; // self_b1_oob_store_trap

    // Undefined OF (2048) and AF (16) masked out -> Pass.
    let shl_ok = LeanExecOutcome::Stepped {
        rip_rel: 3,
        halted: false,
        flags: 0,
        undef_flags: (1 << 11) | (1 << 4),
        regs: shl_rec.observed.as_ref().unwrap().regs,
        mem: Vec::new(),
        oob_access: false,
    };
    let rep_ok = evaluate_exec_record(shl_rec, &shl_ok);
    assert_eq!(rep_ok.verdict, ExecVerdictKind::Pass);
    assert!(rep_ok.differences.is_empty());

    // Defined flag (ZF = bit 6) mismatch must fail.
    let shl_bad_zf = LeanExecOutcome::Stepped {
        rip_rel: 3,
        halted: false,
        flags: 1 << 6,
        undef_flags: (1 << 11) | (1 << 4),
        regs: shl_rec.observed.as_ref().unwrap().regs,
        mem: Vec::new(),
        oob_access: false,
    };
    let rep_bad_zf = evaluate_exec_record(shl_rec, &shl_bad_zf);
    assert_eq!(rep_bad_zf.verdict, ExecVerdictKind::Mismatch);
    assert!(rep_bad_zf.differences.iter().any(|d| d.starts_with("ZF(")));

    // Memory byte mismatch and OOB access on a Normal record must fail.
    let store_bad_mem = LeanExecOutcome::Stepped {
        rip_rel: 2,
        halted: false,
        flags: 0,
        undef_flags: 0,
        regs: store_rec.observed.as_ref().unwrap().regs,
        mem: vec![
            MemPatch { offset: 16, value: 0x44 },
            MemPatch { offset: 17, value: 0x99 },
            MemPatch { offset: 18, value: 0x22 },
            MemPatch { offset: 19, value: 0x11 },
        ],
        oob_access: true,
    };
    let rep_bad_mem = evaluate_exec_record(store_rec, &store_bad_mem);
    assert_eq!(rep_bad_mem.verdict, ExecVerdictKind::Mismatch);
    assert!(rep_bad_mem.differences.iter().any(|d| d.contains("mem@17")));
    assert!(rep_bad_mem.differences.iter().any(|d| d.contains("mem_oob")));

    // Trap record with oob_access == true, SIGSEGV, and matching fault RIP ->
    // TrapPredicted.
    let trap_ok = LeanExecOutcome::Stepped {
        rip_rel: 0,
        halted: false,
        flags: 0,
        undef_flags: 0,
        regs: trap_rec.initial.regs,
        mem: Vec::new(),
        oob_access: true,
    };
    assert_eq!(evaluate_exec_record(trap_rec, &trap_ok).verdict, ExecVerdictKind::TrapPredicted);

    // Trap record missing BOTH observed.rip and fault_rip must fail closed as
    // TrapMismatch (never pass without tying the fault to hardware RIP).
    let mut trap_no_rip = trap_rec.clone();
    trap_no_rip.observed = None;
    trap_no_rip.fault_rip = None;
    let no_rip_rep = evaluate_exec_record(&trap_no_rip, &trap_ok);
    assert_eq!(no_rip_rep.verdict, ExecVerdictKind::TrapMismatch);
    assert!(no_rip_rep.differences.iter().any(|d| d.contains("missing observed.rip")));

    // Trap record carrying only fault_rip (without full observed snapshot)
    // passes when fault RIP and pre-fault memory match, and fails when fault
    // RIP differs or pre-fault arena memory disagrees.
    let mut trap_fault_rip_only = trap_rec.clone();
    trap_fault_rip_only.observed = None;
    trap_fault_rip_only.fault_rip = Some(trap_rec.base_address);
    assert_eq!(
        evaluate_exec_record(&trap_fault_rip_only, &trap_ok).verdict,
        ExecVerdictKind::TrapPredicted
    );
    trap_fault_rip_only.fault_rip = Some(trap_rec.base_address + 2);
    let wrong_rip_rep = evaluate_exec_record(&trap_fault_rip_only, &trap_ok);
    assert_eq!(wrong_rip_rep.verdict, ExecVerdictKind::TrapMismatch);
    assert!(wrong_rip_rep.differences.iter().any(|d| d.starts_with("fault_rip(")));

    // Pre-fault arena memory mismatch on a Trap record must fail closed as
    // TrapMismatch even when fault RIP and signal match.
    let mut trap_mem_diff = trap_rec.clone();
    trap_mem_diff.observed_memory_diffs = vec![MemPatch { offset: 4, value: 0xAB }];
    let trap_mem_rep = evaluate_exec_record(&trap_mem_diff, &trap_ok);
    assert_eq!(trap_mem_rep.verdict, ExecVerdictKind::TrapMismatch);
    assert!(trap_mem_rep.differences.iter().any(|d| d.contains("mem@4")));

    // Defined arithmetic flag mismatch on a Trap record's observed fault-time
    // snapshot must fail closed as TrapMismatch, while undefined flags remain
    // masked out.
    let mut trap_flag_diff = trap_rec.clone();
    trap_flag_diff.observed.as_mut().unwrap().arithmetic_flags = 1 << 6; // ZF
    let trap_zf_rep = evaluate_exec_record(&trap_flag_diff, &trap_ok);
    assert_eq!(trap_zf_rep.verdict, ExecVerdictKind::TrapMismatch);
    assert!(trap_zf_rep.differences.iter().any(|d| d.starts_with("fault_ZF(")));
    let trap_ok_undef_zf = LeanExecOutcome::Stepped {
        rip_rel: 0,
        halted: false,
        flags: 0,
        undef_flags: 1 << 6,
        regs: trap_rec.initial.regs,
        mem: Vec::new(),
        oob_access: true,
    };
    assert_eq!(
        evaluate_exec_record(&trap_flag_diff, &trap_ok_undef_zf).verdict,
        ExecVerdictKind::TrapPredicted
    );

    // Trap record with a missing signal, non-memory signal (SIGFPE), or
    // OS-ambiguous numeric signal ("7", "10", "11") must NOT count as
    // TrapPredicted even when oob_access == true.
    for sig in [None, Some("SIGFPE"), Some("7"), Some("10"), Some("11")] {
        let mut bad_sig_trap = trap_rec.clone();
        bad_sig_trap.trap_signal = sig.map(str::to_owned);
        let bad_rep = evaluate_exec_record(&bad_sig_trap, &trap_ok);
        assert_eq!(bad_rep.verdict, ExecVerdictKind::TrapMismatch, "signal={sig:?}");
        assert!(bad_rep.differences.iter().any(|d| d.contains("non-memory signal")));
    }

    // Trap record with oob_access == false -> TrapMismatch (defect).
    let trap_missed = LeanExecOutcome::Stepped {
        rip_rel: 2,
        halted: false,
        flags: 0,
        undef_flags: 0,
        regs: trap_rec.initial.regs,
        mem: Vec::new(),
        oob_access: false,
    };
    assert_eq!(evaluate_exec_record(trap_rec, &trap_missed).verdict, ExecVerdictKind::TrapMismatch);

    // Trap record with StepFail is a coverage gap (NOT TrapPredicted) and
    // must fail under --strict-coverage.
    let trap_step_fail = evaluate_exec_record(trap_rec, &LeanExecOutcome::StepFail);
    assert_eq!(trap_step_fail.verdict, ExecVerdictKind::StepFail);
    assert!(trap_step_fail.verdict.is_coverage_gap());
    let strict_trap_gap =
        assemble_exec_report(std::slice::from_ref(trap_rec), &[LeanExecOutcome::StepFail], true)
            .expect("assemble single trap report");
    assert!(!strict_trap_gap.passed);
    assert_eq!(strict_trap_gap.total_step_fail, 1);
    assert_eq!(strict_trap_gap.total_trap_predicted, 0);

    // Reordered memory patches with identical canonical contents must not be
    // flagged as memory_mutated.
    let mut reordered = store_rec.clone();
    reordered.initial_memory =
        vec![MemPatch { offset: 2, value: 0x11 }, MemPatch { offset: 1, value: 0x22 }];
    reordered.observed_memory_diffs =
        vec![MemPatch { offset: 1, value: 0x22 }, MemPatch { offset: 2, value: 0x11 }];
    let rep_reordered = evaluate_exec_record(&reordered, &LeanExecOutcome::DecodeFail);
    assert!(!rep_reordered.memory_mutated);

    // Halted leaf `ret` skips RIP comparison while still checking GPRs.
    let mut ret_rec: ExecRecord = corpus[0].clone();
    ret_rec.observed.as_mut().unwrap().rip = 0xDEAD_BEEF;
    let ret_ok = LeanExecOutcome::Stepped {
        rip_rel: 1,
        halted: true,
        flags: 0,
        undef_flags: 0,
        regs: ret_rec.observed.as_ref().unwrap().regs,
        mem: Vec::new(),
        oob_access: false,
    };
    assert_eq!(evaluate_exec_record(&ret_rec, &ret_ok).verdict, ExecVerdictKind::Pass);

    // Observed XMM or MXCSR changes must fail closed as Mismatch because
    // ScalarEval models scalar GPR/flags/memory state only.
    let mut xmm_rec = corpus[0].clone();
    xmm_rec.initial.xmm = Some(vec![[0u64; 2]; 16]);
    let mut changed_xmm = vec![[0u64; 2]; 16];
    changed_xmm[0][0] = 0x1234;
    xmm_rec.observed.as_mut().unwrap().xmm = Some(changed_xmm);
    let scalar_ok = LeanExecOutcome::Stepped {
        rip_rel: 3,
        halted: false,
        flags: 0,
        undef_flags: 0,
        regs: xmm_rec.observed.as_ref().unwrap().regs,
        mem: Vec::new(),
        oob_access: false,
    };
    let xmm_rep = evaluate_exec_record(&xmm_rec, &scalar_ok);
    assert_eq!(xmm_rep.verdict, ExecVerdictKind::Mismatch);
    assert!(xmm_rep.differences.iter().any(|d| d.starts_with("xmm(")));

    let mut mxcsr_rec = corpus[0].clone();
    mxcsr_rec.initial.mxcsr = Some(0x1f80);
    mxcsr_rec.observed.as_mut().unwrap().mxcsr = Some(0x1f81);
    let mxcsr_rep = evaluate_exec_record(&mxcsr_rec, &scalar_ok);
    assert_eq!(mxcsr_rep.verdict, ExecVerdictKind::Mismatch);
    assert!(mxcsr_rep.differences.iter().any(|d| d.starts_with("mxcsr(")));
}

#[test]
fn cross_vendor_audit_allows_undefined_flag_diffs_and_rejects_defined_defects() {
    let base = default_exec_corpus();
    let mut intel = base[1].clone();
    intel.vendor = "intel".to_owned();
    let mut amd = intel.clone();
    amd.vendor = "amd".to_owned();

    // Case 1: Intel and AMD differ ONLY on OF (bit 11), which ScalarEval
    // marks undefined -> 0 defects, 1 undefined_flag_diffs. Reordered
    // identical memory patches do not trigger a false defect.
    intel.initial_memory = vec![MemPatch { offset: 8, value: 1 }, MemPatch { offset: 4, value: 2 }];
    amd.initial_memory = vec![MemPatch { offset: 4, value: 2 }, MemPatch { offset: 8, value: 1 }];
    intel.observed_memory_diffs =
        vec![MemPatch { offset: 8, value: 1 }, MemPatch { offset: 4, value: 2 }];
    amd.observed_memory_diffs =
        vec![MemPatch { offset: 4, value: 2 }, MemPatch { offset: 8, value: 1 }];
    amd.observed.as_mut().unwrap().arithmetic_flags = 1 << 4;
    let outcome = LeanExecOutcome::Stepped {
        rip_rel: 3,
        halted: false,
        flags: 0,
        undef_flags: (1 << 11) | (1 << 4),
        regs: intel.observed.as_ref().unwrap().regs,
        mem: Vec::new(),
        oob_access: false,
    };
    // Even if a different-input record or non-Stepped record with the same
    // case_id appears first, matching vendors are still grouped and audited.
    let mut unrelated = intel.clone();
    unrelated.vendor = "other".to_owned();
    unrelated.initial.regs[0] = 999;
    let cv_ok = audit_cross_vendor(
        &[unrelated, intel.clone(), amd.clone()],
        &[LeanExecOutcome::DecodeFail, LeanExecOutcome::StepFail, outcome.clone()],
    )
    .expect("cross-vendor audit");
    assert_eq!(cv_ok.shared_cases, 1);
    assert_eq!(cv_ok.undefined_flag_diffs, 1);
    assert!(cv_ok.defined_defects.is_empty());

    // Case 2: AMD differs on ZF (bit 6, defined!) -> CrossVendorDefect fails
    // the batch gate.
    amd.observed.as_mut().unwrap().arithmetic_flags ^= 1 << 6;
    let report = assemble_exec_report(
        &[intel.clone(), amd.clone()],
        &[outcome.clone(), outcome.clone()],
        false,
    )
    .expect("assemble cross-vendor report");
    assert!(!report.passed);
    assert_eq!(report.cross_vendor.defined_defects.len(), 1);
    assert!(report.cross_vendor.defined_defects[0].detail.contains("defined arithmetic flags"));

    // Case 3: Identical-input multi-vendor groups that ScalarEval did not step
    // (e.g. Band 2/3 backlog) are explicitly tallied in
    // `shared_cases_unaudited` rather than silently dropped.
    let cv_unaudited = audit_cross_vendor(
        &[intel.clone(), amd.clone()],
        &[LeanExecOutcome::DecodeFail, LeanExecOutcome::StepFail],
    )
    .expect("audit unaudited multi-vendor group");
    assert_eq!(cv_unaudited.shared_cases, 0);
    assert_eq!(cv_unaudited.shared_cases_unaudited, 1);

    // Case 4: Length mismatch between records and outcomes must fail closed
    // (never silently drop trailing records or pass).
    assert!(assemble_exec_report(
        &[intel.clone(), amd.clone()],
        std::slice::from_ref(&outcome),
        false
    )
    .is_err());
    assert!(assemble_exec_report(
        std::slice::from_ref(&intel),
        &[outcome.clone(), outcome.clone()],
        false
    )
    .is_err());
    assert!(audit_cross_vendor(&[intel.clone(), amd], std::slice::from_ref(&outcome)).is_err());
    assert!(audit_cross_vendor(&[intel], &[outcome.clone(), outcome]).is_err());
}

#[test]
fn lean_exec_script_honors_capture_boundary_and_rejects_out_of_range() {
    let mut rec = default_exec_corpus()[0].clone();
    // Append an unmodeled trailing byte past capture_boundary = 3;
    // render_lean_exec_script must slice bytes to 3 and pass captureBoundary.
    rec.bytes.push(0xFF);
    rec.capture_boundary = 3;
    let script = render_lean_exec_script(&[rec.clone()], 1).expect("render with capture_boundary");
    assert!(script.contains("bytes := [0x48, 0x01, 0xD8]"), "{script}");
    assert!(script.contains("captureBoundary := 3"), "{script}");
    assert!(!script.contains("0xFF"), "{script}");

    // Out-of-range capture_boundary fails closed even on direct Rust calls.
    let mut bad = rec.clone();
    bad.capture_boundary = 99;
    assert!(render_lean_exec_script(&[bad], 1).is_err());

    // Zero-step records and wrapping arena ranges fail closed on direct calls.
    let mut zero_step_cb = rec.clone();
    zero_step_cb.initial.rip = zero_step_cb.base_address + zero_step_cb.capture_boundary;
    assert!(render_lean_exec_script(&[zero_step_cb], 1).is_err());

    let mut zero_step_end = rec.clone();
    zero_step_end.capture_boundary = 0;
    zero_step_end.initial.rip = zero_step_end.base_address + zero_step_end.bytes.len() as u64;
    assert!(render_lean_exec_script(&[zero_step_end], 1).is_err());

    let mut wrap_arena = rec.clone();
    wrap_arena.arena_address = u64::MAX - 10;
    wrap_arena.arena_size = 64;
    assert!(render_lean_exec_script(&[wrap_arena], 1).is_err());

    // Exact top-of-u64 non-wrapping arena is accepted.
    let mut top_arena = rec;
    top_arena.arena_address = u64::MAX - 63;
    top_arena.arena_size = 64;
    assert!(render_lean_exec_script(&[top_arena], 1).is_ok());
}

#[cfg(unix)]
#[test]
fn live_lean_scalar_eval_self_test_and_exact_fuel_when_available() {
    let require_live = std::env::var("ANNEAL_ISA_ORACLE_REQUIRE_LIVE")
        .map(|v| v == "1" || v.eq_ignore_ascii_case("true"))
        .unwrap_or(false);
    let olean_dir = std::env::var_os("ANNEAL_ISA_ORACLE_OLEAN_DIR").map(PathBuf::from);
    let Some(olean_dir) = olean_dir.filter(|d| d.join("Anneal/ElfX86/ScalarEval.olean").is_file())
    else {
        assert!(
            !require_live,
            "ANNEAL_ISA_ORACLE_REQUIRE_LIVE is set, but ANNEAL_ISA_ORACLE_OLEAN_DIR does not \
             contain Anneal/ElfX86/ScalarEval.olean"
        );
        eprintln!(
            "[skip] live_lean_scalar_eval_self_test_and_exact_fuel_when_available: set \
             ANNEAL_ISA_ORACLE_OLEAN_DIR (and optionally ANNEAL_ISA_ORACLE_REQUIRE_LIVE=1) \
             to run against compiled Anneal.ElfX86.ScalarEval .oleans"
        );
        return;
    };
    let lean_bin = std::env::var("ANNEAL_ISA_ORACLE_LEAN_BIN")
        .ok()
        .or_else(|| {
            let home = std::env::var_os("HOME")?;
            let cand =
                PathBuf::from(home).join(".elan/toolchains/leanprover--lean4---v4.35.0/bin/lean");
            cand.is_file().then(|| cand.to_string_lossy().into_owned())
        })
        .unwrap_or_else(|| "lean".to_owned());

    // 1. Run built-in 3-band --self-test against real ScalarEval.
    let out = Command::new(bin_path())
        .args(["exec", "--self-test", "--lean-bin", &lean_bin, "--olean-dir"])
        .arg(&olean_dir)
        .output()
        .expect("run live self-test");
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: ExecBatchReport = serde_json::from_slice(&out.stdout).expect("parse live JSON");
    assert!(report.passed);
    assert_eq!(report.total_passed, 4);
    assert_eq!(report.total_trap_predicted, 1);

    // 2. Verify exact N-step fuel (2 instructions with --fuel 2 passes,
    // --fuel 1 hits OUT_OF_FUEL) and interior capture_boundary truncates
    // trailing unmodeled bytes.
    let tmp = TempDir::new("live_fuel");
    let trace_path = tmp.path().join("two_step.jsonl");
    // 10 + 5 = 15 (0x0f), 15 + 5 = 20 (0x14): PF=1 (bit 2, popcount 2) and
    // AF=1 (bit 4, 0xf + 0x5 = 0x14 >= 16) -> arithmetic_flags = 20.
    let trace = concat!(
        r#"{"record_kind":"Normal","case_id":"two_adds_cb","body_hex":"4801d84801d8ff","base_address":4096,"arena_address":8192,"capture_boundary":6,"initial":{"regs":[10,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4096,"arithmetic_flags":0},"observed":{"regs":[20,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4102,"arithmetic_flags":20}}"#,
        "\n"
    );
    fs::write(&trace_path, trace).expect("write trace");

    let exact_fuel = Command::new(bin_path())
        .args(["exec", "--corpus"])
        .arg(&trace_path)
        .args(["--fuel", "2", "--strict-coverage", "--lean-bin", &lean_bin, "--olean-dir"])
        .arg(&olean_dir)
        .output()
        .expect("run exact fuel");
    assert_eq!(
        exact_fuel.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&exact_fuel.stdout),
        String::from_utf8_lossy(&exact_fuel.stderr)
    );
    let exact_rep: ExecBatchReport =
        serde_json::from_slice(&exact_fuel.stdout).expect("parse exact fuel json");
    assert!(exact_rep.passed);
    assert_eq!(exact_rep.total_passed, 1);

    let short_fuel = Command::new(bin_path())
        .args(["exec", "--corpus"])
        .arg(&trace_path)
        .args(["--fuel", "1", "--lean-bin", &lean_bin, "--olean-dir"])
        .arg(&olean_dir)
        .output()
        .expect("run short fuel");
    assert_eq!(short_fuel.status.code(), Some(1));
    let short_rep: ExecBatchReport =
        serde_json::from_slice(&short_fuel.stdout).expect("parse short fuel json");
    assert!(!short_rep.passed);
    assert_eq!(short_rep.total_out_of_fuel, 1);

    // 3. Verify that an out-of-arena memory access inside a loop
    // (`mov [rdi], eax; jmp -4`) halts immediately on the first faulting
    // access rather than looping until OUT_OF_FUEL or STEP_FAIL.
    let loop_oob_path = tmp.path().join("loop_oob.jsonl");
    let loop_oob_trace = concat!(
        r#"{"record_kind":"Trap","case_id":"loop_oob_store","body_hex":"8907ebfc","base_address":4096,"arena_address":7340032,"arena_size":4096,"trap_signal":"SIGSEGV","fault_rip":4096,"initial":{"regs":[1,0,0,0,0,0,0,7348224,0,0,0,0,0,0,0,0],"rip":4096,"arithmetic_flags":0}}"#,
        "\n"
    );
    fs::write(&loop_oob_path, loop_oob_trace).expect("write loop oob trace");
    let loop_oob_out = Command::new(bin_path())
        .args(["exec", "--corpus"])
        .arg(&loop_oob_path)
        .args(["--fuel", "2", "--strict-coverage", "--lean-bin", &lean_bin, "--olean-dir"])
        .arg(&olean_dir)
        .output()
        .expect("run loop oob trap");
    assert_eq!(
        loop_oob_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&loop_oob_out.stdout),
        String::from_utf8_lossy(&loop_oob_out.stderr)
    );
    let loop_oob_rep: ExecBatchReport =
        serde_json::from_slice(&loop_oob_out.stdout).expect("parse loop oob json");
    assert!(loop_oob_rep.passed);
    assert_eq!(loop_oob_rep.total_trap_predicted, 1);
    assert_eq!(loop_oob_rep.total_out_of_fuel, 0);

    // 4. Verify that a dense arena snapshot (> 512 non-default bytes)
    // elaborates under Lean's default maxRecDepth via balanced list chunking.
    let dense_path = tmp.path().join("dense_arena.jsonl");
    let patches: Vec<String> = (0..1024usize)
        .map(|off| format!(r#"{{"offset":{off},"value":{}}}"#, (off % 251) + 1))
        .collect();
    let patches_json = patches.join(",");
    let dense_trace = format!(
        r#"{{"record_kind":"Normal","case_id":"dense_1024","body_hex":"4801d8","base_address":4096,"arena_address":8192,"arena_size":4096,"default_byte":0,"program":[{{"kind":"Add"}}],"initial":{{"regs":[19,0,0,23,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4096,"arithmetic_flags":0}},"observed":{{"regs":[42,0,0,23,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4099,"arithmetic_flags":0}},"initial_memory":[{patches_json}],"observed_memory_diffs":[{patches_json}]}}"#
    );
    fs::write(&dense_path, format!("{dense_trace}\n")).expect("write dense trace");
    let dense_out = Command::new(bin_path())
        .args(["exec", "--corpus"])
        .arg(&dense_path)
        .args(["--strict-coverage", "--lean-bin", &lean_bin, "--olean-dir"])
        .arg(&olean_dir)
        .output()
        .expect("run dense arena trace");
    assert_eq!(
        dense_out.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&dense_out.stdout),
        String::from_utf8_lossy(&dense_out.stderr)
    );
    let dense_rep: ExecBatchReport =
        serde_json::from_slice(&dense_out.stdout).expect("parse dense json");
    assert!(dense_rep.passed);
    assert_eq!(dense_rep.total_passed, 1);

    // 5. Verify that jumping to a mid-instruction / non-boundary offset where
    // `fetchInsn` returns `none` with `rip != bytes.length` yields STEP_FAIL
    // rather than a false PASS/Mismatch.
    let mid_jmp_path = tmp.path().join("mid_jmp.jsonl");
    // `EB 01` = jmp +1 -> lands at offset 3 (mid-insn of `48 01 D8` at 2..5).
    let mid_jmp_trace = concat!(
        r#"{"record_kind":"Normal","case_id":"mid_insn_jmp","body_hex":"eb014801d8","base_address":4096,"arena_address":8192,"initial":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4096,"arithmetic_flags":0},"observed":{"regs":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],"rip":4099,"arithmetic_flags":0}}"#,
        "\n"
    );
    fs::write(&mid_jmp_path, mid_jmp_trace).expect("write mid_jmp trace");
    let mid_jmp_out = Command::new(bin_path())
        .args(["exec", "--corpus"])
        .arg(&mid_jmp_path)
        .args(["--lean-bin", &lean_bin, "--olean-dir"])
        .arg(&olean_dir)
        .output()
        .expect("run mid_jmp trace");
    assert_eq!(mid_jmp_out.status.code(), Some(1));
    let mid_jmp_rep: ExecBatchReport =
        serde_json::from_slice(&mid_jmp_out.stdout).expect("parse mid_jmp json");
    assert!(!mid_jmp_rep.passed);
    assert_eq!(mid_jmp_rep.total_step_fail, 1);
    assert_eq!(mid_jmp_rep.total_passed, 0);
}

#[test]
fn lean_exec_script_wire_parser_and_strict_coverage_gate() {
    let corpus = default_exec_corpus();
    let script = render_lean_exec_script(&corpus, 64).expect("render exec script");
    assert!(script.contains("import Anneal.ElfX86.ScalarEval"));
    assert!(script.contains("decodeStreamScalar"));
    assert!(script.contains("readFootprint"));
    assert!(script.contains("writeFootprint"));
    assert!(render_lean_exec_script(&corpus, 0).is_err());

    // Dense arena snapshots (> 32 entries) must render initMem and watchOffsets
    // as balanced chunked `++` expressions so Lean never hits maxRecDepth.
    let mut dense = corpus[0].clone();
    dense.initial_memory = (0..1024usize)
        .map(|offset| MemPatch { offset, value: ((offset % 251) + 1) as u8 })
        .collect();
    dense.observed_memory_diffs = dense.initial_memory.clone();
    let dense_script = render_lean_exec_script(&[dense], 64).expect("render dense exec script");
    assert!(dense_script.contains("initMem := (("), "expected balanced chunked initMem");
    assert!(dense_script.contains("watchOffsets := (("), "expected balanced chunked watchOffsets");

    let fake_stdout = "\
noise line\n\
EXEC|0|OK|rip=3|halted=0|flags=0|undef=0|oob=0|regs=42,0,0,23,0,0,0,0,0,0,0,0,0,0,0,0|mem=-\n\
EXEC|1|DECODE_FAIL\n\
EXEC|2|STEP_FAIL\n\
EXEC|3|OUT_OF_FUEL|64\n";
    let outcomes = parse_lean_exec_output(fake_stdout, 4).expect("parse wire output");
    assert!(matches!(outcomes[0], LeanExecOutcome::Stepped { rip_rel: 3, .. }));
    assert_eq!(outcomes[1], LeanExecOutcome::DecodeFail);
    assert_eq!(outcomes[2], LeanExecOutcome::StepFail);
    assert_eq!(outcomes[3], LeanExecOutcome::OutOfFuel { fuel: 64 });

    // Error paths on wire output.
    assert!(parse_lean_exec_output(fake_stdout, 5).is_err());
    assert!(parse_lean_exec_output("EXEC|0|BOGUS\n", 1).is_err());
    assert!(parse_lean_exec_output("EXEC|0|DECODE_FAIL\nEXEC|0|DECODE_FAIL\n", 1).is_err());

    // Strict coverage fails when DecodeFail/StepFail is present, while default
    // mode passes with honest backlog counts.
    let subset = vec![corpus[0].clone(), corpus[4].clone()];
    let subset_outcomes = vec![outcomes[0].clone(), LeanExecOutcome::DecodeFail];
    let normal_rep =
        assemble_exec_report(&subset, &subset_outcomes, false).expect("assemble normal report");
    assert!(normal_rep.passed);
    assert_eq!(normal_rep.total_passed, 1);
    assert_eq!(normal_rep.total_decode_fail, 1);
    assert_eq!(normal_rep.bands[&ExecBand::ScalarGpr].passed, 1);
    assert_eq!(normal_rep.bands[&ExecBand::RepString].decode_fail, 1);

    let strict_rep =
        assemble_exec_report(&subset, &subset_outcomes, true).expect("assemble strict report");
    assert!(!strict_rep.passed);
    assert!(strict_rep.strict_coverage);

    // A vacuous batch where every record hits DecodeFail/StepFail (zero
    // verified Pass/TrapPredicted records) must NOT pass even when
    // strict_coverage is false.
    let vacuous_rep = assemble_exec_report(
        &subset,
        &[LeanExecOutcome::DecodeFail, LeanExecOutcome::StepFail],
        false,
    )
    .expect("assemble vacuous report");
    assert!(!vacuous_rep.passed);
    assert_eq!(vacuous_rep.total_passed, 0);
    assert_eq!(vacuous_rep.total_trap_predicted, 0);
    assert_eq!(vacuous_rep.total_decode_fail, 1);
    assert_eq!(vacuous_rep.total_step_fail, 1);
}

#[cfg(unix)]
#[test]
fn cli_exec_subcommand_runs_with_stub_lean_and_enforces_exit_codes() {
    let tmp = TempDir::new("cli");
    let fake_lean = tmp.path().join("fake_lean.sh");
    write_executable(
        &fake_lean,
        "#!/bin/sh\n\
         cat >/dev/null\n\
         echo 'EXEC|0|OK|rip=3|halted=0|flags=0|undef=0|oob=0|regs=42,0,0,23,0,0,0,0,0,0,0,0,0,0,0,0|mem=-'\n\
         echo 'EXEC|1|OK|rip=3|halted=0|flags=0|undef=2064|oob=0|regs=4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0|mem=-'\n\
         echo 'EXEC|2|OK|rip=2|halted=0|flags=0|undef=0|oob=0|regs=287454020,0,0,0,0,0,0,7340048,0,0,0,0,0,0,0,0|mem=16:68,17:51,18:34,19:17'\n\
         echo 'EXEC|3|OK|rip=0|halted=0|flags=0|undef=0|oob=1|regs=1,0,0,0,0,0,0,7348224,0,0,0,0,0,0,0,0|mem=-'\n\
         echo 'EXEC|4|DECODE_FAIL'\n\
         echo 'EXEC|5|OK|rip=2|halted=0|flags=0|undef=0|oob=0|regs=2864434266,0,0,0,0,0,0,7340040,0,0,0,0,0,0,0,0|mem=8:90'\n\
         echo 'EXEC|6|STEP_FAIL'\n",
    );

    // Default self-test passes (exit 0) with 3 bands populated.
    let out = Command::new(bin_path())
        .args(["exec", "--self-test", "--lean-bin"])
        .arg(&fake_lean)
        .arg("--pretty")
        .output()
        .expect("run anneal-isa-oracle exec");
    assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
    let report: ExecBatchReport =
        serde_json::from_slice(&out.stdout).expect("parse exec JSON output");
    assert_eq!(report.schema, EXEC_REPORT_SCHEMA);
    assert!(report.passed);
    assert_eq!(report.total_records, 7);
    assert_eq!(report.total_passed, 4);
    assert_eq!(report.total_trap_predicted, 1);
    assert_eq!(report.total_decode_fail, 1);
    assert_eq!(report.total_step_fail, 1);

    // --strict-coverage fails (exit 1) because Band 2 & Band 3 backlog items
    // returned DECODE_FAIL / STEP_FAIL.
    let strict_out = Command::new(bin_path())
        .args(["exec", "--self-test", "--strict-coverage", "--lean-bin"])
        .arg(&fake_lean)
        .output()
        .expect("run strict exec");
    assert_eq!(strict_out.status.code(), Some(1));

    // Missing --lean-bin exits with usage code 2.
    let no_lean =
        Command::new(bin_path()).args(["exec", "--self-test"]).output().expect("run missing lean");
    assert_eq!(no_lean.status.code(), Some(2));
}
