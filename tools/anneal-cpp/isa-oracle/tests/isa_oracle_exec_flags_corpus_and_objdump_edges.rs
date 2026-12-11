// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit and edge-case tests for `anneal_isa_oracle::{exec, objdump}` covering
//! `ARITH_FLAGS_MASK`, `ExecVerdictKind` predicates, 1-based JSONL error line
//! numbers, cross-vendor undefined-flag auditing, per-band report tallies,
//! `default_exec_corpus` invariants, and x86-64 `data16` prefix parsing.

use std::collections::BTreeMap;

use anneal_isa_oracle::{
    exec::{
        assemble_exec_report, audit_cross_vendor, default_exec_corpus, parse_exec_jsonl,
        BandSummary, ExecBand, ExecRecord, ExecRecordKind, ExecStateSnapshot, ExecVerdictKind,
        LeanExecOutcome, ARITH_FLAGS_MASK, DEFAULT_ARENA_SIZE,
    },
    objdump::parse_objdump_output,
    Arch, DisasmLeg,
};

const TEST_BASE_ADDR: u64 = 0x40_0000;
const TEST_ARENA_ADDR: u64 = 0x70_0000;

fn state_snapshot(rip: u64, arithmetic_flags: u64) -> ExecStateSnapshot {
    ExecStateSnapshot {
        regs: [0u64; 16],
        rip,
        arithmetic_flags,
        raw_rflags: None,
        xmm: None,
        mxcsr: None,
    }
}

fn normal_record(
    case_id: &str,
    vendor: &str,
    band: ExecBand,
    init_flags: u64,
    obs_flags: u64,
) -> ExecRecord {
    ExecRecord {
        case_id: case_id.to_owned(),
        vendor: vendor.to_owned(),
        kind: ExecRecordKind::Normal,
        band,
        body_hex: "90".to_owned(),
        bytes: vec![0x90],
        base_address: TEST_BASE_ADDR,
        arena_address: TEST_ARENA_ADDR,
        arena_size: DEFAULT_ARENA_SIZE,
        default_byte: 0,
        capture_boundary: 1,
        program_kinds: vec!["Nop".to_owned()],
        initial: state_snapshot(TEST_BASE_ADDR, init_flags),
        observed: Some(state_snapshot(TEST_BASE_ADDR + 1, obs_flags)),
        initial_memory: Vec::new(),
        observed_memory_diffs: Vec::new(),
        trap_signal: None,
        fault_rip: None,
    }
}

fn trap_record(case_id: &str, vendor: &str, band: ExecBand) -> ExecRecord {
    ExecRecord {
        case_id: case_id.to_owned(),
        vendor: vendor.to_owned(),
        kind: ExecRecordKind::Trap,
        band,
        body_hex: "8a07".to_owned(),
        bytes: vec![0x8A, 0x07],
        base_address: TEST_BASE_ADDR,
        arena_address: TEST_ARENA_ADDR,
        arena_size: DEFAULT_ARENA_SIZE,
        default_byte: 0,
        capture_boundary: 2,
        program_kinds: vec!["Mov8Load".to_owned()],
        initial: state_snapshot(TEST_BASE_ADDR, 0),
        observed: None,
        initial_memory: Vec::new(),
        observed_memory_diffs: Vec::new(),
        trap_signal: Some("SIGSEGV".to_owned()),
        fault_rip: Some(TEST_BASE_ADDR),
    }
}

fn stepped_outcome(
    rip_rel: u64,
    flags: u64,
    undef_flags: u64,
    oob_access: bool,
) -> LeanExecOutcome {
    LeanExecOutcome::Stepped {
        rip_rel,
        halted: false,
        flags,
        undef_flags,
        regs: [0u64; 16],
        mem: Vec::new(),
        oob_access,
    }
}

#[test]
fn arith_flags_mask_includes_overflow_and_verdict_classification_matrix() {
    assert_eq!(ARITH_FLAGS_MASK, (1 << 0) | (1 << 2) | (1 << 4) | (1 << 6) | (1 << 7) | (1 << 11));
    assert_ne!(ARITH_FLAGS_MASK & (1 << 11), 0, "ARITH_FLAGS_MASK must include OF bit 11");

    let matrix = [
        (ExecVerdictKind::Pass, false, false),
        (ExecVerdictKind::TrapPredicted, false, false),
        (ExecVerdictKind::DecodeFail, false, true),
        (ExecVerdictKind::StepFail, false, true),
        (ExecVerdictKind::OutOfFuel, true, false),
        (ExecVerdictKind::Mismatch, true, false),
        (ExecVerdictKind::TrapMismatch, true, false),
    ];

    for (verdict, expect_hard, expect_gap) in matrix {
        assert_eq!(
            verdict.is_hard_failure(),
            expect_hard,
            "unexpected is_hard_failure for {verdict:?}"
        );
        assert_eq!(
            verdict.is_coverage_gap(),
            expect_gap,
            "unexpected is_coverage_gap for {verdict:?}"
        );
    }
}

#[test]
fn parse_exec_jsonl_reports_one_based_line_numbers() {
    let header_line = "{\"record_kind\":\"Header\",\"vendor\":\"vendor-a\"}";
    let normal_line = [
        "{\"record_kind\":\"Normal\",\"case_id\":\"c1\",\"body_hex\":\"90\",",
        "\"base_address\":4194304,\"arena_address\":7340032,",
        "\"initial\":{\"regs\":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],\"rip\":4194304,",
        "\"arithmetic_flags\":0},",
        "\"observed\":{\"regs\":[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],\"rip\":4194305,",
        "\"arithmetic_flags\":0}}",
    ]
    .join("");
    let valid_jsonl = format!("{header_line}\n{normal_line}\n");
    let parsed = parse_exec_jsonl("valid_trace", &valid_jsonl).expect("valid JSONL must parse");
    assert_eq!(parsed.header.vendor.as_deref(), Some("vendor-a"));
    assert_eq!(parsed.records.len(), 1);

    let err_line2 = parse_exec_jsonl("trace_l2", &format!("{header_line}\n{{not_json\n"))
        .expect_err("line 2 invalid JSON must fail");
    assert!(
        err_line2.contains("trace_l2:2: invalid JSON record"),
        "expected 1-based line 2 in error, got: {err_line2}"
    );

    let err_line3_input =
        format!("{header_line}\n\n{{\"record_kind\":\"Header\",\"arena_size\":0}}\n");
    let err_line3 = parse_exec_jsonl("trace_l3", &err_line3_input)
        .expect_err("line 3 zero arena_size must fail");
    assert!(
        err_line3.contains("trace_l3:3: arena_size must be > 0"),
        "expected 1-based line 3 in error, got: {err_line3}"
    );
}

#[test]
fn audit_cross_vendor_handles_identical_nonzero_and_undefined_flag_diffs() {
    // Two vendors agree on nonzero defined CF=1 with undef_flags=0.
    let agree_cf = vec![
        normal_record("cf_agree", "intel", ExecBand::ScalarGpr, 1, 1),
        normal_record("cf_agree", "amd", ExecBand::ScalarGpr, 1, 1),
    ];
    let agree_cf_out = vec![stepped_outcome(1, 1, 0, false), stepped_outcome(1, 1, 0, false)];
    let summary_cf = audit_cross_vendor(&agree_cf, &agree_cf_out).expect("audit succeeds");
    assert_eq!(summary_cf.shared_cases, 1);
    assert_eq!(summary_cf.undefined_flag_diffs, 0);
    assert!(summary_cf.defined_defects.is_empty(), "identical CF must not raise defect");

    // Two vendors agree on zero flags even when OF (0x800) is marked undefined.
    let agree_undef = vec![
        normal_record("undef_zero", "intel", ExecBand::ScalarGpr, 0, 0),
        normal_record("undef_zero", "amd", ExecBand::ScalarGpr, 0, 0),
    ];
    let agree_undef_out =
        vec![stepped_outcome(1, 0, 1 << 11, false), stepped_outcome(1, 0, 1 << 11, false)];
    let summary_zero = audit_cross_vendor(&agree_undef, &agree_undef_out).expect("audit succeeds");
    assert_eq!(summary_zero.shared_cases, 1);
    assert_eq!(summary_zero.undefined_flag_diffs, 0);
    assert!(summary_zero.defined_defects.is_empty());

    // Three vendors diverge across all pairs on undefined OF (0x800) and AF
    // (0x10); undefined_flag_diffs must count the shared case once, not 3x.
    let undef_mask = (1 << 11) | (1 << 4);
    let three_vendor_undef = vec![
        normal_record("undef_3way", "intel", ExecBand::ScalarGpr, 0, 0),
        normal_record("undef_3way", "amd", ExecBand::ScalarGpr, 0, 1 << 11),
        normal_record("undef_3way", "via", ExecBand::ScalarGpr, 0, 1 << 4),
    ];
    let three_vendor_out = vec![
        stepped_outcome(1, 0, undef_mask, false),
        stepped_outcome(1, 0, undef_mask, false),
        stepped_outcome(1, 0, undef_mask, false),
    ];
    let summary_3way =
        audit_cross_vendor(&three_vendor_undef, &three_vendor_out).expect("audit succeeds");
    assert_eq!(summary_3way.shared_cases, 1);
    assert_eq!(summary_3way.undefined_flag_diffs, 1);
    assert!(summary_3way.defined_defects.is_empty());

    // Negative check: diverging on defined CF=1 vs CF=0 fails cross-vendor.
    let disagree_def = vec![
        normal_record("cf_defect", "intel", ExecBand::ScalarGpr, 0, 1),
        normal_record("cf_defect", "amd", ExecBand::ScalarGpr, 0, 0),
    ];
    let disagree_out = vec![stepped_outcome(1, 1, 0, false), stepped_outcome(1, 0, 0, false)];
    let summary_def = audit_cross_vendor(&disagree_def, &disagree_out).expect("audit succeeds");
    assert_eq!(summary_def.undefined_flag_diffs, 0);
    assert_eq!(summary_def.defined_defects.len(), 1);
}

#[test]
fn assemble_exec_report_tallies_every_verdict_and_undef_mask_per_band() {
    let records = vec![
        normal_record("s_pass_undef", "v1", ExecBand::ScalarGpr, 0, 0),
        trap_record("s_trap_pred", "v1", ExecBand::ScalarGpr),
        normal_record("s_dec_fail", "v1", ExecBand::ScalarGpr, 0, 0),
        normal_record("s_step_fail", "v1", ExecBand::ScalarGpr, 0, 0),
        normal_record("s_oof", "v1", ExecBand::ScalarGpr, 0, 0),
        normal_record("s_mismatch", "v1", ExecBand::ScalarGpr, 0, 0),
        trap_record("s_trap_mis", "v1", ExecBand::ScalarGpr),
        normal_record("r_step_fail", "v1", ExecBand::RepString, 0, 0),
        normal_record("x_pass_clean", "v1", ExecBand::ExtendedSandbox, 0, 0),
    ];
    let outcomes = vec![
        stepped_outcome(1, 0, 1 << 11, false),
        stepped_outcome(0, 0, 0, true),
        LeanExecOutcome::DecodeFail,
        LeanExecOutcome::StepFail,
        LeanExecOutcome::OutOfFuel { fuel: 16 },
        stepped_outcome(1, 0, 0, false),
        stepped_outcome(0, 0, 0, false),
        LeanExecOutcome::StepFail,
        stepped_outcome(1, 0, 0, false),
    ];
    // Make `s_mismatch` have differing observed flags so verdict is Mismatch.
    let mut records = records;
    records[5].observed.as_mut().expect("observed").arithmetic_flags = 1;

    let report = assemble_exec_report(&records, &outcomes, true).expect("report assembly succeeds");
    assert!(!report.passed);
    assert_eq!(report.total_records, 9);
    assert_eq!(report.total_passed, 2);
    assert_eq!(report.total_trap_predicted, 1);
    assert_eq!(report.total_decode_fail, 1);
    assert_eq!(report.total_step_fail, 2);
    assert_eq!(report.total_out_of_fuel, 1);
    assert_eq!(report.total_mismatch, 1);
    assert_eq!(report.total_trap_mismatch, 1);

    let expected_scalar = BandSummary {
        total: 7,
        passed: 1,
        trap_predicted: 1,
        decode_fail: 1,
        step_fail: 1,
        out_of_fuel: 1,
        mismatch: 1,
        trap_mismatch: 1,
        undef_flags_masked: 1,
        memory_checked: 0,
        memory_mutated: 0,
    };
    let expected_rep = BandSummary { total: 1, step_fail: 1, ..BandSummary::default() };
    let expected_ext = BandSummary { total: 1, passed: 1, ..BandSummary::default() };
    assert_eq!(report.bands.get(&ExecBand::ScalarGpr), Some(&expected_scalar));
    assert_eq!(report.bands.get(&ExecBand::RepString), Some(&expected_rep));
    assert_eq!(report.bands.get(&ExecBand::ExtendedSandbox), Some(&expected_ext));

    // Clean passing batch with strict coverage verifies positive pass path.
    let clean_records = vec![
        normal_record("ok_1", "v1", ExecBand::ScalarGpr, 0, 0),
        trap_record("ok_2", "v1", ExecBand::ScalarGpr),
    ];
    let clean_outcomes = vec![stepped_outcome(1, 0, 0, false), stepped_outcome(0, 0, 1 << 4, true)];
    let clean_report =
        assemble_exec_report(&clean_records, &clean_outcomes, true).expect("clean report");
    assert!(clean_report.passed);
    assert_eq!(clean_report.bands[&ExecBand::ScalarGpr].undef_flags_masked, 1);
}

#[test]
fn default_exec_corpus_preserves_undef_shift_flags_rep_regs_and_vmovdqu_rip() {
    let by_id: BTreeMap<String, ExecRecord> =
        default_exec_corpus().into_iter().map(|r| (r.case_id.clone(), r)).collect();

    let shl = by_id.get("self_b1_shl_eax_2_undef_of").expect("shl case present");
    let shl_obs = shl.observed.as_ref().expect("shl observed present");
    assert_eq!(shl_obs.arithmetic_flags, (1 << 11) | (1 << 4));

    let rep = by_id.get("self_b2_rep_movsb").expect("rep movsb case present");
    let rep_obs = rep.observed.as_ref().expect("rep observed present");
    assert_eq!(rep.initial.regs[6], rep.arena_address);
    assert_eq!(rep.initial.regs[7], rep.arena_address + 64);
    assert_eq!(rep_obs.regs[6], rep.arena_address + 2);
    assert_eq!(rep_obs.regs[7], rep.arena_address + 66);
    assert_eq!(rep_obs.rip, rep.base_address + 2);

    let vmov = by_id.get("self_b3_vmovdqu_xmm0").expect("vmovdqu case present");
    let vmov_obs = vmov.observed.as_ref().expect("vmovdqu observed present");
    assert_eq!(vmov.initial.rip, vmov.base_address);
    assert_eq!(vmov_obs.rip, vmov.base_address + 4);
}

#[test]
fn objdump_retains_unstripped_data16_after_lock_and_strips_redundant_data16() {
    // Unmodeled single `data16` (`leading_data16 == count_66 == 1`) on 8-bit
    // `lock` `0x00` opcode must stay unstripped and flagged `is_bad = true`.
    let lock_data16 = "   0:\tf0 66 00 07\tlock data16 addb %al, (%rdi)\n";
    let lock_insns = parse_objdump_output(Arch::X86_64, DisasmLeg::LlvmObjdump, lock_data16)
        .expect("lock data16 line parses");
    assert_eq!(lock_insns.len(), 1);
    assert!(lock_insns[0].locked, "lock prefix must be recorded");
    assert_eq!(lock_insns[0].mnemonic, "data16");
    assert!(lock_insns[0].is_bad, "unstripped data16 after lock must be marked bad");

    // Positive pair: leading redundant `data16` before a 16-bit opcode strips
    // cleanly when `leading_data16 > 0 && leading_data16 < count_66`.
    let dup_data16 = "   0:\t66 66 01 07          \tdata16 add word ptr [rdi], ax\n";
    let dup_insns = parse_objdump_output(Arch::X86_64, DisasmLeg::LlvmObjdump, dup_data16)
        .expect("duplicate data16 line parses");
    assert_eq!(dup_insns.len(), 1);
    assert!(!dup_insns[0].locked);
    assert_eq!(dup_insns[0].mnemonic, "add");
    assert_eq!(dup_insns[0].operands, "word ptr [rdi], ax");
    assert!(!dup_insns[0].is_bad, "redundant leading data16 must strip cleanly");
}
