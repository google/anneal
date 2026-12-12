// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `anneal-isa-oracle`: band classification, JSONL arena/default
//! byte validation, memory mutation tracking, batch report assembly, Lean exec
//! wire parsing, ELF64 section guards, and AArch64 alias encoding masks.

use anneal_isa_oracle::{
    exec::{
        assemble_exec_report, audit_cross_vendor, classify_record_band, evaluate_exec_record,
        parse_exec_jsonl, parse_lean_exec_output, render_lean_exec_script, ExecBand, ExecRecord,
        ExecRecordKind, ExecStateSnapshot, ExecVerdictKind, LeanExecOutcome, MemPatch,
    },
    mnemonics_equivalent,
    objdump::{build_minimal_elf64, extract_elf64_section},
    Arch,
};

fn zero_snap(rip: u64) -> ExecStateSnapshot {
    ExecStateSnapshot {
        regs: [0u64; 16],
        rip,
        arithmetic_flags: 0,
        raw_rflags: None,
        xmm: None,
        mxcsr: None,
    }
}

fn sample_record(case_id: &str, vendor: &str, kind: ExecRecordKind) -> ExecRecord {
    let base = 0x40_0000u64;
    ExecRecord {
        case_id: case_id.to_owned(),
        vendor: vendor.to_owned(),
        kind,
        band: ExecBand::ScalarGpr,
        body_hex: "90".to_owned(),
        bytes: vec![0x90],
        base_address: base,
        arena_address: 0x80_0000,
        arena_size: 4096,
        default_byte: 0,
        capture_boundary: 0,
        program_kinds: vec!["Nop".to_owned()],
        initial: zero_snap(base),
        observed: (kind == ExecRecordKind::Normal).then(|| zero_snap(base + 1)),
        initial_memory: Vec::new(),
        observed_memory_diffs: Vec::new(),
        trap_signal: (kind == ExecRecordKind::Trap).then(|| "SIGSEGV".to_owned()),
        fault_rip: (kind == ExecRecordKind::Trap).then_some(base),
    }
}

fn stepped_outcome(
    rip_rel: u64,
    halted: bool,
    oob_access: bool,
    mem: Vec<MemPatch>,
) -> LeanExecOutcome {
    LeanExecOutcome::Stepped {
        rip_rel,
        halted,
        flags: 0,
        undef_flags: 0,
        regs: [0u64; 16],
        mem,
        oob_access,
    }
}

#[test]
fn band_classification_jsonl_arena_size_and_default_byte_edges() {
    assert_eq!(classify_record_band(None, &["REP_MOVSB".to_owned()], &[0x90]), ExecBand::RepString);
    assert_eq!(
        classify_record_band(None, &["VMOVDQA".to_owned()], &[0x90]),
        ExecBand::ExtendedSandbox
    );

    let zero16 = "[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]";
    let ok_jsonl = [
        r#"{"record_kind":"Normal","case_id":"d1","body_hex":"90","#,
        r#""base_address":4096,"arena_address":8192,"default_byte":170,"#,
        r#""initial":{"regs":"#,
        zero16,
        r#","rip":4096,"arithmetic_flags":0},"#,
        r#""observed":{"regs":"#,
        zero16,
        r#","rip":4097,"arithmetic_flags":0}}"#,
    ]
    .join("");
    let parsed = parse_exec_jsonl("v", &ok_jsonl).expect("valid default_byte jsonl");
    assert_eq!(parsed.records[0].default_byte, 170);

    let zero_arena = [
        r#"{"record_kind":"Normal","case_id":"z1","body_hex":"90","#,
        r#""base_address":4096,"arena_address":8192,"arena_size":0,"#,
        r#""initial":{"regs":"#,
        zero16,
        r#","rip":4096,"arithmetic_flags":0},"#,
        r#""observed":{"regs":"#,
        zero16,
        r#","rip":4097,"arithmetic_flags":0}}"#,
    ]
    .join("");
    let err = parse_exec_jsonl("v", &zero_arena).expect_err("per-record arena_size 0 must fail");
    assert!(err.contains("arena_size must be > 0"), "err={err}");

    let mut bad_rec = sample_record("bad_arena", "intel", ExecRecordKind::Normal);
    bad_rec.arena_size = 0;
    let script_err =
        render_lean_exec_script(&[bad_rec], 16).expect_err("zero arena_size must fail render");
    assert!(script_err.contains("arena_size must be > 0"), "err={script_err}");
}

#[test]
fn evaluate_record_memory_mutated_missing_observed_and_hard_failure_edges() {
    assert!(ExecVerdictKind::OutOfFuel.is_hard_failure());

    // Patching an offset to `default_byte` keeps `memory_checked` true while
    // leaving `memory_mutated` false.
    let mut rec_default_patch = sample_record("def_patch", "intel", ExecRecordKind::Normal);
    rec_default_patch.initial_memory = vec![MemPatch { offset: 0, value: 0 }];
    let out_clean = stepped_outcome(1, false, false, Vec::new());
    let rep_default = evaluate_exec_record(&rec_default_patch, &out_clean);
    assert_eq!(rep_default.verdict, ExecVerdictKind::Pass);
    assert!(rep_default.memory_checked);
    assert!(!rep_default.memory_mutated);

    // Non-default final arena write sets `memory_mutated` true.
    let mut rec_mutated = sample_record("mut_patch", "intel", ExecRecordKind::Normal);
    rec_mutated.observed_memory_diffs = vec![MemPatch { offset: 0, value: 7 }];
    let out_mutated = stepped_outcome(1, false, false, vec![MemPatch { offset: 0, value: 7 }]);
    let rep_mutated = evaluate_exec_record(&rec_mutated, &out_mutated);
    assert_eq!(rep_mutated.verdict, ExecVerdictKind::Pass);
    assert!(rep_mutated.memory_checked);
    assert!(rep_mutated.memory_mutated);

    // Normal record missing `observed` state must fail as Mismatch.
    let mut rec_missing_obs = sample_record("no_obs", "intel", ExecRecordKind::Normal);
    rec_missing_obs.observed = None;
    let rep_missing = evaluate_exec_record(&rec_missing_obs, &out_clean);
    assert_eq!(rep_missing.verdict, ExecVerdictKind::Mismatch);
    assert!(rep_missing.differences.iter().any(|d| d.contains("missing observed state")));
}

#[test]
fn assemble_report_trap_only_band_tallies_mismatch_and_cross_vendor_gpr() {
    let rec_a = sample_record("c1", "intel", ExecRecordKind::Normal);
    let out_a = stepped_outcome(1, false, false, Vec::new());
    let len_err = assemble_exec_report(&[rec_a.clone(), rec_a], &[out_a], false)
        .expect_err("mismatched record/outcome lengths must fail");
    assert!(len_err.contains("in assemble_exec_report"), "err={len_err}");

    let mut rec_checked = sample_record("m1", "intel", ExecRecordKind::Normal);
    rec_checked.initial_memory = vec![MemPatch { offset: 0, value: 0 }];
    let out_checked = stepped_outcome(1, false, false, Vec::new());

    let mut rec_mut = sample_record("m2", "intel", ExecRecordKind::Normal);
    rec_mut.observed_memory_diffs = vec![MemPatch { offset: 0, value: 7 }];
    let out_mut = stepped_outcome(1, false, false, vec![MemPatch { offset: 0, value: 7 }]);

    let mem_rep = assemble_exec_report(&[rec_checked, rec_mut], &[out_checked, out_mut], false)
        .expect("assemble memory report");
    let scalar_band = &mem_rep.bands[&ExecBand::ScalarGpr];
    assert_eq!(scalar_band.memory_checked, 2);
    assert_eq!(scalar_band.memory_mutated, 1);

    // Batch with only a TrapPredicted case must still pass.
    let trap_rec = sample_record("trap_only", "intel", ExecRecordKind::Trap);
    let trap_out = stepped_outcome(0, false, true, Vec::new());
    let trap_rep = assemble_exec_report(&[trap_rec], &[trap_out], true).expect("trap-only report");
    assert_eq!(trap_rep.total_passed, 0);
    assert_eq!(trap_rep.total_trap_predicted, 1);
    assert!(trap_rep.passed);

    // Cross-vendor GPR divergence must emit a CrossVendorDefect.
    let cv_intel = sample_record("cv_gpr", "intel", ExecRecordKind::Normal);
    let mut cv_amd = sample_record("cv_gpr", "amd", ExecRecordKind::Normal);
    cv_amd.observed.as_mut().expect("obs").regs[0] = 42;
    let cv_out = stepped_outcome(1, false, false, Vec::new());
    let cv_sum = audit_cross_vendor(&[cv_intel, cv_amd], &[cv_out.clone(), cv_out]).expect("cv");
    assert_eq!(cv_sum.defined_defects.len(), 1);
    assert!(cv_sum.defined_defects[0].detail.contains("GPR post-state differs"));
}

#[test]
fn lean_script_wire_parsing_and_elf_and_aarch64_alias_edges() {
    let mut empty_rec = sample_record("empty_bytes", "intel", ExecRecordKind::Normal);
    empty_rec.bytes.clear();
    let empty_err =
        render_lean_exec_script(&[empty_rec], 16).expect_err("empty bytes must fail render");
    assert!(empty_err.contains("bytes must not be empty"), "err={empty_err}");

    let mut watch_rec = sample_record("watch_obs", "intel", ExecRecordKind::Normal);
    watch_rec.observed_memory_diffs = vec![MemPatch { offset: 24, value: 9 }];
    let script = render_lean_exec_script(&[watch_rec], 16).expect("render script");
    assert!(script.contains("watchOffsets := [24]"), "script={script}");

    let extra_err = parse_lean_exec_output("EXEC|0|DECODE_FAIL\nEXEC|1|DECODE_FAIL\n", 1)
        .expect_err("unexpected extra index must fail");
    assert!(extra_err.contains("unexpected extra indices"), "err={extra_err}");

    let regs_csv = "0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0";
    let bool_wire = format!(
        "EXEC|0|OK|rip=1|halted=true|flags=0|undef=0|oob=false|regs={regs_csv}|mem=-\n\
         EXEC|1|OK|rip=2|halted=false|flags=0|undef=0|oob=true|regs={regs_csv}|mem=-\n"
    );
    let parsed_wire = parse_lean_exec_output(&bool_wire, 2).expect("parse bool wire values");
    assert!(matches!(
        parsed_wire[0],
        LeanExecOutcome::Stepped { rip_rel: 1, halted: true, oob_access: false, .. }
    ));
    assert!(matches!(
        parsed_wire[1],
        LeanExecOutcome::Stepped { rip_rel: 2, halted: false, oob_access: true, .. }
    ));

    // ELF64 rejects big-endian (`ELFDATA2MSB`) and `SHT_NOBITS` sections.
    let valid_elf = build_minimal_elf64(Arch::AArch64, &[0xc0, 0x03, 0x5f, 0xd6]);
    let (arch, text) = extract_elf64_section(&valid_elf, ".text").expect("valid ELF64");
    assert_eq!(arch, Arch::AArch64);
    assert_eq!(text, vec![0xc0, 0x03, 0x5f, 0xd6]);

    let mut be_elf = valid_elf.clone();
    be_elf[5] = 2;
    let be_err = extract_elf64_section(&be_elf, ".text").expect_err("ELFDATA2MSB must fail");
    assert!(be_err.contains("64-bit little-endian"), "err={be_err}");

    let mut nobits_elf = valid_elf;
    let shoff = u64::from_le_bytes(nobits_elf[40..48].try_into().unwrap()) as usize;
    let sh_type_off = shoff + 64 + 4;
    nobits_elf[sh_type_off..sh_type_off + 4].copy_from_slice(&8u32.to_le_bytes());
    let nobits_err = extract_elf64_section(&nobits_elf, ".text").expect_err("SHT_NOBITS must fail");
    assert!(nobits_err.contains("SHT_NOBITS"), "err={nobits_err}");

    // Genuine AArch64 encodings gate `sub`/`neg` and `madd`/`mul` aliases.
    let sub_xzr = 0xCB01_03E0u32.to_le_bytes();
    let sub_x1 = 0xCB02_0020u32.to_le_bytes();
    assert!(mnemonics_equivalent(Arch::AArch64, "sub", "", "neg", "x0, x1", &sub_xzr));
    assert!(!mnemonics_equivalent(Arch::AArch64, "sub", "", "neg", "x0, x1", &sub_x1));

    let madd_xzr = 0x9B02_7C20u32.to_le_bytes();
    let madd_x3 = 0x9B02_0C20u32.to_le_bytes();
    assert!(mnemonics_equivalent(Arch::AArch64, "madd", "", "mul", "x0, x1, x2", &madd_xzr));
    assert!(!mnemonics_equivalent(Arch::AArch64, "madd", "", "mul", "x0, x1, x2", &madd_x3));
}
