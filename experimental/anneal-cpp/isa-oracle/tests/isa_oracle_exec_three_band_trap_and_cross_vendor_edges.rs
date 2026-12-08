// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-isa-oracle exec` three-band replay edges:
//! CLI band/fuel/batch-size parsing, header `cpuid_vendor` fallback,
//! fault-time trap checks, non-halted RIP checks, cross-vendor divergence,
//! and Lean wire GPR validation.

#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_isa_oracle::exec::{
    assemble_exec_report, audit_cross_vendor, evaluate_exec_record, parse_exec_jsonl,
    parse_lean_exec_output, ExecBand, ExecBatchReport, ExecRecord, ExecRecordKind,
    ExecStateSnapshot, ExecVerdictKind, LeanExecOutcome, MemPatch, DEFAULT_ARENA_SIZE,
};

static NONCE: AtomicU64 = AtomicU64::new(0);

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(tag: &str) -> Self {
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            builder.mode(0o700);
        }
        let ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let pid = std::process::id();
        for _ in 0..16 {
            let seq = NONCE.fetch_add(1, Ordering::Relaxed);
            let dir = env::temp_dir().join(format!("isa-oracle-3b-{tag}-{pid}-{ns}-{seq}"));
            if builder.create(&dir).is_ok() {
                return Self(dir);
            }
        }
        panic!("failed to create scoped temp dir for {tag}");
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScopedDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-isa-oracle")
}

#[cfg(unix)]
fn write_executable(path: &Path, body: &str) {
    use std::os::unix::fs::PermissionsExt as _;
    fs::write(path, body).expect("write stub executable");
    let mut perms = fs::metadata(path).expect("stub metadata").permissions();
    perms.set_mode(0o755);
    fs::set_permissions(path, perms).expect("chmod stub executable");
}

fn normal_jsonl(case_id: &str, body_hex: &str, obs_rip: u64) -> String {
    let regs = [0u64; 16];
    serde_json::json!({
        "record_kind": "Normal",
        "case_id": case_id,
        "body_hex": body_hex,
        "base_address": 4096,
        "arena_address": 8192,
        "initial": { "regs": regs, "rip": 4096, "arithmetic_flags": 0 },
        "observed": { "regs": regs, "rip": obs_rip, "arithmetic_flags": 0 },
    })
    .to_string()
}

fn snap(
    rip: u64,
    regs: [u64; 16],
    xmm: Option<Vec<[u64; 2]>>,
    mxcsr: Option<u32>,
) -> ExecStateSnapshot {
    ExecStateSnapshot { regs, rip, arithmetic_flags: 0, raw_rflags: None, xmm, mxcsr }
}

fn sample_normal_record(case_id: &str, vendor: &str, obs_rip: u64) -> ExecRecord {
    let base = 0x40_0000;
    let init_regs = [0u64; 16];
    let mut obs_regs = [0u64; 16];
    obs_regs[0] = 42;
    ExecRecord {
        case_id: case_id.to_owned(),
        vendor: vendor.to_owned(),
        kind: ExecRecordKind::Normal,
        band: ExecBand::ScalarGpr,
        body_hex: "4801d8".to_owned(),
        bytes: vec![0x48, 0x01, 0xD8],
        base_address: base,
        arena_address: 0x70_0000,
        arena_size: DEFAULT_ARENA_SIZE,
        default_byte: 0,
        capture_boundary: 3,
        program_kinds: vec!["Add".to_owned()],
        initial: snap(base, init_regs, Some(vec![[1, 2]; 16]), Some(0x1F80)),
        observed: Some(snap(obs_rip, obs_regs, Some(vec![[1, 2]; 16]), Some(0x1F80))),
        initial_memory: Vec::new(),
        observed_memory_diffs: Vec::new(),
        trap_signal: None,
        fault_rip: None,
    }
}

#[test]
fn band_aliases_cpuid_vendor_header_and_wire_gpr_count() {
    for (raw, expected) in [
        ("scalar", ExecBand::ScalarGpr),
        ("scalar_gpr", ExecBand::ScalarGpr),
        ("band1", ExecBand::ScalarGpr),
        ("rep", ExecBand::RepString),
        ("rep_string", ExecBand::RepString),
        ("band2", ExecBand::RepString),
        ("sandbox", ExecBand::ExtendedSandbox),
        ("extended_sandbox", ExecBand::ExtendedSandbox),
        ("band3", ExecBand::ExtendedSandbox),
    ] {
        assert_eq!(ExecBand::parse_cli(raw), Ok(expected), "band alias {raw}");
    }
    assert!(ExecBand::parse_cli("unknown_band").is_err());

    // Header omitting `vendor` falls back to `cpuid_vendor`.
    let hdr_line = r#"{"record_kind":"Header","cpuid_vendor":"GenuineIntel","arena_size":4096}"#;
    let rec_line = normal_jsonl("h1", "90", 4097);
    let jsonl = format!("{hdr_line}\n{rec_line}\n");
    let parsed = parse_exec_jsonl("fallback_trace", &jsonl).expect("parse header");
    assert_eq!(parsed.header.vendor.as_deref(), Some("GenuineIntel"));
    assert_eq!(parsed.records[0].vendor, "GenuineIntel");

    // Wire parser rejects Stepped OK payloads with fewer than 16 GPRs.
    let short_regs = "EXEC|0|OK|rip=1|halted=0|flags=0|undef=0|oob=0|regs=1,2|mem=-";
    let err = parse_lean_exec_output(short_regs, 1).unwrap_err();
    assert!(err.contains("16 GPRs"), "unexpected error: {err}");
}

#[test]
fn evaluate_exec_record_halted_normal_rip_and_trap_state_edges() {
    // `Normal` record records `halted = true` on halted outcomes and catches
    // RIP divergence when `halted = false`.
    let base = 0x40_0000;
    let rec = sample_normal_record("norm_rip", "intel", base + 3);
    let obs_regs = rec.observed.as_ref().expect("observed").regs;

    let halted_out = LeanExecOutcome::Stepped {
        rip_rel: 99,
        halted: true,
        flags: 0,
        undef_flags: 0,
        regs: obs_regs,
        mem: Vec::new(),
        oob_access: false,
    };
    let halted_rep = evaluate_exec_record(&rec, &halted_out);
    assert_eq!(halted_rep.verdict, ExecVerdictKind::Pass);
    assert!(halted_rep.halted);

    let wrong_rip_out = LeanExecOutcome::Stepped {
        rip_rel: 2,
        halted: false,
        flags: 0,
        undef_flags: 0,
        regs: obs_regs,
        mem: Vec::new(),
        oob_access: false,
    };
    let rip_rep = evaluate_exec_record(&rec, &wrong_rip_out);
    assert_eq!(rip_rep.verdict, ExecVerdictKind::Mismatch);
    assert!(!rip_rep.halted);
    assert!(rip_rep.differences.iter().any(|d| d.starts_with("rip(")));

    // `Trap` with OOB + SIGSEGV must still fail on fault-time GPR, XMM, or
    // MXCSR mismatches.
    let oob_trap = LeanExecOutcome::Stepped {
        rip_rel: 0,
        halted: false,
        flags: 0,
        undef_flags: 0,
        regs: [0u64; 16],
        mem: Vec::new(),
        oob_access: true,
    };
    let mk_trap = |obs_regs: [u64; 16], obs_xmm: Vec<[u64; 2]>, obs_mxcsr: u32| ExecRecord {
        case_id: "trap_state".to_owned(),
        vendor: "intel".to_owned(),
        kind: ExecRecordKind::Trap,
        band: ExecBand::ScalarGpr,
        body_hex: "8907".to_owned(),
        bytes: vec![0x89, 0x07],
        base_address: base,
        arena_address: 0x70_0000,
        arena_size: DEFAULT_ARENA_SIZE,
        default_byte: 0,
        capture_boundary: 2,
        program_kinds: vec!["MovStore".to_owned()],
        initial: snap(base, [0u64; 16], Some(vec![[0, 0]; 16]), Some(0x1F80)),
        observed: Some(snap(base, obs_regs, Some(obs_xmm), Some(obs_mxcsr))),
        initial_memory: Vec::new(),
        observed_memory_diffs: Vec::new(),
        trap_signal: Some("SIGSEGV".to_owned()),
        fault_rip: Some(base),
    };

    let trap_ok = mk_trap([0u64; 16], vec![[0, 0]; 16], 0x1F80);
    assert_eq!(evaluate_exec_record(&trap_ok, &oob_trap).verdict, ExecVerdictKind::TrapPredicted);

    let mut bad_regs = [0u64; 16];
    bad_regs[2] = 7;
    let trap_gpr = evaluate_exec_record(&mk_trap(bad_regs, vec![[0, 0]; 16], 0x1F80), &oob_trap);
    assert_eq!(trap_gpr.verdict, ExecVerdictKind::TrapMismatch);
    assert!(trap_gpr.differences.iter().any(|d| d.starts_with("fault_r2(")));

    let mut bad_xmm = vec![[0, 0]; 16];
    bad_xmm[0] = [9, 0];
    let trap_xmm = evaluate_exec_record(&mk_trap([0u64; 16], bad_xmm, 0x1F80), &oob_trap);
    assert_eq!(trap_xmm.verdict, ExecVerdictKind::TrapMismatch);
    assert!(trap_xmm.differences.iter().any(|d| d.starts_with("xmm(")));

    let trap_mxcsr =
        evaluate_exec_record(&mk_trap([0u64; 16], vec![[0, 0]; 16], 0x1F81), &oob_trap);
    assert_eq!(trap_mxcsr.verdict, ExecVerdictKind::TrapMismatch);
    assert!(trap_mxcsr.differences.iter().any(|d| d.starts_with("mxcsr(")));
}

#[test]
fn audit_cross_vendor_ignores_same_vendor_and_flags_rip_mem_xmm_mxcsr() {
    let base = 0x40_0000;
    let rec_a = sample_normal_record("cv_case", "intel", base + 3);
    let obs_regs = rec_a.observed.as_ref().expect("observed").regs;
    let out = LeanExecOutcome::Stepped {
        rip_rel: 3,
        halted: false,
        flags: 0,
        undef_flags: 0,
        regs: obs_regs,
        mem: Vec::new(),
        oob_access: false,
    };

    // Identical input records from the same vendor do not count as shared.
    let same_vendor = sample_normal_record("cv_case", "intel", base + 3);
    let same_sum =
        audit_cross_vendor(&[rec_a.clone(), same_vendor], &[out.clone(), out.clone()]).expect("cv");
    assert_eq!(same_sum.shared_cases, 0);
    assert_eq!(same_sum.shared_cases_unaudited, 0);
    assert!(same_sum.defined_defects.is_empty());

    // Divergent RIP, arena memory, XMM, and MXCSR across distinct vendors
    // each fail closed as cross-vendor defects.
    let rec_rip = sample_normal_record("cv_case", "amd", base + 4);
    let out_rip4 = LeanExecOutcome::Stepped {
        rip_rel: 4,
        halted: false,
        flags: 0,
        undef_flags: 0,
        regs: obs_regs,
        mem: Vec::new(),
        oob_access: false,
    };
    let sum_rip =
        audit_cross_vendor(&[rec_a.clone(), rec_rip.clone()], &[out.clone(), out_rip4.clone()])
            .expect("cv rip");
    assert_eq!(sum_rip.shared_cases, 1);
    assert_eq!(sum_rip.defined_defects.len(), 1);
    assert!(sum_rip.defined_defects[0].detail.contains("RIP differs"));
    let report = assemble_exec_report(&[rec_a.clone(), rec_rip], &[out.clone(), out_rip4], false)
        .expect("report");
    assert_eq!(report.total_mismatch, 0);
    assert_eq!(report.cross_vendor.defined_defects.len(), 1);
    assert!(!report.passed);

    let mut rec_mem = sample_normal_record("cv_case", "amd", base + 3);
    rec_mem.observed_memory_diffs.push(MemPatch { offset: 8, value: 0x55 });
    let sum_mem =
        audit_cross_vendor(&[rec_a.clone(), rec_mem], &[out.clone(), out.clone()]).expect("cv mem");
    assert_eq!(sum_mem.defined_defects.len(), 1);
    assert!(sum_mem.defined_defects[0].detail.contains("observed memory diffs differ"));

    let mut rec_xmm = sample_normal_record("cv_case", "amd", base + 3);
    rec_xmm.observed.as_mut().expect("obs").xmm = Some(vec![[9, 9]; 16]);
    let sum_xmm =
        audit_cross_vendor(&[rec_a.clone(), rec_xmm], &[out.clone(), out.clone()]).expect("cv xmm");
    assert_eq!(sum_xmm.defined_defects.len(), 1);
    assert!(sum_xmm.defined_defects[0].detail.contains("XMM state differs"));

    let mut rec_mxcsr = sample_normal_record("cv_case", "amd", base + 3);
    rec_mxcsr.observed.as_mut().expect("obs").mxcsr = Some(0x1F81);
    let sum_mxcsr = audit_cross_vendor(&[rec_a, rec_mxcsr], &[out.clone(), out]).expect("cv mxcsr");
    assert_eq!(sum_mxcsr.defined_defects.len(), 1);
    assert!(sum_mxcsr.defined_defects[0].detail.contains("MXCSR differs"));
}

#[test]
#[cfg(unix)]
fn cli_exec_fuel_batch_size_and_band_filtering_edges() {
    let dir = ScopedDir::new("cli");

    let out_fuel = Command::new(bin_path()).args(["exec", "--fuel", "0"]).output().expect("fuel 0");
    assert_eq!(out_fuel.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&out_fuel.stderr).contains("--fuel must be > 0"),
        "stderr={}",
        String::from_utf8_lossy(&out_fuel.stderr)
    );

    let out_batch =
        Command::new(bin_path()).args(["exec", "--batch-size", "0"]).output().expect("batch 0");
    assert_eq!(out_batch.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&out_batch.stderr).contains("--batch-size must be > 0"),
        "stderr={}",
        String::from_utf8_lossy(&out_batch.stderr)
    );

    let corpus_path = dir.path().join("mixed.jsonl");
    let mixed =
        format!("{}\n{}\n", normal_jsonl("s1", "4801d8", 4099), normal_jsonl("r1", "f3a4", 4098));
    fs::write(&corpus_path, mixed).expect("write corpus");

    let stub_path = dir.path().join("lean_stub.sh");
    let zero_regs = ["0"; 16].join(",");
    let stub_body = format!(
        "#!/bin/sh\ncat >/dev/null\n\
         echo 'EXEC|0|OK|rip=2|halted=0|flags=0|undef=0|oob=0|regs={zero_regs}|mem=-'\n"
    );
    write_executable(&stub_path, &stub_body);

    // `--band rep` retains only the 1 `RepString` record out of 2.
    let out_rep = Command::new(bin_path())
        .args([
            "exec",
            "--corpus",
            corpus_path.to_str().expect("utf8"),
            "--band",
            "rep",
            "--lean-bin",
            stub_path.to_str().expect("utf8"),
        ])
        .output()
        .expect("exec --band rep");
    assert_eq!(out_rep.status.code(), Some(0), "{}", String::from_utf8_lossy(&out_rep.stderr));
    let report: ExecBatchReport =
        serde_json::from_slice(&out_rep.stdout).expect("parse exec json report");
    assert_eq!(report.total_records, 1);
    assert_eq!(report.cases[0].case_id, "r1");
    assert_eq!(report.cases[0].band, ExecBand::RepString);

    // Filtering out all records exits 2 with an explicit empty-filter error.
    let out_empty = Command::new(bin_path())
        .args([
            "exec",
            "--corpus",
            corpus_path.to_str().expect("utf8"),
            "--band",
            "sandbox",
            "--lean-bin",
            stub_path.to_str().expect("utf8"),
        ])
        .output()
        .expect("exec --band sandbox");
    assert_eq!(out_empty.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&out_empty.stderr).contains("no execution records matched"),
        "stderr={}",
        String::from_utf8_lossy(&out_empty.stderr)
    );
}
