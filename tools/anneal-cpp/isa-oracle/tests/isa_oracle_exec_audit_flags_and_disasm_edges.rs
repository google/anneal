// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal-isa-oracle` disassembly canonicalization/aliases,
//! ELF64/prefix parsing, CLI `exec` usage and offset collection, and
//! three-band execution audit/script generation.

#![forbid(unsafe_code)]

use std::process::Command;

use anneal_isa_oracle::{
    assemble_batch_report, canonicalize_x86_mnemonic, check_detail_consistency,
    compare_disassemblers, evaluate_case_expectation,
    exec::{
        assemble_exec_report, audit_cross_vendor, classify_record_band, evaluate_exec_record,
        parse_exec_jsonl, render_lean_exec_script, ExecBand, ExecRecord, ExecRecordKind,
        ExecStateSnapshot, ExecVerdictKind, LeanExecOutcome, ARITH_FLAGS_MASK, DEFAULT_ARENA_SIZE,
    },
    is_x86_nop_90_encoding, mnemonics_equivalent,
    objdump::{build_minimal_elf64, parse_objdump_output},
    Arch, CaseExpectation, CaseReport, CaseSpec, DisasmAgreement, DisasmInsn, DisasmLeg, LeanInsn,
    LegComparison, OracleGatePolicy, X86DecoderLane,
};

#[cfg(unix)]
mod unix_stubs {
    use std::{
        env, fs,
        io::Write as _,
        os::unix::fs::DirBuilderExt as _,
        path::{Path, PathBuf},
        process::{Command, Stdio},
        sync::atomic::{AtomicU64, Ordering},
    };

    static NONCE: AtomicU64 = AtomicU64::new(0);

    pub(super) struct ScopedDir(pub(super) PathBuf);

    impl ScopedDir {
        pub(super) fn new(tag: &str) -> Self {
            let mut builder = fs::DirBuilder::new();
            builder.mode(0o700);
            let pid = std::process::id();
            for _ in 0..16 {
                let seq = NONCE.fetch_add(1, Ordering::Relaxed);
                let dir = env::temp_dir().join(format!("isa-oracle-edge-{tag}-{pid}-{seq}"));
                if builder.create(&dir).is_ok() {
                    return Self(dir);
                }
            }
            panic!("failed to create scoped temp dir");
        }
    }

    impl Drop for ScopedDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    pub(super) fn write_exec_stub(path: &Path, script: &str) {
        let mut child = Command::new("/bin/sh")
            .args(["-ceu", "cat > \"$1\" && chmod 0755 \"$1\"", "sh", path.to_str().unwrap()])
            .stdin(Stdio::piped())
            .spawn()
            .expect("spawn sh stub writer");
        child.stdin.take().unwrap().write_all(script.as_bytes()).unwrap();
        assert!(child.wait().unwrap().success());
    }
}

fn mk_leg(leg: DisasmLeg, available: bool, err: Option<&str>, gaps: usize) -> LegComparison {
    LegComparison {
        leg,
        available,
        error: err.map(str::to_owned),
        disasm_insn_count: usize::from(available),
        lean_stream_ok: true,
        stream_boundary_agree: true,
        stream_all_match: true,
        matched_insns: usize::from(available),
        fail_closed_gaps: gaps,
        mismatches: 0,
        verdicts: vec![],
    }
}

fn mk_rec(id: &str, vendor: &str, kind: ExecRecordKind, obs: Option<(u64, u64)>) -> ExecRecord {
    let snap = |rip, arithmetic_flags| ExecStateSnapshot {
        regs: [0; 16],
        rip,
        arithmetic_flags,
        raw_rflags: None,
        xmm: None,
        mxcsr: None,
    };
    ExecRecord {
        case_id: id.into(),
        vendor: vendor.into(),
        kind,
        band: ExecBand::ScalarGpr,
        body_hex: "90".into(),
        bytes: vec![0x90],
        base_address: 0x1000,
        arena_address: 0x2000,
        arena_size: DEFAULT_ARENA_SIZE,
        default_byte: 0,
        capture_boundary: 1,
        program_kinds: vec!["Nop".into()],
        initial: snap(0x1000, 0),
        observed: obs.map(|(r, f)| snap(r, f)),
        initial_memory: vec![],
        observed_memory_diffs: vec![],
        trap_signal: (kind == ExecRecordKind::Trap).then(|| "SIGSEGV".into()),
        fault_rip: (kind == ExecRecordKind::Trap).then_some(0x1000),
    }
}

#[test]
fn disasm_aliases_vec_detail_bounds_and_objdump_prefix_edges() {
    assert_eq!(canonicalize_x86_mnemonic("cmovnz"), "cmovne");
    assert_eq!(canonicalize_x86_mnemonic("cmovz"), "cmove");
    assert!(!is_x86_nop_90_encoding(&[]));
    assert!(!is_x86_nop_90_encoding(&[0x66]));
    assert!(is_x86_nop_90_encoding(&[0x66, 0x90]));

    assert!(mnemonics_equivalent(Arch::X86_64, "movabs", "", "mov", "", &[]));
    assert!(mnemonics_equivalent(Arch::X86_64, "mov", "", "movabs", "", &[]));
    assert!(!mnemonics_equivalent(Arch::X86_64, "movabs", "", "add", "", &[]));
    assert!(!mnemonics_equivalent(Arch::X86_64, "xor", "", "movabs", "", &[]));

    // AArch64 `ADD sp, x0, #0` (Rd=31, Rn=0, 0x9100_001F) aliases `MOV sp, x0`.
    let sp_dst = 0x9100_001Fu32.to_le_bytes();
    let non_sp = 0x9100_0000u32.to_le_bytes();
    assert!(mnemonics_equivalent(Arch::AArch64, "add", "", "mov", "sp, x0", &sp_dst));
    assert!(!mnemonics_equivalent(Arch::AArch64, "add", "", "mov", "sp, x0", &non_sp));

    let lean_v =
        |d: &str| LeanInsn { offset: 0, len: 4, mnemonic: "vaddps".into(), detail: d.into() };
    let ins = |bs: &[u8], mn: &str, op: &str, is_bad| DisasmInsn {
        offset: 0,
        bytes: bs.to_vec(),
        mnemonic: mn.into(),
        operands: op.into(),
        is_bad,
        locked: false,
    };
    let dis_v = |ops: &str| ins(&[0x90], "vaddps", ops, false);
    let chk_d = |det, ops| check_detail_consistency(Arch::X86_64, &lean_v(det), &dis_v(ops));
    assert_eq!(chk_d("vex=256", "(%rax), %ymm0"), None);
    assert!(chk_d("", "(%rax), %ymm0").is_some());
    assert_eq!(chk_d("", "foo_xmm0, %eax"), None);

    // Offset match with differing raw bytes skips equal-bytes mnemonic checks.
    let agr = compare_disassemblers(
        Arch::X86_64,
        Some(&[ins(&[0x90], "nop", "", false)]),
        Some(&[ins(&[0x66, 0x90], "xchg", "ax, ax", true)]),
    );
    assert!(!agr.boundaries_agree && !agr.mnemonics_agree && agr.differences.len() == 1);
    assert!(agr.differences[0].starts_with("boundary divergence:"), "{:?}", agr.differences);

    let elf = build_minimal_elf64(Arch::X86_64, &[0x90]);
    assert_eq!((u64::from_le_bytes(elf[40..48].try_into().unwrap()), elf.len()), (88, 88 + 3 * 64));

    let po = |s: &str| {
        parse_objdump_output(
            Arch::X86_64,
            DisasmLeg::LlvmObjdump,
            &format!("Disassembly of section .text:\n{s}\n"),
        )
    };
    assert!(po("   0: 90 ").unwrap_err().contains("orphan continuation line"));
    assert_eq!(po("   0: 90  nop").unwrap()[0].mnemonic, "nop");

    // `0x64` (`%fs:`) keeps a following `0x66 0x48` override, while `0x64`
    // after `0x66 0x48` clears active `REX` (`data16` stays unstripped).
    let pfx_ok = po("   0: 64 66 48 01 d8\tfs data16 add %rax,%rbx").unwrap();
    assert!(!pfx_ok[0].is_bad && pfx_ok[0].mnemonic == "add", "{pfx_ok:?}");
    let pfx_bad = po("   0: 66 48 64 01 d8\tdata16 rex.W fs add %ax,%bx").unwrap();
    assert!(pfx_bad[0].is_bad && pfx_bad[0].mnemonic == "data16", "{pfx_bad:?}");
}

#[test]
fn gate_expectation_batch_gaps_and_cli_exec_usage_offset_edges() {
    let none_agr = DisasmAgreement {
        compared: false,
        boundaries_agree: false,
        mnemonics_agree: false,
        differences: vec![],
    };
    let c_x86 = CaseSpec {
        id: "c0".into(),
        description: "c0".into(),
        arch: Arch::X86_64,
        x86_lane: X86DecoderLane::Base,
        bytes: vec![0x90],
        expectation: CaseExpectation::FullMatch,
    };
    let no_lean = OracleGatePolicy { require_lean: false, require_gnu_x86: false };
    let (ok_ll, err_ll, le_ll) = evaluate_case_expectation(
        &c_x86,
        None,
        &none_agr,
        &[mk_leg(DisasmLeg::LlvmObjdump, false, Some("tool failed"), 0)],
        no_lean,
    );
    assert!(
        !ok_ll && le_ll == 1 && err_ll.unwrap().contains("llvm-objdump unavailable: tool failed")
    );

    let gnu_req = OracleGatePolicy { require_lean: false, require_gnu_x86: true };
    let legs_g = [
        mk_leg(DisasmLeg::LlvmObjdump, true, None, 0),
        mk_leg(DisasmLeg::GnuObjdump, false, Some("missing objdump"), 0),
    ];
    let (ok_gn, err_gn, le_gn) =
        evaluate_case_expectation(&c_x86, None, &none_agr, &legs_g, gnu_req);
    assert!(
        !ok_gn
            && le_gn == 1
            && err_gn.unwrap().contains("gnu-objdump unavailable on x86-64: missing objdump")
    );

    let mk_cr = |id: &str, gaps: usize| CaseReport {
        id: id.into(),
        description: id.into(),
        arch: Arch::X86_64,
        x86_lane: X86DecoderLane::Base,
        byte_len: 1,
        bytes_hex: "90".into(),
        expectation: CaseExpectation::ReportGaps,
        expectation_ok: true,
        expectation_error: None,
        lean_stream_status: None,
        disasm_agreement: none_agr.clone(),
        legs: vec![mk_leg(DisasmLeg::LlvmObjdump, true, None, gaps)],
    };
    assert_eq!(
        assemble_batch_report(vec![mk_cr("a", 2), mk_cr("b", 1)], 0).total_fail_closed_gaps,
        3
    );

    let bin = env!("CARGO_BIN_EXE_anneal-isa-oracle");
    let help = Command::new(bin).args(["exec", "--help"]).output().unwrap();
    let h_out = String::from_utf8_lossy(&help.stdout);
    assert!(help.status.success() && help.stderr.is_empty());
    assert!(
        h_out.contains("Usage: anneal-isa-oracle exec [OPTIONS]") && h_out.contains("--self-test")
    );

    #[cfg(unix)]
    {
        use std::fs;

        use unix_stubs::{write_exec_stub, ScopedDir};

        let dir = ScopedDir::new("llvm-off'q");
        let (fake_llvm, fake_lean, lean_log) =
            (dir.0.join("fake-llvm"), dir.0.join("fake-lean"), dir.0.join("lean.log"));
        write_exec_stub(
            &fake_llvm,
            "#!/bin/sh\nprintf 'Disassembly of section .text:\\n   0: 90\\tnop\\n'\nexit 0\n",
        );
        let lean_sh = "\
#!/bin/sh
printf 'LP=%s\\n' \"${LEAN_PATH:-}\" > \"$ANNEAL_STUB_LOG\"
cat >> \"$ANNEAL_STUB_LOG\"
printf 'ORACLE|c0_stream|OK 0:1:nop\\nORACLE|c0_off_0|OK 0:1:nop\\n'
printf 'EXEC|0|OK|rip=2|halted=0|flags=0|undef=0|oob=0|'
printf 'regs=0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0|mem=-\\n'
exit 0
";
        write_exec_stub(&fake_lean, lean_sh);
        let out = Command::new(bin)
            .env("ANNEAL_STUB_LOG", &lean_log)
            .args(["--hex", "90", "--arch", "x86-64", "--allow-missing-gnu"])
            .args(["--gnu-objdump", "/nonexistent", "--llvm-objdump"])
            .args([fake_llvm.to_str().unwrap(), "--lean-bin", fake_lean.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
        assert!(fs::read_to_string(&lean_log).unwrap().contains("c0_off_0"));

        let corp = dir.0.join("c.jsonl");
        let r0 = "[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]";
        let rec_j = format!(
            "{{\"record_kind\":\"Normal\",\"case_id\":\"e\",\"body_hex\":\"90c3\",\
             \"base_address\":4096,\"arena_address\":8192,\
             \"initial\":{{\"regs\":{r0},\"rip\":4096,\"arithmetic_flags\":0}},\
             \"observed\":{{\"regs\":{r0},\"rip\":4098,\"arithmetic_flags\":0}}}}\n"
        );
        fs::write(&corp, rec_j).unwrap();
        let ex = Command::new(bin)
            .env("ANNEAL_STUB_LOG", &lean_log)
            .env("LEAN_PATH", "/prev")
            .args(["exec", "--corpus", corp.to_str().unwrap(), "--lean-bin"])
            .args([fake_lean.to_str().unwrap(), "--olean-dir", dir.0.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(ex.status.success(), "stderr={}", String::from_utf8_lossy(&ex.stderr));
        let lp_exp = format!("LP={}:/prev\n", dir.0.display());
        assert!(fs::read_to_string(&lean_log).unwrap().starts_with(&lp_exp));
    }
}

#[test]
fn exec_flags_band_jsonl_cross_vendor_report_and_script_edges() {
    assert_eq!(ARITH_FLAGS_MASK, 0x8D5);
    let stepped = |flags: u64, undef_flags: u64| LeanExecOutcome::Stepped {
        rip_rel: 1,
        halted: false,
        flags,
        undef_flags,
        regs: [0; 16],
        mem: vec![],
        oob_access: false,
    };
    let ev = |id, obs_f, f, uf| {
        evaluate_exec_record(
            &mk_rec(id, "intel", ExecRecordKind::Normal, Some((0x1001, obs_f))),
            &stepped(f, uf),
        )
    };
    for bit in [2u32, 4, 11] {
        assert_eq!(ev("f", 1 << bit, 0, 0).verdict, ExecVerdictKind::Mismatch, "bit {bit}");
    }
    assert_eq!(ev("if", 1 << 9, 0, 0).verdict, ExecVerdictKind::Pass);
    assert_eq!(ev("u0", 0, 0, 0).undef_flags_mask, 0);
    assert_eq!(ev("u1", 0, 0, ARITH_FLAGS_MASK | (1 << 9)).undef_flags_mask, ARITH_FLAGS_MASK);

    assert!(["mov16_op", "xmm_op", "ymm_op", "vex_op"].iter().all(|k| {
        classify_record_band(None, &[(*k).into()], &[0x90]) == ExecBand::ExtendedSandbox
    }));
    assert_eq!(classify_record_band(None, &["scalar_add".into()], &[0x90]), ExecBand::ScalarGpr);

    let r0 = "[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]";
    let line = |vk: &str, cb: u64| {
        format!(
            "{{\"record_kind\":\"Normal\",\"case_id\":\"c\",\"body_hex\":\"90c3\",\
         \"base_address\":4096,\"arena_address\":8192,\"capture_boundary\":{cb}{vk},\
         \"initial\":{{\"regs\":{r0},\"rip\":4096,\"arithmetic_flags\":0}},\
         \"observed\":{{\"regs\":{r0},\"rip\":4098,\"arithmetic_flags\":0}}}}"
        )
    };
    let hdr = r#"{"record_kind":"Header","vendor":"intel","arena_size":8192}"#;
    let parsed = parse_exec_jsonl(
        "t",
        &format!("{hdr}\n{}\n{}\n", line(r#","vendor":"amd""#, 2), line(r#","vendor":"   ""#, 2)),
    )
    .unwrap();
    assert_eq!(
        (parsed.records[0].vendor.as_str(), parsed.records[1].vendor.as_str()),
        ("amd", "intel")
    );
    assert!(parse_exec_jsonl("bad_cb", &format!("{hdr}\n{}\n", line("", 3))).is_err());

    let st0 = stepped(0, 0);
    let nr = |v, o| mk_rec("n", v, ExecRecordKind::Normal, o);
    let tr = |v| mk_rec("t", v, ExecRecordKind::Trap, Some((0x1000, 0)));
    let cv = audit_cross_vendor(
        &[nr("intel", Some((0x1001, 0))), nr("amd", None), tr("intel"), tr("amd")],
        &[st0.clone(), st0.clone(), st0.clone(), st0.clone()],
    )
    .unwrap();
    assert_eq!((cv.shared_cases, cv.defined_defects.len()), (0, 0));

    let pass_r = nr("intel", Some((0x1001, 0)));
    let mis_r = nr("intel", Some((0x1002, 0)));
    let trap_r = tr("intel");
    let aer =
        |rs: &[ExecRecord], os: &[LeanExecOutcome]| assemble_exec_report(rs, os, false).unwrap();
    let rep_a = aer(&[pass_r.clone(), trap_r.clone()], &[st0.clone(), st0.clone()]);
    let rep_b = aer(&[pass_r.clone(), mis_r, trap_r], &[st0.clone(), st0.clone(), st0.clone()]);
    let rep_c = aer(std::slice::from_ref(&pass_r), std::slice::from_ref(&st0));
    let rep_oof =
        aer(&[pass_r.clone(), pass_r.clone()], &[st0, LeanExecOutcome::OutOfFuel { fuel: 64 }]);
    assert!(!rep_a.passed && rep_a.total_trap_mismatch == 1);
    assert!(!rep_b.passed && rep_b.total_mismatch == 1 && rep_b.total_trap_mismatch == 1);
    assert!(rep_c.passed && !rep_oof.passed && rep_oof.total_out_of_fuel == 1);

    let lb = |s: &str| -> Vec<String> {
        s.split("def execQueries : List ExecQuery := [\n")
            .nth(1)
            .unwrap()
            .split("\n]\n")
            .next()
            .unwrap()
            .lines()
            .map(str::to_owned)
            .collect()
    };
    let s1 = lb(&render_lean_exec_script(std::slice::from_ref(&pass_r), 64).unwrap());
    let s2 = lb(&render_lean_exec_script(&[pass_r.clone(), pass_r], 64).unwrap());
    assert_eq!((s1.len(), s1[0].ends_with(',')), (1, false));
    assert_eq!((s2.len(), s2[0].ends_with(','), s2[1].ends_with(',')), (2, true, false));
}
