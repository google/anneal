// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case coverage for `anneal_isa_oracle`: `compare_against_lean` verdict
//! classifications, `evaluate_case_expectation` gate checks, `LEAN_PATH`
//! preservation, `objdump` section flags, and CLI flag validation.

#![forbid(unsafe_code)]

use std::process::Command;

use anneal_isa_oracle::{
    compare_against_lean, evaluate_case_expectation, Arch, CaseExpectation, CaseSpec,
    DisasmAgreement, DisasmInsn, DisasmLeg, InsnVerdictKind, LeanDecodeStatus, LeanInsn,
    LegComparison, OracleGatePolicy, X86DecoderLane,
};

fn disasm_insn(offset: u64, bytes: &[u8], mnemonic: &str, is_bad: bool) -> DisasmInsn {
    DisasmInsn {
        offset,
        bytes: bytes.to_vec(),
        mnemonic: mnemonic.to_string(),
        operands: String::new(),
        locked: false,
        is_bad,
    }
}

fn lean_insn(offset: u64, len: usize, mnemonic: &str) -> LeanInsn {
    LeanInsn { offset, len, mnemonic: mnemonic.to_string(), detail: String::new() }
}

fn ok_leg(leg: DisasmLeg, insn_count: usize, stream_all_match: bool) -> LegComparison {
    LegComparison {
        leg,
        available: true,
        error: None,
        disasm_insn_count: insn_count,
        lean_stream_ok: true,
        stream_boundary_agree: true,
        stream_all_match,
        matched_insns: usize::from(stream_all_match),
        fail_closed_gaps: 0,
        mismatches: 0,
        verdicts: Vec::new(),
    }
}

#[test]
fn compare_against_lean_verdict_kinds_and_extra_stream_boundaries() {
    let bad = disasm_insn(0, &[0x0f, 0x0b], "ud2", true);
    let gap = compare_against_lean(
        Arch::X86_64,
        DisasmLeg::LlvmObjdump,
        &[bad],
        Some(&LeanDecodeStatus::DecodeNone),
        &[Some(LeanDecodeStatus::DecodeNone)],
    );
    assert_eq!(gap.fail_closed_gaps, 1);
    assert_eq!(gap.verdicts[0].kind, InsnVerdictKind::FailClosedGap);
    assert!(gap.verdicts[0].note.contains("invalid/pseudo encoding"), "{}", gap.verdicts[0].note);

    let two_b = disasm_insn(0, &[0x66, 0x90], "nop", false);
    let len_mm = compare_against_lean(
        Arch::X86_64,
        DisasmLeg::LlvmObjdump,
        &[two_b],
        Some(&LeanDecodeStatus::Ok(vec![lean_insn(0, 1, "nop")])),
        &[],
    );
    assert_eq!(len_mm.mismatches, 1);
    assert_eq!(len_mm.verdicts[0].kind, InsnVerdictKind::LengthMismatch);

    let one_b = disasm_insn(0, &[0x90], "nop", false);
    let mn_mm = compare_against_lean(
        Arch::X86_64,
        DisasmLeg::LlvmObjdump,
        std::slice::from_ref(&one_b),
        Some(&LeanDecodeStatus::Ok(vec![lean_insn(0, 1, "ret")])),
        &[],
    );
    assert_eq!(mn_mm.mismatches, 1);
    assert_eq!(mn_mm.verdicts[0].kind, InsnVerdictKind::MnemonicMismatch);

    let extra = compare_against_lean(
        Arch::X86_64,
        DisasmLeg::LlvmObjdump,
        &[one_b],
        Some(&LeanDecodeStatus::Ok(vec![lean_insn(0, 1, "nop"), lean_insn(1, 1, "ret")])),
        &[],
    );
    assert_eq!(extra.mismatches, 1);
    assert_eq!(extra.verdicts.len(), 2);
    assert_eq!(extra.verdicts[1].kind, InsnVerdictKind::BoundaryMismatch);
    assert_eq!(extra.verdicts[1].offset, 1);
    assert!(extra.verdicts[1].note.contains("absent from disassembler"));
}

#[test]
fn evaluate_case_gate_objdump_failures_and_expectation_mismatches() {
    let case = |exp| CaseSpec {
        id: "c0".to_string(),
        description: "gate test".to_string(),
        arch: Arch::X86_64,
        x86_lane: X86DecoderLane::Base,
        bytes: vec![0x90],
        expectation: exp,
    };
    let agree = DisasmAgreement {
        compared: true,
        boundaries_agree: true,
        mnemonics_agree: true,
        differences: Vec::new(),
    };
    let pol = OracleGatePolicy { require_lean: true, require_gnu_x86: true };
    let ok_stream = LeanDecodeStatus::Ok(vec![lean_insn(0, 1, "nop")]);

    let (ok_miss, r_miss, errs_miss) = evaluate_case_expectation(
        &case(CaseExpectation::ReportGaps),
        Some(&ok_stream),
        &agree,
        &[],
        pol,
    );
    assert!(!ok_miss && errs_miss >= 1);
    assert!(r_miss.as_deref().unwrap_or("").contains("llvm-objdump leg missing"), "{r_miss:?}");

    let (ok_l0, r_l0, errs_l0) = evaluate_case_expectation(
        &case(CaseExpectation::ReportGaps),
        Some(&ok_stream),
        &agree,
        &[ok_leg(DisasmLeg::LlvmObjdump, 0, true), ok_leg(DisasmLeg::GnuObjdump, 1, true)],
        pol,
    );
    assert!(!ok_l0 && errs_l0 >= 1);
    assert!(
        r_l0.as_deref().unwrap_or("").contains("llvm-objdump decoded 0 instructions"),
        "{r_l0:?}"
    );

    let (ok_g0, r_g0, errs_g0) = evaluate_case_expectation(
        &case(CaseExpectation::ReportGaps),
        Some(&ok_stream),
        &agree,
        &[ok_leg(DisasmLeg::LlvmObjdump, 1, true), ok_leg(DisasmLeg::GnuObjdump, 0, true)],
        pol,
    );
    assert!(!ok_g0 && errs_g0 >= 1);
    assert!(
        r_g0.as_deref().unwrap_or("").contains("gnu-objdump decoded 0 instructions"),
        "{r_g0:?}"
    );

    let div_agree = DisasmAgreement {
        compared: true,
        boundaries_agree: false,
        mnemonics_agree: true,
        differences: vec!["diff".to_string()],
    };
    let both_ok = [ok_leg(DisasmLeg::LlvmObjdump, 1, true), ok_leg(DisasmLeg::GnuObjdump, 1, true)];
    let (ok_div, r_div, _) = evaluate_case_expectation(
        &case(CaseExpectation::FullMatch),
        Some(&ok_stream),
        &div_agree,
        &both_ok,
        pol,
    );
    assert!(!ok_div);
    assert!(
        r_div.as_deref().unwrap_or("").contains("disassembler divergence on FullMatch case: diff"),
        "{r_div:?}"
    );

    let (ok_edn, r_edn, _) = evaluate_case_expectation(
        &case(CaseExpectation::ExpectedDecodeNone),
        Some(&LeanDecodeStatus::Ok(Vec::new())),
        &agree,
        &both_ok,
        pol,
    );
    assert!(!ok_edn);
    assert!(r_edn.as_deref().unwrap_or("").contains("expected ExpectedDecodeNone"), "{r_edn:?}");
}

#[cfg(unix)]
mod unix_stub_tests {
    use std::{
        fs,
        os::unix::fs::DirBuilderExt,
        path::{Path, PathBuf},
        process::Command,
        sync::atomic::{AtomicU64, Ordering},
    };

    use anneal_isa_oracle::{
        objdump::{run_gnu_objdump_file, run_llvm_objdump_file},
        Arch,
    };

    static DIR_SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempDirGuard {
        path: PathBuf,
    }

    impl TempDirGuard {
        fn new(tag: &str) -> Self {
            for _ in 0..64 {
                let seq = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
                let dir = std::env::temp_dir()
                    .join(format!("isa_oracle_stub_{tag}_{}_{seq}", std::process::id()));
                let mut builder = fs::DirBuilder::new();
                builder.mode(0o700);
                match builder.create(&dir) {
                    Ok(()) => return Self { path: dir },
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => panic!("create temp dir {dir:?}: {e}"),
                }
            }
            panic!("exhausted temp dir attempts for {tag}");
        }
    }

    impl Drop for TempDirGuard {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.path);
        }
    }

    // Stage executable via /bin/sh so this process never holds a write fd
    // (avoids ETXTBSY races on Linux).
    fn stage_script(path: &Path, body: &str) {
        let status = Command::new("/bin/sh")
            .arg("-c")
            .arg("printf '%s' \"$2\" > \"$1\" && chmod 700 \"$1\"")
            .arg("sh")
            .arg(path)
            .arg(body)
            .status()
            .expect("spawn /bin/sh to stage stub");
        assert!(status.success(), "stage_script failed: {status}");
    }

    #[test]
    fn lean_batch_preserves_existing_lean_path_env() {
        let tmp = TempDirGuard::new("lean_path");
        let olean = tmp.path.join("oleans");
        fs::create_dir_all(&olean).expect("create olean dir");
        let expected_lp = format!("{}:/existing/lean/path", olean.display());

        let disasm_sh = tmp.path.join("disasm.sh");
        stage_script(&disasm_sh, "#!/bin/sh\nprintf '   0:\\t90\\tnop\\n'\n");

        let lean_sh = tmp.path.join("lean.sh");
        stage_script(
            &lean_sh,
            &format!(
                "#!/bin/sh\ncat >/dev/null\n\
                 if [ \"$LEAN_PATH\" != \"{expected_lp}\" ]; then\n\
                   echo \"unexpected LEAN_PATH=$LEAN_PATH\" >&2\n\
                   exit 7\n\
                 fi\n\
                 printf 'ORACLE|c0_stream|OK 0:1:nop\\nORACLE|c0_off_0|OK 0:1:nop\\n'\n"
            ),
        );

        let out = Command::new(env!("CARGO_BIN_EXE_anneal-isa-oracle"))
            .env("LEAN_PATH", "/existing/lean/path")
            .args([
                "--hex",
                "90",
                "--arch",
                "x86-64",
                "--lean-bin",
                lean_sh.to_str().unwrap(),
                "--olean-dir",
                olean.to_str().unwrap(),
                "--llvm-objdump",
                disasm_sh.to_str().unwrap(),
                "--gnu-objdump",
                disasm_sh.to_str().unwrap(),
            ])
            .output()
            .expect("run anneal-isa-oracle binary");
        assert!(
            out.status.success(),
            "status={}\nstdout={}\nstderr={}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    #[test]
    fn objdump_file_runners_forward_section_flags() {
        let tmp = TempDirGuard::new("objdump_sec");
        let elf_path = tmp.path.join("sample.elf");
        fs::write(&elf_path, b"").expect("write dummy elf path");

        let llvm_sh = tmp.path.join("llvm.sh");
        stage_script(
            &llvm_sh,
            "#!/bin/sh\n\
             case \" $* \" in\n\
               *\" --section=.custom \"*) printf '   0:\\t90\\tnop\\n' ;;\n\
               *) echo \"missing --section=.custom: $*\" >&2; exit 3 ;;\n\
             esac\n",
        );

        let gnu_sh = tmp.path.join("gnu.sh");
        stage_script(
            &gnu_sh,
            "#!/bin/sh\n\
             case \" $* \" in\n\
               *\" -j .custom \"*) printf '   0:\\t90\\tnop\\n' ;;\n\
               *) echo \"missing -j .custom: $*\" >&2; exit 4 ;;\n\
             esac\n",
        );

        let llvm_res = run_llvm_objdump_file(
            llvm_sh.to_str().unwrap(),
            Arch::X86_64,
            &elf_path,
            Some(".custom"),
        )
        .expect("llvm stub with --section=.custom should succeed");
        assert_eq!(llvm_res.len(), 1);
        assert_eq!(llvm_res[0].mnemonic, "nop");

        let gnu_res = run_gnu_objdump_file(
            gnu_sh.to_str().unwrap(),
            Arch::X86_64,
            &elf_path,
            Some(".custom"),
        )
        .expect("gnu stub with -j .custom should succeed");
        assert_eq!(gnu_res.len(), 1);
        assert_eq!(gnu_res[0].mnemonic, "nop");
    }
}

#[test]
fn cli_help_and_argument_validation_errors() {
    let bin = env!("CARGO_BIN_EXE_anneal-isa-oracle");

    let help = Command::new(bin).arg("--help").output().expect("run --help");
    assert_eq!(help.status.code(), Some(0));
    let help_out = String::from_utf8_lossy(&help.stdout);
    assert!(help_out.contains("Usage: anneal-isa-oracle"), "{help_out}");

    for (args, sub) in [
        (&["--disasm-only", "--section"][..], "--section requires a name"),
        (&["--disasm-only", "--olean-dir"][..], "--olean-dir requires a directory"),
        (&["--no-such-flag"][..], "unknown argument `--no-such-flag`"),
        (&["--disasm-only", "--hex", "90"][..], "--hex requires --arch"),
        (&["--disasm-only"][..], "specify one of --adversarial, --elf, or --hex"),
    ] {
        let out = Command::new(bin).args(args).output().expect("run cli error case");
        assert_eq!(out.status.code(), Some(2), "args={args:?}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(sub), "args={args:?}, expected `{sub}`, got `{err}`");
    }
}
