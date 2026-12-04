// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-isa-oracle` CLI flags (`--adversarial`,
//! `--arch` aliases, `--lane word-simd`), x86 prefix/mnemonic/operand edges,
//! and AArch64 ALU `x31` (`sp`/`wsp`/`zr`) consistency rules.

#![forbid(unsafe_code)]

use std::{
    fs::{self, DirBuilder},
    io::ErrorKind,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_isa_oracle::{
    canonicalize_x86_mnemonic, check_detail_consistency, corpus::default_adversarial_corpus,
    is_x86_nop_90_encoding, mnemonics_equivalent, Arch, BatchReport, DisasmInsn, LeanInsn,
    X86DecoderLane,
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
                Err(e) => panic!("create temp dir {}: {e}", path.display()),
            }
        }
        panic!("exhausted 64 attempts creating temp dir for {tag}");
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
    fs::write(&tmp, body).unwrap();
    fs::set_permissions(&tmp, fs::Permissions::from_mode(0o755)).unwrap();
    fs::rename(&tmp, &final_path).unwrap();
    final_path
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

fn lean_insn(mnemonic: &str, detail: &str) -> LeanInsn {
    LeanInsn { offset: 0, len: 4, mnemonic: mnemonic.to_string(), detail: detail.to_string() }
}

#[test]
fn x86_canonical_alias_segment_prefix_nop_and_vec_underscore_edges() {
    // `cmovpe` canonicalizes to `cmovp`.
    assert_eq!(canonicalize_x86_mnemonic("cmovpe"), "cmovp");
    assert_eq!(canonicalize_x86_mnemonic("CMOVPE"), "cmovp");

    // `0x3E` (DS) and `0x65` (GS) segment overrides clear prior `REX.B=1`.
    assert!(is_x86_nop_90_encoding(&[0x41, 0x3E, 0x90]));
    assert!(is_x86_nop_90_encoding(&[0x41, 0x65, 0x90]));
    assert!(!is_x86_nop_90_encoding(&[0x41, 0x90]));

    // Underscore before `xmm0` is not a vector register operand (`foo_xmm0`).
    let sym_dis = disasm_insn(0, vec![0x90], "call", "foo_xmm0");
    let plain_lean =
        LeanInsn { offset: 0, len: 1, mnemonic: "call".to_string(), detail: String::new() };
    assert_eq!(check_detail_consistency(Arch::X86_64, &plain_lean, &sym_dis), None);
}

#[test]
fn aarch64_tst_logical_imm_wsp_and_alu_x31_consistency_edges() {
    // 64-bit `ands xzr, x0, #1` (`0xF240_001F`) aliases `tst` when `rd=zr`.
    let tst_imm_bytes = 0xF240_001Fu32.to_le_bytes();
    assert!(mnemonics_equivalent(Arch::AArch64, "ands", "rd=zr", "tst", "x0, #1", &tst_imm_bytes));
    assert!(!mnemonics_equivalent(Arch::AArch64, "ands", "", "tst", "x0, #1", &tst_imm_bytes));

    // `wsp` triggers AArch64 `rd=sp` parity alongside 64-bit `sp`.
    let wsp_dis = disasm_insn(0, vec![0x1F, 0x10, 0x00, 0x11], "add", "wsp, w0, #4");
    assert_eq!(check_detail_consistency(Arch::AArch64, &lean_insn("add", "rd=sp"), &wsp_dis), None);
    assert!(check_detail_consistency(Arch::AArch64, &lean_insn("add", ""), &wsp_dis).is_some());

    // Genuine `mov xzr, x0` (`orr xzr, xzr, x0`, `0xAA00_03FF`). Pairing
    // `bic`/`orn`/`eon`/`bics` with `mov` is a synthetic check pinning
    // `lean_emits_alu_x31_tags` membership (`orr` is the real `mov` alias).
    let mov_xzr = disasm_insn(0, 0xAA00_03FFu32.to_le_bytes().to_vec(), "mov", "xzr, x0");
    for mn in ["bic", "orn", "eon", "bics"] {
        assert_eq!(
            check_detail_consistency(Arch::AArch64, &lean_insn(mn, "rd=zr"), &mov_xzr),
            None,
            "expected {mn} with rd=zr to agree with mov xzr, x0"
        );
    }

    // Purely syntactic `check_detail_consistency` operand-parser edge for `bic`
    // and `bics` match arms (in AArch64 ISA, `bic`/`bics` treat `Rd=31` as
    // `xzr` and have no immediate form, so `sp` destination is not encodable).
    for mn in ["bic", "bics"] {
        let sp_dis = disasm_insn(0, Vec::new(), mn, "sp, x0, x1");
        assert_eq!(
            check_detail_consistency(Arch::AArch64, &lean_insn(mn, "rd=sp"), &sp_dis),
            None,
            "expected {mn} sp, ... with rd=sp to pass"
        );
        assert!(check_detail_consistency(Arch::AArch64, &lean_insn(mn, ""), &sp_dis).is_some());
    }
}

#[cfg(unix)]
#[test]
fn cli_adversarial_disasm_only_arch_aliases_and_word_simd_lane() {
    let dir = TempDir::new("cli-edges");
    let fake_objdump = write_executable_atomic(
        &dir.0,
        "fake-objdump",
        "#!/bin/sh\n\
         case \" $* \" in\n\
           *\" --x86-asm-syntax=intel \"*|*\" -M intel \"*) printf '  0:\\t90\\tnop\\n' ;;\n\
           *) printf '  0:\\td503201f\\tnop\\n' ;;\n\
         esac\n\
         exit 0\n",
    );
    let objdump_s = fake_objdump.to_str().unwrap();
    let bin = env!("CARGO_BIN_EXE_anneal-isa-oracle");

    // `--adversarial --disasm-only` runs the entire built-in corpus.
    let adv = Command::new(bin)
        .args([
            "--adversarial",
            "--disasm-only",
            "--llvm-objdump",
            objdump_s,
            "--gnu-objdump",
            objdump_s,
        ])
        .output()
        .unwrap();
    assert!(
        matches!(adv.status.code(), Some(0 | 1)),
        "expected BatchReport exit (0 or 1), got {:?}: stderr={}",
        adv.status.code(),
        String::from_utf8_lossy(&adv.stderr)
    );
    let adv_rep: BatchReport = serde_json::from_slice(&adv.stdout).expect("BatchReport JSON");
    assert_eq!(adv_rep.cases.len(), default_adversarial_corpus().len());

    // `--lane word-simd` selects `X86DecoderLane::WordSimd`, and arch aliases
    // (`x86_64`, `x64`, `arm64`) resolve to expected `Arch` variants.
    let cases = [
        ("word-simd", "x86_64", "90", Arch::X86_64, X86DecoderLane::WordSimd),
        ("base", "x64", "90", Arch::X86_64, X86DecoderLane::Base),
        ("base", "arm64", "1f2003d5", Arch::AArch64, X86DecoderLane::Base),
    ];
    for (lane, arch_flag, hex, exp_arch, exp_lane) in cases {
        let out = Command::new(bin)
            .args([
                "--disasm-only",
                "--arch",
                arch_flag,
                "--lane",
                lane,
                "--hex",
                hex,
                "--llvm-objdump",
                objdump_s,
                "--gnu-objdump",
                objdump_s,
            ])
            .output()
            .unwrap();
        assert_eq!(
            out.status.code(),
            Some(0),
            "arch={arch_flag} lane={lane} failed: stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
        let rep: BatchReport = serde_json::from_slice(&out.stdout).expect("BatchReport JSON");
        assert_eq!(rep.cases.len(), 1);
        assert_eq!(rep.cases[0].arch, exp_arch);
        assert_eq!(rep.cases[0].x86_lane, exp_lane);
    }
}
