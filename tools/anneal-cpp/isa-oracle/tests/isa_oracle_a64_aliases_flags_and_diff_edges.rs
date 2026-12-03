// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_isa_oracle` AArch64 mnemonic aliases, detail
//! consistency checks (`vex=128`/`256`, `eor` `rd=zr`), `nop`/self-`xchg`
//! disassembler equivalence, and CLI `--elf` `--arch` override plus per-ISA
//! instruction-window batching.

#![forbid(unsafe_code)]

use std::{
    fs::{self, DirBuilder},
    io::ErrorKind,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_isa_oracle::{
    check_detail_consistency, compare_disassemblers, mnemonics_equivalent,
    objdump::build_minimal_elf64, Arch, BatchReport, DisasmInsn, LeanInsn,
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
        panic!("exhausted 64 attempts creating exclusive temp dir for {tag}");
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

#[test]
fn aarch64_mnemonic_aliases_encoding_and_detail_gates() {
    let le = |w: u32| w.to_le_bytes().to_vec();

    // Shifted-register (`0x2B00_001F`) and extended-register (`0x2B20_001F`)
    // `adds` (`cmn w0, w0`) aliases with `Rd=31` require `rd=zr`.
    for w in [0x2B00_001Fu32, 0x2B20_001Fu32] {
        assert!(mnemonics_equivalent(Arch::AArch64, "adds", "rd=zr", "cmn", "w0, w0", &le(w)));
        assert!(!mnemonics_equivalent(Arch::AArch64, "adds", "", "cmn", "w0, w0", &le(w)));
    }
    assert!(!mnemonics_equivalent(
        Arch::AArch64,
        "adds",
        "rd=zr",
        "cmn",
        "w0, w0",
        &le(0x0B00_001F)
    ));

    // Shifted-register (`0x6B00_001F`) and extended-register (`0x6B20_001F`)
    // `subs` (`cmp w0, w0`) aliases with `Rd=31` require `rd=zr`.
    for w in [0x6B00_001Fu32, 0x6B20_001Fu32] {
        assert!(mnemonics_equivalent(Arch::AArch64, "subs", "rd=zr", "cmp", "w0, w0", &le(w)));
        assert!(!mnemonics_equivalent(Arch::AArch64, "subs", "", "cmp", "w0, w0", &le(w)));
    }
    assert!(!mnemonics_equivalent(
        Arch::AArch64,
        "subs",
        "rd=zr",
        "cmp",
        "w0, w0",
        &le(0x4B00_001F)
    ));

    // `subs` / `negs`, bitfield (`ubfm`, `sbfm`, `bfm`), and `csinc`/`csinv`.
    assert!(mnemonics_equivalent(Arch::AArch64, "subs", "", "negs", "x0, x0", &le(0x6B00_03E0)));
    assert!(!mnemonics_equivalent(Arch::AArch64, "subs", "", "negs", "x0, x0", &le(0x6B00_0000)));

    for alias in ["lsl", "lsr", "ubfx", "ubfiz", "uxtb", "uxth"] {
        assert!(mnemonics_equivalent(Arch::AArch64, "ubfm", "", alias, "x0, x1", &le(0x5300_0000)));
        assert!(!mnemonics_equivalent(
            Arch::AArch64,
            "ubfm",
            "",
            alias,
            "x0, x1",
            &le(0x1300_0000)
        ));
    }
    for alias in ["asr", "sbfx", "sbfiz", "sxtb", "sxth", "sxtw"] {
        assert!(mnemonics_equivalent(Arch::AArch64, "sbfm", "", alias, "x0, x1", &le(0x1300_0000)));
        assert!(!mnemonics_equivalent(
            Arch::AArch64,
            "sbfm",
            "",
            alias,
            "x0, x1",
            &le(0x5300_0000)
        ));
    }
    for alias in ["bfi", "bfxil"] {
        assert!(mnemonics_equivalent(Arch::AArch64, "bfm", "", alias, "x0, x1", &le(0x3300_0000)));
        assert!(!mnemonics_equivalent(Arch::AArch64, "bfm", "", alias, "x0, x1", &le(0x5300_0000)));
    }
    assert!(mnemonics_equivalent(
        Arch::AArch64,
        "csinc",
        "",
        "cinc",
        "w0, w0, eq",
        &le(0x1A80_0400)
    ));
    assert!(!mnemonics_equivalent(
        Arch::AArch64,
        "csinc",
        "",
        "cinc",
        "w0, w0, eq",
        &le(0x1A80_0000)
    ));
    assert!(mnemonics_equivalent(Arch::AArch64, "csinc", "", "cset", "w0, eq", &le(0x1A9F_17E0)));
    assert!(!mnemonics_equivalent(Arch::AArch64, "csinc", "", "cset", "w0, eq", &le(0x1A9F_13E0)));
    assert!(mnemonics_equivalent(
        Arch::AArch64,
        "csinv",
        "",
        "cinv",
        "w0, w0, eq",
        &le(0x5A80_0000)
    ));
    assert!(!mnemonics_equivalent(
        Arch::AArch64,
        "csinv",
        "",
        "cinv",
        "w0, w0, eq",
        &le(0x5A80_0400)
    ));
    assert!(mnemonics_equivalent(Arch::AArch64, "csinv", "", "csetm", "w0, eq", &le(0x5A9F_13E0)));
    assert!(!mnemonics_equivalent(Arch::AArch64, "csinv", "", "csetm", "w0, eq", &le(0x5A9F_17E0)));
}

#[test]
fn detail_consistency_and_x86_nop_self_xchg_edges() {
    // Contradictory `vex=128,vex=256` must report the contradiction directly.
    let x_dis = disasm_insn(0, vec![0xc5, 0xf8, 0x10, 0xc1], "vmovups", "xmm0, xmm1");
    let x_lean = LeanInsn {
        offset: 0,
        len: 4,
        mnemonic: "vmovups".to_string(),
        detail: "vex=128,vex=256".to_string(),
    };
    let vex_err = check_detail_consistency(Arch::X86_64, &x_lean, &x_dis).unwrap();
    assert!(vex_err.contains("contradictory VEX width tags"), "got {vex_err}");

    // Synthetic mismatch probe (`mov xzr, x0` lowers from `orr`, not `eor`)
    // ensuring `"eor"` remains active in `lean_emits_alu_x31_tags`.
    let eor_mov_dis = disasm_insn(0, vec![0x1f, 0x00, 0x01, 0xca], "mov", "xzr, x0");
    let eor_bad =
        LeanInsn { offset: 0, len: 4, mnemonic: "eor".to_string(), detail: String::new() };
    let eor_err = check_detail_consistency(Arch::AArch64, &eor_bad, &eor_mov_dis).unwrap();
    assert!(eor_err.contains("rd=zr"), "got {eor_err}");
    let eor_ok =
        LeanInsn { offset: 0, len: 4, mnemonic: "eor".to_string(), detail: "rd=zr".to_string() };
    assert_eq!(check_detail_consistency(Arch::AArch64, &eor_ok, &eor_mov_dis), None);

    // `compare_disassemblers`: `nop` matches `0x90` self-`xchg`, not `41 90`.
    let nop_llvm = [disasm_insn(0, vec![0x90], "nop", "")];
    let xchg_gnu = [disasm_insn(0, vec![0x90], "xchg", "eax, eax")];
    let agree = compare_disassemblers(Arch::X86_64, Some(&nop_llvm), Some(&xchg_gnu));
    assert!(agree.mnemonics_agree && agree.differences.is_empty(), "{agree:?}");

    let r8_llvm = [disasm_insn(0, vec![0x41, 0x90], "nop", "")];
    let r8_gnu = [disasm_insn(0, vec![0x41, 0x90], "xchg", "r8d, eax")];
    let disagree = compare_disassemblers(Arch::X86_64, Some(&r8_llvm), Some(&r8_gnu));
    assert!(!disagree.mnemonics_agree && !disagree.differences.is_empty());
}

#[cfg(unix)]
#[test]
fn cli_elf_arch_override_and_window_batching_edges() {
    let dir = TempDir::new("cli-elf");
    let fake_objdump = write_executable_atomic(
        &dir.0,
        "fake-objdump",
        "#!/bin/sh\n\
         case \" $* \" in\n\
           *\" --x86-asm-syntax=intel \"*|*\" -M intel \"*) echo '  0:\t90\tnop' ;;\n\
           *) echo '  0:\td503201f\tnop' ;;\n\
         esac\n",
    );
    let fake_lean_src = [
        "#!/usr/bin/env python3",
        "import re, sys",
        r#"pat = re.compile(r'id := "([^"]+)", lane := ([^,]+).*bytes := \[([^\]]*)\]')"#,
        "for line in sys.stdin:",
        "    m = pat.search(line)",
        "    if not m:",
        "        continue",
        "    qid, lane, raw = m.groups()",
        "    n = len([x for x in raw.split(',') if x.strip()])",
        "    if qid == 'c0_stream':",
        "        w = 1 if 'x86' in lane.lower() else 4",
        "        print(f'ORACLE|{qid}|OK 0:{w}:nop')",
        "    elif 'x86' in lane.lower():",
        "        assert n == 16, f'expected 16-byte x86 window, got {n}'",
        "        print(f'ORACLE|{qid}|OK 0:1:nop')",
        "    else:",
        "        assert n == 4, f'expected 4-byte aarch64 window, got {n}'",
        "        print(f'ORACLE|{qid}|OK 0:4:nop')",
        "",
    ]
    .join("\n");
    let fake_lean = write_executable_atomic(&dir.0, "fake-lean", &fake_lean_src);

    let bin = env!("CARGO_BIN_EXE_anneal-isa-oracle");
    let objdump_s = fake_objdump.to_str().unwrap();
    let lean_s = fake_lean.to_str().unwrap();

    // 20-byte x86-64 ELF probes a strict 16-byte `c0_off_0` window.
    let x86_elf = dir.0.join("x86.elf");
    fs::write(&x86_elf, build_minimal_elf64(Arch::X86_64, &[0x90u8; 20])).unwrap();
    let x86_out = Command::new(bin)
        .args([
            "--elf",
            x86_elf.to_str().unwrap(),
            "--lean-bin",
            lean_s,
            "--llvm-objdump",
            objdump_s,
            "--gnu-objdump",
            objdump_s,
        ])
        .output()
        .unwrap();
    assert_eq!(
        x86_out.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&x86_out.stderr)
    );
    let x86_rep: BatchReport = serde_json::from_slice(&x86_out.stdout).unwrap();
    assert!(x86_rep.passed && x86_rep.cases.len() == 1);
    assert_eq!(x86_rep.cases[0].arch, Arch::X86_64);
    assert_eq!(x86_rep.cases[0].byte_len, 20);

    // Passing `--arch aarch64` on an x86-64 ELF header must override
    // `detected_arch` and slice a strict 4-byte AArch64 `c0_off_0` window.
    let mut a64_bytes = 0xD503_201Fu32.to_le_bytes().to_vec();
    a64_bytes.extend_from_slice(&0xD503_201Fu32.to_le_bytes());
    let override_elf = dir.0.join("override.elf");
    fs::write(&override_elf, build_minimal_elf64(Arch::X86_64, &a64_bytes)).unwrap();
    let a64_out = Command::new(bin)
        .args([
            "--elf",
            override_elf.to_str().unwrap(),
            "--arch",
            "aarch64",
            "--lean-bin",
            lean_s,
            "--llvm-objdump",
            objdump_s,
            "--gnu-objdump",
            objdump_s,
        ])
        .output()
        .unwrap();
    assert_eq!(
        a64_out.status.code(),
        Some(0),
        "stderr={}",
        String::from_utf8_lossy(&a64_out.stderr)
    );
    let a64_rep: BatchReport = serde_json::from_slice(&a64_out.stdout).unwrap();
    assert!(a64_rep.passed && a64_rep.cases.len() == 1);
    assert_eq!(a64_rep.cases[0].arch, Arch::AArch64);
    assert_eq!(a64_rep.cases[0].byte_len, 8);
}
