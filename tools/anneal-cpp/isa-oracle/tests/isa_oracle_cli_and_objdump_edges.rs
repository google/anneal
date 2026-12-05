// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    ffi::OsStr,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_isa_oracle::{
    assemble_batch_report,
    corpus::default_adversarial_corpus,
    format_bytes_hex,
    lean::{
        encode_lean_byte_list, parse_lean_batch_output, render_lean_batch_script, LeanBatchQuery,
        LeanQueryLane,
    },
    objdump::{build_minimal_elf64, extract_elf64_section},
    parse_hex_bytes, Arch, LeanDecodeStatus, OracleGatePolicy, X86DecoderLane,
};
use serde_json::Value;

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "anneal-isa-oracle-edges-{tag}-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        Scratch(dir)
    }

    fn write(&self, name: &str, bytes: &[u8]) -> PathBuf {
        let p = self.0.join(name);
        std::fs::write(&p, bytes).unwrap();
        p
    }

    fn write_sh(&self, name: &str, body: &str) -> PathBuf {
        let p = self.write(name, body.as_bytes());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mut perm = std::fs::metadata(&p).unwrap().permissions();
            perm.set_mode(0o755);
            std::fs::set_permissions(&p, perm).unwrap();
        }
        p
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run_cli<I: IntoIterator<Item = S>, S: AsRef<OsStr>>(args: I) -> Output {
    Command::new(env!("CARGO_BIN_EXE_anneal-isa-oracle")).args(args).output().unwrap()
}

fn out_str(b: &[u8]) -> &str {
    std::str::from_utf8(b).unwrap()
}

fn sh_str(p: &Path) -> &str {
    p.to_str().unwrap()
}

#[test]
fn cli_help_flags_and_input_validation_errors() {
    let dir = Scratch::new("cli-errs");
    let elf_p = dir.write("tiny.o", &build_minimal_elf64(Arch::X86_64, &[0x90]));
    let elf = sh_str(&elf_p);

    for flag in ["-h", "--help"] {
        let out = run_cli([flag]);
        assert!(out.status.success() && out.stderr.is_empty());
        assert!(out_str(&out.stdout).contains("Usage: anneal-isa-oracle"));
    }

    for flag in [
        "--arch",
        "--lane",
        "--hex",
        "--elf",
        "--section",
        "--lean-bin",
        "--olean-dir",
        "--llvm-objdump",
        "--gnu-objdump",
    ] {
        let out = run_cli([flag]);
        assert_eq!(out.status.code(), Some(2), "{flag}");
        assert!(out_str(&out.stderr).contains("requires a"), "{}", out_str(&out.stderr));
    }

    for (args, needle) in [
        (&["--arch", "riscv64"][..], "unsupported --arch `riscv64`"),
        (&["--lane", "avx512"], "unsupported --lane `avx512`"),
        (&["--bogus"], "unknown argument `--bogus`"),
        (&["--hex", "90", "--arch", "x86-64"], "--lean-bin <PATH> is required"),
        (&["--disasm-only"], "specify one of --adversarial, --elf, or --hex"),
        (&["--disasm-only", "--hex", "90"], "--hex requires --arch"),
        (&["--disasm-only", "--hex", "901", "--arch", "x86-64"], "odd length"),
        (&["--disasm-only", "--hex", "zz", "--arch", "x86-64"], "invalid hex byte"),
        (&["--disasm-only", "--elf", "/nonexistent/nope.o"], "failed to read"),
        (&["--disasm-only", "--elf", elf, "--section", ".nope"], "not found in ELF"),
    ] {
        let out = run_cli(args);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {}", out_str(&out.stderr));
        assert!(out_str(&out.stderr).contains(needle), "{args:?}: {}", out_str(&out.stderr));
    }
}

#[test]
fn cli_disasm_only_and_lean_stub_e2e_edges() {
    let dir = Scratch::new("e2e");
    let llvm_ok = dir.write_sh("llvm_ok.sh", "#!/bin/sh\nprintf '   0: 90  nop\\n'\n");
    let gnu_ok = dir.write_sh("gnu_ok.sh", "#!/bin/sh\nprintf '   0:\\t90 \\t\\tnop\\n'\n");
    let gnu_ret = dir.write_sh("gnu_ret.sh", "#!/bin/sh\nprintf '   0:\\tc3 \\t\\tret\\n'\n");
    let llvm_a64 = dir.write_sh("llvm_a64.sh", "#!/bin/sh\nprintf '   0: d65f03c0  ret\\n'\n");
    let gnu_a64 = dir.write_sh("gnu_a64.sh", "#!/bin/sh\nprintf '   0:\\td65f03c0 \\tret\\n'\n");
    let lean_ok = dir.write_sh(
        "lean_ok.sh",
        "#!/bin/sh\nbody=$(cat)\necho \"$body\" | grep -q 'x86BaseStream' || exit 3\n\
         echo \"$body\" | grep -q 'requireReloc := true' || exit 4\n\
         echo \"$LEAN_PATH\" | grep -q 'oleans' || exit 5\n\
         printf 'ORACLE|c0_stream|OK 0:1:nop\\nORACLE|c0_off_0|OK 0:1:nop\\n'\n",
    );
    let olean_dir = dir.0.join("oleans");
    std::fs::create_dir_all(&olean_dir).unwrap();

    // Compact vs pretty JSON in `--disasm-only --hex` mode.
    let compact = run_cli([
        "--disasm-only",
        "--hex",
        "90",
        "--arch",
        "x86-64",
        "--llvm-objdump",
        sh_str(&llvm_ok),
        "--gnu-objdump",
        sh_str(&gnu_ok),
    ]);
    assert!(compact.status.success() && compact.stderr.is_empty(), "{}", out_str(&compact.stderr));
    assert_eq!(out_str(&compact.stdout).trim_end().lines().count(), 1);
    let cv: Value = serde_json::from_str(out_str(&compact.stdout)).unwrap();
    assert_eq!(cv["passed"], true);
    assert_eq!(cv["total_insns_checked"], 1);
    assert_eq!(cv["total_matched_insns"], 0);
    assert_eq!(cv["cases"][0]["disasm_agreement"]["mnemonics_agree"], true);
    assert_eq!(cv["cases"][0]["legs"][0]["fail_closed_gaps"], 0);

    let pretty = run_cli([
        "--disasm-only",
        "--pretty",
        "--hex",
        "90",
        "--arch",
        "x86-64",
        "--llvm-objdump",
        sh_str(&llvm_ok),
        "--gnu-objdump",
        sh_str(&gnu_ok),
    ]);
    assert!(pretty.status.success() && out_str(&pretty.stdout).lines().count() > 10);

    // Disassembler mnemonic divergence exits 1 with `passed: false`.
    let div = run_cli([
        "--disasm-only",
        "--hex",
        "90",
        "--arch",
        "x86-64",
        "--llvm-objdump",
        sh_str(&llvm_ok),
        "--gnu-objdump",
        sh_str(&gnu_ret),
    ]);
    assert_eq!(div.status.code(), Some(1));
    let dv: Value = serde_json::from_str(out_str(&div.stdout)).unwrap();
    assert_eq!(dv["passed"], false);
    assert_eq!(dv["cases"][0]["disasm_agreement"]["mnemonics_agree"], false);

    // Missing GNU objdump on x86-64 fails unless `--allow-missing-gnu` is set.
    let miss_gnu = run_cli([
        "--hex",
        "90",
        "--arch",
        "x86-64",
        "--lane",
        "base",
        "--require-reloc",
        "--lean-bin",
        sh_str(&lean_ok),
        "--olean-dir",
        sh_str(&olean_dir),
        "--llvm-objdump",
        sh_str(&llvm_ok),
        "--gnu-objdump",
        "/nonexistent/objdump",
    ]);
    assert_eq!(miss_gnu.status.code(), Some(1));
    let mv: Value = serde_json::from_str(out_str(&miss_gnu.stdout)).unwrap();
    assert_eq!(mv["total_leg_errors"], 1);
    let allow_gnu = run_cli([
        "--allow-missing-gnu",
        "--hex",
        "90",
        "--arch",
        "x86-64",
        "--lane",
        "base",
        "--require-reloc",
        "--lean-bin",
        sh_str(&lean_ok),
        "--olean-dir",
        sh_str(&olean_dir),
        "--llvm-objdump",
        sh_str(&llvm_ok),
        "--gnu-objdump",
        "/nonexistent/objdump",
    ]);
    assert!(allow_gnu.status.success(), "{}", out_str(&allow_gnu.stderr));

    // ELF section extraction + auto-detected arch on x86-64 and AArch64.
    let elf_x = dir.write("x.o", &build_minimal_elf64(Arch::X86_64, &[0x90]));
    let elf_x_res = run_cli([
        "--disasm-only",
        "--elf",
        sh_str(&elf_x),
        "--section",
        ".text",
        "--llvm-objdump",
        sh_str(&llvm_ok),
        "--gnu-objdump",
        sh_str(&gnu_ok),
    ]);
    assert!(elf_x_res.status.success());
    let exv: Value = serde_json::from_str(out_str(&elf_x_res.stdout)).unwrap();
    assert_eq!(exv["cases"][0]["arch"], "x86-64");
    assert_eq!(exv["cases"][0]["bytes_hex"], "90");

    let elf_a = dir.write("a.o", &build_minimal_elf64(Arch::AArch64, &[0xc0, 0x03, 0x5f, 0xd6]));
    let elf_a_res = run_cli([
        "--disasm-only",
        "--elf",
        sh_str(&elf_a),
        "--llvm-objdump",
        sh_str(&llvm_a64),
        "--gnu-objdump",
        sh_str(&gnu_a64),
    ]);
    assert!(elf_a_res.status.success());
    assert_eq!(
        serde_json::from_str::<Value>(out_str(&elf_a_res.stdout)).unwrap()["cases"][0]["arch"],
        "a-arch64"
    );

    // `--lean-bin`, `--olean-dir`, `--lane base`, and `--require-reloc` run.
    let lean_run = run_cli([
        "--hex",
        "90",
        "--arch",
        "x86-64",
        "--lane",
        "base",
        "--require-reloc",
        "--lean-bin",
        sh_str(&lean_ok),
        "--olean-dir",
        sh_str(&olean_dir),
        "--llvm-objdump",
        sh_str(&llvm_ok),
        "--gnu-objdump",
        sh_str(&gnu_ok),
    ]);
    assert!(lean_run.status.success(), "{}", out_str(&lean_run.stderr));
    let lv: Value = serde_json::from_str(out_str(&lean_run.stdout)).unwrap();
    assert_eq!(lv["passed"], true);
    assert_eq!(lv["cases"][0]["x86_lane"], "base");

    let bad_lean = run_cli([
        "--hex",
        "90",
        "--arch",
        "x86-64",
        "--lean-bin",
        "/nonexistent/lean",
        "--llvm-objdump",
        sh_str(&llvm_ok),
        "--gnu-objdump",
        sh_str(&gnu_ok),
    ]);
    assert_eq!(bad_lean.status.code(), Some(2));
    assert!(out_str(&bad_lean.stderr).contains("failed to spawn"));
}

#[test]
fn elf64_section_extraction_and_malformed_header_edges() {
    let valid = build_minimal_elf64(Arch::X86_64, &[0x41, 0x90]);
    assert_eq!(extract_elf64_section(&valid, ".text").unwrap(), (Arch::X86_64, vec![0x41, 0x90]));
    let valid_a = build_minimal_elf64(Arch::AArch64, &[0xc0, 0x03, 0x5f, 0xd6]);
    assert_eq!(
        extract_elf64_section(&valid_a, ".text").unwrap(),
        (Arch::AArch64, vec![0xc0, 0x03, 0x5f, 0xd6])
    );

    assert!(extract_elf64_section(&[0u8; 63], ".text").unwrap_err().contains("64-byte"));
    let mut bad_magic = valid.clone();
    bad_magic[0] = 0;
    assert!(extract_elf64_section(&bad_magic, ".text").unwrap_err().contains("magic"));
    let mut bad_class = valid.clone();
    bad_class[4] = 1;
    assert!(extract_elf64_section(&bad_class, ".text").unwrap_err().contains("little-endian"));
    let mut bad_mach = valid.clone();
    bad_mach[18..20].copy_from_slice(&243u16.to_le_bytes());
    assert!(extract_elf64_section(&bad_mach, ".text").unwrap_err().contains("e_machine"));
    let mut no_sh = valid.clone();
    no_sh[62..64].copy_from_slice(&9u16.to_le_bytes());
    assert!(extract_elf64_section(&no_sh, ".text").unwrap_err().contains("section header table"));
    // SHT_NOBITS (sh_type = 8) on `.shstrtab` or `.text` fails closed.
    let shoff = u64::from_le_bytes(valid[40..48].try_into().unwrap()) as usize;
    let mut shstr_nobits = valid.clone();
    shstr_nobits[shoff + 2 * 64 + 4..shoff + 2 * 64 + 8].copy_from_slice(&8u32.to_le_bytes());
    assert!(extract_elf64_section(&shstr_nobits, ".text").unwrap_err().contains("SHT_NOBITS"));
    let mut text_nobits = valid.clone();
    text_nobits[shoff + 64 + 4..shoff + 64 + 8].copy_from_slice(&8u32.to_le_bytes());
    assert!(extract_elf64_section(&text_nobits, ".text").unwrap_err().contains("SHT_NOBITS"));
    let mut oob = valid.clone();
    oob[shoff + 64 + 32..shoff + 64 + 40].copy_from_slice(&9999u64.to_le_bytes());
    assert!(extract_elf64_section(&oob, ".text").unwrap_err().contains("out of bounds"));
}

#[test]
fn hex_lean_query_and_gate_policy_api_edges() {
    assert_eq!(parse_hex_bytes("0x41, 0X90; c3").unwrap(), vec![0x41, 0x90, 0xc3]);
    assert_eq!(format_bytes_hex(&[0x01, 0xab]), "01 ab");
    assert!(parse_hex_bytes("abc").unwrap_err().contains("odd length"));
    assert!(parse_hex_bytes("zz").unwrap_err().contains("invalid hex byte"));
    assert_eq!(
        LeanQueryLane::stream_for(Arch::X86_64, X86DecoderLane::Base),
        LeanQueryLane::X86BaseStream
    );
    assert_eq!(
        LeanQueryLane::one_for(Arch::X86_64, X86DecoderLane::WordSimd),
        LeanQueryLane::X86WordSimdOne
    );
    assert_eq!(
        LeanQueryLane::one_for(Arch::AArch64, X86DecoderLane::Base),
        LeanQueryLane::AArch64One
    );
    assert_eq!(encode_lean_byte_list(&[]), "[]");
    assert!(encode_lean_byte_list(&[0x90; 33]).contains(" ++ "));
    let ctrl_q = LeanBatchQuery {
        id: "bad\nid".into(),
        lane: LeanQueryLane::X86BaseOne,
        pos: 0,
        require_reloc: false,
        bmi1: false,
        popcnt: false,
        lzcnt: false,
        bytes: vec![0x90],
    };
    assert!(render_lean_batch_script(&[ctrl_q]).unwrap_err().contains("non-printable"));
    assert_eq!(
        parse_lean_batch_output("ORACLE|k|OK\n").unwrap()["k"],
        LeanDecodeStatus::Ok(vec![])
    );
    assert!(parse_lean_batch_output("ORACLE|bad\n").unwrap_err().contains("malformed ORACLE line"));
    assert!(parse_lean_batch_output("ORACLE|k|OK 0:1\n")
        .unwrap_err()
        .contains("malformed ORACLE entry"));
    assert!(parse_lean_batch_output("ORACLE|k|NONE\nORACLE|k|NONE\n")
        .unwrap_err()
        .contains("duplicate"));
    assert_eq!(
        OracleGatePolicy::default(),
        OracleGatePolicy { require_lean: true, require_gnu_x86: true }
    );
    assert!(!assemble_batch_report(vec![], 0).passed);
    assert!(!default_adversarial_corpus().is_empty());
}
