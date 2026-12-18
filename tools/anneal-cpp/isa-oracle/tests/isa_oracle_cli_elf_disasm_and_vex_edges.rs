// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-isa-oracle`: x86-64 `movabs`/`int3`
//! mnemonic equivalence, `check_detail_consistency` (`lock`, `vex=128`, AArch64
//! `rd=zr`), `extract_elf64_section` validation, and CLI `parse_args` errors.

#![forbid(unsafe_code)]

use std::process::Command;

use anneal_isa_oracle::{
    check_detail_consistency, mnemonics_equivalent, objdump::extract_elf64_section, Arch,
    DisasmInsn, LeanInsn,
};

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-isa-oracle")
}

fn lean_insn(mnemonic: &str, detail: &str) -> LeanInsn {
    LeanInsn { offset: 0, len: 4, mnemonic: mnemonic.to_owned(), detail: detail.to_owned() }
}

fn disasm_insn(mnemonic: &str, operands: &str, locked: bool, bytes: &[u8]) -> DisasmInsn {
    DisasmInsn {
        offset: 0,
        bytes: bytes.to_vec(),
        mnemonic: mnemonic.to_owned(),
        operands: operands.to_owned(),
        locked,
        is_bad: false,
    }
}

fn put_u16_le(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

fn put_u32_le(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn put_u64_le(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn write_shdr(buf: &mut [u8], off: usize, name_off: u32, sh_type: u32, sh_off: u64, sh_size: u64) {
    put_u32_le(buf, off, name_off);
    put_u32_le(buf, off + 4, sh_type);
    put_u64_le(buf, off + 24, sh_off);
    put_u64_le(buf, off + 32, sh_size);
}

fn build_elf64(
    e_machine: u16,
    shstr_type: u32,
    text_name: &str,
    text_type: u32,
    text_bytes: &[u8],
) -> Vec<u8> {
    let mut shstrtab = vec![0u8];
    let text_name_off = shstrtab.len() as u32;
    shstrtab.extend_from_slice(text_name.as_bytes());
    shstrtab.push(0);
    let shstr_name_off = shstrtab.len() as u32;
    shstrtab.extend_from_slice(b".shstrtab\0");

    let text_off = 64usize;
    let shstr_off = text_off + text_bytes.len();
    let shoff = shstr_off + shstrtab.len();
    let total = shoff + 3 * 64;
    let mut elf = vec![0u8; total];

    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2; // EI_CLASS = ELFCLASS64
    elf[5] = 1; // EI_DATA = ELFDATA2LSB
    elf[6] = 1; // EI_VERSION = EV_CURRENT
    put_u16_le(&mut elf, 16, 1); // ET_REL
    put_u16_le(&mut elf, 18, e_machine);
    put_u32_le(&mut elf, 20, 1); // EV_CURRENT
    put_u64_le(&mut elf, 40, shoff as u64);
    put_u16_le(&mut elf, 52, 64); // e_ehsize
    put_u16_le(&mut elf, 58, 64); // e_shentsize
    put_u16_le(&mut elf, 60, 3); // e_shnum
    put_u16_le(&mut elf, 62, 2); // e_shstrndx

    elf[text_off..text_off + text_bytes.len()].copy_from_slice(text_bytes);
    elf[shstr_off..shstr_off + shstrtab.len()].copy_from_slice(&shstrtab);

    // Section 0 = SHT_NULL; section 1 = target section; section 2 = .shstrtab.
    write_shdr(
        &mut elf,
        shoff + 64,
        text_name_off,
        text_type,
        text_off as u64,
        text_bytes.len() as u64,
    );
    write_shdr(
        &mut elf,
        shoff + 128,
        shstr_name_off,
        shstr_type,
        shstr_off as u64,
        shstrtab.len() as u64,
    );
    elf
}

#[test]
fn mnemonic_aliases_and_detail_consistency_edges() {
    // `mnemonics_equivalent`: x86-64 `movabs` <-> `mov` and `int3` <-> `int 3`.
    let movabs_bytes = [0x48, 0xb8, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08];
    assert!(mnemonics_equivalent(
        Arch::X86_64,
        "movabs",
        "",
        "mov",
        "rax, 0x807060504030201",
        &movabs_bytes
    ));
    assert!(mnemonics_equivalent(
        Arch::X86_64,
        "mov",
        "",
        "movabs",
        "rax, 0x807060504030201",
        &movabs_bytes
    ));
    assert!(mnemonics_equivalent(Arch::X86_64, "int3", "", "int", "3", &[0xcc]));
    assert!(!mnemonics_equivalent(Arch::X86_64, "int3", "", "int", "4", &[0xcd, 0x04]));

    // `check_detail_consistency`: x86-64 Lean `lock` tag when disasm unlocked.
    let lock_msg = check_detail_consistency(
        Arch::X86_64,
        &lean_insn("add", "lock"),
        &disasm_insn("add", "eax, ebx", false, &[0x01, 0xd8]),
    )
    .expect("expected LOCK mismatch message");
    assert_eq!(lock_msg, "Lean decoded LOCK prefix but disassembler did not");

    // `check_detail_consistency`: x86-64 Lean `vex=128` without `xmm` operand.
    let vex_msg = check_detail_consistency(
        Arch::X86_64,
        &lean_insn("vaddps", "vex=128"),
        &disasm_insn("vaddps", "eax, ebx", false, &[0x90]),
    )
    .expect("expected vex=128 mismatch");
    assert!(vex_msg.contains("have no `xmm` register"), "{vex_msg}");

    // `check_detail_consistency`: AArch64 `rd=zr` bidirectional mismatch
    // using `add x0, x1, x2` (0x8B02_0020) and `add xzr, x0, x1` (0x8B01_001F).
    let zr_extra = check_detail_consistency(
        Arch::AArch64,
        &lean_insn("add", "rd=zr"),
        &disasm_insn("add", "x0, x1, x2", false, &[0x20, 0x00, 0x02, 0x8b]),
    )
    .expect("expected rd=zr mismatch when op0 is x0");
    assert!(zr_extra.contains("Lean decoded XZR/WZR (`rd=zr`)"), "{zr_extra}");

    let zr_missing = check_detail_consistency(
        Arch::AArch64,
        &lean_insn("add", ""),
        &disasm_insn("add", "xzr, x0, x1", false, &[0x1f, 0x00, 0x01, 0x8b]),
    )
    .expect("expected rd=zr mismatch when op0 is xzr");
    assert!(zr_missing.contains("omitted `rd=zr`"), "{zr_missing}");
}

#[test]
fn extract_elf64_section_header_and_section_validation_edges() {
    // Reject ELF buffers smaller than 64 bytes and non-`\x7fELF` magic.
    let err_short = extract_elf64_section(&[0x7f, b'E', b'L', b'F'], ".text").unwrap_err();
    assert_eq!(err_short, "ELF file smaller than 64-byte header");

    let zeros = vec![0u8; 64];
    let err_magic = extract_elf64_section(&zeros, ".text").unwrap_err();
    assert_eq!(err_magic, "invalid ELF magic");

    // Reject non-64-bit (`EI_CLASS = 1`) and big-endian (`EI_DATA = 2`) ELF.
    let mut bad_class = build_elf64(62, 3, ".text", 1, &[0x90]);
    bad_class[4] = 1;
    assert_eq!(
        extract_elf64_section(&bad_class, ".text").unwrap_err(),
        "only 64-bit little-endian ELF files are supported"
    );
    let mut bad_data = build_elf64(62, 3, ".text", 1, &[0x90]);
    bad_data[5] = 2;
    assert_eq!(
        extract_elf64_section(&bad_data, ".text").unwrap_err(),
        "only 64-bit little-endian ELF files are supported"
    );

    // Reject unsupported `e_machine` (`40` = EM_ARM32).
    let bad_mach = build_elf64(40, 3, ".text", 1, &[0x90]);
    assert_eq!(
        extract_elf64_section(&bad_mach, ".text").unwrap_err(),
        "unsupported ELF e_machine: 40"
    );

    // Reject missing section header table (`e_shoff == 0`).
    let mut no_sh = build_elf64(62, 3, ".text", 1, &[0x90]);
    put_u64_le(&mut no_sh, 40, 0);
    assert_eq!(
        extract_elf64_section(&no_sh, ".text").unwrap_err(),
        "ELF missing valid section header table"
    );

    // Reject `.shstrtab` with `SHT_NOBITS` (`sh_type == 8`).
    let shstr_nobits = build_elf64(62, 8, ".text", 1, &[0x90]);
    assert_eq!(
        extract_elf64_section(&shstr_nobits, ".text").unwrap_err(),
        "ELF .shstrtab is SHT_NOBITS (no file bytes)"
    );

    // Reject target section with `SHT_NOBITS` (`sh_type == 8`).
    let text_nobits = build_elf64(183, 3, ".text", 8, &[0xc0, 0x03, 0x5f, 0xd6]);
    assert_eq!(
        extract_elf64_section(&text_nobits, ".text").unwrap_err(),
        "section `.text` is SHT_NOBITS (no file bytes)"
    );

    // Reject missing target section, while valid section extraction succeeds.
    let valid_a64 = build_elf64(183, 3, ".text", 1, &[0xc0, 0x03, 0x5f, 0xd6]);
    assert_eq!(
        extract_elf64_section(&valid_a64, ".rodata").unwrap_err(),
        "section `.rodata` not found in ELF"
    );
    assert_eq!(
        extract_elf64_section(&valid_a64, ".text").unwrap(),
        (Arch::AArch64, vec![0xc0, 0x03, 0x5f, 0xd6])
    );
}

#[test]
fn cli_parse_args_rejects_bad_arch_bad_lane_and_missing_lean_bin() {
    // `parse_args` rejects unsupported `--arch` values.
    let bad_arch = Command::new(bin_path())
        .args(["--arch", "riscv64", "--disasm-only", "--hex", "90"])
        .output()
        .unwrap();
    assert!(!bad_arch.status.success());
    let arch_err = String::from_utf8_lossy(&bad_arch.stderr);
    assert!(arch_err.contains("unsupported --arch `riscv64`"), "{arch_err}");

    // `parse_args` rejects unsupported `--lane` values.
    let bad_lane = Command::new(bin_path())
        .args(["--lane", "avx512", "--disasm-only", "--hex", "90"])
        .output()
        .unwrap();
    assert!(!bad_lane.status.success());
    let lane_err = String::from_utf8_lossy(&bad_lane.stderr);
    assert!(lane_err.contains("unsupported --lane `avx512`"), "{lane_err}");

    // `parse_args` requires `--lean-bin` unless `--disasm-only` is passed.
    let no_lean = Command::new(bin_path()).args(["--hex", "90"]).output().unwrap();
    assert!(!no_lean.status.success());
    let lean_err = String::from_utf8_lossy(&no_lean.stderr);
    assert!(lean_err.contains("--lean-bin <PATH> is required"), "{lean_err}");
}
