// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `check_detail_consistency`, `compare_disassemblers`,
//! `compare_against_lean`, and `objdump::extract_elf64_section`.

#![forbid(unsafe_code)]

use anneal_isa_oracle::{
    check_detail_consistency, compare_against_lean, compare_disassemblers,
    objdump::{build_minimal_elf64, extract_elf64_section},
    Arch, DisasmInsn, DisasmLeg, InsnVerdictKind, LeanDecodeStatus, LeanInsn,
};

fn lean(offset: u64, len: usize, mnemonic: &str, detail: &str) -> LeanInsn {
    LeanInsn { offset, len, mnemonic: mnemonic.to_owned(), detail: detail.to_owned() }
}

fn disasm(offset: u64, bytes: &[u8], mnemonic: &str, operands: &str) -> DisasmInsn {
    DisasmInsn {
        offset,
        bytes: bytes.to_vec(),
        mnemonic: mnemonic.to_owned(),
        operands: operands.to_owned(),
        locked: false,
        is_bad: false,
    }
}

fn put_u16(buf: &mut [u8], off: usize, val: u16) {
    buf[off..off + 2].copy_from_slice(&val.to_le_bytes());
}

fn put_u32(buf: &mut [u8], off: usize, val: u32) {
    buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
}

fn put_u64(buf: &mut [u8], off: usize, val: u64) {
    buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

#[test]
fn x86_detail_lock_and_vex_consistency() {
    let mut locked_d = disasm(0, &[0xf0, 0x01, 0x00], "add", "dword ptr [rax], eax");
    locked_d.locked = true;
    assert_eq!(check_detail_consistency(Arch::X86_64, &lean(0, 3, "add", "lock"), &locked_d), None);

    let unlocked_d = disasm(0, &[0x01, 0x00], "add", "dword ptr [rax], eax");
    let e1 = check_detail_consistency(Arch::X86_64, &lean(0, 3, "add", ""), &locked_d).unwrap();
    assert!(e1.contains("disassembler emitted LOCK"), "got `{e1}`");
    let e2 =
        check_detail_consistency(Arch::X86_64, &lean(0, 2, "add", "lock"), &unlocked_d).unwrap();
    assert!(e2.contains("Lean decoded LOCK"), "got `{e2}`");

    let ymm_d = disasm(0, &[0xc5, 0xfd, 0xfe, 0xc1], "vpaddd", "ymm0, ymm0, ymm1");
    let xmm_d = disasm(0, &[0xc5, 0xf9, 0xfe, 0xc1], "vpaddd", "xmm0, xmm0, xmm1");
    assert_eq!(
        check_detail_consistency(Arch::X86_64, &lean(0, 4, "vpaddd", "vex=256"), &ymm_d),
        None
    );
    assert_eq!(
        check_detail_consistency(Arch::X86_64, &lean(0, 4, "vpaddd", "vex=128"), &xmm_d),
        None
    );

    for (label, l_det, d_ref, needle) in [
        ("both vex", "vex=128,vex=256", &ymm_d, "contradictory VEX"),
        ("ymm gets 128", "vex=128", &ymm_d, "Lean decoded VEX.128 (`xmm`)"),
        ("ymm no 256", "", &ymm_d, "omitted `vex=256`"),
        ("xmm gets 256", "vex=256", &xmm_d, "Lean decoded VEX.256"),
        ("xmm no 128", "", &xmm_d, "omitted `vex=128`"),
        ("plain gets 128", "vex=128", &unlocked_d, "have no `xmm`"),
    ] {
        let err = check_detail_consistency(Arch::X86_64, &lean(0, 4, "op", l_det), d_ref).unwrap();
        assert!(err.contains(needle), "{label}: expected `{needle}`, got `{err}`");
    }
}

#[test]
fn aarch64_detail_sp_and_zr_parity() {
    let ok_cases = [
        ("cmp sp", lean(0, 4, "subs", "rn=sp,rd=zr"), disasm(0, &[0; 4], "cmp", "sp, #1")),
        ("cmn xzr", lean(0, 4, "adds", "rd=zr"), disasm(0, &[0; 4], "cmn", "x0, #1")),
        ("tst", lean(0, 4, "ands", "rd=zr"), disasm(0, &[0; 4], "tst", "x0, #1")),
        ("neg xzr", lean(0, 4, "sub", "rd=zr"), disasm(0, &[0; 4], "neg", "xzr, x1")),
        ("mvn wzr", lean(0, 4, "orn", "rd=zr"), disasm(0, &[0; 4], "mvn", "wzr, w1")),
        ("mov rd sp", lean(0, 4, "add", "rd=sp"), disasm(0, &[0; 4], "mov", "sp, x1")),
        ("mov rn sp", lean(0, 4, "add", "rn=sp"), disasm(0, &[0; 4], "mov", "x0, sp")),
        ("mov orr zr", lean(0, 4, "orr", "rd=zr"), disasm(0, &[0; 4], "mov", "xzr, x1")),
        ("movz no zr", lean(0, 4, "movz", ""), disasm(0, &[0; 4], "mov", "xzr, #0")),
        ("add both sp", lean(0, 4, "add", "rd=sp,rn=sp"), disasm(0, &[0; 4], "add", "sp, sp, #8")),
        ("subs zr", lean(0, 4, "subs", "rd=zr"), disasm(0, &[0; 4], "subs", "xzr, x1, x2")),
    ];
    for (label, l, d) in &ok_cases {
        assert_eq!(check_detail_consistency(Arch::AArch64, l, d), None, "{label}");
    }

    let err_cases = [
        (
            "lean extra rd=sp",
            lean(0, 4, "add", "rd=sp"),
            disasm(0, &[0; 4], "add", "x0, x1, #1"),
            "not SP",
        ),
        (
            "disasm extra rd=sp",
            lean(0, 4, "add", ""),
            disasm(0, &[0; 4], "add", "sp, x1, #1"),
            "omitted `rd=sp`",
        ),
        (
            "lean extra rn=sp",
            lean(0, 4, "cmp", "rn=sp,rd=zr"),
            disasm(0, &[0; 4], "cmp", "x0, #1"),
            "Lean decoded `rn=sp`",
        ),
        (
            "disasm extra rn=sp",
            lean(0, 4, "subs", "rd=zr"),
            disasm(0, &[0; 4], "cmp", "sp, #1"),
            "omitted `rn=sp`",
        ),
        (
            "lean extra rd=zr",
            lean(0, 4, "movz", "rd=zr"),
            disasm(0, &[0; 4], "mov", "xzr, #0"),
            "Lean decoded XZR/WZR",
        ),
        (
            "disasm extra rd=zr",
            lean(0, 4, "orr", ""),
            disasm(0, &[0; 4], "mov", "xzr, x1"),
            "omitted `rd=zr`",
        ),
        (
            "cmn no rd=zr",
            lean(0, 4, "subs", ""),
            disasm(0, &[0; 4], "cmn", "x0, #1"),
            "omitted `rd=zr`",
        ),
        (
            "neg no rd=zr",
            lean(0, 4, "sub", ""),
            disasm(0, &[0; 4], "negs", "xzr, x1"),
            "omitted `rd=zr`",
        ),
    ];
    for (label, l, d, needle) in &err_cases {
        let msg = check_detail_consistency(Arch::AArch64, l, d).expect(label);
        assert!(msg.contains(needle), "{label}: expected `{needle}`, got `{msg}`");
    }
}

#[test]
fn compare_disassemblers_divergences() {
    let i0 = disasm(0, &[0x90], "nop", "");
    assert!(!compare_disassemblers(Arch::X86_64, Some(std::slice::from_ref(&i0)), None).compared);
    assert!(!compare_disassemblers(Arch::X86_64, None, Some(std::slice::from_ref(&i0))).compared);

    let nop_xchg = disasm(0, &[0x87, 0xc0], "xchg", "eax, eax");
    let nop_2b = disasm(0, &[0x66, 0x90], "nop", "");
    let agr = compare_disassemblers(Arch::X86_64, Some(&[nop_2b]), Some(&[nop_xchg]));
    assert!(!agr.boundaries_agree && !agr.mnemonics_agree);

    let modrm_nop = disasm(0, &[0x87, 0xc0], "nop", "");
    let modrm_xchg = disasm(0, &[0x87, 0xc0], "xchg", "eax, eax");
    assert!(
        !compare_disassemblers(Arch::X86_64, Some(&[modrm_xchg]), Some(&[modrm_nop]))
            .mnemonics_agree
    );

    let xchg_90 = disasm(0, &[0x90], "xchg", "eax, eax");
    let agr2 = compare_disassemblers(Arch::X86_64, Some(&[xchg_90]), Some(&[i0]));
    assert!(agr2.compared && agr2.boundaries_agree && agr2.mnemonics_agree);

    let mut bad_i = disasm(0, &[0x06], ".byte", "0x06");
    bad_i.is_bad = true;
    let ok_i = disasm(0, &[0x06], "push", "es");
    let div_bad = compare_disassemblers(Arch::X86_64, Some(&[bad_i]), Some(&[ok_i]));
    assert!(!div_bad.mnemonics_agree);
    assert!(div_bad.differences.iter().any(|d| d.contains("validity divergence")));

    let mut locked = disasm(0, &[0xf0, 0x01, 0x00], "add", "[rax], eax");
    locked.locked = true;
    let unlocked = disasm(0, &[0xf0, 0x01, 0x00], "add", "[rax], eax");
    let div_lock = compare_disassemblers(Arch::X86_64, Some(&[locked]), Some(&[unlocked]));
    assert!(!div_lock.mnemonics_agree);
    assert!(div_lock.differences.iter().any(|d| d.contains("LOCK prefix divergence")));

    let a64_upper = disasm(0, &[0xc0, 0x03, 0x5f, 0xd6], "RET", "");
    let a64_lower = disasm(0, &[0xc0, 0x03, 0x5f, 0xd6], "ret", "");
    assert!(
        compare_disassemblers(
            Arch::AArch64,
            Some(std::slice::from_ref(&a64_upper)),
            Some(&[a64_lower])
        )
        .mnemonics_agree
    );
    let a64_diff = disasm(0, &[0xc0, 0x03, 0x5f, 0xd6], "br", "x30");
    assert!(
        !compare_disassemblers(Arch::AArch64, Some(&[a64_upper]), Some(&[a64_diff]))
            .mnemonics_agree
    );
}

#[test]
fn compare_against_lean_verdicts_and_stream_boundaries() {
    // 1. Clean stream match vs extra/missing stream boundaries.
    let d_list = [disasm(0, &[0x90], "nop", ""), disasm(1, &[0xc3], "ret", "")];
    let l_list = [lean(0, 1, "nop", ""), lean(1, 1, "ret", "")];
    let ok = compare_against_lean(
        Arch::X86_64,
        DisasmLeg::LlvmObjdump,
        &d_list,
        Some(&LeanDecodeStatus::Ok(l_list.to_vec())),
        &[],
    );
    assert!(ok.stream_all_match && ok.matched_insns == 2 && ok.mismatches == 0);

    // Extra stream entry at offset 2 and omitted disasm entry at offset 1.
    let l_extra = LeanDecodeStatus::Ok(vec![lean(0, 1, "nop", ""), lean(2, 1, "ret", "")]);
    let per_insn_trap = [None, Some(LeanDecodeStatus::Ok(vec![lean(1, 1, "ret", "")]))];
    let bnd = compare_against_lean(
        Arch::X86_64,
        DisasmLeg::GnuObjdump,
        &d_list,
        Some(&l_extra),
        &per_insn_trap,
    );
    assert!(!bnd.stream_all_match && !bnd.stream_boundary_agree);
    assert_eq!(bnd.mismatches, 2);
    assert_eq!(bnd.verdicts[1].kind, InsnVerdictKind::BoundaryMismatch);
    assert!(bnd.verdicts[1].note.contains("omitted disassembler boundary"));
    assert_eq!(bnd.verdicts[2].kind, InsnVerdictKind::BoundaryMismatch);
    assert!(bnd.verdicts[2].note.contains("absent from disassembler"));

    // Reordered stream preserves offsets/lengths individually yet fails
    // zip-based `stream_boundary_agree`, keeping `stream_all_match` false.
    let reordered = LeanDecodeStatus::Ok(vec![lean(1, 1, "ret", ""), lean(0, 1, "nop", "")]);
    let reord_cmp =
        compare_against_lean(Arch::X86_64, DisasmLeg::LlvmObjdump, &d_list, Some(&reordered), &[]);
    assert!(
        reord_cmp.lean_stream_ok && reord_cmp.mismatches == 0 && reord_cmp.fail_closed_gaps == 0
    );
    assert!(!reord_cmp.stream_boundary_agree && !reord_cmp.stream_all_match);

    // 2. Per-insn verdicts when whole-stream DecodeNone: FailClosedGap,
    //    ExtraLeanAccept, LengthMismatch, MnemonicMismatch, DetailMismatch.
    let mut d_bad = disasm(0, &[0xff, 0xff], ".word", "0xffff");
    d_bad.is_bad = true;
    let d_vec = [
        d_bad.clone(),
        disasm(2, &[0x90], "nop", ""),
        DisasmInsn { offset: 4, ..d_bad },
        disasm(6, &[0x48, 0x89, 0xc3], "mov", "rbx, rax"),
        disasm(9, &[0xc3], "ret", ""),
        disasm(10, &[0x01, 0x00], "add", "[rax], eax"),
    ];
    let per = [
        None,
        Some(LeanDecodeStatus::DecodeNone),
        Some(LeanDecodeStatus::Ok(vec![lean(4, 2, "ud2", "")])),
        Some(LeanDecodeStatus::Ok(vec![lean(6, 2, "mov", "")])),
        Some(LeanDecodeStatus::Ok(vec![lean(9, 1, "jmp", "")])),
        Some(LeanDecodeStatus::Ok(vec![lean(10, 2, "add", "lock")])),
    ];
    let cmp = compare_against_lean(
        Arch::X86_64,
        DisasmLeg::LlvmObjdump,
        &d_vec,
        Some(&LeanDecodeStatus::DecodeNone),
        &per,
    );
    assert!(!cmp.lean_stream_ok && !cmp.stream_all_match);
    assert_eq!((cmp.fail_closed_gaps, cmp.mismatches), (2, 4));
    assert_eq!(cmp.verdicts[0].kind, InsnVerdictKind::FailClosedGap);
    assert!(cmp.verdicts[0].note.contains("invalid/pseudo encoding"));
    assert_eq!(cmp.verdicts[1].kind, InsnVerdictKind::FailClosedGap);
    assert!(cmp.verdicts[1].note.contains("fail-closed DECODE_NONE gap"));
    assert_eq!(cmp.verdicts[2].kind, InsnVerdictKind::ExtraLeanAccept);
    assert_eq!(cmp.verdicts[3].kind, InsnVerdictKind::LengthMismatch);
    assert_eq!(cmp.verdicts[4].kind, InsnVerdictKind::MnemonicMismatch);
    assert_eq!(cmp.verdicts[5].kind, InsnVerdictKind::DetailMismatch);
}

#[test]
fn extract_elf64_section_happy_and_malformed_edges() {
    let x86_elf = build_minimal_elf64(Arch::X86_64, &[0x90, 0xc3]);
    let (arch, bytes) = extract_elf64_section(&x86_elf, ".text").unwrap();
    assert_eq!((arch, bytes.as_slice()), (Arch::X86_64, &[0x90, 0xc3][..]));

    let a64_elf = build_minimal_elf64(Arch::AArch64, &[0xc0, 0x03, 0x5f, 0xd6]);
    let (arch64, bytes64) = extract_elf64_section(&a64_elf, ".text").unwrap();
    assert_eq!((arch64, bytes64.as_slice()), (Arch::AArch64, &[0xc0, 0x03, 0x5f, 0xd6][..]));

    // Out-of-bounds sh_name on section 0 does not abort; section 1 matches.
    let mut oob_name = x86_elf.clone();
    let shoff = u64::from_le_bytes(oob_name[40..48].try_into().unwrap()) as usize;
    put_u32(&mut oob_name, shoff, 9999);
    assert_eq!(extract_elf64_section(&oob_name, ".text").unwrap().1, vec![0x90, 0xc3]);

    let expect_elf_err = |label: &str, data: &[u8], sec: &str, needle: &str| {
        let err = extract_elf64_section(data, sec).expect_err(label);
        assert!(err.contains(needle), "{label}: expected `{needle}`, got `{err}`");
    };

    expect_elf_err("63B buf", &x86_elf[..63], ".text", "smaller than 64-byte");
    expect_elf_err("missing sec", &x86_elf, ".rodata", "not found in ELF");

    let mut bad_magic = x86_elf.clone();
    bad_magic[0] = 0;
    expect_elf_err("magic", &bad_magic, ".text", "invalid ELF magic");

    let mut elf32 = x86_elf.clone();
    elf32[4] = 1;
    expect_elf_err("elf32", &elf32, ".text", "64-bit little-endian");

    let mut big_end = x86_elf.clone();
    big_end[5] = 2;
    expect_elf_err("big endian", &big_end, ".text", "64-bit little-endian");

    let mut bad_mach = x86_elf.clone();
    put_u16(&mut bad_mach, 18, 40);
    expect_elf_err("arm32 machine", &bad_mach, ".text", "unsupported ELF e_machine: 40");

    let mut zero_shoff = x86_elf.clone();
    put_u64(&mut zero_shoff, 40, 0);
    expect_elf_err("shoff=0", &zero_shoff, ".text", "missing valid section header table");

    let mut small_shent = x86_elf.clone();
    put_u16(&mut small_shent, 58, 63);
    expect_elf_err("shent=63", &small_shent, ".text", "missing valid section header table");

    let mut shstr_oob_idx = x86_elf.clone();
    put_u16(&mut shstr_oob_idx, 62, 3);
    expect_elf_err("shstrndx=shnum", &shstr_oob_idx, ".text", "missing valid section header table");

    let mut shstr_nobits = x86_elf.clone();
    put_u32(&mut shstr_nobits, shoff + 2 * 64 + 4, 8);
    expect_elf_err("shstr nobits", &shstr_nobits, ".text", ".shstrtab is SHT_NOBITS");

    let mut shstr_oob_len = x86_elf.clone();
    put_u64(&mut shstr_oob_len, shoff + 2 * 64 + 32, 9999);
    expect_elf_err("shstr oob", &shstr_oob_len, ".text", ".shstrtab out of bounds");

    let mut text_nobits = x86_elf.clone();
    put_u32(&mut text_nobits, shoff + 64 + 4, 8);
    expect_elf_err("text nobits", &text_nobits, ".text", "`.text` is SHT_NOBITS");

    let mut text_oob = x86_elf.clone();
    put_u64(&mut text_oob, shoff + 64 + 32, 9999);
    expect_elf_err("text oob", &text_oob, ".text", "`.text` out of bounds");
}
