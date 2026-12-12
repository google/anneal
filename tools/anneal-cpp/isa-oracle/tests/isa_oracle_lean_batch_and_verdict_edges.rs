// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{collections::BTreeSet, path::Path};

use anneal_isa_oracle::{
    assemble_batch_report, canonicalize_x86_mnemonic, check_detail_consistency,
    compare_against_lean, compare_disassemblers,
    corpus::default_adversarial_corpus,
    evaluate_case_expectation, format_bytes_hex, is_x86_nop_90_encoding, is_x86_nop_self_xchg,
    lean::{
        encode_lean_byte_list, parse_lean_batch_output, render_lean_batch_script, run_lean_batch,
        LeanBatchQuery, LeanQueryLane,
    },
    mnemonics_equivalent, parse_hex_bytes, record_disasm_only_leg, Arch, CaseExpectation,
    CaseReport, CaseSpec, DisasmAgreement, DisasmInsn, DisasmLeg, InsnVerdictKind,
    LeanDecodeStatus, LeanInsn, LegComparison, OracleGatePolicy, X86DecoderLane,
};

fn disasm(offset: u64, bytes: &[u8], mnemonic: &str, operands: &str) -> DisasmInsn {
    DisasmInsn {
        offset,
        bytes: bytes.to_vec(),
        mnemonic: mnemonic.into(),
        operands: operands.into(),
        locked: false,
        is_bad: false,
    }
}

fn lean_insn(offset: u64, len: usize, mnemonic: &str, detail: &str) -> LeanInsn {
    LeanInsn { offset, len, mnemonic: mnemonic.into(), detail: detail.into() }
}

fn batch_query(id: &str, lane: LeanQueryLane, bytes: &[u8]) -> LeanBatchQuery {
    LeanBatchQuery {
        id: id.into(),
        lane,
        pos: 0,
        require_reloc: false,
        bmi1: false,
        popcnt: false,
        lzcnt: false,
        bytes: bytes.to_vec(),
    }
}

fn sample_case(id: &str, arch: Arch, expectation: CaseExpectation, bytes: &[u8]) -> CaseSpec {
    CaseSpec {
        id: id.into(),
        description: id.into(),
        arch,
        x86_lane: X86DecoderLane::WordSimd,
        bytes: bytes.to_vec(),
        expectation,
    }
}

fn wrap_case_report(spec: &CaseSpec, legs: Vec<LegComparison>) -> CaseReport {
    let diag = DisasmAgreement {
        compared: false,
        boundaries_agree: false,
        mnemonics_agree: false,
        differences: vec![],
    };
    CaseReport {
        id: spec.id.clone(),
        description: spec.description.clone(),
        arch: spec.arch,
        x86_lane: spec.x86_lane,
        byte_len: spec.bytes.len(),
        bytes_hex: format_bytes_hex(&spec.bytes),
        expectation: spec.expectation,
        expectation_ok: true,
        expectation_error: None,
        lean_stream_status: None,
        disasm_agreement: diag,
        legs,
    }
}

fn ok_leg(leg: DisasmLeg, count: usize) -> LegComparison {
    LegComparison {
        leg,
        available: true,
        error: None,
        disasm_insn_count: count,
        lean_stream_ok: true,
        stream_boundary_agree: true,
        stream_all_match: true,
        matched_insns: count,
        fail_closed_gaps: 0,
        mismatches: 0,
        verdicts: Vec::new(),
    }
}

#[test]
fn lean_batch_lanes_encoding_rendering_and_parsing_edges() {
    let lanes = [
        (LeanQueryLane::stream_for(Arch::X86_64, X86DecoderLane::Base), ".x86BaseStream"),
        (LeanQueryLane::stream_for(Arch::X86_64, X86DecoderLane::WordSimd), ".x86WordSimdStream"),
        (LeanQueryLane::stream_for(Arch::AArch64, X86DecoderLane::WordSimd), ".aarch64Stream"),
        (LeanQueryLane::one_for(Arch::X86_64, X86DecoderLane::Base), ".x86BaseOne"),
        (LeanQueryLane::one_for(Arch::X86_64, X86DecoderLane::WordSimd), ".x86WordSimdOne"),
        (LeanQueryLane::one_for(Arch::AArch64, X86DecoderLane::Base), ".aarch64One"),
    ];
    assert_eq!(encode_lean_byte_list(&[]), "[]");
    let lit_32 = encode_lean_byte_list(&[0x0A; 32]);
    let lit_33 = encode_lean_byte_list(&[0x0A; 33]);
    assert!(lit_32.starts_with("[0x0A") && !lit_32.contains(" ++ "));
    assert_eq!(lit_33.matches(" ++ ").count(), 1);
    assert!(lit_33.ends_with(" ++ [0x0A]"));

    let mut q_first = batch_query(r#"q\"id"#, lanes[0].0, &[0x90]);
    (q_first.pos, q_first.require_reloc, q_first.bmi1, q_first.popcnt, q_first.lzcnt) =
        (4, true, true, false, true);
    let mut queries = vec![q_first];
    for (idx, (lane, _)) in lanes[1..].iter().enumerate() {
        queries.push(batch_query(&format!("q_{idx}"), *lane, &[0xC3]));
    }
    let script = render_lean_batch_script(&queries).unwrap();
    for (_, ctor) in lanes {
        assert!(script.contains(ctor), "missing ctor {ctor}");
    }
    assert!(script.contains(r#"id := "q\\\"id""#));
    assert!(script
        .contains("pos := 4, requireReloc := true, bmi1 := true, popcnt := false, lzcnt := true"));
    assert!(script.contains("},\n  { id := \"q_0\"") && script.contains("bytes := [0xC3] }\n]\n"));
    for bad_id in ["bad\nid", "bad\x1fid", std::str::from_utf8(&[0xC3, 0xA9]).unwrap()] {
        assert!(render_lean_batch_script(&[batch_query(bad_id, lanes[0].0, &[0x90])]).is_err());
    }

    let parsed = parse_lean_batch_output(
        "noise line\nORACLE|a|NONE\nORACLE|b|OK\nORACLE|c|OK \n\
         ORACLE|d|OK 0:2:nop;2:4:add/rd=sp,rn=sp\n",
    )
    .unwrap();
    assert_eq!(parsed["a"], LeanDecodeStatus::DecodeNone);
    let empty_ok = LeanDecodeStatus::Ok(vec![]);
    assert!(parsed["b"] == empty_ok && parsed["c"] == empty_ok);
    let exp_d = vec![lean_insn(0, 2, "nop", ""), lean_insn(2, 4, "add", "rd=sp,rn=sp")];
    assert_eq!(parsed["d"], LeanDecodeStatus::Ok(exp_d));
    for bad_out in [
        "ORACLE|no_sep",
        "ORACLE|x|OK 0:2",
        "ORACLE|x|OK bad:2:nop",
        "ORACLE|x|OK 0:bad:nop",
        "ORACLE|x|BAD",
        "ORACLE|x|NONE\nORACLE|x|OK",
    ] {
        assert!(parse_lean_batch_output(bad_out).is_err(), "accepted {bad_out}");
    }
    assert!(run_lean_batch("/no/such/lean", Some(Path::new("/tmp")), &[]).unwrap().is_empty());
    let spawn_err = run_lean_batch("/no/such/lean", None, &queries[..1]).unwrap_err();
    assert!(spawn_err.contains("failed to spawn"));
}

#[test]
fn hex_canonicalization_nop_and_mnemonic_equivalence_edges() {
    assert_eq!(parse_hex_bytes("0x41, 0X90; c3 00").unwrap(), vec![0x41, 0x90, 0xC3, 0x00]);
    assert_eq!(format_bytes_hex(&[0x41, 0x90, 0x0F]), "41 90 0f");
    assert!(parse_hex_bytes("419").unwrap_err().contains("odd length"));
    assert!(parse_hex_bytes("zz").unwrap_err().contains("invalid hex"));

    let aliases = "jz:je jnae:jb jnc:jae cmovz:cmove cmovpo:cmovnp sal:shl retq:ret movslq:movsxd";
    assert_eq!(canonicalize_x86_mnemonic("  JNZ "), "jne");
    for pair in aliases.split(' ') {
        let (raw, want) = pair.split_once(':').unwrap();
        assert_eq!(canonicalize_x86_mnemonic(raw), want);
    }
    assert!(is_x86_nop_90_encoding(&[0x41, 0x66, 0x90]) && is_x86_nop_90_encoding(&[0x48, 0x90]));
    assert!(!is_x86_nop_90_encoding(&[0x41, 0x90]) && !is_x86_nop_90_encoding(&[0x49, 0x90]));
    assert!(!is_x86_nop_90_encoding(&[0x87, 0xC0]));
    let self_xchg = is_x86_nop_self_xchg;
    assert!(self_xchg("xchg", "ax, ax", &[0x66, 0x90]) && self_xchg("xchg", "eax,eax", &[0x90]));
    assert!(self_xchg("xchg", "rax, rax", &[0x48, 0x90]));
    assert!(
        !self_xchg("xchg", "eax, eax", &[0x87, 0xC0])
            && !self_xchg("xchg", "r8d, eax", &[0x41, 0x90])
    );

    let mnem_eq = mnemonics_equivalent;
    assert!(mnem_eq(Arch::X86_64, "movabs", "", "mov", "rax, 1", &[0x48, 0xB8]));
    assert!(mnem_eq(Arch::X86_64, "mov", "", "movabs", "1, %rax", &[0x48, 0xB8]));
    assert!(mnem_eq(Arch::X86_64, "int3", "", "int", "3", &[0xCC]));
    assert!(!mnem_eq(Arch::X86_64, "int3", "", "int", "4", &[0xCD, 0x04]));
    assert!(mnem_eq(Arch::X86_64, "nop", "", "xchg", "ax, ax", &[0x66, 0x90]));
    assert!(!mnem_eq(Arch::X86_64, "nop", "", "xchg", "eax, eax", &[0x87, 0xC0]));

    let a64_pos = [
        ("adds", "rd=zr", "cmn", "x0, #0", 0xB100_001Fu32),
        ("subs", "rd=zr", "cmp", "x0, #0", 0xF100_001F),
        ("ands", "rd=zr", "tst", "x0, x1", 0xEA01_001F),
        ("sub", "", "neg", "x0, x1", 0xCB01_03E0),
        ("subs", "", "negs", "x0, x1", 0xEB01_03E0),
        ("orr", "", "mov", "x0, x1", 0xAA01_03E0),
        ("orr", "", "mov", "x0, #1", 0xB240_03E0),
        ("add", "", "mov", "x0, sp", 0x9100_03E0),
        ("movz", "", "mov", "x0, #1", 0xD280_0020),
        ("movn", "", "mov", "x0, #0", 0x9280_0000),
        ("orn", "", "mvn", "x0, x1", 0xAA21_03E0),
        ("ubfm", "", "lsl", "x0, x1, #1", 0xD37F_F820),
        ("sbfm", "", "asr", "x0, x1, #1", 0x9341_FC20),
        ("bfm", "", "bfi", "x0, x1, #1, #2", 0xB37F_0420),
        ("madd", "", "mul", "x0, x1, x2", 0x9B02_7C20),
        ("msub", "", "mneg", "x0, x1, x2", 0x9B02_FC20),
        ("csinc", "", "cset", "x0, eq", 0x9A9F_17E0),
        ("csinv", "", "csetm", "x0, eq", 0xDA9F_13E0),
        ("csneg", "", "cneg", "x0, x1, eq", 0xDA81_1420),
        ("b.cs", "", "b.hs", "0x10", 0x5400_0002),
        ("b.cc", "", "b.lo", "0x10", 0x5400_0003),
        ("trap", "", "brk", "#0", 0xD420_0000),
        ("trap", "", "hlt", "#0", 0xD440_0000),
    ];
    for (lean_m, det, dis_m, ops, word) in a64_pos {
        assert!(mnemonics_equivalent(Arch::AArch64, lean_m, det, dis_m, ops, &word.to_le_bytes()));
    }
    for (lean_m, det, dis_m, ops, word) in [
        ("adds", "", "cmn", "x0, #0", 0xB100_001Fu32),
        ("subs", "", "cmp", "x0, #0", 0xF100_001F),
        ("ands", "", "tst", "x0, x1", 0xEA01_001F),
        ("orr", "", "mov", "sp, x0", 0xAA00_03FF),
        ("add", "", "mov", "x0, x1", 0x9100_03E0),
        ("add", "", "mov", "x0, sp", 0x9100_0000),
        ("movz", "", "mov", "x0, x1", 0xD280_0020),
        ("trap", "", "hlt", "x0", 0xD440_0000),
    ] {
        assert!(!mnemonics_equivalent(Arch::AArch64, lean_m, det, dis_m, ops, &word.to_le_bytes()));
    }
    assert!(!mnemonics_equivalent(Arch::AArch64, "trap", "", "brk", "#0", &[0x00, 0x00, 0x20]));
}

#[test]
fn detail_consistency_and_disasm_comparison_edges() {
    let mut locked_d = disasm(0, &[0xF0, 0x01, 0x07], "add", "[rdi], eax");
    locked_d.locked = true;
    assert!(
        check_detail_consistency(Arch::X86_64, &lean_insn(0, 3, "add", ""), &locked_d).is_some()
    );

    let detail_cases = [
        (Arch::X86_64, "add", "lock", "add", "[rdi], eax", Some("did not")),
        (Arch::X86_64, "vpaddw", "vex=128,vex=256", "vpaddw", "xmm1, xmm2", Some("contradictory")),
        (Arch::X86_64, "vpaddw", "vex=128", "vpaddw", "ymm1, ymm2", Some("VEX.128")),
        (Arch::X86_64, "vpaddw", "", "vpaddw", "ymm1, ymm2", Some("vex=256")),
        (Arch::X86_64, "vpaddw", "", "vpaddw", "xmm1, xmm2", Some("vex=128")),
        (Arch::X86_64, "vpaddw", "vex=256", "vpaddw", "xmm1, xmm2", Some("VEX.256")),
        (Arch::X86_64, "nop", "vex=128", "nop", "", Some("no `xmm`")),
        (Arch::X86_64, "vpaddw", "vex=128", "vpaddw", "myxmm0, xmm", Some("no `xmm`")),
        (Arch::X86_64, "add", "", "add", "myxmm0, xmm", None),
        (Arch::AArch64, "adds", "rn=sp,rd=zr", "cmn", "sp, #0", None),
        (Arch::AArch64, "subs", "rd=zr", "cmp", "sp, #0", Some("rn=sp")),
        (Arch::AArch64, "ands", "", "tst", "x0, x1", Some("rd=zr")),
        (Arch::AArch64, "sub", "", "neg", "xzr, x1", Some("rd=zr")),
        (Arch::AArch64, "movz", "", "mov", "xzr, #1", None),
        (Arch::AArch64, "orr", "rd=zr", "mov", "xzr, x1", None),
        (Arch::AArch64, "add", "rd=sp", "add", "[sp, #16], x0", Some("rd=sp")),
        (Arch::AArch64, "add", "rn=sp", "add", "[x0, x1], sp", None),
        (Arch::AArch64, "ldr", "", "ldr", "x0, [sp, #16]", None),
    ];
    for (arch, lean_mn, det, dis_mn, dis_ops, want) in detail_cases {
        let got = check_detail_consistency(
            arch,
            &lean_insn(0, 4, lean_mn, det),
            &disasm(0, &[0; 4], dis_mn, dis_ops),
        );
        match (want, &got) {
            (Some(needle), Some(msg)) => assert!(msg.contains(needle), "{msg} vs {needle}"),
            (None, None) => {}
            _ => panic!("{lean_mn}/{det}/{dis_mn}/{dis_ops}: got {got:?}, want {want:?}"),
        }
    }

    let cmp_d = compare_disassemblers;
    let base_arr = [disasm(0, &[0x90], "nop", "")];
    let (mut bad_gnu, mut locked_gnu) = (base_arr[0].clone(), base_arr[0].clone());
    (bad_gnu.is_bad, locked_gnu.locked) = (true, true);
    assert!(!cmp_d(Arch::X86_64, Some(&base_arr), None).compared);
    assert!(!cmp_d(Arch::X86_64, Some(&base_arr), Some(&[])).boundaries_agree);
    assert!(!cmp_d(Arch::X86_64, Some(&base_arr), Some(&[bad_gnu])).mnemonics_agree);
    assert!(!cmp_d(Arch::X86_64, Some(&base_arr), Some(&[locked_gnu])).mnemonics_agree);
    let agr = cmp_d(
        Arch::X86_64,
        Some(&[disasm(0, &[0x66, 0x90], "nop", "")]),
        Some(&[disasm(0, &[0x66, 0x90], "xchg", "ax, ax")]),
    );
    assert!(agr.compared && agr.boundaries_agree && agr.mnemonics_agree);
}

#[test]
fn lean_verdict_expectation_policy_batch_and_corpus_edges() {
    use InsnVerdictKind::{
        BoundaryMismatch, DetailMismatch, DisasmOnly, ExtraLeanAccept, LengthMismatch, Match,
        MnemonicMismatch,
    };
    let mut bad_insn = disasm(4, &[0x0F, 0x0B], "ud2", "");
    bad_insn.is_bad = true;
    let insns = [
        disasm(0, &[0x90], "nop", ""),
        disasm(1, &[0x6B, 0xC0, 0x02], "imul", "eax, eax, 2"),
        bad_insn.clone(),
        disasm(6, &[0xC3], "ret", ""),
        disasm(7, &[0x90], "nop", ""),
        disasm(8, &[0xC5, 0xE9, 0xFD, 0xCB], "vpaddw", "xmm1, xmm2, xmm3"),
        disasm(12, &[0xC3], "ret", ""),
    ];
    let llvm_leg = DisasmLeg::LlvmObjdump;
    let gnu_leg = DisasmLeg::GnuObjdump;
    let lean_stream = LeanDecodeStatus::Ok(vec![
        lean_insn(0, 1, "nop", ""),
        lean_insn(4, 2, "ud2", ""),
        lean_insn(6, 2, "ret", ""),
        lean_insn(7, 1, "hlt", ""),
        lean_insn(8, 4, "vpaddw", ""),
        lean_insn(99, 1, "nop", ""),
    ]);
    let per_insn = vec![Some(LeanDecodeStatus::Ok(vec![lean_insn(12, 1, "ret", "")])); 7];
    let cmp = compare_against_lean(Arch::X86_64, llvm_leg, &insns, Some(&lean_stream), &per_insn);
    let kinds: Vec<_> = cmp.verdicts.iter().map(|verdict| verdict.kind).collect();
    assert_eq!(kinds[..4], [Match, BoundaryMismatch, ExtraLeanAccept, LengthMismatch]);
    assert_eq!(kinds[4..], [MnemonicMismatch, DetailMismatch, BoundaryMismatch, BoundaryMismatch]);
    let gap_in = [bad_insn, disasm(2, &[0x90], "nop", "")];
    let dec_none = LeanDecodeStatus::DecodeNone;
    let gap = compare_against_lean(Arch::X86_64, gnu_leg, &gap_in, Some(&dec_none), &[None, None]);
    assert_eq!(gap.fail_closed_gaps, 2);
    assert!(gap.verdicts[0].note.contains("invalid") && gap.verdicts[1].note.contains("decoded"));

    let dis_only = record_disasm_only_leg(llvm_leg, &insns[..1]);
    assert_eq!(dis_only.verdicts[0].kind, DisasmOnly);
    assert!(!dis_only.lean_stream_ok && dis_only.available && dis_only.mismatches == 0);

    let x86_full = sample_case("x86", Arch::X86_64, CaseExpectation::FullMatch, &[0x90]);
    let a64_full = sample_case("a64", Arch::AArch64, CaseExpectation::FullMatch, &[0x1F; 4]);
    let ok_agr = DisasmAgreement {
        compared: true,
        boundaries_agree: true,
        mnemonics_agree: true,
        differences: vec![],
    };
    let bad_agr =
        DisasmAgreement { mnemonics_agree: false, differences: vec!["x".into()], ..ok_agr.clone() };
    let uncmp_agr = DisasmAgreement { compared: false, ..ok_agr.clone() };
    let mut unavail = ok_leg(DisasmLeg::LlvmObjdump, 0);
    unavail.available = false;
    let def_pol = OracleGatePolicy::default();
    let eval = |spec, ls, agr, legs: &[LegComparison], pol| {
        evaluate_case_expectation(spec, ls, agr, legs, pol)
    };
    for legs in [&[][..], &[unavail.clone()], &[ok_leg(DisasmLeg::LlvmObjdump, 0)]] {
        assert_eq!(eval(&x86_full, None, &ok_agr, legs, def_pol).2, 2);
    }
    let ok_stream = LeanDecodeStatus::Ok(vec![]);
    let dual_legs = [ok_leg(DisasmLeg::LlvmObjdump, 1), ok_leg(DisasmLeg::GnuObjdump, 1)];
    let a64_legs = [ok_leg(DisasmLeg::LlvmObjdump, 1)];
    let dis_only_pol = OracleGatePolicy { require_lean: false, require_gnu_x86: true };
    let exp_none = sample_case("none", Arch::X86_64, CaseExpectation::ExpectedDecodeNone, &[0x6B]);
    let rep_gaps = sample_case("gaps", Arch::X86_64, CaseExpectation::ReportGaps, &[0x6B]);
    for (spec, ls, agr, legs, pol, want) in [
        (&a64_full, Some(&ok_stream), &ok_agr, &a64_legs[..], def_pol, true),
        (&x86_full, Some(&LeanDecodeStatus::DecodeNone), &ok_agr, &dual_legs, def_pol, false),
        (&x86_full, Some(&ok_stream), &bad_agr, &dual_legs, def_pol, false),
        (&x86_full, None, &uncmp_agr, &dual_legs, dis_only_pol, false),
        (&x86_full, None, &bad_agr, &dual_legs, dis_only_pol, false),
        (&x86_full, None, &ok_agr, &dual_legs, dis_only_pol, true),
        (&exp_none, Some(&ok_stream), &ok_agr, &dual_legs, def_pol, false),
        (&rep_gaps, Some(&LeanDecodeStatus::DecodeNone), &ok_agr, &dual_legs, def_pol, true),
    ] {
        assert_eq!(eval(spec, ls, agr, legs, pol).0, want, "case {}", spec.id);
    }

    let batch = |legs| assemble_batch_report(vec![wrap_case_report(&x86_full, legs)], 0);
    let mut gnu_bad = ok_leg(DisasmLeg::GnuObjdump, 1);
    gnu_bad.mismatches = 1;
    let rep_gnu = batch(vec![ok_leg(DisasmLeg::LlvmObjdump, 3), gnu_bad]);
    assert_eq!((rep_gnu.schema.as_str(), rep_gnu.passed), ("anneal-isa-oracle/v1", false));
    assert_eq!((rep_gnu.total_insns_checked, rep_gnu.total_mismatches), (3, 1));
    let rep_fb = batch(vec![unavail, ok_leg(DisasmLeg::GnuObjdump, 2)]);
    assert_eq!((rep_fb.passed, rep_fb.total_insns_checked), (true, 2));
    assert!(!assemble_batch_report(Vec::new(), 0).passed);
    assert!(!batch(vec![ok_leg(DisasmLeg::LlvmObjdump, 0)]).passed);

    let corpus = default_adversarial_corpus();
    let ids: BTreeSet<_> = corpus.iter().map(|case| case.id.as_str()).collect();
    assert!(!corpus.is_empty() && ids.len() == corpus.len());
    let has_arch = |arch| corpus.iter().any(|case| case.arch == arch);
    let has_exp = |exp| corpus.iter().any(|case| case.expectation == exp);
    assert!(has_arch(Arch::X86_64) && has_arch(Arch::AArch64));
    assert!(has_exp(CaseExpectation::FullMatch) && has_exp(CaseExpectation::ExpectedDecodeNone));
}
