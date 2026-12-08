// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, HashSet},
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_isa_oracle::{
    corpus::default_adversarial_corpus,
    lean::{
        encode_lean_byte_list, parse_lean_batch_output, render_lean_batch_script, run_lean_batch,
        LeanBatchQuery, LeanQueryLane,
    },
    objdump::{create_exclusive_temp_file, parse_objdump_output, parse_raw_insn_bytes},
    Arch, CaseExpectation, DisasmLeg, LeanDecodeStatus, LeanInsn, X86DecoderLane,
};

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        for _ in 0..64 {
            let seq = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir()
                .join(format!("isa_oracle_edges_{tag}_{}_{seq}", std::process::id()));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&dir) {
                Ok(()) => return Self { path: dir },
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(err) => panic!("create isolated test temp directory {dir:?}: {err}"),
            }
        }
        panic!("exhausted isolated test temp directory attempts for {tag}");
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn make_query(id: &str, lane: LeanQueryLane, bytes: Vec<u8>) -> LeanBatchQuery {
    LeanBatchQuery {
        id: id.to_string(),
        lane,
        pos: 0,
        require_reloc: false,
        bmi1: false,
        popcnt: false,
        lzcnt: false,
        bytes,
    }
}

#[test]
fn raw_insn_bytes_aarch64_halfwords_and_invalid_tokens() {
    let halfwords = parse_raw_insn_bytes(Arch::AArch64, "1234 5678")
        .expect("valid AArch64 4-hex halfwords should normalize to LE");
    assert_eq!(halfwords, vec![0x34, 0x12, 0x78, 0x56], "AArch64 halfwords must be LE");

    let mixed = parse_raw_insn_bytes(Arch::AArch64, "d65f03c0 abcd ef")
        .expect("mixed AArch64 word, halfword, and byte should parse");
    assert_eq!(mixed, vec![0xc0, 0x03, 0x5f, 0xd6, 0xcd, 0xab, 0xef]);

    let x86_half_err = parse_raw_insn_bytes(Arch::X86_64, "1234")
        .expect_err("x86-64 must reject 4-hex-digit tokens");
    assert!(
        x86_half_err.contains("unexpected hex token width"),
        "unexpected x86-64 halfword error: {x86_half_err}"
    );

    for bad_tok in ["zz", "g123"] {
        let non_hex = parse_raw_insn_bytes(Arch::X86_64, bad_tok)
            .expect_err("non-hex byte token must fail closed");
        assert!(
            non_hex.contains("non-hex byte token"),
            "missing non-hex diagnostic for `{bad_tok}`: {non_hex}"
        );
    }

    let empty_err = parse_raw_insn_bytes(Arch::X86_64, "  \t ")
        .expect_err("whitespace-only raw bytes column must fail");
    assert!(
        empty_err.contains("empty raw instruction bytes column"),
        "unexpected empty raw column error: {empty_err}"
    );
}

#[test]
fn objdump_offsets_tabs_space_splitting_and_orphan_continuations() {
    let rebased_src = "   :\t90\tnop\n  1000:\t90 \tnop\n  1001:\n  1001:\t48 90 \tnop\n\
                       1003:\t   note without hex\n";
    let rebased = parse_objdump_output(Arch::X86_64, DisasmLeg::LlvmObjdump, rebased_src)
        .expect("valid non-zero section offsets and skipped noise should parse");
    assert_eq!(rebased.len(), 2, "only instruction lines should be emitted");
    assert_eq!(rebased[0].offset, 0, "first instruction offset must rebase to 0");
    assert_eq!(rebased[1].offset, 1, "second instruction offset must be relative");

    let tab_hex_mnemonic =
        parse_objdump_output(Arch::X86_64, DisasmLeg::GnuObjdump, "  0:\t90\tbe\n")
            .expect("tab separator must prevent mnemonic `be` from parsing as hex");
    assert_eq!(tab_hex_mnemonic.len(), 1);
    assert_eq!(tab_hex_mnemonic[0].bytes, vec![0x90]);
    assert_eq!(tab_hex_mnemonic[0].mnemonic, "be");

    let space_a64 =
        parse_objdump_output(Arch::AArch64, DisasmLeg::LlvmObjdump, "  0: 1234 abcd   udf #0\n")
            .expect("space-separated AArch64 halfwords should split from mnemonic");
    assert_eq!(space_a64.len(), 1);
    assert_eq!(space_a64[0].bytes, vec![0x34, 0x12, 0xcd, 0xab]);
    assert_eq!(space_a64[0].mnemonic, "udf");
    assert!(space_a64[0].is_bad, "`udf` mnemonic must set is_bad");

    let orphan_err = parse_objdump_output(Arch::X86_64, DisasmLeg::GnuObjdump, "  0:\t48 8b 00\n")
        .expect_err("orphan continuation line must fail");
    assert!(
        orphan_err.contains("orphan continuation line"),
        "unexpected orphan continuation error: {orphan_err}"
    );
}

#[test]
fn x86_prefix_stripping_rex_w_over_66_and_comments() {
    let asm = [
        "  0:\t40 90\trex nop",
        "  2:\t4b 01 c0\trex.wxb ds es ss add r8, r8",
        "  5:\t40 90\trex. nop",
        "  7:\tf3 c3\trepe retq",
        "  9:\tf3 a4\trep movsb",
        "  b:\t66 48 ff 30\tdata16 push qword ptr [rax]",
        "  f:\t66 48 ff 10\tdata16 call qword ptr [rax]",
        " 13:\t66 48 2e 01 c0\tdata16 add ax, ax",
        " 18:\t66 41 01 c0\tdata16 add r8w, ax",
        " 1c:\t66 66 f0 01 d8\tlock data16 add ax, bx",
        " 21:\t66 2e 90\tdata16 cs nop",
        " 24:\tf0\tlock",
        " 25:\t0f 0b\tmov eax, <unknown> // llvm hint",
        " 27:\t90\tnop # gnu trailing comment",
    ]
    .join("\n");
    let insns = parse_objdump_output(Arch::X86_64, DisasmLeg::GnuObjdump, &asm)
        .expect("x86 prefix normalization cases should parse");
    assert_eq!(insns.len(), 14);

    assert_eq!((insns[0].mnemonic.as_str(), insns[0].is_bad), ("nop", false));
    assert_eq!((insns[1].mnemonic.as_str(), insns[1].is_bad), ("add", false));
    assert_eq!(insns[2].mnemonic, "rex.", "empty `rex.` must not strip");
    assert_eq!((insns[3].mnemonic.as_str(), insns[3].operands.as_str()), ("retq", ""));
    assert_eq!((insns[4].mnemonic.as_str(), insns[4].operands.as_str()), ("rep", "movsb"));
    assert!(!insns[5].is_bad, "REX.W overrides data16 on 0xFF /6 push");
    assert_eq!(insns[5].mnemonic, "push");
    assert!(insns[6].is_bad, "REX.W must not override data16 on 0xFF /2 call");
    assert!(insns[7].is_bad, "0x2E after REX.W cancels active REX.W over 0x66");
    assert!(insns[8].is_bad, "REX.B without W must not override 0x66");
    assert!(insns[9].locked && !insns[9].is_bad && insns[9].mnemonic == "add");
    assert!(!insns[10].is_bad && insns[10].mnemonic == "nop");
    assert!(insns[11].locked && insns[11].mnemonic == "lock" && !insns[11].is_bad);
    assert!(insns[12].is_bad && insns[12].operands == "eax, <unknown>");
    assert_eq!((insns[13].mnemonic.as_str(), insns[13].operands.as_str()), ("nop", ""));

    let a64_imm = parse_objdump_output(
        Arch::AArch64,
        DisasmLeg::LlvmObjdump,
        "  0:\t910043ff\tadd sp, sp, #0x10 // keep imm\n",
    )
    .expect("AArch64 #0x10 immediate must survive comment stripping");
    assert_eq!(a64_imm[0].operands, "sp, sp, #0x10");
}

#[test]
fn exclusive_temp_file_permissions_and_error_paths() {
    let dir = TempDirGuard::new("temp_elf");
    let payload = b"\x7fELFtest";
    let p1 = create_exclusive_temp_file(&dir.path, "unit", payload)
        .expect("first temp ELF creation should succeed");
    let p2 = create_exclusive_temp_file(&dir.path, "unit", payload)
        .expect("second temp ELF creation should yield distinct path");
    assert_ne!(p1, p2, "sequential exclusive temp files must be distinct");
    assert_eq!(fs::read(&p1).expect("read p1"), payload);

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = fs::metadata(&p1).expect("stat p1").permissions().mode() & 0o777;
        assert_eq!(mode, 0o600, "exclusive temp ELF must have 0600 permissions");
    }

    let missing_dir = dir.path.join("does_not_exist");
    let err = create_exclusive_temp_file(&missing_dir, "unit", payload)
        .expect_err("missing parent dir must fail closed");
    assert!(
        err.contains("failed to create exclusive temp ELF"),
        "unexpected missing-dir error: {err}"
    );
}

#[test]
fn lean_batch_lanes_encoding_escaping_and_script_rendering() {
    let lane_cases = [
        (LeanQueryLane::stream_for(Arch::X86_64, X86DecoderLane::Base), ".x86BaseStream"),
        (LeanQueryLane::stream_for(Arch::X86_64, X86DecoderLane::WordSimd), ".x86WordSimdStream"),
        (LeanQueryLane::stream_for(Arch::AArch64, X86DecoderLane::Base), ".aarch64Stream"),
        (LeanQueryLane::one_for(Arch::X86_64, X86DecoderLane::Base), ".x86BaseOne"),
        (LeanQueryLane::one_for(Arch::X86_64, X86DecoderLane::WordSimd), ".x86WordSimdOne"),
        (LeanQueryLane::one_for(Arch::AArch64, X86DecoderLane::WordSimd), ".aarch64One"),
    ];
    assert_eq!(encode_lean_byte_list(&[]), "[]", "empty byte slice must render `[]`");
    let thirty_three: Vec<u8> = (0..33).collect();
    let chunked = encode_lean_byte_list(&thirty_three);
    let parts: Vec<&str> = chunked.split(" ++ ").collect();
    assert_eq!(parts.len(), 2, "33 bytes must chunk at 32 bytes: {chunked}");
    assert!(parts[0].ends_with("0x1F]") && parts[1] == "[0x20]");

    for bad_id in ["bad\nid", "caf\u{00e9}"] {
        let q = make_query(bad_id, LeanQueryLane::X86BaseOne, vec![0x90]);
        let err = render_lean_batch_script(&[q])
            .expect_err("control or non-ASCII query id must be rejected");
        assert!(err.contains("non-printable query id"), "bad err for {bad_id:?}: {err}");
    }

    let queries: Vec<LeanBatchQuery> = lane_cases
        .iter()
        .enumerate()
        .map(|(idx, (lane, _))| LeanBatchQuery {
            id: format!("q\\{idx}\""),
            lane: *lane,
            pos: idx as u64,
            require_reloc: idx % 2 == 1,
            bmi1: idx == 0,
            popcnt: idx == 1,
            lzcnt: idx == 2,
            bytes: vec![0x90],
        })
        .collect();
    let script = render_lean_batch_script(&queries).expect("valid queries should render");
    for (idx, (_, ctor)) in lane_cases.iter().enumerate() {
        let comma = if idx + 1 == lane_cases.len() { "" } else { "," };
        let expected_line = format!(
            "  {{ id := \"q\\\\{idx}\\\"\", lane := {ctor}, pos := {idx}, \
             requireReloc := {}, bmi1 := {}, popcnt := {}, lzcnt := {}, \
             bytes := [0x90] }}{comma}",
            idx % 2 == 1,
            idx == 0,
            idx == 1,
            idx == 2,
        );
        assert!(
            script.lines().any(|line| line == expected_line),
            "script missing exact query line `{expected_line}`:\n{script}"
        );
    }
}

#[test]
fn lean_batch_output_parsing_and_run_lean_batch_edges() {
    let ok_stdout = "noise line\n\
                     ORACLE|empty_ok|OK\n\
                     ORACLE|one|OK 0:2:add/lock;2:1:ret\n\
                     ORACLE|miss|NONE\n";
    let parsed = parse_lean_batch_output(ok_stdout).expect("valid ORACLE lines should parse");
    let expected = BTreeMap::from([
        ("empty_ok".to_string(), LeanDecodeStatus::Ok(Vec::new())),
        (
            "one".to_string(),
            LeanDecodeStatus::Ok(vec![
                LeanInsn {
                    offset: 0,
                    len: 2,
                    mnemonic: "add".to_string(),
                    detail: "lock".to_string(),
                },
                LeanInsn { offset: 2, len: 1, mnemonic: "ret".to_string(), detail: String::new() },
            ]),
        ),
        ("miss".to_string(), LeanDecodeStatus::DecodeNone),
    ]);
    assert_eq!(parsed, expected);

    for (line, expected_err) in [
        ("ORACLE|missing_pipe", "malformed ORACLE line"),
        ("ORACLE|k|OK 0:2", "malformed ORACLE entry"),
        ("ORACLE|k|OK nope:2:ret", "bad offset"),
        ("ORACLE|k|OK 0:nope:ret", "bad length"),
        ("ORACLE|k|WAT", "unknown ORACLE payload"),
        ("ORACLE|dup|NONE\nORACLE|dup|NONE", "duplicate ORACLE result id"),
    ] {
        let err = parse_lean_batch_output(line)
            .expect_err("malformed or duplicate ORACLE output must fail");
        assert!(err.contains(expected_err), "for `{line}`, got `{err}`");
    }

    let empty_res = run_lean_batch("/nonexistent/lean", None, &[])
        .expect("empty batch must short-circuit without spawning");
    assert!(empty_res.is_empty());

    let q = make_query("q1", LeanQueryLane::X86BaseStream, vec![0x90]);
    let spawn_err = run_lean_batch("/nonexistent/lean", None, std::slice::from_ref(&q))
        .expect_err("missing lean binary must fail to spawn");
    assert!(spawn_err.contains("failed to spawn"), "unexpected spawn err: {spawn_err}");

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let dir = TempDirGuard::new("fake_lean");
        let olean = dir.path.join("custom_olean");
        fs::create_dir_all(&olean).expect("create custom olean dir");

        let ok_sh = dir.path.join("fake_lean_ok.sh");
        fs::write(
            &ok_sh,
            "#!/bin/sh\ncat >/dev/null\n\
             case \":$LEAN_PATH:\" in\n\
               *\"/custom_olean:\"*) echo 'ORACLE|q1|OK 0:1:nop' ;;\n\
               *) echo 'stdout note'; echo 'missing LEAN_PATH' >&2; exit 7 ;;\n\
             esac\n",
        )
        .expect("write fake ok runner");
        let mut perms = fs::metadata(&ok_sh).expect("stat runner").permissions();
        perms.set_mode(0o700);
        fs::set_permissions(&ok_sh, perms).expect("chmod runner");

        let runner_str = ok_sh.to_str().expect("utf8 path");
        let got = run_lean_batch(runner_str, Some(&olean), std::slice::from_ref(&q))
            .expect("fake lean runner with LEAN_PATH should succeed");
        assert!(matches!(got.get("q1"), Some(LeanDecodeStatus::Ok(v)) if v.len() == 1));

        let fail_err = run_lean_batch(runner_str, None, std::slice::from_ref(&q))
            .expect_err("non-zero lean runner exit must fail");
        assert!(
            fail_err.contains("failed (status")
                && fail_err.contains("stdout note")
                && fail_err.contains("missing LEAN_PATH"),
            "unexpected non-zero exit err: {fail_err}"
        );

        let q2 = make_query("missing_id", LeanQueryLane::X86BaseStream, vec![0x90]);
        let miss_err = run_lean_batch(runner_str, Some(&olean), &[q2])
            .expect_err("missing query id in Lean output must fail");
        assert!(miss_err.contains("missing query id"), "unexpected missing err: {miss_err}");
    }
}

#[test]
fn adversarial_corpus_structural_and_domain_invariants() {
    let corpus = default_adversarial_corpus();
    assert!(corpus.len() >= 12, "corpus unexpectedly shrunk to {} cases", corpus.len());
    let mut ids = HashSet::new();
    let mut by_id = BTreeMap::new();
    for case in &corpus {
        assert!(!case.id.is_empty(), "corpus case id must be non-empty");
        assert!(!case.description.is_empty(), "case `{}` needs description", case.id);
        assert!(!case.bytes.is_empty(), "case `{}` needs non-empty bytes", case.id);
        assert!(ids.insert(case.id.clone()), "duplicate corpus id `{}`", case.id);
        if case.arch == Arch::AArch64 {
            assert_eq!(case.bytes.len() % 4, 0, "AArch64 case `{}` unaligned", case.id);
            assert_eq!(case.x86_lane, X86DecoderLane::Base);
        }
        by_id.insert(case.id.as_str(), case);
    }

    let x31 = by_id.get("a64_x31_sp_vs_xzr").expect("a64_x31_sp_vs_xzr must exist");
    assert_eq!((x31.bytes.len(), x31.expectation), (12, CaseExpectation::FullMatch));
    let loop_k = by_id.get("x86_word_simd_loop_kernel").expect("loop kernel case must exist");
    assert_eq!((loop_k.bytes.len(), loop_k.expectation), (34, CaseExpectation::FullMatch));
    let gp0 = by_id.get("x86_over_15b_gp0").expect("16-byte #GP(0) case must exist");
    assert_eq!((gp0.bytes.len(), gp0.expectation), (16, CaseExpectation::ExpectedDecodeNone));
}
