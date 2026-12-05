// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-isa-oracle` mnemonic canonicalization
//! aliases, stream boundary length checks, unterminated `.shstrtab` ELF
//! extraction, and CLI `--require-reloc` / `--lane` / GNU-offset /
//! `LEAN_PATH` forwarding.

#![forbid(unsafe_code)]

use anneal_isa_oracle::{
    canonicalize_x86_mnemonic, compare_against_lean, mnemonics_equivalent,
    objdump::{build_minimal_elf64, extract_elf64_section},
    Arch, DisasmInsn, DisasmLeg, InsnVerdictKind, LeanDecodeStatus, LeanInsn,
};

#[test]
fn canonical_x86_aliases_aarch64_fallback_and_disasm_is_empty_edges() {
    let empty = DisasmInsn {
        offset: 0,
        bytes: Vec::new(),
        mnemonic: String::new(),
        operands: String::new(),
        locked: false,
        is_bad: true,
    };
    let non_empty = DisasmInsn { bytes: vec![0x90], mnemonic: "nop".into(), ..empty.clone() };
    assert!(empty.is_empty());
    assert!(!non_empty.is_empty());

    let cases = [
        ("jna", "jbe"),
        ("jnbe", "ja"),
        ("jnge", "jl"),
        ("jnl", "jge"),
        ("jng", "jle"),
        ("jnle", "jg"),
        ("jpe", "jp"),
        ("jpo", "jnp"),
        ("cmovc", "cmovb"),
        ("cmovnae", "cmovb"),
        ("cmovnb", "cmovae"),
        ("cmovnc", "cmovae"),
        ("cmovna", "cmovbe"),
        ("cmovnbe", "cmova"),
        ("cmovnge", "cmovl"),
        ("cmovnl", "cmovge"),
        ("cmovng", "cmovle"),
        ("cmovnle", "cmovg"),
    ];
    for (alias, canonical) in cases {
        assert_eq!(canonicalize_x86_mnemonic(alias), canonical, "alias={alias}");
    }

    // Unrelated 4-byte AArch64 mnemonics must not falsely match.
    let zero_word = [0u8; 4];
    assert!(!mnemonics_equivalent(Arch::AArch64, "add", "", "sub", "x0, x1, x2", &zero_word));
    assert!(!mnemonics_equivalent(Arch::AArch64, "orr", "", "and", "x0, x1, x2", &zero_word));
}

#[test]
fn stream_boundary_length_mismatch_and_unterminated_shstrtab_edges() {
    // Same instruction offset with differing byte length must fail
    // `stream_boundary_agree` and record `LengthMismatch`.
    let disasm = vec![DisasmInsn {
        offset: 0,
        bytes: vec![0x90],
        mnemonic: "nop".into(),
        operands: String::new(),
        locked: false,
        is_bad: false,
    }];
    let lean_stream = LeanDecodeStatus::Ok(vec![LeanInsn {
        offset: 0,
        len: 2,
        mnemonic: "nop".into(),
        detail: String::new(),
    }]);
    let cmp = compare_against_lean(
        Arch::X86_64,
        DisasmLeg::LlvmObjdump,
        &disasm,
        Some(&lean_stream),
        &[],
    );
    assert!(!cmp.stream_boundary_agree);
    assert!(!cmp.stream_all_match);
    assert_eq!(cmp.mismatches, 1);
    assert_eq!(cmp.verdicts[0].kind, InsnVerdictKind::LengthMismatch);

    // Truncate `.shstrtab` size right after `.text` (no trailing NUL byte) to
    // verify `extract_elf64_section` uses `tail.len()` instead of `0`.
    let mut elf = build_minimal_elf64(Arch::X86_64, &[0xc3]);
    let shoff = u64::from_le_bytes(elf[40..48].try_into().unwrap()) as usize;
    let shentsize = u16::from_le_bytes(elf[58..60].try_into().unwrap()) as usize;
    let shstrndx = u16::from_le_bytes(elf[62..64].try_into().unwrap()) as usize;
    let shstr_size_off = shoff + shstrndx * shentsize + 32;
    elf[shstr_size_off..shstr_size_off + 8].copy_from_slice(&6u64.to_le_bytes());
    let (arch, extracted) = extract_elf64_section(&elf, ".text").expect("extract unterminated");
    assert_eq!(arch, Arch::X86_64);
    assert_eq!(extracted, vec![0xc3]);
}

#[cfg(unix)]
mod unix_cli_tests {
    use std::{
        env, fs,
        io::Write as _,
        path::{Path, PathBuf},
        process::{Command, Stdio},
        sync::atomic::{AtomicU64, Ordering},
        time::{SystemTime, UNIX_EPOCH},
    };

    use serde_json::Value;

    static COUNTER: AtomicU64 = AtomicU64::new(0);

    struct TempDir(PathBuf);

    impl TempDir {
        fn new(tag: &str) -> Self {
            let ns =
                SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
            let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
            let dir =
                env::temp_dir().join(format!("isa-oracle-{tag}-{}-{ns}-{seq}", std::process::id()));
            fs::create_dir_all(&dir).expect("create temp dir");
            Self(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn s(p: &Path) -> &str {
        p.to_str().expect("utf8 path")
    }

    fn write_script(path: &Path, body: &str) -> PathBuf {
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create script parent");
        }
        let text = format!("#!/bin/sh\nset -eu\n{body}\n");
        // Write via child `/bin/sh` so sibling `fork()`s never inherit an
        // open write descriptor and hit `ETXTBSY`.
        let mut child = Command::new("/bin/sh")
            .args(["-c", "cat > \"$1\" && chmod 755 \"$1\"", "sh", s(path)])
            .stdin(Stdio::piped())
            .spawn()
            .expect("spawn script writer");
        child.stdin.take().expect("stdin").write_all(text.as_bytes()).expect("write script");
        assert!(child.wait().expect("wait").success(), "script writer failed");
        path.to_path_buf()
    }

    #[test]
    fn cli_require_reloc_lane_forwarding_and_empty_lean_path_edges() {
        let tmp = TempDir::new("reloc-lane");
        let olean_dir = tmp.0.join("oleans");
        fs::create_dir_all(&olean_dir).expect("mkdir oleans");
        let (lp_log, stdin_log) = (tmp.0.join("lean_path.log"), tmp.0.join("stdin.log"));

        let llvm_stub = write_script(
            &tmp.0.join("llvm-objdump"),
            "printf '       0: 90                           \\tnop\\n'\nexit 0",
        );
        let gnu_stub = write_script(
            &tmp.0.join("gnu-objdump"),
            "printf '       0: 90                           \\tnop\\n'\nexit 0",
        );
        let lean_stub = write_script(
            &tmp.0.join("lean"),
            &format!(
                "printf '%s' \"${{LEAN_PATH:-}}\" > \"{lp}\"\n\
                 cat > \"{sl}\"\n\
                 echo 'ORACLE|c0_stream|OK 0:1:nop'\n\
                 echo 'ORACLE|c0_off_0|OK 0:1:nop'\n\
                 exit 0",
                lp = lp_log.display(),
                sl = stdin_log.display(),
            ),
        );

        let out = Command::new(env!("CARGO_BIN_EXE_anneal-isa-oracle"))
            .env("LEAN_PATH", "")
            .args([
                "--hex",
                "90",
                "--arch",
                "x86-64",
                "--lane",
                "base",
                "--require-reloc",
                "--lean-bin",
                s(&lean_stub),
                "--olean-dir",
                s(&olean_dir),
                "--llvm-objdump",
                s(&llvm_stub),
                "--gnu-objdump",
                s(&gnu_stub),
            ])
            .output()
            .expect("run anneal-isa-oracle");
        assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));

        let recorded_lp = fs::read_to_string(&lp_log).expect("read lean_path");
        assert_eq!(recorded_lp, s(&olean_dir), "empty LEAN_PATH must not add trailing colon");

        let script = fs::read_to_string(&stdin_log).expect("read lean stdin");
        let stream_line =
            script.lines().find(|l| l.contains("id := \"c0_stream\"")).expect("stream query");
        assert!(stream_line.contains("lane := .x86BaseStream"), "line={stream_line}");
        assert!(stream_line.contains("requireReloc := true"), "line={stream_line}");

        let off_lines: Vec<&str> =
            script.lines().filter(|l| l.contains("id := \"c0_off_0\"")).collect();
        assert_eq!(off_lines.len(), 1, "expected deduplicated offset query: {off_lines:?}");
        assert!(off_lines[0].contains("lane := .x86BaseOne"), "line={}", off_lines[0]);
        assert!(off_lines[0].contains("requireReloc := true"), "line={}", off_lines[0]);
    }

    #[test]
    fn cli_gnu_only_offset_probe_and_unavailable_leg_lean_stream_ok_edges() {
        let tmp = TempDir::new("gnu-off");
        let ok_disasm = write_script(
            &tmp.0.join("ok-objdump"),
            "printf '       0: 90                           \\tnop\\n'\nexit 0",
        );
        let fail_disasm = write_script(&tmp.0.join("fail-objdump"), "echo boom >&2\nexit 1");
        let lean_none_stream = write_script(
            &tmp.0.join("lean-none-stream"),
            "body=$(cat)\n\
             echo 'ORACLE|c0_stream|NONE'\n\
             case \"$body\" in *c0_off_0*) echo 'ORACLE|c0_off_0|OK 0:1:nop' ;; esac\n\
             exit 0",
        );

        // When `llvm-objdump` fails, GNU offsets must still be deduplicated
        // and queried in Lean so GNU per-instruction probing matches.
        let out1 = Command::new(env!("CARGO_BIN_EXE_anneal-isa-oracle"))
            .args([
                "--hex",
                "90",
                "--arch",
                "x86-64",
                "--lean-bin",
                s(&lean_none_stream),
                "--llvm-objdump",
                s(&fail_disasm),
                "--gnu-objdump",
                s(&ok_disasm),
            ])
            .output()
            .expect("run gnu-only offset probe");
        assert_eq!(out1.status.code(), Some(1));
        let rep1: Value = serde_json::from_slice(&out1.stdout).expect("parse rep1");
        let gnu_leg = &rep1["cases"][0]["legs"][1];
        assert_eq!(gnu_leg["leg"], "gnu-objdump");
        assert_eq!(gnu_leg["matched_insns"], 1);
        assert_eq!(gnu_leg["fail_closed_gaps"], 0);

        // When a disassembler leg is unavailable under `--allow-missing-gnu`,
        // its `LegComparison` still records `lean_stream_ok: true` when Lean
        // stream decoding succeeded.
        let lean_ok_stream = write_script(
            &tmp.0.join("lean-ok-stream"),
            "cat >/dev/null\n\
             echo 'ORACLE|c0_stream|OK 0:1:nop'\n\
             echo 'ORACLE|c0_off_0|OK 0:1:nop'\n\
             exit 0",
        );
        let out2 = Command::new(env!("CARGO_BIN_EXE_anneal-isa-oracle"))
            .args([
                "--hex",
                "90",
                "--arch",
                "x86-64",
                "--allow-missing-gnu",
                "--lean-bin",
                s(&lean_ok_stream),
                "--llvm-objdump",
                s(&ok_disasm),
                "--gnu-objdump",
                s(&fail_disasm),
            ])
            .output()
            .expect("run allow-missing-gnu");
        assert!(out2.status.success(), "stderr={}", String::from_utf8_lossy(&out2.stderr));
        let rep2: Value = serde_json::from_slice(&out2.stdout).expect("parse rep2");
        let unavail_gnu = &rep2["cases"][0]["legs"][1];
        assert_eq!(unavail_gnu["available"], false);
        assert_eq!(unavail_gnu["lean_stream_ok"], true);
    }
}
