// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_isa_oracle::objdump` covering raw byte decoding,
//! prefix tables, asm directives, and disassembler driver commands.

#![forbid(unsafe_code)]

use anneal_isa_oracle::{
    objdump::{parse_objdump_output, parse_raw_insn_bytes},
    Arch, DisasmLeg,
};

#[test]
fn parse_raw_insn_bytes_and_objdump_line_parsing_edges() {
    let a64 = parse_raw_insn_bytes(Arch::AArch64, "d65f03c0 1234 7f")
        .expect("aarch64 8-hex, 4-hex, and 2-hex tokens");
    assert_eq!(a64, vec![0xc0, 0x03, 0x5f, 0xd6, 0x34, 0x12, 0x7f]);

    let err_w4 = parse_raw_insn_bytes(Arch::X86_64, "1234").unwrap_err();
    assert!(err_w4.contains("unexpected hex token width `1234` for X86_64"), "{err_w4}");
    let err_w8 = parse_raw_insn_bytes(Arch::X86_64, "12345678").unwrap_err();
    assert!(err_w8.contains("unexpected hex token width `12345678` for X86_64"), "{err_w8}");
    let err_w6 = parse_raw_insn_bytes(Arch::AArch64, "123456").unwrap_err();
    assert!(err_w6.contains("unexpected hex token width `123456` for AArch64"), "{err_w6}");
    let err_non_hex = parse_raw_insn_bytes(Arch::AArch64, "zz").unwrap_err();
    assert!(err_non_hex.contains("non-hex byte token `zz`"), "{err_non_hex}");
    let err_empty = parse_raw_insn_bytes(Arch::X86_64, "   \t ").unwrap_err();
    assert!(err_empty.contains("empty raw instruction bytes column"), "{err_empty}");

    let err_off =
        parse_objdump_output(Arch::X86_64, DisasmLeg::GnuObjdump, "10000000000000000:\t90\tnop\n")
            .unwrap_err();
    assert!(err_off.contains("invalid hex offset `10000000000000000`"), "{err_off}");

    let err_orphan =
        parse_objdump_output(Arch::X86_64, DisasmLeg::GnuObjdump, "  10:\t00 00\n").unwrap_err();
    assert!(
        err_orphan.contains("orphan continuation line at offset 0x10 in GnuObjdump"),
        "{err_orphan}"
    );

    // Space-separated columns, continuation lines, non-hex headers, and
    // non-zero base offset subtraction.
    let space_disasm = [
        "/tmp/test.o: file format elf64-x86-64",
        "",
        "0000000000001000 <.text>:",
        "  1000:   ",
        "  1000: :",
        "  1000: 66 2e 0f 1f 84 00 00   cs nop WORD PTR [rax+rax*1+0x0]",
        "  1007: 00 00 00",
        "  100a: c3 ret",
    ]
    .join("\n");
    let x86_insns = parse_objdump_output(Arch::X86_64, DisasmLeg::GnuObjdump, &space_disasm)
        .expect("space-separated gnu objdump");
    assert_eq!(x86_insns.len(), 2);
    assert_eq!(x86_insns[0].offset, 0);
    assert_eq!(x86_insns[0].bytes.len(), 10);
    assert_eq!(x86_insns[0].mnemonic, "nop");
    assert_eq!(x86_insns[1].offset, 0xa);
    assert_eq!(x86_insns[1].bytes, vec![0xc3]);
    assert_eq!(x86_insns[1].mnemonic, "ret");
}

#[test]
fn x86_legacy_rex_and_vex_prefix_rules_and_opcode_tables() {
    let cases: &[(&[u8], &str, &str, bool)] = &[
        // Post-REX legacy/override prefixes clear `active_rex`.
        (&[0x66, 0x48, 0x26, 0x50], "data16 es push rax", "data16", true),
        (&[0x66, 0x48, 0x2e, 0x50], "data16 cs push rax", "data16", true),
        (&[0x66, 0x48, 0x36, 0x50], "data16 ss push rax", "data16", true),
        (&[0x66, 0x48, 0x3e, 0x50], "data16 ds push rax", "data16", true),
        (&[0x66, 0x48, 0x64, 0x50], "data16 fs push rax", "data16", true),
        (&[0x66, 0x48, 0x65, 0x50], "data16 gs push rax", "data16", true),
        (&[0x66, 0x48, 0x67, 0x50], "data16 addr32 push rax", "data16", true),
        (&[0x66, 0x48, 0xf0, 0x50], "data16 lock push rax", "data16", true),
        (&[0x66, 0x48, 0xf2, 0x50], "data16 repnz push rax", "data16", true),
        (&[0x66, 0x48, 0xf3, 0x50], "data16 repz push rax", "data16", true),
        (&[0x66, 0x48, 0x66, 0x50], "data16 push ax", "push", false),
        (&[0x66, 0x48, 0x66, 0x50], "data16 data16 push ax", "data16", true),
        (&[0x66, 0x66, 0x50], "data16 data16 push ax", "data16", true),
        // Non-W REX and prefix-only bytes must not trigger `REX.W` override.
        (&[0x66, 0x41, 0x50], "data16 rex.B push r8", "data16", true),
        (&[0x66, 0x48], "data16 rex.W", "data16", true),
        // VEX 0xC4/0xC5 forbids REX/0x66/0xF0/0xF2/0xF3, allows 0x67/0x64.
        (&[0xf0, 0xc4, 0xe2, 0x79, 0x18, 0xc0], "lock vbroadcastss xmm0", "lock", true),
        (&[0xf2, 0xc5, 0xe9, 0xfd, 0xcb], "repnz vpaddw xmm1,xmm2,xmm3", "repnz", true),
        (&[0xf3, 0xc5, 0xe9, 0xfd, 0xcb], "repz vpaddw xmm1,xmm2,xmm3", "repz", true),
        (&[0x66, 0xc4, 0xe2, 0x79, 0x18, 0xc0], "data16 vbroadcastss xmm0", "data16", true),
        (&[0x48, 0xc4, 0xe2, 0x79, 0x18, 0xc0], "rex.W vbroadcastss xmm0", "rex.w", true),
        (&[0x67, 0xc4, 0xe2, 0x79, 0x18, 0xc0], "addr32 vbroadcastss xmm0", "vbroadcastss", false),
        // `0x0F` two-byte GPR subtable vs non-GPR `0x0F 0x84`.
        (&[0x66, 0x48, 0x0f, 0xa5, 0xd8], "data16 shld rax,rbx,cl", "shld", false),
        (&[0x66, 0x48, 0x0f, 0xab, 0xd8], "data16 bts rax,rbx", "bts", false),
        (&[0x66, 0x48, 0x0f, 0xaf, 0xc3], "data16 imul rax,rbx", "imul", false),
        (&[0x66, 0x48, 0x0f, 0xb1, 0xd8], "data16 cmpxchg rax,rbx", "cmpxchg", false),
        (&[0x66, 0x48, 0x0f, 0xb3, 0xd8], "data16 btr rax,rbx", "btr", false),
        (&[0x66, 0x48, 0x0f, 0xc1, 0xd8], "data16 xadd rax,rbx", "xadd", false),
        (&[0x66, 0x48, 0x0f, 0xc8], "data16 bswap rax", "bswap", false),
        (&[0x66, 0x48, 0x0f, 0x84, 0, 0, 0, 0], "data16 je 0x0", "data16", true),
        // `0x00..=0x3F` odd-low-bit (`o & 7` in 1|3|5) vs 8-bit (`0|2|4`).
        (&[0x66, 0x48, 0x01, 0xd8], "data16 add rax,rbx", "add", false),
        (&[0x66, 0x48, 0x03, 0xc3], "data16 add rax,rbx", "add", false),
        (&[0x66, 0x48, 0x05, 1, 0, 0, 0], "data16 add rax,0x1", "add", false),
        (&[0x66, 0x48, 0x02, 0xc3], "data16 add al,bl", "data16", true),
        (&[0x66, 0x48, 0x04, 0x01], "data16 add al,0x1", "data16", true),
        // Standard `d32` GPR table and Group 5 (`0xFF` /0, /1, /6 vs /2, /4).
        (&[0x66, 0x48, 0x63, 0xc3], "data16 movsxd rax,ebx", "movsxd", false),
        (&[0x66, 0x48, 0x6b, 0xc3, 0x03], "data16 imul rax,rbx,0x3", "imul", false),
        (&[0x66, 0x48, 0x81, 0xc0, 1, 0, 0, 0], "data16 add rax,0x1", "add", false),
        (&[0x66, 0x48, 0x83, 0xc0, 0x01], "data16 add rax,0x1", "add", false),
        (&[0x66, 0x48, 0x85, 0xc0], "data16 test rax,rax", "test", false),
        (&[0x66, 0x48, 0x87, 0xc3], "data16 xchg rbx,rax", "xchg", false),
        (&[0x66, 0x48, 0x8b, 0xc3], "data16 mov rax,rbx", "mov", false),
        (&[0x66, 0x48, 0x8d, 0x00], "data16 lea rax,[rax]", "lea", false),
        (&[0x66, 0x48, 0x91], "data16 xchg rcx,rax", "xchg", false),
        (&[0x66, 0x48, 0xa9, 1, 0, 0, 0], "data16 test rax,0x1", "test", false),
        (&[0x66, 0x48, 0xb8, 1, 0, 0, 0, 0, 0, 0, 0], "data16 movabs rax,0x1", "movabs", false),
        (&[0x66, 0x48, 0xc1, 0xe0, 0x01], "data16 shl rax,0x1", "shl", false),
        (&[0x66, 0x48, 0xc7, 0xc0, 1, 0, 0, 0], "data16 mov rax,0x1", "mov", false),
        (&[0x66, 0x48, 0xd1, 0xe0], "data16 shl rax,0x1", "shl", false),
        (&[0x66, 0x48, 0xd3, 0xe0], "data16 shl rax,cl", "shl", false),
        (&[0x66, 0x48, 0xf7, 0xd8], "data16 neg rax", "neg", false),
        (&[0x66, 0x48, 0xff, 0xc8], "data16 dec rax", "dec", false),
        (&[0x66, 0x48, 0xff, 0xf0], "data16 push rax", "push", false),
        (&[0x66, 0x48, 0xff, 0xd0], "data16 call rax", "data16", true),
    ];

    let mut lines = Vec::with_capacity(cases.len());
    for (idx, (bytes, asm, _, _)) in cases.iter().enumerate() {
        let hex = bytes.iter().map(|b| format!("{b:02x}")).collect::<Vec<_>>().join(" ");
        lines.push(format!("{:x}:\t{hex}\t{asm}", idx * 16));
    }
    let out = parse_objdump_output(Arch::X86_64, DisasmLeg::LlvmObjdump, &lines.join("\n"))
        .expect("parse x86 prefix cases");
    assert_eq!(out.len(), cases.len());
    for (idx, ((_, asm, exp_mn, exp_bad), insn)) in cases.iter().zip(&out).enumerate() {
        assert_eq!(insn.mnemonic, *exp_mn, "case {idx} ({asm}) mnemonic");
        assert_eq!(insn.is_bad, *exp_bad, "case {idx} ({asm}) is_bad");
    }
}

#[test]
fn asm_comment_stripping_prefixes_and_bad_mnemonics_edges() {
    let a64_lines = [
        "   0:\t91004020 \tadd x0, x1, #0x10 // keep imm",
        "   4:\t91004020 \tadd x0, x1, #0x10 # trailing note",
        "   8:\t00000000 \t.inst 0x00000000",
        "   c:\t00000000 \tudf #0",
    ]
    .join("\n");
    let a64 = parse_objdump_output(Arch::AArch64, DisasmLeg::LlvmObjdump, &a64_lines)
        .expect("parse aarch64 comment and bad lines");
    assert_eq!(a64.len(), 4);
    assert_eq!(a64[0].operands, "x0, x1, #0x10");
    assert!(!a64[0].is_bad);
    assert_eq!(a64[1].operands, "x0, x1, #0x10");
    assert!(!a64[1].is_bad);
    assert!(a64[2].is_bad);
    assert!(a64[3].is_bad);

    let x86_cases: &[(&[u8], &str, &str, bool, bool)] = &[
        (&[0x66, 0x90], "DATA16 NOPW", "nopw", false, false),
        (&[0x66, 0x90], "data16 nopl", "nopl", false, false),
        (&[0x66, 0x90], "data16 nopq", "nopq", false, false),
        (&[0x66, 0x90], "data16 cs xchg ax,ax", "xchg", false, false),
        (&[0x66, 0x48, 0x90], "data16 REX.W nop", "nop", false, false),
        (&[0xf3, 0xc3], "rep retq", "retq", false, false),
        (&[0xf3, 0xc3], "repe ret", "ret", false, false),
        (&[0xf3, 0xa4], "rep movsb", "rep", false, false),
        (&[0xf0], "lock", "lock", true, false),
        (&[0xf0, 0x66, 0x01, 0x00], "lock data16 add [rax],rax", "data16", true, true),
        (&[0xf0, 0x66, 0x48, 0x01, 0x00], "lock data16 add [rax],rax", "add", true, false),
        (&[0x90], "// empty after comment", "", false, true),
        (&[0x90], "<UNKNOWN>", "<unknown>", false, true),
        (&[0x90], "(BAD)", "(bad)", false, true),
        (&[0x90], ".BYTE 0x90", ".byte", false, true),
        (&[0x90], ".word 0x90", ".word", false, true),
        (&[0x90], ".short 0x90", ".short", false, true),
        (&[0x90], ".long 0x90", ".long", false, true),
        (&[0x90], "mov eax, <UNKNOWN>", "mov", false, true),
        (&[0x66], "data16", "data16", false, true),
    ];
    let mut x86_lines = Vec::with_capacity(x86_cases.len());
    for (idx, (bytes, asm, _, _, _)) in x86_cases.iter().enumerate() {
        let hex = bytes.iter().map(|b| format!("{b:02x}")).collect::<Vec<_>>().join(" ");
        x86_lines.push(format!("{:x}:\t{hex}\t{asm}", idx * 8));
    }
    let x86 = parse_objdump_output(Arch::X86_64, DisasmLeg::GnuObjdump, &x86_lines.join("\n"))
        .expect("parse x86 comment/bad forms");
    assert_eq!(x86.len(), x86_cases.len());
    for (idx, ((_, asm, mn, locked, is_bad), insn)) in x86_cases.iter().zip(&x86).enumerate() {
        assert_eq!(insn.mnemonic, *mn, "case {idx} ({asm}) mnemonic");
        assert_eq!(insn.locked, *locked, "case {idx} ({asm}) locked");
        assert_eq!(insn.is_bad, *is_bad, "case {idx} ({asm}) is_bad");
    }
}

#[cfg(unix)]
mod unix_drivers {
    use std::{
        fs,
        os::unix::fs::PermissionsExt,
        path::{Path, PathBuf},
        process::Command,
        sync::atomic::{AtomicU64, Ordering},
    };

    use anneal_isa_oracle::{
        objdump::{
            create_exclusive_temp_file, run_gnu_objdump_bytes, run_gnu_objdump_file,
            run_llvm_objdump_bytes, run_llvm_objdump_file,
        },
        Arch,
    };

    static DIR_SEQ: AtomicU64 = AtomicU64::new(0);

    struct TempDirGuard(PathBuf);

    impl TempDirGuard {
        fn new(label: &str) -> Self {
            let base = std::env::temp_dir();
            let pid = std::process::id();
            loop {
                let seq = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
                let p = base.join(format!("anneal-isa-edge-{label}-{pid}-{seq}"));
                match fs::create_dir(&p) {
                    Ok(()) => return Self(p),
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => panic!("mkdir {}: {e}", p.display()),
                }
            }
        }
    }

    impl Drop for TempDirGuard {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn write_stub(dir: &Path, name: &str, body: &str) -> PathBuf {
        let p = dir.join(name);
        // Stage and chmod in a child /bin/sh so our process never holds a
        // writable fd on the executable (avoids ETXTBSY).
        let out = Command::new("/bin/sh")
            .arg("-c")
            .arg("cat > \"$1\" && chmod 0755 \"$1\"")
            .arg("stage-stub")
            .arg(&p)
            .stdin(std::process::Stdio::piped())
            .spawn()
            .and_then(|mut child| {
                use std::io::Write;
                if let Some(mut stdin) = child.stdin.take() {
                    stdin.write_all(body.as_bytes())?;
                }
                child.wait_with_output()
            })
            .expect("stage shell stub");
        assert!(out.status.success(), "stub staging failed: {}", out.status);
        p
    }

    #[test]
    fn create_exclusive_temp_file_and_objdump_drivers_work_and_fail_closed() {
        let dir = TempDirGuard::new("drv");

        // Exclusive temp file writes exact bytes with 0o600 and rejects missing
        // parent directories.
        let payload = b"\x7fELFtest";
        let elf_path =
            create_exclusive_temp_file(&dir.0, "unit", payload).expect("create exclusive temp ELF");
        assert_eq!(fs::read(&elf_path).expect("read temp ELF"), payload);
        assert_eq!(fs::metadata(&elf_path).expect("stat").permissions().mode() & 0o777, 0o600);
        let missing_dir = dir.0.join("no-such-dir");
        let err_dir = create_exclusive_temp_file(&missing_dir, "unit", payload).unwrap_err();
        assert!(err_dir.contains("failed to create exclusive temp ELF"), "{err_dir}");

        // Success stub logs every argument, checks the target ELF path exists,
        // and emits a valid disassembly line per invocation.
        let args_log = dir.0.join("args.log");
        let ok_stub = write_stub(
            &dir.0,
            "ok-objdump.sh",
            &format!(
                "#!/bin/sh\n\
                 : > \"{}\"\n\
                 last=\"\"\n\
                 for a in \"$@\"; do printf '%s\\n' \"$a\" >> \"{}\"; last=\"$a\"; done\n\
                 [ -f \"$last\" ] || {{ echo 'missing elf input' >&2; exit 9; }}\n\
                 printf '   0:\\tc3\\tret\\n'\n",
                args_log.display(),
                args_log.display()
            ),
        );
        let ok_bin = ok_stub.to_str().expect("utf8 stub path");
        let read_args = || -> Vec<String> {
            fs::read_to_string(&args_log).expect("read args").lines().map(str::to_owned).collect()
        };

        let llvm_x86 =
            run_llvm_objdump_bytes(ok_bin, Arch::X86_64, &[0xc3]).expect("llvm objdump bytes x86");
        assert_eq!(llvm_x86.len(), 1);
        assert_eq!(llvm_x86[0].mnemonic, "ret");
        let args = read_args();
        assert_eq!(&args[..3], ["--disassemble", "--disassemble-zeroes", "--x86-asm-syntax=intel"]);
        assert_eq!(args.len(), 4);
        assert!(!Path::new(&args[3]).exists(), "temp ELF leaked: {}", args[3]);

        let llvm_a64 = run_llvm_objdump_file(ok_bin, Arch::AArch64, &elf_path, Some(".rodata"))
            .expect("llvm objdump file a64");
        assert_eq!(llvm_a64.len(), 1);
        let args = read_args();
        assert_eq!(
            args,
            vec![
                "--disassemble",
                "--disassemble-zeroes",
                "--section=.rodata",
                &elf_path.to_string_lossy()
            ]
        );

        let gnu_x86 =
            run_gnu_objdump_bytes(ok_bin, Arch::X86_64, &[0xc3]).expect("gnu objdump bytes x86");
        assert_eq!(gnu_x86.len(), 1);
        let args = read_args();
        assert_eq!(&args[..5], ["-d", "--show-raw-insn", "-z", "-M", "intel"]);
        assert_eq!(args.len(), 6);
        assert!(!Path::new(&args[5]).exists(), "temp ELF leaked: {}", args[5]);

        let gnu_a64 = run_gnu_objdump_file(ok_bin, Arch::AArch64, &elf_path, Some(".init"))
            .expect("gnu objdump file a64");
        assert_eq!(gnu_a64.len(), 1);
        let args = read_args();
        assert_eq!(
            args,
            vec!["-d", "--show-raw-insn", "-z", "-j", ".init", &elf_path.to_string_lossy()]
        );

        // Failing stub and missing binary propagate exact diagnostics.
        let fail_stub = write_stub(
            &dir.0,
            "fail-objdump.sh",
            "#!/bin/sh\necho 'bad input format' >&2\nexit 7\n",
        );
        let fail_bin = fail_stub.to_str().expect("utf8 fail path");
        let err_llvm_exit = run_llvm_objdump_bytes(fail_bin, Arch::X86_64, &[0xc3]).unwrap_err();
        assert!(
            err_llvm_exit.contains("failed (status") && err_llvm_exit.contains("bad input format"),
            "{err_llvm_exit}"
        );
        let err_gnu_exit =
            run_gnu_objdump_file(fail_bin, Arch::X86_64, &elf_path, None).unwrap_err();
        assert!(
            err_gnu_exit.contains("failed (status") && err_gnu_exit.contains("bad input format"),
            "{err_gnu_exit}"
        );

        let no_bin = dir.0.join("missing-objdump");
        let no_bin_str = no_bin.to_str().expect("utf8 missing path");
        let err_llvm_spawn =
            run_llvm_objdump_file(no_bin_str, Arch::AArch64, &elf_path, None).unwrap_err();
        assert!(err_llvm_spawn.contains("failed to spawn"), "{err_llvm_spawn}");
        let err_gnu_spawn =
            run_gnu_objdump_file(no_bin_str, Arch::AArch64, &elf_path, None).unwrap_err();
        assert!(err_gnu_spawn.contains("failed to spawn"), "{err_gnu_spawn}");
    }
}
