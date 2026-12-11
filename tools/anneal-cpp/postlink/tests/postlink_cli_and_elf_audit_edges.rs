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

use anneal_postlink::{
    elf::{
        Arch, ElfType, EM_AARCH64, EM_X86_64, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_GNU_STACK,
        PT_LOAD, SHF_ALLOC, SHF_EXECINSTR, SHT_PROGBITS, SHT_STRTAB, SHT_SYMTAB, STT_FUNC,
    },
    format_human_report, AuditReport, Finding, GnuProperties, RelroReport, RodataCheck,
    StackSizesReport, SymbolAudit, SCHEMA_VERSION,
};
use serde_json::Value;

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "anneal-postlink-edges-{tag}-{}-{}",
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
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run_cli<I: IntoIterator<Item = S>, S: AsRef<OsStr>>(args: I) -> Output {
    Command::new(env!("CARGO_BIN_EXE_anneal-postlink")).args(args).output().unwrap()
}

fn cli_a(elf: &Path, obj: &Path, extra: &[&str]) -> Output {
    let mut args = vec!["--linked", elf.to_str().unwrap(), "-o", obj.to_str().unwrap()];
    args.extend_from_slice(extra);
    run_cli(args)
}

fn out_str(b: &[u8]) -> &str {
    std::str::from_utf8(b).unwrap()
}

fn add_str(buf: &mut Vec<u8>, s: &str) -> u32 {
    let off = buf.len() as u32;
    buf.extend_from_slice(s.as_bytes());
    buf.push(0);
    off
}

fn enc_symtab(syms: &[(&str, u16, u64, u64)]) -> (Vec<u8>, Vec<u8>) {
    let (mut strtab, mut symtab) = (vec![0u8], vec![0u8; 24]);
    for &(name, shndx, val, sz) in syms {
        symtab.extend_from_slice(&add_str(&mut strtab, name).to_le_bytes());
        symtab.extend_from_slice(&[(1 << 4) | (STT_FUNC & 0x0f), 0]);
        symtab.extend_from_slice(&shndx.to_le_bytes());
        symtab.extend_from_slice(&val.to_le_bytes());
        symtab.extend_from_slice(&sz.to_le_bytes());
    }
    (symtab, strtab)
}

fn enc_stack_sizes(va: u64, mut sz: u64) -> Vec<u8> {
    let mut out = va.to_le_bytes().to_vec();
    loop {
        let b = (sz & 0x7f) as u8 | if sz > 0x7f { 0x80 } else { 0 };
        out.push(b);
        sz >>= 7;
        if sz == 0 {
            return out;
        }
    }
}

type SecSpec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);

fn make_elf(
    e_type: u16,
    e_machine: u16,
    phdrs: &[(u32, u32, u64, u64, u64, u64)],
    mut secs: Vec<SecSpec>,
    text_off: Option<u64>,
) -> Vec<u8> {
    let (mut shstr, mut noffs) = (vec![0u8], vec![0u32]);
    for s in &secs {
        noffs.push(add_str(&mut shstr, s.0));
    }
    noffs.push(add_str(&mut shstr, ".shstrtab"));
    secs.push((".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 0, shstr));

    let phoff = if phdrs.is_empty() { 0u64 } else { 64u64 };
    let mut buf = vec![0u8; 64 + phdrs.len() * 56];
    let mut soffs = vec![0u64; secs.len()];
    if let Some(off) = text_off {
        let end = off as usize + secs[0].7.len();
        buf.resize(buf.len().max(end), 0);
        buf[off as usize..end].copy_from_slice(&secs[0].7);
        soffs[0] = off;
    }
    for (i, s) in secs.iter().enumerate() {
        if i == 0 && text_off.is_some() {
            continue;
        }
        buf.resize((buf.len() + 7) & !7, 0);
        soffs[i] = buf.len() as u64;
        buf.extend_from_slice(&s.7);
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    let p32 = |b: &mut Vec<u8>, xs: &[u32]| xs.iter().for_each(|x| b.extend(&x.to_le_bytes()));
    let p64 = |b: &mut Vec<u8>, xs: &[u64]| xs.iter().for_each(|x| b.extend(&x.to_le_bytes()));
    for (i, s) in secs.iter().enumerate() {
        p32(&mut buf, &[noffs[i + 1], s.1]);
        p64(&mut buf, &[s.2, s.3, soffs[i], s.7.len() as u64]);
        p32(&mut buf, &[s.4, s.5]);
        p64(&mut buf, &[8, s.6]);
    }
    for (i, &(pt, pf, off, va, sz, al)) in phdrs.iter().enumerate() {
        let p = 64 + i * 56;
        buf[p..p + 4].copy_from_slice(&pt.to_le_bytes());
        buf[p + 4..p + 8].copy_from_slice(&pf.to_le_bytes());
        for (k, q) in [off, va, va, sz, sz, al].iter().enumerate() {
            buf[p + 8 + k * 8..p + 16 + k * 8].copy_from_slice(&q.to_le_bytes());
        }
    }
    buf[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    buf[16..24].copy_from_slice(&[e_type as u8, 0, e_machine as u8, 0, 1, 0, 0, 0]);
    for (k, q) in [0x1000u64, phoff, shoff].iter().enumerate() {
        buf[24 + k * 8..32 + k * 8].copy_from_slice(&q.to_le_bytes());
    }
    let phent = if phdrs.is_empty() { 0u16 } else { 56u16 };
    let wds = [64u16, phent, phdrs.len() as u16, 64, (secs.len() + 1) as u16, secs.len() as u16];
    for (k, w) in wds.iter().enumerate() {
        buf[52 + k * 2..54 + k * 2].copy_from_slice(&w.to_le_bytes());
    }
    buf
}

fn enc_secs(va: u64, text: &[u8], sym: Vec<u8>, str_t: Vec<u8>) -> Vec<SecSpec> {
    vec![
        (".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, va, 0, 0, 0, text.to_vec()),
        (".symtab", SHT_SYMTAB, 0, 0, 3, 1, 24, sym),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, str_t),
    ]
}

fn make_pair(
    arch: u16,
    obj_text: &[u8],
    linked_text: &[u8],
    sym_name: &str,
    with_gnu_stack: bool,
    stack_sz: Option<u64>,
) -> (Vec<u8>, Vec<u8>) {
    let (o_sym, o_str) = enc_symtab(&[(sym_name, 1, 0, obj_text.len() as u64)]);
    let obj = make_elf(ET_REL, arch, &[], enc_secs(0, obj_text, o_sym, o_str), None);
    let (l_sym, l_str) = enc_symtab(&[(sym_name, 1, 0x1000, linked_text.len() as u64)]);
    let mut phdrs = vec![(PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, linked_text.len() as u64, 0x1000)];
    if with_gnu_stack {
        phdrs.push((PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 16));
    }
    let mut secs = enc_secs(0x1000, linked_text, l_sym, l_str);
    if let Some(sz) = stack_sz {
        secs.push((".stack_sizes", SHT_PROGBITS, 0, 0, 1, 0, 0, enc_stack_sizes(0x1000, sz)));
    }
    (obj, make_elf(ET_EXEC, arch, &phdrs, secs, Some(0x1000)))
}

#[test]
fn cli_help_flags_validation_and_io_errors() {
    let dir = Scratch::new("errs");
    let c = [0x31, 0xc0, 0xc3];
    let (obj_b, elf_b) = make_pair(EM_X86_64, &c, &c, "f", true, None);
    let (obj_p, elf_p) = (dir.write("a.o", &obj_b), dir.write("a.elf", &elf_b));
    let man_p = dir.write("m.json", br#"{"schema_version":1,"symbols":[{"name":"f"}]}"#);
    let bad_m = dir.write("bad.json", b"{nope");
    let (obj, elf) = (obj_p.to_str().unwrap(), elf_p.to_str().unwrap());
    let (man, bm, ds) = (man_p.to_str().unwrap(), bad_m.to_str().unwrap(), dir.0.to_str().unwrap());

    for flag in ["-h", "--help"] {
        let out = run_cli([flag]);
        assert!(out.status.success() && out.stderr.is_empty());
        assert!(out_str(&out.stdout).contains("usage: anneal-postlink"));
    }

    let msb = "--max-stack-bytes";
    let dup_m = run_cli(["--linked", elf, "-o", obj, "-s", "f", msb, "1", msb, "2"]);
    assert!(dup_m.status.code() == Some(1) && out_str(&dup_m.stderr).contains("duplicate"));

    for (args, needle) in [
        (&["--linked"][..], "missing value for --linked"),
        (&["--object"], "missing value for --object"),
        (&["-o"], "missing value for --object"),
        (&["--manifest"], "missing value for --manifest"),
        (&["-m"], "missing value for --manifest"),
        (&["--symbol"], "missing value for --symbol"),
        (&["-s"], "missing value for --symbol"),
        (&["--max-stack-bytes"], "missing value for --max-stack-bytes"),
        (&["--max-stack-bytes", "abc"], "invalid integer for --max-stack-bytes"),
        (&["--max-stack-bytes", "-1"], "invalid integer for --max-stack-bytes"),
        (&["--max-stack-bytes", "999999999999999999999"], "invalid integer"),
        (&["--bogus"], "unexpected argument `--bogus`"),
        (&["extra.o"], "unexpected argument `extra.o`"),
        (&["-o", obj, "-s", "f"], "missing required --linked ELF"),
        (&["--linked", elf, "-s", "f"], "at least one --object"),
        (&["--linked", elf, "-o", obj, "-m", man, "-s", "f"], "not both"),
        (&["--linked", elf, "-o", obj], "at least one --symbol"),
        (&["--linked", elf, "--linked", elf, "-o", obj, "-s", "f"], "duplicate `--linked`"),
        (&["--linked", elf, "-o", obj, "-m", man, "-m", man], "duplicate `--manifest`"),
        (&[elf, "-o", obj], "unexpected argument"),
        (&["--linked", elf, "-o", obj, "-m", "/nonexistent/m.json"], "cannot read manifest"),
        (&["--linked", elf, "-o", obj, "-m", ds], "cannot read manifest"),
        (&["--linked", elf, "-o", obj, "-m", bm], "invalid manifest"),
        (&["--linked", "/nonexistent/a.elf", "-o", obj, "-s", "f"], "anneal-postlink: error:"),
        (&["--linked", ds, "-o", obj, "-s", "f"], "anneal-postlink: error:"),
        (&["--linked", elf, "-o", "/nonexistent/a.o", "-s", "f"], "anneal-postlink: error:"),
        (&["--linked", elf, "-o", ds, "-s", "f"], "anneal-postlink: error:"),
    ] {
        let out = run_cli(args);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {}", out_str(&out.stderr));
        assert!(out_str(&out.stderr).contains(needle), "{args:?}: {}", out_str(&out.stderr));
    }
}

#[test]
fn cli_e2e_elf64_symbol_manifest_multi_obj_and_tamper_edges() {
    let dir = Scratch::new("e2e");
    let (code_foo, code_bar) = ([0x31, 0xc0, 0x90, 0xc3], [0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]);
    let (obj1_b, _) = make_pair(EM_X86_64, &code_foo, &code_foo, "foo", true, None);
    let (obj2_b, _) = make_pair(EM_X86_64, &code_bar, &code_bar, "bar", true, None);
    let (l_sym, l_str) = enc_symtab(&[("foo", 1, 0x1000, 4), ("bar", 1, 0x1004, 6)]);
    let both_text = [code_foo.as_slice(), code_bar.as_slice()].concat();
    let elf_both = make_elf(
        ET_EXEC,
        EM_X86_64,
        &[
            (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, both_text.len() as u64, 0x1000),
            (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 16),
        ],
        enc_secs(0x1000, &both_text, l_sym, l_str),
        Some(0x1000),
    );
    let (o1, o2, eb) =
        (dir.write("o1.o", &obj1_b), dir.write("o2.o", &obj2_b), dir.write("b.elf", &elf_both));
    let man =
        dir.write("m.json", br#"{"schema_version":1,"symbols":[{"name":"foo"},{"name":"bar"}]}"#);

    let pass_h = cli_a(&eb, &o1, &["-o", o2.to_str().unwrap(), "-s", "foo", "-s", "bar"]);
    assert!(pass_h.status.success() && pass_h.stderr.is_empty(), "{}", out_str(&pass_h.stderr));
    let hs = out_str(&pass_h.stdout);
    assert!(hs.contains("anneal-postlink: PASS (x86-64, Exec)"));
    assert!(hs.contains("symbol `foo`") && hs.contains("symbol `bar`") && hs.contains("status=OK"));

    let pass_j =
        cli_a(&eb, &o1, &["-o", o2.to_str().unwrap(), "-m", man.to_str().unwrap(), "--json"]);
    assert!(pass_j.status.success() && pass_j.stderr.is_empty());
    let jv: Value = serde_json::from_str(out_str(&pass_j.stdout)).unwrap();
    assert_eq!(jv["schema_version"], SCHEMA_VERSION);
    assert_eq!(jv["verdict"], "PASS");
    assert_eq!(jv["symbols"].as_array().unwrap().len(), 2);
    assert!(jv["findings"].as_array().unwrap().is_empty());

    // Tampered `.text` byte fails audit with exit 2.
    let (_, elf_tamper) =
        make_pair(EM_X86_64, &code_foo, &[0x90, 0xc0, 0x90, 0xc3], "foo", true, None);
    let et = dir.write("tamper.elf", &elf_tamper);
    let fail_t = cli_a(&et, &o1, &["-s", "foo", "--json"]);
    assert_eq!(fail_t.status.code(), Some(2));
    assert_eq!(serde_json::from_str::<Value>(out_str(&fail_t.stdout)).unwrap()["verdict"], "FAIL");

    // Syscall opcode exits 2 under `--symbol`, passes with `allow_syscalls`.
    let (obj_sys, elf_sys) =
        make_pair(EM_X86_64, &[0x0f, 0x05, 0xc3], &[0x0f, 0x05, 0xc3], "sysfn", true, None);
    let (osys, esys) = (dir.write("sys.o", &obj_sys), dir.write("sys.elf", &elf_sys));
    let msys = dir.write(
        "msys.json",
        br#"{"schema_version":1,"symbols":[{"name":"sysfn","allow_syscalls":true}]}"#,
    );
    assert_eq!(cli_a(&esys, &osys, &["-s", "sysfn"]).status.code(), Some(2));
    assert!(cli_a(&esys, &osys, &["-m", msys.to_str().unwrap()]).status.success());
}

#[test]
fn cli_hardening_flags_and_format_human_report_edges() {
    let dir = Scratch::new("hard");
    let x = [0x31, 0xc0, 0xc3];
    let a = [0xc0, 0x03, 0x5f, 0xd6];
    let (ox, lx_ns) = make_pair(EM_X86_64, &x, &x, "f", false, None);
    let (oxs, lxs) = make_pair(EM_X86_64, &x, &x, "f", true, Some(32));
    let (oa, la) = make_pair(EM_AARCH64, &a, &a, "f", true, None);
    let (px, pxns) = (dir.write("x.o", &ox), dir.write("x_ns.elf", &lx_ns));
    let (pxs, plxs) = (dir.write("xs.o", &oxs), dir.write("xs.elf", &lxs));
    let (pa, pla) = (dir.write("a.o", &oa), dir.write("a.elf", &la));

    // Missing PT_GNU_STACK fails (exit 2) by default, passes with flag.
    let no_gs = cli_a(&pxns, &px, &["-s", "f"]);
    assert_eq!(no_gs.status.code(), Some(2));
    assert!(out_str(&no_gs.stdout).contains("PT_GNU_STACK=FAIL"));
    assert!(cli_a(&pxns, &px, &["-s", "f", "--allow-missing-gnu-stack"]).status.success());

    // Per-flag `--require-*` checks and exact `--max-stack-bytes 32` boundary.
    assert!(cli_a(&plxs, &pxs, &["-s", "f"]).status.success());
    let aa_ok = cli_a(&pla, &pa, &["-s", "f"]);
    assert!(aa_ok.status.success() && out_str(&aa_ok.stdout).contains("(aarch64, Exec)"));
    for (elf, obj, flag, exp) in [
        (&plxs, &pxs, "--require-relro", "RELRO_MISSING"),
        (&plxs, &pxs, "--require-cet-ibt", "CET_IBT_MISSING"),
        (&pla, &pa, "--require-bti", "AARCH64_BTI_MISSING"),
        (&pla, &pa, "--require-pac", "AARCH64_PAC_MISSING"),
    ] {
        let out = cli_a(elf, obj, &["-s", "f", flag, "--json"]);
        assert_eq!(out.status.code(), Some(2));
        let jv: Value = serde_json::from_str(out_str(&out.stdout)).unwrap();
        let codes: Vec<_> =
            jv["findings"].as_array().unwrap().iter().map(|f| f["code"].as_str()).collect();
        assert_eq!(codes, [Some(exp)], "{flag}: {codes:?}");
    }
    assert!(cli_a(&plxs, &pxs, &["-s", "f", "--max-stack-bytes", "32"]).status.success());
    assert_eq!(cli_a(&plxs, &pxs, &["-s", "f", "--max-stack-bytes", "16"]).status.code(), Some(2));

    let rep = AuditReport {
        schema_version: SCHEMA_VERSION,
        verdict: "FAIL".into(),
        arch: Arch::AArch64,
        elf_type: ElfType::Dyn,
        wx_ok: false,
        gnu_stack_ok: true,
        relro: RelroReport { present: true, ..Default::default() },
        gnu_properties: GnuProperties {
            present: true,
            pt_gnu_property_present: true,
            aarch64_bti: true,
            ..Default::default()
        },
        stack_sizes: StackSizesReport {
            present: true,
            entry_count: 1,
            max_image_stack_bytes: Some(48),
            max_verified_stack_bytes: Some(32),
            ..Default::default()
        },
        symbols: vec![SymbolAudit {
            name: "g".into(),
            object: "a.o".into(),
            linked_va: None,
            size: 0,
            relocations_checked: 0,
            ok: false,
        }],
        rodata_checks: vec![RodataCheck {
            symbol: "g".into(),
            target: "k".into(),
            linked_va: 0x2000,
            len: 4,
            sha256: "0123456789abcdef0123456789abcdef".into(),
            ok: true,
        }],
        findings: vec![
            Finding { code: "WX".into(), symbol: None, message: "bad wx".into() },
            Finding { code: "MISSING".into(), symbol: Some("g".into()), message: "missing".into() },
        ],
    };
    let h = format_human_report(&rep);
    for needle in "gnu.property (phdr=true):|stack_sizes: entries=1|va=none|\
rodata `g` -> `k`: va=0x2000 len=4 sha256=0123456789abcdef status=OK|\
FINDING [WX]: bad wx|FINDING [MISSING] (g): missing"
        .split('|')
    {
        assert!(h.contains(needle), "missing {needle:?} in {h}");
    }
}
