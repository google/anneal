// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge coverage for `anneal_postlink`: Fat-LTO section rejection,
//! `DynamicInfo::loader_write_ranges`, x86-64 PLT stub / `BIND_NOW` checks,
//! AArch64 thunk/veneer detection, `audit_wx` bounds, and CLI validation.

#![forbid(unsafe_code)]

use std::process::Command;

use anneal_postlink::{
    audit_elf,
    elf::{
        Elf64, EM_AARCH64, EM_X86_64, ET_DYN, ET_REL, PF_R, PF_W, PF_X, PT_DYNAMIC, PT_GNU_STACK,
        PT_LOAD, R_AARCH64_CALL26, R_X86_64_GLOB_DAT, R_X86_64_JUMP_SLOT, R_X86_64_PLT32,
        SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_DYNSYM, SHT_LLVM_LTO, SHT_PROGBITS, SHT_RELA,
        SHT_STRTAB, SHT_SYMTAB, STB_LOCAL, STT_FUNC,
    },
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const STB_G: u8 = 1;
macro_rules! dt { ($($n:ident = $v:expr),* $(,)?) => { $(const $n: i64 = $v;)* }; }
dt!(
    DT_PLTRELSZ = 2,
    DT_PLTGOT = 3,
    DT_STRTAB = 5,
    DT_SYMTAB = 6,
    DT_RELA = 7,
    DT_RELASZ = 8,
    DT_RELAENT = 9,
    DT_STRSZ = 10,
    DT_SYMENT = 11,
    DT_PLTREL = 20,
    DT_JMPREL = 23,
    DT_BIND_NOW = 24,
    DT_TLSDESC_GOT = 0x6fff_fef7,
);

type Sym = (&'static str, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);

fn ph(t: u32, f: u32, off: u64, va: u64, fsz: u64, msz: u64, al: u64) -> Phdr {
    (t, f, off, va, fsz, msz, al)
}
fn sec(n: &'static str, ty: u32, fl: u64, va: u64, lk: u32, es: u64, d: Vec<u8>) -> Sec {
    (n, ty, fl, va, lk, u32::from(lk > 0), es, d)
}
fn p32(o: &mut Vec<u8>, ws: &[u32]) {
    ws.iter().for_each(|w| o.extend_from_slice(&w.to_le_bytes()));
}
fn p64(o: &mut Vec<u8>, ws: &[u64]) {
    ws.iter().for_each(|w| o.extend_from_slice(&w.to_le_bytes()));
}

fn symtab(syms: &[Sym]) -> [Vec<u8>; 2] {
    let (mut strs, mut out) = (vec![0u8], vec![0u8; 24]);
    for &(name, bind, ty, sh, val, sz) in syms {
        let off = (!name.is_empty()).then(|| {
            let p = strs.len() as u32;
            strs.extend_from_slice(name.as_bytes());
            strs.push(0);
            p
        });
        p32(&mut out, &[off.unwrap_or(0)]);
        out.extend_from_slice(&[(bind << 4) | (ty & 0xf), 0]);
        out.extend_from_slice(&sh.to_le_bytes());
        p64(&mut out, &[val, sz]);
    }
    [out, strs]
}

fn rela(rows: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let mut o = Vec::with_capacity(rows.len() * 24);
    for &(off, s, t, a) in rows {
        p64(&mut o, &[off, (u64::from(s) << 32) | u64::from(t), a as u64]);
    }
    o
}

fn dyn_b(pairs: &[(i64, u64)]) -> Vec<u8> {
    let mut o = Vec::with_capacity((pairs.len() + 1) * 16);
    for &(t, v) in pairs {
        p64(&mut o, &[t as u64, v]);
    }
    p64(&mut o, &[0, 0]);
    o
}

fn build(e: (u16, u16), p: &[Phdr], tx: Vec<u8>, sm: &[Sym], ex: Vec<Sec>) -> Vec<u8> {
    let tva = p.first().map_or(0, |q| q.3);
    let [sb, st] = symtab(sm);
    let si = 1 + sm.iter().take_while(|s| s.1 == STB_LOCAL).count() as u32;
    let mut secs = vec![
        sec(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, tva, 0, 0, tx),
        (".symtab", SHT_SYMTAB, 0, 0, 3, si, 24, sb),
        sec(".strtab", SHT_STRTAB, 0, 0, 0, 0, st),
    ];
    secs.extend(ex);
    let (mut ss, mut noffs) = (vec![0u8], Vec::with_capacity(secs.len() + 1));
    for s in &secs {
        noffs.push(ss.len() as u32);
        ss.extend_from_slice(s.0.as_bytes());
        ss.push(0);
    }
    noffs.push(ss.len() as u32);
    ss.extend_from_slice(b".shstrtab\0");
    secs.push(sec(".shstrtab", SHT_STRTAB, 0, 0, 0, 0, ss));
    let mut buf = vec![0u8; 64];
    for &(pt, pf, off, va, fsz, msz, al) in p {
        p32(&mut buf, &[pt, pf]);
        p64(&mut buf, &[off, va, va, fsz, msz, al]);
    }
    let mut offs = vec![0u64; secs.len()];
    for (i, s) in secs.iter().enumerate() {
        if !p.is_empty() && s.3 != 0 {
            let off = s.3 as usize;
            buf.resize(buf.len().max(off + s.7.len()), 0);
            buf[off..off + s.7.len()].copy_from_slice(&s.7);
            offs[i] = s.3;
        } else {
            buf.resize((buf.len() + 7) & !7, 0);
            offs[i] = buf.len() as u64;
            buf.extend_from_slice(&s.7);
        }
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        p32(&mut buf, &[noffs[i], s.1]);
        p64(&mut buf, &[s.2, s.3, offs[i], s.7.len() as u64]);
        p32(&mut buf, &[s.4, s.5]);
        p64(&mut buf, &[8, s.6]);
    }
    let (pe, po) = if p.is_empty() { (0u32, 0u64) } else { (56, 64) };
    let (n, mut hdr) =
        (secs.len() as u32, vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    p32(&mut hdr, &[u32::from(e.0) | (u32::from(e.1) << 16), 1]);
    p64(&mut hdr, &[0x1_0000, po, shoff]);
    p32(&mut hdr, &[0, 64 | (pe << 16), (p.len() as u32) | (64 << 16), (n + 1) | (n << 16)]);
    buf[..64].copy_from_slice(&hdr);
    buf
}

fn run_a(linked: &[u8], obj: &[u8], n: &str) -> AuditReport {
    let m = Manifest {
        schema_version: SCHEMA_VERSION,
        symbols: vec![ManifestSymbol { name: n.into(), object: None, allow_syscalls: false }],
    };
    let ins = [ObjectInput { label: "a.o".into(), bytes: obj }];
    audit_elf(linked, &ins, &m, &AuditConfig::default()).expect("audit_elf")
}

fn chk(r: &AuditReport, code: &str, needle: &str) {
    let hit = r.findings.iter().any(|f| f.code == code && f.message.contains(needle));
    assert!(!r.passed() && hit, "missing {code} ({needle}) in {:?}", r.findings);
}

#[test]
fn fat_lto_sections_rejected_across_all_llvm_and_gnu_patterns() {
    let code = vec![0xc3u8];
    let va = 0x1_0000u64;
    let phs = [
        ph(PT_LOAD, PF_R | PF_X, va, va, 0x100, 0x100, 0x1000),
        ph(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let linked = build(
        (ET_DYN, EM_X86_64),
        &phs,
        code.clone(),
        &[("foo", STB_G, STT_FUNC, 1, va, 1)],
        vec![],
    );
    let sym = [("foo", STB_G, STT_FUNC, 1, 0, 1)];
    assert!(run_a(&linked, &build((ET_REL, EM_X86_64), &[], code.clone(), &sym, vec![]), "foo")
        .passed());

    for (sec_name, sec_ty) in [
        (".custom_lto_type", SHT_LLVM_LTO),
        (".llvm.lto", SHT_PROGBITS),
        (".llvm.lto.thin", SHT_PROGBITS),
        (".gnu.lto_.inline", SHT_PROGBITS),
        (".gnu.debuglto_.sym", SHT_PROGBITS),
        (".llvmbc", SHT_PROGBITS),
        (".llvmcmd", SHT_PROGBITS),
    ] {
        let obj = build(
            (ET_REL, EM_X86_64),
            &[],
            code.clone(),
            &sym,
            vec![sec(sec_name, sec_ty, 0, 0, 0, 0, vec![1, 2, 3, 4])],
        );
        chk(&run_a(&linked, &obj, "foo"), "FAT_LTO_OBJECT", sec_name);
    }
}

#[test]
fn x86_plt_stub_loader_write_ranges_and_aarch64_thunk_guards() {
    let (va_rx, va_rw) = (0x1_0000u64, 0x2_0000u64);
    let (plt_va, dynsym_va, dynstr_va, rel_va, dyn_va) =
        (0x1_0100u64, 0x1_0200, 0x1_0300, 0x1_0400, 0x1_0500);
    let pltgot = va_rw;
    let [dsym, dstr] = symtab(&[("ext", STB_G, STT_FUNC, 0, 0, 0)]);

    let make_linked = |slot_va: u64, rel_ty: u32, bind_now: bool, extra_dyn: &[(i64, u64)]| {
        let stub_disp = (slot_va as i64 - (plt_va + 11) as i64) as i32;
        let mut plt_bytes = vec![0xf3, 0x0f, 0x1e, 0xfa, 0xf2, 0xff, 0x25];
        plt_bytes.extend_from_slice(&stub_disp.to_le_bytes());
        let call_disp = (plt_va as i64 - (va_rx + 5) as i64) as i32;
        let mut lcode = vec![0xe8];
        lcode.extend_from_slice(&call_disp.to_le_bytes());
        lcode.push(0xc3);

        let rbytes = rela(&[(slot_va, 1, rel_ty, 0)]);
        let mut dp = vec![
            (DT_STRTAB, dynstr_va),
            (DT_STRSZ, dstr.len() as u64),
            (DT_SYMTAB, dynsym_va),
            (DT_SYMENT, 24),
            (DT_PLTGOT, pltgot),
        ];
        if rel_ty == R_X86_64_JUMP_SLOT {
            dp.extend([(DT_JMPREL, rel_va), (DT_PLTRELSZ, 24), (DT_PLTREL, 7)]);
        } else {
            dp.extend([(DT_RELA, rel_va), (DT_RELASZ, 24), (DT_RELAENT, 24)]);
        }
        if bind_now {
            dp.push((DT_BIND_NOW, 0));
        }
        dp.extend_from_slice(extra_dyn);
        let dbytes = dyn_b(&dp);
        let dlen = dbytes.len() as u64;
        let phs = [
            ph(PT_LOAD, PF_R | PF_X, va_rx, va_rx, 0x600, 0x600, 0x1000),
            ph(PT_LOAD, PF_R | PF_W, va_rw, va_rw, 0x100, 0x100, 0x1000),
            ph(PT_DYNAMIC, PF_R | PF_W, dyn_va, dyn_va, dlen, dlen, 8),
            ph(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
        ];
        build(
            (ET_DYN, EM_X86_64),
            &phs,
            lcode,
            &[("foo", STB_G, STT_FUNC, 1, va_rx, 6)],
            vec![
                sec(".plt.sec", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, plt_va, 0, 0, plt_bytes),
                (".dynsym", SHT_DYNSYM, SHF_ALLOC, dynsym_va, 6, 1, 24, dsym.clone()),
                sec(".dynstr", SHT_STRTAB, SHF_ALLOC, dynstr_va, 0, 0, dstr.clone()),
                sec(".rela.dyn", SHT_RELA, SHF_ALLOC, rel_va, 5, 24, rbytes),
                sec(".dynamic", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, dyn_va, 6, 16, dbytes),
                sec(".got.plt", SHT_PROGBITS, SHF_ALLOC | SHF_WRITE, pltgot, 0, 0, vec![0; 32]),
            ],
        )
    };

    let obj = build(
        (ET_REL, EM_X86_64),
        &[],
        vec![0xe8, 0, 0, 0, 0, 0xc3],
        &[("foo", STB_G, STT_FUNC, 1, 0, 6), ("ext", STB_G, STT_FUNC, 0, 0, 0)],
        vec![sec(".rela.text", SHT_RELA, 0, 0, 2, 24, rela(&[(1, 2, R_X86_64_PLT32, -4)]))],
    );

    // Valid PLT stub + GLOB_DAT + DT_TLSDESC_GOT outside slot checks ranges.
    let valid_glob =
        make_linked(pltgot + 24, R_X86_64_GLOB_DAT, false, &[(DT_TLSDESC_GOT, va_rw + 48)]);
    let parsed = Elf64::parse(&valid_glob).unwrap();
    let di = parsed.parse_dynamic_info().unwrap();
    assert_eq!(
        di.loader_write_ranges(),
        vec![(pltgot, pltgot + 24, "DT_PLTGOT[0..3]"), (va_rw + 48, va_rw + 56, "DT_TLSDESC_GOT")]
    );
    assert!(run_a(&valid_glob, &obj, "foo").passed());

    // PLT slot inside `DT_PLTGOT[0..3]` fails closed.
    let in_hdr = make_linked(pltgot + 16, R_X86_64_GLOB_DAT, false, &[]);
    chk(&run_a(&in_hdr, &obj, "foo"), "X86_DISP32_MISMATCH", "PLT stub");

    // Lazy `R_X86_64_JUMP_SLOT` requires `DT_BIND_NOW`.
    chk(
        &run_a(&make_linked(pltgot + 24, R_X86_64_JUMP_SLOT, false, &[]), &obj, "foo"),
        "X86_DISP32_MISMATCH",
        "BIND_NOW",
    );
    assert!(run_a(&make_linked(pltgot + 24, R_X86_64_JUMP_SLOT, true, &[]), &obj, "foo").passed());

    // AArch64 branch to a thunk symbol triggers `AARCH64_THUNK_INDIRECTION`.
    let (a_va, thunk_va, callee_va) = (0x1_0000u64, 0x1_0008, 0x1_0020);
    let bl_off = ((thunk_va as i64 - a_va as i64) >> 2) as u32 & 0x03ff_ffff;
    let mut a_code = Vec::new();
    p32(&mut a_code, &[0x9400_0000 | bl_off, 0xd65f_03c0, 0xd65f_03c0]);
    p32(&mut a_code, &[0xd503_201f; 6]);
    let a_phs = [
        ph(PT_LOAD, PF_R | PF_X, a_va, a_va, 0x100, 0x100, 0x10000),
        ph(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let a_lnk = build(
        (ET_DYN, EM_AARCH64),
        &a_phs,
        a_code,
        &[
            ("foo", STB_G, STT_FUNC, 1, a_va, 8),
            ("__AArch64AbsLongThunk_callee", STB_G, STT_FUNC, 1, thunk_va, 4),
            ("callee", STB_G, STT_FUNC, 1, callee_va, 4),
        ],
        vec![],
    );
    let mut o_code = Vec::new();
    p32(&mut o_code, &[0x9400_0000, 0xd65f_03c0]);
    let a_obj = build(
        (ET_REL, EM_AARCH64),
        &[],
        o_code,
        &[("foo", STB_G, STT_FUNC, 1, 0, 8), ("callee", STB_G, STT_FUNC, 0, 0, 0)],
        vec![sec(".rela.text", SHT_RELA, 0, 0, 2, 24, rela(&[(0, 2, R_AARCH64_CALL26, 0)]))],
    );
    chk(&run_a(&a_lnk, &a_obj, "foo"), "AARCH64_THUNK_INDIRECTION", "veneer/thunk indirection");
}

#[test]
fn wx_and_load_segment_bounds_alignment_validation() {
    let code = vec![0xc3u8];
    let va = 0x1_0000u64;
    let obj =
        build((ET_REL, EM_X86_64), &[], code.clone(), &[("foo", STB_G, STT_FUNC, 1, 0, 1)], vec![]);
    let stk = ph(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16);

    for (bad_load, sym_va, exp_code, needle) in [
        (
            ph(PT_LOAD, PF_R | PF_W | PF_X, va, va, 0x100, 0x100, 0x1000),
            va,
            "WX_VIOLATION",
            "PF_W and PF_X",
        ),
        (
            ph(PT_LOAD, PF_R | PF_X, va, va, 0x100, 0x100, 0x3000),
            va,
            "LOAD_SEGMENT_INVALID",
            "power of two",
        ),
        (
            ph(PT_LOAD, PF_R | PF_X, va, va, 0x200, 0x100, 0x1000),
            va,
            "LOAD_SEGMENT_INVALID",
            "file or memory bounds",
        ),
        // `build` places `.text` at `p_vaddr`; match symbol VA on skew case.
        (
            ph(PT_LOAD, PF_R | PF_X, va, va + 4, 0x100, 0x100, 0x1000),
            va + 4,
            "LOAD_SEGMENT_INVALID",
            "p_vaddr",
        ),
    ] {
        let syms = [("foo", STB_G, STT_FUNC, 1, sym_va, 1)];
        let lnk = build((ET_DYN, EM_X86_64), &[bad_load, stk], code.clone(), &syms, vec![]);
        chk(&run_a(&lnk, &obj, "foo"), exp_code, needle);
    }
}

#[test]
fn cli_binary_help_and_fail_closed_arg_validation() {
    let bin = env!("CARGO_BIN_EXE_anneal-postlink");
    for help_flag in ["-h", "--help"] {
        let out = Command::new(bin).arg(help_flag).output().unwrap();
        assert!(out.status.success(), "{help_flag}: {out:?}");
        assert!(String::from_utf8_lossy(&out.stdout).contains("--linked"), "{out:?}");
    }
    for (cmdline, needle) in [
        ("--linked a --linked b -o o -s f", "duplicate `--linked`"),
        ("--linked a -o o -m m1 -m m2", "duplicate `--manifest`"),
        (
            "--linked a -o o -s f --max-stack-bytes 8 --max-stack-bytes 16",
            "duplicate `--max-stack-bytes`",
        ),
        ("--linked a -o o -m m -s f", "not both"),
        ("--linked a -o o", "pass --manifest or at least one --symbol"),
        ("--linked a -s f", "at least one --object"),
        ("--linked a -o o -s f --max-stack-bytes abc", "invalid integer"),
        ("--unknown-flag", "unexpected argument"),
        ("--linked", "missing value for --linked"),
    ] {
        let out = Command::new(bin).args(cmdline.split_whitespace()).output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{cmdline}: {out:?}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(needle), "expected {needle:?} for {cmdline}, got: {err}");
    }
}
