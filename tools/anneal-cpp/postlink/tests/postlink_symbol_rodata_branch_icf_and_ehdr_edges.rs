// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `align_up_page`, symbol ICF bounds, `SymbolAudit::ok`,
//! AArch64 direct branch/thunk checks, `resolve_direct_symbol_va`, named
//! `.rodata` ICF/slice checks, syscall patch-mask skipping,
//! `Symbol::is_defined`, `Elf64::parse` headers, and CLI `--json` vs human.

#![forbid(unsafe_code)]

use std::{
    fs::{self, DirBuilder},
    os::unix::fs::DirBuilderExt,
    path::PathBuf,
    process::{self, Command},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_postlink::{
    audit_elf,
    elf::{
        Elf64, EM_AARCH64, EM_X86_64, ET_EXEC, ET_REL, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
        R_AARCH64_CALL26, R_X86_64_PC32, R_X86_64_PLT32, SHF_ALLOC, SHF_EXECINSTR, SHN_LORESERVE,
        SHT_DYNSYM, SHT_PROGBITS, SHT_RELA, SHT_STRTAB, SHT_SYMTAB, STB_LOCAL, STT_FUNC,
        STT_NOTYPE, STV_HIDDEN,
    },
    AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput, SCHEMA_VERSION,
};

const STT_OBJECT: u8 = 1;
static NEXT_NONCE: AtomicU64 = AtomicU64::new(0);

// Secure RAII temp dir using 0700 mode, PID, and atomic nonce.
struct TempDir(PathBuf);
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn tempdir() -> TempDir {
    let n = NEXT_NONCE.fetch_add(1, Ordering::Relaxed);
    let p = std::env::temp_dir().join(format!("ap-w18-{}-{n}", process::id()));
    let _ = fs::remove_dir_all(&p);
    DirBuilder::new().mode(0o700).create(&p).expect("0700 tempdir");
    TempDir(p)
}

// Tuple helpers: Sym (name, info, other, shndx, value, size), Sec (name, type,
// flags, addr, off, link, info, entsize, data), Phdr, and RelaEnt.
type Sym = (&'static str, u8, u8, u16, u64, u64);
type Sec = (&'static str, u32, u64, u64, usize, u32, u32, u64, Vec<u8>);
type Phdr = (u32, u32, u64, u64, u64, u64, u64);
type RelaEnt = (u64, u32, u32, i64);

fn sg(n: &'static str, ty: u8, sh: u16, val: u64, sz: u64) -> Sym {
    (n, (1 << 4) | ty, 0, sh, val, sz)
}

macro_rules! le {
    ($b:expr, $s:expr) => {
        $s.iter().for_each(|w| $b.extend_from_slice(&w.to_le_bytes()))
    };
}
fn push_str(s: &mut Vec<u8>, name: &str) -> u32 {
    if name.is_empty() {
        return 0;
    }
    let o = s.len() as u32;
    s.extend_from_slice(name.as_bytes());
    s.push(0);
    o
}
fn enc_syms(syms: &[Sym], with_null: bool) -> (Vec<u8>, Vec<u8>) {
    let (mut strs, mut out) = (vec![0u8], if with_null { vec![0u8; 24] } else { Vec::new() });
    for &(n, inf, vis, sh, val, sz) in syms {
        let w = u32::from(inf) | (u32::from(vis) << 8) | (u32::from(sh) << 16);
        le!(&mut out, &[push_str(&mut strs, n), w]);
        le!(&mut out, &[val, sz]);
    }
    (out, strs)
}

fn build_elf(et: u16, arch: u16, phs: &[Phdr], mut secs: Vec<Sec>) -> Vec<u8> {
    let (mut shstr, mut noffs) = (vec![0u8], vec![0u32]);
    secs.iter().for_each(|s| noffs.push(push_str(&mut shstr, s.0)));
    noffs.push(push_str(&mut shstr, ".shstrtab"));
    secs.push((".shstrtab", SHT_STRTAB, 0, 0, 0, 0, 0, 0, shstr));
    let mut buf = vec![0u8; 64 + phs.len() * 56];
    let mut offs = vec![0u64; secs.len()];
    for (i, s) in secs.iter().enumerate() {
        let off = if s.4 > 0 { s.4 } else { (buf.len() + 7) & !7 };
        offs[i] = off as u64;
        buf.resize((off + s.8.len()).max(buf.len()), 0);
        buf[off..off + s.8.len()].copy_from_slice(&s.8);
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        le!(&mut buf, &[noffs[i + 1], s.1]);
        le!(&mut buf, &[s.2, s.3, offs[i], s.8.len() as u64]);
        le!(&mut buf, &[s.5, s.6]);
        le!(&mut buf, &[8, s.7]);
    }
    for (i, &(ty, fl, off, va, fsz, msz, al)) in phs.iter().enumerate() {
        let mut r = Vec::with_capacity(56);
        le!(&mut r, &[ty, fl]);
        le!(&mut r, &[off, va, va, fsz, msz, al]);
        buf[64 + i * 56..64 + (i + 1) * 56].copy_from_slice(&r);
    }
    let (phoff, phent) = if phs.is_empty() { (0u64, 0) } else { (64, 56) };
    let (shn, shstr_i) = ((secs.len() + 1) as u16, secs.len() as u16);
    let mut h = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    le!(&mut h, &[et, arch, 1, 0]);
    le!(&mut h, &[0x1000u64, phoff, shoff]);
    le!(&mut h, &[0u16, 0, 64, phent, phs.len() as u16, 64, shn, shstr_i]);
    buf[0..64].copy_from_slice(&h);
    buf
}

fn make_obj(arch: u16, t: &[u8], ro: &[u8], syms: &[Sym], relas: &[RelaEnt]) -> Vec<u8> {
    let (sym_b, str_b) = enc_syms(syms, true);
    let mut rb = Vec::with_capacity(relas.len() * 24);
    for &(off, sym, rt, add) in relas {
        le!(&mut rb, &[off, (u64::from(sym) << 32) | u64::from(rt), add as u64]);
    }
    let loc = 1 + syms.iter().position(|s| (s.1 >> 4) != STB_LOCAL).unwrap_or(syms.len()) as u32;
    let secs = vec![
        (".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0, 0, 0, 0, 0, t.to_vec()),
        (".rodata", SHT_PROGBITS, SHF_ALLOC, 0, 0, 0, 0, 0, ro.to_vec()),
        (".symtab", SHT_SYMTAB, 0, 0, 0, 4, loc, 24, sym_b),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, 0, str_b),
        (".rela.text", SHT_RELA, 0, 0, 0, 3, 1, 24, rb),
    ];
    build_elf(ET_REL, arch, &[], secs)
}

fn obj64(t: &[u8], ro: &[u8], syms: &[Sym], relas: &[RelaEnt]) -> Vec<u8> {
    make_obj(EM_X86_64, t, ro, syms, relas)
}

fn lnk(t: &[u8], ro: &[u8], phs: &[Phdr], ls: &[Sym], ds: &[Sym]) -> Vec<u8> {
    let ((ls_b, lstr_b), (ds_b, dstr_b)) = (enc_syms(ls, true), enc_syms(ds, false));
    let mut secs = vec![
        (".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0x1000, 0x1000, 0, 0, 0, t.to_vec()),
        (".rodata", SHT_PROGBITS, SHF_ALLOC, 0x2000, 0x2000, 0, 0, 0, ro.to_vec()),
        (".symtab", SHT_SYMTAB, 0, 0, 0, 4, 1, 24, ls_b),
        (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, 0, lstr_b),
    ];
    if !ds.is_empty() {
        secs.extend([
            (".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2200, 0, 6, 1, 24, ds_b),
            (".dynstr", SHT_STRTAB, 0, 0, 0, 0, 0, 0, dstr_b),
        ]);
    }
    build_elf(ET_EXEC, EM_X86_64, phs, secs)
}

fn phs(t_len: usize, rx_memsz: u64, ro_flags: u32) -> Vec<Phdr> {
    vec![
        (PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, t_len as u64, rx_memsz, 0x1000),
        (PT_LOAD, ro_flags, 0x2000, 0x2000, 8, 8, 0x1000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ]
}

fn audit(linked: &[u8], obj: &[u8]) -> AuditReport {
    let syms = vec![ManifestSymbol { name: "foo".to_owned(), object: None, allow_syscalls: false }];
    let man = Manifest { schema_version: SCHEMA_VERSION, symbols: syms };
    let inp = [ObjectInput { label: "a.o".to_owned(), bytes: obj }];
    audit_elf(linked, &inp, &man, &AuditConfig::default()).unwrap()
}
fn pass(linked: &[u8], obj: &[u8]) -> AuditReport {
    let rep = audit(linked, obj);
    assert!(rep.passed() && rep.symbols[0].ok, "unexpected findings: {:#?}", rep.findings);
    rep
}
fn fail(linked: &[u8], obj: &[u8], code: &str, needle: &str) {
    let rep = audit(linked, obj);
    let hit = rep.findings.iter().any(|f| f.code == code && f.message.contains(needle));
    assert!(!rep.passed() && hit, "{rep:#?}");
    assert!(code == "LOAD_SEGMENT_OVERLAP" || !rep.symbols[0].ok, "SymbolAudit.ok should be false");
}

#[test]
fn page_alignment_symbol_icf_ok_and_syscall_patch_mask_edges() {
    let (ro, ret8) = ([0u8; 8], [0xc3u8; 8]);
    let (foo_o, foo_l) = (sg("foo", STT_FUNC, 1, 0, 8), sg("foo", STT_FUNC, 1, 0x1000, 8));
    let obj_ret = obj64(&ret8, &ro, &[foo_o], &[]);

    // `align_up_page`: exact page boundary rem == 0 vs +1 byte overflow.
    let (ph_ok, ph_ov) = (phs(8, 0x1000, PF_R), phs(8, 0x1001, PF_R));
    pass(&lnk(&ret8, &ro, &ph_ok, &[foo_l], &[]), &obj_ret);
    fail(&lnk(&ret8, &ro, &ph_ov, &[foo_l], &[]), &obj_ret, "LOAD_SEGMENT_OVERLAP", "overlap");

    // Zero-size ICF `< linked_end` vs `== linked_end`; `SymbolAudit.ok` false.
    let adj = [foo_l, sg("pre", STT_NOTYPE, 1, 0x0fff, 0), sg("end", STT_NOTYPE, 1, 0x1008, 0)];
    pass(&lnk(&ret8, &ro, &ph_ok, &adj, &[]), &obj_ret);
    let mid = [foo_l, sg("mid", STT_NOTYPE, 1, 0x1007, 0)];
    fail(&lnk(&ret8, &ro, &ph_ok, &mid, &[]), &obj_ret, "ICF_ALIASING", "mid");
    let mut bad_t = ret8;
    bad_t[0] = 0x90;
    fail(&lnk(&bad_t, &ro, &ph_ok, &[foo_l], &[]), &obj_ret, "TEXT_BYTE_MISMATCH", ".text");

    // `scan_forbidden_syscalls`: patched disp32 [0x0f, 0x05, 0, 0] (0x050f)
    // must be skipped by `patch_mask[i] || patch_mask[i + 1]`.
    let call_o = [0xe8, 0, 0, 0, 0, 0xc3, 0x90, 0x90];
    let call_l = [0xe8, 0x0f, 0x05, 0, 0, 0xc3, 0x90, 0x90];
    let (cal_o, cal_l) = (sg("cal", STT_FUNC, 0, 0, 0), sg("cal", STT_FUNC, 1, 0x1514, 4));
    let obj_c = obj64(&call_o, &ro, &[foo_o, cal_o], &[(1, 2, R_X86_64_PLT32, -4)]);
    pass(&lnk(&call_l, &ro, &ph_ok, &[foo_l, cal_l], &[]), &obj_c);
    let bad_sys = [0x0f, 0x05, 0xc3, 0x90, 0x90, 0x90, 0x90, 0x90];
    fail(&lnk(&bad_sys, &ro, &ph_ok, &[foo_l], &[]), &obj_ret, "FORBIDDEN_SYSCALL_INSN", "syscall");
}

#[test]
fn aarch64_branch_thunk_and_direct_va_bounds_edges() {
    // `verify_aarch64_direct_branch` (`||`) and `is_thunk_name` (`||`).
    let a64_o = [0, 0, 0, 0x94, 0xc0, 0x03, 0x5f, 0xd6];
    let a64_phs = [
        (PT_LOAD, PF_R | PF_X, 0x1000, 0x1_1000, 0x30, 0x30, 0x1_0000),
        (PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 0, 16),
    ];
    let mk_a64 = |tgt: &'static str, br_w: u32, extra: Option<Sym>| {
        let syms_o = [sg("foo", STT_FUNC, 1, 0, 8), sg(tgt, STT_FUNC, 0, 0, 0)];
        let obj = make_obj(EM_AARCH64, &a64_o, &[0; 8], &syms_o, &[(0, 2, R_AARCH64_CALL26, 0)]);
        let mut t = vec![0u8; 0x30];
        t[..8].copy_from_slice(&[&br_w.to_le_bytes()[..], &[0xc0, 0x03, 0x5f, 0xd6]].concat());
        let mut syms = vec![sg("foo", STT_FUNC, 1, 0x1_1000, 8), sg(tgt, STT_FUNC, 1, 0x1_1010, 4)];
        syms.extend(extra);
        let (lsb, lstr) = enc_syms(&syms, true);
        let secs = vec![
            (".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0x1_1000, 0x1000, 0, 0, 0, t),
            (".symtab", SHT_SYMTAB, 0, 0, 0, 3, 1, 24, lsb),
            (".strtab", SHT_STRTAB, 0, 0, 0, 0, 0, 0, lstr),
        ];
        (build_elf(ET_EXEC, EM_AARCH64, &a64_phs, secs), obj)
    };
    let (ok_img, ok_obj) = mk_a64("callee", 0x9400_0004, None);
    pass(&ok_img, &ok_obj);
    for (tgt, br, ex, n) in [
        ("callee", 0x9400_0008, Some(sg("detour", STT_FUNC, 1, 0x1_1020, 4)), "detour"),
        ("veneer_callee", 0x9400_0004, None, "veneer_callee"),
        ("callee__thunk", 0x9400_0004, None, "callee__thunk"),
    ] {
        let (im, ob) = mk_a64(tgt, br, ex);
        fail(&im, &ob, "AARCH64_THUNK_INDIRECTION", n);
    }

    // `resolve_direct_symbol_va` self-range: `st_value == sym_lo` (non-zero
    // offset, stripped local) and `target_off == sym_lo` vs `sym_lo - 1`.
    let ro = [0u8; 8];
    let mut self_o = [0x90u8; 16];
    self_o[8..].copy_from_slice(&[0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3]);
    let mut self_l = self_o;
    self_l[11..15].copy_from_slice(&(-7i32).to_le_bytes());
    let (foo_off, lself) = (sg("foo", STT_FUNC, 1, 8, 8), (".L_self", STT_NOTYPE, 0, 1, 8, 0));
    let (ph16, f1008) = (phs(16, 0x1000, PF_R), [sg("foo", STT_FUNC, 1, 0x1008, 8)]);
    let obj_s0 = obj64(&self_o, &ro, &[lself, foo_off], &[(11, 1, R_X86_64_PC32, -4)]);
    pass(&lnk(&self_l, &ro, &ph16, &f1008, &[]), &obj_s0);
    let obj_s1 = obj64(&self_o, &ro, &[lself, foo_off], &[(11, 1, R_X86_64_PC32, -5)]);
    self_l[11..15].copy_from_slice(&(-8i32).to_le_bytes());
    fail(&lnk(&self_l, &ro, &ph16, &f1008, &[]), &obj_s1, "X86_DISP32_MISMATCH", ".L_self");

    // Hidden-in-dynsym (1-entry .dynsym so `s.name != target` is false) and
    // func addend `< st_size` vs `== st_size`.
    let lea_o = [0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    let mut lea_l = lea_o;
    let disp = |va: i32| va.wrapping_sub(0x1003).to_le_bytes();
    lea_l[3..7].copy_from_slice(&disp(0x1010 - 4));
    let (foo_o, foo_l) = (sg("foo", STT_FUNC, 1, 0, 8), sg("foo", STT_FUNC, 1, 0x1000, 8));
    let hid_o = ("hid_fn", (1 << 4) | STT_FUNC, STV_HIDDEN, 0, 0, 0);
    let hid_l = sg("hid_fn", STT_FUNC, 1, 0x1010, 8);
    let obj_hid = obj64(&lea_o, &ro, &[foo_o, hid_o], &[(3, 2, R_X86_64_PC32, -4)]);
    pass(&lnk(&lea_l, &ro, &ph16, &[foo_l, hid_l], &[]), &obj_hid);
    let lnk_hd = lnk(&lea_l, &ro, &ph16, &[foo_l, hid_l], &[hid_l]);
    fail(&lnk_hd, &obj_hid, "X86_DISP32_MISMATCH", "hid_fn");

    let (bar_o, bar_l) = (sg("bar", STT_FUNC, 0, 0, 0), sg("bar", STT_FUNC, 1, 0x1010, 8));
    lea_l[3..7].copy_from_slice(&disp(0x1010 + 3));
    let obj_b7 = obj64(&lea_o, &ro, &[foo_o, bar_o], &[(3, 2, R_X86_64_PC32, 3)]);
    pass(&lnk(&lea_l, &ro, &ph16, &[foo_l, bar_l], &[]), &obj_b7);
    lea_l[3..7].copy_from_slice(&disp(0x1010 + 4));
    let obj_b8 = obj64(&lea_o, &ro, &[foo_o, bar_o], &[(3, 2, R_X86_64_PC32, 4)]);
    fail(&lnk(&lea_l, &ro, &ph16, &[foo_l, bar_l], &[]), &obj_b8, "X86_DISP32_MISMATCH", "bar");
}

#[test]
fn named_rodata_icf_and_slice_ok_edges() {
    let ro = [1u8, 2, 3, 4, 5, 6, 7, 8];
    let lea_o = [0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
    let mut lea_l = lea_o;
    lea_l[3..7].copy_from_slice(&(0x2000i32 - 4 - 0x1003).to_le_bytes());
    let (foo_o, foo_l) = (sg("foo", STT_FUNC, 1, 0, 8), sg("foo", STT_FUNC, 1, 0x1000, 8));
    let ph_ro = phs(8, 0x1000, PF_R);

    // Unnamed global rodata symbol skips linked symtab lookup.
    let syms_anon = [foo_o, sg("", STT_OBJECT, 2, 0, 8)];
    let obj_anon = obj64(&lea_o, &ro, &syms_anon, &[(3, 2, R_X86_64_PC32, -4)]);
    assert!(pass(&lnk(&lea_l, &ro, &ph_ro, &[foo_l], &[]), &obj_anon).rodata_checks[0].ok);

    // Named rodata `ro_k` [0x2000..0x2008): exact size + adjacent 0-size and
    // non-zero-size symbols must pass cleanly.
    let (ro_o, ro_l) = (sg("ro_k", STT_OBJECT, 2, 0, 8), sg("ro_k", STT_OBJECT, 2, 0x2000, 8));
    let obj_named = obj64(&lea_o, &ro, &[foo_o, ro_o], &[(3, 2, R_X86_64_PC32, -4)]);
    let z = |n, v| sg(n, STT_NOTYPE, 2, v, 0);
    let nz = |n, v, sz| sg(n, STT_OBJECT, 2, v, sz);
    let adj =
        [foo_l, ro_l, z("zp", 0x1ff8), z("ze", 0x2008), nz("np", 0x1ffc, 4), nz("ne", 0x2008, 4)];
    assert!(pass(&lnk(&lea_l, &ro, &ph_ro, &adj, &[]), &obj_named).rodata_checks[0].ok);

    // Size mismatch on self, duplicate self in symtab, zero-size at
    // `linked_va`, and non-zero overlap starting below `linked_va`.
    for bad in [
        vec![foo_l, nz("ro_k", 0x2000, 4)],
        vec![foo_l, ro_l, ro_l],
        vec![foo_l, ro_l, z("z_at", 0x2000)],
        vec![foo_l, ro_l, nz("nz_ov", 0x1ffc, 8)],
    ] {
        fail(&lnk(&lea_l, &ro, &ph_ro, &bad, &[]), &obj_named, "ICF_ALIASING", "ro_k");
    }

    // `check_rodata_slice` (`ro_ok && bytes_ok`): test (false, true) and
    // (true, false).
    let has = |r: &AuditReport, c: &str| r.findings.iter().any(|f| f.code == c);
    let r_rw =
        audit(&lnk(&lea_l, &ro, &phs(8, 0x1000, PF_R | PF_W), &[foo_l, ro_l], &[]), &obj_named);
    assert!(has(&r_rw, "RODATA_NOT_READONLY") && !r_rw.rodata_checks[0].ok);
    let mut bad_ro = ro;
    bad_ro[0] ^= 0xff;
    let r_hash = audit(&lnk(&lea_l, &bad_ro, &ph_ro, &[foo_l, ro_l], &[]), &obj_named);
    assert!(has(&r_hash, "RODATA_MISMATCH") && !r_hash.rodata_checks[0].ok);
}

#[test]
fn elf_header_shndx_and_cli_human_vs_json_edges() {
    // 64-byte sectionless ELF64 header: `bytes.len() == 64`, `e_shoff == 0`,
    // and `e_shnum == 0`.
    let mut hdr64 = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    le!(&mut hdr64, &[ET_EXEC, EM_X86_64, 1, 0]);
    le!(&mut hdr64, &[0x1000u64, 0, 0]);
    le!(&mut hdr64, &[0u16, 0, 64, 0, 0, 0, 0, 0]);
    assert_eq!(Elf64::parse(&hdr64).expect("64B ELF64").header.e_shnum, 0);
    assert!(Elf64::parse(&hdr64[..63]).unwrap_err().contains("shorter than 64-byte"));

    for (off, val, msg) in [(20, 2u16, "unsupported e_version"), (60, 1, "section headers")] {
        let mut bad = hdr64.clone();
        bad[off..off + 2].copy_from_slice(&val.to_le_bytes());
        assert!(Elf64::parse(&bad).unwrap_err().contains(msg));
    }

    // `PN_XNUM` (0xffff) resolved from `shdr[0].sh_info`.
    let ph1 = [(PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, 8, 8, 0x1000)];
    let mut pn = build_elf(ET_EXEC, EM_X86_64, &ph1, vec![]);
    let shoff = u64::from_le_bytes(pn[40..48].try_into().unwrap()) as usize;
    pn[56..58].copy_from_slice(&0xffffu16.to_le_bytes());
    pn[shoff + 44..shoff + 48].copy_from_slice(&1u32.to_le_bytes());
    let pn_parsed = Elf64::parse(&pn).expect("PN_XNUM ELF");
    assert_eq!((pn_parsed.header.e_phnum, pn_parsed.phdrs.len()), (1, 1));

    // `Symbol::is_defined`: `SHN_LORESERVE` (0xff00) not defined vs `0xfeff`.
    let (ret8, ro) = ([0xc3u8; 8], [0u8; 8]);
    let (foo_o, foo_l) = (sg("foo", STT_FUNC, 1, 0, 8), sg("foo", STT_FUNC, 1, 0x1000, 8));
    let obj = obj64(&ret8, &ro, &[foo_o], &[]);
    let lores = sg("lores_sym", STT_OBJECT, SHN_LORESERVE as u16, 0x1000, 4);
    let max_reg = sg("reg_sym", STT_OBJECT, (SHN_LORESERVE - 1) as u16, 0x2000, 4);
    let img = lnk(&ret8, &ro, &phs(8, 0x1000, PF_R), &[foo_l, lores, max_reg], &[]);
    let parsed = Elf64::parse(&img).expect("parse linked");
    assert!(!parsed.symbols[2].is_defined() && parsed.symbols[3].is_defined());
    pass(&img, &obj);

    // CLI `--json` vs default human report.
    let tmp = tempdir();
    let (op, lp) = (tmp.0.join("a.o"), tmp.0.join("a.elf"));
    fs::write(&op, &obj).and(fs::write(&lp, &img)).expect("write cli inputs");
    let (bin, o, l) =
        (env!("CARGO_BIN_EXE_anneal-postlink"), op.to_str().unwrap(), lp.to_str().unwrap());
    let run = |extra: &[&str]| {
        Command::new(bin).args(["--linked", l, "-o", o, "-s", "foo"]).args(extra).output().unwrap()
    };
    let (human, json) = (run(&[]), run(&["--json"]));
    let h_out = String::from_utf8_lossy(&human.stdout);
    let j_val: serde_json::Value = serde_json::from_slice(&json.stdout).expect("valid json");
    assert!(human.status.success() && h_out.starts_with("anneal-postlink: PASS"));
    assert!(serde_json::from_str::<serde_json::Value>(&h_out).is_err());
    assert!(json.status.success() && j_val["verdict"] == "PASS");
}
