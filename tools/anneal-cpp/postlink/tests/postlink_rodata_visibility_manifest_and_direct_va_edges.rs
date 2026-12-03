// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `.rodata` visibility/ICF parity, direct VA target
//! bounds, merged rodata alignment/entsize, `audit_files`, human reports, and
//! CLI flag enforcement in `anneal_postlink`.

#![forbid(unsafe_code)]

use std::{
    fs,
    process::{self, Command, Output},
};

use anneal_postlink::{
    audit_elf, audit_files,
    elf::{
        EM_AARCH64, EM_X86_64, ET_EXEC, ET_REL, GNU_PROPERTY_X86_FEATURE_1_AND,
        GNU_PROPERTY_X86_FEATURE_1_IBT, NT_GNU_PROPERTY_TYPE_0, PF_R, PF_W, PF_X, PT_GNU_PROPERTY,
        PT_GNU_STACK, PT_LOAD, R_AARCH64_CALL26, R_X86_64_PC32, R_X86_64_PLT32, SHF_ALLOC,
        SHF_EXECINSTR, SHF_MERGE, SHF_STRINGS, SHT_DYNSYM, SHT_NOTE, SHT_PROGBITS, SHT_RELA,
        SHT_STRTAB, SHT_SYMTAB, STB_LOCAL, STT_FUNC, STT_NOTYPE, STT_SECTION, STV_HIDDEN,
    },
    format_human_report, AuditConfig, AuditReport, Manifest, ManifestSymbol, ObjectInput,
    SCHEMA_VERSION,
};

const STT_OBJECT: u8 = 1;

#[derive(Clone, Copy)]
struct Sym {
    name: &'static str,
    info: u8,
    vis: u8,
    sh: u16,
    val: u64,
    sz: u64,
}
impl Sym {
    fn g(name: &'static str, ty: u8, sh: u16, val: u64, sz: u64) -> Self {
        Self { name, info: (1 << 4) | ty, vis: 0, sh, val, sz }
    }
    fn l(name: &'static str, ty: u8, sh: u16, val: u64, sz: u64) -> Self {
        Self { name, info: ty, vis: 0, sh, val, sz }
    }
    fn hid(mut self) -> Self {
        self.vis = STV_HIDDEN;
        self
    }
}

struct Sec {
    name: &'static str,
    ty: u32,
    flags: u64,
    addr: u64,
    off: usize,
    link: u32,
    info: u32,
    ent: u64,
    data: Vec<u8>,
}
impl Sec {
    fn new(name: &'static str, ty: u32, flags: u64, addr: u64, data: &[u8]) -> Self {
        Self { name, ty, flags, addr, off: 0, link: 0, info: 0, ent: 0, data: data.to_vec() }
    }
    fn ro(name: &'static str, extra: u64, ent: u64, data: &[u8]) -> Self {
        Self::new(name, SHT_PROGBITS, SHF_ALLOC | extra, 0, data).lnk(0, 0, ent)
    }
    fn at(mut self, off: usize) -> Self {
        self.off = off;
        self
    }
    fn lnk(mut self, link: u32, info: u32, ent: u64) -> Self {
        (self.link, self.info, self.ent) = (link, info, ent);
        self
    }
}

struct Phdr {
    ty: u32,
    flags: u32,
    off: u64,
    va: u64,
    sz: u64,
    align: u64,
}
fn phdr(ty: u32, flags: u32, off: u64, va: u64, sz: u64, align: u64) -> Phdr {
    Phdr { ty, flags, off, va, sz, align }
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

fn encode_symtab(syms: &[Sym]) -> (Vec<u8>, Vec<u8>) {
    let (mut strs, mut out) = (vec![0u8], vec![0u8; 24]);
    for s in syms {
        le!(&mut out, &[push_str(&mut strs, s.name)]);
        out.extend_from_slice(&[s.info, s.vis]);
        le!(&mut out, &[s.sh]);
        le!(&mut out, &[s.val, s.sz]);
    }
    (out, strs)
}

fn build_elf(et: u16, arch: u16, phs: &[Phdr], mut secs: Vec<Sec>) -> Vec<u8> {
    let (mut shstr, mut noffs) = (vec![0u8], vec![0u32]);
    secs.iter().for_each(|s| noffs.push(push_str(&mut shstr, s.name)));
    noffs.push(push_str(&mut shstr, ".shstrtab"));
    secs.push(Sec::new(".shstrtab", SHT_STRTAB, 0, 0, &shstr));
    let mut buf = vec![0u8; 64 + phs.len() * 56];
    let mut offs = vec![0u64; secs.len()];
    for (i, s) in secs.iter().enumerate() {
        let off = if s.off > 0 { s.off } else { (buf.len() + 7) & !7 };
        offs[i] = off as u64;
        buf.resize((off + s.data.len()).max(buf.len()), 0);
        buf[off..off + s.data.len()].copy_from_slice(&s.data);
    }
    buf.resize((buf.len() + 7) & !7, 0);
    let shoff = buf.len() as u64;
    buf.extend_from_slice(&[0u8; 64]);
    for (i, s) in secs.iter().enumerate() {
        le!(&mut buf, &[noffs[i + 1], s.ty]);
        le!(&mut buf, &[s.flags, s.addr, offs[i], s.data.len() as u64]);
        le!(&mut buf, &[s.link, s.info]);
        le!(&mut buf, &[8, s.ent]);
    }
    for (i, p) in phs.iter().enumerate() {
        let mut r = Vec::with_capacity(56);
        le!(&mut r, &[p.ty, p.flags]);
        le!(&mut r, &[p.off, p.va, p.va, p.sz, p.sz, p.align]);
        buf[64 + i * 56..64 + (i + 1) * 56].copy_from_slice(&r);
    }
    let (phoff, phent) = if phs.is_empty() { (0u64, 0) } else { (64, 56) };
    let (shn, shstr) = ((secs.len() + 1) as u16, secs.len() as u16);
    let mut h = vec![0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    le!(&mut h, &[et, arch]);
    le!(&mut h, &[1u32]);
    le!(&mut h, &[0x1000u64, phoff, shoff]);
    le!(&mut h, &[0u32]);
    le!(&mut h, &[64u16, phent, phs.len() as u16, 64, shn, shstr]);
    buf[0..64].copy_from_slice(&h);
    buf
}

fn make_obj(arch: u16, t: &[u8], ro: Sec, syms: &[Sym], relas: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    let (sym_b, str_b) = encode_symtab(syms);
    let mut rb = Vec::with_capacity(relas.len() * 24);
    for &(off, sym, rt, add) in relas {
        le!(&mut rb, &[off, (u64::from(sym) << 32) | u64::from(rt), add as u64]);
    }
    let loc = 1 + syms.iter().position(|s| (s.info >> 4) != STB_LOCAL).unwrap_or(syms.len()) as u32;
    let secs = vec![
        Sec::new(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0, t),
        ro,
        Sec::new(".symtab", SHT_SYMTAB, 0, 0, &sym_b).lnk(4, loc, 24),
        Sec::new(".strtab", SHT_STRTAB, 0, 0, &str_b),
        Sec::new(".rela.text", SHT_RELA, 0, 0, &rb).lnk(3, 1, 24),
    ];
    build_elf(ET_REL, arch, &[], secs)
}

fn x86_lnk(t: &[u8], ro: &[u8], ls: &[Sym], ds: &[Sym], sb: Option<&[u8]>, stk: bool) -> Vec<u8> {
    let ((ls_b, lstr_b), (ds_b, dstr_b)) = (encode_symtab(ls), encode_symtab(ds));
    let mut secs = vec![
        Sec::new(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0x1000, t).at(0x1000),
        Sec::new(".rodata", SHT_PROGBITS, SHF_ALLOC, 0x2000, ro).at(0x2000),
    ];
    let ro_sz = if sb.is_some() { 0x200 } else { ro.len().max(1) as u64 };
    let mut phs = vec![
        phdr(PT_LOAD, PF_R | PF_X, 0x1000, 0x1000, t.len().max(1) as u64, 0x1000),
        phdr(PT_LOAD, PF_R, 0x2000, 0x2000, ro_sz, 0x1000),
    ];
    if let Some(sb) = sb {
        let mut note = Vec::new();
        le!(&mut note, &[4u32, 16, NT_GNU_PROPERTY_TYPE_0, u32::from_le_bytes(*b"GNU\0")]);
        le!(&mut note, &[GNU_PROPERTY_X86_FEATURE_1_AND, 4, GNU_PROPERTY_X86_FEATURE_1_IBT, 0]);
        secs.push(Sec::new(".note.gnu.property", SHT_NOTE, SHF_ALLOC, 0x2100, &note).at(0x2100));
        secs.push(Sec::new(".stack_sizes", SHT_PROGBITS, 0, 0, sb));
        phs.push(phdr(PT_GNU_PROPERTY, PF_R, 0x2100, 0x2100, 32, 8));
    }
    let idx = secs.len() as u32 + 1;
    secs.push(Sec::new(".symtab", SHT_SYMTAB, 0, 0, &ls_b).lnk(idx + 1, 1, 24));
    secs.push(Sec::new(".strtab", SHT_STRTAB, 0, 0, &lstr_b));
    if !ds.is_empty() {
        let didx = secs.len() as u32 + 1;
        secs.push(Sec::new(".dynsym", SHT_DYNSYM, SHF_ALLOC, 0x2200, &ds_b).lnk(didx + 1, 1, 24));
        secs.push(Sec::new(".dynstr", SHT_STRTAB, 0, 0, &dstr_b));
    }
    if stk {
        phs.push(phdr(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 16));
    }
    build_elf(ET_EXEC, EM_X86_64, &phs, secs)
}

fn x86_obj(t: &[u8], ro: &[u8], syms: &[Sym], relas: &[(u64, u32, u32, i64)]) -> Vec<u8> {
    make_obj(EM_X86_64, t, Sec::ro(".rodata", 0, 0, ro), syms, relas)
}
fn lnk_x86(t: &[u8], ro: &[u8], ls: &[Sym], ds: &[Sym]) -> Vec<u8> {
    x86_lnk(t, ro, ls, ds, None, true)
}
fn x86_lea(disp: i32) -> (Vec<u8>, Vec<u8>) {
    let [a, b, c, d] = disp.to_le_bytes();
    (vec![0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3], vec![0x48, 0x8d, 0x05, a, b, c, d, 0xc3])
}
fn foo_manifest() -> Manifest {
    let sym = ManifestSymbol { name: "foo".to_owned(), object: None, allow_syscalls: false };
    Manifest { schema_version: SCHEMA_VERSION, symbols: vec![sym] }
}
fn audit(linked: &[u8], obj: &[u8]) -> AuditReport {
    let inp = [ObjectInput { label: "a.o".to_owned(), bytes: obj }];
    audit_elf(linked, &inp, &foo_manifest(), &AuditConfig::default()).expect("audit")
}
fn assert_pass(linked: &[u8], obj: &[u8]) -> AuditReport {
    let rep = audit(linked, obj);
    assert!(rep.passed(), "unexpected findings: {:#?}", rep.findings);
    rep
}
fn assert_finding(linked: &[u8], obj: &[u8], code: &str, needle: &str) {
    let f = audit(linked, obj).findings;
    let ok = f.iter().any(|x| x.code == code && x.message.contains(needle));
    assert!(ok, "expected {code} containing {needle:?}; got {f:#?}");
}
fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_anneal-postlink")).args(args).output().expect("cli")
}

#[test]
fn rodata_visibility_parity_dynsym_icf_and_merged_edges() {
    let (obj_t, lnk_t) = x86_lea((0x2000i64 - 4 - 0x1003) as i32);
    let ro = [1u8, 2, 3, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let (foo_o, foo_l) = (Sym::g("foo", STT_FUNC, 1, 0, 8), Sym::g("foo", STT_FUNC, 1, 0x1000, 8));
    let obj_pc32 = |s: &[Sym]| x86_obj(&obj_t, &ro, s, &[(3, 1, R_X86_64_PC32, -4)]);
    let obj_m =
        |sec, s, a| make_obj(EM_X86_64, &obj_t, sec, &[s, foo_o], &[(3, 1, R_X86_64_PC32, a)]);
    let lnk_sym = |s: &[Sym]| lnk_x86(&lnk_t, &ro, s, &[]);
    let (disp_err, icf_err) = ("X86_DISP32_MISMATCH", "ICF_ALIASING");

    let cst4 = Sec::ro(".rodata.cst4", SHF_MERGE, 4, &[1, 2, 3, 4]);
    let lnk_cst = lnk_sym(&[foo_l]);
    let ok = assert_pass(&lnk_cst, &obj_m(cst4, Sym::l(".rodata.cst4", STT_SECTION, 2, 0, 0), -4));
    assert_eq!(ok.rodata_checks.len(), 1, "expected 1 rodata check: {:#?}", ok.rodata_checks);

    let utf16 = Sec::ro(".rodata.str2.2", SHF_MERGE | SHF_STRINGS, 2, &[b'A', 0, 0, 0]);
    let obj_utf = obj_m(utf16, Sym::l(".rodata.str2.2", STT_SECTION, 2, 0, 0), -3);
    assert_finding(&lnk_cst, &obj_utf, "RODATA_UNRESOLVABLE", "cannot slice merged .rodata");

    let obj_hid = obj_pc32(&[Sym::g("k_hid", STT_OBJECT, 2, 0, 4).hid(), foo_o]);
    let lnk_hid = lnk_sym(&[foo_l, Sym::l("k_hid", STT_OBJECT, 2, 0x2008, 4).hid()]);
    assert_finding(&lnk_hid, &obj_hid, disp_err, "disagreeing with linked .symtab definitions");

    let obj_loc = obj_pc32(&[Sym::l("k_loc", STT_OBJECT, 2, 0, 4), foo_o]);
    let lnk_loc = lnk_sym(&[foo_l, Sym::l("k_loc", STT_OBJECT, 2, 0x2008, 4)]);
    assert_finding(&lnk_loc, &obj_loc, disp_err, "disagreeing with linked .symtab VAs");

    let k_loc = Sym::l("k_loc", STT_OBJECT, 2, 0x2000, 4);
    let lnk_icf = lnk_x86(&lnk_t, &ro, &[foo_l, k_loc], &[k_loc]);
    assert_finding(&lnk_icf, &obj_loc, icf_err, "overlaps linked symbol `k_loc`");

    let foo_loc = Sym::l("foo", STT_FUNC, 1, 0x1000, 16);
    let obj_loc_foo = x86_obj(&[0xc3; 16], &ro, &[Sym::l("foo", STT_FUNC, 1, 0, 16)], &[]);
    let lnk_loc_foo = lnk_x86(&[0xc3; 16], &ro, &[foo_loc], &[foo_loc]);
    assert_finding(&lnk_loc_foo, &obj_loc_foo, icf_err, "overlaps linked symbol `foo`");
}

#[test]
fn direct_va_self_bounds_local_hidden_func_oob_and_aarch64_thunks() {
    let ro = [0u8; 16];
    let (obj_t, lnk_t) = x86_lea(4);
    let (foo_o, foo_l) = (Sym::g("foo", STT_FUNC, 1, 0, 8), Sym::g("foo", STT_FUNC, 1, 0x1000, 8));
    let obj_pc32 = |s: Sym| x86_obj(&obj_t, &ro, &[s, foo_o], &[(3, 1, R_X86_64_PC32, -4)]);
    let obj_mid = obj_pc32(Sym::l(".L_mid", STT_NOTYPE, 1, 4, 0));
    let (bar, dup) = (Sym::g("bar", STT_FUNC, 1, 0x1008, 3), Sym::g("dup", STT_FUNC, 1, 0x100f, 1));
    let (loc_hid, dyn_hid) =
        (Sym::l("lh", STT_FUNC, 1, 0x100b, 4), Sym::g("lh", STT_FUNC, 1, 0x100b, 4));
    let empty_sym = Sym::g("", STT_NOTYPE, 1, 0x100b, 0);
    let lnk_img = lnk_x86(&lnk_t, &ro, &[foo_l, bar, dup, empty_sym, loc_hid], &[dyn_hid]);
    assert_pass(&lnk_x86(&x86_lea(-3).1, &ro, &[foo_l], &[]), &obj_mid);
    assert_pass(&lnk_img, &obj_pc32(Sym::l("lh", STT_FUNC, 1, 0x0b, 4).hid()));

    let disp_err = "X86_DISP32_MISMATCH";
    let hid_dup = Sym::l("dup", STT_FUNC, 1, 0x0f, 1).hid();
    for s in [Sym::l(".text", STT_SECTION, 1, 0, 0), Sym::g("", STT_NOTYPE, 0, 0, 0), hid_dup] {
        assert_finding(&lnk_img, &obj_pc32(s), disp_err, "cannot resolve target");
    }

    let call_t = [0xe8, 0, 0, 0, 0, 0xc3, 0x90, 0x90];
    let bar_s = [foo_o, Sym::g("bar", STT_FUNC, 0, 0, 0)];
    let obj_call = x86_obj(&call_t, &ro, &bar_s, &[(1, 2, R_X86_64_PLT32, 4)]);
    assert_finding(&lnk_img, &obj_call, disp_err, "cannot resolve target `bar`");

    let (a64_bl, a64_rel) =
        ([0, 0, 0, 0x94, 0xc0, 0x03, 0x5f, 0xd6], &[(0, 2, R_AARCH64_CALL26, 0)]);
    let a64_syms = [Sym::g("foo", STT_FUNC, 1, 0, 8), Sym::g("ext", STT_FUNC, 0, 0, 0)];
    let obj_a64 = make_obj(EM_AARCH64, &a64_bl, Sec::ro(".rodata", 0, 0, &ro), &a64_syms, a64_rel);
    let a64 = [4, 0, 0, 0x94, 0xc0, 0x03, 0x5f, 0xd6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let phs = [
        phdr(PT_LOAD, PF_R | PF_X, 0x1000, 0x1_1000, 20, 0x1_0000),
        phdr(PT_GNU_STACK, PF_R | PF_W, 0, 0, 0, 16),
    ];
    let foo_a64 = Sym::g("foo", STT_FUNC, 1, 0x1_1000, 8);
    for thunk in ["__AArch64ADRPThunk_ext", "__AArch64Thunk_ext"] {
        let (lsb, lstr) = encode_symtab(&[foo_a64, Sym::g(thunk, STT_FUNC, 1, 0x1_1010, 4)]);
        let secs = vec![
            Sec::new(".text", SHT_PROGBITS, SHF_ALLOC | SHF_EXECINSTR, 0x1_1000, &a64).at(0x1000),
            Sec::new(".symtab", SHT_SYMTAB, 0, 0, &lsb).lnk(3, 1, 24),
            Sec::new(".strtab", SHT_STRTAB, 0, 0, &lstr),
        ];
        let img = build_elf(ET_EXEC, EM_AARCH64, &phs, secs);
        assert_finding(&img, &obj_a64, "AARCH64_THUNK_INDIRECTION", "without direct");
    }

    let err = audit_elf(&obj_mid, &[], &foo_manifest(), &AuditConfig::default()).unwrap_err();
    assert!(err.contains("linked input is ET_REL"), "unexpected error: {err}");
}

#[test]
fn audit_files_human_report_and_cli_binary_edges() {
    let dir = std::env::temp_dir().join(format!("ap-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("mkdir");
    let (obj_p, lnk_p, bad_p, man_p) =
        (dir.join("a.o"), dir.join("a.elf"), dir.join("bad.json"), dir.join("man.json"));
    let (man, cfg) = (&foo_manifest(), &AuditConfig::default());
    let err1 = audit_files(&lnk_p, &[], man, cfg).unwrap_err();
    assert!(err1.contains("cannot read linked ELF"), "unexpected error: {err1}");
    fs::write(&lnk_p, b"not-elf").expect("write dummy");
    let err2 = audit_files(&lnk_p, &[obj_p.as_path()], man, cfg).unwrap_err();
    assert!(err2.contains("cannot read object"), "unexpected error: {err2}");

    let (obj_t, lnk_t) = x86_lea((0x2000i64 - 4 - 0x1003) as i32);
    let ro = [b'o', b'k', 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let (foo_o, foo_l) = (Sym::g("foo", STT_FUNC, 1, 0, 8), Sym::g("foo", STT_FUNC, 1, 0x1000, 8));
    let (k_o, k_l) = (Sym::g("k_t", STT_OBJECT, 2, 0, 3), Sym::g("k_t", STT_OBJECT, 2, 0x2000, 3));
    let obj_img = x86_obj(&obj_t, &ro, &[foo_o, k_o], &[(3, 2, R_X86_64_PC32, -4)]);
    let stack_sizes = [0, 0x10, 0, 0, 0, 0, 0, 0, 16];
    let lnk_rich = x86_lnk(&lnk_t, &ro, &[foo_l, k_l], &[], Some(&stack_sizes), true);
    let ok_rep = format_human_report(&audit(&lnk_rich, &obj_img));
    assert!(ok_rep.contains("gnu.property") && ok_rep.contains("stack_sizes:"), "{ok_rep}");
    assert!(ok_rep.contains("  rodata `foo` -> `k_t`"), "{ok_rep}");
    let lnk_nostk = x86_lnk(&[0xc3; 8], &ro, &[foo_l], &[], None, false);
    let fail_rep = format_human_report(&audit(&lnk_nostk, &obj_img));
    assert!(fail_rep.contains("PT_GNU_STACK=FAIL"), "{fail_rep}");
    assert!(fail_rep.contains("FINDING [GNU_STACK_MISSING]: "), "{fail_rep}");
    assert!(fail_rep.contains("FINDING [X86_DISP32_MISMATCH] (foo): "), "{fail_rep}");
    let (obj_s, lnk_s) = (obj_p.to_str().unwrap(), lnk_p.to_str().unwrap());
    let (man_s, bad_s) = (man_p.to_str().unwrap(), bad_p.to_str().unwrap());
    let help = cli(&["--help"]);
    let help_out = String::from_utf8_lossy(&help.stdout);
    assert!(help.status.success() && help_out.contains("usage:"), "{:?} {help_out}", help.status);
    fs::write(&bad_p, "{").expect("write bad json");
    fs::write(&obj_p, x86_obj(&[0xc3; 8], &ro, &[foo_o], &[])).expect("write obj");
    for (tail, needle) in [
        (&["-s", "foo"][..], "at least one --object"),
        (&["-o", obj_s, "-s", "foo", "--max-stack-bytes", "x"][..], "invalid integer"),
        (&["-o", obj_s, "-s", "foo", "--unknown"][..], "unexpected argument"),
        (&["-o", obj_s, "-m", man_s, "-s", "foo"][..], "not both"),
        (&["-o", obj_s][..], "at least one --symbol"),
        (&["-o", obj_s, "-m", "/nonexistent/man.json"][..], "cannot read manifest"),
        (&["-o", obj_s, "-m", bad_s][..], "invalid manifest"),
        (&["-o", obj_s, "-s", "foo"][..], "error:"),
    ] {
        let args = [&["--linked", lnk_s], tail].concat();
        let out = cli(&args);
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.code() == Some(1) && err.contains(needle), "{args:?}: {err}");
    }
    fs::write(&lnk_p, &lnk_nostk).expect("write linked");
    let pass =
        cli(&["--linked", lnk_s, "-o", obj_s, "-s", "foo", "--allow-missing-gnu-stack", "--json"]);
    let pass_out = String::from_utf8_lossy(&pass.stdout);
    assert!(pass.status.success() && pass_out.contains("\"verdict\": \"PASS\""), "{pass_out}");
    fs::write(&man_p, serde_json::to_string(man).expect("json")).expect("write man");
    let reqs = ["--require-relro", "--require-cet-ibt", "--require-bti", "--require-pac"];
    let fail = cli(&[&["--linked", lnk_s, "-o", obj_s, "-m", man_s], &reqs[..]].concat());
    let fail_out = String::from_utf8_lossy(&fail.stdout);
    assert_eq!(fail.status.code(), Some(2), "out={fail_out}");
    for code in ["RELRO_MISSING", "CET_IBT_MISSING", "AARCH64_BTI_MISSING", "AARCH64_PAC_MISSING"] {
        assert!(fail_out.contains(code), "missing {code} in {fail_out}");
    }
    let _ = fs::remove_dir_all(&dir);
}
