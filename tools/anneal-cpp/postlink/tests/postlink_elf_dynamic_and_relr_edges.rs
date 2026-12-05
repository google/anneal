// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `Elf64::parse_dynamic_info`, `DynamicInfo`,
//! `va_to_segment_*`, SysV/GNU hash bounds, `DT_RELR`, and `SHT_REL*`.

#![forbid(unsafe_code)]

use anneal_postlink::elf::{
    Arch, Elf64, EM_AARCH64, EM_X86_64, PF_R, PF_W, PT_DYNAMIC, PT_LOAD, R_AARCH64_COPY,
    R_AARCH64_RELATIVE, R_AARCH64_TLSDESC, R_X86_64_COPY, R_X86_64_JUMP_SLOT, R_X86_64_RELATIVE,
    R_X86_64_TLSDESC, SHF_ALLOC, SHT_DYNSYM, SHT_REL, SHT_RELA, SHT_RELR, SHT_STRTAB,
};

const RO_VA: u64 = 0x1000;
const RW_VA: u64 = 0x4000;

#[derive(Clone, Copy)]
struct Seg(u32, u32, u64, u64, u64, u64);

#[derive(Clone, Copy)]
struct Sec(&'static str, u32, u64, u64, u64, u64, u32, u64);

struct Fixture {
    mem: Vec<u8>,
    secs: Vec<Sec>,
    dyns: Vec<(i64, u64)>,
}

fn put_words(buf: &mut [u8], off: usize, words: &[u32]) {
    for (idx, word) in words.iter().enumerate() {
        put_u32(buf, off + idx * 4, *word);
    }
}

fn put_u16s(buf: &mut [u8], off: usize, vals: &[u16]) {
    for (idx, val) in vals.iter().enumerate() {
        buf[off + idx * 2..off + idx * 2 + 2].copy_from_slice(&val.to_le_bytes());
    }
}

fn put_u32(buf: &mut [u8], off: usize, val: u32) {
    buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
}

fn put_u64(buf: &mut [u8], off: usize, val: u64) {
    buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

fn write_sym(buf: &mut [u8], off: usize, name: u32, info: u8, shndx: u16, size: u64) {
    put_u32(buf, off, name);
    buf[off + 4] = info;
    buf[off + 6..off + 8].copy_from_slice(&shndx.to_le_bytes());
    put_u64(buf, off + 16, size);
}

fn write_rela(buf: &mut [u8], off: usize, r_off: u64, sym: u32, r_type: u32, addend: i64) {
    put_u64(buf, off, r_off);
    put_u64(buf, off + 8, (u64::from(sym) << 32) | u64::from(r_type));
    buf[off + 16..off + 24].copy_from_slice(&addend.to_le_bytes());
}

fn write_dyn(buf: &mut [u8], off: usize, entries: &[(i64, u64)]) {
    for (idx, (tag, val)) in entries.iter().enumerate() {
        let pos = off + idx * 16;
        buf[pos..pos + 8].copy_from_slice(&tag.to_le_bytes());
        put_u64(buf, pos + 8, *val);
    }
}

fn seg_load(flags: u32, off: u64, va: u64) -> Seg {
    Seg(PT_LOAD, flags, off, va, 0x1000, 0x1000)
}

fn seg_dyn(off: u64, va: u64, filesz: u64, memsz: u64) -> Seg {
    Seg(PT_DYNAMIC, PF_R, off, va, filesz, memsz)
}

fn sec_alloc(name: &'static str, kind: u32, addr: u64, size: u64, link: u32, ent: u64) -> Sec {
    Sec(name, kind, SHF_ALLOC, addr, addr, size, link, ent)
}

fn build_elf(machine: u16, phdrs: &[Seg], secs: &[Sec], body: &[u8]) -> Vec<u8> {
    let mut shstr = vec![0u8];
    let shstr_idx = usize::from(!secs.is_empty());
    let total_sh = if secs.is_empty() { 0 } else { secs.len() + 2 };
    let mut name_offs = Vec::with_capacity(secs.len());
    let mut shstr_name = 0u32;
    if total_sh > 0 {
        shstr_name = shstr.len() as u32;
        shstr.extend_from_slice(b".shstrtab\0");
        for item in secs {
            name_offs.push(shstr.len() as u32);
            shstr.extend_from_slice(item.0.as_bytes());
            shstr.push(0);
        }
    }
    let shstr_off = body.len().max(0x3000);
    let sh_off = (shstr_off + shstr.len() + 7) & !7;
    let mut out = vec![0u8; sh_off + total_sh * 64];
    let copy_len = body.len().min(out.len());
    out[..copy_len].copy_from_slice(&body[..copy_len]);
    if total_sh > 0 {
        out[shstr_off..shstr_off + shstr.len()].copy_from_slice(&shstr);
    }
    out[0..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1]);
    out[16..18].copy_from_slice(&3u16.to_le_bytes());
    out[18..20].copy_from_slice(&machine.to_le_bytes());
    put_u32(&mut out, 20, 1);
    put_u64(&mut out, 32, if phdrs.is_empty() { 0 } else { 64 });
    put_u64(&mut out, 40, if total_sh == 0 { 0 } else { sh_off as u64 });
    put_u16s(&mut out, 52, &[64, 56, phdrs.len() as u16, 64, total_sh as u16, shstr_idx as u16]);
    for (idx, ph) in phdrs.iter().enumerate() {
        let base = 64 + idx * 56;
        put_u32(&mut out, base, ph.0);
        put_u32(&mut out, base + 4, ph.1);
        put_u64(&mut out, base + 8, ph.2);
        put_u64(&mut out, base + 16, ph.3);
        put_u64(&mut out, base + 32, ph.4);
        put_u64(&mut out, base + 40, ph.5);
        put_u64(&mut out, base + 48, 0x1000);
    }
    if total_sh > 0 {
        let sbase = sh_off + 64;
        put_u32(&mut out, sbase, shstr_name);
        put_u32(&mut out, sbase + 4, SHT_STRTAB);
        put_u64(&mut out, sbase + 24, shstr_off as u64);
        put_u64(&mut out, sbase + 32, shstr.len() as u64);
        for (idx, item) in secs.iter().enumerate() {
            let base = sh_off + (idx + 2) * 64;
            put_u32(&mut out, base, name_offs[idx]);
            put_u32(&mut out, base + 4, item.1);
            put_u64(&mut out, base + 8, item.2);
            put_u64(&mut out, base + 16, item.3);
            put_u64(&mut out, base + 24, item.4);
            put_u64(&mut out, base + 32, item.5);
            put_u32(&mut out, base + 40, item.6);
            put_u64(&mut out, base + 56, item.7);
        }
    }
    out
}

fn dyn_elf(machine: u16, entries: &[(i64, u64)], secs: &[Sec], mem: &mut [u8]) -> Vec<u8> {
    write_dyn(mem, 0x1100, entries);
    let sz = (entries.len() * 16) as u64;
    let phs = [seg_load(PF_R, RO_VA, RO_VA), seg_dyn(0x1100, 0x1100, sz, sz)];
    build_elf(machine, &phs, secs, mem)
}

fn expect_err(label: &str, bytes: &[u8], needle: &str) {
    let elf = Elf64::parse(bytes).unwrap_or_else(|e| panic!("{label}: parse failed: {e}"));
    let err = elf.parse_dynamic_info().expect_err(&format!("{label}: expected `{needle}`"));
    assert!(err.contains(needle), "{label}: expected `{needle}`, got `{err}`");
}

fn hash_fixture() -> Fixture {
    let mut mem = vec![0u8; 0x3000];
    let mut dyns = vec![(6, 0x1200), (5, 0x1300), (10, 8), (11, 24), (4, 0x1400)];
    dyns.extend_from_slice(&[(0x6fff_fef5, 0x1500), (0, 0)]);
    mem[0x1300..0x1308].copy_from_slice(b"\0sym\0hi\0");
    write_sym(&mut mem, 0x1218, 1, 0x12, 1, 8);
    write_sym(&mut mem, 0x1230, 5, 0x12, 1, 16);
    put_words(&mut mem, 0x1400, &[1, 3, 1, 0, 2, 0]);
    put_words(&mut mem, 0x1500, &[1, 1, 1, 0, 1, 0, 1, 0, 1]);
    let secs = vec![
        sec_alloc(".dynsym", SHT_DYNSYM, 0x1200, 72, 3, 24),
        sec_alloc(".dynstr", SHT_STRTAB, 0x1300, 8, 0, 0),
    ];
    Fixture { mem, secs, dyns }
}

#[test]
fn va_segment_and_pt_dynamic_header_edges() {
    let mut mem = vec![0u8; 0x3000];
    mem[0x1040..0x1044].copy_from_slice(&[1, 2, 3, 4]);
    let single = build_elf(EM_X86_64, &[seg_load(PF_R, RO_VA, RO_VA)], &[], &mem);
    let elf = Elf64::parse(&single).unwrap();
    assert_eq!(elf.va_to_segment_slice(0x1040, 4).unwrap().0, &[1, 2, 3, 4]);
    assert_eq!(elf.va_to_segment_tail(0x1040).unwrap().1, 0x1040);
    assert!(elf.va_to_segment_slice(u64::MAX - 2, 8).unwrap_err().contains("VA range overflow"));
    assert!(elf.va_to_segment_slice(0x9000, 4).unwrap_err().contains("not mapped"));
    assert!(elf.va_to_segment_tail(0x9000).unwrap_err().contains("not mapped"));

    let ov_phs = [seg_load(PF_R, RO_VA, RO_VA), seg_load(PF_R, 0x2000, RO_VA)];
    let ov_raw = build_elf(EM_X86_64, &ov_phs, &[], &mem);
    let overlap = Elf64::parse(&ov_raw).unwrap();
    assert!(overlap.va_to_segment_slice(0x1040, 4).unwrap_err().contains("multiple PT_LOAD"));
    assert!(overlap.va_to_segment_tail(0x1040).unwrap_err().contains("multiple PT_LOAD"));

    // Exact boundary: DT_NULL inside 32B p_filesz works; 48B fails.
    let mut dmem = vec![0u8; 0x3000];
    write_dyn(&mut dmem, 0x1100, &[(30, 0x4), (0, 0)]);
    let phs = [seg_load(PF_R, RO_VA, RO_VA), seg_dyn(0x1100, 0x1100, 32, 32)];
    let exact = build_elf(EM_X86_64, &phs, &[], &dmem);
    assert!(Elf64::parse(&exact).unwrap().parse_dynamic_info().unwrap().has_textrel);

    write_dyn(&mut dmem, 0x1100, &[(22, 0), (24, 0), (0, 0)]);
    expect_err("overrun", &build_elf(EM_X86_64, &phs, &[], &dmem), "exceed p_filesz (32 B)");

    let ro = seg_load(PF_R, RO_VA, RO_VA);
    let d1 = seg_dyn(0x1100, 0x1100, 16, 16);
    let d2 = seg_dyn(0x1120, 0x1120, 16, 16);
    expect_err("two dyn", &build_elf(EM_X86_64, &[ro, d1, d2], &[], &mem), "at most 1");
    let no_r = [seg_load(0, RO_VA, RO_VA), d1];
    expect_err("non-read dyn", &build_elf(EM_X86_64, &no_r, &[], &mem), "non-readable");
    let bad_off = [ro, seg_dyn(0x1200, 0x1100, 16, 16)];
    expect_err("offset diff", &build_elf(EM_X86_64, &bad_off, &[], &mem), "PT_LOAD mapping");
    let mod16 = [ro, seg_dyn(0x1100, 0x1100, 24, 32)];
    expect_err("filesz mod", &build_elf(EM_X86_64, &mod16, &[], &mem), "p_filesz/p_memsz");
    let gt_mem = [ro, seg_dyn(0x1100, 0x1100, 32, 16)];
    expect_err("filesz>memsz", &build_elf(EM_X86_64, &gt_mem, &[], &mem), "p_filesz/p_memsz");
}

#[test]
fn dynamic_tags_flags_overflow_and_packed_relocs() {
    let mut no_null = vec![0u8; 0x2000];
    write_dyn(&mut no_null, 0x1100, &[(1, 0); 240]);
    let phs = [seg_load(PF_R, RO_VA, RO_VA), seg_dyn(0x1100, 0x1100, 256, 256)];
    expect_err("no DT_NULL", &build_elf(EM_X86_64, &phs, &[], &no_null), "lacks DT_NULL");

    let mut scratch = vec![0u8; 0x3000];
    let mut tag_err = |label: &str, entries: &[(i64, u64)], needle: &str| {
        expect_err(label, &dyn_elf(EM_X86_64, entries, &[], &mut scratch), needle);
    };
    tag_err("dup DT_RELA", &[(7, 0x1200), (7, 0x1200), (0, 0)], "duplicate singleton DT_RELA");
    tag_err("DT_REL", &[(17, 0x1200), (0, 0)], "unsupported DT_REL* tag");
    tag_err("DT_ANDROID_REL", &[(0x6000_000f, 0), (0, 0)], "unsupported packed relocation");
    tag_err("DT_ANDROID_RELR", &[(0x6fff_e000, 0), (0, 0)], "unsupported packed relocation");
    tag_err("DT_ANDROID_CNT", &[(0x6fff_e005, 0), (0, 0)], "unsupported packed");
    tag_err("DT_PLTGOT ovf", &[(3, u64::MAX - 8), (0, 0)], "DT_PLTGOT address overflow");
    tag_err("TLSDESC ovf", &[(0x6fff_fef7, u64::MAX - 4), (0, 0)], "DT_TLSDESC_GOT address");

    for ents in [&[(24, 0), (0, 0)][..], &[(30, 0x8), (0, 0)][..], &[(0x6fff_fffb, 1), (0, 0)]] {
        let raw = dyn_elf(EM_X86_64, ents, &[], &mut scratch);
        let info = Elf64::parse(&raw).unwrap().parse_dynamic_info().unwrap();
        assert!(info.has_bind_now && !info.has_textrel);
    }
    let got_raw =
        dyn_elf(EM_X86_64, &[(3, 0x1800), (0x6fff_fef7, 0x1820), (0, 0)], &[], &mut scratch);
    let info = Elf64::parse(&got_raw).unwrap().parse_dynamic_info().unwrap();
    let expected = vec![(0x1800, 0x1818, "DT_PLTGOT[0..3]"), (0x1820, 0x1828, "DT_TLSDESC_GOT")];
    assert_eq!(info.loader_write_ranges(), expected);
}

#[test]
fn dynsym_strtab_non_ro_and_hash_bounds() {
    let mut ok_fix = hash_fixture();
    let ok = dyn_elf(EM_X86_64, &ok_fix.dyns, &ok_fix.secs, &mut ok_fix.mem);
    assert!(Elf64::parse(&ok).unwrap().parse_dynamic_info().is_ok());

    // Empty DT_GNU_HASH buckets: max_sym == 0 returns symoffset (3 == count).
    let mut emp = hash_fixture();
    put_u32(&mut emp.mem, 0x1504, 3);
    put_u32(&mut emp.mem, 0x1518, 0);
    let emp_raw = dyn_elf(EM_X86_64, &emp.dyns, &emp.secs, &mut emp.mem);
    assert!(Elf64::parse(&emp_raw).unwrap().parse_dynamic_info().is_ok());

    let mut rw_mem = vec![0u8; 0x3000];
    write_dyn(&mut rw_mem, 0x1100, &[(6, RW_VA), (5, 0x1300), (10, 8), (0, 0)]);
    let rw_secs = [
        Sec(".dynsym", SHT_DYNSYM, SHF_ALLOC, RW_VA, 0x2000, 24, 3, 24),
        sec_alloc(".dynstr", SHT_STRTAB, 0x1300, 8, 0, 0),
    ];
    let rw_phs = [
        seg_load(PF_R, RO_VA, RO_VA),
        seg_load(PF_R | PF_W, 0x2000, RW_VA),
        seg_dyn(0x1100, 0x1100, 64, 64),
    ];
    expect_err("RW DT_SYMTAB", &build_elf(EM_X86_64, &rw_phs, &rw_secs, &rw_mem), "non-RO");

    let chk = |label: &str, needle: &str, edit: fn(&mut Fixture)| {
        let mut fix = hash_fixture();
        edit(&mut fix);
        expect_err(label, &dyn_elf(EM_X86_64, &fix.dyns, &fix.secs, &mut fix.mem), needle);
    };
    chk("no SHT_DYNSYM", "without a matching SHT_DYNSYM", |f| f.secs.clear());
    chk("dynsym sh_addr", "SHT_DYNSYM sh_addr", |f| f.secs[0].3 = 0x1208);
    chk("dynsym sh_off", "SHT_DYNSYM sh_offset", |f| {
        let cp = f.mem[0x1200..0x1248].to_vec();
        f.mem[0x1250..0x1298].copy_from_slice(&cp);
        f.secs[0].4 = 0x1250;
    });
    chk("no DT_STRTAB", "without DT_STRTAB", |f| f.dyns.retain(|(t, _)| *t != 5));
    chk("no DT_STRSZ", "without DT_STRSZ", |f| f.dyns.retain(|(t, _)| *t != 10));
    chk("str sh_addr", "strtab sh_addr", |f| f.secs[1].3 = 0x1304);
    chk("str sh_size", "strtab sh_size", |f| f.secs[1].5 = 9);
    chk("sysv nbuckets=0", "DT_HASH nbuckets must be non-zero", |f| put_u32(&mut f.mem, 0x1400, 0));
    chk("sysv nchain>cnt", "truncated below DT_HASH nchain", |f| put_u32(&mut f.mem, 0x1404, 4));
    chk("sysv idx oob", "DT_HASH entry 3 exceeds", |f| put_u32(&mut f.mem, 0x1408, 3));
    chk("gnu nbuckets=0", "DT_GNU_HASH nbuckets", |f| put_u32(&mut f.mem, 0x1500, 0));
    chk("gnu bloom=0", "DT_GNU_HASH bloom_size", |f| put_u32(&mut f.mem, 0x1508, 0));
    chk("gnu b<symoff", "bucket symbol 1 < symoffset 2", |f| {
        put_u32(&mut f.mem, 0x1504, 2);
        put_u32(&mut f.mem, 0x1518, 1);
    });
    chk("gnu count<min", "truncated below DT_GNU_HASH minimum 4", |f| {
        put_u32(&mut f.mem, 0x151c, 0);
        put_u32(&mut f.mem, 0x1520, 0);
        put_u32(&mut f.mem, 0x1524, 1);
    });
}

#[test]
fn rela_jmprel_relr_widths_and_section_relocs() {
    let mut mem = vec![0u8; 0x3000];
    mem[0x1300..0x1308].copy_from_slice(b"\0sym\0cp\0");
    write_sym(&mut mem, 0x1218, 1, 0x12, 1, 8);
    write_sym(&mut mem, 0x1230, 5, 0x11, 1, 32);
    write_sym(&mut mem, 0x1248, 5, 0x11, 1, 0);
    write_rela(&mut mem, 0x1400, 0x4000, 0, 0, 0);
    write_rela(&mut mem, 0x1418, 0x4010, 1, R_X86_64_TLSDESC, 0);
    write_rela(&mut mem, 0x1430, 0x4020, 2, R_X86_64_COPY, 0);
    write_rela(&mut mem, 0x1460, 0x4040, 1, R_X86_64_JUMP_SLOT, 0);
    put_u64(&mut mem, 0x1480, 0x4100);
    put_u64(&mut mem, 0x1488, ((1u64 << 0) | (1u64 << 2) | (1u64 << 62)) << 1 | 1);
    put_u64(&mut mem, 0x1490, 2 | 1);
    put_u64(&mut mem, 0x1500, 0x4500);
    put_u64(&mut mem, 0x1508, (1u64 << 32) | u64::from(R_AARCH64_TLSDESC));
    write_rela(&mut mem, 0x1520, 0x4600, 1, R_X86_64_RELATIVE, 0);
    put_u64(&mut mem, 0x1540, 0x4700);
    put_u64(&mut mem, 0x1548, 0x4100);
    write_rela(&mut mem, 0x1560, 0x4800, 1, R_X86_64_JUMP_SLOT, 0);

    let mut d_ents = vec![(6, 0x1200), (5, 0x1300), (10, 16), (11, 24), (7, 0x1400), (8, 72)];
    d_ents.extend_from_slice(&[(9, 24), (23, 0x1460), (2, 24), (20, 7), (36, 0x1480), (35, 24)]);
    d_ents.extend_from_slice(&[(37, 8), (0, 0)]);
    let secs = [
        sec_alloc(".dynsym", SHT_DYNSYM, 0x1200, 96, 3, 24),
        sec_alloc(".dynstr", SHT_STRTAB, 0x1300, 16, 0, 0),
        sec_alloc(".rel.alloc", SHT_REL, 0x1500, 16, 2, 16),
        sec_alloc(".relr.alloc", SHT_RELR, 0x1540, 16, 0, 8),
        sec_alloc(".rela.alloc", SHT_RELA, 0x1560, 24, 2, 24),
        Sec(".rela.debug", SHT_RELA, 0, 0, 0x1520, 24, 2, 24),
    ];
    let ok_elf = dyn_elf(EM_X86_64, &d_ents, &secs, &mut mem.clone());
    let info = Elf64::parse(&ok_elf).unwrap().parse_dynamic_info().unwrap();
    let rt = &info.runtime_relocs;
    assert_eq!(rt.len(), 8);
    assert_eq!((rt[0].r_offset, rt[0].width, rt[0].source.as_str()), (0x4010, 16, "DT_RELA"));
    assert_eq!((rt[1].r_offset, rt[1].width), (0x4020, 32));
    assert_eq!((rt[2].r_offset, rt[2].source.as_str()), (0x4040, "DT_JMPREL"));
    let got: Vec<_> = rt[3..].iter().map(|r| (r.r_offset, r.r_type, r.from_relr)).collect();
    assert_eq!(got.len(), 5);
    assert!(got.iter().all(|(_, ty, flag)| *ty == R_X86_64_RELATIVE && *flag));
    assert_eq!((got[0].0, got[1].0, got[2].0), (0x4100, 0x4108, 0x4118));
    assert_eq!((got[3].0, got[4].0), (0x4108 + 62 * 8, 0x4108 + 63 * 8));
    let sr = &info.section_relocs;
    assert_eq!((sr.len(), info.all_relocs().count()), (3, 11));
    assert_eq!(sr.iter().map(|r| r.r_offset).collect::<Vec<_>>(), [0x4500, 0x4700, 0x4800]);
    assert_eq!(
        (sr[0].width, sr[0].source.as_str(), sr[0].r_addend, sr[0].r_type),
        (8, ".rel.alloc", 0, R_AARCH64_TLSDESC)
    );

    let x86 = |lbl: &str, base: &[u8], ents: &[(i64, u64)], ndl: &str| {
        expect_err(lbl, &dyn_elf(EM_X86_64, ents, &secs[..2], &mut base.to_vec()), ndl);
    };
    let mut cp0 = mem.clone();
    write_rela(&mut cp0, 0x1430, 0x4020, 3, R_X86_64_COPY, 0);
    let mut a64_0 = mem.clone();
    write_rela(&mut a64_0, 0x1430, 0x4020, 3, R_AARCH64_COPY, 0);
    let mut oob = mem.clone();
    write_rela(&mut oob, 0x1418, 0x4010, 4, R_X86_64_JUMP_SLOT, 0);

    let sym_rel = [(6, 0x1200), (5, 0x1300), (10, 16), (7, 0x1430), (8, 24), (0, 0)];
    let bad_ent = [(6, 0x1200), (5, 0x1300), (10, 16), (11, 32), (7, 0x1418), (8, 24), (0, 0)];
    let bad_idx = [(6, 0x1200), (5, 0x1300), (10, 16), (7, 0x1418), (8, 24), (0, 0)];
    x86("syment", &mem, &bad_ent, "DT_SYMENT 32");
    x86("sym oob", &oob, &bad_idx, "size 96");
    x86("no relasz", &mem, &[(7, 0x1400), (0, 0)], "without DT_RELASZ");
    x86("bad relaent", &mem, &[(7, 0x1400), (8, 25), (9, 24), (0, 0)], "DT_RELAENT");
    x86("no pltrelsz", &mem, &[(23, 0x1460), (20, 7), (0, 0)], "without DT_PLTRELSZ");
    x86("no pltrel", &mem, &[(23, 0x1460), (2, 24), (0, 0)], "without DT_PLTREL");
    x86("bad pltrel", &mem, &[(23, 0x1460), (2, 24), (20, 17), (0, 0)], "DT_PLTREL kind");
    x86("bad pltsz", &mem, &[(23, 0x1460), (2, 16), (20, 7), (0, 0)], "DT_PLTRELSZ");
    x86("no relrsz", &mem, &[(36, 0x1480), (0, 0)], "without DT_RELRSZ");
    x86("bad relrent", &mem, &[(36, 0x1480), (35, 16), (37, 16), (0, 0)], "DT_RELRENT");
    x86("bitmap 1st", &mem, &[(36, 0x1488), (35, 8), (0, 0)], "before any base");
    x86("copy zero", &cp0, &sym_rel, "st_size");
    expect_err("a64 copy 0", &dyn_elf(EM_AARCH64, &sym_rel, &secs[..2], &mut a64_0), "st_size");

    let bad_rela =
        build_elf(EM_X86_64, &[], &[sec_alloc(".bad", SHT_RELA, 0x1400, 20, 0, 24)], &mem);
    assert!(Elf64::parse(&bad_rela).unwrap_err().contains("multiple of 24"));
    for (label, s_type, sz, needle) in
        [("sec rel", SHT_REL, 12, "multiple of 16"), ("sec relr", SHT_RELR, 4, "multiple of 8")]
    {
        let bad = build_elf(EM_X86_64, &[], &[sec_alloc(".bad", s_type, 0x1400, sz, 0, 0)], &mem);
        expect_err(label, &bad, needle);
    }
    let a64_raw = dyn_elf(EM_AARCH64, &[(36, 0x1480), (35, 8), (0, 0)], &secs[..2], &mut mem);
    let a64 = Elf64::parse(&a64_raw).unwrap();
    assert_eq!(a64.header.arch, Arch::AArch64);
    assert_eq!(a64.parse_dynamic_info().unwrap().runtime_relocs[0].r_type, R_AARCH64_RELATIVE);
}
