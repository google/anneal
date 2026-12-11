#![forbid(unsafe_code)]
//! Zero-dependency pure-Rust ELF64 post-link section & symbol auditor (228 non-blank LOC).
//! Audits .init_array/.preinit_array/.fini_array (incl. PIE R_X86_64_RELATIVE),
//! DT_NEEDED/DT_RPATH/DT_RUNPATH, -Wl,--wrap artifacts, STB_WEAK/STB_GLOBAL/GNU_IFUNC, and .symtab.

use std::collections::{BTreeMap, BTreeSet};
use std::{env, fs, process};

const SHT_SYMTAB: u32 = 2;
const SHT_RELA: u32 = 4;
const SHT_DYNAMIC: u32 = 6;
const SHT_DYNSYM: u32 = 11;
const SHT_INIT_ARRAY: u32 = 14;
const SHT_FINI_ARRAY: u32 = 15;
const SHT_PREINIT_ARRAY: u32 = 16;

const DT_NULL: i64 = 0;
const DT_NEEDED: i64 = 1;
const DT_RPATH: i64 = 15;
const DT_INIT_ARRAYSZ: i64 = 27;
const DT_FINI_ARRAYSZ: i64 = 28;
const DT_RUNPATH: i64 = 29;
const DT_PREINIT_ARRAYSZ: i64 = 33;

const STB_GLOBAL: u8 = 1;
const STB_WEAK: u8 = 2;
const STT_GNU_IFUNC: u8 = 10;
const R_X86_64_RELATIVE: u32 = 8;

struct Shdr { name: String, sh_type: u32, sh_addr: u64, sh_offset: u64, sh_size: u64, sh_link: u32, sh_entsize: u64 }
struct Sym { name: String, bind: u8, sym_type: u8, shndx: u16, value: u64, from_dynsym: bool }

fn r16(b: &[u8], o: usize) -> Result<u16, String> {
    let s = b.get(o..o + 2).ok_or_else(|| "EOF u16".to_string())?;
    Ok(u16::from_le_bytes([s[0], s[1]]))
}
fn r32(b: &[u8], o: usize) -> Result<u32, String> {
    let s = b.get(o..o + 4).ok_or_else(|| "EOF u32".to_string())?;
    Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
}
fn r64(b: &[u8], o: usize) -> Result<u64, String> {
    let s = b.get(o..o + 8).ok_or_else(|| "EOF u64".to_string())?;
    Ok(u64::from_le_bytes(s.try_into().unwrap()))
}
fn cstr(tab: &[u8], off: usize) -> String {
    if off >= tab.len() { return String::new(); }
    let end = tab[off..].iter().position(|&c| c == 0).map_or(tab.len(), |p| off + p);
    String::from_utf8_lossy(&tab[off..end]).into_owned()
}
fn jesc(s: &str) -> String {
    let mut o = String::with_capacity(s.len() + 2);
    o.push('"');
    for ch in s.chars() {
        match ch {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}
fn sec_bytes<'a>(data: &'a [u8], s: &Shdr) -> Result<&'a [u8], String> {
    let a = s.sh_offset as usize;
    let b = a.checked_add(s.sh_size as usize).ok_or_else(|| "section overflow".to_string())?;
    data.get(a..b).ok_or_else(|| format!("section {} OOB", s.name))
}

fn parse_shdrs(data: &[u8]) -> Result<Vec<Shdr>, String> {
    if data.len() < 64 || &data[0..4] != b"\x7fELF" || data[4] != 2 || data[5] != 1 {
        return Err("Expected ELF64 little-endian binary".into());
    }
    let (shoff, shent, shnum, shstr) = (r64(data, 40)? as usize, r16(data, 58)? as usize, r16(data, 60)? as usize, r16(data, 62)? as usize);
    if shoff == 0 || shnum == 0 || shent < 64 { return Err("Missing section header table".into()); }
    let mut raw = Vec::with_capacity(shnum);
    for i in 0..shnum {
        let p = shoff.checked_add(i * shent).ok_or_else(|| "shdr overflow".to_string())?;
        raw.push((r32(data, p)? as usize, r32(data, p + 4)?, r64(data, p + 16)?, r64(data, p + 24)?, r64(data, p + 32)?, r32(data, p + 40)?, r64(data, p + 56)?));
    }
    let shstr_b = raw.get(shstr).and_then(|t| data.get(t.3 as usize..(t.3 + t.4) as usize)).unwrap_or(&[]);
    Ok(raw.into_iter().map(|t| Shdr { name: cstr(shstr_b, t.0), sh_type: t.1, sh_addr: t.2, sh_offset: t.3, sh_size: t.4, sh_link: t.5, sh_entsize: t.6 }).collect())
}

fn parse_syms(data: &[u8], shdrs: &[Shdr], idx: usize, from_dynsym: bool) -> Result<Vec<Sym>, String> {
    let s = &shdrs[idx];
    let st_hdr = shdrs.get(s.sh_link as usize).ok_or_else(|| "bad symtab sh_link".to_string())?;
    let strtab = sec_bytes(data, st_hdr)?;
    let bytes = sec_bytes(data, s)?;
    let entsz = (s.sh_entsize as usize).max(24);
    let mut out = Vec::new();
    let mut off = 0;
    while off + 24 <= bytes.len() {
        let name = cstr(strtab, r32(bytes, off)? as usize);
        let info = bytes[off + 4];
        if !name.is_empty() {
            out.push(Sym { name, bind: info >> 4, sym_type: info & 0xf, shndx: r16(bytes, off + 6)?, value: r64(bytes, off + 8)?, from_dynsym });
        }
        off += entsz;
    }
    Ok(out)
}

fn parse_rel_addends(data: &[u8], shdrs: &[Shdr]) -> Result<BTreeMap<u64, u64>, String> {
    let mut map = BTreeMap::new();
    for s in shdrs.iter().filter(|s| s.sh_type == SHT_RELA) {
        let bytes = sec_bytes(data, s)?;
        let entsz = (s.sh_entsize as usize).max(24);
        let mut off = 0;
        while off + 24 <= bytes.len() {
            if (r64(bytes, off + 8)? as u32) == R_X86_64_RELATIVE {
                map.insert(r64(bytes, off)?, r64(bytes, off + 16)?);
            }
            off += entsz;
        }
    }
    Ok(map)
}

fn parse_ptr_array(data: &[u8], shdrs: &[Shdr], sh_type: u32, relas: &BTreeMap<u64, u64>, a2s: &BTreeMap<u64, String>) -> Result<Vec<(u64, String)>, String> {
    let mut out = Vec::new();
    for s in shdrs.iter().filter(|s| s.sh_type == sh_type) {
        let bytes = sec_bytes(data, s)?;
        for i in 0..(bytes.len() / 8) {
            let va = s.sh_addr + (i as u64) * 8;
            let tgt = relas.get(&va).copied().unwrap_or(r64(bytes, i * 8)?);
            out.push((tgt, a2s.get(&tgt).cloned().unwrap_or_else(|| "<unresolved>".into())));
        }
    }
    Ok(out)
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        eprintln!("Usage: elf_postlink_audit <elf64> [--max-init-array N] [--max-fini-array N] [--max-preinit-array N] [--allow-needed LIB] [--forbid-rpath] [--forbid-wrap] [--require-symtab] [--forbid-symbol SYM] [--allow-defined-global SYM] [--forbid-weak-defined]");
        process::exit(1);
    }
    let path = &args[1];
    let (mut max_init, mut max_fini, mut max_preinit) = (1usize, 1usize, 0usize);
    let (mut forbid_rpath, mut forbid_wrap, mut require_symtab, mut enforce_globals, mut forbid_weak) = (false, false, false, false, false);
    let (mut allow_needed, mut forbid_syms, mut allow_globals) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--max-init-array" => { i += 1; max_init = args[i].parse().unwrap(); }
            "--max-fini-array" => { i += 1; max_fini = args[i].parse().unwrap(); }
            "--max-preinit-array" => { i += 1; max_preinit = args[i].parse().unwrap(); }
            "--allow-needed" => { i += 1; allow_needed.insert(args[i].clone()); }
            "--forbid-rpath" => forbid_rpath = true,
            "--forbid-wrap" => forbid_wrap = true,
            "--require-symtab" => require_symtab = true,
            "--forbid-symbol" => { i += 1; forbid_syms.insert(args[i].clone()); }
            "--allow-defined-global" => { i += 1; enforce_globals = true; allow_globals.insert(args[i].clone()); }
            "--forbid-weak-defined" => forbid_weak = true,
            other => { eprintln!("Unknown flag: {other}"); process::exit(1); }
        }
        i += 1;
    }

    let data = fs::read(path).unwrap_or_else(|e| { eprintln!("read: {e}"); process::exit(1); });
    let shdrs = parse_shdrs(&data).unwrap_or_else(|e| { eprintln!("parse: {e}"); process::exit(1); });
    let (mut has_symtab, mut syms) = (false, Vec::new());
    for (idx, s) in shdrs.iter().enumerate() {
        if s.sh_type == SHT_SYMTAB { has_symtab = true; syms.extend(parse_syms(&data, &shdrs, idx, false).unwrap()); }
        else if s.sh_type == SHT_DYNSYM { syms.extend(parse_syms(&data, &shdrs, idx, true).unwrap()); }
    }
    let mut a2s = BTreeMap::new();
    for s in &syms {
        if s.shndx != 0 && s.value != 0 { a2s.entry(s.value).or_insert_with(|| s.name.clone()); }
    }
    let relas = parse_rel_addends(&data, &shdrs).unwrap();
    let init_arr = parse_ptr_array(&data, &shdrs, SHT_INIT_ARRAY, &relas, &a2s).unwrap();
    let fini_arr = parse_ptr_array(&data, &shdrs, SHT_FINI_ARRAY, &relas, &a2s).unwrap();
    let preinit_arr = parse_ptr_array(&data, &shdrs, SHT_PREINIT_ARRAY, &relas, &a2s).unwrap();

    let (mut needed, mut rpaths) = (Vec::new(), Vec::new());
    let (mut dt_init, mut dt_fini, mut dt_preinit) = (0u64, 0u64, 0u64);
    for s in shdrs.iter().filter(|s| s.sh_type == SHT_DYNAMIC) {
        let strtab = sec_bytes(&data, &shdrs[s.sh_link as usize]).unwrap();
        let bytes = sec_bytes(&data, s).unwrap();
        let mut off = 0;
        while off + 16 <= bytes.len() {
            let (tag, val) = (r64(bytes, off).unwrap() as i64, r64(bytes, off + 8).unwrap());
            match tag {
                DT_NULL => break,
                DT_NEEDED => needed.push(cstr(strtab, val as usize)),
                DT_RPATH | DT_RUNPATH => rpaths.push(cstr(strtab, val as usize)),
                DT_INIT_ARRAYSZ => dt_init = val,
                DT_FINI_ARRAYSZ => dt_fini = val,
                DT_PREINIT_ARRAYSZ => dt_preinit = val,
                _ => {}
            }
            off += 16;
        }
    }

    let mut violations = Vec::new();
    if require_symtab && !has_symtab { violations.push("missing_symtab".into()); }
    if init_arr.len() > max_init || (dt_init as usize / 8) > max_init {
        violations.push(format!("init_array_exceeded: count={} dt={} max={max_init}", init_arr.len(), dt_init / 8));
    }
    if fini_arr.len() > max_fini || (dt_fini as usize / 8) > max_fini {
        violations.push(format!("fini_array_exceeded: count={} dt={} max={max_fini}", fini_arr.len(), dt_fini / 8));
    }
    if preinit_arr.len() > max_preinit || (dt_preinit as usize / 8) > max_preinit {
        violations.push(format!("preinit_array_exceeded: count={} dt={} max={max_preinit}", preinit_arr.len(), dt_preinit / 8));
    }
    if !allow_needed.is_empty() {
        for lib in &needed {
            if !allow_needed.contains(lib) { violations.push(format!("unexpected_dt_needed:{lib}")); }
        }
    }
    if forbid_rpath && !rpaths.is_empty() { violations.push(format!("forbidden_rpath:{}", rpaths.join(","))); }

    let (mut wraps, mut weaks, mut ifuncs, mut unexp_g) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    for s in &syms {
        if forbid_wrap && (s.name.starts_with("__wrap_") || s.name.starts_with("__real_")) {
            wraps.insert(format!("{}({})", s.name, if s.from_dynsym { "dynsym" } else { "symtab" }));
        }
        if s.shndx != 0 {
            if forbid_syms.contains(&s.name) { violations.push(format!("forbidden_symbol:{}", s.name)); }
            if s.sym_type == STT_GNU_IFUNC { ifuncs.insert(s.name.clone()); }
            if s.bind == STB_WEAK { weaks.insert(s.name.clone()); }
            if enforce_globals && (s.bind == STB_GLOBAL || s.bind == STB_WEAK) && !allow_globals.contains(&s.name) {
                unexp_g.insert(s.name.clone());
            }
        }
    }
    for w in &wraps { violations.push(format!("wrap_artifact:{w}")); }
    if forbid_weak { for w in &weaks { violations.push(format!("weak_defined:{w}")); } }
    for u in &unexp_g { violations.push(format!("unexpected_global:{u}")); }
    for f in &ifuncs { violations.push(format!("gnu_ifunc:{f}")); }

    let fa = |a: &[(u64, String)]| format!("[{}]", a.iter().map(|(v, n)| format!("{{\"addr\":\"0x{v:x}\",\"sym\":{}}}", jesc(n))).collect::<Vec<_>>().join(","));
    let fs = |v: &[String]| format!("[{}]", v.iter().map(|s| jesc(s)).collect::<Vec<_>>().join(","));
    println!(
        "{{\"path\":{},\"has_symtab\":{has_symtab},\"dt_needed\":{},\"rpaths\":{},\"init_array\":{},\"fini_array\":{},\"preinit_array\":{},\"violations\":{},\"status\":{}}}",
        jesc(path), fs(&needed), fs(&rpaths), fa(&init_arr), fa(&fini_arr), fa(&preinit_arr), fs(&violations),
        if violations.is_empty() { "\"PASS\"" } else { "\"FAIL\"" }
    );
    if !violations.is_empty() { process::exit(2); }
}
