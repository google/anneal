// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Post-link mixed-ELF64 audit engine: byte-fidelity, allowlisted relocations,
//! `.rodata` hash verification, `--icf` aliasing detection, dynamic-relocation
//! protection, image hardening, and forbidden syscall-instruction scanning.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use anneal_lower_common::digest::sha256_hex;
use serde::{Deserialize, Serialize};

use crate::{
    elf::{
        Arch, DynReloc, DynamicInfo, Elf64, ElfType, GnuProperties, Rela, SectionHeader,
        StackSizeEntry, Symbol, PF_R, PF_W, PF_X, PT_GNU_RELRO, PT_GNU_STACK, PT_LOAD,
        R_AARCH64_ADD_ABS_LO12_NC, R_AARCH64_ADR_PREL_PG_HI21, R_AARCH64_CALL26, R_AARCH64_JUMP26,
        R_X86_64_GLOB_DAT, R_X86_64_GOTPCREL, R_X86_64_GOTPCRELX, R_X86_64_GOTTPOFF,
        R_X86_64_JUMP_SLOT, R_X86_64_PC32, R_X86_64_PLT32, R_X86_64_RELATIVE,
        R_X86_64_REX_GOTPCRELX, SHF_ALLOC, SHF_COMPRESSED, SHF_EXECINSTR, SHF_MERGE, SHF_STRINGS,
        SHF_WRITE, SHN_UNDEF, SHT_CREL, SHT_LLVM_LTO, SHT_PROGBITS, SHT_REL, SHT_RELR, STB_LOCAL,
        STT_FILE, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE, STT_SECTION, STV_HIDDEN, STV_INTERNAL,
    },
    x86_len::{pc_rel_disp32_bias, rip_rel_pc_bias},
};

pub const SCHEMA_VERSION: u32 = 1;
const PAGE_SIZE_4K: u64 = 0x1000;
const PAGE_SIZE_64K: u64 = 0x1_0000;

#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub schema_version: u32,
    pub symbols: Vec<ManifestSymbol>,
}

#[derive(Debug, Clone, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ManifestSymbol {
    pub name: String,
    #[serde(default)]
    pub object: Option<String>,
    #[serde(default)]
    pub allow_syscalls: bool,
}

#[derive(Debug, Clone, Default)]
pub struct AuditConfig {
    pub allow_missing_gnu_stack: bool,
    pub require_relro: bool,
    pub require_cet_ibt: bool,
    pub require_bti: bool,
    pub require_pac: bool,
    pub max_stack_bytes: Option<u64>,
}

#[derive(Debug, Clone, Serialize)]
pub struct Finding {
    pub code: String,
    pub symbol: Option<String>,
    pub message: String,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct RelroReport {
    pub present: bool,
    pub vaddr: Option<u64>,
    pub memsz: Option<u64>,
    pub effective_end: Option<u64>,
    pub covers_got: Option<bool>,
    pub covers_got_plt: Option<bool>,
    pub covers_dynamic: Option<bool>,
}

#[derive(Debug, Clone, Default, Serialize)]
pub struct StackSizesReport {
    pub present: bool,
    pub entry_count: usize,
    pub max_image_stack_bytes: Option<u64>,
    pub max_verified_stack_bytes: Option<u64>,
    pub verified_entries: Vec<StackSizeEntry>,
}

#[derive(Debug, Clone, Serialize)]
pub struct SymbolAudit {
    pub name: String,
    pub object: String,
    pub linked_va: Option<u64>,
    pub size: u64,
    pub relocations_checked: usize,
    pub ok: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct RodataCheck {
    pub symbol: String,
    pub target: String,
    pub linked_va: u64,
    pub len: usize,
    pub sha256: String,
    pub ok: bool,
}

#[derive(Debug, Clone, Serialize)]
pub struct AuditReport {
    pub schema_version: u32,
    pub verdict: String,
    pub arch: Arch,
    pub elf_type: ElfType,
    pub wx_ok: bool,
    pub gnu_stack_ok: bool,
    pub relro: RelroReport,
    pub gnu_properties: GnuProperties,
    pub stack_sizes: StackSizesReport,
    pub symbols: Vec<SymbolAudit>,
    pub rodata_checks: Vec<RodataCheck>,
    pub findings: Vec<Finding>,
}

impl AuditReport {
    pub fn passed(&self) -> bool {
        self.findings.is_empty()
    }
}

/// Named pre-link `.o` input bytes for in-memory or file-based auditing.
pub struct ObjectInput<'a> {
    pub label: String,
    pub bytes: &'a [u8],
}

enum RodataOrigin<'a> {
    None,
    Ambiguous(String),
    Found { obj_idx: usize, obj: &'a Elf64<'a>, sym: &'a Symbol },
}

struct VerifiedRodataRange {
    linked_va: u64,
    linked_end: u64,
    obj_idx: usize,
    shndx: u32,
    obj_off: u64,
    len: u64,
    name: String,
}

fn push_finding(
    findings: &mut Vec<Finding>,
    code: &str,
    sym: Option<&str>,
    msg: impl Into<String>,
) {
    findings.push(Finding {
        code: code.to_owned(),
        symbol: sym.map(str::to_owned),
        message: msg.into(),
    });
}

fn sym_fail(name: &str, object: &str, linked_va: Option<u64>, size: u64) -> SymbolAudit {
    SymbolAudit {
        name: name.to_owned(),
        object: object.to_owned(),
        linked_va,
        size,
        relocations_checked: 0,
        ok: false,
    }
}

/// Run the full post-link audit over a linked ELF64 image, pre-link `.o`
/// objects, and verified symbol manifest.
pub fn audit_elf(
    linked_bytes: &[u8],
    object_inputs: &[ObjectInput<'_>],
    manifest: &Manifest,
    config: &AuditConfig,
) -> Result<AuditReport, String> {
    let linked = Elf64::parse(linked_bytes)?;
    if linked.header.e_type == ElfType::Rel {
        return Err("linked input is ET_REL; expected ET_EXEC or ET_DYN".to_owned());
    }

    let mut findings = Vec::new();
    if manifest.schema_version != SCHEMA_VERSION {
        push_finding(
            &mut findings,
            "MANIFEST_INVALID",
            None,
            format!(
                "unsupported manifest schema_version {} (expected {SCHEMA_VERSION})",
                manifest.schema_version
            ),
        );
    }
    if manifest.symbols.is_empty() {
        push_finding(
            &mut findings,
            "MANIFEST_INVALID",
            None,
            "manifest contains zero verified symbols",
        );
    }
    let mut seen_manifest_symbols = BTreeSet::new();
    for entry in &manifest.symbols {
        if entry.name.is_empty() {
            push_finding(
                &mut findings,
                "MANIFEST_INVALID",
                None,
                "manifest contains an empty symbol name",
            );
        } else if !seen_manifest_symbols.insert(entry.name.as_str()) {
            push_finding(
                &mut findings,
                "MANIFEST_INVALID",
                Some(&entry.name),
                format!("manifest contains duplicate verified symbol `{}`", entry.name),
            );
        }
    }

    // Parse and validate pre-link objects.
    let mut objects = Vec::with_capacity(object_inputs.len());
    for input in object_inputs {
        let obj = Elf64::parse(input.bytes)
            .map_err(|e| format!("failed to parse object `{}`: {e}", input.label))?;
        if obj.header.e_type != ElfType::Rel {
            return Err(format!(
                "object `{}` is {:?}; expected ET_REL",
                input.label, obj.header.e_type
            ));
        }
        if obj.header.arch != linked.header.arch {
            push_finding(
                &mut findings,
                "OBJECT_ARCH_MISMATCH",
                None,
                format!(
                    "object `{}` arch {} does not match linked ELF arch {}",
                    input.label, obj.header.arch, linked.header.arch
                ),
            );
        }
        for sh in &obj.shdrs {
            if is_fat_lto_section(sh) {
                push_finding(
                    &mut findings,
                    "FAT_LTO_OBJECT",
                    None,
                    format!(
                        "object `{}` contains FatLTO/bitcode section `{}`; \
                         post-link audit rejects LTO re-compilation inputs",
                        input.label, sh.name
                    ),
                );
            }
        }
        objects.push((input.label.as_str(), obj));
    }

    // 1. Image, dynamic relocation, and ABI hardening checks.
    let wx_ok = audit_wx(&linked, &mut findings);
    let dyn_info = match linked.parse_dynamic_info() {
        Ok(info) => info,
        Err(e) => {
            push_finding(&mut findings, "DYNAMIC_TABLE_INVALID", None, e);
            DynamicInfo::default()
        }
    };
    if dyn_info.has_textrel {
        push_finding(
            &mut findings,
            "DYNAMIC_TEXTREL_FORBIDDEN",
            None,
            "linked ELF declares DT_TEXTREL/DF_TEXTREL (load-time .text mutation)",
        );
    }
    let gnu_stack_ok = audit_gnu_stack(&linked, config, &mut findings);
    let relro = audit_relro(&linked, &dyn_info, config, &mut findings);
    let gnu_properties = audit_gnu_properties(&linked, config, &mut findings);

    // 2. Per-symbol byte fidelity, relocations, `.rodata`, ICF, and syscalls.
    let mut symbol_audits = Vec::with_capacity(manifest.symbols.len());
    let mut rodata_checks = Vec::new();
    let mut verified_ranges: Vec<(u64, u64, String)> = Vec::new();
    let mut verified_rodata_ranges: Vec<VerifiedRodataRange> = Vec::new();
    let mut verified_vas = BTreeSet::new();

    for entry in &manifest.symbols {
        let audit = audit_one_symbol(
            &linked,
            &dyn_info,
            &relro,
            config.require_relro,
            &objects,
            entry,
            &mut verified_ranges,
            &mut verified_rodata_ranges,
            &mut rodata_checks,
            &mut findings,
        );
        if let Some(va) = audit.linked_va {
            verified_vas.insert(va);
        }
        symbol_audits.push(audit);
    }

    // 3. Reject any dynamic relocation targeting verified `.text` or `.rodata`.
    audit_dynamic_relocs_vs_verified(&dyn_info, &verified_ranges, &rodata_checks, &mut findings);

    // 4. `.stack_sizes` worst-case frame summary and optional bound gate.
    let stack_sizes = audit_stack_sizes(&linked, &verified_vas, config, &mut findings);

    let verdict = if findings.is_empty() { "PASS".to_owned() } else { "FAIL".to_owned() };

    Ok(AuditReport {
        schema_version: SCHEMA_VERSION,
        verdict,
        arch: linked.header.arch,
        elf_type: linked.header.e_type,
        wx_ok,
        gnu_stack_ok,
        relro,
        gnu_properties,
        stack_sizes,
        symbols: symbol_audits,
        rodata_checks,
        findings,
    })
}

fn is_fat_lto_section(sh: &SectionHeader) -> bool {
    sh.sh_type == SHT_LLVM_LTO
        || sh.name == ".llvm.lto"
        || sh.name.starts_with(".llvm.lto.")
        || sh.name.starts_with(".gnu.lto_")
        || sh.name.starts_with(".gnu.debuglto_")
        || sh.name == ".llvmbc"
        || sh.name == ".llvmcmd"
}

fn arch_max_page_size(arch: Arch) -> u64 {
    match arch {
        Arch::X86_64 => PAGE_SIZE_4K,
        Arch::AArch64 => PAGE_SIZE_64K,
    }
}

fn align_up_page(v: u64, page: u64) -> Option<u64> {
    debug_assert!(page.is_power_of_two());
    let rem = v & (page - 1);
    if rem == 0 {
        Some(v)
    } else {
        v.checked_add(page - rem)
    }
}

fn audit_wx(linked: &Elf64<'_>, findings: &mut Vec<Finding>) -> bool {
    let mut ok = true;
    let file_len = linked.raw_bytes().len() as u64;
    let arch_page = arch_max_page_size(linked.header.arch);
    let mut load_count = 0usize;
    let mut page_ranges: Vec<(u64, u64, usize)> = Vec::new();

    for ph in &linked.phdrs {
        if ph.p_type != PT_LOAD {
            continue;
        }
        load_count += 1;
        if (ph.p_flags & PF_W) != 0 && (ph.p_flags & PF_X) != 0 {
            ok = false;
            push_finding(
                findings,
                "WX_VIOLATION",
                None,
                format!("PT_LOAD[{}] at vaddr 0x{:x} has both PF_W and PF_X", ph.index, ph.p_vaddr),
            );
        }
        let file_end_bad = ph.p_offset.checked_add(ph.p_filesz).is_none_or(|end| end > file_len);
        let mem_end = ph.p_vaddr.checked_add(ph.p_memsz);
        if file_end_bad || ph.p_filesz > ph.p_memsz || mem_end.is_none() {
            ok = false;
            push_finding(
                findings,
                "LOAD_SEGMENT_INVALID",
                None,
                format!("PT_LOAD[{}] has invalid file or memory bounds", ph.index),
            );
            continue;
        }
        if ph.p_align > 1 && !ph.p_align.is_power_of_two() {
            ok = false;
            push_finding(
                findings,
                "LOAD_SEGMENT_INVALID",
                None,
                format!("PT_LOAD[{}] p_align 0x{:x} is not a power of two", ph.index, ph.p_align),
            );
            continue;
        }
        let seg_page = arch_page.max(if ph.p_align >= PAGE_SIZE_4K { ph.p_align } else { 1 });
        if (ph.p_vaddr % seg_page) != (ph.p_offset % seg_page) {
            ok = false;
            push_finding(
                findings,
                "LOAD_SEGMENT_INVALID",
                None,
                format!(
                    "PT_LOAD[{}] p_vaddr 0x{:x} and p_offset 0x{:x} are not congruent mod 0x{seg_page:x}",
                    ph.index, ph.p_vaddr, ph.p_offset
                ),
            );
        }
        if ph.p_memsz == 0 {
            continue;
        }
        let page_lo = ph.p_vaddr & !(seg_page - 1);
        let Some(page_hi) = align_up_page(mem_end.unwrap(), seg_page) else {
            ok = false;
            push_finding(
                findings,
                "LOAD_SEGMENT_INVALID",
                None,
                format!("PT_LOAD[{}] page-aligned end overflows u64", ph.index),
            );
            continue;
        };
        for &(other_lo, other_hi, other_idx) in &page_ranges {
            if page_lo < other_hi && other_lo < page_hi {
                ok = false;
                push_finding(
                    findings,
                    "LOAD_SEGMENT_OVERLAP",
                    None,
                    format!(
                        "PT_LOAD[{}] pages [0x{page_lo:x}..0x{page_hi:x}) (granularity 0x{seg_page:x}) \
                         overlap PT_LOAD[{other_idx}] pages [0x{other_lo:x}..0x{other_hi:x})",
                        ph.index
                    ),
                );
            }
        }
        page_ranges.push((page_lo, page_hi, ph.index));
    }

    if load_count == 0 {
        ok = false;
        push_finding(
            findings,
            "LOAD_SEGMENT_INVALID",
            None,
            "linked ELF contains no PT_LOAD segments",
        );
    }
    ok
}

fn audit_dynamic_relocs_vs_verified(
    dyn_info: &DynamicInfo,
    verified_ranges: &[(u64, u64, String)],
    rodata_checks: &[RodataCheck],
    findings: &mut Vec<Finding>,
) {
    for dr in dyn_info.all_relocs() {
        let dr_lo = dr.r_offset;
        let dr_hi = dr_lo.saturating_add(dr.width);
        for (va_lo, va_hi, sym_name) in verified_ranges {
            if dr_lo < *va_hi && *va_lo < dr_hi {
                push_finding(
                    findings,
                    "DYNAMIC_RELOC_MUTATES_VERIFIED",
                    Some(sym_name),
                    format!(
                        "dynamic relocation (type {}, width {} B from `{}`) at 0x{dr_lo:x} \
                         overlaps verified .text [0x{va_lo:x}..0x{va_hi:x})",
                        dr.r_type, dr.width, dr.source
                    ),
                );
            }
        }
        for ro in rodata_checks {
            let ro_lo = ro.linked_va;
            let ro_hi = ro_lo.saturating_add(ro.len as u64);
            if dr_lo < ro_hi && ro_lo < dr_hi {
                push_finding(
                    findings,
                    "DYNAMIC_RELOC_MUTATES_VERIFIED",
                    Some(&ro.symbol),
                    format!(
                        "dynamic relocation (type {}, width {} B from `{}`) at 0x{dr_lo:x} \
                         overlaps verified .rodata `{}` [0x{ro_lo:x}..0x{ro_hi:x})",
                        dr.r_type, dr.width, dr.source, ro.target
                    ),
                );
            }
        }
        if let Some(dyn_ph) = dyn_info.pt_dynamic_phdr {
            let dyn_lo = dyn_ph.p_vaddr;
            let dyn_hi = dyn_lo.saturating_add(dyn_ph.p_memsz);
            if dr_lo < dyn_hi && dyn_lo < dr_hi {
                push_finding(
                    findings,
                    "DYNAMIC_RELOC_MUTATES_VERIFIED",
                    None,
                    format!(
                        "dynamic relocation (type {}, width {} B from `{}`) at 0x{dr_lo:x} \
                         overlaps PT_DYNAMIC [0x{dyn_lo:x}..0x{dyn_hi:x})",
                        dr.r_type, dr.width, dr.source
                    ),
                );
            }
        }
    }
    for (lw_lo, lw_hi, lw_label) in dyn_info.loader_write_ranges() {
        for (va_lo, va_hi, sym_name) in verified_ranges {
            if lw_lo < *va_hi && *va_lo < lw_hi {
                push_finding(
                    findings,
                    "DYNAMIC_RELOC_MUTATES_VERIFIED",
                    Some(sym_name),
                    format!(
                        "loader-written {lw_label} [0x{lw_lo:x}..0x{lw_hi:x}) overlaps \
                         verified .text [0x{va_lo:x}..0x{va_hi:x})"
                    ),
                );
            }
        }
        for ro in rodata_checks {
            let ro_lo = ro.linked_va;
            let ro_hi = ro_lo.saturating_add(ro.len as u64);
            if lw_lo < ro_hi && ro_lo < lw_hi {
                push_finding(
                    findings,
                    "DYNAMIC_RELOC_MUTATES_VERIFIED",
                    Some(&ro.symbol),
                    format!(
                        "loader-written {lw_label} [0x{lw_lo:x}..0x{lw_hi:x}) overlaps \
                         verified .rodata `{}` [0x{ro_lo:x}..0x{ro_hi:x})",
                        ro.target
                    ),
                );
            }
        }
        if let Some(dyn_ph) = dyn_info.pt_dynamic_phdr {
            let dyn_lo = dyn_ph.p_vaddr;
            let dyn_hi = dyn_lo.saturating_add(dyn_ph.p_memsz);
            if lw_lo < dyn_hi && dyn_lo < lw_hi {
                push_finding(
                    findings,
                    "DYNAMIC_RELOC_MUTATES_VERIFIED",
                    None,
                    format!(
                        "loader-written {lw_label} [0x{lw_lo:x}..0x{lw_hi:x}) overlaps \
                         PT_DYNAMIC [0x{dyn_lo:x}..0x{dyn_hi:x})"
                    ),
                );
            }
        }
    }
}

fn audit_gnu_stack(linked: &Elf64<'_>, config: &AuditConfig, findings: &mut Vec<Finding>) -> bool {
    let stacks: Vec<_> = linked.phdrs.iter().filter(|p| p.p_type == PT_GNU_STACK).collect();
    if stacks.is_empty() {
        if config.allow_missing_gnu_stack {
            return true;
        }
        push_finding(
            findings,
            "GNU_STACK_MISSING",
            None,
            "PT_GNU_STACK program header is missing \
             (pass --allow-missing-gnu-stack to opt out)",
        );
        return false;
    }
    if stacks.len() > 1 {
        push_finding(
            findings,
            "GNU_STACK_DUPLICATE",
            None,
            format!("found {} PT_GNU_STACK program headers", stacks.len()),
        );
        return false;
    }
    if (stacks[0].p_flags & PF_X) != 0 {
        push_finding(
            findings,
            "GNU_STACK_EXECUTABLE",
            None,
            format!("PT_GNU_STACK has PF_X set (p_flags=0x{:x})", stacks[0].p_flags),
        );
        return false;
    }
    true
}

fn range_covered_by(vaddr: u64, size: u64, start: u64, end: u64) -> bool {
    vaddr >= start && vaddr.checked_add(size).is_some_and(|r_end| r_end <= end)
}

fn audit_relro(
    linked: &Elf64<'_>,
    dyn_info: &DynamicInfo,
    config: &AuditConfig,
    findings: &mut Vec<Finding>,
) -> RelroReport {
    let relros: Vec<_> = linked.phdrs.iter().filter(|p| p.p_type == PT_GNU_RELRO).collect();
    if relros.is_empty() {
        if config.require_relro {
            push_finding(
                findings,
                "RELRO_MISSING",
                None,
                "PT_GNU_RELRO program header is missing (--require-relro)",
            );
        }
        return RelroReport::default();
    }
    if relros.len() > 1 {
        push_finding(
            findings,
            "RELRO_DUPLICATE",
            None,
            format!("found {} PT_GNU_RELRO program headers", relros.len()),
        );
        return RelroReport::default();
    }
    let relro = relros[0];
    let Some(raw_end) = relro.p_vaddr.checked_add(relro.p_memsz) else {
        push_finding(findings, "RELRO_INVALID", None, "PT_GNU_RELRO range overflows u64");
        return RelroReport::default();
    };
    let containing_load = linked.phdrs.iter().find(|p| {
        p.p_type == PT_LOAD
            && relro.p_vaddr >= p.p_vaddr
            && p.p_vaddr.checked_add(p.p_memsz).is_some_and(|seg_end| raw_end <= seg_end)
    });

    // Conservative worst-case runtime page-size downward rounding: glibc and
    // musl round `p_vaddr + p_memsz` down to the runtime page size (4 KiB on
    // x86-64, up to 64 KiB on AArch64, and up to the containing PT_LOAD's
    // `p_align`).
    let arch_max_page = arch_max_page_size(linked.header.arch);
    let load_align = containing_load
        .map(|p| p.p_align)
        .filter(|&a| a >= PAGE_SIZE_4K && a.is_power_of_two())
        .unwrap_or(PAGE_SIZE_4K);
    let relro_page = arch_max_page.max(load_align);
    let effective_end = raw_end & !(relro_page - 1);

    if relro.p_memsz == 0 || effective_end <= relro.p_vaddr || containing_load.is_none() {
        push_finding(
            findings,
            "RELRO_INVALID",
            None,
            format!(
                "PT_GNU_RELRO [0x{:x}..0x{raw_end:x}) (page-rounded end 0x{effective_end:x}, \
                 granularity 0x{relro_page:x}) protects 0 bytes or lies outside PT_LOAD",
                relro.p_vaddr
            ),
        );
    }

    // Check ALL non-empty matching sections (never only the first).
    let covers_all_sections = |sec_name: &str| {
        let secs: Vec<&SectionHeader> =
            linked.shdrs.iter().filter(|s| s.name == sec_name && s.sh_size > 0).collect();
        if secs.is_empty() {
            None
        } else {
            Some(
                secs.iter()
                    .all(|s| range_covered_by(s.sh_addr, s.sh_size, relro.p_vaddr, effective_end)),
            )
        }
    };
    let covers_got = covers_all_sections(".got");
    let covers_got_plt = covers_all_sections(".got.plt");

    // Check runtime PT_DYNAMIC program header coverage directly (not just the
    // optional `.dynamic` section header).
    let pt_dyn_covered = dyn_info
        .pt_dynamic_phdr
        .map(|ph| range_covered_by(ph.p_vaddr, ph.p_memsz, relro.p_vaddr, effective_end));
    let sec_dyn_covered = covers_all_sections(".dynamic");
    let covers_dynamic = match (pt_dyn_covered, sec_dyn_covered) {
        (Some(a), Some(b)) => Some(a && b),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    };

    if config.require_relro {
        if covers_got == Some(false) || (dyn_info.has_pt_dynamic && covers_got.is_none()) {
            push_finding(
                findings,
                "RELRO_GOT_UNCOVERED",
                None,
                ".got section is missing or not covered by page-rounded PT_GNU_RELRO",
            );
        }
        if dyn_info.has_bind_now && covers_got_plt == Some(false) {
            push_finding(
                findings,
                "RELRO_GOT_UNCOVERED",
                None,
                ".got.plt is not covered by page-rounded PT_GNU_RELRO under BIND_NOW",
            );
        }
        if covers_dynamic == Some(false)
            || (dyn_info.has_pt_dynamic && pt_dyn_covered != Some(true))
        {
            push_finding(
                findings,
                "RELRO_DYNAMIC_UNCOVERED",
                None,
                "PT_DYNAMIC / .dynamic is not covered by page-rounded PT_GNU_RELRO",
            );
        }
    }
    RelroReport {
        present: true,
        vaddr: Some(relro.p_vaddr),
        memsz: Some(relro.p_memsz),
        effective_end: Some(effective_end),
        covers_got,
        covers_got_plt,
        covers_dynamic,
    }
}

fn audit_gnu_properties(
    linked: &Elf64<'_>,
    config: &AuditConfig,
    findings: &mut Vec<Finding>,
) -> GnuProperties {
    let props = match linked.parse_gnu_properties() {
        Ok(p) => p,
        Err(e) => {
            push_finding(findings, "GNU_PROPERTY_PARSE_ERROR", None, e);
            return GnuProperties::default();
        }
    };
    if config.require_cet_ibt
        && (linked.header.arch != Arch::X86_64 || !props.pt_gnu_property_present || !props.x86_ibt)
    {
        push_finding(
            findings,
            "CET_IBT_MISSING",
            None,
            "required PT_GNU_PROPERTY GNU_PROPERTY_X86_FEATURE_1_IBT flag is absent",
        );
    }
    if config.require_bti
        && (linked.header.arch != Arch::AArch64
            || !props.pt_gnu_property_present
            || !props.aarch64_bti)
    {
        push_finding(
            findings,
            "AARCH64_BTI_MISSING",
            None,
            "required PT_GNU_PROPERTY GNU_PROPERTY_AARCH64_FEATURE_1_BTI flag is absent",
        );
    }
    if config.require_pac
        && (linked.header.arch != Arch::AArch64
            || !props.pt_gnu_property_present
            || !props.aarch64_pac)
    {
        push_finding(
            findings,
            "AARCH64_PAC_MISSING",
            None,
            "required PT_GNU_PROPERTY GNU_PROPERTY_AARCH64_FEATURE_1_PAC flag is absent",
        );
    }
    props
}

fn audit_stack_sizes(
    linked: &Elf64<'_>,
    verified_vas: &BTreeSet<u64>,
    config: &AuditConfig,
    findings: &mut Vec<Finding>,
) -> StackSizesReport {
    let parsed = match linked.parse_stack_sizes() {
        Ok(v) => v,
        Err(e) => {
            push_finding(findings, "STACK_SIZES_PARSE_ERROR", None, e);
            return StackSizesReport::default();
        }
    };
    let Some(entries) = parsed else {
        if let Some(limit) = config.max_stack_bytes {
            push_finding(
                findings,
                "STACK_SIZES_MISSING",
                None,
                format!("--max-stack-bytes {limit} requested, but .stack_sizes section is absent"),
            );
        }
        return StackSizesReport::default();
    };
    let max_image = entries.iter().map(|e| e.stack_bytes).max();
    let verified_entries: Vec<StackSizeEntry> =
        entries.iter().filter(|e| verified_vas.contains(&e.func_addr)).cloned().collect();
    let max_verified = verified_entries.iter().map(|e| e.stack_bytes).max();

    if let Some(limit) = config.max_stack_bytes {
        let mut covered = BTreeSet::new();
        for entry in &verified_entries {
            covered.insert(entry.func_addr);
            if entry.stack_bytes > limit {
                push_finding(
                    findings,
                    "STACK_SIZE_EXCEEDED",
                    entry.symbol.as_deref(),
                    format!(
                        "stack frame {} B at 0x{:x} exceeds --max-stack-bytes {limit}",
                        entry.stack_bytes, entry.func_addr
                    ),
                );
            }
        }
        for &va in verified_vas {
            if !covered.contains(&va) {
                push_finding(
                    findings,
                    "STACK_SIZES_MISSING",
                    None,
                    format!(
                        "verified symbol at 0x{va:x} has no .stack_sizes entry \
                         under --max-stack-bytes {limit}"
                    ),
                );
            }
        }
    }

    StackSizesReport {
        present: true,
        entry_count: entries.len(),
        max_image_stack_bytes: max_image,
        max_verified_stack_bytes: max_verified,
        verified_entries,
    }
}

fn object_label_matches(label: &str, filter: &str) -> bool {
    if label == filter {
        return true;
    }
    Path::new(label).file_name().and_then(|n| n.to_str()).is_some_and(|base| base == filter)
}

/// AAELF64 mapping symbols (`$x`, `$d`, `$x.*`, `$d.*`) are strictly local,
/// zero-size `STT_NOTYPE` markers in `.symtab` (never `.dynsym` or ARM32
/// `$a`/`$t`).
fn is_aarch64_mapping_symbol(arch: Arch, sym: &Symbol, from_dynsym: bool) -> bool {
    arch == Arch::AArch64
        && !from_dynsym
        && sym.bind() == STB_LOCAL
        && sym.sym_type() == STT_NOTYPE
        && sym.st_size == 0
        && (matches!(sym.name.as_str(), "$x" | "$d")
            || sym.name.starts_with("$x.")
            || sym.name.starts_with("$d."))
}

/// Whether a pre-link non-local symbol has `STV_HIDDEN` or `STV_INTERNAL`
/// visibility, which ELF gABI linkers (`lld`, GNU `ld -shared`) demote to
/// `STB_LOCAL` and exclude from `.dynsym`.
fn sym_is_hidden_or_internal(sym: &Symbol) -> bool {
    sym.bind() != STB_LOCAL && matches!(sym.st_other & 0x3, STV_INTERNAL | STV_HIDDEN)
}

/// Whether a pre-link symbol is non-exported (either `STB_LOCAL` or
/// `STV_HIDDEN`/`STV_INTERNAL`, never expected in `.dynsym`).
fn sym_allows_linked_local(sym: &Symbol) -> bool {
    sym.bind() == STB_LOCAL || sym_is_hidden_or_internal(sym)
}

/// Whether a linked `.symtab` symbol's binding is compatible with a pre-link
/// symbol under ELF gABI visibility rules:
/// - `STB_LOCAL` pre-link -> must be `STB_LOCAL`.
/// - Non-local `STV_HIDDEN`/`STV_INTERNAL` -> may be demoted to `STB_LOCAL`
///   or kept non-local in `.symtab`.
/// - Non-local `STV_DEFAULT`/`STV_PROTECTED` -> must remain non-local.
fn linked_symtab_bind_compatible(prelink_sym: &Symbol, linked_sym: &Symbol) -> bool {
    let linked_local = linked_sym.bind() == STB_LOCAL;
    if prelink_sym.bind() == STB_LOCAL {
        linked_local
    } else if sym_is_hidden_or_internal(prelink_sym) {
        true
    } else {
        !linked_local
    }
}

#[allow(clippy::too_many_arguments)]
fn audit_one_symbol(
    linked: &Elf64<'_>,
    dyn_info: &DynamicInfo,
    relro: &RelroReport,
    require_relro: bool,
    objects: &[(&str, Elf64<'_>)],
    entry: &ManifestSymbol,
    verified_ranges: &mut Vec<(u64, u64, String)>,
    verified_rodata_ranges: &mut Vec<VerifiedRodataRange>,
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) -> SymbolAudit {
    let start_findings = findings.len();

    // Locate symbol uniquely across matching pre-link objects.
    let mut matches: Vec<(usize, &str, &Elf64<'_>, &Symbol)> = Vec::new();
    for (obj_idx, (label, obj)) in objects.iter().enumerate() {
        if let Some(filter) = entry.object.as_deref() {
            if !object_label_matches(label, filter) {
                continue;
            }
        }
        for sym in &obj.symbols {
            if sym.name == entry.name && sym.is_defined() {
                matches.push((obj_idx, label, obj, sym));
            }
        }
    }
    if matches.is_empty() {
        push_finding(
            findings,
            "SYMBOL_MISSING_IN_OBJECT",
            Some(&entry.name),
            format!("verified symbol `{}` not defined in pre-link objects", entry.name),
        );
        return sym_fail(&entry.name, entry.object.as_deref().unwrap_or(""), None, 0);
    }
    if matches.len() > 1 {
        push_finding(
            findings,
            "SYMBOL_AMBIGUOUS_IN_OBJECT",
            Some(&entry.name),
            format!(
                "verified symbol `{}` matched {} pre-link definitions; specify `object`",
                entry.name,
                matches.len()
            ),
        );
        return sym_fail(&entry.name, entry.object.as_deref().unwrap_or(""), None, 0);
    }

    let (obj_idx, obj_label, obj, obj_sym) = matches[0];
    let obj_sec_idx = obj_sym.st_shndx as usize;
    let Some(obj_sec) = obj.shdrs.get(obj_sec_idx) else {
        push_finding(
            findings,
            "SYMBOL_INVALID_IN_OBJECT",
            Some(&entry.name),
            format!("symbol `{}` references out-of-bounds section {obj_sec_idx}", entry.name),
        );
        return sym_fail(&entry.name, obj_label, None, obj_sym.st_size);
    };

    if obj_sym.st_size == 0
        || obj_sym.sym_type() == STT_GNU_IFUNC
        || obj_sec.sh_type != SHT_PROGBITS
        || (obj_sec.sh_flags & (SHF_ALLOC | SHF_EXECINSTR)) != (SHF_ALLOC | SHF_EXECINSTR)
        || (obj_sec.sh_flags & (SHF_WRITE | SHF_COMPRESSED)) != 0
    {
        push_finding(
            findings,
            "SYMBOL_INVALID_IN_OBJECT",
            Some(&entry.name),
            format!(
                "symbol `{}` in `{obj_label}` must be non-empty non-IFUNC code in \
                 an uncompressed RX SHT_PROGBITS section",
                entry.name
            ),
        );
        return sym_fail(&entry.name, obj_label, None, obj_sym.st_size);
    }

    // Reject SHT_REL / SHT_RELR / SHT_CREL targeting this object code section.
    for sh in &obj.shdrs {
        if matches!(sh.sh_type, SHT_REL | SHT_RELR | SHT_CREL) && sh.sh_info as usize == obj_sec_idx
        {
            push_finding(
                findings,
                "UNSUPPORTED_RELOC_SECTION",
                Some(&entry.name),
                format!(
                    "object `{obj_label}` uses unsupported relocation section `{}` \
                     (only SHT_RELA is allowed)",
                    sh.name
                ),
            );
        }
    }

    let obj_sec_bytes = match obj.section_bytes(obj_sec) {
        Ok(b) => b,
        Err(e) => {
            push_finding(findings, "SYMBOL_INVALID_IN_OBJECT", Some(&entry.name), e);
            return sym_fail(&entry.name, obj_label, None, obj_sym.st_size);
        }
    };
    let obj_bytes =
        match (usize::try_from(obj_sym.st_value).ok(), usize::try_from(obj_sym.st_size).ok())
            .and_then_range(obj_sec_bytes)
        {
            Some(b) => b,
            None => {
                push_finding(
                    findings,
                    "SYMBOL_INVALID_IN_OBJECT",
                    Some(&entry.name),
                    format!(
                        "symbol `{}` range [0x{:x}..+0x{:x}) exceeds `{}`",
                        entry.name, obj_sym.st_value, obj_sym.st_size, obj_sec.name
                    ),
                );
                return sym_fail(&entry.name, obj_label, None, obj_sym.st_size);
            }
        };

    // Locate symbol in linked ELF with ELF gABI binding/visibility parity
    // (`STV_HIDDEN`/`STV_INTERNAL` globals may be demoted to `STB_LOCAL`).
    let obj_non_exported = sym_allows_linked_local(obj_sym);
    let linked_matches: Vec<&Symbol> = linked
        .symbols
        .iter()
        .filter(|s| {
            s.name == entry.name && s.is_defined() && linked_symtab_bind_compatible(obj_sym, s)
        })
        .collect();
    if linked_matches.len() != 1 {
        push_finding(
            findings,
            "SYMBOL_MISSING_IN_LINKED",
            Some(&entry.name),
            format!(
                "expected 1 defined linked symbol `{}` with matching binding, found {}",
                entry.name,
                linked_matches.len()
            ),
        );
        return sym_fail(&entry.name, obj_label, None, obj_sym.st_size);
    }
    let linked_sym = linked_matches[0];
    let linked_va = linked_sym.st_value;
    if linked_sym.sym_type() == STT_GNU_IFUNC {
        push_finding(
            findings,
            "SYMBOL_IFUNC_FORBIDDEN",
            Some(&entry.name),
            format!("linked symbol `{}` is STT_GNU_IFUNC (forbidden)", entry.name),
        );
        return sym_fail(&entry.name, obj_label, Some(linked_va), obj_sym.st_size);
    }
    if linked_sym.st_size != obj_sym.st_size {
        push_finding(
            findings,
            "SYMBOL_SIZE_MISMATCH",
            Some(&entry.name),
            format!(
                "linked size {} != pre-link size {} (possible LTO/linker rewrite)",
                linked_sym.st_size, obj_sym.st_size
            ),
        );
        return sym_fail(&entry.name, obj_label, Some(linked_va), obj_sym.st_size);
    }

    // Enforce `.dynsym` (verified byte-identical to `DT_SYMTAB`) invariants:
    // - Non-local `STV_HIDDEN`/`STV_INTERNAL` symbols have component-wide
    //   linkage under ELF gABI and must never appear in `.dynsym` (even at a
    //   non-overlapping VA or as `STT_GNU_IFUNC`).
    // - Other non-local symbols, if present in `.dynsym`, require a single
    //   defined non-local non-IFUNC entry matching the audited `.symtab` VA
    //   and size so dynamic callers cannot be redirected.
    // - `STB_LOCAL` symbols may share names with unrelated TUs; overlapping
    //   `.dynsym` entries are still rejected by the ICF loop below.
    if sym_is_hidden_or_internal(obj_sym) {
        let dyn_matches: Vec<&Symbol> =
            linked.dynsyms.iter().filter(|s| s.name == entry.name).collect();
        if !dyn_matches.is_empty() {
            if dyn_matches.iter().any(|s| s.sym_type() == STT_GNU_IFUNC) {
                push_finding(
                    findings,
                    "SYMBOL_IFUNC_FORBIDDEN",
                    Some(&entry.name),
                    format!(
                        "hidden/internal symbol `{}` has forbidden STT_GNU_IFUNC entry in .dynsym",
                        entry.name
                    ),
                );
            } else {
                push_finding(
                    findings,
                    "DYNSYM_MISMATCH",
                    Some(&entry.name),
                    format!(
                        "hidden/internal symbol `{}` must not appear in .dynsym \
                         (found {} entr{})",
                        entry.name,
                        dyn_matches.len(),
                        if dyn_matches.len() == 1 { "y" } else { "ies" }
                    ),
                );
            }
            return sym_fail(&entry.name, obj_label, Some(linked_va), obj_sym.st_size);
        }
    } else if !obj_non_exported {
        let dyn_matches: Vec<&Symbol> =
            linked.dynsyms.iter().filter(|s| s.name == entry.name).collect();
        if dyn_matches.len() > 1 {
            push_finding(
                findings,
                "DYNSYM_MISMATCH",
                Some(&entry.name),
                format!(
                    "dynamic symbol table contains {} duplicate entries for `{}`",
                    dyn_matches.len(),
                    entry.name
                ),
            );
            return sym_fail(&entry.name, obj_label, Some(linked_va), obj_sym.st_size);
        }
        if let Some(dsym) = dyn_matches.first() {
            if dsym.sym_type() == STT_GNU_IFUNC {
                push_finding(
                    findings,
                    "SYMBOL_IFUNC_FORBIDDEN",
                    Some(&entry.name),
                    format!("dynamic symbol `{}` is STT_GNU_IFUNC (forbidden)", entry.name),
                );
                return sym_fail(&entry.name, obj_label, Some(linked_va), obj_sym.st_size);
            }
            if !dsym.is_defined()
                || dsym.bind() == STB_LOCAL
                || dsym.st_value != linked_va
                || dsym.st_size != obj_sym.st_size
            {
                push_finding(
                    findings,
                    "DYNSYM_MISMATCH",
                    Some(&entry.name),
                    format!(
                        "dynamic symbol `{}` (defined={}, bind={}, va=0x{:x}, size={}) \
                         disagrees with audited .symtab symbol (va=0x{linked_va:x}, size={})",
                        entry.name,
                        dsym.is_defined(),
                        dsym.bind(),
                        dsym.st_value,
                        dsym.st_size,
                        obj_sym.st_size
                    ),
                );
                return sym_fail(&entry.name, obj_label, Some(linked_va), obj_sym.st_size);
            }
        }
    }

    // Check `--icf` / tail-merge overlap against verified symbols, `.symtab`,
    // and `.dynsym` (including `STT_NOTYPE`, zero-size, `STT_GNU_IFUNC`, and
    // same-named symbols with mismatched local/global binding).
    let Some(linked_end) = linked_va.checked_add(linked_sym.st_size) else {
        push_finding(
            findings,
            "SYMBOL_NOT_RX",
            Some(&entry.name),
            "linked symbol VA range overflows u64",
        );
        return sym_fail(&entry.name, obj_label, Some(linked_va), obj_sym.st_size);
    };
    for (other_start, other_end, other_name) in verified_ranges.iter() {
        if linked_va < *other_end && *other_start < linked_end {
            push_finding(
                findings,
                "ICF_ALIASING",
                Some(&entry.name),
                format!(
                    "verified symbol `{}` [0x{linked_va:x}..0x{linked_end:x}) aliases \
                     verified symbol `{other_name}` [0x{other_start:x}..0x{other_end:x})",
                    entry.name
                ),
            );
        }
    }
    verified_ranges.push((linked_va, linked_end, entry.name.clone()));

    let linked_sym_is_local = linked_sym.bind() == STB_LOCAL;
    let mut saw_self_symtab = false;
    let mut saw_self_dynsym = false;
    let mut reported_aliases = BTreeSet::new();
    for (other, from_dynsym) in
        linked.symbols.iter().map(|s| (s, false)).chain(linked.dynsyms.iter().map(|s| (s, true)))
    {
        if !other.is_defined()
            || other.name.is_empty()
            || matches!(other.sym_type(), STT_SECTION | STT_FILE)
            || is_aarch64_mapping_symbol(linked.header.arch, other, from_dynsym)
        {
            continue;
        }
        let is_exact_self = other.name == entry.name
            && (other.bind() == STB_LOCAL) == linked_sym_is_local
            && !(from_dynsym && obj_non_exported)
            && other.st_value == linked_va
            && other.st_size == linked_sym.st_size;
        if is_exact_self {
            let slot = if from_dynsym { &mut saw_self_dynsym } else { &mut saw_self_symtab };
            if !*slot {
                *slot = true;
                continue;
            }
        }
        let overlaps = if other.st_size == 0 {
            other.st_value >= linked_va && other.st_value < linked_end
        } else {
            let other_end = other.st_value.saturating_add(other.st_size);
            other.st_value < linked_end && linked_va < other_end
        };
        if overlaps && reported_aliases.insert((other.name.clone(), other.st_value, from_dynsym)) {
            push_finding(
                findings,
                "ICF_ALIASING",
                Some(&entry.name),
                format!(
                    "verified symbol `{}` [0x{linked_va:x}..0x{linked_end:x}) overlaps \
                     linked symbol `{}` (va=0x{:x}, size={}, type={}) \
                     (unintended --icf/alias)",
                    entry.name,
                    other.name,
                    other.st_value,
                    other.st_size,
                    other.sym_type()
                ),
            );
        }
    }

    // Read linked bytes from owning PT_LOAD and verify RX (!W) permissions.
    let (linked_bytes, seg) = match linked.va_to_segment_slice(linked_va, obj_sym.st_size) {
        Ok(pair) => pair,
        Err(e) => {
            push_finding(findings, "SYMBOL_NOT_RX", Some(&entry.name), e);
            return sym_fail(&entry.name, obj_label, Some(linked_va), obj_sym.st_size);
        }
    };
    if (seg.p_flags & PF_X) == 0 || (seg.p_flags & PF_W) != 0 {
        push_finding(
            findings,
            "SYMBOL_NOT_RX",
            Some(&entry.name),
            format!(
                "symbol `{}` mapped in PT_LOAD[{}] with non-RX flags 0x{:x}",
                entry.name, seg.index, seg.p_flags
            ),
        );
    }

    // Collect relocations touching this symbol's slice in `obj_sec`.
    let sym_lo = obj_sym.st_value;
    let sym_hi = sym_lo + obj_sym.st_size;
    let mut sym_relas: Vec<Rela> = Vec::new();
    if let Some(relas) = obj.relas_for_section(obj_sec_idx) {
        for &r in relas {
            let patch_end = r.r_offset.saturating_add(4);
            if patch_end > sym_lo && r.r_offset < sym_hi {
                if r.r_offset < sym_lo || patch_end > sym_hi {
                    push_finding(
                        findings,
                        "RELOC_OUT_OF_BOUNDS",
                        Some(&entry.name),
                        format!(
                            "relocation at section offset 0x{:x} straddles symbol boundary",
                            r.r_offset
                        ),
                    );
                } else {
                    sym_relas.push(r);
                }
            }
        }
    }
    sym_relas.sort_by_key(|r| r.r_offset);

    // Build patch-window mask and verify architecture-specific relocations.
    let mut patch_mask = vec![false; obj_bytes.len()];
    for r in &sym_relas {
        let rel_off = (r.r_offset - sym_lo) as usize;
        if patch_mask[rel_off..rel_off + 4].iter().any(|&b| b) {
            push_finding(
                findings,
                "RELOC_OVERLAP",
                Some(&entry.name),
                format!("overlapping relocations at symbol offset 0x{rel_off:x}"),
            );
            continue;
        }
        patch_mask[rel_off..rel_off + 4].fill(true);
    }

    match linked.header.arch {
        Arch::X86_64 => audit_x86_64_relocs(
            linked,
            dyn_info,
            relro,
            require_relro,
            obj_idx,
            obj,
            objects,
            obj_sym,
            &entry.name,
            linked_va,
            obj_bytes,
            linked_bytes,
            &sym_relas,
            verified_rodata_ranges,
            rodata_checks,
            findings,
        ),
        Arch::AArch64 => audit_aarch64_relocs(
            linked,
            obj_idx,
            obj,
            objects,
            obj_sym,
            &entry.name,
            linked_va,
            obj_bytes,
            linked_bytes,
            &sym_relas,
            verified_rodata_ranges,
            rodata_checks,
            findings,
        ),
    }

    // Exact byte-fidelity check for every byte outside allowlisted patches.
    for (idx, (&ob, &lb)) in obj_bytes.iter().zip(linked_bytes.iter()).enumerate() {
        if !patch_mask[idx] && ob != lb {
            push_finding(
                findings,
                "TEXT_BYTE_MISMATCH",
                Some(&entry.name),
                format!(
                    "unallowlisted .text modification at +0x{idx:x} \
                     (va 0x{:x}): pre-link 0x{ob:02x} != linked 0x{lb:02x}",
                    linked_va + idx as u64
                ),
            );
            break;
        }
    }

    // Forbidden syscall-instruction scan inside verified symbol code range.
    if !entry.allow_syscalls {
        scan_forbidden_syscalls(
            linked.header.arch,
            &entry.name,
            linked_va,
            linked_bytes,
            &patch_mask,
            findings,
        );
    }

    SymbolAudit {
        name: entry.name.clone(),
        object: obj_label.to_owned(),
        linked_va: Some(linked_va),
        size: obj_sym.st_size,
        relocations_checked: sym_relas.len(),
        ok: findings.len() == start_findings,
    }
}

#[allow(clippy::too_many_arguments)]
fn audit_x86_64_relocs(
    linked: &Elf64<'_>,
    dyn_info: &DynamicInfo,
    relro: &RelroReport,
    require_relro: bool,
    obj_idx: usize,
    obj: &Elf64<'_>,
    objects: &[(&str, Elf64<'_>)],
    obj_sym: &Symbol,
    sym_name: &str,
    linked_va: u64,
    obj_bytes: &[u8],
    linked_bytes: &[u8],
    sym_relas: &[Rela],
    verified_rodata_ranges: &mut Vec<VerifiedRodataRange>,
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) {
    let sym_lo = obj_sym.st_value;
    for r in sym_relas {
        let rel_off = (r.r_offset - sym_lo) as usize;
        let patch_va = linked_va + rel_off as u64;
        let disp32 = i32::from_le_bytes([
            linked_bytes[rel_off],
            linked_bytes[rel_off + 1],
            linked_bytes[rel_off + 2],
            linked_bytes[rel_off + 3],
        ]);
        let Some(target_sym) = obj.symbols.get(r.r_sym as usize) else {
            push_finding(
                findings,
                "RELOC_OUT_OF_BOUNDS",
                Some(sym_name),
                format!("relocation symbol index {} out of bounds", r.r_sym),
            );
            continue;
        };

        match r.r_type {
            R_X86_64_GOTTPOFF => {
                push_finding(
                    findings,
                    "GOTTPOFF_FORBIDDEN",
                    Some(sym_name),
                    format!(
                        "R_X86_64_GOTTPOFF at +0x{rel_off:x} is forbidden \
                         (IE->LE linker relaxation rewrites movq to addq)"
                    ),
                );
            }
            R_X86_64_PC32 | R_X86_64_PLT32 => {
                let Some(target_base) = checked_add_disp_minus_addend(patch_va, disp32, r.r_addend)
                else {
                    push_finding(
                        findings,
                        "X86_DISP32_MISMATCH",
                        Some(sym_name),
                        format!("PC32/PLT32 target VA underflow at +0x{rel_off:x}"),
                    );
                    continue;
                };
                match resolve_rodata_origin(obj_idx, obj, objects, target_sym) {
                    RodataOrigin::Found { obj_idx: ro_obj_idx, obj: ro_obj, sym: ro_sym } => {
                        verify_x86_rodata_target(
                            linked,
                            ro_obj_idx,
                            ro_obj,
                            obj_bytes,
                            rel_off,
                            ro_sym,
                            r,
                            sym_name,
                            patch_va,
                            disp32,
                            target_base,
                            verified_rodata_ranges,
                            rodata_checks,
                            findings,
                        );
                    }
                    RodataOrigin::Ambiguous(msg) => {
                        push_finding(findings, "RODATA_UNRESOLVABLE", Some(sym_name), msg);
                    }
                    RodataOrigin::None => {
                        verify_x86_code_or_data_target(
                            linked,
                            dyn_info,
                            relro,
                            require_relro,
                            objects,
                            obj,
                            obj_sym,
                            obj_bytes,
                            rel_off,
                            target_sym,
                            r,
                            sym_name,
                            linked_va,
                            patch_va,
                            disp32,
                            target_base,
                            findings,
                        );
                    }
                }
            }
            R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                verify_x86_got_slot(
                    linked,
                    dyn_info,
                    obj_idx,
                    obj,
                    objects,
                    obj_sym,
                    obj_bytes,
                    target_sym,
                    r,
                    sym_name,
                    linked_va,
                    rel_off,
                    patch_va,
                    disp32,
                    verified_rodata_ranges,
                    rodata_checks,
                    findings,
                );
            }
            other => {
                push_finding(
                    findings,
                    "RELOC_UNALLOWLISTED",
                    Some(sym_name),
                    format!("unallowlisted x86-64 relocation type {other} at +0x{rel_off:x}"),
                );
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_x86_got_slot(
    linked: &Elf64<'_>,
    dyn_info: &DynamicInfo,
    obj_idx: usize,
    obj: &Elf64<'_>,
    objects: &[(&str, Elf64<'_>)],
    obj_sym: &Symbol,
    obj_bytes: &[u8],
    target_sym: &Symbol,
    r: &Rela,
    sym_name: &str,
    linked_va: u64,
    rel_off: usize,
    patch_va: u64,
    disp32: i32,
    verified_rodata_ranges: &mut Vec<VerifiedRodataRange>,
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) {
    let Some(pc_bias) = rip_rel_pc_bias(obj_bytes, rel_off) else {
        push_finding(
            findings,
            "X86_GOT_SLOT_INVALID",
            Some(sym_name),
            format!(
                "GOT relocation at +0x{rel_off:x} is not inside a decodable \
                 RIP-relative instruction"
            ),
        );
        return;
    };
    if r.r_addend != pc_bias {
        push_finding(
            findings,
            "X86_GOT_SLOT_INVALID",
            Some(sym_name),
            format!(
                "GOT relocation at +0x{rel_off:x} has r_addend={} != RIP-relative \
                 pc_bias={pc_bias}",
                r.r_addend
            ),
        );
        return;
    }
    let Some(got_va) = checked_add_disp_minus_addend(patch_va, disp32, r.r_addend) else {
        push_finding(
            findings,
            "X86_GOT_SLOT_INVALID",
            Some(sym_name),
            format!("GOT slot VA underflow at +0x{rel_off:x}"),
        );
        return;
    };
    let Some(got_end) = got_va.checked_add(8) else {
        push_finding(
            findings,
            "X86_GOT_SLOT_INVALID",
            Some(sym_name),
            format!("GOT slot VA overflow at +0x{rel_off:x}"),
        );
        return;
    };
    let in_got_sec = linked.shdrs.iter().any(|sh| {
        sh.name == ".got"
            && (sh.sh_flags & SHF_ALLOC) != 0
            && sh.sh_size > 0
            && sh
                .sh_addr
                .checked_add(sh.sh_size)
                .is_some_and(|sh_end| range_covered_by(got_va, 8, sh.sh_addr, sh_end))
    });
    let slot_slice = if got_va.is_multiple_of(8) && in_got_sec {
        linked
            .va_to_segment_slice(got_va, 8)
            .ok()
            .filter(|(_, seg)| (seg.p_flags & PF_R) != 0 && (seg.p_flags & PF_X) == 0)
            .map(|(slice, _)| slice)
    } else {
        None
    };
    let Some(slot_bytes) = slot_slice else {
        push_finding(
            findings,
            "X86_GOT_SLOT_INVALID",
            Some(sym_name),
            format!(
                "GOT relocation at +0x{rel_off:x} resolves to 0x{got_va:x} outside an \
                 8-byte-aligned readable .got slot"
            ),
        );
        return;
    };
    let slot_val = u64::from_le_bytes([
        slot_bytes[0],
        slot_bytes[1],
        slot_bytes[2],
        slot_bytes[3],
        slot_bytes[4],
        slot_bytes[5],
        slot_bytes[6],
        slot_bytes[7],
    ]);

    // Section-only or conflicting dynamic relocs overlapping [got_va..got_end)
    // fail closed; only PT_DYNAMIC relocs may positively bind the slot.
    let all_overlapping: Vec<&DynReloc> = dyn_info
        .all_relocs()
        .filter(|dr| dr.r_offset < got_end && got_va < dr.r_offset.saturating_add(dr.width))
        .collect();
    let runtime_overlapping: Vec<&DynReloc> = dyn_info
        .runtime_relocs
        .iter()
        .filter(|dr| dr.r_offset < got_end && got_va < dr.r_offset.saturating_add(dr.width))
        .collect();

    if all_overlapping.len() != runtime_overlapping.len() {
        push_finding(
            findings,
            "X86_GOT_SLOT_INVALID",
            Some(sym_name),
            format!(
                "GOT slot 0x{got_va:x} overlaps non-PT_DYNAMIC section relocation \
                 (cannot positively bind GOT slot)"
            ),
        );
        return;
    }
    for (lw_lo, lw_hi, lw_label) in dyn_info.loader_write_ranges() {
        if got_va < lw_hi && lw_lo < got_end {
            push_finding(
                findings,
                "X86_GOT_SLOT_INVALID",
                Some(sym_name),
                format!(
                    "GOT slot 0x{got_va:x} overlaps loader-written {lw_label} \
                     [0x{lw_lo:x}..0x{lw_hi:x})"
                ),
            );
            return;
        }
    }

    let expected_direct =
        resolve_direct_symbol_va(linked, objects, obj, obj_sym, target_sym, 0, 0, linked_va);
    let rodata_origin = resolve_rodata_origin(obj_idx, obj, objects, target_sym);
    let is_rodata_target = !matches!(rodata_origin, RodataOrigin::None);
    let linked_defines_sym = linked
        .symbols
        .iter()
        .chain(linked.dynsyms.iter())
        .any(|s| (s.st_shndx != SHN_UNDEF || s.raw_shndx != 0) && s.name == target_sym.name);

    let resolved_target_va: Option<u64> = if !runtime_overlapping.is_empty() {
        let mut bound_va = None;
        let bound_ok = runtime_overlapping.len() == 1 && {
            let dr = runtime_overlapping[0];
            // Accept `R_X86_64_GLOB_DAT` strictly for truly undefined external
            // (`SHN_UNDEF`) non-`.rodata` symbols. Defined in-image symbols
            // must bind locally via `R_X86_64_RELATIVE`/`DT_RELR` (or static
            // `ET_EXEC` GOT) so dynamic loader hash, symbol-versioning
            // (`DT_VERSYM`/`DT_VERDEF`/`DT_VERNEED`), `DT_SYMBOLIC`, and
            // `STV_PROTECTED` interposition rules cannot redirect verified
            // slots.
            let glob_dat_ok = !is_rodata_target
                && expected_direct.is_none()
                && !linked_defines_sym
                && dr.r_offset == got_va
                && dr.r_type == R_X86_64_GLOB_DAT
                && dr.r_addend == 0
                && target_sym.bind() != STB_LOCAL
                && !target_sym.name.is_empty()
                && target_sym.st_shndx == SHN_UNDEF
                && target_sym.raw_shndx == 0
                && dr.sym_info.as_ref().is_some_and(|dsym| {
                    dsym.name.as_deref() == Some(target_sym.name.as_str())
                        && dsym.bind() != STB_LOCAL
                        && dsym.sym_type() != STT_GNU_IFUNC
                        && u32::from(dsym.st_shndx) == SHN_UNDEF
                });
            let relative_ok = dr.r_offset == got_va && dr.r_type == R_X86_64_RELATIVE && {
                let rel_va =
                    if dr.from_relr { Some(slot_val) } else { u64::try_from(dr.r_addend).ok() };
                if expected_direct.is_some() && rel_va == expected_direct {
                    bound_va = rel_va;
                    true
                } else {
                    false
                }
            };
            glob_dat_ok || relative_ok
        };
        if !bound_ok {
            let reason = if runtime_overlapping.len() == 1
                && runtime_overlapping[0].r_type == R_X86_64_GLOB_DAT
                && (is_rodata_target || expected_direct.is_some() || linked_defines_sym)
            {
                format!(
                    "GOT slot 0x{got_va:x} at +0x{rel_off:x} for defined in-image symbol `{}` \
                     uses R_X86_64_GLOB_DAT (bind locally via R_X86_64_RELATIVE/DT_RELR or \
                     static ET_EXEC GOT; dynamic symbol lookup is rejected fail-closed)",
                    target_sym.name
                )
            } else {
                format!(
                    "GOT slot 0x{got_va:x} at +0x{rel_off:x} is not uniquely bound to \
                     `{}` by a matching PT_DYNAMIC GLOB_DAT/RELATIVE relocation",
                    target_sym.name
                )
            };
            push_finding(findings, "X86_GOT_SLOT_INVALID", Some(sym_name), reason);
            return;
        }
        bound_va
    } else {
        if linked.header.e_type != ElfType::Exec {
            push_finding(
                findings,
                "X86_GOT_SLOT_INVALID",
                Some(sym_name),
                format!(
                    "GOT slot 0x{got_va:x} for `{}` in ET_DYN image lacks required \
                     PT_DYNAMIC RELATIVE/RELR/GLOB_DAT relocation",
                    target_sym.name
                ),
            );
            return;
        }
        if expected_direct != Some(slot_val) {
            push_finding(
                findings,
                "X86_GOT_SLOT_INVALID",
                Some(sym_name),
                format!(
                    "static GOT slot 0x{got_va:x} for `{}` holds 0x{slot_val:x}, \
                     expected {expected_direct:#x?}",
                    target_sym.name
                ),
            );
            return;
        }
        Some(slot_val)
    };

    // If the GOT target is a `.rodata` symbol (same-object or cross-object),
    // verify its read-only segment mapping and SHA-256 digest too.
    match rodata_origin {
        RodataOrigin::Found { obj_idx: ro_obj_idx, obj: ro_obj, sym: ro_sym } => {
            let Some(ro_va) = resolved_target_va else {
                push_finding(
                    findings,
                    "RODATA_UNRESOLVABLE",
                    Some(sym_name),
                    format!(
                        "GOTPCREL* .rodata symbol `{}` has no resolved in-image VA",
                        ro_sym.name
                    ),
                );
                return;
            };
            verify_named_rodata_symbol(
                linked,
                ro_obj_idx,
                ro_obj,
                ro_sym,
                sym_name,
                ro_va,
                0,
                "X86_GOT_SLOT_INVALID",
                verified_rodata_ranges,
                rodata_checks,
                findings,
            );
        }
        RodataOrigin::Ambiguous(msg) => {
            push_finding(findings, "RODATA_UNRESOLVABLE", Some(sym_name), msg);
        }
        RodataOrigin::None => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn audit_aarch64_relocs(
    linked: &Elf64<'_>,
    obj_idx: usize,
    obj: &Elf64<'_>,
    objects: &[(&str, Elf64<'_>)],
    obj_sym: &Symbol,
    sym_name: &str,
    linked_va: u64,
    obj_bytes: &[u8],
    linked_bytes: &[u8],
    sym_relas: &[Rela],
    verified_rodata_ranges: &mut Vec<VerifiedRodataRange>,
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) {
    if !obj_sym.st_size.is_multiple_of(4) || !linked_va.is_multiple_of(4) {
        push_finding(
            findings,
            "SYMBOL_INVALID_IN_OBJECT",
            Some(sym_name),
            "AArch64 symbol VA and size must be 4-byte aligned",
        );
        return;
    }

    let sym_lo = obj_sym.st_value;
    let mut adrp_pages: BTreeMap<(u32, i64), u64> = BTreeMap::new();
    let mut lo12_seen: BTreeSet<(u32, i64)> = BTreeSet::new();

    // Pass 1: validate opcode/register masks and record ADRP target pages.
    for r in sym_relas {
        let rel_off = (r.r_offset - sym_lo) as usize;
        if !rel_off.is_multiple_of(4) {
            push_finding(
                findings,
                "RELOC_OUT_OF_BOUNDS",
                Some(sym_name),
                format!("AArch64 relocation at unaligned offset +0x{rel_off:x}"),
            );
            continue;
        }
        let patch_va = linked_va + rel_off as u64;
        let obj_insn = u32::from_le_bytes([
            obj_bytes[rel_off],
            obj_bytes[rel_off + 1],
            obj_bytes[rel_off + 2],
            obj_bytes[rel_off + 3],
        ]);
        let linked_insn = u32::from_le_bytes([
            linked_bytes[rel_off],
            linked_bytes[rel_off + 1],
            linked_bytes[rel_off + 2],
            linked_bytes[rel_off + 3],
        ]);
        let Some(target_sym) = obj.symbols.get(r.r_sym as usize) else {
            push_finding(
                findings,
                "RELOC_OUT_OF_BOUNDS",
                Some(sym_name),
                format!("relocation symbol index {} out of bounds", r.r_sym),
            );
            continue;
        };

        match r.r_type {
            R_AARCH64_CALL26 | R_AARCH64_JUMP26 => {
                let expected_op =
                    if r.r_type == R_AARCH64_CALL26 { 0x9400_0000u32 } else { 0x1400_0000u32 };
                if (obj_insn & 0xfc00_0000) != expected_op
                    || (linked_insn & 0xfc00_0000) != expected_op
                {
                    push_finding(
                        findings,
                        "AARCH64_OPCODE_MODIFIED",
                        Some(sym_name),
                        format!(
                            "CALL26/JUMP26 opcode mismatch at +0x{rel_off:x}: \
                             obj=0x{obj_insn:08x} linked=0x{linked_insn:08x}"
                        ),
                    );
                    continue;
                }
                let imm26 = sext(linked_insn & 0x03ff_ffff, 26);
                let target_va = patch_va.wrapping_add((imm26 << 2) as u64);
                verify_aarch64_direct_branch(
                    linked, objects, obj, obj_sym, target_sym, r, sym_name, linked_va, target_va,
                    findings,
                );
            }
            R_AARCH64_ADR_PREL_PG_HI21 => {
                // Fixed opcode + Rd mask for ADRP
                // (`1 immlo[1:0] 10000 immhi[18:0] Rd[4:0]`).
                const ADRP_MASK: u32 = 0x9f00_001f;
                const ADRP_OP: u32 = 0x9000_0000;
                if (obj_insn & 0x9f00_0000) != ADRP_OP
                    || (linked_insn & ADRP_MASK) != (obj_insn & ADRP_MASK)
                {
                    push_finding(
                        findings,
                        "AARCH64_OPCODE_MODIFIED",
                        Some(sym_name),
                        format!(
                            "ADRP opcode/register modified at +0x{rel_off:x}: \
                             obj=0x{obj_insn:08x} linked=0x{linked_insn:08x}"
                        ),
                    );
                    continue;
                }
                let immlo = (linked_insn >> 29) & 0x3;
                let immhi = (linked_insn >> 5) & 0x7ffff;
                let imm21 = sext((immhi << 2) | immlo, 21);
                let target_page = (patch_va & !0xfffu64).wrapping_add((imm21 << 12) as u64);
                let resolved = resolve_direct_symbol_va(
                    linked, objects, obj, obj_sym, target_sym, r.r_addend, 0, linked_va,
                );
                let ro_origin = resolve_rodata_origin(obj_idx, obj, objects, target_sym);
                let is_ro = !matches!(ro_origin, RodataOrigin::None);
                if let Some(expected_va) = resolved {
                    if target_page != (expected_va & !0xfffu64) {
                        push_finding(
                            findings,
                            "AARCH64_RELOC_TARGET_MISMATCH",
                            Some(sym_name),
                            format!(
                                "ADRP at +0x{rel_off:x} targets page 0x{target_page:x}, \
                                 expected 0x{:x}",
                                expected_va & !0xfffu64
                            ),
                        );
                    }
                } else if !is_ro {
                    push_finding(
                        findings,
                        "AARCH64_RELOC_TARGET_MISMATCH",
                        Some(sym_name),
                        format!(
                            "cannot resolve non-rodata ADRP target `{}` at +0x{rel_off:x}",
                            target_sym.name
                        ),
                    );
                }
                if let Some(&prev_page) = adrp_pages.get(&(r.r_sym, r.r_addend)) {
                    if prev_page != target_page {
                        push_finding(
                            findings,
                            "AARCH64_RELOC_TARGET_MISMATCH",
                            Some(sym_name),
                            format!(
                                "conflicting ADRP target pages 0x{prev_page:x} vs \
                                 0x{target_page:x} for same target at +0x{rel_off:x}"
                            ),
                        );
                    }
                } else {
                    adrp_pages.insert((r.r_sym, r.r_addend), target_page);
                }
            }
            R_AARCH64_ADD_ABS_LO12_NC => {
                // Unshifted 64-bit `ADD Xd, Xn, #imm12` (top 10 bits
                // `0x9100_0000`, mask `0xffc0_0000`) preserving opcode, shift,
                // Rn, and Rd (`0xffc0_03ff`).
                const ADD64_IMM_OP: u32 = 0x9100_0000;
                const ADD64_IMM_OP_MASK: u32 = 0xffc0_0000;
                const ADD_LO12_MASK: u32 = 0xffc0_03ff;
                if (obj_insn & ADD64_IMM_OP_MASK) != ADD64_IMM_OP
                    || (linked_insn & ADD_LO12_MASK) != (obj_insn & ADD_LO12_MASK)
                {
                    push_finding(
                        findings,
                        "AARCH64_OPCODE_MODIFIED",
                        Some(sym_name),
                        format!(
                            "ADD_ABS_LO12_NC opcode/register invalid or modified at \
                             +0x{rel_off:x}: obj=0x{obj_insn:08x} linked=0x{linked_insn:08x}"
                        ),
                    );
                    continue;
                }
                lo12_seen.insert((r.r_sym, r.r_addend));
            }
            other => {
                push_finding(
                    findings,
                    "RELOC_UNALLOWLISTED",
                    Some(sym_name),
                    format!("unallowlisted AArch64 relocation type {other} at +0x{rel_off:x}"),
                );
            }
        }
    }

    // Pass 2: verify `ADD_ABS_LO12_NC` targets and paired `.rodata` hashes.
    for r in sym_relas {
        if r.r_type != R_AARCH64_ADD_ABS_LO12_NC {
            continue;
        }
        let rel_off = (r.r_offset - sym_lo) as usize;
        if !rel_off.is_multiple_of(4) {
            continue;
        }
        let linked_insn = u32::from_le_bytes([
            linked_bytes[rel_off],
            linked_bytes[rel_off + 1],
            linked_bytes[rel_off + 2],
            linked_bytes[rel_off + 3],
        ]);
        let imm12 = u64::from((linked_insn >> 10) & 0xfff);
        let Some(target_sym) = obj.symbols.get(r.r_sym as usize) else {
            continue;
        };
        let resolved = resolve_direct_symbol_va(
            linked, objects, obj, obj_sym, target_sym, r.r_addend, 0, linked_va,
        );
        let ro_origin = resolve_rodata_origin(obj_idx, obj, objects, target_sym);
        let is_ro = !matches!(ro_origin, RodataOrigin::None);

        if let Some(expected_va) = resolved {
            if imm12 != (expected_va & 0xfff) {
                push_finding(
                    findings,
                    "AARCH64_RELOC_TARGET_MISMATCH",
                    Some(sym_name),
                    format!(
                        "ADD_ABS_LO12_NC at +0x{rel_off:x} has imm12 0x{imm12:x}, \
                         expected 0x{:x}",
                        expected_va & 0xfff
                    ),
                );
            }
        } else if !is_ro {
            push_finding(
                findings,
                "AARCH64_RELOC_TARGET_MISMATCH",
                Some(sym_name),
                format!(
                    "cannot resolve non-rodata ADD_ABS_LO12_NC target `{}` at +0x{rel_off:x}",
                    target_sym.name
                ),
            );
        }

        match ro_origin {
            RodataOrigin::Found { obj_idx: ro_obj_idx, obj: ro_obj, sym: ro_sym } => {
                let page = adrp_pages
                    .get(&(r.r_sym, r.r_addend))
                    .copied()
                    .or_else(|| resolved.map(|va| va & !0xfff));
                let Some(page) = page else {
                    push_finding(
                        findings,
                        "RODATA_UNRESOLVABLE",
                        Some(sym_name),
                        format!("AArch64 ADD_ABS_LO12_NC at +0x{rel_off:x} lacks paired ADRP page"),
                    );
                    continue;
                };
                let full_va = page | imm12;
                verify_aarch64_rodata_target(
                    linked,
                    ro_obj_idx,
                    ro_obj,
                    ro_sym,
                    r,
                    sym_name,
                    full_va,
                    verified_rodata_ranges,
                    rodata_checks,
                    findings,
                );
            }
            RodataOrigin::Ambiguous(msg) => {
                push_finding(findings, "RODATA_UNRESOLVABLE", Some(sym_name), msg);
            }
            RodataOrigin::None => {}
        }
    }

    // Fail closed if an ADRP targeted `.rodata` (including ambiguous
    // cross-object `.rodata`) without a checked LO12 pair.
    for &(r_sym, addend) in adrp_pages.keys() {
        if !lo12_seen.contains(&(r_sym, addend)) {
            if let Some(target_sym) = obj.symbols.get(r_sym as usize) {
                match resolve_rodata_origin(obj_idx, obj, objects, target_sym) {
                    RodataOrigin::Found { .. } => {
                        push_finding(
                            findings,
                            "RODATA_UNRESOLVABLE",
                            Some(sym_name),
                            format!(
                                "AArch64 ADRP targeting .rodata symbol `{}` has no paired \
                                 ADD_ABS_LO12_NC",
                                target_sym.name
                            ),
                        );
                    }
                    RodataOrigin::Ambiguous(msg) => {
                        push_finding(findings, "RODATA_UNRESOLVABLE", Some(sym_name), msg);
                    }
                    RodataOrigin::None => {}
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_x86_code_or_data_target(
    linked: &Elf64<'_>,
    dyn_info: &DynamicInfo,
    relro: &RelroReport,
    require_relro: bool,
    objects: &[(&str, Elf64<'_>)],
    obj: &Elf64<'_>,
    obj_sym: &Symbol,
    obj_bytes: &[u8],
    rel_off: usize,
    target_sym: &Symbol,
    r: &Rela,
    sym_name: &str,
    linked_va: u64,
    patch_va: u64,
    disp32: i32,
    target_base: u64,
    findings: &mut Vec<Finding>,
) {
    let Some(pc_bias) = pc_rel_disp32_bias(obj_bytes, rel_off) else {
        push_finding(
            findings,
            "X86_DISP32_MISMATCH",
            Some(sym_name),
            format!(
                "cannot decode PC-relative instruction at +0x{rel_off:x} for `{}` \
                 (exact pc_bias unavailable)",
                target_sym.name
            ),
        );
        return;
    };
    if let Some(expected_va) = resolve_direct_symbol_va(
        linked, objects, obj, obj_sym, target_sym, r.r_addend, pc_bias, linked_va,
    ) {
        let expected_disp = (expected_va as i128) - (patch_va as i128);
        if i32::try_from(expected_disp).ok() != Some(disp32) {
            push_finding(
                findings,
                "X86_DISP32_MISMATCH",
                Some(sym_name),
                format!(
                    "relocation to `{}` patched disp32=0x{disp32:x}, expected 0x{expected_disp:x}",
                    target_sym.name
                ),
            );
        }
        return;
    }

    // Allow external dynamic PLT call strictly for truly undefined external
    // symbols (not defined in `.symtab`/`.dynsym` as IFUNC/duplicate/ABS) at
    // zero semantic offset (`r.r_addend == pc_bias`), verifying eager runtime
    // binding via PT_DYNAMIC JUMP_SLOT/GLOB_DAT.
    let linked_defines_sym = linked
        .symbols
        .iter()
        .chain(linked.dynsyms.iter())
        .any(|s| (s.st_shndx != SHN_UNDEF || s.raw_shndx != 0) && s.name == target_sym.name);
    if r.r_type == R_X86_64_PLT32
        && target_sym.st_shndx == SHN_UNDEF
        && target_sym.raw_shndx == 0
        && !target_sym.name.is_empty()
        && !linked_defines_sym
        && r.r_addend == pc_bias
    {
        if verify_x86_plt_stub(
            linked,
            dyn_info,
            relro,
            require_relro,
            target_base,
            &target_sym.name,
        ) {
            return;
        }
        push_finding(
            findings,
            "X86_DISP32_MISMATCH",
            Some(sym_name),
            format!(
                "external PLT32 call to `{}` at 0x{target_base:x} is not an eagerly-bound \
                 PT_DYNAMIC PLT stub matching JUMP_SLOT (with BIND_NOW) or GLOB_DAT \
                 (in a RELRO-protected .got/.got.plt slot when --require-relro is set)",
                target_sym.name
            ),
        );
        return;
    }

    push_finding(
        findings,
        "X86_DISP32_MISMATCH",
        Some(sym_name),
        format!(
            "cannot resolve target `{}` for x86-64 relocation at VA 0x{patch_va:x}",
            target_sym.name
        ),
    );
}

fn verify_x86_plt_stub(
    linked: &Elf64<'_>,
    dyn_info: &DynamicInfo,
    relro: &RelroReport,
    require_relro: bool,
    stub_va: u64,
    target_name: &str,
) -> bool {
    let Ok((tail_bytes, _, seg)) = linked.va_to_segment_tail(stub_va) else {
        return false;
    };
    if (seg.p_flags & PF_X) == 0 || (seg.p_flags & PF_W) != 0 {
        return false;
    }
    let mut off = 0usize;
    if tail_bytes.starts_with(&[0xf3, 0x0f, 0x1e, 0xfa]) {
        off += 4;
    }
    if tail_bytes.get(off) == Some(&0xf2) {
        off += 1;
    }
    let Some(jmp_tail) = tail_bytes.get(off..off + 6) else {
        return false;
    };
    if jmp_tail[0] != 0xff || jmp_tail[1] != 0x25 {
        return false;
    }
    let stub_len = (off + 6) as u64;
    let in_plt = linked.shdrs.iter().any(|s| {
        matches!(s.name.as_str(), ".plt" | ".plt.sec" | ".plt.got")
            && (s.sh_flags & SHF_ALLOC) != 0
            && s.sh_size > 0
            && s.sh_addr
                .checked_add(s.sh_size)
                .is_some_and(|s_end| range_covered_by(stub_va, stub_len, s.sh_addr, s_end))
    });
    if !in_plt {
        return false;
    }
    let disp32 = i32::from_le_bytes([jmp_tail[2], jmp_tail[3], jmp_tail[4], jmp_tail[5]]);
    let next_rip = stub_va.checked_add(stub_len);
    let Some(slot_va) =
        next_rip.and_then(|rip| u64::try_from((rip as i128) + (disp32 as i128)).ok())
    else {
        return false;
    };
    let Some(slot_end) = slot_va.checked_add(8) else {
        return false;
    };
    let in_plt_got_sec = linked.shdrs.iter().any(|sh| {
        matches!(sh.name.as_str(), ".got" | ".got.plt")
            && (sh.sh_flags & SHF_ALLOC) != 0
            && sh.sh_size > 0
            && sh
                .sh_addr
                .checked_add(sh.sh_size)
                .is_some_and(|sh_end| range_covered_by(slot_va, 8, sh.sh_addr, sh_end))
    });
    let slot_seg = if slot_va.is_multiple_of(8) && in_plt_got_sec {
        linked
            .va_to_segment_slice(slot_va, 8)
            .ok()
            .map(|(_, s)| s)
            .filter(|s| (s.p_flags & PF_R) != 0 && (s.p_flags & PF_X) == 0)
    } else {
        None
    };
    let Some(slot_seg) = slot_seg else {
        return false;
    };
    if require_relro && (slot_seg.p_flags & PF_W) != 0 {
        let covered_by_relro = relro
            .vaddr
            .zip(relro.effective_end)
            .is_some_and(|(lo, hi)| hi > lo && range_covered_by(slot_va, 8, lo, hi));
        if !covered_by_relro {
            return false;
        }
    }
    if dyn_info
        .loader_write_ranges()
        .into_iter()
        .any(|(lw_lo, lw_hi, _)| slot_va < lw_hi && lw_lo < slot_end)
    {
        return false;
    }

    // Require unique runtime PT_DYNAMIC relocation at `slot_va` (no section
    // conflict, no wider TLSDESC/COPY overlap) and eager binding for JUMP_SLOT.
    let all_overlapping = dyn_info
        .all_relocs()
        .filter(|dr| dr.r_offset < slot_end && slot_va < dr.r_offset.saturating_add(dr.width))
        .count();
    let runtime_matching: Vec<&DynReloc> = dyn_info
        .runtime_relocs
        .iter()
        .filter(|dr| dr.r_offset < slot_end && slot_va < dr.r_offset.saturating_add(dr.width))
        .collect();
    if all_overlapping != 1 || runtime_matching.len() != 1 {
        return false;
    }
    let dr = runtime_matching[0];
    let Some(dsym) = dr.sym_info.as_ref() else {
        return false;
    };
    dr.r_offset == slot_va
        && dr.r_addend == 0
        && u32::from(dsym.st_shndx) == SHN_UNDEF
        && dsym.name.as_deref() == Some(target_name)
        && dsym.bind() != STB_LOCAL
        && dsym.sym_type() != STT_GNU_IFUNC
        && match dr.r_type {
            R_X86_64_GLOB_DAT => true,
            R_X86_64_JUMP_SLOT => dyn_info.has_bind_now,
            _ => false,
        }
}

#[allow(clippy::too_many_arguments)]
fn verify_aarch64_direct_branch(
    linked: &Elf64<'_>,
    objects: &[(&str, Elf64<'_>)],
    obj: &Elf64<'_>,
    obj_sym: &Symbol,
    target_sym: &Symbol,
    r: &Rela,
    sym_name: &str,
    linked_va: u64,
    branch_target: u64,
    findings: &mut Vec<Finding>,
) {
    let landing_sym = linked
        .symbols
        .iter()
        .find(|s| s.is_defined() && s.st_value == branch_target && !s.name.is_empty());
    let looks_like_thunk = landing_sym.is_some_and(|s| is_thunk_name(&s.name));

    let Some(expected_va) = resolve_direct_symbol_va(
        linked, objects, obj, obj_sym, target_sym, r.r_addend, 0, linked_va,
    ) else {
        push_finding(
            findings,
            if looks_like_thunk {
                "AARCH64_THUNK_INDIRECTION"
            } else {
                "AARCH64_RELOC_TARGET_MISMATCH"
            },
            Some(sym_name),
            format!(
                "AArch64 branch to `{}` lands at 0x{branch_target:x} without direct symbol match",
                target_sym.name
            ),
        );
        return;
    };

    if branch_target != expected_va || looks_like_thunk {
        let landing_desc = landing_sym.map_or("unnamed".to_owned(), |s| s.name.clone());
        push_finding(
            findings,
            "AARCH64_THUNK_INDIRECTION",
            Some(sym_name),
            format!(
                "AArch64 branch to `{}` targets 0x{branch_target:x} (`{landing_desc}`) \
                 instead of direct VA 0x{expected_va:x} (veneer/thunk indirection forbidden)",
                target_sym.name
            ),
        );
    }
}

fn is_thunk_name(name: &str) -> bool {
    name.contains("AArch64AbsLongThunk")
        || name.contains("AArch64ADRPThunk")
        || name.contains("AArch64Thunk")
        || name.contains("veneer")
        || name.contains("__thunk")
}

#[allow(clippy::too_many_arguments)]
fn resolve_direct_symbol_va(
    linked: &Elf64<'_>,
    objects: &[(&str, Elf64<'_>)],
    _obj: &Elf64<'_>,
    obj_sym: &Symbol,
    target_sym: &Symbol,
    addend: i64,
    pc_bias: i64,
    linked_va: u64,
) -> Option<u64> {
    if target_sym.sym_type() == STT_GNU_IFUNC || target_sym.sym_type() == STT_SECTION {
        return None;
    }
    let semantic_addend = addend.checked_sub(pc_bias)?;
    // Only offsets strictly inside the verified symbol's own byte range are
    // guaranteed rigid with `linked_va`; sibling symbols in the same section
    // must be resolved through `linked.symbols`, and out-of-range addends
    // escaping `obj_sym` fail closed.
    if target_sym.is_defined() && target_sym.st_shndx == obj_sym.st_shndx {
        let sym_lo = obj_sym.st_value;
        let sym_hi = sym_lo.checked_add(obj_sym.st_size)?;
        let starts_inside_self = target_sym.st_value >= sym_lo && target_sym.st_value < sym_hi;
        if starts_inside_self {
            let target_off = (target_sym.st_value as i128) + (semantic_addend as i128);
            if target_off < (sym_lo as i128) || target_off >= (sym_hi as i128) {
                return None;
            }
            let delta =
                (target_sym.st_value as i128) - (obj_sym.st_value as i128) + (addend as i128);
            let va = (linked_va as i128) + delta;
            return u64::try_from(va).ok();
        }
    }
    if target_sym.name.is_empty() {
        return None;
    }
    let target_is_local = target_sym.bind() == STB_LOCAL;
    // Under ELF gABI, a non-local `STV_HIDDEN`/`STV_INTERNAL` symbol (on the
    // relocation target itself, or on its unique cross-object pre-link
    // definition when `target_sym` is `SHN_UNDEF`) may be demoted to
    // `STB_LOCAL` in linked `.symtab`.
    let target_is_hidden = if target_is_local {
        false
    } else if sym_is_hidden_or_internal(target_sym) {
        true
    } else if !target_sym.is_defined() {
        let mut defs = objects
            .iter()
            .flat_map(|(_, o)| &o.symbols)
            .filter(|s| s.is_defined() && s.bind() != STB_LOCAL && s.name == target_sym.name);
        match (defs.next(), defs.next()) {
            (Some(def), None) => sym_is_hidden_or_internal(def),
            _ => false,
        }
    } else {
        false
    };
    if target_is_hidden && linked.dynsyms.iter().any(|s| s.name == target_sym.name) {
        return None;
    }
    let matched: Vec<&Symbol> = linked
        .symbols
        .iter()
        .filter(|s| {
            s.is_defined()
                && s.name == target_sym.name
                && if target_is_local {
                    s.bind() == STB_LOCAL
                } else if target_is_hidden {
                    true
                } else {
                    s.bind() != STB_LOCAL
                }
        })
        .collect();
    if matched.len() == 1 {
        let sym = matched[0];
        if sym.sym_type() == STT_GNU_IFUNC {
            return None;
        }
        if sym.sym_type() == STT_FUNC
            && sym.st_size > 0
            && (semantic_addend < 0 || (semantic_addend as u64) >= sym.st_size)
        {
            return None;
        }
        let va = (sym.st_value as i128) + (addend as i128);
        return u64::try_from(va).ok();
    }
    None
}

fn is_section_rodata(obj: &Elf64<'_>, shndx: u32) -> bool {
    let Some(sh) = obj.shdrs.get(shndx as usize) else {
        return false;
    };
    // Intentionally include `SHF_COMPRESSED` here so compressed `.rodata`
    // sections route into `.rodata` verification and fail closed in
    // `section_bytes` instead of bypassing `.rodata` auditing.
    sh.sh_type == SHT_PROGBITS
        && (sh.sh_flags & SHF_ALLOC) != 0
        && (sh.sh_flags & (SHF_WRITE | SHF_EXECINSTR)) == 0
}

/// Resolve whether `target_sym` refers to read-only `.rodata` either in the
/// caller's object or across any other pre-link `--object` input.
fn resolve_rodata_origin<'a>(
    caller_idx: usize,
    caller_obj: &'a Elf64<'a>,
    objects: &'a [(&str, Elf64<'a>)],
    target_sym: &'a Symbol,
) -> RodataOrigin<'a> {
    if target_sym.is_defined() {
        return if is_section_rodata(caller_obj, target_sym.st_shndx) {
            RodataOrigin::Found { obj_idx: caller_idx, obj: caller_obj, sym: target_sym }
        } else {
            RodataOrigin::None
        };
    }
    if target_sym.bind() == STB_LOCAL || target_sym.name.is_empty() {
        return RodataOrigin::None;
    }
    let mut found: Vec<(usize, &'a Elf64<'a>, &'a Symbol)> = Vec::new();
    for (other_idx, (_, other_obj)) in objects.iter().enumerate() {
        for s in &other_obj.symbols {
            if s.is_defined() && s.bind() != STB_LOCAL && s.name == target_sym.name {
                found.push((other_idx, other_obj, s));
            }
        }
    }
    if found.len() > 1 {
        return RodataOrigin::Ambiguous(format!(
            "cross-object symbol `{}` defined in {} pre-link objects",
            target_sym.name,
            found.len()
        ));
    }
    if let Some((ro_idx, ro_obj, ro_sym)) = found.first().copied() {
        if is_section_rodata(ro_obj, ro_sym.st_shndx) {
            return RodataOrigin::Found { obj_idx: ro_idx, obj: ro_obj, sym: ro_sym };
        }
    }
    RodataOrigin::None
}

/// Record a verified non-`SHF_MERGE` `.rodata` range and reject cross-object
/// or cross-section `--icf=all` overlap with previously verified `.rodata`
/// ranges (even when local symbols are stripped by `ld -x`).
#[allow(clippy::too_many_arguments)]
fn record_and_check_rodata_origin_overlap(
    verified_rodata_ranges: &mut Vec<VerifiedRodataRange>,
    sym_name: &str,
    target_label: &str,
    linked_va: u64,
    ro_end: u64,
    obj_idx: usize,
    shndx: u32,
    obj_off: u64,
    len: u64,
    findings: &mut Vec<Finding>,
) {
    for prev in verified_rodata_ranges.iter() {
        if linked_va < prev.linked_end && prev.linked_va < ro_end {
            let same_sec = prev.obj_idx == obj_idx && prev.shndx == shndx;
            let rigid_same_base = prev
                .linked_va
                .checked_sub(prev.obj_off)
                .zip(linked_va.checked_sub(obj_off))
                .is_some_and(|(a, b)| a == b);
            let prelink_overlap = obj_off < prev.obj_off.saturating_add(prev.len)
                && prev.obj_off < obj_off.saturating_add(len);
            if !(same_sec && rigid_same_base && prelink_overlap) {
                push_finding(
                    findings,
                    "ICF_ALIASING",
                    Some(sym_name),
                    format!(
                        "verified .rodata `{target_label}` [0x{linked_va:x}..0x{ro_end:x}) \
                         aliases distinct pre-link .rodata `{}` [0x{:x}..0x{:x}) \
                         (unintended --icf/alias)",
                        prev.name, prev.linked_va, prev.linked_end
                    ),
                );
            }
        }
    }
    if !verified_rodata_ranges.iter().any(|p| {
        p.linked_va == linked_va
            && p.linked_end == ro_end
            && p.obj_idx == obj_idx
            && p.shndx == shndx
            && p.obj_off == obj_off
            && p.len == len
    }) {
        verified_rodata_ranges.push(VerifiedRodataRange {
            linked_va,
            linked_end: ro_end,
            obj_idx,
            shndx,
            obj_off,
            len,
            name: target_label.to_owned(),
        });
    }
}

/// Reject `--icf=all` folding on a non-`SHF_MERGE` `STT_SECTION` `.rodata`
/// target against both previously verified `.rodata` origins and linked
/// `.symtab`/`.dynsym` symbols not owned by `(ro_obj, shndx)`.
#[allow(clippy::too_many_arguments)]
fn audit_section_rodata_icf(
    linked: &Elf64<'_>,
    ro_obj_idx: usize,
    ro_obj: &Elf64<'_>,
    shndx: u32,
    sec_name: &str,
    sym_name: &str,
    sec_base: u64,
    sec_len: u64,
    verified_rodata_ranges: &mut Vec<VerifiedRodataRange>,
    findings: &mut Vec<Finding>,
) {
    if sec_len == 0 {
        return;
    }
    let Some(sec_end) = sec_base.checked_add(sec_len) else {
        push_finding(
            findings,
            "RODATA_UNRESOLVABLE",
            Some(sym_name),
            format!(".rodata section `{sec_name}` VA range overflow"),
        );
        return;
    };
    record_and_check_rodata_origin_overlap(
        verified_rodata_ranges,
        sym_name,
        sec_name,
        sec_base,
        sec_end,
        ro_obj_idx,
        shndx,
        0,
        sec_len,
        findings,
    );

    // Budget of symbols legitimately owned by `(ro_obj, shndx)` at their exact
    // rigid linked VA (`sec_base + st_value`), keyed by `(name, va)` to allow
    // gABI `STV_HIDDEN`/`STV_INTERNAL` -> `STB_LOCAL` demotion in `.symtab`
    // (never `.dynsym`).
    #[derive(Clone, Copy)]
    struct OwnedRodataSym {
        size: u64,
        pre_local: bool,
        pre_hidden: bool,
    }
    let mut owned_budget: BTreeMap<(String, u64), Vec<OwnedRodataSym>> = BTreeMap::new();
    let mut reported_hidden_dynsym = BTreeSet::new();
    for s in &ro_obj.symbols {
        if s.is_defined()
            && s.st_shndx == shndx
            && !s.name.is_empty()
            && !matches!(s.sym_type(), STT_SECTION | STT_FILE)
        {
            let pre_hidden = sym_is_hidden_or_internal(s);
            if pre_hidden
                && linked.dynsyms.iter().any(|d| d.name == s.name)
                && reported_hidden_dynsym.insert(s.name.clone())
            {
                push_finding(
                    findings,
                    "DYNSYM_MISMATCH",
                    Some(sym_name),
                    format!(
                        "hidden/internal .rodata symbol `{}` in `{sec_name}` must not appear \
                         in .dynsym",
                        s.name
                    ),
                );
            }
            if let Some(va) = sec_base.checked_add(s.st_value) {
                owned_budget.entry((s.name.clone(), va)).or_default().push(OwnedRodataSym {
                    size: s.st_size,
                    pre_local: s.bind() == STB_LOCAL,
                    pre_hidden,
                });
            }
        }
    }
    let mut rem_symtab = owned_budget.clone();
    let mut rem_dynsym = owned_budget;
    let mut reported_aliases = BTreeSet::new();
    for (other, from_dynsym) in
        linked.symbols.iter().map(|s| (s, false)).chain(linked.dynsyms.iter().map(|s| (s, true)))
    {
        if !other.is_defined()
            || other.name.is_empty()
            || matches!(other.sym_type(), STT_SECTION | STT_FILE)
            || is_aarch64_mapping_symbol(linked.header.arch, other, from_dynsym)
        {
            continue;
        }
        let overlaps = if other.st_size == 0 {
            other.st_value >= sec_base && other.st_value < sec_end
        } else {
            let other_end = other.st_value.saturating_add(other.st_size);
            other.st_value < sec_end && sec_base < other_end
        };
        if !overlaps {
            continue;
        }
        let is_local = other.bind() == STB_LOCAL;
        let key = (other.name.clone(), other.st_value);
        if !(from_dynsym && is_local) {
            let pool = if from_dynsym { &mut rem_dynsym } else { &mut rem_symtab };
            if let Some(entries) = pool.get_mut(&key) {
                if let Some(pos) = entries.iter().position(|e| {
                    let size_ok = other.st_size == 0 || e.size == other.st_size;
                    let bind_ok = if from_dynsym {
                        !e.pre_local && !e.pre_hidden && !is_local
                    } else if e.pre_local {
                        is_local
                    } else if e.pre_hidden {
                        true
                    } else {
                        !is_local
                    };
                    size_ok && bind_ok
                }) {
                    entries.swap_remove(pos);
                    continue;
                }
            }
        }
        if reported_aliases.insert((other.name.clone(), other.st_value, from_dynsym)) {
            push_finding(
                findings,
                "ICF_ALIASING",
                Some(sym_name),
                format!(
                    "verified .rodata section `{sec_name}` [0x{sec_base:x}..0x{sec_end:x}) \
                     overlaps unowned linked symbol `{}` (va=0x{:x}, size={}, type={}) \
                     (unintended --icf/alias)",
                    other.name,
                    other.st_value,
                    other.st_size,
                    other.sym_type()
                ),
            );
        }
    }
}

/// Reject any pre-link relocation targeting a verified `.rodata` section
/// (`SHT_RELA` entries or `SHT_REL`/`SHT_RELR`/`SHT_CREL` sections), because
/// `.rodata` verification compares SHA-256 digests against unrelocated `.o`
/// bytes and does not allow relocated jump/pointer tables in `.rodata`.
fn reject_rodata_prelink_relocs(
    ro_obj: &Elf64<'_>,
    ro_sec_idx: usize,
    sec_name: &str,
    sym_name: &str,
    findings: &mut Vec<Finding>,
) -> bool {
    let mut rejected = false;
    for rsh in &ro_obj.shdrs {
        if matches!(rsh.sh_type, SHT_REL | SHT_RELR | SHT_CREL)
            && rsh.sh_info as usize == ro_sec_idx
        {
            push_finding(
                findings,
                "UNSUPPORTED_RELOC_SECTION",
                Some(sym_name),
                format!(
                    "object .rodata section `{sec_name}` has unsupported relocation \
                     section `{}`",
                    rsh.name
                ),
            );
            rejected = true;
        }
    }
    if let Some(relas) = ro_obj.relas_for_section(ro_sec_idx) {
        if !relas.is_empty() {
            push_finding(
                findings,
                "RODATA_RELOC_UNSUPPORTED",
                Some(sym_name),
                format!(
                    "object .rodata section `{sec_name}` contains {} pre-link relocation(s) \
                     (relocated .rodata is unsupported)",
                    relas.len()
                ),
            );
            rejected = true;
        }
    }
    rejected
}

#[allow(clippy::too_many_arguments)]
fn verify_named_rodata_symbol(
    linked: &Elf64<'_>,
    ro_obj_idx: usize,
    ro_obj: &Elf64<'_>,
    ro_sym: &Symbol,
    sym_name: &str,
    linked_va: u64,
    semantic_addend: i64,
    mismatch_code: &str,
    verified_rodata_ranges: &mut Vec<VerifiedRodataRange>,
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) {
    let ro_sec_idx = ro_sym.st_shndx as usize;
    let sh = &ro_obj.shdrs[ro_sec_idx];
    if reject_rodata_prelink_relocs(ro_obj, ro_sec_idx, &sh.name, sym_name, findings) {
        return;
    }
    let Ok(obj_sec_bytes) = ro_obj.section_bytes(sh) else {
        push_finding(
            findings,
            "RODATA_UNRESOLVABLE",
            Some(sym_name),
            format!("cannot read object .rodata section `{}`", sh.name),
        );
        return;
    };
    let expected = if ro_sym.st_size > 0 {
        (usize::try_from(ro_sym.st_value).ok(), usize::try_from(ro_sym.st_size).ok())
            .and_then_range(obj_sec_bytes)
    } else if (sh.sh_flags & SHF_MERGE) != 0 {
        usize::try_from(ro_sym.st_value)
            .ok()
            .and_then(|off| extract_merged_rodata_item(sh, obj_sec_bytes, off))
    } else {
        None
    };
    let Some(expected) = expected else {
        push_finding(
            findings,
            "RODATA_UNRESOLVABLE",
            Some(sym_name),
            format!("cannot slice .rodata symbol `{}` in `{}`", ro_sym.name, sh.name),
        );
        return;
    };
    if semantic_addend < 0 || (semantic_addend as u64) >= (expected.len() as u64) {
        push_finding(
            findings,
            mismatch_code,
            Some(sym_name),
            format!(
                ".rodata symbol `{}` offset {semantic_addend} out of bounds (len={})",
                ro_sym.name,
                expected.len()
            ),
        );
        return;
    }

    // Enforce linked symbol-table VA parity (and reject STT_GNU_IFUNC) so
    // relocations cannot redirect a named `.rodata` symbol to an unnamed copy
    // elsewhere in a read-only segment.
    if !ro_sym.name.is_empty() {
        let has_ifunc = linked
            .symbols
            .iter()
            .chain(linked.dynsyms.iter())
            .any(|s| s.is_defined() && s.name == ro_sym.name && s.sym_type() == STT_GNU_IFUNC);
        if has_ifunc {
            push_finding(
                findings,
                mismatch_code,
                Some(sym_name),
                format!(".rodata target `{}` resolves to STT_GNU_IFUNC in linked ELF", ro_sym.name),
            );
            return;
        }
        let ro_is_hidden = sym_is_hidden_or_internal(ro_sym);
        if ro_sym.bind() != STB_LOCAL && !ro_is_hidden {
            let linked_vas: BTreeSet<u64> = linked
                .symbols
                .iter()
                .chain(linked.dynsyms.iter())
                .filter(|s| s.is_defined() && s.bind() != STB_LOCAL && s.name == ro_sym.name)
                .map(|s| s.st_value)
                .collect();
            if linked_vas.len() != 1 || !linked_vas.contains(&linked_va) {
                push_finding(
                    findings,
                    mismatch_code,
                    Some(sym_name),
                    format!(
                        ".rodata symbol `{}` resolved to 0x{linked_va:x}, disagreeing with \
                         linked symbol table VAs {linked_vas:#x?}",
                        ro_sym.name
                    ),
                );
                return;
            }
        } else if ro_is_hidden {
            if linked.dynsyms.iter().any(|s| s.name == ro_sym.name) {
                push_finding(
                    findings,
                    "DYNSYM_MISMATCH",
                    Some(sym_name),
                    format!(
                        "hidden/internal .rodata symbol `{}` must not appear in .dynsym",
                        ro_sym.name
                    ),
                );
                return;
            }
            let linked_matches: Vec<&Symbol> =
                linked.symbols.iter().filter(|s| s.is_defined() && s.name == ro_sym.name).collect();
            if linked_matches.len() != 1 || linked_matches[0].st_value != linked_va {
                let vas: Vec<u64> = linked_matches.iter().map(|s| s.st_value).collect();
                push_finding(
                    findings,
                    mismatch_code,
                    Some(sym_name),
                    format!(
                        "hidden .rodata symbol `{}` resolved to 0x{linked_va:x}, disagreeing \
                         with linked .symtab definitions {vas:#x?}",
                        ro_sym.name
                    ),
                );
                return;
            }
        } else {
            let linked_local_vas: BTreeSet<u64> = linked
                .symbols
                .iter()
                .filter(|s| s.is_defined() && s.bind() == STB_LOCAL && s.name == ro_sym.name)
                .map(|s| s.st_value)
                .collect();
            if !linked_local_vas.is_empty() && !linked_local_vas.contains(&linked_va) {
                push_finding(
                    findings,
                    mismatch_code,
                    Some(sym_name),
                    format!(
                        "local .rodata symbol `{}` resolved to 0x{linked_va:x}, disagreeing \
                         with linked .symtab VAs {linked_local_vas:#x?}",
                        ro_sym.name
                    ),
                );
                return;
            }
        }
    }

    // Reject `--icf=all` folding of distinct non-`SHF_MERGE` named `.rodata`
    // symbols: check both linked `.symtab`/`.dynsym` (allowing at most one
    // exact binding-matched self-entry per table so duplicate same-named
    // locals or global aliases still fire) and cross-relocation pre-link
    // origins (catching stripped local symbols).
    if (sh.sh_flags & SHF_MERGE) == 0 && !expected.is_empty() {
        let Some(ro_end) = linked_va.checked_add(expected.len() as u64) else {
            push_finding(
                findings,
                "RODATA_UNRESOLVABLE",
                Some(sym_name),
                format!(".rodata symbol `{}` VA range overflow", ro_sym.name),
            );
            return;
        };
        record_and_check_rodata_origin_overlap(
            verified_rodata_ranges,
            sym_name,
            &ro_sym.name,
            linked_va,
            ro_end,
            ro_obj_idx,
            ro_sym.st_shndx,
            ro_sym.st_value,
            expected.len() as u64,
            findings,
        );

        let mut saw_self_symtab = false;
        let mut saw_self_dynsym = false;
        let mut reported_aliases = BTreeSet::new();
        for (other, from_dynsym) in linked
            .symbols
            .iter()
            .map(|s| (s, false))
            .chain(linked.dynsyms.iter().map(|s| (s, true)))
        {
            if !other.is_defined()
                || other.name.is_empty()
                || matches!(other.sym_type(), STT_SECTION | STT_FILE)
                || is_aarch64_mapping_symbol(linked.header.arch, other, from_dynsym)
            {
                continue;
            }
            let is_exact_self = other.name == ro_sym.name
                && linked_symtab_bind_compatible(ro_sym, other)
                && !(from_dynsym && sym_allows_linked_local(ro_sym))
                && other.st_value == linked_va
                && (other.st_size == 0 || other.st_size == expected.len() as u64);
            if is_exact_self {
                let slot = if from_dynsym { &mut saw_self_dynsym } else { &mut saw_self_symtab };
                if !*slot {
                    *slot = true;
                    continue;
                }
            }
            let overlaps = if other.st_size == 0 {
                other.st_value >= linked_va && other.st_value < ro_end
            } else {
                let other_end = other.st_value.saturating_add(other.st_size);
                other.st_value < ro_end && linked_va < other_end
            };
            if overlaps
                && reported_aliases.insert((other.name.clone(), other.st_value, from_dynsym))
            {
                push_finding(
                    findings,
                    "ICF_ALIASING",
                    Some(sym_name),
                    format!(
                        "verified .rodata symbol `{}` [0x{linked_va:x}..0x{ro_end:x}) \
                         overlaps linked symbol `{}` (va=0x{:x}, size={}, type={}) \
                         (unintended --icf/alias)",
                        ro_sym.name,
                        other.name,
                        other.st_value,
                        other.st_size,
                        other.sym_type()
                    ),
                );
            }
        }
    }
    check_rodata_slice(
        linked,
        sym_name,
        &ro_sym.name,
        linked_va,
        expected,
        rodata_checks,
        findings,
    );
}

#[allow(clippy::too_many_arguments)]
fn verify_x86_rodata_target(
    linked: &Elf64<'_>,
    ro_obj_idx: usize,
    ro_obj: &Elf64<'_>,
    obj_bytes: &[u8],
    rel_off: usize,
    ro_sym: &Symbol,
    r: &Rela,
    sym_name: &str,
    patch_va: u64,
    disp32: i32,
    target_base: u64,
    verified_rodata_ranges: &mut Vec<VerifiedRodataRange>,
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) {
    let ro_sec_idx = ro_sym.st_shndx as usize;
    let sh = &ro_obj.shdrs[ro_sec_idx];
    if reject_rodata_prelink_relocs(ro_obj, ro_sec_idx, &sh.name, sym_name, findings) {
        return;
    }
    let Ok(obj_sec_bytes) = ro_obj.section_bytes(sh) else {
        push_finding(
            findings,
            "RODATA_UNRESOLVABLE",
            Some(sym_name),
            format!("cannot read object .rodata section `{}`", sh.name),
        );
        return;
    };

    if ro_sym.sym_type() == STT_SECTION {
        let Some(pc_bias) = rip_rel_pc_bias(obj_bytes, rel_off) else {
            push_finding(
                findings,
                if (sh.sh_flags & SHF_MERGE) != 0 {
                    "RODATA_UNRESOLVABLE"
                } else {
                    "X86_DISP32_MISMATCH"
                },
                Some(sym_name),
                format!(
                    "cannot decode RIP-relative instruction at +0x{rel_off:x} to resolve \
                     .rodata `{}` pc_bias",
                    sh.name
                ),
            );
            return;
        };
        if (sh.sh_flags & SHF_MERGE) == 0 {
            let Some(sec_off) = r.r_addend.checked_sub(pc_bias) else {
                push_finding(
                    findings,
                    "X86_DISP32_MISMATCH",
                    Some(sym_name),
                    format!("addend overflow for .rodata `{}` at +0x{rel_off:x}", sh.name),
                );
                return;
            };
            if sec_off < 0 || (sec_off as u64) >= (obj_sec_bytes.len() as u64) {
                push_finding(
                    findings,
                    "X86_DISP32_MISMATCH",
                    Some(sym_name),
                    format!(
                        ".rodata section `{}` offset {sec_off} out of bounds (len={})",
                        sh.name,
                        obj_sec_bytes.len()
                    ),
                );
                return;
            }
            audit_section_rodata_icf(
                linked,
                ro_obj_idx,
                ro_obj,
                ro_sym.st_shndx,
                &sh.name,
                sym_name,
                target_base,
                obj_sec_bytes.len() as u64,
                verified_rodata_ranges,
                findings,
            );
            check_rodata_slice(
                linked,
                sym_name,
                &sh.name,
                target_base,
                obj_sec_bytes,
                rodata_checks,
                findings,
            );
            return;
        }
        let Some(item_off) = r.r_addend.checked_sub(pc_bias).and_then(|v| usize::try_from(v).ok())
        else {
            push_finding(
                findings,
                "RODATA_UNRESOLVABLE",
                Some(sym_name),
                format!(
                    "merged .rodata `{}` addend {} with pc_bias {pc_bias} is invalid",
                    sh.name, r.r_addend
                ),
            );
            return;
        };
        let Some(item_va) = checked_add_disp_minus_addend(patch_va, disp32, pc_bias) else {
            push_finding(
                findings,
                "RODATA_UNRESOLVABLE",
                Some(sym_name),
                format!("merged .rodata `{}` VA underflow", sh.name),
            );
            return;
        };
        let Some(expected) = extract_merged_rodata_item(sh, obj_sec_bytes, item_off) else {
            push_finding(
                findings,
                "RODATA_UNRESOLVABLE",
                Some(sym_name),
                format!("cannot slice merged .rodata `{}` at offset 0x{item_off:x}", sh.name),
            );
            return;
        };
        check_rodata_slice(
            linked,
            sym_name,
            &format!("{}+0x{item_off:x}", sh.name),
            item_va,
            expected,
            rodata_checks,
            findings,
        );
        return;
    }

    let Some(pc_bias) = rip_rel_pc_bias(obj_bytes, rel_off) else {
        push_finding(
            findings,
            "X86_DISP32_MISMATCH",
            Some(sym_name),
            format!(
                "cannot decode RIP-relative instruction at +0x{rel_off:x} for .rodata `{}`",
                ro_sym.name
            ),
        );
        return;
    };
    let Some(semantic_addend) = r.r_addend.checked_sub(pc_bias) else {
        push_finding(
            findings,
            "X86_DISP32_MISMATCH",
            Some(sym_name),
            format!("addend overflow for .rodata `{}` at +0x{rel_off:x}", ro_sym.name),
        );
        return;
    };

    verify_named_rodata_symbol(
        linked,
        ro_obj_idx,
        ro_obj,
        ro_sym,
        sym_name,
        target_base,
        semantic_addend,
        "X86_DISP32_MISMATCH",
        verified_rodata_ranges,
        rodata_checks,
        findings,
    );
}

#[allow(clippy::too_many_arguments)]
fn verify_aarch64_rodata_target(
    linked: &Elf64<'_>,
    ro_obj_idx: usize,
    ro_obj: &Elf64<'_>,
    ro_sym: &Symbol,
    r: &Rela,
    sym_name: &str,
    full_va: u64,
    verified_rodata_ranges: &mut Vec<VerifiedRodataRange>,
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) {
    let ro_sec_idx = ro_sym.st_shndx as usize;
    let sh = &ro_obj.shdrs[ro_sec_idx];
    if reject_rodata_prelink_relocs(ro_obj, ro_sec_idx, &sh.name, sym_name, findings) {
        return;
    }
    let Ok(obj_sec_bytes) = ro_obj.section_bytes(sh) else {
        push_finding(
            findings,
            "RODATA_UNRESOLVABLE",
            Some(sym_name),
            format!("cannot read object .rodata section `{}`", sh.name),
        );
        return;
    };

    if ro_sym.sym_type() == STT_SECTION {
        if (sh.sh_flags & SHF_MERGE) == 0 {
            if r.r_addend < 0 || (r.r_addend as u64) >= (obj_sec_bytes.len() as u64) {
                push_finding(
                    findings,
                    "AARCH64_RELOC_TARGET_MISMATCH",
                    Some(sym_name),
                    format!(
                        "AArch64 .rodata `{}` addend {} out of bounds (len={})",
                        sh.name,
                        r.r_addend,
                        obj_sec_bytes.len()
                    ),
                );
                return;
            }
            let Some(sec_base) = u64::try_from((full_va as i128) - (r.r_addend as i128)).ok()
            else {
                push_finding(
                    findings,
                    "RODATA_UNRESOLVABLE",
                    Some(sym_name),
                    format!("AArch64 .rodata `{}` base VA underflow", sh.name),
                );
                return;
            };
            audit_section_rodata_icf(
                linked,
                ro_obj_idx,
                ro_obj,
                ro_sym.st_shndx,
                &sh.name,
                sym_name,
                sec_base,
                obj_sec_bytes.len() as u64,
                verified_rodata_ranges,
                findings,
            );
            check_rodata_slice(
                linked,
                sym_name,
                &sh.name,
                sec_base,
                obj_sec_bytes,
                rodata_checks,
                findings,
            );
            return;
        }
        let Some(item_off) = usize::try_from(r.r_addend).ok() else {
            push_finding(
                findings,
                "RODATA_UNRESOLVABLE",
                Some(sym_name),
                format!("negative addend {} on merged .rodata", r.r_addend),
            );
            return;
        };
        let Some(expected) = extract_merged_rodata_item(sh, obj_sec_bytes, item_off) else {
            push_finding(
                findings,
                "RODATA_UNRESOLVABLE",
                Some(sym_name),
                format!("cannot slice merged .rodata `{}` at offset 0x{item_off:x}", sh.name),
            );
            return;
        };
        check_rodata_slice(
            linked,
            sym_name,
            &format!("{}+0x{item_off:x}", sh.name),
            full_va,
            expected,
            rodata_checks,
            findings,
        );
        return;
    }

    let Some(sym_va) = u64::try_from((full_va as i128) - (r.r_addend as i128)).ok() else {
        push_finding(
            findings,
            "RODATA_UNRESOLVABLE",
            Some(sym_name),
            format!("AArch64 .rodata symbol `{}` VA underflow", ro_sym.name),
        );
        return;
    };
    verify_named_rodata_symbol(
        linked,
        ro_obj_idx,
        ro_obj,
        ro_sym,
        sym_name,
        sym_va,
        r.r_addend,
        "AARCH64_RELOC_TARGET_MISMATCH",
        verified_rodata_ranges,
        rodata_checks,
        findings,
    );
}

fn extract_merged_rodata_item<'a>(
    sh: &SectionHeader,
    sec_bytes: &'a [u8],
    item_off: usize,
) -> Option<&'a [u8]> {
    if (sh.sh_flags & SHF_STRINGS) != 0 {
        let char_size = if sh.sh_entsize == 0 { 1 } else { usize::try_from(sh.sh_entsize).ok()? };
        if char_size == 0 || !item_off.is_multiple_of(char_size) {
            return None;
        }
        let tail = sec_bytes.get(item_off..)?;
        let nul_idx = tail.chunks_exact(char_size).position(|unit| unit.iter().all(|&b| b == 0))?;
        let byte_len = (nul_idx + 1).checked_mul(char_size)?;
        return tail.get(..byte_len);
    }
    let entsize = usize::try_from(sh.sh_entsize).ok()?;
    if entsize > 0 {
        return sec_bytes.get(item_off..item_off.checked_add(entsize)?);
    }
    None
}

fn check_rodata_slice(
    linked: &Elf64<'_>,
    sym_name: &str,
    target_label: &str,
    linked_va: u64,
    expected: &[u8],
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) {
    if expected.is_empty() {
        push_finding(
            findings,
            "RODATA_UNRESOLVABLE",
            Some(sym_name),
            format!(".rodata target `{target_label}` resolved to 0 bytes"),
        );
        return;
    }
    let expected_hash = sha256_hex(expected);
    let (actual, seg) = match linked.va_to_segment_slice(linked_va, expected.len() as u64) {
        Ok(pair) => pair,
        Err(e) => {
            push_finding(
                findings,
                "RODATA_MISMATCH",
                Some(sym_name),
                format!(".rodata target `{target_label}` unmapped: {e}"),
            );
            rodata_checks.push(RodataCheck {
                symbol: sym_name.to_owned(),
                target: target_label.to_owned(),
                linked_va,
                len: expected.len(),
                sha256: expected_hash,
                ok: false,
            });
            return;
        }
    };
    let ro_ok = (seg.p_flags & PF_R) != 0 && (seg.p_flags & (PF_W | PF_X)) == 0;
    if !ro_ok {
        push_finding(
            findings,
            "RODATA_NOT_READONLY",
            Some(sym_name),
            format!(
                ".rodata target `{target_label}` at 0x{linked_va:x} is mapped in \
                 non-RO PT_LOAD[{}] (p_flags=0x{:x})",
                seg.index, seg.p_flags
            ),
        );
    }
    let actual_hash = sha256_hex(actual);
    let bytes_ok = actual_hash == expected_hash;
    if !bytes_ok {
        push_finding(
            findings,
            "RODATA_MISMATCH",
            Some(sym_name),
            format!(
                ".rodata target `{target_label}` at 0x{linked_va:x} SHA-256 mismatch: \
                 expected {expected_hash}, got {actual_hash}"
            ),
        );
    }
    rodata_checks.push(RodataCheck {
        symbol: sym_name.to_owned(),
        target: target_label.to_owned(),
        linked_va,
        len: expected.len(),
        sha256: actual_hash,
        ok: ro_ok && bytes_ok,
    });
}

fn scan_forbidden_syscalls(
    arch: Arch,
    sym_name: &str,
    linked_va: u64,
    code: &[u8],
    patch_mask: &[bool],
    findings: &mut Vec<Finding>,
) {
    match arch {
        Arch::X86_64 => {
            for i in 0..code.len().saturating_sub(1) {
                if patch_mask[i] || patch_mask[i + 1] {
                    continue;
                }
                let name = match (code[i], code[i + 1]) {
                    (0x0f, 0x05) => Some("syscall (0f 05)"),
                    (0x0f, 0x34) => Some("sysenter (0f 34)"),
                    (0xcd, 0x80) => Some("int 0x80 (cd 80)"),
                    _ => None,
                };
                if let Some(insn) = name {
                    push_finding(
                        findings,
                        "FORBIDDEN_SYSCALL_INSN",
                        Some(sym_name),
                        format!(
                            "unallowlisted {insn} at +0x{i:x} (va 0x{:x})",
                            linked_va + i as u64
                        ),
                    );
                }
            }
        }
        Arch::AArch64 => {
            for (idx, chunk) in code.as_chunks::<4>().0.iter().enumerate() {
                let insn = u32::from_le_bytes(*chunk);
                if (insn & 0xffe0_001f) == 0xd400_0001 {
                    let off = idx * 4;
                    push_finding(
                        findings,
                        "FORBIDDEN_SYSCALL_INSN",
                        Some(sym_name),
                        format!(
                            "unallowlisted AArch64 svc (0x{insn:08x}) at +0x{off:x} \
                             (va 0x{:x})",
                            linked_va + off as u64
                        ),
                    );
                }
            }
        }
    }
}

fn checked_add_disp_minus_addend(patch_va: u64, disp32: i32, addend: i64) -> Option<u64> {
    let val = (patch_va as i128) + (disp32 as i128) - (addend as i128);
    u64::try_from(val).ok()
}

fn sext(val: u32, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((i64::from(val)) << shift) >> shift
}

trait SliceRangeExt {
    fn and_then_range(self, bytes: &[u8]) -> Option<&[u8]>;
}

impl SliceRangeExt for (Option<usize>, Option<usize>) {
    fn and_then_range(self, bytes: &[u8]) -> Option<&[u8]> {
        let (Some(start), Some(len)) = self else {
            return None;
        };
        let end = start.checked_add(len)?;
        bytes.get(start..end)
    }
}
