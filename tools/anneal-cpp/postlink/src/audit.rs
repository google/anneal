// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Post-link mixed-ELF64 audit engine: byte-fidelity, allowlisted relocations,
//! `.rodata` hash verification, `--icf` aliasing detection, image hardening,
//! and forbidden syscall-instruction scanning.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

use anneal_lower_common::digest::sha256_hex;
use serde::{Deserialize, Serialize};

use crate::elf::{
    Arch, Elf64, ElfType, GnuProperties, Rela, SectionHeader, StackSizeEntry, Symbol, PF_R, PF_W,
    PF_X, PT_GNU_RELRO, PT_GNU_STACK, PT_LOAD, R_AARCH64_ADD_ABS_LO12_NC,
    R_AARCH64_ADR_PREL_PG_HI21, R_AARCH64_CALL26, R_AARCH64_JUMP26, R_X86_64_GOTPCREL,
    R_X86_64_GOTPCRELX, R_X86_64_GOTTPOFF, R_X86_64_PC32, R_X86_64_PLT32, R_X86_64_REX_GOTPCRELX,
    SHF_ALLOC, SHF_COMPRESSED, SHF_EXECINSTR, SHF_MERGE, SHF_STRINGS, SHF_WRITE, SHT_PROGBITS,
    SHT_REL, SHT_RELR, STB_LOCAL, STT_FUNC, STT_GNU_IFUNC, STT_SECTION,
};

pub const SCHEMA_VERSION: u32 = 1;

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
        findings.push(Finding {
            code: "MANIFEST_INVALID".to_owned(),
            symbol: None,
            message: format!(
                "unsupported manifest schema_version {} (expected {SCHEMA_VERSION})",
                manifest.schema_version
            ),
        });
    }
    if manifest.symbols.is_empty() {
        findings.push(Finding {
            code: "MANIFEST_INVALID".to_owned(),
            symbol: None,
            message: "manifest contains zero verified symbols".to_owned(),
        });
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
            findings.push(Finding {
                code: "OBJECT_ARCH_MISMATCH".to_owned(),
                symbol: None,
                message: format!(
                    "object `{}` arch {} does not match linked ELF arch {}",
                    input.label, obj.header.arch, linked.header.arch
                ),
            });
        }
        for sh in &obj.shdrs {
            if is_fat_lto_section(&sh.name) {
                findings.push(Finding {
                    code: "FAT_LTO_OBJECT".to_owned(),
                    symbol: None,
                    message: format!(
                        "object `{}` contains FatLTO/bitcode section `{}`; \
                         post-link audit rejects LTO re-compilation inputs",
                        input.label, sh.name
                    ),
                });
            }
        }
        objects.push((input.label.as_str(), obj));
    }

    // 1. Image & ABI hardening checks.
    let wx_ok = audit_wx(&linked, &mut findings);
    let gnu_stack_ok = audit_gnu_stack(&linked, config, &mut findings);
    let relro = audit_relro(&linked, config, &mut findings);
    let gnu_properties = audit_gnu_properties(&linked, config, &mut findings);

    // 2. Per-symbol byte fidelity, relocations, `.rodata`, ICF, and syscalls.
    let mut symbol_audits = Vec::with_capacity(manifest.symbols.len());
    let mut rodata_checks = Vec::new();
    let mut verified_ranges: Vec<(u64, u64, String)> = Vec::new();
    let mut verified_vas = BTreeSet::new();

    for entry in &manifest.symbols {
        let audit = audit_one_symbol(
            &linked,
            &objects,
            entry,
            &mut verified_ranges,
            &mut rodata_checks,
            &mut findings,
        );
        if let Some(va) = audit.linked_va {
            verified_vas.insert(va);
        }
        symbol_audits.push(audit);
    }

    // 3. `.stack_sizes` worst-case frame summary and optional bound gate.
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

fn is_fat_lto_section(name: &str) -> bool {
    name.starts_with(".gnu.lto_") || name == ".llvmbc" || name == ".llvmcmd"
}

fn audit_wx(linked: &Elf64<'_>, findings: &mut Vec<Finding>) -> bool {
    let mut ok = true;
    let file_len = linked.raw_bytes().len() as u64;
    let mut load_count = 0usize;
    for ph in &linked.phdrs {
        if ph.p_type != PT_LOAD {
            continue;
        }
        load_count += 1;
        if (ph.p_flags & PF_W) != 0 && (ph.p_flags & PF_X) != 0 {
            ok = false;
            findings.push(Finding {
                code: "WX_VIOLATION".to_owned(),
                symbol: None,
                message: format!(
                    "PT_LOAD[{}] at vaddr 0x{:x} has both PF_W and PF_X",
                    ph.index, ph.p_vaddr
                ),
            });
        }
        let file_end_bad = ph.p_offset.checked_add(ph.p_filesz).is_none_or(|end| end > file_len);
        let mem_bad = ph.p_filesz > ph.p_memsz || ph.p_vaddr.checked_add(ph.p_memsz).is_none();
        if file_end_bad || mem_bad {
            ok = false;
            findings.push(Finding {
                code: "LOAD_SEGMENT_INVALID".to_owned(),
                symbol: None,
                message: format!("PT_LOAD[{}] has invalid file or memory bounds", ph.index),
            });
        }
    }
    if load_count == 0 {
        ok = false;
        findings.push(Finding {
            code: "LOAD_SEGMENT_INVALID".to_owned(),
            symbol: None,
            message: "linked ELF contains no PT_LOAD segments".to_owned(),
        });
    }
    ok
}

fn audit_gnu_stack(linked: &Elf64<'_>, config: &AuditConfig, findings: &mut Vec<Finding>) -> bool {
    let stacks: Vec<_> = linked.phdrs.iter().filter(|p| p.p_type == PT_GNU_STACK).collect();
    if stacks.is_empty() {
        if config.allow_missing_gnu_stack {
            return true;
        }
        findings.push(Finding {
            code: "GNU_STACK_MISSING".to_owned(),
            symbol: None,
            message: "PT_GNU_STACK program header is missing \
                      (pass --allow-missing-gnu-stack to opt out)"
                .to_owned(),
        });
        return false;
    }
    if stacks.len() > 1 {
        findings.push(Finding {
            code: "GNU_STACK_DUPLICATE".to_owned(),
            symbol: None,
            message: format!("found {} PT_GNU_STACK program headers", stacks.len()),
        });
        return false;
    }
    if (stacks[0].p_flags & PF_X) != 0 {
        findings.push(Finding {
            code: "GNU_STACK_EXECUTABLE".to_owned(),
            symbol: None,
            message: format!("PT_GNU_STACK has PF_X set (p_flags=0x{:x})", stacks[0].p_flags),
        });
        return false;
    }
    true
}

fn section_covered_by(sh: &SectionHeader, start: u64, end: u64) -> bool {
    sh.sh_addr >= start && sh.sh_addr.checked_add(sh.sh_size).is_some_and(|sh_end| sh_end <= end)
}

fn audit_relro(
    linked: &Elf64<'_>,
    config: &AuditConfig,
    findings: &mut Vec<Finding>,
) -> RelroReport {
    let relros: Vec<_> = linked.phdrs.iter().filter(|p| p.p_type == PT_GNU_RELRO).collect();
    let Some(relro) = relros.first() else {
        if config.require_relro {
            findings.push(Finding {
                code: "RELRO_MISSING".to_owned(),
                symbol: None,
                message: "PT_GNU_RELRO program header is missing (--require-relro)".to_owned(),
            });
        }
        return RelroReport::default();
    };
    let Some(end) = relro.p_vaddr.checked_add(relro.p_memsz) else {
        findings.push(Finding {
            code: "RELRO_INVALID".to_owned(),
            symbol: None,
            message: "PT_GNU_RELRO range overflows u64".to_owned(),
        });
        return RelroReport::default();
    };
    let in_load = linked.phdrs.iter().any(|p| {
        p.p_type == PT_LOAD
            && relro.p_vaddr >= p.p_vaddr
            && p.p_vaddr.checked_add(p.p_memsz).is_some_and(|seg_end| end <= seg_end)
    });
    if relro.p_memsz == 0 || !in_load {
        findings.push(Finding {
            code: "RELRO_INVALID".to_owned(),
            symbol: None,
            message: format!(
                "PT_GNU_RELRO [0x{:x}..0x{:x}) is empty or outside PT_LOAD",
                relro.p_vaddr, end
            ),
        });
    }
    let covers = |sec_name: &str| {
        linked
            .section_by_name(sec_name)
            .filter(|s| s.sh_size > 0)
            .map(|s| section_covered_by(s, relro.p_vaddr, end))
    };
    let covers_got = covers(".got");
    let covers_got_plt = covers(".got.plt");
    let covers_dynamic = covers(".dynamic");
    if config.require_relro && covers_got == Some(false) {
        findings.push(Finding {
            code: "RELRO_GOT_UNCOVERED".to_owned(),
            symbol: None,
            message: ".got section is not covered by PT_GNU_RELRO".to_owned(),
        });
    }
    RelroReport {
        present: true,
        vaddr: Some(relro.p_vaddr),
        memsz: Some(relro.p_memsz),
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
            findings.push(Finding {
                code: "GNU_PROPERTY_PARSE_ERROR".to_owned(),
                symbol: None,
                message: e,
            });
            return GnuProperties::default();
        }
    };
    if config.require_cet_ibt && (linked.header.arch != Arch::X86_64 || !props.x86_ibt) {
        findings.push(Finding {
            code: "CET_IBT_MISSING".to_owned(),
            symbol: None,
            message: "required GNU_PROPERTY_X86_FEATURE_1_IBT flag is absent".to_owned(),
        });
    }
    if config.require_bti && (linked.header.arch != Arch::AArch64 || !props.aarch64_bti) {
        findings.push(Finding {
            code: "AARCH64_BTI_MISSING".to_owned(),
            symbol: None,
            message: "required GNU_PROPERTY_AARCH64_FEATURE_1_BTI flag is absent".to_owned(),
        });
    }
    if config.require_pac && (linked.header.arch != Arch::AArch64 || !props.aarch64_pac) {
        findings.push(Finding {
            code: "AARCH64_PAC_MISSING".to_owned(),
            symbol: None,
            message: "required GNU_PROPERTY_AARCH64_FEATURE_1_PAC flag is absent".to_owned(),
        });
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
            findings.push(Finding {
                code: "STACK_SIZES_PARSE_ERROR".to_owned(),
                symbol: None,
                message: e,
            });
            return StackSizesReport::default();
        }
    };
    let Some(entries) = parsed else {
        if let Some(limit) = config.max_stack_bytes {
            findings.push(Finding {
                code: "STACK_SIZES_MISSING".to_owned(),
                symbol: None,
                message: format!(
                    "--max-stack-bytes {limit} requested, but .stack_sizes section is absent"
                ),
            });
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
                findings.push(Finding {
                    code: "STACK_SIZE_EXCEEDED".to_owned(),
                    symbol: entry.symbol.clone(),
                    message: format!(
                        "stack frame {} B at 0x{:x} exceeds --max-stack-bytes {limit}",
                        entry.stack_bytes, entry.func_addr
                    ),
                });
            }
        }
        for &va in verified_vas {
            if !covered.contains(&va) {
                findings.push(Finding {
                    code: "STACK_SIZES_MISSING".to_owned(),
                    symbol: None,
                    message: format!(
                        "verified symbol at 0x{va:x} has no .stack_sizes entry \
                         under --max-stack-bytes {limit}"
                    ),
                });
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

fn audit_one_symbol(
    linked: &Elf64<'_>,
    objects: &[(&str, Elf64<'_>)],
    entry: &ManifestSymbol,
    verified_ranges: &mut Vec<(u64, u64, String)>,
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) -> SymbolAudit {
    let start_findings = findings.len();

    // Locate symbol uniquely across matching pre-link objects.
    let mut matches: Vec<(&str, &Elf64<'_>, &Symbol)> = Vec::new();
    for (label, obj) in objects {
        if let Some(filter) = entry.object.as_deref() {
            if !object_label_matches(label, filter) {
                continue;
            }
        }
        for sym in &obj.symbols {
            if sym.name == entry.name && sym.is_defined() {
                matches.push((label, obj, sym));
            }
        }
    }
    if matches.is_empty() {
        findings.push(Finding {
            code: "SYMBOL_MISSING_IN_OBJECT".to_owned(),
            symbol: Some(entry.name.clone()),
            message: format!("verified symbol `{}` not defined in pre-link objects", entry.name),
        });
        return SymbolAudit {
            name: entry.name.clone(),
            object: entry.object.clone().unwrap_or_default(),
            linked_va: None,
            size: 0,
            relocations_checked: 0,
            ok: false,
        };
    }
    if matches.len() > 1 {
        findings.push(Finding {
            code: "SYMBOL_AMBIGUOUS_IN_OBJECT".to_owned(),
            symbol: Some(entry.name.clone()),
            message: format!(
                "verified symbol `{}` matched {} pre-link definitions; specify `object`",
                entry.name,
                matches.len()
            ),
        });
        return SymbolAudit {
            name: entry.name.clone(),
            object: entry.object.clone().unwrap_or_default(),
            linked_va: None,
            size: 0,
            relocations_checked: 0,
            ok: false,
        };
    }

    let (obj_label, obj, obj_sym) = matches[0];
    let obj_sec_idx = obj_sym.st_shndx as usize;
    let Some(obj_sec) = obj.shdrs.get(obj_sec_idx) else {
        findings.push(Finding {
            code: "SYMBOL_INVALID_IN_OBJECT".to_owned(),
            symbol: Some(entry.name.clone()),
            message: format!(
                "symbol `{}` references out-of-bounds section {obj_sec_idx}",
                entry.name
            ),
        });
        return SymbolAudit {
            name: entry.name.clone(),
            object: obj_label.to_owned(),
            linked_va: None,
            size: obj_sym.st_size,
            relocations_checked: 0,
            ok: false,
        };
    };

    if obj_sym.st_size == 0
        || obj_sym.sym_type() == STT_GNU_IFUNC
        || obj_sec.sh_type != SHT_PROGBITS
        || (obj_sec.sh_flags & (SHF_ALLOC | SHF_EXECINSTR)) != (SHF_ALLOC | SHF_EXECINSTR)
        || (obj_sec.sh_flags & (SHF_WRITE | SHF_COMPRESSED)) != 0
    {
        findings.push(Finding {
            code: "SYMBOL_INVALID_IN_OBJECT".to_owned(),
            symbol: Some(entry.name.clone()),
            message: format!(
                "symbol `{}` in `{obj_label}` must be non-empty non-IFUNC code in \
                 an uncompressed RX SHT_PROGBITS section",
                entry.name
            ),
        });
        return SymbolAudit {
            name: entry.name.clone(),
            object: obj_label.to_owned(),
            linked_va: None,
            size: obj_sym.st_size,
            relocations_checked: 0,
            ok: false,
        };
    }

    // Reject SHT_REL / SHT_RELR targeting this object code section.
    for sh in &obj.shdrs {
        if (sh.sh_type == SHT_REL || sh.sh_type == SHT_RELR) && sh.sh_info as usize == obj_sec_idx {
            findings.push(Finding {
                code: "UNSUPPORTED_RELOC_SECTION".to_owned(),
                symbol: Some(entry.name.clone()),
                message: format!(
                    "object `{obj_label}` uses unsupported relocation section `{}` \
                     (only SHT_RELA is allowed)",
                    sh.name
                ),
            });
        }
    }

    let obj_sec_bytes = match obj.section_bytes(obj_sec) {
        Ok(b) => b,
        Err(e) => {
            findings.push(Finding {
                code: "SYMBOL_INVALID_IN_OBJECT".to_owned(),
                symbol: Some(entry.name.clone()),
                message: e,
            });
            return SymbolAudit {
                name: entry.name.clone(),
                object: obj_label.to_owned(),
                linked_va: None,
                size: obj_sym.st_size,
                relocations_checked: 0,
                ok: false,
            };
        }
    };
    let obj_start = usize::try_from(obj_sym.st_value).ok();
    let obj_len = usize::try_from(obj_sym.st_size).ok();
    let obj_bytes = match (obj_start, obj_len).and_then_range(obj_sec_bytes) {
        Some(b) => b,
        None => {
            findings.push(Finding {
                code: "SYMBOL_INVALID_IN_OBJECT".to_owned(),
                symbol: Some(entry.name.clone()),
                message: format!(
                    "symbol `{}` range [0x{:x}..+0x{:x}) exceeds `{}`",
                    entry.name, obj_sym.st_value, obj_sym.st_size, obj_sec.name
                ),
            });
            return SymbolAudit {
                name: entry.name.clone(),
                object: obj_label.to_owned(),
                linked_va: None,
                size: obj_sym.st_size,
                relocations_checked: 0,
                ok: false,
            };
        }
    };

    // Locate symbol in linked ELF.
    let linked_matches: Vec<&Symbol> =
        linked.symbols.iter().filter(|s| s.name == entry.name && s.is_defined()).collect();
    if linked_matches.len() != 1 {
        findings.push(Finding {
            code: "SYMBOL_MISSING_IN_LINKED".to_owned(),
            symbol: Some(entry.name.clone()),
            message: format!(
                "expected 1 defined linked symbol `{}`, found {}",
                entry.name,
                linked_matches.len()
            ),
        });
        return SymbolAudit {
            name: entry.name.clone(),
            object: obj_label.to_owned(),
            linked_va: None,
            size: obj_sym.st_size,
            relocations_checked: 0,
            ok: false,
        };
    }
    let linked_sym = linked_matches[0];
    let linked_va = linked_sym.st_value;
    if linked_sym.st_size != obj_sym.st_size {
        findings.push(Finding {
            code: "SYMBOL_SIZE_MISMATCH".to_owned(),
            symbol: Some(entry.name.clone()),
            message: format!(
                "linked size {} != pre-link size {} (possible LTO/linker rewrite)",
                linked_sym.st_size, obj_sym.st_size
            ),
        });
        return SymbolAudit {
            name: entry.name.clone(),
            object: obj_label.to_owned(),
            linked_va: Some(linked_va),
            size: obj_sym.st_size,
            relocations_checked: 0,
            ok: false,
        };
    }

    // Check `--icf` aliasing against other verified symbols and linked funcs.
    let Some(linked_end) = linked_va.checked_add(linked_sym.st_size) else {
        findings.push(Finding {
            code: "SYMBOL_NOT_RX".to_owned(),
            symbol: Some(entry.name.clone()),
            message: "linked symbol VA range overflows u64".to_owned(),
        });
        return SymbolAudit {
            name: entry.name.clone(),
            object: obj_label.to_owned(),
            linked_va: Some(linked_va),
            size: obj_sym.st_size,
            relocations_checked: 0,
            ok: false,
        };
    };
    for (other_start, other_end, other_name) in verified_ranges.iter() {
        if linked_va < *other_end && *other_start < linked_end {
            findings.push(Finding {
                code: "ICF_ALIASING".to_owned(),
                symbol: Some(entry.name.clone()),
                message: format!(
                    "verified symbol `{}` [0x{linked_va:x}..0x{linked_end:x}) aliases \
                     verified symbol `{other_name}` [0x{other_start:x}..0x{other_end:x})",
                    entry.name
                ),
            });
        }
    }
    verified_ranges.push((linked_va, linked_end, entry.name.clone()));

    for other in &linked.symbols {
        if other.is_defined()
            && other.sym_type() == STT_FUNC
            && other.st_size > 0
            && other.st_value == linked_va
            && other.name != entry.name
        {
            findings.push(Finding {
                code: "ICF_ALIASING".to_owned(),
                symbol: Some(entry.name.clone()),
                message: format!(
                    "verified symbol `{}` shares VA 0x{linked_va:x} with linked function `{}` \
                     (unintended --icf folding)",
                    entry.name, other.name
                ),
            });
        }
    }

    // Read linked bytes from owning PT_LOAD and verify RX (!W) permissions.
    let (linked_bytes, seg) = match linked.va_to_segment_slice(linked_va, obj_sym.st_size) {
        Ok(pair) => pair,
        Err(e) => {
            findings.push(Finding {
                code: "SYMBOL_NOT_RX".to_owned(),
                symbol: Some(entry.name.clone()),
                message: e,
            });
            return SymbolAudit {
                name: entry.name.clone(),
                object: obj_label.to_owned(),
                linked_va: Some(linked_va),
                size: obj_sym.st_size,
                relocations_checked: 0,
                ok: false,
            };
        }
    };
    if (seg.p_flags & PF_X) == 0 || (seg.p_flags & PF_W) != 0 {
        findings.push(Finding {
            code: "SYMBOL_NOT_RX".to_owned(),
            symbol: Some(entry.name.clone()),
            message: format!(
                "symbol `{}` mapped in PT_LOAD[{}] with non-RX flags 0x{:x}",
                entry.name, seg.index, seg.p_flags
            ),
        });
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
                    findings.push(Finding {
                        code: "RELOC_OUT_OF_BOUNDS".to_owned(),
                        symbol: Some(entry.name.clone()),
                        message: format!(
                            "relocation at section offset 0x{:x} straddles symbol boundary",
                            r.r_offset
                        ),
                    });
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
            findings.push(Finding {
                code: "RELOC_OVERLAP".to_owned(),
                symbol: Some(entry.name.clone()),
                message: format!("overlapping relocations at symbol offset 0x{rel_off:x}"),
            });
            continue;
        }
        patch_mask[rel_off..rel_off + 4].fill(true);
    }

    match linked.header.arch {
        Arch::X86_64 => audit_x86_64_relocs(
            linked,
            obj,
            obj_sym,
            &entry.name,
            linked_va,
            obj_bytes,
            linked_bytes,
            &sym_relas,
            rodata_checks,
            findings,
        ),
        Arch::AArch64 => audit_aarch64_relocs(
            linked,
            obj,
            obj_sym,
            &entry.name,
            linked_va,
            obj_bytes,
            linked_bytes,
            &sym_relas,
            rodata_checks,
            findings,
        ),
    }

    // Exact byte-fidelity check for every byte outside allowlisted patches.
    for (idx, (&ob, &lb)) in obj_bytes.iter().zip(linked_bytes.iter()).enumerate() {
        if !patch_mask[idx] && ob != lb {
            findings.push(Finding {
                code: "TEXT_BYTE_MISMATCH".to_owned(),
                symbol: Some(entry.name.clone()),
                message: format!(
                    "unallowlisted .text modification at +0x{idx:x} \
                     (va 0x{:x}): pre-link 0x{ob:02x} != linked 0x{lb:02x}",
                    linked_va + idx as u64
                ),
            });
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
    obj: &Elf64<'_>,
    obj_sym: &Symbol,
    sym_name: &str,
    linked_va: u64,
    _obj_bytes: &[u8],
    linked_bytes: &[u8],
    sym_relas: &[Rela],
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
            findings.push(Finding {
                code: "RELOC_OUT_OF_BOUNDS".to_owned(),
                symbol: Some(sym_name.to_owned()),
                message: format!("relocation symbol index {} out of bounds", r.r_sym),
            });
            continue;
        };

        match r.r_type {
            R_X86_64_GOTTPOFF => {
                findings.push(Finding {
                    code: "GOTTPOFF_FORBIDDEN".to_owned(),
                    symbol: Some(sym_name.to_owned()),
                    message: format!(
                        "R_X86_64_GOTTPOFF at +0x{rel_off:x} is forbidden \
                         (IE->LE linker relaxation rewrites movq to addq)"
                    ),
                });
            }
            R_X86_64_PC32 | R_X86_64_PLT32 => {
                let target_base = match checked_add_disp_minus_addend(patch_va, disp32, r.r_addend)
                {
                    Some(v) => v,
                    None => {
                        findings.push(Finding {
                            code: "X86_DISP32_MISMATCH".to_owned(),
                            symbol: Some(sym_name.to_owned()),
                            message: format!("PC32/PLT32 target VA underflow at +0x{rel_off:x}"),
                        });
                        continue;
                    }
                };
                if is_rodata_target(obj, target_sym) {
                    verify_x86_rodata_target(
                        linked,
                        obj,
                        target_sym,
                        r,
                        sym_name,
                        patch_va,
                        disp32,
                        target_base,
                        rodata_checks,
                        findings,
                    );
                } else {
                    verify_x86_code_or_data_target(
                        linked,
                        obj,
                        obj_sym,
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
            R_X86_64_GOTPCREL | R_X86_64_GOTPCRELX | R_X86_64_REX_GOTPCRELX => {
                let Some(got_va) = checked_add_disp_minus_addend(patch_va, disp32, r.r_addend)
                else {
                    findings.push(Finding {
                        code: "X86_GOT_SLOT_INVALID".to_owned(),
                        symbol: Some(sym_name.to_owned()),
                        message: format!("GOT slot VA underflow at +0x{rel_off:x}"),
                    });
                    continue;
                };
                let valid_slot = got_va.is_multiple_of(8)
                    && linked.va_to_segment_slice(got_va, 8).is_ok_and(|(_, seg)| {
                        (seg.p_flags & PF_R) != 0 && (seg.p_flags & PF_X) == 0
                    });
                if !valid_slot {
                    findings.push(Finding {
                        code: "X86_GOT_SLOT_INVALID".to_owned(),
                        symbol: Some(sym_name.to_owned()),
                        message: format!(
                            "GOT relocation at +0x{rel_off:x} resolves to invalid GOT slot \
                             0x{got_va:x}"
                        ),
                    });
                }
            }
            other => {
                findings.push(Finding {
                    code: "RELOC_UNALLOWLISTED".to_owned(),
                    symbol: Some(sym_name.to_owned()),
                    message: format!(
                        "unallowlisted x86-64 relocation type {other} at +0x{rel_off:x}"
                    ),
                });
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn audit_aarch64_relocs(
    linked: &Elf64<'_>,
    obj: &Elf64<'_>,
    obj_sym: &Symbol,
    sym_name: &str,
    linked_va: u64,
    obj_bytes: &[u8],
    linked_bytes: &[u8],
    sym_relas: &[Rela],
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) {
    if !obj_sym.st_size.is_multiple_of(4) || !linked_va.is_multiple_of(4) {
        findings.push(Finding {
            code: "SYMBOL_INVALID_IN_OBJECT".to_owned(),
            symbol: Some(sym_name.to_owned()),
            message: "AArch64 symbol VA and size must be 4-byte aligned".to_owned(),
        });
        return;
    }

    let sym_lo = obj_sym.st_value;
    let mut adrp_pages: BTreeMap<(u32, i64), u64> = BTreeMap::new();
    let mut lo12_seen: BTreeSet<(u32, i64)> = BTreeSet::new();

    // Pass 1: validate opcode/register masks and record ADRP target pages.
    for r in sym_relas {
        let rel_off = (r.r_offset - sym_lo) as usize;
        if !rel_off.is_multiple_of(4) {
            findings.push(Finding {
                code: "RELOC_OUT_OF_BOUNDS".to_owned(),
                symbol: Some(sym_name.to_owned()),
                message: format!("AArch64 relocation at unaligned offset +0x{rel_off:x}"),
            });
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
            findings.push(Finding {
                code: "RELOC_OUT_OF_BOUNDS".to_owned(),
                symbol: Some(sym_name.to_owned()),
                message: format!("relocation symbol index {} out of bounds", r.r_sym),
            });
            continue;
        };

        match r.r_type {
            R_AARCH64_CALL26 | R_AARCH64_JUMP26 => {
                let expected_op =
                    if r.r_type == R_AARCH64_CALL26 { 0x9400_0000u32 } else { 0x1400_0000u32 };
                if (obj_insn & 0xfc00_0000) != expected_op
                    || (linked_insn & 0xfc00_0000) != expected_op
                {
                    findings.push(Finding {
                        code: "AARCH64_OPCODE_MODIFIED".to_owned(),
                        symbol: Some(sym_name.to_owned()),
                        message: format!(
                            "CALL26/JUMP26 opcode mismatch at +0x{rel_off:x}: \
                             obj=0x{obj_insn:08x} linked=0x{linked_insn:08x}"
                        ),
                    });
                    continue;
                }
                let imm26 = sext(linked_insn & 0x03ff_ffff, 26);
                let target_va = patch_va.wrapping_add((imm26 << 2) as u64);
                verify_aarch64_direct_branch(
                    linked, obj, obj_sym, target_sym, r, sym_name, linked_va, target_va, findings,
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
                    findings.push(Finding {
                        code: "AARCH64_OPCODE_MODIFIED".to_owned(),
                        symbol: Some(sym_name.to_owned()),
                        message: format!(
                            "ADRP opcode/register modified at +0x{rel_off:x}: \
                             obj=0x{obj_insn:08x} linked=0x{linked_insn:08x}"
                        ),
                    });
                    continue;
                }
                let immlo = (linked_insn >> 29) & 0x3;
                let immhi = (linked_insn >> 5) & 0x7ffff;
                let imm21 = sext((immhi << 2) | immlo, 21);
                let target_page = (patch_va & !0xfffu64).wrapping_add((imm21 << 12) as u64);
                if let Some(expected_va) = resolve_direct_symbol_va(
                    linked, obj, obj_sym, target_sym, r.r_addend, linked_va,
                ) {
                    if target_page != (expected_va & !0xfffu64) {
                        findings.push(Finding {
                            code: "AARCH64_RELOC_TARGET_MISMATCH".to_owned(),
                            symbol: Some(sym_name.to_owned()),
                            message: format!(
                                "ADRP at +0x{rel_off:x} targets page 0x{target_page:x}, \
                                 expected 0x{:x}",
                                expected_va & !0xfffu64
                            ),
                        });
                    }
                }
                adrp_pages.insert((r.r_sym, r.r_addend), target_page);
            }
            R_AARCH64_ADD_ABS_LO12_NC => {
                // `ADD (immediate)` fixed bits + shift + Rn + Rd mask;
                // imm12 is bits 21..10.
                const ADD_LO12_MASK: u32 = 0xffc0_03ff;
                if (linked_insn & ADD_LO12_MASK) != (obj_insn & ADD_LO12_MASK) {
                    findings.push(Finding {
                        code: "AARCH64_OPCODE_MODIFIED".to_owned(),
                        symbol: Some(sym_name.to_owned()),
                        message: format!(
                            "ADD_ABS_LO12_NC opcode/register modified at +0x{rel_off:x}: \
                             obj=0x{obj_insn:08x} linked=0x{linked_insn:08x}"
                        ),
                    });
                    continue;
                }
                lo12_seen.insert((r.r_sym, r.r_addend));
            }
            other => {
                findings.push(Finding {
                    code: "RELOC_UNALLOWLISTED".to_owned(),
                    symbol: Some(sym_name.to_owned()),
                    message: format!(
                        "unallowlisted AArch64 relocation type {other} at +0x{rel_off:x}"
                    ),
                });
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
        if let Some(expected_va) =
            resolve_direct_symbol_va(linked, obj, obj_sym, target_sym, r.r_addend, linked_va)
        {
            if imm12 != (expected_va & 0xfff) {
                findings.push(Finding {
                    code: "AARCH64_RELOC_TARGET_MISMATCH".to_owned(),
                    symbol: Some(sym_name.to_owned()),
                    message: format!(
                        "ADD_ABS_LO12_NC at +0x{rel_off:x} has imm12 0x{imm12:x}, \
                         expected 0x{:x}",
                        expected_va & 0xfff
                    ),
                });
            }
        }
        if is_rodata_target(obj, target_sym) {
            let page = adrp_pages.get(&(r.r_sym, r.r_addend)).copied().or_else(|| {
                resolve_direct_symbol_va(linked, obj, obj_sym, target_sym, r.r_addend, linked_va)
                    .map(|va| va & !0xfff)
            });
            let Some(page) = page else {
                findings.push(Finding {
                    code: "RODATA_UNRESOLVABLE".to_owned(),
                    symbol: Some(sym_name.to_owned()),
                    message: format!(
                        "AArch64 ADD_ABS_LO12_NC at +0x{rel_off:x} lacks paired ADRP page"
                    ),
                });
                continue;
            };
            let full_va = page | imm12;
            verify_aarch64_rodata_target(
                linked,
                obj,
                target_sym,
                r,
                sym_name,
                full_va,
                rodata_checks,
                findings,
            );
        }
    }

    // Fail closed if an ADRP targeted `.rodata` without a checked LO12 pair.
    for &(r_sym, addend) in adrp_pages.keys() {
        if !lo12_seen.contains(&(r_sym, addend)) {
            if let Some(target_sym) = obj.symbols.get(r_sym as usize) {
                if is_rodata_target(obj, target_sym) {
                    findings.push(Finding {
                        code: "RODATA_UNRESOLVABLE".to_owned(),
                        symbol: Some(sym_name.to_owned()),
                        message: format!(
                            "AArch64 ADRP targeting .rodata symbol `{}` has no paired \
                             ADD_ABS_LO12_NC",
                            target_sym.name
                        ),
                    });
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_x86_code_or_data_target(
    linked: &Elf64<'_>,
    obj: &Elf64<'_>,
    obj_sym: &Symbol,
    target_sym: &Symbol,
    r: &Rela,
    sym_name: &str,
    linked_va: u64,
    patch_va: u64,
    disp32: i32,
    target_base: u64,
    findings: &mut Vec<Finding>,
) {
    if let Some(expected_va) =
        resolve_direct_symbol_va(linked, obj, obj_sym, target_sym, r.r_addend, linked_va)
    {
        let expected_disp = (expected_va as i128) - (patch_va as i128);
        if i32::try_from(expected_disp).ok() != Some(disp32) {
            findings.push(Finding {
                code: "X86_DISP32_MISMATCH".to_owned(),
                symbol: Some(sym_name.to_owned()),
                message: format!(
                    "relocation to `{}` patched disp32=0x{disp32:x}, expected 0x{expected_disp:x}",
                    target_sym.name
                ),
            });
        }
        return;
    }

    // Allow external dynamic PLT call strictly for undefined external symbols.
    if r.r_type == R_X86_64_PLT32 && !target_sym.is_defined() {
        let in_rx = linked
            .va_to_segment_slice(target_base, 1)
            .is_ok_and(|(_, seg)| (seg.p_flags & PF_X) != 0 && (seg.p_flags & PF_W) == 0);
        if !in_rx {
            findings.push(Finding {
                code: "X86_DISP32_MISMATCH".to_owned(),
                symbol: Some(sym_name.to_owned()),
                message: format!(
                    "external PLT32 call to `{}` targets non-RX VA 0x{target_base:x}",
                    target_sym.name
                ),
            });
        }
        return;
    }

    findings.push(Finding {
        code: "X86_DISP32_MISMATCH".to_owned(),
        symbol: Some(sym_name.to_owned()),
        message: format!(
            "cannot resolve target `{}` for x86-64 relocation at VA 0x{patch_va:x}",
            target_sym.name
        ),
    });
}

#[allow(clippy::too_many_arguments)]
fn verify_aarch64_direct_branch(
    linked: &Elf64<'_>,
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

    let Some(expected_va) =
        resolve_direct_symbol_va(linked, obj, obj_sym, target_sym, r.r_addend, linked_va)
    else {
        findings.push(Finding {
            code: if looks_like_thunk {
                "AARCH64_THUNK_INDIRECTION"
            } else {
                "AARCH64_RELOC_TARGET_MISMATCH"
            }
            .to_owned(),
            symbol: Some(sym_name.to_owned()),
            message: format!(
                "AArch64 branch to `{}` lands at 0x{branch_target:x} without direct symbol match",
                target_sym.name
            ),
        });
        return;
    };

    if branch_target != expected_va || looks_like_thunk {
        let landing_desc = landing_sym.map_or("unnamed".to_owned(), |s| s.name.clone());
        findings.push(Finding {
            code: "AARCH64_THUNK_INDIRECTION".to_owned(),
            symbol: Some(sym_name.to_owned()),
            message: format!(
                "AArch64 branch to `{}` targets 0x{branch_target:x} (`{landing_desc}`) \
                 instead of direct VA 0x{expected_va:x} (veneer/thunk indirection forbidden)",
                target_sym.name
            ),
        });
    }
}

fn is_thunk_name(name: &str) -> bool {
    name.contains("AArch64AbsLongThunk")
        || name.contains("AArch64ADRPThunk")
        || name.contains("AArch64Thunk")
        || name.contains("veneer")
        || name.contains("__thunk")
}

fn resolve_direct_symbol_va(
    linked: &Elf64<'_>,
    _obj: &Elf64<'_>,
    obj_sym: &Symbol,
    target_sym: &Symbol,
    addend: i64,
    linked_va: u64,
) -> Option<u64> {
    // Same-section local symbol in `.o` has fixed offset from `obj_sym`.
    if target_sym.is_defined() && target_sym.st_shndx == obj_sym.st_shndx {
        let delta = (target_sym.st_value as i128) - (obj_sym.st_value as i128) + (addend as i128);
        let va = (linked_va as i128) + delta;
        return u64::try_from(va).ok();
    }
    if target_sym.name.is_empty() || target_sym.sym_type() == STT_SECTION {
        return None;
    }
    let defined: Vec<&Symbol> =
        linked.symbols.iter().filter(|s| s.is_defined() && s.name == target_sym.name).collect();
    if defined.len() == 1 {
        let va = (defined[0].st_value as i128) + (addend as i128);
        return u64::try_from(va).ok();
    }
    // If multiple locals share the name, prefer a unique non-local match.
    let globals: Vec<&Symbol> = defined.into_iter().filter(|s| s.bind() != STB_LOCAL).collect();
    if globals.len() == 1 {
        let va = (globals[0].st_value as i128) + (addend as i128);
        return u64::try_from(va).ok();
    }
    None
}

fn is_rodata_target(obj: &Elf64<'_>, target_sym: &Symbol) -> bool {
    if !target_sym.is_defined() {
        return false;
    }
    let Some(sh) = obj.shdrs.get(target_sym.st_shndx as usize) else {
        return false;
    };
    sh.sh_type == SHT_PROGBITS
        && (sh.sh_flags & SHF_ALLOC) != 0
        && (sh.sh_flags & (SHF_WRITE | SHF_EXECINSTR | SHF_COMPRESSED)) == 0
}

#[allow(clippy::too_many_arguments)]
fn verify_x86_rodata_target(
    linked: &Elf64<'_>,
    obj: &Elf64<'_>,
    target_sym: &Symbol,
    r: &Rela,
    sym_name: &str,
    patch_va: u64,
    disp32: i32,
    target_base: u64,
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) {
    let sh = &obj.shdrs[target_sym.st_shndx as usize];
    let Ok(obj_sec_bytes) = obj.section_bytes(sh) else {
        findings.push(Finding {
            code: "RODATA_UNRESOLVABLE".to_owned(),
            symbol: Some(sym_name.to_owned()),
            message: format!("cannot read object .rodata section `{}`", sh.name),
        });
        return;
    };

    if target_sym.sym_type() == STT_SECTION {
        if (sh.sh_flags & SHF_MERGE) == 0 {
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
        // Merged `.rodata` (e.g. `.rodata.str1.1` or `.rodata.cst16`):
        // RIP-relative `pc_bias = -4` puts item offset at `addend + 4`.
        let Some(item_off) = usize::try_from(r.r_addend.saturating_add(4)).ok() else {
            findings.push(Finding {
                code: "RODATA_UNRESOLVABLE".to_owned(),
                symbol: Some(sym_name.to_owned()),
                message: format!("merged .rodata `{}` addend {} unsupported", sh.name, r.r_addend),
            });
            return;
        };
        let Some(item_va) = checked_add_disp_minus_addend(patch_va, disp32, -4) else {
            findings.push(Finding {
                code: "RODATA_UNRESOLVABLE".to_owned(),
                symbol: Some(sym_name.to_owned()),
                message: format!("merged .rodata `{}` VA underflow", sh.name),
            });
            return;
        };
        let Some(expected) = extract_merged_rodata_item(sh, obj_sec_bytes, item_off) else {
            findings.push(Finding {
                code: "RODATA_UNRESOLVABLE".to_owned(),
                symbol: Some(sym_name.to_owned()),
                message: format!(
                    "cannot slice merged .rodata `{}` at offset 0x{item_off:x}",
                    sh.name
                ),
            });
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

    // Named `.rodata` symbol.
    let expected = if target_sym.st_size > 0 {
        (usize::try_from(target_sym.st_value).ok(), usize::try_from(target_sym.st_size).ok())
            .and_then_range(obj_sec_bytes)
    } else if (sh.sh_flags & SHF_MERGE) != 0 {
        usize::try_from(target_sym.st_value)
            .ok()
            .and_then(|off| extract_merged_rodata_item(sh, obj_sec_bytes, off))
    } else {
        None
    };
    let Some(expected) = expected else {
        findings.push(Finding {
            code: "RODATA_UNRESOLVABLE".to_owned(),
            symbol: Some(sym_name.to_owned()),
            message: format!("cannot slice .rodata symbol `{}` in `{}`", target_sym.name, sh.name),
        });
        return;
    };
    check_rodata_slice(
        linked,
        sym_name,
        &target_sym.name,
        target_base,
        expected,
        rodata_checks,
        findings,
    );
}

#[allow(clippy::too_many_arguments)]
fn verify_aarch64_rodata_target(
    linked: &Elf64<'_>,
    obj: &Elf64<'_>,
    target_sym: &Symbol,
    r: &Rela,
    sym_name: &str,
    full_va: u64,
    rodata_checks: &mut Vec<RodataCheck>,
    findings: &mut Vec<Finding>,
) {
    let sh = &obj.shdrs[target_sym.st_shndx as usize];
    let Ok(obj_sec_bytes) = obj.section_bytes(sh) else {
        findings.push(Finding {
            code: "RODATA_UNRESOLVABLE".to_owned(),
            symbol: Some(sym_name.to_owned()),
            message: format!("cannot read object .rodata section `{}`", sh.name),
        });
        return;
    };

    if target_sym.sym_type() == STT_SECTION {
        if (sh.sh_flags & SHF_MERGE) == 0 {
            let Some(sec_base) = u64::try_from((full_va as i128) - (r.r_addend as i128)).ok()
            else {
                findings.push(Finding {
                    code: "RODATA_UNRESOLVABLE".to_owned(),
                    symbol: Some(sym_name.to_owned()),
                    message: format!("AArch64 .rodata `{}` base VA underflow", sh.name),
                });
                return;
            };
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
            findings.push(Finding {
                code: "RODATA_UNRESOLVABLE".to_owned(),
                symbol: Some(sym_name.to_owned()),
                message: format!("negative addend {} on merged .rodata", r.r_addend),
            });
            return;
        };
        let Some(expected) = extract_merged_rodata_item(sh, obj_sec_bytes, item_off) else {
            findings.push(Finding {
                code: "RODATA_UNRESOLVABLE".to_owned(),
                symbol: Some(sym_name.to_owned()),
                message: format!(
                    "cannot slice merged .rodata `{}` at offset 0x{item_off:x}",
                    sh.name
                ),
            });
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
        findings.push(Finding {
            code: "RODATA_UNRESOLVABLE".to_owned(),
            symbol: Some(sym_name.to_owned()),
            message: format!("AArch64 .rodata symbol `{}` VA underflow", target_sym.name),
        });
        return;
    };
    let Some(expected) =
        (usize::try_from(target_sym.st_value).ok(), usize::try_from(target_sym.st_size).ok())
            .and_then_range(obj_sec_bytes)
    else {
        findings.push(Finding {
            code: "RODATA_UNRESOLVABLE".to_owned(),
            symbol: Some(sym_name.to_owned()),
            message: format!("cannot slice .rodata symbol `{}`", target_sym.name),
        });
        return;
    };
    check_rodata_slice(
        linked,
        sym_name,
        &target_sym.name,
        sym_va,
        expected,
        rodata_checks,
        findings,
    );
}

fn extract_merged_rodata_item<'a>(
    sh: &SectionHeader,
    sec_bytes: &'a [u8],
    item_off: usize,
) -> Option<&'a [u8]> {
    if (sh.sh_flags & SHF_STRINGS) != 0 && sh.sh_entsize <= 1 {
        let tail = sec_bytes.get(item_off..)?;
        let nul = tail.iter().position(|&b| b == 0)?;
        return Some(&tail[..=nul]);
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
    let expected_hash = sha256_hex(expected);
    let (actual, seg) = match linked.va_to_segment_slice(linked_va, expected.len() as u64) {
        Ok(pair) => pair,
        Err(e) => {
            findings.push(Finding {
                code: "RODATA_MISMATCH".to_owned(),
                symbol: Some(sym_name.to_owned()),
                message: format!(".rodata target `{target_label}` unmapped: {e}"),
            });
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
        findings.push(Finding {
            code: "RODATA_NOT_READONLY".to_owned(),
            symbol: Some(sym_name.to_owned()),
            message: format!(
                ".rodata target `{target_label}` at 0x{linked_va:x} is mapped in \
                 non-RO PT_LOAD[{}] (p_flags=0x{:x})",
                seg.index, seg.p_flags
            ),
        });
    }
    let actual_hash = sha256_hex(actual);
    let bytes_ok = actual_hash == expected_hash;
    if !bytes_ok {
        findings.push(Finding {
            code: "RODATA_MISMATCH".to_owned(),
            symbol: Some(sym_name.to_owned()),
            message: format!(
                ".rodata target `{target_label}` at 0x{linked_va:x} SHA-256 mismatch: \
                 expected {expected_hash}, got {actual_hash}"
            ),
        });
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
                    findings.push(Finding {
                        code: "FORBIDDEN_SYSCALL_INSN".to_owned(),
                        symbol: Some(sym_name.to_owned()),
                        message: format!(
                            "unallowlisted {insn} at +0x{i:x} (va 0x{:x})",
                            linked_va + i as u64
                        ),
                    });
                }
            }
        }
        Arch::AArch64 => {
            for (idx, chunk) in code.as_chunks::<4>().0.iter().enumerate() {
                let insn = u32::from_le_bytes(*chunk);
                if (insn & 0xffe0_001f) == 0xd400_0001 {
                    let off = idx * 4;
                    findings.push(Finding {
                        code: "FORBIDDEN_SYSCALL_INSN".to_owned(),
                        symbol: Some(sym_name.to_owned()),
                        message: format!(
                            "unallowlisted AArch64 svc (0x{insn:08x}) at +0x{off:x} \
                             (va 0x{:x})",
                            linked_va + off as u64
                        ),
                    });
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
