// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

use std::{
    path::{Path, PathBuf},
    process::ExitCode,
};

use anneal_postlink::{
    audit_files, format_human_report, AuditConfig, Manifest, ManifestSymbol, SCHEMA_VERSION,
};

const USAGE: &str = "\
usage: anneal-postlink --linked ELF --object OBJ.o [--object OBJ2.o ...]
                       (--manifest MANIFEST.json | --symbol NAME ...)
                       [--allow-missing-gnu-stack] [--require-relro]
                       [--require-cet-ibt] [--require-bti] [--require-pac]
                       [--max-stack-bytes N] [--json]

Audits a linked ELF64 binary (x86-64 or AArch64) against verified pre-link
object files, checking exact .text/.rodata byte fidelity modulo allowlisted
relocations, --icf aliasing, W^X, PT_GNU_STACK, PT_GNU_RELRO, optional
.note.gnu.property CET/BTI/PAC, .stack_sizes, and forbidden syscall opcodes.

Exit status: 0 on PASS, 1 on usage/IO/parse errors, 2 on audit FAIL.";

fn main() -> ExitCode {
    let mut linked: Option<PathBuf> = None;
    let mut objects: Vec<PathBuf> = Vec::new();
    let mut manifest_path: Option<PathBuf> = None;
    let mut cli_symbols: Vec<String> = Vec::new();
    let mut config = AuditConfig::default();
    let mut emit_json = false;

    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        let mut next_val = |flag: &str| match args.next() {
            Some(v) => Ok(v),
            None => Err(format!("missing value for {flag}")),
        };
        let res = match arg.as_str() {
            "--linked" => {
                if linked.is_some() {
                    Err("duplicate `--linked` argument".to_owned())
                } else {
                    next_val("--linked").map(|v| linked = Some(PathBuf::from(v)))
                }
            }
            "--object" | "-o" => next_val("--object").map(|v| objects.push(PathBuf::from(v))),
            "--manifest" | "-m" => {
                if manifest_path.is_some() {
                    Err("duplicate `--manifest` argument".to_owned())
                } else {
                    next_val("--manifest").map(|v| manifest_path = Some(PathBuf::from(v)))
                }
            }
            "--symbol" | "-s" => next_val("--symbol").map(|v| cli_symbols.push(v)),
            "--allow-missing-gnu-stack" => {
                config.allow_missing_gnu_stack = true;
                Ok(())
            }
            "--require-relro" => {
                config.require_relro = true;
                Ok(())
            }
            "--require-cet-ibt" => {
                config.require_cet_ibt = true;
                Ok(())
            }
            "--require-bti" => {
                config.require_bti = true;
                Ok(())
            }
            "--require-pac" => {
                config.require_pac = true;
                Ok(())
            }
            "--max-stack-bytes" => {
                if config.max_stack_bytes.is_some() {
                    Err("duplicate `--max-stack-bytes` argument".to_owned())
                } else {
                    next_val("--max-stack-bytes").and_then(|v| {
                        v.parse::<u64>()
                            .map(|n| config.max_stack_bytes = Some(n))
                            .map_err(|_| format!("invalid integer for --max-stack-bytes: `{v}`"))
                    })
                }
            }
            "--json" => {
                emit_json = true;
                Ok(())
            }
            "-h" | "--help" => {
                println!("{USAGE}");
                return ExitCode::SUCCESS;
            }
            _ => Err(format!("unexpected argument `{arg}`")),
        };
        if let Err(e) = res {
            eprintln!("anneal-postlink: {e}\n\n{USAGE}");
            return ExitCode::from(1);
        }
    }

    let Some(linked_path) = linked else {
        eprintln!("anneal-postlink: missing required --linked ELF\n\n{USAGE}");
        return ExitCode::from(1);
    };
    if objects.is_empty() {
        eprintln!("anneal-postlink: at least one --object OBJ.o is required\n\n{USAGE}");
        return ExitCode::from(1);
    }
    if manifest_path.is_some() && !cli_symbols.is_empty() {
        eprintln!("anneal-postlink: pass either --manifest or --symbol, not both");
        return ExitCode::from(1);
    }

    let manifest = if let Some(path) = manifest_path {
        let text = match std::fs::read_to_string(&path) {
            Ok(t) => t,
            Err(e) => {
                eprintln!("anneal-postlink: cannot read manifest `{}`: {e}", path.display());
                return ExitCode::from(1);
            }
        };
        match serde_json::from_str::<Manifest>(&text) {
            Ok(m) => m,
            Err(e) => {
                eprintln!("anneal-postlink: invalid manifest `{}`: {e}", path.display());
                return ExitCode::from(1);
            }
        }
    } else if !cli_symbols.is_empty() {
        Manifest {
            schema_version: SCHEMA_VERSION,
            symbols: cli_symbols
                .into_iter()
                .map(|name| ManifestSymbol { name, object: None, allow_syscalls: false })
                .collect(),
        }
    } else {
        eprintln!("anneal-postlink: pass --manifest or at least one --symbol\n\n{USAGE}");
        return ExitCode::from(1);
    };

    let obj_refs: Vec<&Path> = objects.iter().map(PathBuf::as_path).collect();
    let report = match audit_files(&linked_path, &obj_refs, &manifest, &config) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("anneal-postlink: error: {e}");
            return ExitCode::from(1);
        }
    };

    if emit_json {
        match serde_json::to_string_pretty(&report) {
            Ok(json) => println!("{json}"),
            Err(e) => {
                eprintln!("anneal-postlink: failed to serialize report: {e}");
                return ExitCode::from(1);
            }
        }
    } else {
        print!("{}", format_human_report(&report));
    }

    if report.passed() {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(2)
    }
}
