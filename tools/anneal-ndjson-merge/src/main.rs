// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI entry point for `anneal-ndjson-merge`.

use std::{env, fs, path::PathBuf, process::ExitCode};

use anneal_ndjson_merge::{
    MAX_CHUNK_RAW_BYTES, MergeConfig, MergeError, PackChunksConfig, PrefixInput,
    SysrootSupplementConfig, build_import_artifacts_map, discover_suffix_modules, exit_code,
    merge_ndjson, pack_ndjson_chunks,
};

const USAGE: &str = "\
Usage:
  anneal-ndjson-merge [merge] (--seal <prefix-seal.json> | --cache <prefix.ndjson[.zst]>)
      --suffix <suffix_only.ndjson> --out <proof_full.ndjson> [OPTIONS]
  anneal-ndjson-merge import-artifacts --dir <dir> [--dir <dir>...] [--out <arts.json>]
  anneal-ndjson-merge suffix-modules --out-dir <unit_out_dir> [--format <json|csv>]
  anneal-ndjson-merge pack-chunks --input <prefix.ndjson[.zst]> --out-dir <dir> [OPTIONS]

Merge options:
  --seal <path>                         Chunked prefix-seal.json v2 manifest
  --expect-seal-sha256 <hex>            Expected SHA-256 of prefix-seal.json
  --cache <path>                        Single prefix .ndjson or .ndjson.zst file
  --expect-zstd-sha256 <hex>            Expected SHA-256 of single --cache file
  --suffix <path>                       Suffix-only NDJSON export (required)
  --out <path>                          Output full-cone proof_full.ndjson (required)
  --sysroot-inventory <path>            Pinned stdlib name->module JSON inventory
  --expect-sysroot-inventory-sha256 <h> Expected SHA-256 of sysroot inventory JSON
  --leanexport <path>                   Path to toolchain leanexport binary
  --stdlib <dir>                        Path to clean toolchain stdlib (lib/lean)
  --no-supp                             Disable clean-sysroot supplement
  --threads <N>                         Parallel chunk-parsing threads (default: 2)
  --stats <path>                        Write JSON merge telemetry to file
  --drop-decl <NAME>                    Test-only: drop reached prefix decl (repeatable)

Pack-chunks options:
  --input <path>                        Input full-prefix .ndjson or .ndjson.zst
  --out-dir <dir>                       Output directory for chunks and prefix-seal.json
  --max-chunk-raw-bytes <N>             Max raw bytes per chunk (default: 134217728)
  --zstd-level <N>                      zstd compression level (default: 3)
  --uncompressed                        Emit uncompressed .ndjson chunks
  --toolchain <str>                     Seal toolchain label
  --lean-version <str>                  Seal Lean version label
  --prefix-module-count <N>             Optional prefix_module_count metadata
  --root-count <N>                      Optional root_count metadata

Exit codes:
  0  Success
  2  CLI usage error, seal policy violation, or malformed NDJSON/JSON
  3  Unresolved constant, conflicting duplicate declaration, or metadata mismatch
  4  Seal/chunk integrity, digest, ordering, count, or ID-contiguity mismatch
  5  Clean-sysroot supplement failure or I/O error
";

fn next_arg(args: &[String], idx: &mut usize, flag: &str) -> Result<String, MergeError> {
    *idx += 1;
    args.get(*idx).cloned().ok_or_else(|| MergeError::Usage(format!("missing value for `{flag}`")))
}

fn parse_u64_arg(args: &[String], idx: &mut usize, flag: &str) -> Result<u64, MergeError> {
    let raw = next_arg(args, idx, flag)?;
    raw.parse::<u64>()
        .map_err(|_| MergeError::Usage(format!("invalid integer `{raw}` for `{flag}`")))
}

fn run_merge(args: &[String]) -> Result<String, MergeError> {
    let mut seal_path: Option<PathBuf> = None;
    let mut expect_seal_sha256: Option<String> = None;
    let mut cache_path: Option<PathBuf> = None;
    let mut expect_zstd_sha256: Option<String> = None;
    let mut suffix_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut sysroot_inventory: Option<PathBuf> = None;
    let mut expect_inv_sha256: Option<String> = None;
    let mut leanexport: Option<PathBuf> = None;
    let mut stdlib: Option<PathBuf> = None;
    let mut no_supp = false;
    let mut threads: usize = 2;
    let mut stats_path: Option<PathBuf> = None;
    let mut drop_decls: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(USAGE.to_owned()),
            "--seal" => seal_path = Some(PathBuf::from(next_arg(args, &mut i, "--seal")?)),
            "--expect-seal-sha256" => {
                expect_seal_sha256 = Some(next_arg(args, &mut i, "--expect-seal-sha256")?);
            }
            "--cache" => cache_path = Some(PathBuf::from(next_arg(args, &mut i, "--cache")?)),
            "--expect-zstd-sha256" => {
                expect_zstd_sha256 = Some(next_arg(args, &mut i, "--expect-zstd-sha256")?);
            }
            "--suffix" => suffix_path = Some(PathBuf::from(next_arg(args, &mut i, "--suffix")?)),
            "--out" => out_path = Some(PathBuf::from(next_arg(args, &mut i, "--out")?)),
            "--sysroot-inventory" => {
                sysroot_inventory =
                    Some(PathBuf::from(next_arg(args, &mut i, "--sysroot-inventory")?));
            }
            "--expect-sysroot-inventory-sha256" => {
                expect_inv_sha256 =
                    Some(next_arg(args, &mut i, "--expect-sysroot-inventory-sha256")?);
            }
            "--leanexport" => {
                leanexport = Some(PathBuf::from(next_arg(args, &mut i, "--leanexport")?));
            }
            "--stdlib" => stdlib = Some(PathBuf::from(next_arg(args, &mut i, "--stdlib")?)),
            "--no-supp" => no_supp = true,
            "--threads" => {
                let n = parse_u64_arg(args, &mut i, "--threads")?;
                if n == 0 {
                    return Err(MergeError::Usage("`--threads` must be >= 1".into()));
                }
                threads = usize::try_from(n)
                    .map_err(|_| MergeError::Usage("`--threads` exceeds usize".into()))?;
            }
            "--stats" => stats_path = Some(PathBuf::from(next_arg(args, &mut i, "--stats")?)),
            "--drop-decl" => drop_decls.push(next_arg(args, &mut i, "--drop-decl")?),
            other => return Err(MergeError::Usage(format!("unrecognized argument `{other}`"))),
        }
        i += 1;
    }

    let prefix = match (seal_path, cache_path) {
        (Some(sp), None) => {
            if expect_zstd_sha256.is_some() {
                return Err(MergeError::Usage(
                    "`--expect-zstd-sha256` applies only with `--cache` (use `--expect-seal-sha256` with `--seal`)"
                        .into(),
                ));
            }
            PrefixInput::Seal { seal_path: sp, expect_seal_sha256 }
        }
        (None, Some(cp)) => {
            if expect_seal_sha256.is_some() {
                return Err(MergeError::Usage(
                    "`--expect-seal-sha256` applies only with `--seal`".into(),
                ));
            }
            PrefixInput::SingleFile { cache_path: cp, expect_zstd_sha256 }
        }
        (Some(_), Some(_)) => {
            return Err(MergeError::Usage("pass either `--seal` or `--cache`, not both".into()));
        }
        (None, None) => {
            return Err(MergeError::Usage("missing required `--seal` or `--cache`".into()));
        }
    };

    let suffix_path =
        suffix_path.ok_or_else(|| MergeError::Usage("missing required `--suffix`".into()))?;
    let out_path = out_path.ok_or_else(|| MergeError::Usage("missing required `--out`".into()))?;

    let supplement = match (sysroot_inventory, leanexport, stdlib) {
        (Some(inv), Some(le), Some(std_dir)) => Some(SysrootSupplementConfig {
            inventory_path: inv,
            expect_inventory_sha256: expect_inv_sha256,
            leanexport_bin: le,
            stdlib_dir: std_dir,
        }),
        (None, None, None) => {
            if expect_inv_sha256.is_some() {
                return Err(MergeError::Usage(
                    "`--expect-sysroot-inventory-sha256` requires `--sysroot-inventory`".into(),
                ));
            }
            None
        }
        _ => {
            return Err(MergeError::Usage(
                "clean-sysroot supplement requires all three of `--sysroot-inventory`, `--leanexport`, and `--stdlib`"
                    .into(),
            ));
        }
    };

    let cfg =
        MergeConfig { prefix, suffix_path, out_path, supplement, no_supp, threads, drop_decls };
    let stats = merge_ndjson(&cfg)?;
    let json = serde_json::to_string_pretty(&stats)
        .map_err(|e| MergeError::Io(format!("failed to serialize stats: {e}")))?;
    if let Some(sp) = stats_path {
        fs::write(&sp, format!("{json}\n")).map_err(|e| {
            MergeError::Io(format!("failed to write stats `{}`: {e}", sp.display()))
        })?;
    }
    Ok(format!("{json}\n"))
}

fn run_import_artifacts(args: &[String]) -> Result<String, MergeError> {
    let mut dirs = Vec::new();
    let mut out_path: Option<PathBuf> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(USAGE.to_owned()),
            "--dir" => dirs.push(PathBuf::from(next_arg(args, &mut i, "--dir")?)),
            "--out" => out_path = Some(PathBuf::from(next_arg(args, &mut i, "--out")?)),
            other => return Err(MergeError::Usage(format!("unrecognized argument `{other}`"))),
        }
        i += 1;
    }
    let entries = build_import_artifacts_map(&dirs)?;
    let json = serde_json::to_string(&entries)
        .map_err(|e| MergeError::Io(format!("failed to serialize ImportArtifacts: {e}")))?;
    if let Some(p) = out_path {
        fs::write(&p, format!("{json}\n"))
            .map_err(|e| MergeError::Io(format!("failed to write `{}`: {e}", p.display())))?;
        let summary = serde_json::json!({ "out": p, "modules": entries.len() });
        return Ok(format!("{summary}\n"));
    }
    Ok(format!("{json}\n"))
}

fn run_suffix_modules(args: &[String]) -> Result<String, MergeError> {
    let mut out_dir: Option<PathBuf> = None;
    let mut csv = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(USAGE.to_owned()),
            "--out-dir" => out_dir = Some(PathBuf::from(next_arg(args, &mut i, "--out-dir")?)),
            "--format" => {
                let fmt = next_arg(args, &mut i, "--format")?;
                match fmt.as_str() {
                    "json" => csv = false,
                    "csv" => csv = true,
                    other => {
                        return Err(MergeError::Usage(format!(
                            "unsupported --format `{other}` (expected `json` or `csv`)"
                        )));
                    }
                }
            }
            other => return Err(MergeError::Usage(format!("unrecognized argument `{other}`"))),
        }
        i += 1;
    }
    let dir = out_dir.ok_or_else(|| MergeError::Usage("missing required `--out-dir`".into()))?;
    let mods = discover_suffix_modules(&dir)?;
    if csv {
        Ok(format!("{}\n", mods.join(",")))
    } else {
        let json = serde_json::to_string_pretty(&mods)
            .map_err(|e| MergeError::Io(format!("failed to serialize suffix modules: {e}")))?;
        Ok(format!("{json}\n"))
    }
}

fn run_pack_chunks(args: &[String]) -> Result<String, MergeError> {
    let mut input: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut max_chunk_raw_bytes = MAX_CHUNK_RAW_BYTES;
    let mut zstd_level: i32 = 3;
    let mut uncompressed = false;
    let mut toolchain = "anneal-ndjson-merge".to_owned();
    let mut lean_version = "4.35.0".to_owned();
    let mut prefix_module_count: Option<u64> = None;
    let mut root_count: Option<u64> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-h" | "--help" => return Ok(USAGE.to_owned()),
            "--input" => input = Some(PathBuf::from(next_arg(args, &mut i, "--input")?)),
            "--out-dir" => out_dir = Some(PathBuf::from(next_arg(args, &mut i, "--out-dir")?)),
            "--max-chunk-raw-bytes" => {
                max_chunk_raw_bytes = parse_u64_arg(args, &mut i, "--max-chunk-raw-bytes")?;
            }
            "--zstd-level" => {
                let raw = next_arg(args, &mut i, "--zstd-level")?;
                zstd_level = raw
                    .parse::<i32>()
                    .map_err(|_| MergeError::Usage(format!("invalid --zstd-level `{raw}`")))?;
            }
            "--uncompressed" => uncompressed = true,
            "--toolchain" => toolchain = next_arg(args, &mut i, "--toolchain")?,
            "--lean-version" => lean_version = next_arg(args, &mut i, "--lean-version")?,
            "--prefix-module-count" => {
                prefix_module_count = Some(parse_u64_arg(args, &mut i, "--prefix-module-count")?);
            }
            "--root-count" => {
                root_count = Some(parse_u64_arg(args, &mut i, "--root-count")?);
            }
            other => return Err(MergeError::Usage(format!("unrecognized argument `{other}`"))),
        }
        i += 1;
    }

    let cfg = PackChunksConfig {
        input: input.ok_or_else(|| MergeError::Usage("missing required `--input`".into()))?,
        out_dir: out_dir.ok_or_else(|| MergeError::Usage("missing required `--out-dir`".into()))?,
        max_chunk_raw_bytes,
        zstd_level,
        uncompressed,
        toolchain,
        lean_version,
        prefix_module_count,
        root_count,
    };
    let report = pack_ndjson_chunks(&cfg)?;
    let json = serde_json::to_string_pretty(&report)
        .map_err(|e| MergeError::Io(format!("failed to serialize pack report: {e}")))?;
    Ok(format!("{json}\n"))
}

fn dispatch(args: &[String]) -> Result<String, MergeError> {
    let Some(first) = args.first().map(String::as_str) else {
        return Ok(USAGE.to_owned());
    };
    match first {
        "-h" | "--help" => Ok(USAGE.to_owned()),
        "merge" => run_merge(&args[1..]),
        "import-artifacts" => run_import_artifacts(&args[1..]),
        "suffix-modules" => run_suffix_modules(&args[1..]),
        "pack-chunks" => run_pack_chunks(&args[1..]),
        _ => run_merge(args),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match dispatch(&args) {
        Ok(out) => {
            print!("{out}");
            ExitCode::from(exit_code::OK)
        }
        Err(err) => {
            let code = err.exit_code();
            let payload = err.to_json_value();
            if let Ok(js) = serde_json::to_string(&payload) {
                println!("{js}");
            }
            eprintln!("error: {err}");
            ExitCode::from(code)
        }
    }
}
