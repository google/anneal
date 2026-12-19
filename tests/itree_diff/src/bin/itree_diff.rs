// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI driver (`itree-diff`) for multi-step & multi-call observable-trace
//! differential testing, deterministic fuzzing, and 1-minimal shrinking.

use std::{fs, path::PathBuf, process::ExitCode};

use anneal_itree_diff::{
    DifferentialConfig, DifferentialEngine, DifferentialReport,
    corpus::curated_corpus,
    dedup::{BugRegistry, dialect_key_for_mode},
    filter_corpus_cases,
    lean_trace_runner::LeanTraceMode,
    load_fuzz_programs_from_dir, resolve_anneal_root,
    telemetry::{
        KnownBugsExport, SemanticDetailRecord, TelemetryContext, record_report_telemetry_witnesses,
        try_normalize_repo_slug,
    },
    validate_cli_run_plan_with_corpus_dir, validate_distinct_output_paths_with_dirs,
};
use clap::{Parser, ValueEnum};

#[path = "itree_diff/cli.rs"]
mod cli;
#[path = "itree_diff/output.rs"]
mod output;
#[cfg(test)]
#[path = "itree_diff/tests_overrides.rs"]
mod tests_overrides;
#[cfg(test)]
#[path = "itree_diff/tests_paths.rs"]
mod tests_paths;

use self::{cli::*, output::*};

fn main() -> ExitCode {
    run_with_discover_cfg(CliArgs::parse(), TelemetryContext::discover, true)
}

fn run_with_discover_cfg<F>(
    args: CliArgs,
    mut discover_ctx: F,
    honor_env_require_miri: bool,
) -> ExitCode
where
    F: FnMut(&std::path::Path) -> TelemetryContext,
{
    let corpus_dir = args.corpus_dir.clone().or_else(|| {
        std::env::var_os("ANNEAL_CORPUS_DIR").filter(|v| !v.is_empty()).map(PathBuf::from)
    });
    let run_corpus = should_run_curated_corpus(&args);

    // Validate Profile v2 flags first so their errors name the right flag
    // (the shared run-plan validator below only knows about `--fuzz`).
    let effective_fuzz_v2 = args.fuzz_v2;
    if effective_fuzz_v2 == Some(0) {
        eprintln!("error: --fuzz-v2 count must be >= 1 (got 0)");
        return ExitCode::from(2);
    }
    if (args.profile_v2 || args.v2_arrays || args.v2_alloc_adt) && effective_fuzz_v2.is_none() {
        eprintln!(
            "error: --profile-v2, --v2-arrays, and --v2-alloc-adt require `--fuzz-v2 <N>` (refusing to overload `--fuzz` or relabel `--corpus`)"
        );
        return ExitCode::from(2);
    }
    if args.v2_arrays && args.v2_alloc_adt {
        eprintln!("error: --v2-arrays and --v2-alloc-adt are mutually exclusive");
        return ExitCode::from(2);
    }

    if let Err(e) = validate_cli_run_plan_with_corpus_dir(
        run_corpus,
        corpus_dir.is_some(),
        args.filter.as_deref(),
        args.fuzz.or(args.fuzz_v2),
        args.shrink,
        args.witness_dir.is_some(),
    ) {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }

    if let Err(e) = validate_distinct_cli_paths(&args, corpus_dir.as_deref()) {
        eprintln!("error: {e}");
        return ExitCode::from(2);
    }
    let validated_repo_override = match args.repo.as_deref() {
        Some(raw) => match try_normalize_repo_slug(raw) {
            Ok(slug) => Some(slug),
            Err(e) => {
                eprintln!("error: invalid --repo override {raw:?}: {e}");
                return ExitCode::from(2);
            }
        },
        None => None,
    };
    let validated_branch_override = match args.branch.as_deref() {
        Some(raw) => match normalize_branch_override(raw) {
            Ok(branch) => Some(branch),
            Err(e) => {
                eprintln!("error: invalid --branch override {raw:?}: {e}");
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    let selected_corpus = if run_corpus {
        match filter_corpus_cases(curated_corpus(), args.filter.as_deref()) {
            Ok(cases) => Some(cases),
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        }
    } else {
        None
    };

    let anneal_root = match resolve_anneal_root(args.anneal_root.as_deref()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: cannot locate anneal workspace root: {e}");
            return ExitCode::from(2);
        }
    };

    let effective_v1_fuzz = args.fuzz;

    let hole_ledger_path = args.hole_ledger.clone().or_else(|| {
        std::env::var_os("ANNEAL_HOLE_LEDGER").filter(|v| !v.is_empty()).map(PathBuf::from)
    });
    if let Some(path) = hole_ledger_path.as_deref() {
        let outputs: Vec<(&str, &std::path::Path)> = [
            ("--json-report", args.json_report.as_deref()),
            ("--semantics-detail-out", args.semantics_detail_out.as_deref()),
            ("--known-bugs-out", args.known_bugs_out.as_deref()),
        ]
        .into_iter()
        .filter_map(|(flag, p)| p.map(|p| (flag, p)))
        .collect();
        if let Err(e) =
            validate_distinct_output_paths_with_dirs(&outputs, &[("--hole-ledger", path)])
        {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    }
    let loaded_hole_ledger = match hole_ledger_path.as_deref() {
        Some(path) => {
            match anneal_itree_diff::hole_ledger::LoadedHoleLedger::load_from_path(path) {
                Ok(loaded) => Some(loaded),
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            }
        }
        None => None,
    };
    let _ = args.batch_size;
    let _ = args.guided;

    let seed_programs = match corpus_dir {
        Some(ref dir) => match load_fuzz_programs_from_dir(dir) {
            Ok(seeds) => {
                if seeds.is_empty()
                    && selected_corpus.is_none()
                    && effective_v1_fuzz.is_none()
                    && effective_fuzz_v2.is_none()
                {
                    eprintln!(
                        "error: explicit --corpus-dir {} contained no supported seed programs and neither --corpus nor --fuzz/--fuzz-v2 was passed",
                        dir.display()
                    );
                    return ExitCode::from(2);
                }
                seeds
            }
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        },
        None => Vec::new(),
    };

    // Profile v2 cases are not yet shrinkable, so `--shrink` and
    // `--witness-dir` need Profile v1 programs (from `--fuzz` or a non-empty
    // `--corpus-dir`) to act on rather than silently doing nothing.
    if (args.shrink || args.witness_dir.is_some())
        && effective_fuzz_v2.is_some()
        && effective_v1_fuzz.is_none()
        && seed_programs.is_empty()
    {
        eprintln!(
            "error: --shrink and --witness-dir do not apply to --fuzz-v2 cases; pass --fuzz <N> or a non-empty --corpus-dir as well, or omit them"
        );
        return ExitCode::from(2);
    }

    // Capture build provenance and checkout cleanliness before preparing caches
    // or writing `--shrink --witness-dir` / `--json-report` artifacts.
    let is_exclusive_profile_v2_run = effective_fuzz_v2.is_some()
        && effective_v1_fuzz.is_none()
        && selected_corpus.is_none()
        && seed_programs.is_empty();
    let pre_run_telemetry_ctx =
        (args.semantics_detail_out.is_some() || args.known_bugs_out.is_some()).then(|| {
            let mut ctx = discover_ctx(&anneal_root);
            if is_exclusive_profile_v2_run {
                ctx.profile_v2 = true;
            }
            ctx
        });

    let mut cfg = DifferentialConfig::for_workspace_with_cache(anneal_root, args.cache_dir.clone());
    cfg.enable_miri = !args.no_miri;
    if honor_env_require_miri {
        if args.require_miri {
            cfg.require_miri = true;
        }
    } else {
        cfg.require_miri = args.require_miri;
    }
    cfg.enable_lean = !args.no_lean;
    cfg.lean_mode = args.mode.into();
    cfg.shrink_on_divergence = args.shrink;
    cfg.witness_dir = args.witness_dir.clone();

    let engine = match DifferentialEngine::prepare(cfg) {
        Ok(e) => e,
        Err(e) => {
            eprintln!("error: failed to initialize differential engine: {e}");
            return ExitCode::from(2);
        }
    };

    let mut all_cases = Vec::new();
    let mut all_witnesses = Vec::new();
    let mut seen_witness_stems = std::collections::BTreeSet::new();

    if let Some(corpus) = selected_corpus {
        let rep = engine.run_cases(&corpus);
        all_cases.extend(rep.cases);
        all_witnesses.extend(rep.witnesses);
    }

    if !seed_programs.is_empty() {
        let rep = engine.run_fuzz_programs_with_seen(&seed_programs, &mut seen_witness_stems);
        let base_idx = all_cases.len();
        all_cases.extend(rep.cases);
        all_witnesses.extend(rep.witnesses.into_iter().map(|mut w| {
            w.report_index = w.report_index.map(|idx| base_idx + idx);
            w
        }));
    }

    if let Some(fuzz_n) = effective_v1_fuzz {
        let generated = match loaded_hole_ledger.as_ref() {
            Some(ledger) => {
                anneal_itree_diff::v2_fuzz::select_hole_directed_v1_batch(args.seed, fuzz_n, ledger)
            }
            None => anneal_itree_diff::fuzzer::generate_fuzz_batch(args.seed, fuzz_n),
        };
        let rep = engine.run_fuzz_programs_with_seen(&generated, &mut seen_witness_stems);
        let base_idx = all_cases.len();
        all_cases.extend(rep.cases);
        all_witnesses.extend(rep.witnesses.into_iter().map(|mut w| {
            w.report_index = w.report_index.map(|idx| base_idx + idx);
            w
        }));
    }

    if let Some(v2_n) = effective_fuzz_v2 {
        let v2_mode = if args.v2_alloc_adt {
            anneal_itree_diff::v2_fuzz::V2FuzzMode::AllocAndAdt
        } else if args.v2_arrays {
            anneal_itree_diff::v2_fuzz::V2FuzzMode::ArraysOnly
        } else {
            anneal_itree_diff::v2_fuzz::V2FuzzMode::Standard
        };
        let rep = engine.run_v2_fuzz_cases(args.seed, v2_n, v2_mode, loaded_hole_ledger.as_ref());
        all_cases.extend(rep.cases);
    }

    let combined = DifferentialReport::from_cases(
        &engine.miri_status,
        engine.miri.is_some(),
        engine.config.require_miri,
        &engine.mir_eval_status,
        engine.config.lean_mode,
        all_cases,
        all_witnesses,
    );

    write_outputs_and_exit_code(
        &args,
        &combined,
        pre_run_telemetry_ctx,
        validated_repo_override,
        validated_branch_override,
    )
}
