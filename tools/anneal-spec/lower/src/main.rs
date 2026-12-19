// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `anneal-spec-lower`: writes or checks lowered specification modules.

use std::{
    fs,
    path::{Path, PathBuf},
    process::ExitCode,
};

use anneal_spec_lower::{
    ast::HintVerb,
    closure::parse_capture_json,
    emit_checks::{emit_checks, EmitChecksOptions, HarnessMode},
    hint_sites::HintSiteTable,
    hints::ExpandedHintsTable,
    list_targets, lower_with, module_path, Format, Options, PanicStrategy, SafetyDocsPolicy, Scope,
    Source,
};

const USAGE: &str = "\
usage: anneal-spec-lower [--src-root DIR] [SELECTION] [--format v1|v2-module|v2-specs]
                         [--panic abort|unwind] [--crate-slug S] [--scope unit|crate]
                         [--capture-json FILE]
                         [--safety-docs error|warn|allow | --allow-safety-docs]
                         [--hint-span-map FILE]
                         [--hint-marker-path PATH]... [--hint-marker-verb PATH=VERB]...
                         [--expanded-specs FILE] [--hints-out FILE]
                         (--out-dir DIR | --check DIR) FILE...
       anneal-spec-lower [--src-root DIR] --list-targets FILE...
       anneal-spec-lower emit-checks [--src-root DIR] [SELECTION]
                         [--format v1|v2-module|v2-specs] [--panic abort|unwind]
                         [--harness self-contained|proptest] [--seed N] [--cases N]
                         [--crate-path PATH] (--out-dir DIR | --check DIR) FILE...

Lowers the `anneal::spec` items and `anneal::external_spec!` blocks in FILE...
to one specification unit. File-level parsing, identity, and `--safety-docs`
checks run across FILE...; when `--target` or `--claim` selection is active,
only the selected items and the `#[anneal::pure]` helpers they transitively
reach are type-checked and lowered (without a selection, every item and helper
is checked and lowered).

  --src-root DIR    Resolve FILE relative to DIR and derive each file's module
                    path from its location (`a/b.rs` is `a::b`). Without it,
                    FILE paths are used as given and inline items belong to
                    the crate root.
  --target PATH     Lower only the item with `rust-path-v1` path PATH (no
                    scheme prefix). Repeatable. Selecting lowers only the
                    `#[anneal::pure]` helpers the selected items reach.
  --claim C         Lower only the items in claim C: those with
                    `claim = \"C\"`, or the one item whose derived singleton
                    claim is C. With --target, every target must be in C.
  --format v1       (Default.) Write Spec.lean (namespace `Spec`),
                    spec_span_map.json, and spec-surface.golden.json.
  --format v2-module
                    Write Specs/S/C.lean (namespace `Specs.S.C`), a Lean
                    module that records no Rust source positions, plus
                    spec-surface.golden.json. Needs --crate-slug S and --claim C.
  --format v2-specs Write Spec.lean (namespace `Spec`) targeting Profile v2
                    `SpecsV2` and `SafeContractV2` (`EffectMaskV2.noAbort` vs.
                    `allowAbort := true` / `noUnwind := false`, signature
                    pinning, direct `DefId` binding when `--capture-json` is
                    given, and explicit non-vacuity checks), plus
                    spec_span_map.json (no MirEnvelopeSpec
                    spec-surface.golden.json).
  --panic abort|unwind
                    Target panic strategy for `--format v2-specs` (defaults to
                    `abort`; ignored by `v1` and `v2-module`). Under `--panic
                    unwind`, Profile v2 currently fails closed (`.fault
                    .unsupported`) on every panic, so `noUnwind := false` and
                    `postUnwind` only become usable for panicking paths once
                    unwinding semantics are modeled.
  --crate-slug S    The crate component of the v2-module namespace.
  --scope unit|crate
                    Verification scope recorded in `MirEnvelopeSpec.gaps`
                    (defaults to `unit`).
  --capture-json FILE
                    Synthesize default UB-freedom entries for unannotated safe
                    callees in FILE and fail closed on unannotated `unsafe`
                    callees; also binds `--hint-span-map` CFG anchors.
  --safety-docs error|warn|allow
                    Severity for byte-identical `/// # Safety` doc-comment
                    checks on functions with safety precondition clauses
                    (`safety_requires`, or `requires` on `unsafe fn`; defaults
                    to `error`). Also accepted as `--safety-docs=<level>`.
                    `allow` also omits `safety_clauses`/`safety_doc` from
                    `spec-surface.golden.json` so pre-migration goldens remain
                    byte-identical.
  --allow-safety-docs
                    Alias for `--safety-docs=allow`.
  --hint-span-map FILE
                    Read `mir_span_map.json` (v1 or v2) to verify hint coverage
                    and emit zero-TCB `Hints.lean` (`TargetRole::Proof`).
  --hint-marker-path PATH
                    Recognize additional canonical shim hint macro PATH
                    (e.g. `zerocopy::anneal_hints::loop_invariant`). Repeatable.
  --hint-marker-verb PATH=VERB
                    Bind custom marker PATH to fixed hint verb VERB
                    (`loop_invariant`, `proof_assert`, `snapshot`).
  --expanded-specs FILE
                    Read macro-expanded hint tokens (`expansion_depth > 1`,
                    requires `--hint-span-map`).
  --hints-out FILE  Write/check `Hints.lean` explicitly at FILE (requires
                    `--hint-span-map`).
  --out-dir DIR     Write the output files under DIR.
  --check DIR       Exit 1 unless the output files under DIR already match
                    the lowering byte for byte.
  --list-targets    Print every item FILE... specify as a JSON array of
                    {\"target\", \"claim\", \"file\", \"kind\"} objects
                    sorted by target, where kind is \"inline\" or
                    \"external\". Clauses are not type-checked, and FILE...
                    may specify no items.

Exit status: 0 on success, 1 on specification errors or a failed --check,
2 on usage or I/O errors.";

const EMIT_CHECKS_USAGE: &str = "\
usage: anneal-spec-lower emit-checks [--src-root DIR] [SELECTION]
                         [--format v1|v2-module|v2-specs]
                         [--panic abort|unwind]
                         [--harness self-contained|proptest] [--seed N]
                         [--cases N] [--crate-path PATH]
                         (--out-dir DIR | --check DIR) FILE...

Generates advisory `#[cfg(anneal_checks)]` runtime contract wrappers,
deterministic property-test harnesses, and an unchecked-clause JSON report
from `anneal::spec` items in FILE...

  --src-root DIR    Resolve FILE relative to DIR and derive module paths.
  --target PATH     Emit checks only for item PATH (repeatable).
  --claim C         Emit checks only for items in claim C.
  --format FMT      Effect-clause format (`v2-specs` default, `v1`, `v2-module`).
  --panic MODE      Panic strategy (`unwind` default, or `abort`).
  --harness MODE    `self-contained` (default, zero external deps) or
                    `proptest` (`proptest::proptest!` blocks).
  --seed N          64-bit seed (decimal or 0x-prefixed hex) for the seeded
                    PRNG (`--harness self-contained` only).
  --cases N         Number of pseudo-random inputs per function (default 256).
  --crate-path P    Module prefix for target calls (default `crate`; empty
                    string for current scope).
  --out-dir DIR     Write anneal_checks_{wrappers.rs,tests.rs,report.json}.
  --check DIR       Exit 1 unless files under DIR match byte for byte.

Exit status: 0 on success, 1 on specification errors or stale --check,
2 on usage or I/O errors.";

enum Mode {
    Write(PathBuf),
    Check(PathBuf),
    List,
}

fn main() -> ExitCode {
    match run() {
        Ok(code) => code,
        Err(msg) => {
            eprintln!("anneal-spec-lower: {msg}");
            ExitCode::from(2)
        }
    }
}

fn run() -> Result<ExitCode, String> {
    let mut raw_args = std::env::args().skip(1).peekable();
    if raw_args.peek().is_some_and(|a| a == "emit-checks") {
        let _ = raw_args.next();
        return run_emit_checks(raw_args);
    }
    let mut args = raw_args;
    let mut src_root: Option<PathBuf> = None;
    let mut mode = None;
    let mut opts = Options::default();
    let mut format_given = false;
    let mut panic_given = false;
    let mut scope_given = false;
    let mut safety_docs_given = false;
    let mut capture_json_path: Option<PathBuf> = None;
    let mut hint_span_map_path: Option<PathBuf> = None;
    let mut expanded_specs_path: Option<PathBuf> = None;
    let mut hints_out_path: Option<PathBuf> = None;
    let mut files = Vec::new();
    while let Some(a) = args.next() {
        let mut value =
            |flag: &str| args.next().ok_or_else(|| format!("{flag} needs a value\n\n{USAGE}"));
        match a.as_str() {
            "-h" | "--help" => {
                println!("{USAGE}");
                return Ok(ExitCode::SUCCESS);
            }
            "--src-root" => src_root = Some(value("--src-root")?.into()),
            "--out-dir" | "--check" | "--list-targets" if mode.is_some() => {
                return Err(format!(
                    "only one of --out-dir, --check, or --list-targets may be given\n\n{USAGE}"
                ));
            }
            "--out-dir" => mode = Some(Mode::Write(value("--out-dir")?.into())),
            "--check" => mode = Some(Mode::Check(value("--check")?.into())),
            "--list-targets" => mode = Some(Mode::List),
            "--target" => opts.targets.push(value("--target")?),
            "--claim" => opts.claim = Some(value("--claim")?),
            "--crate-slug" => opts.crate_slug = Some(value("--crate-slug")?),
            "--scope" => {
                scope_given = true;
                opts.scope = match value("--scope")?.as_str() {
                    "unit" => Scope::Unit,
                    "crate" => Scope::Crate,
                    s => return Err(format!("unknown scope `{s}`\n\n{USAGE}")),
                };
            }
            "--capture-json" => {
                capture_json_path = Some(value("--capture-json")?.into());
            }
            "--safety-docs" => {
                safety_docs_given = true;
                let raw = value("--safety-docs")?;
                opts.safety_docs = SafetyDocsPolicy::parse(&raw)
                    .ok_or_else(|| format!("unknown --safety-docs level `{raw}`\n\n{USAGE}"))?;
            }
            "--allow-safety-docs" => {
                safety_docs_given = true;
                opts.safety_docs = SafetyDocsPolicy::Allow;
            }
            "--hint-span-map" => {
                hint_span_map_path = Some(value("--hint-span-map")?.into());
            }
            "--hint-marker-path" => {
                opts.hint_marker_paths.push(value("--hint-marker-path")?);
            }
            "--hint-marker-verb" => {
                let raw = value("--hint-marker-verb")?;
                let (path, verb_str) = raw.split_once('=').ok_or_else(|| {
                    format!("--hint-marker-verb expects PATH=VERB, got `{raw}`\n\n{USAGE}")
                })?;
                let verb = HintVerb::parse_str(verb_str.trim()).ok_or_else(|| {
                    format!("unknown hint verb `{verb_str}` in `--hint-marker-verb`\n\n{USAGE}")
                })?;
                opts.hint_marker_verbs.push((path.trim().to_owned(), verb));
            }
            "--expanded-specs" => {
                expanded_specs_path = Some(value("--expanded-specs")?.into());
            }
            "--hints-out" => {
                hints_out_path = Some(value("--hints-out")?.into());
            }
            "--format" => {
                format_given = true;
                opts.format = match value("--format")?.as_str() {
                    "v1" => Format::V1,
                    "v2-module" => Format::V2Module,
                    "v2-specs" => Format::V2Specs,
                    f => return Err(format!("unknown format `{f}`\n\n{USAGE}")),
                }
            }
            f if f.starts_with("--safety-docs=") => {
                safety_docs_given = true;
                let raw = &f["--safety-docs=".len()..];
                opts.safety_docs = SafetyDocsPolicy::parse(raw)
                    .ok_or_else(|| format!("unknown --safety-docs level `{raw}`\n\n{USAGE}"))?;
            }
            "--panic" => {
                panic_given = true;
                opts.panic = match value("--panic")?.as_str() {
                    "abort" => PanicStrategy::Abort,
                    "unwind" => PanicStrategy::Unwind,
                    p => return Err(format!("unknown panic strategy `{p}`\n\n{USAGE}")),
                };
            }
            f if f.starts_with('-') => return Err(format!("unknown option `{f}`\n\n{USAGE}")),
            f => files.push(f.to_string()),
        }
    }
    let mode = mode.ok_or_else(|| {
        format!("one of --out-dir, --check, or --list-targets is required\n\n{USAGE}")
    })?;
    if matches!(mode, Mode::List)
        && (!opts.targets.is_empty()
            || opts.claim.is_some()
            || opts.crate_slug.is_some()
            || format_given
            || panic_given
            || scope_given
            || safety_docs_given
            || capture_json_path.is_some()
            || hint_span_map_path.is_some()
            || !opts.hint_marker_paths.is_empty()
            || !opts.hint_marker_verbs.is_empty()
            || expanded_specs_path.is_some()
            || hints_out_path.is_some())
    {
        return Err(format!("--list-targets takes no selection or format options\n\n{USAGE}"));
    }
    if hints_out_path.is_some() && hint_span_map_path.is_none() {
        return Err(format!("--hints-out requires --hint-span-map\n\n{USAGE}"));
    }
    if hint_span_map_path.is_some() && capture_json_path.is_none() {
        return Err(format!("--hint-span-map requires --capture-json\n\n{USAGE}"));
    }
    if expanded_specs_path.is_some() && hint_span_map_path.is_none() {
        return Err(format!("--expanded-specs requires --hint-span-map\n\n{USAGE}"));
    }
    if let Some(cap_path) = &capture_json_path {
        let cap_text = fs::read_to_string(cap_path)
            .map_err(|e| format!("cannot read {}: {e}", cap_path.display()))?;
        let parsed = parse_capture_json(&cap_text)
            .map_err(|e| format!("invalid {}: {e}", cap_path.display()))?;
        if scope_given && parsed.scope != opts.scope {
            return Err(format!(
                "--scope {:?} conflicts with capture JSON scope {:?}",
                opts.scope, parsed.scope
            ));
        }
        if opts.format == Format::V2Specs {
            if let Some(cap_panic) = parsed.panic {
                if panic_given && cap_panic != opts.panic {
                    return Err(format!(
                        "--panic {:?} conflicts with capture JSON panic {:?}",
                        opts.panic, cap_panic
                    ));
                }
                opts.panic = cap_panic;
            }
        }
        opts.scope = parsed.scope;
        opts.capture = Some(parsed);
        opts.capture_raw_json = Some(cap_text);
    }
    if let Some(hsm_path) = &hint_span_map_path {
        let raw = fs::read_to_string(hsm_path)
            .map_err(|e| format!("cannot read {}: {e}", hsm_path.display()))?;
        let table = HintSiteTable::from_json_str(&raw)
            .map_err(|e| format!("invalid {}: {e}", hsm_path.display()))?;
        opts.hint_span_map = Some(table);
    }
    if let Some(exp_path) = &expanded_specs_path {
        let raw = fs::read_to_string(exp_path)
            .map_err(|e| format!("cannot read {}: {e}", exp_path.display()))?;
        let exp = ExpandedHintsTable::parse(&raw)
            .map_err(|e| format!("invalid {}: {e}", exp_path.display()))?;
        opts.expanded_specs = Some(exp);
    }
    opts.validate().map_err(|e| format!("{e}\n\n{USAGE}"))?;
    if files.is_empty() {
        return Err(format!("no input files\n\n{USAGE}"));
    }
    files.sort();
    let mut sources = Vec::new();
    for f in &files {
        let path = src_root.as_deref().map_or_else(|| PathBuf::from(f), |r| r.join(f));
        let text = fs::read_to_string(&path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let module = if src_root.is_some() { module_path(f) } else { Vec::new() };
        sources.push(Source { label: f.clone(), text, module });
    }
    let fail = |errors: Vec<anneal_spec_lower::LowerError>| {
        for e in &errors {
            eprint!("{}", e.render(&sources));
        }
        eprintln!("anneal-spec-lower: {} error(s)", errors.len());
        Ok(ExitCode::from(1))
    };
    if matches!(mode, Mode::List) {
        let targets = match list_targets(&sources) {
            Ok(t) => t,
            Err(errors) => return fail(errors),
        };
        let json: Vec<_> = targets
            .iter()
            .map(|t| {
                serde_json::json!({
                    "target": t.target,
                    "claim": t.claim,
                    "file": sources[t.file].label,
                    "kind": if t.external { "external" } else { "inline" },
                })
            })
            .collect();
        let text = serde_json::to_string_pretty(&json).expect("target list serializes");
        println!("{text}");
        return Ok(ExitCode::SUCCESS);
    }
    let lowered = match lower_with(&sources, &opts) {
        Ok(l) => l,
        Err(errors) => return fail(errors),
    };
    for w in &lowered.warnings {
        eprint!("{}", w.render_warning(&sources));
    }
    match mode {
        Mode::Write(dir) => {
            for (name, bytes) in lowered.outputs() {
                let path = if Some(name) == lowered.hints_path.as_deref() {
                    if let Some(out) = &hints_out_path {
                        out.clone()
                    } else {
                        dir.join(name)
                    }
                } else {
                    dir.join(name)
                };
                if let Some(parent) = path.parent() {
                    if !parent.as_os_str().is_empty() {
                        fs::create_dir_all(parent)
                            .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
                    }
                }
                write(&path, bytes)?;
            }
            Ok(ExitCode::SUCCESS)
        }
        Mode::Check(dir) => {
            let mut stale = false;
            for (name, bytes) in lowered.outputs() {
                let path = if Some(name) == lowered.hints_path.as_deref() {
                    if let Some(out) = &hints_out_path {
                        out.clone()
                    } else {
                        dir.join(name)
                    }
                } else {
                    dir.join(name)
                };
                if fs::read_to_string(&path).ok().as_deref() != Some(bytes) {
                    eprintln!(
                        "anneal-spec-lower: {} is stale; regenerate it with --out-dir",
                        path.display()
                    );
                    stale = true;
                }
            }
            Ok(if stale { ExitCode::from(1) } else { ExitCode::SUCCESS })
        }
        Mode::List => unreachable!("handled above"),
    }
}

fn write(path: &Path, bytes: &str) -> Result<(), String> {
    fs::write(path, bytes).map_err(|e| format!("cannot write {}: {e}", path.display()))
}

fn parse_u64_seed(raw: &str) -> Result<u64, String> {
    let stripped = raw.replace('_', "");
    if let Some(hex) = stripped.strip_prefix("0x").or_else(|| stripped.strip_prefix("0X")) {
        u64::from_str_radix(hex, 16)
            .map_err(|_| format!("invalid hex --seed `{raw}`\n\n{EMIT_CHECKS_USAGE}"))
    } else {
        stripped
            .parse::<u64>()
            .map_err(|_| format!("invalid --seed `{raw}`\n\n{EMIT_CHECKS_USAGE}"))
    }
}

fn run_emit_checks<I: Iterator<Item = String>>(mut args: I) -> Result<ExitCode, String> {
    let mut src_root: Option<PathBuf> = None;
    let mut mode: Option<Mode> = None;
    let mut opts = EmitChecksOptions::default();
    let mut seed_explicit = false;
    let mut files = Vec::new();
    while let Some(a) = args.next() {
        let mut value = |flag: &str| {
            args.next().ok_or_else(|| format!("{flag} needs a value\n\n{EMIT_CHECKS_USAGE}"))
        };
        match a.as_str() {
            "-h" | "--help" => {
                println!("{EMIT_CHECKS_USAGE}");
                return Ok(ExitCode::SUCCESS);
            }
            "--src-root" => src_root = Some(value("--src-root")?.into()),
            "--out-dir" | "--check" if mode.is_some() => {
                return Err(format!(
                    "only one of --out-dir or --check may be given\n\n{EMIT_CHECKS_USAGE}"
                ));
            }
            "--out-dir" => mode = Some(Mode::Write(value("--out-dir")?.into())),
            "--check" => mode = Some(Mode::Check(value("--check")?.into())),
            "--target" => opts.targets.push(value("--target")?),
            "--claim" => opts.claim = Some(value("--claim")?),
            "--format" => {
                opts.format = match value("--format")?.as_str() {
                    "v1" => Format::V1,
                    "v2-module" => Format::V2Module,
                    "v2-specs" => Format::V2Specs,
                    f => return Err(format!("unknown format `{f}`\n\n{EMIT_CHECKS_USAGE}")),
                };
            }
            "--panic" => {
                opts.panic = match value("--panic")?.as_str() {
                    "abort" => PanicStrategy::Abort,
                    "unwind" => PanicStrategy::Unwind,
                    p => {
                        return Err(format!("unknown panic strategy `{p}`\n\n{EMIT_CHECKS_USAGE}"))
                    }
                };
            }
            "--harness" => {
                opts.harness = match value("--harness")?.as_str() {
                    "self-contained" => HarnessMode::SelfContained,
                    "proptest" => HarnessMode::Proptest,
                    other => {
                        return Err(format!("unknown harness `{other}`\n\n{EMIT_CHECKS_USAGE}"));
                    }
                };
            }
            "--seed" => {
                opts.seed = parse_u64_seed(&value("--seed")?)?;
                seed_explicit = true;
            }
            "--cases" => {
                let raw = value("--cases")?;
                opts.cases = raw
                    .parse::<u32>()
                    .map_err(|_| format!("invalid --cases `{raw}`\n\n{EMIT_CHECKS_USAGE}"))?;
            }
            "--crate-path" => opts.crate_path = value("--crate-path")?,
            f if f.starts_with('-') => {
                return Err(format!("unknown option `{f}`\n\n{EMIT_CHECKS_USAGE}"));
            }
            f => files.push(f.to_string()),
        }
    }
    let mode = mode
        .ok_or_else(|| format!("one of --out-dir or --check is required\n\n{EMIT_CHECKS_USAGE}"))?;
    if files.is_empty() {
        return Err(format!("no input files\n\n{EMIT_CHECKS_USAGE}"));
    }
    if opts.harness == HarnessMode::Proptest && seed_explicit {
        return Err(format!(
            "--seed is only supported with `--harness self-contained`\n\n{EMIT_CHECKS_USAGE}"
        ));
    }
    if let Err(msg) = opts.validate() {
        return Err(format!("{msg}\n\n{EMIT_CHECKS_USAGE}"));
    }
    files.sort();
    let mut sources = Vec::new();
    for f in &files {
        let path = src_root.as_deref().map_or_else(|| PathBuf::from(f), |r| r.join(f));
        let text = fs::read_to_string(&path)
            .map_err(|e| format!("cannot read {}: {e}", path.display()))?;
        let module = if src_root.is_some() { module_path(f) } else { Vec::new() };
        sources.push(Source { label: f.clone(), text, module });
    }
    let emitted = match emit_checks(&sources, &opts) {
        Ok(e) => e,
        Err(errors) => {
            for e in &errors {
                eprint!("{}", e.render(&sources));
            }
            eprintln!("anneal-spec-lower: {} error(s)", errors.len());
            return Ok(ExitCode::from(1));
        }
    };
    match mode {
        Mode::Write(dir) => {
            for (name, bytes) in emitted.outputs() {
                let path = dir.join(name);
                if let Some(parent) = path.parent() {
                    fs::create_dir_all(parent)
                        .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
                }
                write(&path, bytes)?;
            }
            Ok(ExitCode::SUCCESS)
        }
        Mode::Check(dir) => {
            let mut stale = false;
            for (name, bytes) in emitted.outputs() {
                let path = dir.join(name);
                if fs::read_to_string(&path).ok().as_deref() != Some(bytes) {
                    eprintln!(
                        "anneal-spec-lower: {} is stale; regenerate it with emit-checks --out-dir",
                        path.display()
                    );
                    stale = true;
                }
            }
            Ok(if stale { ExitCode::from(1) } else { ExitCode::SUCCESS })
        }
        Mode::List => unreachable!("not used by emit-checks"),
    }
}
